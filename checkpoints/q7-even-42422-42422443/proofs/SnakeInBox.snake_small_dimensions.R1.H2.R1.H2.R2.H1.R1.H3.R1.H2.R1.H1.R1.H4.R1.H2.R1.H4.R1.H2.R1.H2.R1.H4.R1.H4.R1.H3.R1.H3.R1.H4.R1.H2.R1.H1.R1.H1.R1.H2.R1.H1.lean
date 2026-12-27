import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s32771 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490125) (lf 999895880608219184) (lf 155653)) (node (lf 59927477755949) (lf 116560312827956) (lf 59927477755949) (lf 59927477755949)) (node (lf 100344827939109294114947084) (lf 1130525562596212762) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638257893) (lf 6789077440436839301140) (lf 15638257893) (lf 15638257893))) (node (node (lf 81604190059559036492267526) (lf 3506557) (lf 8117540278809540624454) (lf 81604190059559036492267526)) (node (lf 3959857203) (lf 1080966173472718906) (lf 3959857203) (lf 3959857203)) (node (lf 6107586579) (lf 138003205521468) (lf 6107586579) (lf 6107586579)) (node (lf 1974385) (lf 7674539171474529533974) (lf 1974385) (lf 1974385))) (node (node (lf 5973155865) (lf 14630469662) (lf 5973155865) (lf 5973155865)) (node (lf 35738222026805) (lf 131955220676686) (lf 35738222026805) (lf 35738222026805)) (node (lf 5973401625) (lf 6493974566855176880140) (lf 5973401625) (lf 5973401625)) (node (lf 1024123) (lf 8560009910810986151962) (lf 1024123) (lf 1024123))) (node (node (lf 11476967587) (lf 139649520484396) (lf 11476967587) (lf 11476967587)) (node (lf 8338874188302428700867) (lf 76972458213388) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 139652943790294) (lf 6789095451536813932558) (lf 139652943790294) (lf 139652943790294)) (node (lf 3244315) (lf 7969876233336327274528) (lf 3244315) (lf 3244315)))) (node (node (node (lf 1597587) (lf 3539287) (lf 972878680487854136) (lf 1597587)) (node (lf 1062946280693858444) (lf 1144013269855338548) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854109071898132620) (lf 1044959918857977888) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056429) (lf 8560009907512451268628) (lf 2056429) (lf 2056429))) (node (node (lf 5436088337) (lf 16107044869) (lf 5436088337) (lf 5436088337)) (node (lf 93091568025196665124454420) (lf 117660629778496) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 64327403610133) (lf 1022438074846249028) (lf 64327403610133) (lf 64327403610133)) (node (lf 1085497268139327664) (lf 738672806287671318) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 120409073868939) (lf 7527055302971760164908) (lf 120409073868939) (lf 120409073868939)) (node (lf 35738356211759) (lf 139652204838996) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066907) (lf 8117360102938608271372) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203773386943) (lf 7231979445490303877146) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 125356406513826) (lf 105564793733166) (lf 125356406513826) (lf 125356406513826)) (node (lf 56630151012419) (lf 78071969841166) (lf 56630151012419) (lf 56630151012419)) (node (lf 6241787937) (lf 7969714093854136991758) (lf 6241787937) (lf 6241787937)) (node (lf 3309863) (lf 8117360116132747804708) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335897) (lf 3506533) (lf 936853181466918972) (lf 335897)) (node (lf 131404458762415) (lf 15301640246) (lf 131404458762415) (lf 131404458762415)) (node (lf 122609573945543) (lf 91266109374502) (lf 122609573945543) (lf 122609573945543)) (node (lf 8389501029) (lf 792714902304587796) (lf 8389501029) (lf 8389501029))) (node (node (lf 7748434236364146507923) (lf 98959670804510) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424767508519) (lf 8855365009061525962828) (lf 65424767508519) (lf 65424767508519)) (node (lf 9003002018649834406036) (lf 1022439175968505948) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023651) (lf 8191183113528157863958) (lf 2023651) (lf 2023651))) (node (node (lf 120957017686156) (lf 837764092583657516) (lf 120957017686156) (lf 120957017686156)) (node (lf 140200551866543) (lf 126458467762266) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389369933) (lf 7969876222341210996748) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 747685503100567584) (lf 3293443) (lf 3293443))) (node (node (lf 126455515504802) (lf 8855473078959908634670) (lf 126455515504802) (lf 126455515504802)) (node (lf 1712325) (lf 1022421578950361108) (lf 1712325) (lf 1712325)) (node (lf 57731139018789) (lf 828740400788733966) (lf 57731139018789) (lf 57731139018789)) (node (lf 3522871) (lf 792724797909237798) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13624369291) (lf 3482023) (lf 1044956066809086012) (lf 13624369291)) (node (lf 62125695672361) (lf 113262180548666) (lf 62125695672361) (lf 62125695672361)) (node (lf 1712209) (lf 101161714024504) (lf 1712209) (lf 1712209)) (node (lf 8523735143) (lf 1044916484390223892) (lf 8523735143) (lf 8523735143))) (node (node (lf 84022336846697872777953286) (lf 927853678659469342) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1573049) (lf 131955086458956) (lf 1573049) (lf 1573049)) (node (lf 122610110881943) (lf 8559955859918876213260) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852433461) (lf 7969930271034297679894) (lf 7852433461) (lf 7852433461))) (node (node (lf 52231030431771) (lf 918828890305691692) (lf 52231030431771) (lf 52231030431771)) (node (lf 4362477601) (lf 15436054630) (lf 4362477601) (lf 4362477601)) (node (lf 6375989279) (lf 8559955861018387841038) (lf 6375989279) (lf 6375989279)) (node (lf 3293453) (lf 8191183119025716002848) (lf 3293453) (lf 3293453))) (node (node (lf 11745468587) (lf 9371783757939645825076) (lf 11745468587) (lf 11745468587)) (node (lf 13758980291) (lf 972859989528608790) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563297027211302) (lf 7969849201842958352398) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3350935) (lf 7969849215037097885734) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 548871) (lf 3457359) (lf 8560145030894435418160) (lf 548871)) (node (lf 90673421238057828838834188) (lf 119858847760436) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 114912724082829) (lf 1022413883174158368) (lf 114912724082829) (lf 114912724082829)) (node (lf 909421) (lf 7674521155976508391444) (lf 909421) (lf 909421))) (node (node (lf 13825597578) (lf 3441023) (lf 8560289163674697580624) (lf 13825597578)) (node (lf 12550840499) (lf 1144016568390221882) (lf 12550840499) (lf 12550840499)) (node (lf 14295916691) (lf 127550328954940) (lf 14295916691) (lf 14295916691)) (node (lf 62129454063665) (lf 8559982887014198624278) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 50029859659787) (lf 15301640222) (lf 50029859659787) (lf 50029859659787)) (node (lf 68723570860085) (lf 8855401042256591503444) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794139) (lf 8191075021639542636556) (lf 1794139) (lf 1794139)) (node (lf 2089211) (lf 7674638252865355120666) (lf 2089211) (lf 2089211))) (node (node (lf 8338730055520019054755) (lf 98967723868206) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 11953940561512599404548) (lf 1022425976460066828) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 778333) (lf 7674539167076483022862) (lf 778333) (lf 778333)) (node (lf 3490079) (lf 7969930276531855818784) (lf 3490079) (lf 3490079)))) (node (node (node (lf 172037) (lf 3391835) (lf 7674701319752812838968) (lf 172037)) (node (lf 34637904994319) (lf 105561438289974) (lf 34637904994319) (lf 34637904994319)) (node (lf 52232238784583) (lf 90166597746724) (lf 52232238784583) (lf 52232238784583)) (node (lf 1958091) (lf 7010501419716539875348) (lf 1958091) (lf 1958091))) (node (node (lf 1812111379) (lf 783720896249823262) (lf 1812111379) (lf 1812111379)) (node (lf 134702591025317) (lf 125357211287616) (lf 134702591025317) (lf 134702591025317)) (node (lf 102762974726246480931749908) (lf 1022439174492110918) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 974947) (lf 8117315072439892623382) (lf 974947) (lf 974947))) (node (node (lf 14832378011) (lf 9371729710346070769708) (lf 14832378011) (lf 14832378011)) (node (lf 34638576148511) (lf 981902374833176662) (lf 34638576148511) (lf 34638576148511)) (node (lf 9224371956933029609626) (lf 7674674273965792755724) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1148555359906676926) (lf 8191210137324945391642) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 56628540153895) (lf 112161863598126) (lf 56628540153895) (lf 56628540153895)) (node (lf 12027736550504384708614) (lf 936826794463068174) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 729121) (lf 6493992582353198022670) (lf 729121) (lf 729121)) (node (lf 3457327) (lf 7674674287159932289060) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1812045835) (lf 3506535) (lf 1044939574134423612) (lf 1812045835)) (node (lf 105015105872015) (lf 17046683702) (lf 105015105872015) (lf 105015105872015)) (node (lf 122609439695047) (lf 1022425978204897318) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389500973) (lf 828743699323617300) (lf 8389500973) (lf 8389500973))) (node (node (lf 83418980840614172431630340) (lf 1144013269854748702) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 93696104730989123407855638) (lf 954875279510765644) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 6051171644292049518604) (lf 1761367) (lf 1761367)) (node (lf 2056403) (lf 972859988790181910) (lf 2056403) (lf 2056403))) (node (node (lf 52229017165851) (lf 102266124582956) (lf 52229017165851) (lf 52229017165851)) (node (lf 139650796044462) (lf 9372026973210245202010) (lf 139650796044462) (lf 139650796044462)) (node (lf 14832853197) (lf 8191291194421656813580) (lf 14832853197) (lf 14832853197)) (node (lf 3547567) (lf 8560036935707285307424) (lf 3547567) (lf 3547567))) (node (node (lf 7046766631) (lf 9372026949020989390894) (lf 7046766631) (lf 7046766631)) (node (lf 1908945) (lf 1022435872601735188) (lf 1908945) (lf 1908945)) (node (lf 130307766132901) (lf 8117396132835138928654) (lf 130307766132901) (lf 130307766132901)) (node (lf 3277113) (lf 828753594928267302) (lf 3277113) (lf 3277113)))) (node (node (node (lf 9887652990688889487364) (lf 3473779) (lf 8191246185913173721150) (lf 9887652990688889487364)) (node (lf 91882494649641645491159056) (lf 954865383906115642) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 5436465169) (lf 1044959920468590648) (lf 5436465169) (lf 5436465169)) (node (lf 8523735087) (lf 8117423157731438084116) (lf 8523735087) (lf 8523735087))) (node (node (lf 14362534034) (lf 112158508154910) (lf 14362534034) (lf 14362534034)) (node (lf 94905178124558541550665770) (lf 1144026463994871884) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 135804653068487) (lf 6493929530858903093260) (lf 135804653068487) (lf 135804653068487)) (node (lf 134705476960436) (lf 8560262110191096102934) (lf 134705476960436) (lf 134705476960436))) (node (node (lf 52231030431759) (lf 116559775957036) (lf 52231030431759) (lf 52231030431759)) (node (lf 106115691323553) (lf 139654083887216) (lf 106115691323553) (lf 106115691323553)) (node (lf 69825364451407) (lf 6493929531958414721038) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244303) (lf 936836688792485920) (lf 3244303) (lf 3244303))) (node (node (lf 11745452195) (lf 8412580087702768582708) (lf 11745452195) (lf 11745452195)) (node (lf 14698537163) (lf 1130491477735243802) (lf 14698537163) (lf 14698537163)) (node (lf 9076870068535266394310) (lf 7969876223440722624526) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3195205) (lf 8560226090190170095654) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 286739) (lf 3424597) (lf 8560172052492199690288) (lf 286739)) (node (lf 97318390243469) (lf 9371972909123995729972) (lf 97318390243469) (lf 97318390243469)) (node (lf 114912724033677) (lf 1130507970812559392) (lf 114912724033677) (lf 114912724033677)) (node (lf 909387) (lf 6789095454835348815892) (lf 909387) (lf 909387))) (node (node (lf 1140973581) (lf 810742494416699399) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 112163071557696) (lf 12550824083) (lf 12550824083)) (node (lf 14698569923) (lf 1022435875420307518) (lf 14698569923) (lf 14698569923)) (node (lf 132507057856721) (lf 7010483406417541988374) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 10404369013426501148690) (lf 1144040757645852702) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 68723839311917) (lf 119860995244116) (lf 68723839311917) (lf 68723839311917)) (node (lf 104576584825608357357895706) (lf 8191093036038052151308) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389566525) (lf 7010591495007622332442) (lf 8389566525) (lf 8389566525))) (node (node (lf 88255274378863047984037892) (lf 11677384750) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125907840311491) (lf 1022439170599796748) (lf 125907840311491) (lf 125907840311491)) (node (lf 6376071201) (lf 6125039686479826386958) (lf 6376071201) (lf 6376071201)) (node (lf 3244321) (lf 8117540257918819696672) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3539291) (lf 7969930289725995352120) (lf 188423)) (node (lf 91277957943850287122137102) (lf 13825065014) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232104501263) (lf 1022425978070679588) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056363) (lf 8191093040436098662420) (lf 2056363) (lf 2056363))) (node (node (lf 10403094675) (lf 11543085086) (lf 10403094675) (lf 10403094675)) (node (lf 1098979476296319140) (lf 9371981922920320254016) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 121510330785941) (lf 1022438075651555408) (lf 121510330785941) (lf 121510330785941)) (node (lf 811059) (lf 8117360108436166410262) (lf 811059) (lf 811059))) (node (node (lf 10805747853) (lf 7527082324569524437036) (lf 10805747853) (lf 10805747853)) (node (lf 69823216705567) (lf 8855473100950141190230) (lf 69823216705567) (lf 69823216705567)) (node (lf 6241869909) (lf 936825693676208140) (lf 6241869909) (lf 6241869909)) (node (lf 1040449) (lf 8191291202118238208026) (lf 1040449) (lf 1040449))) (node (node (lf 88858040197222780681601030) (lf 8855392014166615818286) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 15503909063) (lf 1044959917650018318) (lf 15503909063) (lf 15503909063)) (node (lf 843875) (lf 7305658328797149446158) (lf 843875) (lf 843875)) (node (lf 3244337) (lf 936838887815741476) (lf 3244337) (lf 3244337)))) (node (node (node (lf 9597722763) (lf 3309929) (lf 972891874627551292) (lf 9597722763)) (node (lf 8781442908838841073806) (lf 9371810782835944980538) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405532684431) (lf 96763667513392) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175177901) (lf 8117396136133673811988) (lf 16175177901) (lf 16175177901))) (node (node (lf 14295408787) (lf 139646432886814) (lf 14295408787) (lf 14295408787)) (node (lf 31339772813353) (lf 119860458373196) (lf 31339772813353) (lf 31339772813353)) (node (lf 52232641372183) (lf 7674485122781442850828) (lf 52232641372183) (lf 52232641372183)) (node (lf 1728691) (lf 7305766419586253045782) (lf 1728691) (lf 1728691))) (node (node (lf 34636831121423) (lf 8412580083304722071596) (lf 34636831121423) (lf 34636831121423)) (node (lf 35738222010401) (lf 126459138850916) (lf 35738222010401) (lf 35738222010401)) (node (lf 6376087639) (lf 5903624714399380570126) (lf 6376087639) (lf 6376087639)) (node (lf 3227913) (lf 8117360113933724549152) (lf 3227913) (lf 3227913))) (node (node (lf 3825606697) (lf 837768490630168628) (lf 3825606697) (lf 3825606697)) (node (lf 5302231115) (lf 1022401787874983958) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041039229092) (lf 891790796243042318) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440955) (lf 8560118003799113007142) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13758472331) (lf 3449251) (lf 8560226103384309628990) (lf 13758472331)) (node (lf 132504104607919) (lf 119859250413626) (lf 132504104607919) (lf 132504104607919)) (node (lf 16174948559) (lf 138001460478012) (lf 16174948559) (lf 16174948559)) (node (lf 16175194319) (lf 8560226080294565445652) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214797335) (lf 1144027563506122782) (lf 2214797335) (lf 2214797335)) (node (lf 94905178124557991190806554) (lf 117661569302606) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 9076798002144061571270) (lf 7969669056758351577100) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8523800631) (lf 6789122479731647971354) (lf 8523800631) (lf 8523800631))) (node (node (lf 86441664369572064459407374) (lf 119858310889516) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 106115624206496) (lf 1022395190134030348) (lf 106115624206496) (lf 106115624206496)) (node (lf 52232641437727) (lf 7231799294908138962958) (lf 52232641437727) (lf 52232641437727)) (node (lf 3277077) (lf 1044923081459990560) (lf 3277077) (lf 3277077))) (node (node (lf 12550758539) (lf 9371810779537410097204) (lf 12550758539) (lf 12550758539)) (node (lf 8043708269824413548682) (lf 124804905009178) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 9076870067985174806694) (lf 8117540248023215046670) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3162439) (lf 8117396151526836600880) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204363) (lf 3408215) (lf 8560280138883256778800) (lf 1204363)) (node (lf 792728653582860428) (lf 1080962874937835572) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306960629901) (lf 1022435873407041568) (lf 130306960629901) (lf 130306960629901)) (node (lf 614443) (lf 6789122476433113088020) (lf 614443) (lf 614443))) (node (node (lf 2214731789) (lf 12885426183) (lf 2214731789) (lf 2214731789)) (node (lf 33538930286613) (lf 927847084676726848) (lf 33538930286613) (lf 33538930286613)) (node (lf 48933972369429) (lf 1044959920871243838) (lf 48933972369429) (lf 48933972369429)) (node (lf 1085498367919587504) (lf 8117288050842128351254) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 12550627467) (lf 1015838) (lf 12550627467) (lf 12550627467)) (node (lf 11658900736126696718380) (lf 126458065109076) (lf 11658900736126696718380) (lf 11658900736126696718380)) (node (lf 122610379350219) (lf 792710504258076684) (lf 122610379350219) (lf 122610379350219)) (node (lf 2089087) (lf 855768595756974106) (lf 2089087) (lf 2089087))) (node (node (lf 125906229436579) (lf 102266258800686) (lf 125906229436579) (lf 125906229436579)) (node (lf 15369674949) (lf 1022405085873045518) (lf 15369674949) (lf 15369674949)) (node (lf 6241853521) (lf 7010483402019495477262) (lf 6241853521) (lf 6241853521)) (node (lf 3227941) (lf 747687702123823140) (lf 3227941) (lf 3227941)))) (node (node (node (lf 204805) (lf 3514795) (lf 8560280143281303289912) (lf 204805)) (node (lf 97318524510351) (lf 14362001462) (lf 97318524510351) (lf 97318524510351)) (node (lf 100949364644899552838074382) (lf 1022439172210409508) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584194661) (lf 7674593213570546450452) (lf 7584194661) (lf 7584194661))) (node (node (lf 12013723795) (lf 1080959575597105182) (lf 12013723795) (lf 12013723795)) (node (lf 1098979476296204436) (lf 12885917760) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 119311307415701) (lf 990910671921840216) (lf 119311307415701) (lf 119311307415701)) (node (lf 2056437) (lf 7010591492808599076886) (lf 2056437) (lf 2056437))) (node (node (lf 87971266199692) (lf 8043591158634331406380) (lf 87971266199692) (lf 87971266199692)) (node (lf 69823216607263) (lf 1080981566635507798) (lf 69823216607263) (lf 69823216607263)) (node (lf 68725718605909) (lf 7674701295563557027852) (lf 68725718605909) (lf 68725718605909)) (node (lf 925761) (lf 8560289133987883630618) (lf 925761) (lf 925761))) (node (node (lf 11678310562) (lf 8855419035764380090414) (lf 11678310562) (lf 11678310562)) (node (lf 1630405) (lf 1022408384810631188) (lf 1630405) (lf 1630405)) (node (lf 1892579) (lf 7674638246268285353998) (lf 1892579) (lf 1892579)) (node (lf 3408183) (lf 1044925280483246116) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10403045515) (lf 3457387) (lf 990910671452045372) (lf 10403045515)) (node (lf 1450033) (lf 112162668904506) (lf 1450033) (lf 1450033)) (node (lf 8781587041621250719886) (lf 1022431476434206768) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1957999) (lf 936830091722719252) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 1144016568389681182) (lf 1237015) (lf 1237015)) (node (lf 11511056563710483300376) (lf 125358016593996) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 103367511432038389123694614) (lf 6493920523659648335884) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8389566549) (lf 8191210135125922136086) (lf 8389566549) (lf 8389566549))) (node (node (lf 34636696870935) (lf 9371810775139363586092) (lf 34636696870935) (lf 34636696870935)) (node (lf 4362575905) (lf 15301836900) (lf 4362575905) (lf 4362575905)) (node (lf 6376054863) (lf 7231790287708884205582) (lf 6376054863) (lf 6376054863)) (node (lf 3178765) (lf 7010591498306157215776) (lf 3178765) (lf 3178765))) (node (node (lf 3154485291) (lf 7084387492795500675124) (lf 3154485291) (lf 3154485291)) (node (lf 6107553867) (lf 124804636573718) (lf 6107553867) (lf 6107553867)) (node (lf 1892455) (lf 999877188910546958) (lf 1892455) (lf 1892455)) (node (lf 3195197) (lf 990883183661121574) (lf 3195197) (lf 3195197)))) (node (node (node (lf 1171471) (lf 3391869) (lf 8560280146579838173246) (lf 1171471)) (node (lf 131954281685166) (lf 9371972912422530613306) (lf 131954281685166) (lf 131954281685166)) (node (lf 5839167571) (lf 114355853721660) (lf 5839167571) (lf 5839167571)) (node (lf 16040911023) (lf 6789095455934860443670) (lf 16040911023) (lf 16040911023))) (node (node (lf 3825410069) (lf 14362001438) (lf 3825410069) (lf 3825410069)) (node (lf 1126004372998078618) (lf 125358150811726) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9076798002144061472918) (lf 6789095450437302304780) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 7674566195271317061658) (lf 17114783975) (lf 17114783975))) (node (node (lf 10625612834976808763408) (lf 9371981911925203976236) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 13356277955) (lf 1022405085738827788) (lf 13356277955) (lf 13356277955)) (node (lf 140202699612375) (lf 8117243010447808053262) (lf 140202699612375) (lf 140202699612375)) (node (lf 3211543) (lf 8117423164328507850784) (lf 3211543) (lf 3211543))) (node (node (lf 24741897609229) (lf 112162266251316) (lf 24741897609229) (lf 24741897609229)) (node (lf 51132727140365) (lf 1022425977399590938) (lf 51132727140365) (lf 51132727140365)) (node (lf 1621353597059760168) (lf 8560289127390813863950) (lf 1621353597059760168) (lf 1621353597059760168)) (node (lf 3342663) (lf 891809487940714544) (lf 3342663) (lf 3342663)))))) (node (node (node (node (node (lf 286725) (lf 3359055) (lf 1044931877553012784) (lf 286725)) (node (lf 33538124849165) (lf 954862085371232308) (lf 33538124849165) (lf 33538124849165)) (node (lf 100344827939107644646129676) (lf 1044959918455324698) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175145191) (lf 675621311992741908) (lf 16175145191) (lf 16175145191))) (node (node (lf 81605370651179753903570950) (lf 3539325) (lf 8117540284307098763344) (lf 81605370651179753903570950)) (node (lf 3959873587) (lf 9372026955618059157562) (lf 3959873587) (lf 3959873587)) (node (lf 14430150867) (lf 120952923586620) (lf 14430150867) (lf 14430150867)) (node (lf 7584194665) (lf 7969687076654419230742) (lf 7584194665) (lf 7584194665))) (node (node (lf 1269787) (lf 119855089664030) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 1080977168588996686) (lf 35738222026797) (lf 35738222026797)) (node (lf 1549287205854937112) (lf 6789122472035066576908) (lf 1549287205854937112) (lf 1549287205854937112)) (node (lf 1040507) (lf 747682204565684250) (lf 1040507) (lf 1040507))) (node (node (lf 12013838499) (lf 1144008871808827436) (lf 12013838499) (lf 12013838499)) (node (lf 1613893) (lf 124803965485068) (lf 1613893) (lf 1613893)) (node (lf 139652943790286) (lf 693632411967373326) (lf 139652943790286) (lf 139652943790286)) (node (lf 3408159) (lf 8560172043696106668064) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1597603) (lf 3211609) (lf 990893079265771576) (lf 1597603)) (node (lf 1433647) (lf 12482723894) (lf 1433647) (lf 1433647)) (node (lf 8707854107422429315212) (lf 1022408385884373028) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941707) (lf 6125057704176870785044) (lf 1941707) (lf 1941707))) (node (node (lf 5436219409) (lf 16107044871) (lf 5436219409) (lf 5436219409)) (node (lf 101716973740197) (lf 8855419045659984740416) (lf 101716973740197) (lf 101716973740197)) (node (lf 51132995510293) (lf 1022439174357893188) (lf 51132995510293) (lf 51132995510293)) (node (lf 958563) (lf 747680005542428694) (lf 958563) (lf 958563))) (node (node (lf 981886983751221386) (lf 8043564137036567134252) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 35738356211743) (lf 1144030862041382996) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245001371) (lf 8191147079233580695564) (lf 122610245001371) (lf 122610245001371)) (node (lf 1148555360443678942) (lf 7674701303260138422298) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 1026919682631049378) (lf 864786794288775214) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 56630687948871) (lf 124804099702798) (lf 56630687948871) (lf 56630687948871)) (node (lf 761889) (lf 8117288046444081840142) (lf 761889) (lf 761889)) (node (lf 3457325) (lf 8191147092427720228900) (lf 3457325) (lf 3457325)))) (node (node (node (lf 9740061028098951397380) (lf 3408231) (lf 972881979022753852) (lf 9740061028098951397380)) (node (lf 131403519221903) (lf 15435874358) (lf 131403519221903) (lf 131403519221903)) (node (lf 114912858267791) (lf 124805710315558) (lf 114912858267791) (lf 114912858267791)) (node (lf 7315693645) (lf 7674638249566820237332) (lf 7315693645) (lf 7315693645))) (node (node (lf 1220629) (lf 837768490630152222) (lf 1220629) (lf 1220629)) (node (lf 30239992635415) (lf 113263388508236) (lf 30239992635415) (lf 30239992635415)) (node (lf 9002984002601856041108) (lf 1044959922884509788) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023635) (lf 8560117995003019984918) (lf 2023635) (lf 2023635))) (node (node (lf 18144022454295) (lf 11543167020) (lf 18144022454295) (lf 18144022454295)) (node (lf 105565935583406) (lf 1035947769384976474) (lf 105565935583406) (lf 105565935583406)) (node (lf 68725718556749) (lf 7674737324360576057356) (lf 68725718556749) (lf 68725718556749)) (node (lf 3416479) (lf 7674593220167616217120) (lf 3416479) (lf 3416479))) (node (node (lf 2751782949) (lf 9371981913024715604014) (lf 2751782949) (lf 2751782949)) (node (lf 1777861) (lf 1022424877485293588) (lf 1777861) (lf 1777861)) (node (lf 107598678076773038304280644) (lf 7010591488410552565774) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178809) (lf 7674638259462424887334) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7453250302387237781643) (lf 3359091) (lf 7969876249829001691198) (lf 7453250302387237781643)) (node (lf 62126769446957) (lf 927843786141843514) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436465229) (lf 124806918275128) (lf 5436465229) (lf 5436465229)) (node (lf 7449927759) (lf 7231979442191768993812) (lf 7449927759) (lf 7449927759))) (node (node (lf 84023517438318590189256710) (lf 954875276826345502) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12886417588) (lf 1080976069077368908) (lf 12886417588) (lf 12886417588)) (node (lf 119311441649815) (lf 5682272791614206427148) (lf 119311441649815) (lf 119311441649815)) (node (lf 16443547861) (lf 8560226081394077073430) (lf 16443547861) (lf 16443547861))) (node (node (lf 34636696838159) (lf 8412643133699505373228) (lf 34636696838159) (lf 34636696838159)) (node (lf 96716463925156082222497824) (lf 139653412798566) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 8523603999) (lf 5682272792713718054926) (lf 8523603999) (lf 8523603999)) (node (lf 3326221) (lf 8560118000500578123808) (lf 3326221) (lf 3326221))) (node (node (lf 11611234467) (lf 7527136372163099492404) (lf 11611234467) (lf 11611234467)) (node (lf 14698520779) (lf 1022438071759241238) (lf 14698520779) (lf 14698520779)) (node (lf 135805324288167) (lf 8117423154432903200782) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506497) (lf 8117423167627042734118) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 155659) (lf 3490127) (lf 7674728336952530599984) (lf 155659)) (node (lf 97318390292645) (lf 9371927873127721943092) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849541) (lf 87967574491168) (lf 121509793849541) (lf 121509793849541)) (node (lf 893027) (lf 8191029990041315360788) (lf 893027) (lf 893027))) (node (node (lf 113261375774858) (lf 3473791) (lf 8191345279398627213400) (lf 113261375774858)) (node (lf 12148170915) (lf 7600977398250670227520) (lf 12148170915) (lf 12148170915)) (node (lf 14698602707) (lf 127558583386172) (lf 14698602707) (lf 14698602707)) (node (lf 7583965233) (lf 6493974572352735019030) (lf 7583965233) (lf 7583965233))) (node (node (lf 50031738740763) (lf 1144039658134208542) (lf 50031738740763) (lf 50031738740763)) (node (lf 68723570860077) (lf 117661971955796) (lf 68723570860077) (lf 68723570860077)) (node (lf 52233044189211) (lf 8560009903114404757516) (lf 52233044189211) (lf 52233044189211)) (node (lf 2056411) (lf 8191147086930162090010) (lf 2056411) (lf 2056411))) (node (node (lf 1351717) (lf 810743598760230958) (lf 1351717) (lf 1351717)) (node (lf 11953940565910645915652) (lf 1022431474018287628) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 6376103969) (lf 7969687072256372719630) (lf 6376103969) (lf 6376103969)) (node (lf 3522847) (lf 8117504229121800667168) (lf 3522847) (lf 3522847)))) (node (node (node (lf 303109) (lf 3440987) (lf 8117423177522647384120) (lf 303109)) (node (lf 34637770711055) (lf 13690830902) (lf 34637770711055) (lf 34637770711055)) (node (lf 44535523106831) (lf 124805576097828) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958059) (lf 7231862348601457147924) (lf 1958059) (lf 1958059))) (node (node (lf 1812127763) (lf 927836086473162782) (lf 1812127763) (lf 1812127763)) (node (lf 134702591025301) (lf 1026926276479057984) (lf 134702591025301) (lf 134702591025301)) (node (lf 121510599237843) (lf 1044959921408114758) (lf 121510599237843) (lf 121510599237843)) (node (lf 974931) (lf 8191102048734865047574) (lf 974931) (lf 974931))) (node (node (lf 10403094669) (lf 810742494550982700) (lf 10403094669) (lf 10403094669)) (node (lf 69823216705591) (lf 9371927891819419615318) (lf 69823216705591) (lf 69823216705591)) (node (lf 9224362949183415074970) (lf 7969822179145682452492) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 9408965512754617893054) (lf 8560145018799807512602) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 30239724199971) (lf 8486430111093989425198) (lf 30239724199971) (lf 30239724199971)) (node (lf 12027736550504854511622) (lf 1022431474152505358) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 663585) (lf 738668408241160206) (lf 663585) (lf 663585)) (node (lf 3506479) (lf 8117396144929766834212) (lf 3506479) (lf 3506479)))) (node (node (node (lf 2885787659) (lf 3539303) (lf 972885277557686332) (lf 2885787659)) (node (lf 131404458745999) (lf 139646433460278) (lf 131404458745999) (lf 131404458745999)) (node (lf 113813078204559) (lf 1022431475763118118) (lf 113813078204559) (lf 113813078204559)) (node (lf 7315497005) (lf 7010591491709087449108) (lf 7315497005) (lf 7315497005))) (node (node (lf 10182981059645083369476) (lf 102258474139678) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 93696104730988573316399126) (lf 9371900864724097204300) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232775721031) (lf 6493893502061884063756) (lf 52232775721031) (lf 52232775721031)) (node (lf 2056371) (lf 990874387568099350) (lf 2056371) (lf 2056371))) (node (node (lf 18144022421519) (lf 837764097012875308) (lf 18144022421519) (lf 18144022421519)) (node (lf 1581121) (lf 14630748250) (lf 1581121) (lf 1581121)) (node (lf 14832804045) (lf 8560226075896518934540) (lf 14832804045) (lf 14832804045)) (node (lf 3383707) (lf 6789194540624220913696) (lf 3383707) (lf 3383707))) (node (node (lf 3288670245) (lf 11677958190) (lf 3288670245) (lf 3288670245)) (node (lf 1908953) (lf 1022438071625023508) (lf 1908953) (lf 1908953)) (node (lf 134705812644005) (lf 8191183109130111352846) (lf 134705812644005) (lf 134705812644005)) (node (lf 3309881) (lf 7010591501604692099110) (lf 3309881) (lf 3309881)))) (node (node (node (lf 9887797105876965343236) (lf 3506547) (lf 7969930293024530235454) (lf 9887797105876965343236)) (node (lf 91882494649641645356941328) (lf 8855401027962940342330) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 7583965261) (lf 104460248924220) (lf 7583965261) (lf 7583965261)) (node (lf 7449731119) (lf 8560145015501272629268) (lf 7449731119) (lf 7449731119))) (node (node (lf 1753239) (lf 1144026463994478622) (lf 1753239) (lf 1753239)) (node (lf 94905178124558541550665754) (lf 8855392031758801862734) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122609976533143) (lf 6789077436038792790028) (lf 122609976533143) (lf 122609976533143)) (node (lf 2023543) (lf 8191345243114743496726) (lf 2023543) (lf 2023543))) (node (node (lf 86441664369572614550798358) (lf 954857687324721196) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 106115288670369) (lf 1144046255204171888) (lf 106115288670369) (lf 106115288670369)) (node (lf 52232909873183) (lf 6789077437138304417806) (lf 52232909873183) (lf 52232909873183)) (node (lf 3178773) (lf 972865486348320800) (lf 3178773) (lf 3178773))) (node (node (lf 12550791339) (lf 8486367063997741006900) (lf 12550791339) (lf 12550791339)) (node (lf 13893197963) (lf 1022407285701640218) (lf 13893197963) (lf 13893197963)) (node (lf 9076870068535266394278) (lf 7969930266636251168782) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3227973) (lf 8560262118987189125158) (lf 3227973) (lf 3227973))))) (node (node (node (node (lf 548883) (lf 3473749) (lf 8117504237917893689392) (lf 548883)) (node (lf 130304007577765) (lf 126455917625396) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301325) (lf 1022424878290599968) (lf 121510062301325) (lf 121510062301325)) (node (lf 909355) (lf 693635710502256660) (lf 909355) (lf 909355))) (node (node (lf 2214731791) (lf 8321941509) (lf 2214731791) (lf 2214731791)) (node (lf 837768498751226002) (lf 918839885421969472) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 14698569875) (lf 1022438074443595838) (lf 14698569875) (lf 14698569875)) (node (lf 132507057660081) (lf 7231844335302459260950) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10404369013426501148682) (lf 16107044894) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 68723570810925) (lf 981901275321548884) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584816600607743361050) (lf 7674593209172499939340) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 8389500989) (lf 7969822186842263846938) (lf 8389500989) (lf 8389500989))) (node (node (lf 88255274414891845003001860) (lf 95665833558062) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 125908377182403) (lf 1044959917515800588) (lf 125908377182403) (lf 125908377182403)) (node (lf 778321) (lf 6493974567954688507918) (lf 778321) (lf 778321)) (node (lf 3277089) (lf 8191327234213792120864) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3318163) (lf 8560226100085774745656) (lf 319495)) (node (lf 91277957943849737030778894) (lf 113258019799094) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465414) (lf 1022431475628900388) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1663147) (lf 6789149498030877360148) (lf 1663147) (lf 1663147))) (node (node (lf 12013707411) (lf 1144008871808172062) (lf 12013707411) (lf 12013707411)) (node (lf 1098979476296319124) (lf 131954281152576) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 121510599237829) (lf 1022439175163199568) (lf 121510599237829) (lf 121510599237829)) (node (lf 679987) (lf 8191147084731138834454) (lf 679987) (lf 679987))) (node (node (lf 14832378005) (lf 7600869300864496861228) (lf 14832378005) (lf 14832378005)) (node (lf 34638307647519) (lf 126458199326806) (lf 34638307647519) (lf 34638307647519)) (node (lf 6241869901) (lf 972854491232043020) (lf 6241869901) (lf 6241869901)) (node (lf 1024113) (lf 8560226083593100328986) (lf 1024113) (lf 1024113))) (node (node (lf 88859811084653856798556166) (lf 116559910174766) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 118211393151171) (lf 1022399588717477908) (lf 118211393151171) (lf 118211393151171)) (node (lf 811075) (lf 7674593210272011567118) (lf 811075) (lf 811075)) (node (lf 3309873) (lf 972867685371576356) (lf 3309873) (lf 3309873)))) (node (node (node (lf 10403029131) (lf 3359083) (lf 990906273405468732) (lf 10403029131)) (node (lf 8781505959783715651726) (lf 7600977394952135344186) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131406606491791) (lf 124806381404208) (lf 131406606491791) (lf 131406606491791)) (node (lf 15906676941) (lf 8560117993903508357140) (lf 15906676941) (lf 15906676941))) (node (node (lf 117110136283283) (lf 1080966172666970142) (lf 117110136283283) (lf 117110136283283)) (node (lf 31339772813337) (lf 981896877275037772) (lf 31339772813337) (lf 31339772813337)) (node (lf 103367511432038939215151174) (lf 8117206980551277395980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 9224480056518695862450) (lf 7674701301061115166742) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 52229017165839) (lf 8486367059599694495788) (lf 52229017165839) (lf 52229017165839)) (node (lf 4362575929) (lf 1035953266943115364) (lf 4362575929) (lf 4362575929)) (node (lf 6376087631) (lf 6789068429939049660430) (lf 6376087631) (lf 6376087631)) (node (lf 3260681) (lf 8191147090228696973344) (lf 3260681) (lf 3260681))) (node (node (lf 7046832169) (lf 12080037940) (lf 7046832169) (lf 7046832169)) (node (lf 6107537483) (lf 1022405086409916438) (lf 6107537483) (lf 6107537483)) (node (lf 8707908163813707907236) (lf 936826793187835918) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3473723) (lf 855775192826740774) (lf 3473723) (lf 3473723)))) (node (node (node (lf 112711552835723) (lf 3187075) (lf 8117540274411494113342) (lf 112711552835723)) (node (lf 132504104607917) (lf 981886981670387770) (lf 132504104607917) (lf 132504104607917)) (node (lf 16174948557) (lf 107758783856700) (lf 16174948557) (lf 16174948557)) (node (lf 16175194287) (lf 8560262109091584475156) (lf 16175194287) (lf 16175194287))) (node (node (lf 3825410071) (lf 14227767326) (lf 3825410071) (lf 3825410071)) (node (lf 105015911276699) (lf 8855419053356566134862) (lf 105015911276699) (lf 105015911276699)) (node (lf 8191327264458147414166) (lf 8117243009348296425484) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 7986798679) (lf 720660606801412122) (lf 7986798679) (lf 7986798679))) (node (node (lf 1318945) (lf 981879285088993324) (lf 1318945) (lf 1318945)) (node (lf 106115221553312) (lf 1022398488668962828) (lf 106115221553312) (lf 106115221553312)) (node (lf 69825364418591) (lf 7305586271203111387150) (lf 69825364418591) (lf 69825364418591)) (node (lf 3293461) (lf 7231979448788838760480) (lf 3293461) (lf 3293461))) (node (node (lf 6862972516324592599178) (lf 7600977391653600460852) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1679437) (lf 1022421579353014298) (lf 1679437) (lf 1679437)) (node (lf 1908841) (lf 8191327224318187470862) (lf 1908841) (lf 1908841)) (node (lf 3211591) (lf 8560118009296671146032) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335435) (lf 3424599) (lf 8560289146082511536176) (lf 1335435)) (node (lf 1062946280693907620) (lf 9372026952319524274228) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132676) (lf 1022438072430329888) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133264657432618) (lf 7305631310497920057364) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 3288473613) (lf 105561438289925) (lf 3288473613) (lf 3288473613)) (node (lf 31339638464533) (lf 8855392024062220468288) (lf 31339638464533) (lf 31339638464533)) (node (lf 51133264076869) (lf 1022425980218163268) (lf 51133264076869) (lf 51133264076869)) (node (lf 8892402629997261095088) (lf 8191075027137100775446) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14698111115) (lf 17046683678) (lf 14698111115) (lf 14698111115)) (node (lf 1564735) (lf 131955623329876) (lf 1564735) (lf 1564735)) (node (lf 122610379350171) (lf 7231916387398939181068) (lf 122610379350171) (lf 122610379350171)) (node (lf 8523604031) (lf 972862187813437466) (lf 8523604031) (lf 8523604031))) (node (node (lf 125906229502117) (lf 837765196524503086) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 1022407284896333838) (lf 125908377247941) (lf 125908377247941)) (node (lf 761945) (lf 7231844330904412749838) (lf 761945) (lf 761945)) (node (lf 3260709) (lf 6789194542823244169252) (lf 3260709) (lf 3260709)))) (node (node (node (lf 335877) (lf 3375461) (lf 8560289150480558047288) (lf 335877)) (node (lf 105015240155303) (lf 14630469686) (lf 105015240155303) (lf 105015240155303)) (node (lf 114912858300615) (lf 1044959919126413348) (lf 114912858300615) (lf 114912858300615)) (node (lf 8389533805) (lf 8117315071340380995604) (lf 8389533805) (lf 8389533805))) (node (node (lf 14161207443) (lf 11677319198) (lf 14161207443) (lf 14161207443)) (node (lf 34638441930791) (lf 139650862661696) (lf 34638441930791) (lf 34638441930791)) (node (lf 134704738771093) (lf 1022438076188426328) (lf 134704738771093) (lf 134704738771093)) (node (lf 2007267) (lf 7674674279463350894614) (lf 2007267) (lf 2007267))) (node (node (lf 120957017735316) (lf 98967589650476) (lf 120957017735316) (lf 120957017735316)) (node (lf 106115691405487) (lf 14362312790) (lf 106115691405487) (lf 106115691405487)) (node (lf 68725718605901) (lf 7969849200743446724620) (lf 68725718605901) (lf 68725718605901)) (node (lf 3162371) (lf 738678303845810208) (lf 3162371) (lf 3162371))) (node (node (lf 126455515504802) (lf 119858445107246) (lf 126455515504802) (lf 126455515504802)) (node (lf 1712327) (lf 1022418280415428628) (lf 1712327) (lf 1712327)) (node (lf 1859779) (lf 8117360104038119899150) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 7969849213937586257956) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11476787339) (lf 3506539) (lf 999917870841004092) (lf 11476787339)) (node (lf 35737416622125) (lf 918836586887086138) (lf 35737416622125) (lf 35737416622125)) (node (lf 8781650092566125297806) (lf 1130517867491098672) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7584211047) (lf 972858889278554132) (lf 7584211047) (lf 7584211047))) (node (node (lf 47830836387863) (lf 12885426206) (lf 47830836387863) (lf 47830836387863)) (node (lf 12886417588) (lf 1026932873548824652) (lf 12886417588) (lf 12886417588)) (node (lf 122610110882003) (lf 666609714691473420) (lf 122610110882003) (lf 122610110882003)) (node (lf 8389566517) (lf 8560145016600784257046) (lf 8389566517) (lf 8389566517))) (node (node (lf 52228882915351) (lf 7822338316140471222316) (lf 52228882915351) (lf 52228882915351)) (node (lf 35737953509409) (lf 139653278580836) (lf 35737953509409) (lf 35737953509409)) (node (lf 8523604055) (lf 7674512145478718750734) (lf 8523604055) (lf 8523604055)) (node (lf 3195149) (lf 7674674284960909033504) (lf 3195149) (lf 3195149))) (node (node (lf 3959791659) (lf 7600896326860307644468) (lf 3959791659) (lf 3959791659)) (node (lf 5302214667) (lf 1022421579084578838) (lf 5302214667) (lf 5302214667)) (node (lf 57731273252903) (lf 1044913185855340558) (lf 57731273252903) (lf 57731273252903)) (node (lf 3244349) (lf 999890383050080294) (lf 3244349) (lf 3244349)))) (node (node (node (lf 25840603766799) (lf 3416479) (lf 8560226106682844512324) (lf 25840603766799)) (node (lf 131954281685164) (lf 8855473085556978401338) (lf 131954281685164) (lf 131954281685164)) (node (lf 6107603027) (lf 124808529051708) (lf 6107603027) (lf 6107603027)) (node (lf 17114718415) (lf 693636810013884438) (lf 17114718415) (lf 17114718415))) (node (node (lf 5972893717) (lf 1144031961552699422) (lf 5972893717) (lf 5972893717)) (node (lf 1126004372998013082) (lf 1026933973060452430) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 9076798001593970114710) (lf 7010456379322219577356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 7969714100451206758426) (lf 17114783959) (lf 17114783959))) (node (node (lf 1573025) (lf 131952938975276) (lf 1573025) (lf 1573025)) (node (lf 13624729795) (lf 1022407284762116108) (lf 13624729795) (lf 13624729795)) (node (lf 140202699612367) (lf 8191029986742780477454) (lf 140202699612367) (lf 140202699612367)) (node (lf 3277079) (lf 8191210140623480274976) (lf 3277079) (lf 3277079))) (node (node (lf 33538393350181) (lf 918833288352202804) (lf 33538393350181) (lf 33538393350181)) (node (lf 51132458639373) (lf 1022431474957811738) (lf 51132458639373) (lf 51132458639373)) (node (lf 1621357445551800360) (lf 5903633724897170210836) (lf 1621357445551800360) (lf 1621357445551800360)) (node (lf 3375437) (lf 936845484885508144) (lf 3375437) (lf 3375437)))))) (node (node (node (node (node (lf 548869) (lf 3408207) (lf 7674701315354766327856) (lf 548869)) (node (lf 90673421238059478307651620) (lf 8855401024664405458996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 114912724082885) (lf 1022407286104293408) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175145189) (lf 7010438369321756573716) (lf 16175145189) (lf 16175145189))) (node (node (lf 113811198697611) (lf 3383707) (lf 8191327260602071187536) (lf 113811198697611)) (node (lf 3691405347) (lf 12483264570) (lf 3691405347) (lf 3691405347)) (node (lf 14698586323) (lf 124809334456380) (lf 14698586323) (lf 14698586323)) (node (lf 7584161873) (lf 8117261029244364079126) (lf 7584161873) (lf 7584161873))) (node (node (lf 50029859659795) (lf 1144034160575987742) (lf 50029859659795) (lf 50029859659795)) (node (lf 68723839311931) (lf 13825441870) (lf 68723839311931) (lf 68723839311931)) (node (lf 14564384981) (lf 7674566187574735667212) (lf 14564384981) (lf 14564384981)) (node (lf 1007707) (lf 8117315074638915878938) (lf 1007707) (lf 1007707))) (node (node (lf 11476983971) (lf 810743594062610478) (lf 11476983971) (lf 11476983971)) (node (lf 55531042086981) (lf 1022421578413490188) (lf 55531042086981) (lf 55531042086981)) (node (lf 139652943757518) (lf 7010456380421731205134) (lf 139652943757518) (lf 139652943757518)) (node (lf 3440927) (lf 7674737335355692335136) (lf 3440927) (lf 3440927)))) (node (node (node (lf 106663500726410) (lf 3277145) (lf 999900278654730296) (lf 106663500726410)) (node (lf 34637904994343) (lf 102262903357494) (lf 34637904994343) (lf 34637904994343)) (node (lf 8707854109071898083468) (lf 1022413883442593828) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941675) (lf 6493992585651732906004) (lf 1941675) (lf 1941675))) (node (node (lf 1204243) (lf 1015813) (lf 1204243) (lf 1204243)) (node (lf 101716973740181) (lf 119859653066816) (lf 101716973740181) (lf 101716973740181)) (node (lf 102762974726248130400632900) (lf 1044959921273897028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 958547) (lf 7010510428015306260502) (lf 958547) (lf 958547))) (node (node (lf 10805797013) (lf 95669054717996) (lf 10805797013) (lf 10805797013)) (node (lf 35738356146207) (lf 8855419057754612645974) (lf 35738356146207) (lf 35738356146207)) (node (lf 9224371956933029675210) (lf 8560081960708442816524) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1148555360443678910) (lf 7969849208440028119066) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 125356406571173) (lf 9371810776238875213870) (lf 125356406571173) (lf 125356406571173)) (node (lf 12027664488512300269574) (lf 1022424877082640398) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 729169) (lf 8191075022739054264334) (lf 729169) (lf 729169)) (node (lf 3408175) (lf 828752495416639524) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1138699) (lf 3424615) (lf 990896377800671292) (lf 1138699)) (node (lf 96218744414351) (lf 16107044918) (lf 96218744414351) (lf 96218744414351)) (node (lf 122609573945487) (lf 1022421580158320678) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315693613) (lf 8117360107336654782484) (lf 7315693613) (lf 7315693613))) (node (node (lf 10182836929063844724740) (lf 1080962874132037662) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 34638307581975) (lf 8043735291414593568844) (lf 34638307581975) (lf 34638307581975)) (node (lf 9003002017000365523092) (lf 1044959923018727518) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2023603) (lf 855766396733718550) (lf 2023603) (lf 2023603))) (node (node (lf 18144022454287) (lf 94566321930284) (lf 18144022454287) (lf 18144022454287)) (node (lf 139650863194298) (lf 131956025983066) (lf 139650863194298) (lf 139650863194298)) (node (lf 121510733455565) (lf 8117459182130410602508) (lf 121510733455565) (lf 121510733455565)) (node (lf 3482023) (lf 7969741125347505913888) (lf 3482023) (lf 3482023))) (node (node (lf 3288670247) (lf 131953073193006) (lf 3288670247) (lf 3288670247)) (node (lf 1908933) (lf 1022425976996937748) (lf 1908933) (lf 1908933)) (node (lf 107598678076773038304280612) (lf 7674674275065304383502) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211577) (lf 8117360117232259432486) (lf 3211577) (lf 3211577)))) (node (node (node (lf 1155085) (lf 3391859) (lf 8117450202418946539582) (lf 1155085)) (node (lf 62125695672337) (lf 8855392020763685584954) (lf 62125695672337) (lf 62125695672337)) (node (lf 62127843434573) (lf 1022421581366280248) (lf 62127843434573) (lf 62127843434573)) (node (lf 7449927727) (lf 7674701299961603538964) (lf 7449927727) (lf 7449927727))) (node (node (lf 84023517546404981246148614) (lf 981896874993221662) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1531963) (lf 13691224140) (lf 1531963) (lf 1531963)) (node (lf 135804250415255) (lf 5903633720499123699724) (lf 135804250415255) (lf 135804250415255)) (node (lf 16443547829) (lf 8117540252421261557782) (lf 16443547829) (lf 16443547829))) (node (node (lf 52228882882575) (lf 113261241024556) (lf 52228882882575) (lf 52228882882575)) (node (lf 106115691389105) (lf 1144040757646032998) (lf 106115691389105) (lf 106115691389105)) (node (lf 52232909938767) (lf 5903633721598635327502) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162383) (lf 855771894291857440) (lf 3162383) (lf 3162383))) (node (node (lf 12550774955) (lf 7822284277342989189172) (lf 12550774955) (lf 12550774955)) (node (lf 13758980235) (lf 1044959918186889238) (lf 13758980235) (lf 13758980235)) (node (lf 128108608413863) (lf 8191210130727875624974) (lf 128108608413863) (lf 128108608413863)) (node (lf 3547567) (lf 8560145025396877279270) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 286731) (lf 3178833) (lf 7969876242132420296752) (lf 286731)) (node (lf 97318390292621) (lf 125356405981236) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793849485) (lf 124805307662368) (lf 121509793849485) (lf 121509793849485)) (node (lf 893003) (lf 8559964871516177481748) (lf 893003) (lf 893003))) (node (node (lf 13825851535) (lf 3506559) (lf 8560280160873489334360) (lf 13825851535)) (node (lf 12148170899) (lf 8043699256020504772672) (lf 12148170899) (lf 12148170899)) (node (lf 14430134467) (lf 1022424880303865918) (lf 14430134467) (lf 14430134467)) (node (lf 132507192074449) (lf 6789122477532624715798) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10404224882845061103626) (lf 15435874334) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 35738221977645) (lf 9371909876321398472788) (lf 35738221977645) (lf 35738221977645)) (node (lf 104576584825608357357961290) (lf 7674584201973245181964) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 2056379) (lf 8560081968405024210970) (lf 2056379) (lf 2056379))) (node (node (lf 55528894341157) (lf 9371756733043346669614) (lf 55528894341157) (lf 55528894341157)) (node (lf 11953940565911115702276) (lf 1022435872064864268) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 6376071249) (lf 8117261024846317568014) (lf 6376071249) (lf 6376071249)) (node (lf 3178785) (lf 8191291205416773091360) (lf 3178785) (lf 3178785)))) (node (node (node (lf 565253) (lf 3473755) (lf 8560145035292481929272) (lf 565253)) (node (lf 91277957943850287122169894) (lf 112158508154934) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52232238784527) (lf 1022421580024102948) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859787) (lf 7674584206371291693076) (lf 1859787) (lf 1859787))) (node (node (lf 3422773267) (lf 963864884028997662) (lf 3422773267) (lf 3422773267)) (node (lf 134702322458773) (lf 126456722931776) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311307530389) (lf 1022435876628267088) (lf 119311307530389) (lf 119311307530389)) (node (lf 974899) (lf 792716001816215574) (lf 974899) (lf 974899))) (node (node (lf 14832328853) (lf 6862999537914772619308) (lf 14832328853) (lf 14832328853)) (node (lf 34638576082975) (lf 8486529212276024311894) (lf 34638576082975) (lf 34638576082975)) (node (lf 9224371956382669815962) (lf 8560117989505461846028) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1040509) (lf 7969876230037792391194) (lf 1040509) (lf 1040509))) (node (node (lf 56628003266595) (lf 8855364992568851546158) (lf 56628003266595) (lf 56628003266595)) (node (lf 13893165251) (lf 972855591482097678) (lf 13893165251) (lf 13893165251)) (node (lf 12986931216839938277408) (lf 747675607495917582) (lf 12986931216839938277408) (lf 12986931216839938277408)) (node (lf 3522863) (lf 8191183121224739258404) (lf 3522863) (lf 3522863)))) (node (node (node (lf 5033271307) (lf 3178857) (lf 972886377069330492) (lf 5033271307)) (node (lf 7010555477762724118670) (lf 105565599039546) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 122609439694991) (lf 1022439172344627238) (lf 122609439694991) (lf 122609439694991)) (node (lf 16175177957) (lf 7674674278363839266836) (lf 16175177957) (lf 16175177957))) (node (node (lf 10182981059645284720644) (lf 442398) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 1515577) (lf 8855401037858544992332) (lf 1515577) (lf 1515577)) (node (lf 52232775720983) (lf 6789041407241773760524) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859795) (lf 999881586957058070) (lf 1859795) (lf 1859795))) (node (node (lf 34636831121431) (lf 9371783753541599313964) (lf 34636831121431) (lf 34636831121431)) (node (lf 4362592305) (lf 139652607492186) (lf 4362592305) (lf 4362592305)) (node (lf 121510666338508) (lf 8117540246923703418892) (lf 121510666338508) (lf 121510666338508)) (node (lf 3178761) (lf 792721499374354464) (lf 3178761) (lf 3178761))) (node (node (lf 3825541157) (lf 139649654702126) (lf 3825541157) (lf 3825541157)) (node (lf 1044953874766020804) (lf 1022439171136667668) (lf 1044953874766020804) (lf 1044953874766020804)) (node (lf 130307497435301) (lf 8560117990604973473806) (lf 130307497435301) (lf 130307497435301)) (node (lf 3359035) (lf 7674674288259443916838) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9887797121270329483268) (lf 3539315) (lf 8117504245614475083838) (lf 9887797121270329483268)) (node (lf 106114751783085) (lf 117660227125306) (lf 106114751783085) (lf 106114751783085)) (node (lf 12396716465226540220432) (lf 124807320944700) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175194343) (lf 8560172037099036901396) (lf 16175194343) (lf 16175194343))) (node (node (lf 14362534034) (lf 981897974504865822) (lf 14362534034) (lf 14362534034)) (node (lf 94905178124558541550600218) (lf 116562057658446) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 135804653068439) (lf 7010438364923710062604) (lf 135804653068439) (lf 135804653068439)) (node (lf 8523800679) (lf 8560289131788860375062) (lf 8523800679) (lf 8523800679))) (node (node (lf 86441664369572614550798350) (lf 117659287601196) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 106115624272048) (lf 17046683772) (lf 106115624272048) (lf 106115624272048)) (node (lf 69825364451359) (lf 675618013457858574) (lf 69825364451359) (lf 69825364451359)) (node (lf 3195157) (lf 990879885126238240) (lf 3195157) (lf 3195157))) (node (node (lf 11745452171) (lf 105565196386356) (lf 11745452171) (lf 11745452171)) (node (lf 14698504387) (lf 1022408385213284378) (lf 14698504387) (lf 14698504387)) (node (lf 8781695141208057757862) (lf 8117504219226196017166) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3260741) (lf 828759092486406192) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 548899) (lf 3490133) (lf 8191291214212866113584) (lf 548899)) (node (lf 130304007577741) (lf 9371981916323250487348) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306155323533) (lf 1022425977802244128) (lf 130306155323533) (lf 130306155323533)) (node (lf 811083) (lf 7674539170375017906196) (lf 811083) (lf 811083))) (node (node (lf 3288473615) (lf 1080966172666970117) (lf 3288473615) (lf 3288473615)) (node (lf 1482805) (lf 8855365002464456196160) (lf 1482805) (lf 1482805)) (node (lf 8043744303020015894674) (lf 1022439173955239998) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 132506789224625) (lf 7674566193072293806102) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12550627475) (lf 131949717749790) (lf 12550627475) (lf 12550627475)) (node (lf 11658630518499585720364) (lf 125358553464916) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 104576584825607806998102042) (lf 7969741114352389636108) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 8389369917) (lf 8191183115727181119514) (lf 8389369917) (lf 8389369917))) (node (node (lf 99517413499043) (lf 1144009971319881774) (lf 99517413499043) (lf 99517413499043)) (node (lf 14295867589) (lf 1022399588314824718) (lf 14295867589) (lf 14295867589)) (node (lf 6376005665) (lf 6789122473134578204686) (lf 6376005665) (lf 6376005665)) (node (lf 3178789) (lf 8191345248612301635616) (lf 3178789) (lf 3178789)))) (node (node (node (lf 581639) (lf 3375457) (lf 8117540271112959230008) (lf 581639)) (node (lf 97318524510375) (lf 14227767350) (lf 97318524510375) (lf 97318524510375)) (node (lf 100949364644900102929465358) (lf 1022435873675477028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023323630321834) (lf 747678906030800916) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14161191059) (lf 810743593928343582) (lf 14161191059) (lf 14161191059)) (node (lf 9002839869819446395028) (lf 1080969472007602240) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 134705007239381) (lf 1044959922079203408) (lf 134705007239381) (lf 134705007239381)) (node (lf 111830139851395718072385586) (lf 8560081966206000955414) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832377997) (lf 7822230229749414133804) (lf 14832377997) (lf 14832377997)) (node (lf 69823216672815) (lf 1035945570361720918) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389369947) (lf 990868890009960460) (lf 8389369947) (lf 8389369947)) (node (lf 8389533761) (lf 8191327230915257237530) (lf 8389533761) (lf 8389533761))) (node (node (lf 88859811120685952419553286) (lf 8855401021365870575662) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 127008023109831) (lf 1022405086275698708) (lf 127008023109831) (lf 127008023109831)) (node (lf 811043) (lf 8117315068041846112270) (lf 811043) (lf 811043)) (node (lf 3424565) (lf 990882084149493796) (lf 3424565) (lf 3424565)))) (node (node (node (lf 11476770955) (lf 3391851) (lf 999913472794427452) (lf 11476770955)) (node (lf 8781505959783715618958) (lf 7822338323837052616762) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 8781650092566125297862) (lf 138000520937520) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 855765297222090772) (lf 15906676909) (lf 15906676909))) (node (node (lf 14295670933) (lf 12482723870) (lf 14295670933) (lf 14295670933)) (node (lf 94298575369917379513745432) (lf 9371927886321861476428) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 103367511432038939215151126) (lf 8559928838321111941132) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 7969849206241004863510) (lf 2007157) (lf 2007157))) (node (node (lf 52231030448159) (lf 105564659515436) (lf 52231030448159) (lf 52231030448159)) (node (lf 35738221944865) (lf 9371981942711529554020) (lf 35738221944865) (lf 35738221944865)) (node (lf 8523604059) (lf 666610814203101198) (lf 8523604059) (lf 8523604059)) (node (lf 3293449) (lf 8560081971703559094304) (lf 3293449) (lf 3293449))) (node (node (lf 7046897705) (lf 98964368441396) (lf 7046897705) (lf 7046897705)) (node (lf 5167996939) (lf 1022418280549646358) (lf 5167996939) (lf 5167996939)) (node (lf 9003056068993060733092) (lf 972855590743670798) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3506491) (lf 936839987327369254) (lf 3506491) (lf 3506491)))) (node (node (node (lf 13758734477) (lf 3219847) (lf 8191327250706466537534) (lf 13758734477)) (node (lf 105564995961004) (lf 125356808634426) (lf 105564995961004) (lf 105564995961004)) (node (lf 131955422773452) (lf 124807723647036) (lf 131955422773452) (lf 131955422773452)) (node (lf 17114718439) (lf 5903651740395191353366) (lf 17114718439) (lf 17114718439))) (node (node (lf 5972893719) (lf 116556554731550) (lf 5972893719) (lf 5972893719)) (node (lf 105015911211163) (lf 119860592590926) (lf 105015911211163) (lf 105015911211163)) (node (lf 9076798002144061571222) (lf 8191029985643268849676) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 7986798647) (lf 7010483408616565243930) (lf 7986798647) (lf 7986798647))) (node (node (lf 2214846489) (lf 125355869110316) (lf 2214846489) (lf 2214846489)) (node (lf 4765294659) (lf 1022399588180606988) (lf 4765294659) (lf 4765294659)) (node (lf 69825364353055) (lf 7674521152677973508110) (lf 69825364353055) (lf 69825364353055)) (node (lf 3326229) (lf 7674701306558673305632) (lf 3326229) (lf 3326229))) (node (node (lf 1417261) (lf 8043699249423435006004) (lf 1417261) (lf 1417261)) (node (lf 51132727140421) (lf 1130507970409906202) (lf 51132727140421) (lf 51132727140421)) (node (lf 62129454243941) (lf 8560262105793049591822) (lf 62129454243941) (lf 62129454243941)) (node (lf 3260743) (lf 855780690384879664) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597579) (lf 3473751) (lf 855785088431390776) (lf 1597579)) (node (lf 1062946280693907596) (lf 12080611380) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8117504253868195217548) (lf 1022439171941974048) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958125) (lf 7674566191972782178324) (lf 1958125) (lf 1958125))) (node (node (lf 5435957261) (lf 105561438289927) (lf 5435957261) (lf 5435957261)) (node (lf 33538661720085) (lf 116561118134336) (lf 33538661720085) (lf 33538661720085)) (node (lf 51133264076821) (lf 1022431477776384068) (lf 51133264076821) (lf 51133264076821)) (node (lf 1085498367919390896) (lf 8560009908611962896406) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14698373275) (lf 139646433460254) (lf 14698373275) (lf 14698373275)) (node (lf 35738356244535) (lf 1080980467123880020) (lf 35738356244535) (lf 35738356244535)) (node (lf 121510733373595) (lf 7674638245168773726220) (lf 121510733373595) (lf 121510733373595)) (node (lf 115457101795695841518534718) (lf 990876586591354906) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 98967590576290) (lf 9371783754641110941742) (lf 98967590576290) (lf 98967590576290)) (node (lf 1026937276964839618) (lf 1022408384407977998) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 6241853473) (lf 7305631307199385174030) (lf 6241853473) (lf 6241853473)) (node (lf 3162407) (lf 792723698397610020) (lf 3162407) (lf 3162407)))) (node (node (node (lf 204817) (lf 3424613) (lf 882809985133166652) (lf 204817)) (node (lf 97318524477583) (lf 119855089664054) (lf 97318524477583) (lf 97318524477583)) (node (lf 122609573945547) (lf 1022413883576811558) (lf 122609573945547) (lf 122609573945547)) (node (lf 7584194637) (lf 8560036929110215540756) (lf 7584194637) (lf 7584194637))) (node (node (lf 12013756563) (lf 95665833492510) (lf 12013756563) (lf 12013756563)) (node (lf 34638441930775) (lf 1144019866925105216) (lf 34638441930775) (lf 34638441930775)) (node (lf 9003002018649834406084) (lf 1022439175700070488) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007251) (lf 7969822184643240591382) (lf 2007251) (lf 2007251))) (node (node (lf 120957017735308) (lf 810742499248603180) (lf 120957017735308) (lf 120957017735308)) (node (lf 140200686117051) (lf 139652339056726) (lf 140200686117051) (lf 140200686117051)) (node (lf 6241820749) (lf 8560145011103226118156) (lf 6241820749) (lf 6241820749)) (node (lf 3195139) (lf 7010501426313609642016) (lf 3195139) (lf 3195139))) (node (node (lf 15436406946) (lf 125356003328046) (lf 15436406946) (lf 15436406946)) (node (lf 1777863) (lf 81370504724500) (lf 1777863) (lf 1777863)) (node (lf 1859747) (lf 8191147080333092323342) (lf 1859747) (lf 1859747)) (node (lf 3473719) (lf 8117540260117842952228) (lf 3473719) (lf 3473719)))) (node (node (node (lf 13624270987) (lf 3539307) (lf 1044953867785797692) (lf 13624270987)) (node (lf 62125695688749) (lf 8412643141396086767674) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781650092566125265038) (lf 1022439173015715888) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7584211023) (lf 990873288056471572) (lf 7584211023) (lf 7584211023))) (node (node (lf 47830836371475) (lf 105561438289950) (lf 47830836371475) (lf 47830836371475)) (node (lf 12886417588) (lf 8855473095452583051340) (lf 12886417588) (lf 12886417588)) (node (lf 119311441748119) (lf 7231790286609372577804) (lf 119311441748119) (lf 119311441748119)) (node (lf 7852564565) (lf 7969876227838769135638) (lf 7852564565) (lf 7852564565))) (node (node (lf 34636696870927) (lf 8043699245025388494892) (lf 34636696870927) (lf 34636696870927)) (node (lf 4362543153) (lf 131956831289446) (lf 4362543153) (lf 4362543153)) (node (lf 6376054815) (lf 8117234003248553295886) (lf 6376054815) (lf 6376054815)) (node (lf 3244301) (lf 7969822190140798730272) (lf 3244301) (lf 3244301))) (node (node (lf 3959808043) (lf 102266661453876) (lf 3959808043) (lf 3959808043)) (node (lf 6107521091) (lf 1022424877619511318) (lf 6107521091) (lf 6107521091)) (node (lf 108203214782563847118798918) (lf 7305766415188206534670) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3277117) (lf 1044926379994873894) (lf 3277117) (lf 3277117)))) (node (node (node (lf 43432789811215) (lf 3441021) (lf 8117540277710028996676) (lf 43432789811215)) (node (lf 1466419) (lf 126456320278586) (lf 1466419) (lf 1466419)) (node (lf 6107619411) (lf 118753900298300) (lf 6107619411) (lf 6107619411)) (node (lf 17114718383) (lf 7010456384819777716246) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825475609) (lf 1026940568519524382) (lf 3825475609) (lf 3825475609)) (node (lf 1126002723126591642) (lf 126457662455886) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1777753) (lf 7674539165976971395084) (lf 1777753) (lf 1777753)) (node (lf 16577781975) (lf 8117288053041151606810) (lf 16577781975) (lf 16577781975))) (node (node (lf 2617548835) (lf 1080958476891324460) (lf 2617548835) (lf 2617548835)) (node (lf 14161600707) (lf 1022408384273760268) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 8559964868217642598414) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326231) (lf 8560145022098342395936) (lf 3326231) (lf 3326231))) (node (node (lf 26941055082509) (lf 113261777895476) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 1022438072027676698) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1621357445551783976) (lf 6051207677487115059220) (lf 1621357445551783976) (lf 1621357445551783976)) (node (lf 3391821) (lf 972874282441343024) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 90119) (lf 3440975) (lf 8117423173124600873008) (lf 90119)) (node (lf 90673421238059478307651596) (lf 117659824472116) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 121510062301387) (lf 1022408385615937568) (lf 121510062301387) (lf 121510062301387)) (node (lf 131957033582820) (lf 7231799298206673846292) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 11678113930) (lf 3408255) (lf 8560280156475442823248) (lf 11678113930)) (node (lf 3691405331) (lf 139650460008506) (lf 3691405331) (lf 3691405331)) (node (lf 14295916739) (lf 122052435230780) (lf 14295916739) (lf 14295916739)) (node (lf 7584161841) (lf 8191048005539336503318) (lf 7584161841) (lf 7584161841))) (node (node (lf 32437673615371) (lf 1035953265466703902) (lf 32437673615371) (lf 32437673615371)) (node (lf 33539064504365) (lf 139651802185806) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564376788) (lf 8117288045344570212364) (lf 14564376788) (lf 14564376788)) (node (lf 1007675) (lf 792718200839471130) (lf 1007675) (lf 1007675))) (node (node (lf 12013854883) (lf 8855247898978539700270) (lf 12013854883) (lf 12013854883)) (node (lf 11953868503918561476612) (lf 1022424876948422668) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 6376104017) (lf 7231817309306648477710) (lf 6376104017) (lf 6376104017)) (node (lf 3473695) (lf 8560181050895361425440) (lf 3473695) (lf 3473695)))) (node (node (node (lf 106501) (lf 3359067) (lf 1044936275599523896) (lf 106501)) (node (lf 26941189316623) (lf 12885426230) (lf 26941189316623) (lf 26941189316623)) (node (lf 1695823) (lf 1022418281489170468) (lf 1695823) (lf 1695823)) (node (lf 1958115) (lf 738671706776043540) (lf 1958115) (lf 1958115))) (node (node (lf 1543675923) (lf 1015815) (lf 1543675923) (lf 1543675923)) (node (lf 101716973625493) (lf 981890280205271104) (lf 101716973625493) (lf 101716973625493)) (node (lf 102762974726248130400632852) (lf 1022438074980466758) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 958515) (lf 7674593214670058078230) (lf 958515) (lf 958515))) (node (node (lf 10805797005) (lf 783720901484331052) (lf 10805797005) (lf 10805797005)) (node (lf 34638576148527) (lf 119861129461846) (lf 34638576148527) (lf 34638576148527)) (node (lf 9224371956933029675162) (lf 828739301277106188) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1148555360443547838) (lf 8117423161029972967450) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 1368103) (lf 7600977388355065577518) (lf 1368103) (lf 1368103)) (node (lf 12027736546106338197510) (lf 1022425976594284558) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 5973352481) (lf 8560009904213916385294) (lf 5973352481) (lf 5973352481)) (node (lf 3440943) (lf 7010591500505180471332) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1006739467) (lf 3457383) (lf 999903577189630012) (lf 1006739467)) (node (lf 105015105904783) (lf 1015862) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405666967695) (lf 1022424878693253158) (lf 131405666967695) (lf 131405666967695)) (node (lf 8389501005) (lf 8560081965106489327636) (lf 8389501005) (lf 8389501005))) (node (node (lf 10182981044251920580612) (lf 12080021534) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 93696104730989123407855654) (lf 116561923440716) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9003002018649834291348) (lf 5903597691702104670220) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 2056419) (lf 891795194289553430) (lf 2056419) (lf 2056419))) (node (node (lf 34636831121435) (lf 7084387488397454164012) (lf 34636831121435) (lf 34636831121435)) (node (lf 139650863194286) (lf 1080983765658763354) (lf 139650863194286) (lf 139650863194286)) (node (lf 14832853205) (lf 7969930265536739541004) (lf 14832853205) (lf 14832853205)) (node (lf 3514795) (lf 8191102054232423186464) (lf 3514795) (lf 3514795))) (node (node (lf 3825541159) (lf 1080959576402952238) (lf 3825541159) (lf 3825541159)) (node (lf 1777873) (lf 1022431474555158548) (lf 1777873) (lf 1777873)) (node (lf 107598678076771388835266596) (lf 7969822180245194080270) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3227961) (lf 8560081975002093977638) (lf 3227961) (lf 3227961)))) (node (node (node (lf 42334217707533) (lf 3424627) (lf 7674737351848366751806) (lf 42334217707533)) (node (lf 91880723694654925561987088) (lf 116560715481146) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 7583965263) (lf 1022424879901212728) (lf 7583965263) (lf 7583965263)) (node (lf 8523735119) (lf 7969849205141493235732) (lf 8523735119) (lf 8523735119))) (node (node (lf 1237138) (lf 13690830878) (lf 1237138) (lf 1237138)) (node (lf 34638710399003) (lf 139651667968076) (lf 34638710399003) (lf 34638710399003)) (node (lf 122609976631495) (lf 6051207673089068548108) (lf 122609976631495) (lf 122609976631495)) (node (lf 16443416757) (lf 8191327228716233981974) (lf 16443416757) (lf 16443416757))) (node (node (lf 52231030431767) (lf 927836089560449068) (lf 52231030431767) (lf 52231030431767)) (node (lf 106115691389089) (lf 16107143280) (lf 106115691389089) (lf 106115691389089)) (node (lf 52232909938719) (lf 6124994650483552600078) (lf 52232909938719) (lf 52232909938719)) (node (lf 3211535) (lf 891800691847692320) (lf 3211535) (lf 3211535))) (node (node (lf 11611234443) (lf 8043645206227906461748) (lf 11611234443) (lf 11611234443)) (node (lf 13893198019) (lf 1022405086678351898) (lf 13893198019) (lf 13893198019)) (node (lf 135805189808295) (lf 8560145012202737745934) (lf 135805189808295) (lf 135805189808295)) (node (lf 3178821) (lf 7969930279830390702118) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 548875) (lf 3391829) (lf 8117450194722365145136) (lf 548875)) (node (lf 95119232770189) (lf 1026919679409291316) (lf 95119232770189) (lf 95119232770189)) (node (lf 130306155323589) (lf 1022421579755667488) (lf 130306155323589) (lf 130306155323589)) (node (lf 892971) (lf 6125012668180596998164) (lf 892971) (lf 892971))) (node (node (lf 113261375774858) (lf 3539327) (lf 113261375774858) (lf 113261375774858)) (node (lf 12550824099) (lf 8855355995265201438784) (lf 12550824099) (lf 12550824099)) (node (lf 14430134419) (lf 1022431477373730878) (lf 14430134419) (lf 14430134419)) (node (lf 132507191877809) (lf 720658407778156566) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10404368998033136959498) (lf 126452159528990) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 68723839311925) (lf 8412697198885266473044) (lf 68723839311925) (lf 68723839311925)) (node (lf 104576584825608357357961242) (lf 7969732107153134878732) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8389566557) (lf 828746997858500634) (lf 8389566557) (lf 8389566557))) (node (node (lf 88253503491431971867082756) (lf 837765192095285294) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 14295802051) (lf 1022438071088152588) (lf 14295802051) (lf 14295802051)) (node (lf 778329) (lf 8191048001141289992206) (lf 778329) (lf 778329)) (node (lf 3211553) (lf 8560226086891635212320) (lf 3211553) (lf 3211553)))) (node (node (node (lf 122887) (lf 3490139) (lf 7674737348549831868472) (lf 122887)) (node (lf 91277957943850287122169870) (lf 1144026463994478646) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 43435743043599) (lf 1022424878559035428) (lf 43435743043599) (lf 43435743043599)) (node (lf 1859755) (lf 8117306064141126238228) (lf 1859755) (lf 1859755))) (node (node (lf 10134659219) (lf 1035922479140667422) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 1035933475733815360) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 121510330785989) (lf 990906273875329104) (lf 121510330785989) (lf 121510330785989)) (node (lf 811091) (lf 7674638250666331865110) (lf 811091) (lf 811091))) (node (node (lf 14832328845) (lf 7084360466799689891884) (lf 14832328845) (lf 14832328845)) (node (lf 69823216705583) (lf 125358687682646) (lf 69823216705583) (lf 69823216705583)) (node (lf 1810525) (lf 855760899175579660) (lf 1810525) (lf 1810525)) (node (lf 1040497) (lf 7969930273233320935450) (lf 1040497) (lf 1040497))) (node (node (lf 56628540203047) (lf 113261375242286) (lf 56628540203047) (lf 56628540203047)) (node (lf 14430036163) (lf 1022438071222370318) (lf 14430036163) (lf 14430036163)) (node (lf 827491) (lf 7010510423617259749390) (lf 827491) (lf 827491)) (node (lf 3211569) (lf 855774093315112996) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1812062219) (lf 3228009) (lf 999907975236206652) (lf 1812062219)) (node (lf 8781505959783715651750) (lf 864793391358541882) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609439662223) (lf 1044959919260631078) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175177933) (lf 7969822183543728963604) (lf 16175177933) (lf 16175177933))) (node (node (lf 12147925139) (lf 8321941534) (lf 12147925139) (lf 12147925139)) (node (lf 35737953558581) (lf 117661435084876) (lf 35737953558581) (lf 35737953558581)) (node (lf 48934106488855) (lf 639588116927201292) (lf 48934106488855) (lf 48934106488855)) (node (lf 1859763) (lf 1044917583901851670) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165847) (lf 8043645201829859950636) (lf 52229017165847) (lf 52229017165847)) (node (lf 35738222010417) (lf 1144034160576266330) (lf 35738222010417) (lf 35738222010417)) (node (lf 1826911) (lf 8560280119092047478796) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 7674638256163890004000) (lf 3211529) (lf 3211529))) (node (node (lf 7046766629) (lf 1144009971320455214) (lf 7046766629) (lf 7046766629)) (node (lf 1663051) (lf 1044959918052671508) (lf 1663051) (lf 1663051)) (node (lf 9003074085041039229124) (lf 855761998687207438) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3391803) (lf 8117396146029278461990) (lf 3391803) (lf 3391803)))) (node (node (node (lf 11610988683) (lf 3252619) (lf 8191291221909447508030) (lf 11610988683)) (node (lf 132503030849709) (lf 963872583160873018) (lf 132503030849709) (lf 132503030849709)) (node (lf 132505178595533) (lf 104461859536956) (lf 132505178595533) (lf 132505178595533)) (node (lf 17114734831) (lf 8191291198819703324692) (lf 17114734831) (lf 17114734831))) (node (node (lf 1677910037) (lf 13825064990) (lf 1677910037) (lf 1677910037)) (node (lf 94905178115550791936065562) (lf 954876379022393422) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 135804116066455) (lf 7674521151578461880332) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523800663) (lf 6493974574551758274586) (lf 8523800663) (lf 8523800663))) (node (node (lf 86441664369572614550765582) (lf 963864886579478572) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 106115624272032) (lf 16845135932) (lf 106115624272032) (lf 106115624272032)) (node (lf 69825364418639) (lf 7010438366023221690382) (lf 69825364418639) (lf 69825364418639)) (node (lf 3227925) (lf 999887084515196960) (lf 3227925) (lf 3227925))) (node (node (lf 12550758563) (lf 864790092823658548) (lf 12550758563) (lf 12550758563)) (node (lf 14698504331) (lf 84669039607834) (lf 14698504331) (lf 14698504331)) (node (lf 9076843046387410583718) (lf 8560226076996030562318) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3342661) (lf 7674674293757002055728) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359063) (lf 8560226095687728234544) (lf 77978150488493595035746308)) (node (lf 130303739076749) (lf 131953475846196) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 1022431475360464928) (lf 130305886822541) (lf 130305886822541)) (node (lf 811051) (lf 8559982885914686996500) (lf 811051) (lf 811051))) (node (node (lf 5435957263) (lf 1080966172666970119) (lf 5435957263) (lf 5435957263)) (node (lf 33538930286629) (lf 113262583201856) (lf 33538930286629) (lf 33538930286629)) (node (lf 1744981) (lf 1130525565012131902) (lf 1744981) (lf 1744981)) (node (lf 1085498367919587536) (lf 7969714098252183502870) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 14698111123) (lf 1144046255204073502) (lf 14698111123) (lf 14698111123)) (node (lf 11658900736126696767540) (lf 1026937271595335764) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 122610379350227) (lf 8117315066942334484492) (lf 122610379350227) (lf 122610379350227)) (node (lf 114852565098911132447113276) (lf 8560117997202043240474) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 125905692565667) (lf 8855274920576303972398) (lf 125905692565667) (lf 125905692565667)) (node (lf 15369609413) (lf 1022401787338113038) (lf 15369609413) (lf 15369609413)) (node (lf 778273) (lf 720654009731645454) (lf 778273) (lf 778273)) (node (lf 3195173) (lf 8560289137286418513952) (lf 3195173) (lf 3195173)))) (node (node (node (lf 204807) (lf 3440993) (lf 8560262128882793775160) (lf 204807)) (node (lf 105015240155307) (lf 116556554731574) (lf 105015240155307) (lf 105015240155307)) (node (lf 100949364644900102929432590) (lf 1022438072698765348) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1941613) (lf 7010510426915794632724) (lf 1941613) (lf 1941613))) (node (node (lf 10403111059) (lf 837765192095219742) (lf 10403111059) (lf 10403111059)) (node (lf 1098977826827436180) (lf 9372026958916594040896) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 121510599237781) (lf 1130531063778312272) (lf 121510599237781) (lf 121510599237781)) (node (lf 2023669) (lf 828744798835245078) (lf 2023669) (lf 2023669))) (node (node (lf 14832279693) (lf 7896017206044386557996) (lf 14832279693) (lf 14832279693)) (node (lf 69823216672799) (lf 131955757547606) (lf 69823216672799) (lf 69823216672799)) (node (lf 51133398294605) (lf 999876089398919180) (lf 51133398294605) (lf 51133398294605)) (node (lf 1024065) (lf 8191345245313766752282) (lf 1024065) (lf 1024065))) (node (node (lf 127005338427555) (lf 117659421818926) (lf 127005338427555) (lf 127005338427555)) (node (lf 1035945575865442498) (lf 1022407285298987028) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1876195) (lf 792711603769704462) (lf 1876195) (lf 1876195)) (node (lf 3473717) (lf 999889283538452516) (lf 3473717) (lf 3473717)))) (node (node (node (lf 13624254603) (lf 3441003) (lf 1044949469739221052) (lf 13624254603)) (node (lf 8781505959233624260750) (lf 8855355991966666555450) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 8191291231262545068174) (lf 1022424879364341808) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906480301) (lf 882786895388966932) (lf 15906480301) (lf 15906480301))) (node (node (lf 116560313360530) (lf 102262903357470) (lf 116560313360530) (lf 116560313360530)) (node (lf 11511025036863824265240) (lf 8855464088253328293964) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103367511432038939215052822) (lf 5903624713299868942348) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389566565) (lf 8117423158830949711894) (lf 8389566565) (lf 8389566565))) (node (node (lf 17044242358287) (lf 864785694777147436) (lf 17044242358287) (lf 17044242358287)) (node (lf 4362575921) (lf 131956697071716) (lf 4362575921) (lf 4362575921)) (node (lf 6376087583) (lf 7010429358823966933006) (lf 6376087583) (lf 6376087583)) (node (lf 3326217) (lf 828750296393383968) (lf 3326217) (lf 3326217))) (node (node (lf 1400875) (lf 1144013269854765108) (lf 1400875) (lf 1400875)) (node (lf 5302214723) (lf 82470016352278) (lf 5302214723) (lf 5302214723)) (node (lf 9003074083391570215076) (lf 990869989521588238) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3522875) (lf 972868784883204134) (lf 3522875) (lf 3522875)))) (node (node (node (lf 112161729912970) (lf 3375485) (lf 8560262132181328658494) (lf 112161729912970)) (node (lf 131953275027628) (lf 1026922977944174650) (lf 131953275027628) (lf 131953275027628)) (node (lf 1728595) (lf 108858295500860) (lf 1728595) (lf 1728595)) (node (lf 16040911055) (lf 6493947550754970746902) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214797333) (lf 981902372551442462) (lf 2214797333) (lf 2214797333)) (node (lf 1126004372998078634) (lf 9371927887421373104206) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 9076770979996205891734) (lf 6125012663782550487052) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 7986667575) (lf 7231844337501482516506) (lf 7986667575) (lf 7986667575))) (node (node (lf 4362346527) (lf 126455380754476) (lf 4362346527) (lf 4362346527)) (node (lf 5570617411) (lf 1022401787203895308) (lf 5570617411) (lf 5570617411)) (node (lf 122610245099727) (lf 7969669057857863204878) (lf 122610245099727) (lf 122610245099727)) (node (lf 3162391) (lf 7969849211738563002400) (lf 3162391) (lf 3162391))) (node (node (lf 26941055131661) (lf 8412634130898297126964) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388872717) (lf 1022424877887946778) (lf 44535388872717) (lf 44535388872717)) (node (lf 13282160193960349040680) (lf 8191345238716696985614) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3293511) (lf 882802288551755824) (lf 3293511) (lf 3293511))))) (node (node (node (node (lf 1335443) (lf 3490135) (lf 936849882932019256) (lf 1335443)) (node (lf 1062944631225090188) (lf 139650057355316) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707800064226900869260) (lf 1130525562998865952) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941731) (lf 8191075026037589147668) (lf 1941731) (lf 1941731))) (node (node (lf 3288604689) (lf 15435874309) (lf 3288604689) (lf 3288604689)) (node (lf 93091568025198314593337380) (lf 8855401031261475225664) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48933972254741) (lf 1022435875822960708) (lf 48933972254741) (lf 48933972254741)) (node (lf 1085498367650955440) (lf 6789140491931134230550) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 120409073868947) (lf 6641611587432091074604) (lf 120409073868947) (lf 120409073868947)) (node (lf 35738356244511) (lf 14228095060) (lf 35738356244511) (lf 35738356244511)) (node (lf 122610245066955) (lf 7969786150348663422988) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310257855) (lf 999883785980313626) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 125355869642914) (lf 8855301942174068244526) (lf 125355869642914) (lf 125355869642914)) (node (lf 1630279) (lf 1022413881966198798) (lf 1630279) (lf 1630279)) (node (lf 761937) (lf 7674566188674247294990) (lf 761937) (lf 761937)) (node (lf 3211559) (lf 7969786163542802956324) (lf 3211559) (lf 3211559)))) (node (node (node (lf 335889) (lf 3457381) (lf 891817184522125372) (lf 335889)) (node (lf 105015240155279) (lf 1144034160575987766) (lf 105015240155279) (lf 105015240155279)) (node (lf 114912858300559) (lf 1022418281623388198) (lf 114912858300559) (lf 114912858300559)) (node (lf 7584194605) (lf 6789194534027151147028) (lf 7584194605) (lf 7584194605))) (node (node (lf 14161240211) (lf 1144009971319816222) (lf 14161240211) (lf 14161240211)) (node (lf 31339772698647) (lf 8412643151291691417676) (lf 31339772698647) (lf 31339772698647)) (node (lf 8117540287063797563540) (lf 1044959922616074328) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 2007219) (lf 8117396137233185439766) (lf 2007219) (lf 2007219))) (node (node (lf 120956615032972) (lf 9371756731943835041836) (lf 120956615032972) (lf 120956615032972)) (node (lf 140200686117039) (lf 125358956118106) (lf 140200686117039) (lf 140200686117039)) (node (lf 8389369941) (lf 7674728317161321299980) (lf 8389369941) (lf 8389369941)) (node (lf 3260675) (lf 6789149504627947126816) (lf 3260675) (lf 3260675))) (node (node (lf 15436464295) (lf 1026916380874407982) (lf 15436464295) (lf 15436464295)) (node (lf 1908935) (lf 124804502355988) (lf 1908935) (lf 1908935)) (node (lf 1876069) (lf 8560081961807954444302) (lf 1876069) (lf 1876069)) (node (lf 3506487) (lf 6789194543922755797030) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11476885643) (lf 3285391) (lf 999920069864292412) (lf 11476885643)) (node (lf 62126769446959) (lf 8855364999165921312826) (lf 62126769446959) (lf 62126769446959)) (node (lf 8781650092016033906830) (lf 1044959919931719728) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7584210991) (lf 999880487445430292) (lf 7584210991) (lf 7584210991))) (node (node (lf 47832447049751) (lf 1144019866924613662) (lf 47832447049751) (lf 47832447049751)) (node (lf 1515700) (lf 126457528238156) (lf 1515700) (lf 1515700)) (node (lf 135804653084887) (lf 7674512144379207122956) (lf 135804653084887) (lf 135804653084887)) (node (lf 7852564533) (lf 8191237156723686408214) (lf 7852564533) (lf 7852564533))) (node (node (lf 52228882915343) (lf 112161729380396) (lf 52228882915343) (lf 52228882915343)) (node (lf 4362543137) (lf 1080990362728530022) (lf 4362543137) (lf 4362543137)) (node (lf 8523604047) (lf 8191020979543525720078) (lf 8523604047) (lf 8523604047)) (node (lf 3260685) (lf 8117396142730743578656) (lf 3260685) (lf 3260685))) (node (node (lf 3154468875) (lf 837768495059386420) (lf 3154468875) (lf 3154468875)) (node (lf 13893214411) (lf 1022431474689376278) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118798886) (lf 7674701296663068655630) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3309885) (lf 7674701309857208188966) (lf 3309885) (lf 3309885)))) (node (node (node (lf 43433863667727) (lf 3473789) (lf 8191345268403510935620) (lf 43433863667727)) (node (lf 3691421747) (lf 131953878499386) (lf 3691421747) (lf 3691421747)) (node (lf 5839151123) (lf 124809065988156) (lf 5839151123) (lf 5839151123)) (node (lf 16040714415) (lf 7231817313704694988822) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972959257) (lf 1080983764853276702) (lf 5972959257) (lf 5972959257)) (node (lf 9224227823600260169882) (lf 1035941172315209806) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 5973401685) (lf 8117261023746805940236) (lf 5973401685) (lf 5973401685)) (node (lf 139654554501334) (lf 8191075029336124031002) (lf 139654554501334) (lf 139654554501334))) (node (node (lf 11208532131) (lf 11543740460) (lf 11208532131) (lf 11208532131)) (node (lf 14161633475) (lf 1022413881831981068) (lf 14161633475) (lf 14161633475)) (node (lf 122610177982670) (lf 5903651735997144842254) (lf 122610177982670) (lf 122610177982670)) (node (lf 3162395) (lf 7674728328156437577760) (lf 3162395) (lf 3162395))) (node (node (lf 33538393350157) (lf 927840487606960180) (lf 33538393350157) (lf 33538393350157)) (node (lf 100344827885064449117683724) (lf 1022439171539320858) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 132506789404901) (lf 6124994653782087483412) (lf 132506789404901) (lf 132506789404901)) (node (lf 3457357) (lf 990888681219260464) (lf 3457357) (lf 3457357)))))))
set_option maxRecDepth 524288 in
private def p32771 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x19c41ef845a9c3738746a8842b1c353a4e6f2906f085641a26cdcd9b1d26055c77b4efd9dfa3a640ab8da2a36f19c4237869ca36b16c433286f5035e177a8d9cfa51d420afc7cc47b78f6e1e8e43087a2a3630f6485051af835e3f2a854c1dd215146b612c822ca2170f3c885503da07a4122404c861101140f62e0903ca3571c1c0ee832705d144260ed8303221146a6315869ca34f3dd42d28f76a34b1ea43e950c5a18a1ad28d1c18d185546860e18c4ea32b4654021519f847208fc17f519d80864654036519b8cde1c928ccc66d0bd5276633982710d3121164228871100d20fe430883e8ea321bc3a88042928f08ec0dd477790e61dda432c87b10ca1ad2497c76d128e0c24497476d86160c4c4ec475b90ea1db2274c75b09d209aa8cbc93f061225328cad1910e9d2c4e05380e295932c4c298853315912c4e569853d16251eee43887ba90cf21c443386b48ecb21cc3b25193908e1f4a8c8c8750eb5463e85587b88f3321bc3cc518d83b60c2c176518b84de19cc12944c785da206c28a44bf897e1af426351898e1619ec1f4872b0d8614921bec1e703c600921bcc37d06f212f28c3c291051e0f92896c7090cfa44b28c2c7050506042c85b850f10371f5c3f288308f0b461421b85a50b56135c0b7881b10e21e128c2c807101221c4430881b0f0e135c2d4816ea3071c2437c86750e4945a637b9168a30313648bfc87110351f363e689dd0e8a287c31286210c3a287439b89ed067a458e8b18724a2fb1974232861b10aa10ca8bdc83910151f363e68a1ca20b1f943eb47cd8f9a24ec3289104a2f309b4127517784da094a4fcc7bd108f218442347cd8e0e0c2c3e6888510ee441431b864f0c9a27e450686d70a821c5a885c61b22161f4a3e6c7cd0616231c0ed89d322eb1c1c141832905d145ce8608876a2131c1c18e9108a2e311f42a8850ca2df1c1c08585570a2145b618f909e9007221440151118b6244428b5c62d0d9a14aa8b4c0df059517761d185dca24b0f8c24285450a55426e386909705fa426c147829122491dfe439877e8f271e4c3a9c7530085425e386863303de07c484b47c790de1f1a42ac85510f620123e5c8330f95459e23e84d4a2cb193c34b51638d8a0bda8b0c0df1d99457e339869c90b3216430d515d8cde1c8a89bc65107d244da891c673049d21e638686d1051e0a44891852c8e871d0c43c515b8e1a07ac19d82faa2b307ac31a51578736106a89ad1351035455635f86d10981454e38681eb068219f417b86c50e55453e32b914ea2a307948a7c0750439209e4428826a29b19a4863514b8e1a07c409082fca2931cdc4f651478cde1ca28a2c67121d5450e03f8de4a283037c76c50f7808643dc16c513f816e03b289ec4ff09a944ee2438489004913e606f8333035e3a92279c4f90d8613ca89cc1af1fc544de3388634a26b21c444443e787d60f9c01245e18b621782899c5b90cee0ed437e85f0a2630f7c88e512f8df61c8a896c3410e49214e2dc85bd03751d2e3a588530c3544ae30d822d10aa21ec3d2482f905e427486347478e8e20ba894c075043d449e43d8828a24b0fbc891c3ed00490f961f283e1004942fe85f8828a24301841bf80bf0049445e88b8888a23f16ec2de80248fff21843ff511d8cae43aa88dc47b0a6e14323e7c18703811eb62db865521d51d163968a1c885f16c43e787d30e861d143d2884310b208cc2f0842f0c351d263a487aca2331e9c88bc871108944560ee822ca227076412e822ca147428c30d511187461782887c71d21fa08b2886c61b105a442e4308858a2130a0c174510783ba0a0c17851058e66285a881c47909a5440641388850ff5406e3458685203543fe413888510ed1ea643087a8a1fb1ea4430888aa1f706e433c81bca1f306e433c90d6a1ef1f243a9c85f0ea50ae60bf81a0855f0abc35f82b8a1eb08ec0dc41138eda21d43c741118226002c08840b3816a02cc369403b807e00ec0248068a1e70a2417b50f189b6137c36950ef82fe067c0ce86e5056543b60bf819ea12743ac31a870b0245112622483b90776106a224c449212543ae38681e50c6943a60e281d31e91439e1a1867d068943962918634a1c7078432b90e187c618d2274c8750f5d139e27484e70da5437e343868b1f1d43762dc87090df21b4a3cbc8750f2d436e0bd90d986ce0dac7fa50d782fe06f286ac23b037d1fc643987f0a1a70bc40b890d18f9e21ec3c150cf8e02433428882eb104e1a9c3a588770e2d433638087cd0faa1d2c3a38877105e143c28886a50c1a1c5a865c67d067e1c92864c32d00fe05b2863c7030de20cdc38e4863a18e1c5c43b874b0f9a218c17486170d69431e305860f0d6a0ba4862c86710e21f42861c8010c361d1c42d50c1910a1f3285fc743110d42f623183d10801425684a852c9a5f40f469783f72081429e38690a6a1770a2415b45cf8b6e173a85cc70b07c614aa85bc10b05e142d606f816aa1671c2c245857707d21492858c70b091615dc1f4852ca15f16dc1cd85d6a15b221c855c87b0f9d42a614082e8a14f079417d50a58216077428786b305e1428e43d8854a1431c1423d85390a19427e382810b05d942763a3888ca13714ac36882fca13314f425250978a56425624884930049424e1bd83b6a12315641e883a30865423e0ee81db1249) (ReplayFast.packedGroup 6 0x1fc3358434a4ff0a0c175527da19a0baa93dc3330652265a93cc3d900fe14440b6878b106149de1ec916ea4eb11f4939c1dd10e949c61ef857ea4df1adc35f872524db18ac17b526b8cfa07ac4385269835e3f4a933c6e701aa1302932c6e70565498e14482b2a4c33b9c0a58df2a4bf1264433525d8eb61d3292dc19b24b319542eb525787c648d292ac11d2495494e18181db05d9494633f8634a49f0f0c262524d83ca0bda925c3e30a9214aa924c2890da5491e081915aa48b016c047524383ca43ca920c1ef247f07c489d523d832a086a91dc3b508a948e637c86750e4548de19d920aa46b195c03a8420a26b44d426a523380360a4a918c7470a1d48be08e82fca45b121425e522b830606728f5c11d213515162a283cb23d548a632184ff0dba11e429e8813870a12941fe87ff1025489e36b8641105a20fc2e2818b055d216e40f885aa44b19d437c83bd079617a2911c39f01b213da910c387243f1f84021521da3aa116290dc653072e173a90cc74710b5485e1c2919ea42b0164043521383ca0bf2908c3d908fa210c424912722f6207c28a843902ae1362907c25304aa07a40de520d89a645fc415520b83d60bda904d0ff0a211f5e19887d723b5481e14082eaa40b016404751eb8ca647aa3d9c74f0f6609a2894c6432251467e29b919f107143fe87f8716a407192438b4545890a15141cd84bca1330e1427f84790dba4262900c0e50eee1cfa8ffc6e30b9d455e3299156a3fb016404451fb8a660f4c42e51f98a8a47de2428524a3eb19f489751f38a66478a8f8c33f23df19f439451ed8ca61b8c8f5c39b0b9d21b6231886ca3c30f648f090a0a3d3202441651e78cf644ba8f2c47d0a76478e1e9850ca3c320b44048434a3bf11ec8ecc3d90a19467e2528811105546762d58436a31b02dc073518587a614428bec74f22e31ecc135516389e613c424780e6a2530e142e1511b8c821c5a889c4fd09ad443e0ee82f0a20f19ec39150d3900e45fc26950b783b220f222bc62908ad42a6433882b0a1d037606d80dd0e761cfa41cc3d310711e162b08784885f19ac21750a5804e4672263c707098d42561e8917ca1231c0c8874b138e0e434a442c32d2149218e380886290f7076c8ec487586524612439c70b2129177637985dc90e31c248b1486f8e0e42da436c66321211db6188876c90d71c348cf48698e0e42a2430c0311625217e383918c90bb1c148b848598cbe444a428c6572251213e193910690731c1488d42ed8e0e0bb22e1c5af0b85031601480c4832300ac0c841938056064a0c7c02b031d0e260168388870f00b41c3438b805a0e2a034c02700d101ae013806a80db009c03640e580620392071c03101c5038601880e0819300a40644081805e0202041c02f010506ce01981b2836300cc0d840cd805203321c6c02d071906d601981b4819700a406540c78052031a1d3c035074d0ea601a83a8874b00d41d243ab806a0eaa2efc5b10bbd1ff643d87fc901f21ec4074817910a205a00bc85f002d1fb642f87ec8f37217c3cd475f90be1d7a3fac85f0fe91fae437884e8fcb21bc3f5476f90de1dba3e0c7e50f811e2e3f2878a903f20e440f481590722052400c83910011e2641c8788907b218442c47b590e21ed2408c87110211fbe438883c8fc31f843f747f98fc21fe2419c83310a11f7e41987de8f6720cc3d947a190661e8239ec8750e791fa643a87e88fb321d43ec473b90e61cea3cec8730f391ad643686b490b721ac35a485790d21ad230dc85d0c351d5e42d861a8eab215c30d40438eae010a3a7c75500851d363a780428e7f1d3402140178e7e005a3a0c741002d1cf639e8016a3bb0e1432186dd0806019410f818b0b8d1f5e3eb87e5111e1c728edc56d0662042c17586b30e060bb430c86ad0c261c74443882990f620a428a42e98e0e0ba2178c70705e10bae38382ea85df1c1c17747178e021c5a38ec7030e39144638285108a2b1c1428a450d8e0a1432287c7050a1d144e38285128b8b16bc2e245c78b5e171a834c5bb20d1466e384919aa33316e48cc4ef788de3bda8dbc64f236d454632b9150a31707848c551478e12451a8aec70922b946262bd9188a25f1c2489750f38e1a43ca865c70921951c9e38487268e4b1c2439247298e121ca2391c7090e451cae384872a8a531c2c29445278e16149a17fc70d05fd14b6385852c8a4b1c2c292452b8e1614aa0c4c5bd03110e062dd83808be316e42f845d18b6e17422eac5b70ba917be2dc85ee8bdb16e42f645eb8b7217aa2f4c5b90bd10bde38682f685f31c3417c42fb8e1a0bea17ec70d05f9174e2db85d28baf16dc2eb51bf8e0246fa892c70b224945ae385916aa3b30c2c8eb485590aa186a8ebc10b219a427a39dc73b002d4756043805b04c7017431a425fa3aa097c4d1825d12ad097e12f8263124d475655a89c704b625f28e9c62f03e207bc36991d1891a123c01251cfa39e3da42d28f6aa39f16ac2d49050a39b18bc3168063223d472e7e08fed057e3ab28e4d1c91eae0d747a651c986be0d847f651c7804200641f851c5828204ec84ec05300ed202e3818667086a1c7484e880aa38710fc8e0c05d011146fe382870714e546f6322818d040946ee2b1855512052d4e2d785b116a546e61e88463086941be24184c2a0d30ef41e183809def)) (q (ReplayFast.packedGroup 6 0x13fc58a52df92aa0c2c52652dd812a024c7a752db8142025c6c94e2b805200b40158e2aa5b31d3c41985fca5af4b544bf830512914b561888303150943468e884f4967303040124b1d83ba08ba54dc17d031d24be108819e925b2f3c14e8c3a8edb24bc3b68305061e24b240bc32d03ba432486882ec83bf077c40b89ad8e621cb455a41df83be146c522915b0a8e205c4d6872d0de22c744e38b39251a037c444917f227926b60ef851b148a205c8ad85490aee26b444588091535205e40b92ab16d54a4e1cf84d896070f4485b4ab7a5262ada54dc72d15362c0a960c0c5254b1d6c3bc528d86722b8e334871c933f055c6cc428789fe11e406f86f709aa0a1c25248ff86464a9240bc8ff0a92151c4cf85790af614bc522873716062ce458e8ae302ee037c37b84ff08c644f440b85ac95372b8c94b89c6933f23fc2a4857b0a362a6c40e8809133d2d1e40187fa91ff4a345a38737251a23fa901c6d925812a8e1a081eb225a1b1417f4a9ba51a291455188ff0a362b342a38a9a959b0cf49694aa38af22b34551499fa4d64b4c19e899e91ff2d1c47f8aa2953f1b649014a9b95364a4454f52d385f20bec362862b0e494b4632185c6a59f1d7c3b852cd83d60bfa95bc3d308054ace3a992b2a54b037c37b92a4a4d70d0493552b3904a140a41ac4ff1635205e40b8834a54b0b3c13f82c8864b0c940ec929e94bf037c1644a5794be118c52b52938e6e2daa947c1dd213d4a3628481df83be2d9a943c5a507f949b637386d2a12319a484852658cee1bf41da85e8a477063436f85c4a447186417851f5865a0774437517183c208728b3c1e104a5450e0f08634a283042c177429f831a0a7a5a4c47b0a1d171e1c285c69663066c15b41df8e6e077a592c0d524c92c2640287430e2d2bce0b7922307b219ac21c41df83be2aca54ac6750be12a3e37b816b0b52459a4cfca95151e4a5c4cf4aeb87a645ba0efcb6703be2d12560c1af22d129ee1f386348d6b1f0435a4a6b80fe0f441198a658e92186a502c7b113731f1c16c48ff83be2b345a488ff148a0cf48a989b90666281439586fb164a4a3c8a04a05a2a626e447f862b0cf60bec902914315e527064078886936b474c17e41df83be244a4d8c6772475265e32988978dca173a0efc1df2555143630a850c912b1b6c32492b28e8317cc8da4287901e20620efcacd148a0a1c3a0834b247247c459888950df6077c18d8726912b14bc44a847d0a5e4a1c58448958e02281453589b50612042c86641dfa47214bc89791e70cb2077c297854b158229fc50b810b254a4ada3a0cacd067a0e8639387290d8a49b2143cacd138108c6028802483bf2cc4380927903be11ec57589b114ca0f64085929283bf1c049468897112a29ec532899714be06bc1ec91df00fe20b441591e10f52202442392b1046608c421c91b5050a0a1c0ef81d901460e840e991710e812cc637a8b5c938347c48fa92390a5e29144e08b3116124b34943c701250e20c48828a7f0216213c4e252cd88fa2cda943c52f0a1a143c1e9810b0a96295a584c70124f22c249468a7ea3eb0cf4394862b21e5270691c87090a5e29148fa912f0df6479c3138727067a27043739287090613d436980b901cd4a1e522852f0a0a270653f87010506042c94389c0a59719849588889218d4b2619d92a2a58f09b41b849ada18e4b0c33489aca58b09fc36d92b0a587199c86352c18c8e1c5a4daca6b136a042c42752bf8dee2cda95ec64721fd2cc637a86f716612b365668b66905f042c43a850f0c2620ba5a4c72d16914aee0cd85d0a57306bc1164acd959a4aaa88bd11723694ade18490cea56b1bd40d791b513f327e416352b386261c5a958c5b10dea219a957c28905f14ab61948a82a5571cb45b450b78cd642da954c6e701aa130a953c1f105f52b061ec83d315814a96306860f06520a0c08582f1103645ba951c1eb21e54a860ed830b22e94a7e03f866b045d4a36085828325194a7603a865703c209b410e529b8286051c76a52998ede0312947c0ed227e02e417c52798db22c6a566cacd12251e4e3c98178959b2b345a250a9850645a2566d28f0a5e2914854854b24f22b345b38a4505060ca4297887b138a19f486586fb15c22cdc4bd91e503c209b4415824f0f76069c8b44acd8e0a2b3293cd27925354a2e0818510a1534a3c8c1852f148a153494c8b672516042c14183290e0a1c2443d89c10cfa432c37586c10df615fc58483df10ea143c0eb8617105618d443386570db225a24e0c7051362270436c847b0b621bd4854528b8e0a4a2a94cd28f25324a6e53f926b13894a665229279844629fc93c867b0e4a21c436281e505f204a413b8370a4f30ccc297857f0df61c9431582fb02062c041ec92790a2220b42d5880925014a3e9478b44a52f01fc33591b8a52b0e7c26b485b90b61352948c0df0dee44f623c913ca33b17c41cf919ca51f0cf48df852f251e152c9485293909e206c2885291867e291494889c5159b042c0ee884f10ea1f5423e874722de0f641e98ac10afa2b32948c33d14fd4a3e19e91bf067e14bc5228a7f25162712946c8750a1e185c90c528b8216077494388750afa2c22944c63304394a1e0ee884f10ea1f5423d874724ee2baa584c47d08f62c22942c0df0dee13fc8b3528381be1bdc8b3528187b2) (ReplayFast.packedGroup 6 0x3fdc2648ffd0756127c9b587f28ed3088c0578e41016e3c1c020803f014a36dc0ae93bf25321da29fdd3f50176314c62a81cf03aa3e747f693f985461bf407553f5803e4fd480181c927e14fde0448db6a7eb0a540578e41008202941df83c907960f147fc8ffb1ffa3fdc24f80c90ee21fb422e83f507ee3ffc68c813527e7169c7a641a98eee1fc4052801f099e03941d585d903524fc60de8fc0a7df052c0a28ead016e3c1a9f0c67d230606f412753ad82664eb47ff53c5813a0fdc03553ad8262049468c8f07013a0fe4024806a8b3316647ff50db8df615f48f34ff58b563d322c3d3e10b0e3c1c0758ead01564eb40ac815702b63fd46db9001278e05ec86d8fed01e60f1c7fd93c5010e0cfc2c093ed8a8e4fae242852aa78b011402893c51a314fa6046833f0b094f1624b809d278a01ac3ae876f018e390425b859f1ffd4f161fc83f71ffe12cc7fb53ad87960f1c7fd90030d3e1a1448952f781de4bdc9d64587a7c2049c09481251a32161c89f8eac8b0f39047ff8497014e03bc06387710ebe0f1c7fd809d07f201ac0238db70b0e4f147fc930d27cf0f0c7fb45879ff6161c80053e584923fd29f1d32b01d14f867a683c70b563fea9efc3c71ff54f7605780e8a7b7121429353d98cf61ca29ebc1c703863fb41538f9c855300d43a842a385520a8c3694cb3a32232ca9eac3fb00d54f4e15181a0854b035c15282ab0da54be607b92f880af015402b8634a7a3138489f40838856020a98fc029263d4f3e1ba85db074d10fe21f84470c694c463f487f2a3cf19ec3954ac988ae0f7c22a93110cfe4e92562c57d23cd11462288ac90a7e150456244518a6a2b22225c44b08a218d2121c239048618d29e6c0a909464c329e5c49f0ed6031a9e4c4cf01c5172e054829b01890ae62e582b8a78f11348e041bb8376006c0434193838605f40c953c5889e47f2002c7f50ea600141d253c380b608e404553c1805a1d4a9dfc04f01014ef602c911ea76b18bc9da53bb8652237a9dccc950b2232429dbd39f184e318c14e8bba9757024c5d553b5a70e087a9d9cbb501f630629d8c29901f203129d7c0ef275b029c070539d8bea2b7a506c5b7141946869ce91a118754eae14e8a9aa75303fc07b8bc8a74f1dc406353a580a2021a9d1c099274301240345395a72a284a9cfd39f177e0a5c5db539f85320a6c615539d839e072461152ff813202845c54cbd8ea21d343ae8cb38eb64bfa656c2a7270d30f661e8c5f038a313a61ec1d3039230f260eccad183230742c68c16995b32f46568591196532f62d3859519794e6e5e0849f19194e6658a85f516314e5e2fa8aaca72b17d450b49e581221d4a4f1c9e513d20e144f153938b82304a9c8c0f101c54e3e3f6877aa71b027c8be538b8b5230829bcd3790b4e168465d5379996216746564833a6f220ca9c4c6190a254e1e2db85bd03414e169be8c12a707304c24f8c18a7031114977537f8aa211f4287537d8b5632729bdc5ab196920ce60b85a518311d3e419874ea6f316a42d58caca6ef32d43458c5ea6eb09bc34c537381624dc6029911e85d720c488282eaa6df046c08b8024a5771b9495d482586ea127c1d485030fea20929b6c6550b9d4dae3ad80c8a6d3179c0de536787d2116a9b2c17f03394d8e14781ef05ed4d860dc85f0934f11ac23389a6a6bf194c1c885d6a6bb195c10f412182424a9a69bcd371f6e07f4800535b823a152484d53598d261a3c31a48798da221e29abc63303de07c44395355867a451a4d8c3df08de26c295ec3e30a4949b62dc86fd090649b2350d1e50a764af234fc6a10c3a1a7a2eec5b10bb94d4e36885170a42425c17f53518df61c9a9a7c5790e554d3606f8e9a90f314b41f78878a697148484d52f183c6079c97850af8dc642ba9a4c09b04ce01a48c887aea68f19bc8975345907e20b29a1c5c307fa4d064008840a67f076c174523f8da24ca491f82fca67b1b14158533b8336195410d5339851a033c1595337890a151c9335335823a4492999c39b09894cc6245924aa577195495d532fa36a06bc42587c105954cb60498351028a05e2995c0bb01721b4a8a1c3df0cfe450a0dbc1e9036e19e41274425893e029c064441d8c3a18a420f4419884a188c20e440d8832103431a5329851e07bc17e530d86ea031c98683868367176c0d953278caa1742992c00700d54c8e3ce81b10446021a990c027013a1cfa98fd2f50e994c76312863308411a36348868d0c694c6e37285d68efb1fe43be445d893e0dd41c3445788ae117298cc6750e554c5e1c387638fc21d8a98ad30d018d47e61f191f8a6271adc36184c0a62318743148420a61f25a427f896ca287195c8a1530d8fc21dd220ac6230c66086a204c409082a18d2985c0fb014e133c0725309851a0b7a983c28b05bd4c1605e86d2a607029c06342ad803e02cc15693018b96068297fc0c525fb002c03452fb89c603a21aec35d05b14be605480c6a5ef1de497ac75b018d1d9e8c88766a5e72a442a08ab8a54b031495280e2a5e30a3401252ef80a20222976c1e524260a2414781a1043d4bae37380d5033e0ada009c75300861dec3fc80e500260e92972c70d0eda4b94974c9ef12ae0c1c52752e58e1a4b94973c9df060624f2972c70d25c70c34180894a9c4f014403b4cdb9c82389c0fe8cdaa5c3))) (q (q (ReplayFast.packedGroup 6 0x4c7c0638035000e00243b88ff90ebe1fb41dc8ff7278a179c1c342218bca3ff47a694011c820ae42f28ffd017600ec052801907823fdc24f931f006a00bc7fc82211b6d0ae62f28ffd05723fec050809d1e9a166468c42b9a1f63fe415c90030bca3ff405d8e41014a007c1e08ff706ea4f2c3f8919524db17641d45195a77e1da287dd0d9200217947fe83bb0b1a3fea3b4c5e51ffa02ec720803b014a3ab401887691fee127c98f8503099a133c8008ff921b30eec7fd809d012e34646db8fc1889e4bba3b4cead0bca3ff47e087691e9a0f04a004fc1899e31523b4c76918ab0ee47fc47699d5a00c42f28ffd0176390401d80a50ed24c2c3bc87770eb6031c24e8fff026a34649908ff48ed3390415c900301763ab401880290076007c2ec8c551a321da46db83c11ff610ac04b83ab0ff31fe40214769803e0ae480185d91d5a02ec72080a50ed23f048e582c521b20b6c14a92ef018a109c3b587f107551da615c839f003e43ec0de85e90d8a1b0c3b44c55803e0ae480185d91d5a17947fe80bb1c82315404e8ff587823fea62ac031005200ec05280190e7e4c7c3f88777093a0eac4308fff084e31549fb45d98bb2176c9f84c5582ae04a478348258b7e17040d08f9c8bcb17949ef4823888a02222f2cff5017639041e38ffb0bca3ab401883bd1ff202941e18ff718aa027468c882310493156014803b014a0aa498f875d09463ffc09a81291a323c1c02493c4904b04d498684a31ffd17962f283bd1ff117961e38ffb017639049f38035016e3c1c014803b0bca3464024809d232a4f122f2c0b71e0e208c9e685e481770ae48018e41003e03bc07d80f91d5a3ff47f680b701763c1c4128d1900920f0c7fb83bd1ff20dd49ef8c5318aa0fdc9e2875d0fca0e241c385bf0b82125c7ce81a10546139428348259c8203ec7fe80f71e9a00f415c90030032007c1de83c3078e3fe47fb8ffb073a208c41287f1101a1a14236482586ea4f3c1d38fc10bb206f2411c3f50bc9166609a85988ed3049c060458785360b62110c4430111086610c862504410e76213842b27ed0ae672082b9078a3fdc24f85e2857339042c3839d05723d3401d80a5078a4c7c7fb83bf07923fe47fd930d013a179e1fa8d190bcb04d47ff458781f6178a1cec01f0739109601a931e85730ae49b5439d806a00cc7fc85e51f810ae62d385e2855b36dc41190008353169c7fe40d38992141a064c77d075100ee00f82b91d5a00ec7f681cd03aa3e7480183bf07960f147fc8ffd1fee034c7208425052a0b440d085bf0191034e01d8fed03aa400c0e68f9d038e3f0400f8c5318aa173415640c9893e0dd4985938f071500ee00f839d2006073c7ce80c9034200ec37183990ed1032600f839d200607247e081bd039e3e7400c803b2276125c02080a518a6315414a828d0dce034c151926d21ba39042f380c91ff21dac0d485871ff906a63bb82b91d5a010405281a92792109c2b0858520010e7601d80d11c820e741df8ff8873b209414a82de85570f147fb403b855639041ce82df052a00ec7fc882585723ab41e28ff7084a178e1e58ffc85570e7416f828d003e314c62a80b505564f5c3698fc10b9b178c0de4425899e0104212849f0ed61dc43f887ed27f10e7616f803b1ff20ae4756801f0042400c98481cf03923e747e082a7037a39042ec86fd0b9a067c2838ffd26d2195c412839ca6d30ae4756803b1ff20b7c14a801f26121b0c80181cf1f3a07247e081b921f60a9c720828d018206f437e85cd033e141c7fe81e118a6315410e8635024e3d349b4814f27de40049e38db6a6d30ae47568041014a00846298c55279216743bc8fff0eb61034212839d873a3fda2e6c01f00764c2480181c91f8206f437e85d905be0ae40e78f9d054e39047fc8ead0b9a3fdc41285071ff9209602084cf1049173680181cf1f3a007c01d930903923f040de86fd21f63fe415c8ead0b9a0f041e18ffb0d363ff42678685166d4c461d4931107154c2680181c91f8206f487d85e88bcb17940de403b85c24ff49b48e41077a3ff49ff8f4d06ce436498482df056e00ec7e081c927f500ee15c8ead003e314c62a81bd0372179c8c192c90da602fc783815900760ee47fb849f14ce0cac5905369803e314c62a80b305be4f5c9b48fc0a7ff0ef49ff54038b4e0eec7fd53fda7fa0b7aa00c5a71ff54ffe2d48ffca7fb1af435b8c5318aa0a8c7ce81cf27f70efc80153f986ea0e941c3846326d70f247fd52f7877a13ea97ad2ab16cd208e22780888ed306749b681a08077010415c8ead014a03843bc875b00760a54062403b80820ae475680a501c21de48c8801f033a07d43b4849d1ffe4dac01d81351a311da615c8ead014a4bda15cc2b90ed23fb2281c50325ea208a9b5c5a91e990ae60ea9003003e071c7e081bd0bca3fe40e68f9d18a631542f1932b05720f147fb8375052a17640578e41008202949b58ffd093e03243b593f58fe24f961d493bf899203aa9b5c1d50796400a3b4c76905bd4a66062811302f11da69fa80bb18a631543b48fc103864fe47ce4769852a02bc72080b71e0e010401f80a5003e06e4170834b0ed23d34062875b0f1e05e49f7814727ca36da3b4c0af27f6400c9fa82e10bca3fe400f81b90bb20a547208041014a006486c876901120f1407583cb084e) (ReplayFast.packedGroup 6 0x18f431c8adaa84f0f7c21040218042048aa12c22102452cc63728b30a1c3193c8704f519ea236ec0a58eb0a8470abc15986e5033d502688694089ddf3d4c777815b1d15508694f9413224e1e92a0fc64b107950760ca821ea8373a5c0b28da0a833365c74781651edd505e6d18e9902ca3e52a0ad4151d9a054c6b65415829e052c6ec530ba6163d8474681651b294c2e9858ec102a635aa70fcef11ec2056c7464d519bf6387c0b28d5099cb3424663816519c9504e23d856b07b21452a08c56b107135a60a98d68a81f28741678a46a81b07ac17d5357a6ae21e417e4e678946399aa05c6c30a594b361a092cca81311ec1e98512a80f1874314841aa80b0e0c20d54039bae3db40a58ecaa803066401253ff8c5618bc319921ca7fb11ec28953fb81ce13ea908c663074648442f04495803a12529fcd35710f20bfa9fbc19d0bad4fce42385e0a7e309cc9f7c6510d394f9e0ee8283035e4f7e163822d27871ea43de533d8d6e4cf291ec1e32479016e902808f00b60bf22e2c67304de194434c821b0be6062c11d452984b21a7a11dc6410dae17120c4c52903c60a2c0ca81890476105417093c28a534f7c9b785270a52124c1f78024a7bf12441f68524a7af0f8c03a865708454f3617082b0a79706540c453c98512484a9e1d3c30da214929e1c5290a4a1af424882b1032a4dba532c3d914ca4a7a9e0c6d7163d4efe186825b03b246f29dac1e10ca218d28a2c65107d245121cec6690aea01fc1ce871ca6bb06849ae520987a614ec90453ad8d6e1c924adc6430c8a256a4fcc6f5035e27e42fa91b4a67f0a04183933e94d719ac53540dd806203724dac70d1369140e07d8502a42315ac90852cb8e064b2a8e9c70d23a5425631e9094910b1c1c442532d81fa4cb2997c6f5265d4d2e28b934a8a8b1b8c2a2482f8ada20ba3ebc56d0fad467e23d919ea42f1b7490b535f85064d7a990c6752641172e07c85caa75703d49e441c383864eaa9c7c0f7018d06ce0e481b2935b1cbc4d641df8a9e077a94bc561252d4aae39992aaa6d711140464a9b83862a6a9b4c61f2769177633185dca5bb025c96e52db81464b6a961c575258521860778860909f1c1c42753198df24c6292dc6e524b543e60bf90f8a6bf076c19582e8a6431be49b0530b8296053c6e54ff9851a3fe2984c3e5230e045417e50fda1fa4a7a8b8c26f22e14a062b5928083cf1b940cd885126be079c0f18025051a033c15b530587c61524294530383ca49b619e8870a49342fc38e519589ca03a28c7c0a30e7d17be37185d481cb0144977867f010d004e108892f003601da002c6fd0bdd000601a84cf00260014000877b01c9225e0ce8897033d098e04593c304c50e1e22291fc801300b43f2875100120e1a884c61d0c56086a87dc06100be18d286cc6e3055542be34a82769ff30a2c0124ff782fe06e27fac67107be193c31a411f823e009268cc64707a614ec1fe4c5585060b2c8c782e8904b1bec8cd47698e1a49222f3c28b051a0f9a2f2d21321d6178e08c8115223d176612191d484ab0f441fe424d84aa18ac126422f8cbe08ba2ccc5290a56122c2c2439d873a05b2212c48b0af214921cec78911190ae633685e8855b03bc98142ab8c9a1742110c0bf2609083e1fc80bb808e02ea0d4c0911a31043e32990ae817702440354083841e18d201dc0831ff602ec0878ff7078e3ff401d8d1903521de43f483bb1ff20dd41e4813720063ffc24d8220835302ec0418ffb078e3ff40578ead055a3d3407880b11e0e050c05293c907763fe201dc0bb01063fec1e38ffd021e3fdc0578ead055a3d3407880b11e0e050c018803b014a02649e0877b2792500c7fc410f9fea020e1568f4d010600b47fb83c30351020e05d80af1d5a0ab47a680f10062028401d873f01063fe408783bd1ff9043e15693f2810702ec0578ead014a0ab47a680f101623c1c0a187770eca1fc415590030076043c68c80a1003e4f242ec8ffd010636dc1e18ff706ea0e9c21392ee8107013c04142ab81760ab47a680a1015e3ab407880b11e0e050c018803b014a0aac39f8777077e3fe49e485e2855700b4155410f8092009c05080f1028600c439f874d0f2616543bb877f23220384071810f021a4e8c035847d2212206c8f942ad85723fec05d801f055a3ff41e583bd0786400c7fc8ff706ea033c0998131275a3ffc68c875d07f21f944128388855b0ae47fd80bb015e3ab401880b11e0e00ec00c80f5073a3fe41dc8ff7005a0ab42cc84cd20024364212874c8b3302bc75680f5014a038c3bc8425a3224eb2156c15b02ae0ab21cec0bb015e3ab407a82b91ff602c478380a50032007c267839d1fee0f1480184250fe21ddc9e481571b6e1764044842707550e760578ead099e00641ba84250fe20e741d244258eb24eb215cc0bb015e3ab41e383c11ffa3fdc1e483bb20063fe4267837505721f9c110849b02663ffa15cc01f0fe249b2110c0bb003e0e2c2df85c11f3a033c0d040bb8076029472080bb0bca3ff415c82211ff60f047fb83bb093e10947fc42218bca3ff47208599093e3fdc110803518a9088672080a50ed202dc78382210bca3ff42cc849d1ffe02ec01d82b900521d4c3b880c5052a1d348c8801f026a3464024806903ea06747ce829b05be3fb22ccc221057202ec720803b014a)) (q (ReplayFast.packedGroup 6 0x44a231dc63b0c794f0636e93c0a477191491d53d383064f4a32ac26d06e5066e32a80d524b6066c10f8b31072601bc7fc554d8c9e1a62aa5c5ff23d9552640e8809252d551e3219524a9b70a0ca6d91aaaa8b1be48655543865222faaa0c9d90792457aa9fc749104154f68bd87d4aa77187431282568c1711ec29c850d0e2e182c306886710564282a9cc47b0a725452a00c6f9280154d61949534aa6f1af49255535864e22faa99d15d0d864af2a16c1dd285a46aaa98c46f08a954be1858a9ea9d31924a74552d860e260aa95c185038154a633793f0aa4f0ca417848b9864e22e2a92c3852a45430e1e890c2aa47118c12a55218a7a2ba2a8fd2972a3b0f4442a551b8cea17aca0081a7073e08cc21b917b0f5554663a48232aa2f1c2437d84fb2656039aa8ac329271146ae14191aaa54b029c952551383ba0ba2911d0ab224e488a9b6c6e326d95446137869aa6eb19443399374a83f19c422c496b92c214f44b550e38cce507a33cc70b0b7219e4871550f8ca2086a4aec5350a82257253dc67114f554362a393da937f09744df550b8c9e11cc1ca869b079612fa911d2230a295136323944caa13040c89250bf88c641b255fc46708d62afa4f9c46b13e515a6a7e8569217d51563369454aa0f11bc8af550587061312a81c1e10ce609bc12755018aaa47caa7fc4610d3945963389164a9fb199c2b4871c8adf199c2b7871ca9f7188c3148698a9f3082c1098634a1eb0dcc87a836e8bdb19b42f643b18c061bf433683b10bd153de1388348a9335264a3854f583ca09d22e8c64d0dca1742a79c6c30e4553c63398696a9df0a0c17854358cde539a9c4c2830e0a042ca669435271153b6139914f0c56539aa05c57b07d2502ca3d54eb8ca21a628b9d17305d153a618592a122e745cc38b54bf8cda52fa862c5672189539e32882730d320f249f851778cfa45da886c5b10cca4432535c3330b6229aaa72c11d1599538e315862508de1a5c1df93fea9c309cc8a854558c9a17fca2a54df823a523c17d54d384da534aa6ec6fb2195536e0d787d10f760b1aa2ad4550bd9533e2458577299e42c2286c87d10ee219c413850ca2cb11bc8b253f3a7e620728c7c73b231d464e4279193236910869778387084152fe32694bea9b30bc4a6bc1032495535686b824e94d706bc53554d383c24cea9ebd3d70782495a9c4d38905e1534638381db283f0f44a0f54cf8dfa0ed48c684faa18b0ca4141870708f6042ca6685150c2b186430a90c510dd53361948283021650aaa65c271236d532613991b6a98f0ed427954c586624cfa294c5f308c214a28afc27122bd530e32185c72252062c2f991090d315306860883aa97f17fc34c474b8cd60f443a554738e16152465d94731be152f6339870b0c9e50f2a4ac30b292a2a7aa5dc82d28930f64a2454b98e4a1c9c33d857ea96f42cc09490b0a96b18ac10e52bd8a924af2a59c64d0b9d52c61c88380a95f046c1f7852ca95b04d4a55c6510439459e136821d25de459a97bd2f709e952a62a493d6a94f0cb403f8de0a94b43048a054a3827605040298122a94343ec09c549f8d7616dc87682b0a93b4434a1f528f865a4a3aa4dc11d2425062632885790df60784137821d0436062409794932162470412890d70c060ec4a0045c583c21712a4cc6292925525e2bc9346a8ff1bec36950e7a8fe439ca385495a2e6217a958d2b10fa14ae60ec825b2571524e24585790a595246212862928e1523e319852aa91b19f49a751e78af6479a9a7c6fb269d19de1da86fd0cee4d82a45c6c50e550c9612d8324a25716c433281af225550c63ff883f0b5e190ca1891dca9130f0434b45e1835e1782a43c70b0ce6438aa42c259236d42fe85f91d8a90719cc8ac53b58ce64ed2a40c11d255d51fe37d85790e4d51f6384867d21c551ee2bd9106a8f3153c88354778636466aa3ac10302d951ce92290e0a8e315e4897546f8a92509c2bd931b1ded51b603f85711be550f61f18549249645ac2488493287a18d2a13c64f08de509a7bccde31dae052c7bc546b88de0f7c20f5421a82615aca33942110620d543c590c8a8d309bc0f0914ea8cf0f64085831f0ad6131aa32c46f07be48d2a31c28903ca179442881952611038605380ef01c15186a148422a8bf0d0490551df8a62477aa00c6750bd1430e86182548ba350042e8545d86824a8aa2dc6fb09e1477e2a991dea42f11ec90b545987a250daa2bc11d03d64e6aa2ac3b90b9d514e31686d2a88f0a0c36c9446a8a33fe4369544788f2511aa27c53916914ff629c93fca7370a2417e4a5f8dee297a648d39b192151361e8883ca897055c6fb54498cd620f2a23c6f710c5511629c944283cf079c57054438ad6477a42cc1af10b1510608193c8a58302a406240e1a5820382a1fc10b282544662d89118a87b07b40f48024a877119412a531d80ea4c748a75439a6824adaa1bc5b10cc620f295bc537256d0d6e30c82ec869f0d3c1ad8f70a86b1f44289861510cd446637988668bbf08b488c85dea7970a2c9e554338cea1be42f5543183ae20f2a17c0b101ad50b68d2929ea8571c1c415883110ce441430b82f0a8131c1c085853707a650227cbcf971b4e059474e53cb83c64f2aa14c6230c66087a24ac49502454c6e03880868ba34c6c1e285d095b7496c1e292ba8c7b) (q (ReplayFast.packedGroup 6 0x49948cc8a471676069c85452498c861c0c2d7866707a220f4917c88b229f4b0c52345fb88c6430a2e3c4150ad32a14254c32b148d10561ff86e7084a1b9436a84150952515c5a544a9963e2b9445388a50d02100c2b6891888070f4c29b847b0c860e1438185af268a20e490b882d105620fc3ff883d102218f420183fd0cc212a40e7809d01f617ea20ac1eb084a19cc3738b1f0d761ae47fa90e1160a2d2c33383d908f615a21ffc6e7163e075c309861907fe2d2c23d841512fe076c0ec8a85139615a6951939b063624640818a470ada14543789248882b109420a89cb04de19443738b1f07fe2d2c30781d70dca086c10e818b00ca15a48a78ae48ad30e14a1c92d0882b0ffc5a586e7163e14c452386f103ba2a149e4810324860c6c21286510dce2c7c1ff8b4b08f6186430981d70e061b9435d86b90a2615a44169431160a3fd457243ff87fe2a1435f81d7245d0ffe30c860f03ae1b9c58f84250dca1aec35c81dd03b6272c4bf86730ca2521c9da826f15ca0e1420a821d031601942e38841100253fc1ff5389a7e613628cfc5f5121941fe27f8b3a962b0e1483f49bd861622c2212c4250e5a10943978b6688cb1bc45234425962a1cdc2128b1508ca1ccc5804465962a11943998ab288cb2c5437389bd08ca4b8437285af0daa467c9c48b3708f2157427f93ad067a29fc42d8a44a75b4b8433d93aca7132b1497052858aae4a12914cb27165f11e427f885a88cb119458a4425962a1094232c73312251096212919f14fe2c5497087372afa2aca212c6e5162a190497086d50d6e109459784650a7251143a388810e2e0c1439991e7938a432c5594465965e109458a846525c21b5435d919f148a27145a2947d12f614fca74519f8e662c52597c425162a4b843738b1b13661b9c35b9388884b2c5439981dd065a01fc58a846525c21b9c35e8b1b148a0a0c5978b4507c6152495e924b084a153c0819101166d2cbe23d85390ad621d258ac46525c21b942d786e70daa1adc58f8b6712322cbc55c8b15169648a48f38b050ac2467c896948d150a49ce59d847909fe291c42dc7070506037c37b885aa33f1af448c89cb233e4954542519f8d6e479c58286bd065a467c52352298d7a2c545a589190d6e0c6c19e833f150a272c523919f23cb51ec582519f850607742b0807f257a492c2bc81031676440606f8b12962b1b9431c89190dce2c7c2d786b70e0a4404582865d07b2432c4e58b15067a2a140ee949c962b18e42d7865d08ce2c52880c6e7163e246435b88038cf611ec86591070e4a272c2a7833d0a622a149398a4688cb4b8437286e70d6e200c58f8b6712322b9431c8385233e272c33e91e5160a11941e89229169614dca089101287548a6391857924522cea8f2d1e507a651ec5a551e596ce2b148f2519f8dce200c58f86e515ca0e1448c92e10daa1adcabc8b05220e2b14a3d854f16762d2c27f919eaaf32d9c58f8ae5070a18e494b88050ffa14f4a1d5577aaee50428f2cb3b08d648a2401c80323c952a64278a34a8f30c1493f5389a1961cd454e51e58dce26f265ec56723c9200e3998cbd25c2244c5708b450a861b9432086b728f62c0439b952515661fec8658803256f4a5c4e24cbd8dca190497082950daa1adc23d85390e66244c45088a315c20e149c4882d10561d1c41f87ff10222204968863d1a324adc25484a50e2e073c04e80fb040632f29c4d445107251e458052e1a5562db25d6c73715652cbe39c8b66962b1c141ec91df0aa620b4404883d086a075c03c90f3150a07740ed89cb22ee25fa4dec73316351b9637295790e6e2aa43729579137a1ccc5ab49bd8dca55e4ac489bd067a52a24ded58b0dca29d4abc86e7162a24249c48b3f0e021b5435b94ed15b21cb45ad947b219619bc57c8a41137a51c403f8283252e2cbc283808d100e11e497086f7175a219aac5c6e514ea55e43738b15121225d4185958b0a7e2a7aac5c87721824a8452055898dca55e435b919b29514e263729579271252a63968b5aa71355e437386e5162a14e423d86d50d6e52a457c867b158a1c94597831b0e6e2424554833d271152a6abc86e70dca2c5435b873316ae45742a791b110624414a54873715514e265208a750dee4e22a54d19b21960cf452089bd14ea2424085884ea4af495c1e094a8ab0f0cfc8cd558587d214b2ac1c0752251560623093f0aaff1afc35e811d05fa18cc296557d867a49baabdc4e10a0d55e63728b58aaef47a4940557588f21bbc1418864aae717d45ac41f983f2100a943c46307a248a23a7c839105a1ffc1e983850c864a1c90b45fb8e9e17ea9a2c839268a4b42859c549216555c61de8454aadf0fa42bd8524aadb09cca55556b897a04cc2615569a1f65092ab3d2cf0559559602c8122aac719341ef839b08de152c20d556187c6524a11ac185046a06e2aafc809087155760238080aab716a483a555981be3ae2aabc3df08de106aaaac70523f611f490c5553868e4932aa8c11d21614bc606a86e724c549460f59250880318642004b3188fa15948ec4113822603320cdc0d524b6066c598839325e1553e053931ea6770784137933aa93f0f4c41e548386120c144f8546b8d9e527a36ec70d2905171e36e85c6a1c31c2c870456f8dde15ba92bc54924ad4b4636e92d0a253193ca35463d8dba) (ReplayFast.packedGroup 6 0x1b549f894c904e6110434c923d298617cc9b08a2b135246d456f45ad882a155c21286e50d6e129c2d685fb14c229b452684ff2992485c52c45fb884a1b9435d86b90d6e0f740f28a9715423fd427f9217152116b64a483dd12a9129e39b80ac882b155c37380ad0a6a109437286b7161611f42538969082a042c287882d106220fc88285c5295226ca253c4250d6e0ffea3b81f50aae02b429a887b0aae02b421286e70d6e0ffc20aca6707ba100e39b8a9c87ff109405686e50d761ae435b83ff14c229b427f921714b23fd48cd8737149a0cfca7143ff8a12109435b915d0afe0f74056873708f6109437286d50d7e1aec35c8aa1144e13fc942921710322a444078ff5094e07bc06182e128450a1643d896912da40f44a1416fa36214e487f4109a8561452056c109157202b448c84151396100c1ff8b6d0dce2c7c35b8177050a2cec2ae8a470dee037c89e88210f1605bc03f91e4850b0a1454280ad07fe2db4294c5792afd0a1620a89cb03ba1c1c0848ab9015a2464201842507fe2db43738b1f0dca16bc35e86b728f64574582854f0cd60a14a6b8ae5070a190c29e85fa850b05dc0ee90c9102e1e1c3d48357253d04260568919084a0ffc5b6866f0dce2c7c37285af0daa1adc1ee915d28e2291c542854f165e2cea056c919082a272c1ff8b6d0dce2c7c35b8b4b015a2a1408581091572200c5238b05109e206ca1f4109969624640568a85021610544e581dd0dce2c7c23d8403021250845824109815a2a145a5891908061b9c58f84250dca1b540848b3b0ace042c23d853109fe143c90b882b10622b944089105094a494c1c1958312fd04261ff8ac516d902b65a58919082a272c201842507fe2db433786e7163e1b9435b80ad0aae0a1490b8ae50c9e0f7455c8109160a15f44e0410982ee477c416880925021184084846d87961a5a1eec33d23350a1648c8b4b084a0ffc5b68557082a272c20186e7163e1b9435e84fd050a2c148ef8109105a169c4049280850b2c7c5a585310afa2704a2d8ae50a9a0ee458a41098aae1af435b807f23be20b441888090f162bca056c919082a272c201842507fe2db43738b1f114e229434086e50daa1adc59d919b067a2ae452380df0dee159c23d87050b5e14c427f8177250a485c40c882122fe449c432878b106e510c5a4885d015a0a140b785ad02120f7439d807b101a11b220ac9190dce2c7c21286e5082a2a142948857169540f637b90c490af291c23d85310216155c287882d0e0e21d4309861903b625fc328946928622b92294c42507fe2db435b915d082a2a141ff8b6d0dce2c7c37285af0daa153c2bc9272882b0ffc5b686b72259100e21283ff16da1adca3b43ff882a272c1ff8335148d0ffe20183ff12fd100e48c8403160a1b9c58f8857169614a454293c90206504c3a3888d229d0ffe2018b051232215c5a5841513960ffc38186e50b5e1914a24922e8807109436a86e50d02229445386e7163e0ffc42b8b4b123215b42018ae50a522a1420a87190d761ae47fa81f103de270459c846f07be19c432786bb0d720ee490e4b3988de0f7c338864f0d7e1af4894841b026e04bc98d84590b0213ac1d98b38938311bc1ef86711dee115498d83b92251215e372885715ca190c3738b1f070a14a45428415139619a41ff87030b5e270459d853d207a17ec582503d8aee55fa4e0c9190dca215c57286e7163e0e1420a89cb0daa1bbc2b9928d1112204429e84a490af14a454286ad8d7a4952294c41513961c0c3738b1f0dca16bc36a89190a522cec37784790ae64a34444924910cd14a648c841513961b9c58f8529169615b40858857251a1ab48fa87d50e8e20ea42bc6e7163e221c893883b8a622d22294c42507fe1054294891913961af435b94d7257a42cc2a78b0510764a3444390ab109e291a41dc07f0cd21ab437682f116c21f4c3ea866d0f5220243c482332192069c8ce452995ca1b942d7891907fe10544e586690c861b9c58f9409169610942948b05070a1b542b1853d0aea2cec37784a513824a322bac5772162045c35e86b701ce4bda252c479094914a632186690e0616bc03f83d10e9615d43ab90a3107645ec3d2863d086a14a494f45c78ca2442434e44a9a07a3eba20ad199160a199c2af84150b8e119438e4415882a2a1444390ab0952105442b86e5084a1b9c58f83ff150a46648ed92a31695476e58283d90cce1c0c2d791df105a20f4322873112fe4a7455c5199884a215c3278415150a1b9c58f86e50daa1aec35c914307be11bc4bf864523322d2c48c856d0216476c3e987d529e220fc3a385f31692170c2979404a3b7193c8ed830322be2ae28ccc857084a105454283ff12320cc48cc92a3a97a040c17892498506291a8ccc42510ae11bc37286b90d76450c4bf864507be193c36a87d3107e53c42f985c30706152420d48579232158c37286e7163e0ffc57285c7123249245828415150a109445388a50d021b542018b4b10ae2d848cc8a46894b13fc25251998cc21bb438e888721560a0c96582f108f2040c8588b3a90af1b943738b1f07fe2b942e3891924922c1420a8a850e0610942d786d50d6e215c41f863d0be649948cc8a47167655d43dc48578dca1b9c58f83ff15ca24649248b05082a2a142d786d50e06291ca6786f105062cec23c8856a333))))) (q (q (q (ReplayFast.packedGroup 6 0x3b124d7c0ad05c20aca4d4cead029636da432cdc102963ada42bc391084521061c984c4906f198c88848218cde49b240ec67d22f1205e19991ae902b13fc59e4811833243b4406c5f1077e17aa401c57f0e4520066d081631d2d1fee1ef95308d5b1c1c356474b82164504359850e8dcf195ca3046e588fa042c28a46ad8ad6042c1ec85fb0fa620b40fcc1f923e905d6196856102ea05dc35c46398b5e190ca8e91b882eb0cb408583d90d7205d43e9882d0d5907e6359851482eb05d403f866b07b20cb40ee87070b5e1ea42fd81f9253e08cc31c81c527191ae608583d921921e0c89390ab0d5b1454359910e8c7b015417e41f98b5e07e22bac65122e1129e0c081f2894b1ea488a44258ac22bda143c82b289e040c17c42098ce21152102c209013608120fcc645216d06261d98454815b02b4396818903f2260405686e7164214fc37284250daa1cdc55d8287160e19c4a6493f115ce11841c284a71082200440a8d19094a2d342ba8b3c850f06240fc8981084a02b437286410dce2c8439b8abb0a7e1b5414394ed15cd0a1e25393412a4907e605686e703122c8429f86e50c821c042d786d50d7a07e457382870e2e1cdc1858abb150e4b2492a89cd169a076431e8b072976477a31ed2c9084a1aec35c94e31fe90a1e212818903f22b9c3738b210dca02b432086bb0d7221fc43b87a3104e0a1c1c186ad169a477c5838ff52252075c032863d290a081a31ec18903f22b9c1438383084a193c43b88270dce2c843568b4d23be2c1c89486bb0d7219c402b863d015a0c441858abb150e4b249948b3913811ab631e818903f254dc573463d850e0e0c43b90c1104e10940c481f915ce193c05686e7164214fc35e863d169a246c1f1810326b6152495e8a870836108c18581db05da0e1c0938dd702a23db231ec1030c9e2c848ef93fd160e0f3c23791290b8704bc20d428783121b543738b21015a21fc41f86e50c82170c2f98877104e10940fc8ae722ca2c1c8ef8b4d123606240fc8ae7015a1af452490c12542495454341f9815a06240fc8737157507e6373818916421b941c280ad0a7e190438085af0daa07e438b830b150e4b244e68a49123607641438b3d0c7a2d342ba8b072a4a1d2c3fd463d8aae1d3a143c55d050d07e6373818916421b941c280ad0a7e190421286d510fe21f441f87ff10224b4431e9525094a07e42f98b07167a1ab44e6827108e21a7a356c1890dce2c84372883f0c7a17cc05686410a7e1ffca928b0724ca2d8c38085af0cca20f41e98575169916b62b5816e8a533ffc6eb82271fb113564c8832b1331129e3288273298507e630c81f8850b07648514189894e16b446d85ad144e16b42948561015a1b9c54e853f050a135417284250cde1b942d786d5165e53a45508955269e06241a145ad884a1adc8ae854f23360c6c86582850cde51c429484d50dca02b432087010b5e1b9c35e85ad11e626cc5858a350cd6077403f828301be2c4c081924b2a3e2b1a2d6c4250d6e466c18d82850cde51c426a80ad0a7e16b447c88cd288e0c2ca1a88b08b5b02b429f86e7050a109433794710a0e1adc8658529084e1b942d68991147201fc27f9473250e28aa2d6c0ad0a7e109435b915d0a9e432c142866f28e214a426a86e50c821c042d786d5165e53a44db896d0cd607749f8846124ae16b4567428589aa0a1421280ad0dce1b545888aa50a7e28ec48094e9286a25c22d6c385218514a626a8285084a1b942d786e70daa1adc2948b1115ea45745628a3b1202153c914452989aa109433786e50b5e1b9c36a86b722ba51c4a3d8a310a9e2bc45768b2f11dd135614284250d7a1adc25384d507ba2a9429485ad152d14a635b842509aa0f742538285154a14a435b842509aa0a1425383dd154a1b9c54e86e515421ab49438a9089ab129c14284250cde1b9405686410dce1af435b8a7114ce293429f919b22ba51c4865947b14460c6c46a854f14da266453084ff08f2037c37b807f09aa207441087ff0f1654940b894d714b116b62bd83e9023a14b2142c4a70d6e1b9c37285af084a02b438086410a6a0a142d683d90daa200c46d856b288a05bc41688310e9e20243c5919b15220c6c4068a4d0682268403f90b7250225542d5947527912036380830b0bf62554a3489a090070a141ec80ad0dca190438084250b5e1b5435b83dd22ba432c2a790a102de20b440188d50bf622ea401c3d9214220b4404866f0c821c042d78803133242dc94095811291200e380830b0bf650d449245fb83ba51222d6c3d9153a0f748658a6711e626cc0ee94bb22dd0a16373828511e6129c2d68285015a14d421286e50d6e466c8ae8ac511b60c6c2a788f90e9e0f7447388cd11aa53244de94468b5b0a1447744158e6e2a5a1ffc73711b50a1637380ad0a6a109437286d5050a0ffc2d685fb082a042c2ab8b488bf719044168747107e220438b830b0b8a2b144b245ad8a6a2b1457689af08f6155c0ee8875146110565628aec87ff0a141ff8ac514c10ffe14280ad084a1adc1ee8737158a2a5a142c4250d6e105414283ff0b590a1623d85570dce02b429a85090dca190421286d50d6e042c287882d10561d1c41f88471022220438b83052336457418d857f050a17ec550874f094a2a441c195828bf71b9405684250b8a194435b915d0cde) (ReplayFast.packedGroup 6 0x374424c733108755cc5b048359f2216947c548118c4a18ac34c480781321f3e07b81788f0f1cbc06e47578eae1cc439b8b6c8eaf2ae433cc72d157519661e983d91515185e39c8b6a8c03155c28845eb908a17722a2c0df1d55134e1f490c288ff19c4311843d0d2d11a61de83c708a90a163248284887311f44218849224e207c598859b09a50f5e36293fa873b0ce41ce4393815e039a0efc1df1202079e2b18b4c83bf15542ab891a81bb079c5a280dd14fe077c9ad8ae083bf0e4c06e8a7f03ce2d141ed81df07ae25ec06e8a7f03ce2d1408e90b329022d9c5b48a170a8215ec44a8913160221fc404940d256d077e1f980dd14fe079c5a2843916ce1504955857b12262c0423a81df217d10e606e8a7f03ce2d141edc11d27f10f5e06e8a7f03ce2d141c9811d214d0e4e06e8a7f219e2d9a178c53d2a8d037606e92f4850f45a49e18232835b0a0c88040dd83ce2d1406e89c5035a15eca0591ef02060e4a0d6c91303ce2d1406e89c50cfa51c459b855d148a037c95f828306522c040d681a722d21ef43df8847103e20dc89e8b5d1636460c1c98103050d06b658081e7168a03744e2867d28e22cdc4898a4501be06b403c82f1020605141eb85490a8e2b8423a8507106a118c0758ee087af2c040f38b450cfa51c459b8913148a037c1eb833f15660f6c92585270a562b8423a871f07da118c40683ef16ba0edc50b82dd07460b3c81743db892612140768507106a05ec74b43d78cfa1c9412b86c3291d0bc648981e7168a03744e2867d28e22cdc2ae8a4501be4afc14183290726460c12b8b5d03ae0e8c17887d10faa45fc3c484d70b5205aa1c9c91303ce2d1406e89c50cfa51c459b855d148a037c194833f156605dc0b58783215644445b341ad9602244c0f38b4501ba271433e9471166e157452280df065206b4309861903b625ec1c981710f0e20248dc843915c20e8c33c8b5c8727185c48981e7168a03744e2867d28e22cdc2ae8a450652040c1438b1b165e49e45b342879602079c5a291250a8e2b8423a8b6708c61504836833f175906b658080dd138a19f40d6866316ba1be440641ad9226079c5a280dd138a19f4a388b37148a037c14183290aba2c4c0818b01257e1c1c0d69175050e2b8423a83d108c646e4403917b22fe44f45b38b1b0a82191c2a38caf0ead0a1e08180dd03ce2d1492590a30d86479a0d6c1e7168a1f4c3e8880922fe46e489e8ae1224a2c6a06ec91303ce2d140ee832d050e1f4c3d480dd0af251c456292390cb22c045ae807f046606bc52240dd850e1f448bf87bb0fa620243d48913065a07740f38b451146228459b83d728f62c04335807f253e4a5c1198ae1034e06b45ae86750be217ac1cf85f301ba4afc52240dd838a2cdc2ae87d122fe1f4c404883f03ce2d1445188a101ba0e4c0be854516ce08ec5ab41ad838a01fc33586f3074606b406e43d78df229145ae81af21510a1e489832d03ba1c1c0f38b45050e2d7437c923928f6153c580866b00fe0f5c57084630c72546c3008b5687af079c5a28a45235615249eb8b67061625ea143c28714890e4e58d8835220503762b08437087211a41ed83d701ba136426b847f0a02463a143c66512260cb40ee81e7168a06bc427810328162c0403f82330f4e1eac3dd917b21524a5c59b956115c1079e0f385550aa615448b841e796ce079c50b828712f62214955853507260c2453f81e5067a0bdc4898a450d8a432c4e2833323060e845ae87cf03be44e21c9c34b0db614d485d8a7f03ca0cf417b82fb1226291436286cf02062044288882b23060e4c86583a116ba1f3c0ef81af1fb142ee36d85350502244c085927d219a0cb48a089c50c1e4a749048ae0910b2eb45b3428783ce285c5b38bad069614d444a88772182209c43e83130db64aac1c9828712250e4e38291e70df61be45228b3716ba09fc23e9118850f221453f833d148a0e8419981df2089079e5b381e7223a29fc39b8ab3148a4aac4898289067a43cc315839316360a1c8bf92850e4a1bec59b439385120cf417c811502324d8c01290f30c4a02b406a92eb248242ec1c9889707964aa288ecb6703ce25ec88e853510f6244a0f3c1e702064f2453f810b1225079e5b381e70636490c53f911d948a0ca448941e783ce29fc92190cf8e6e4aac19e8ab290230f3c1e983d915c22c0433d911c83cf079c29a881115660c14866835b86b6433a408c53510222b841e98511106244148bc8b1b0e9e2d5c52294d3109e27128bcc53510222b841e985111062441405680d5148a0a0c42782f1138a4aac0eb867d04da432c888824f0d8a1be486b82b6902314d494e89c51022143c288847d07b21cb48b8cb3716022b145b44811906244144278a448c83065440841e78c82191c0f349c18cca27028a7c8270d5e47620f3c1e716ad42a619490a8a223291418d8341067e29fca3c8ab2a1db021c90a92a6a19305146f250c5890a151cab750c38cf6117a859ca45066e244a851c30516cd428614086db22e5427e37785730e39346606f8c54906f1bcc41b43ef815a1c2c31683ef28a12d2638594530a591bb6376871c96731bd4a6d4b158ad6144257bc1dd253e469484f407180e2108a579c6af0d461aa4358886293830c9c8d581af234a08b240ec1e1103900ee01d80e7239526f66e78f650296)) (q (ReplayFast.packedGroup 6 0xb565e180f9038e30bc0be829b03621e743e182d493e3071c9c38c2f02fa06c43ce87c3130627c45e180f905ab253416a49f1a70e30bc4c181c702fa06c43ce87c307262f7407982d693070a549c38983185d000e0e3803305ae1f0c3e4879d0362000c3a949c3857e039c5ee4983852e31d24acc23f274925361a98c74927f18b430f8b571c4d242e656938717860a5446fc0f701891c6e38d812a8beb25442fa917c9193024c04f8b9e917f214c30f954090d717d406e45e392b2050c0a28b94825716dc2f18a49132a237c435812b127e23249c388bf121622ca45fc5e310d629244ca893f11b254d49c388bf0c5e187c4a6493f8bc629244ca88bf10d618bc30f8329066626749c3893f129b09b410d493f8bc621ac4ca8a4906524e1c4f085b711be04ac4a6890b831a260a46fca790652242a45fcb450bc60c6c524862f0d9e22fc46f8329195e294245fc5e30636189c317893f117e095c4358a4902561b3c19189f111920bfc167897b17aa0b1461f493f9492270c2f1486b9492178c49f886b13870ccc19088de90d724fc43588bf0bc524fe31785e3063643cc49f8a490bc60c9c19988d890d721ac31385e3063618bc5a2824e90d721ac095826d138521ae2f1831b0c4e18bc2dc886b21ae093c867826f25c121ae5a2812b0d9e1aec15a8a490bc60c6c313862f049e095c3c6886b13e24eec52849f186460c7446c49c38d9e1aec86782b09307309c15d8b45184525e63998a4a8bc7178c524495997a6055c5cc478d8b7a16ec02c80b100491d9608585570a6a49f22f2c1db22e5178e58989790bc631b44ca812b0d9e1aec3c68bd90eca0e4c15940818bca02023b2c7650f1a2f644ac898d13c227c4464898318a6282c04a809b17462e0c07592ef01ce02dc5f890b11385282e0958c630eca26343c68bd912b227c44c18c5303a2288450587b10e6609a2505c12b18c626344f8898318a607441c98bbf137303e44dc49838b6e28441388a8b182a286a4acc34b06891e363b2812b18c61b3c2dc86bb057e310c86b82b1143d1d962dc85bd0eca06f462147658256318c15f8bd901ce0a540958c630b6e16f405781a1273d17963b2878d02f1178e2f18b130c5e16dc30f85bd0bca25644c1826d0342086a4e1c10b1415260e31786cf139e263418490a31339256631786cf214642fc544952d144117964ac85e514420c044ca8a888bcb0c3c18883050bc925664ac8abc8bc72c4c2f18abb127f16f42db86bb02561b3c158819f025618bc30f893f043a1aec559493f84da09cc8c745e382561b3c35d82b3162618bc2f182fd13060c14859893f133a15d439a8a8293071b3c3178b130bc60bf45448b130bc60c0c09586cf0d764ce488f85b90562435c1598b130c5e187c4e7898300de473410e823f0726319462282bf17b5178e1a585b90d7604ac36782b121ae0acc313862f0162447c02c89c30bc60b941a28257139d178e09586cf0d760acc058911f069616e415890d70bc5270e09586cf0d760acc058911f069616e415890d7060a178e02c86270c5e178c4ce834504ad25e631785b916ca25e455889c3060a44f41878a7d0bca178c9cd49c38b7225e4558812b0d9e1aec63182cf142a0ac415990d716a925e62dc8b651626270c09586cf0d762b84631919912f20acca358b55872630c24bcc5b912f216dc5aa85bd0346468c50a51998b7204ac63186cf0c5e16dc30f85bd0d7609b410d90d718860afc5ec839305660682570c5b90d9e48dc53e812b0c5e187c35d830b061225e450a826d15c144f62dc8303132a29f2589c99516262a1a618cbd9057e310a589c2230b7230c411182e50b7216f40e08349188904ae16f913d16261d5c8cc836519321b3c31782f70d76467486782b71876322c4c08203172604dc0958cc318061c541738a88a33b09cc9705199a27a187c313869925c12eb637a8665064e4f9a589cbad227a189c30f8b13232f0f1c34b518f9392450639989ce98632d8c52481af13992eb697085bd0b6e1d5c89e861f0c4e1a64139819f06d61a5c5ad83c1228230c42e08bad22f316a464f4c31a71632fa60ac5f51915301e6038c1496272c4c06e4c07980e176c6104b458b7216f40de4ab7993617046184617956e185c5a24bb5a7062ed28b8cbad1841265631786cf214522fe4ca89a5064622fa30bc7370c2d450661a85a9180944f62dc85b70c0e0f2417083cb0c4e187c34e836b106544e691d94c1267d4476313861f22231a64881c3c90d39440630f86270d2d433e2db85bd033d430e5c383f91939302660481fb181942fe8cb83130616278249fc62f0d9e4dcc17e90b300de033c88f45e58c4e18b4367861f13c2179449f50bb970631d41fb8c7aa1670c14188894c97a32f445cb814b17cd25664f886270c5a1b3c30f9483062629442f28958a147178c17e50838706130a58ac3d9162941b661185c1188d2b2e29f8541159540be28d8582995f178c17f4bada72630125b5c533169d2da636786bb05652b5629a854115a901c6316861f00e12cde2de85bb166d2d5e09a841a968b1ccc55e4b138b722c4a59bd36f22d52c4e58985f516c52c4e2db8b5a960330dc2e08ca095c30874559d33900de447a545c5b90b6e181a53fd37b1841285e213808c92f702dc9de48a385320a6c7da4835906a16ac2d490829143) (ReplayFast.packedGroup 6 0xe001800b18ce030c0e6807a8007000c64e800b18ce03e40088bdd014e237c0628771002a1e6c13440158062002c63380f900524972008c003193a002c63380f9005200543b882d507562e94017874d0f2e0f54617829b0b9603145fb80a50022063c9b88a79170d0eae00a87710016319c0618a0b185e172c4bd8bf685ab002c63380a3012e02740508c57174a2e1c60982d500a2311c11e8086802b000c64e879b002a09a6051809704d2315c5d28c4706bb08f44294015800632740058c6701f200a4313861f0ea600d4019802f1936311c5d283bf10a6329411e8c570d361a2406e400386ba304c0058c6706be002c0018bf70152319c07c88df018a1dcc3e5801505b10d760058c6706ba0b543d7435d98ae000c5fb80a90016319c07c88df018a1dcc3e580150016319c07c835c8553012404d80688007002c63382a90006304c00580c30c5a1b34367861f0b7a16ec35d83ab170e0f5461782b518ea4da4101812926de32842628423127224d429b89308757000c0938c128007002c63380f90186000c0498ba514160e1c4bd93b719462f74508814f2549000e0058c6706be002c633801500060aa614c8c74802b075454140038016319c07c801502f20eac64685b90b7a0aa43ed83d50b0e251c6238003044648545d281530296328c5ee93d122f1161e00580c30d9e1aec15a8c2f18ce03e43668c570b0e17d45c3812f1942131463a81fb063214fc49a45f5805207f465988910e99161e317861f04350f5600580c314150aa600589b918cd00560058c670186005403dca0b185d00563c887c701f207342c3400b802a46443ad893f1306315c50b8c13055201ec1a5800b170e04bc3d843ab82aa05446518387174901ee4c18c57142e304c04f80f7127e01ec2308015232200a431785b70c3e0d843d8852f025e17d45c3821d07562544036806919661b7c1ea864326851ec62d18ca08beb315c0e9809f138618bc2db861f0b7204bc5c38c75043a0eac1aa85f512a50aa64c18c57142e304c07b807b00521ec404f85a9193e0f241de8ca51936074c1544267808e01a2005c09f075601a4005804712162e9461792150396088c1334a179306315c49f807b002a4644061862d0d9a187c35d8127025231d45c38423194213140ff809b00d2011c5d283870a4a11424c1c93f002a1d6c2db85bd13062e1c029892f185e31d414e8127142d260e00a9191130629445d2804700d207d48678c2f14f3080c63a4a5191be24fc00a875b00b21f0c50bcc1301ee0314052911e930702644c149c9847e485249fc93f17ed270e01987ae927f24fc63a80a9002a1d6c0628295053a4e1c617493f80f603ec1e38c9e91bf0a549c38c2f053a31d23d7cb45188d01ee9c2807b18ae2d1462386270c5e1ebc646824f044a315c64e86c10c4e187c34e87250d16272439689c68f5f0d9c03d8c57002a1e5c5a28c4704d232748c886270c3e1ebc5c3813518ea328434e83570d161c5455a47af80ca0eac9d0806d17ee430c0948ca0875716dc2de81f503fa067c617407b802a1e5c5a28c4704d2464403d8ba50f5e2e1c023806903ea433c1d58c2e8f5f16f42db892f185e2d1462380150f2e1d6c06186cf0d7631d415b829d038607d43d7805317ee02a406280f718260dac16d47af8c5a187c03b841b025e04d45fb8c130f3f02a446f407b802a1e5c5a28c4704d21d6c3d78c2f00f6304c07b879f00a2447c0528c7511970a74062479f968a311c00a879704d21ebc3cf8c2e8f5f00548c885b70b7a4e1c0cf892f052a07d45c38cb3274203bc5fb897b17b901ee00a8797168a311c617807b0f3f2e1c1d5cc750406070a03dc93f00f631d2134cc9d0b6e16f40518097013a028462b8ba5170e304c497893f18ea30bc03dc1f5038500565a28029188e00cc1348bdd01de270c3a680150f3e327200ac015188e09a45ee80ef138600a4019874d014e088c3bc87f3078e0eec1e48c9f193632949d584cf0bb601ec1d58a1717490056623826917ba03bc4e1802900661d343cf801519391e7e05180a11306315a00ac26917ba311c3cf87f3078e0eec1e48c9f1936329426781b30bb600541d4426984d2323446587af18ad232e1348c8d1196311c0e280330052294460980f70e9929461348a151919232e04f8a1518251ebe1b282e084d318bc367831b04d21ebc095833506720cbc17b88ca8f5f1b041a6c6270e4909a662387af14a2315c0e28a79193a028c1a6868b04d129e66238a7915070f246524a798f3e1fcc1dd8c9b0bb606cc00a93e494a30c6c360862714a21c940954a518636311c3cf862f0d9e16e4170836b18260bdc4e1937d07920eec6528c9b0bb606d41958a7c938707140e48c57194a0f244e14a1586ce05ea508c4cd09a2327c1de8c9a93e300cc0e4874c93874df44c1cc130f870dac17042d585aa0aec4a68c8c85ab0b543e1494d86d205ea3e1cca50c4e16dc30f85b9148629042ed886b19360eec34b42d587920f2c64e85a5193d000e16a894d1386071c4c1800305ae0f243e18ca50f3a06d42ed83bb1935270e07e8c130266328463a8715148d253616a82bf07262f72001cc9d059a1b3c2db85bd0d7627c414a8003013a2e1c49782b085ab0b3450582d5178630bc14d80f9038e270c05280c50ee61f2c4a682d894171b3c35d82b3270d))) (q (q (ReplayFast.packedGroup 6 0x4caa499c08d08a64752154c1ff055124c62af85531209242e90a808907be090a071c14301c5241e1ba838a91fb00a40138cd6845308a41138fe291bf36ec6da82251bc5232e365918722b12326056828d056d07b627f8a6c810b07b404280629123086410e81810341218615e93ae8fef1b6429c90ff27f91fd694091e928251fb60568365055e0acc0c1819e8f8f00b41fb92208f5f1874315821e8f431ccc06e479b8dea4f9a3ccc1dd13810a7e36f829e8f2f06bc41b479587f2402a3c6c5390db2191c87f883884d300c413445d38c9a174a3bfc0312401175e32685d68ef707fc7d1474ba2de18643a5472b8c8e482238dc15f02ae3a6a2facda502b635922f2c6d10989170e35b86c3098913ee36884c289e33bd44cf8e90888715749a642eb85d6143a1c6c53110e90bfe75b901d029a3d5a118c57b0111070e32485e48023011c04880112ab906d62a194948367009c01789e4832712b425d86d2832316f42dd823082fb1b0436680c9877613da063c72d148d01ee1de84f480e3000c04c80930efe01c497f8b7107920d745c98b7d07762e241ba85db00f62dd40638b770156050c06483a90efa4e42064c3bb1712133c1e38b8c818f000c1dd8b8906ea1e341c38b731722053c26880c910c101ee04c807101262dc44bd807101321dfc0498b7106ba2df497f83c917260eec5c485db0d821b3431786cf0b722ddc03d8b8305fa29f41738b85047e4f749b583c709e101ee0388173027101c63bf80a10c5e1b3c2db85bd0d7624bc03885f5186601441ae8c7b1896031c0be8bfb05fa01ec00a8797056e2f1c647829d05ce051c461417d8b7a16dc4978c3300060e0c316861f26e62f1c0e181f50b8601da03dc0a100e21dfc00185bd0b6e24bc619807b0b8232d42fa8051223e1b3436780c1026e0f2c9bc40c7814201c42de877f0b6e24bc61985f506ba312c0be8051223e029401e87950f361dc40638bdf03221e62063c19318f501ee05085bd0efe16dc4978071186617d41ae8c4b02fa014488f80a518f600f431786cf00f6323c17b80c70f2a1e6c3b8819117be064e00a88cb178d064601f82c52645031e0be803f0b6e064c0c88313060e29da03dc77f00e225642fa4071968a024c03883bb174e000c3bf83c9176216f42db892f173617042dc8b9d0bb62d42038c3bb0efe06cc35d812f00060e0c9b986cd098a18b41c3852500e2040c028911f014a0d741e485bd0b6e24bc049803d0d8216e427d92ef084e06d403d80c717662f345db8bb9178a17042ed84d1165901ee5f18cc1029e01ea063c03d000616dc25180c70ed61dc43f887ed05fe2c3c58b853b07190bfe0018383156e4f3c83641b597ca30ec3d78bcf191632ac0a784d1053a4a920d9c051011201443bf83c90b7a16dc49786c10c4e1114221877b03661e5c395871b193106ce2de877f0b6e24bc1e48051084e1114221877b036605240da41b386ba000c36086270c5e1b3c2dc8bed17d62fe49e7817d0f2e176c3fb872b05fe2fcc53e87a102560cbc0d941b58b7a1dfc2db892f07920144213844508861dec36786bb0d821b345a4835d007e000c1c186270c5e16e43cb872b05fe04ac04382230f8e41b42e08ab7279e30b42ed87f714fa1e8419581b48f8f16dc2aa88fc8ef71dfc1ae80030b6e16e46268c3917fe32a4662877b0b82176c483477b828e021c11f8c94874b0dd41d2407b81b200f40018427088a110c03d8ca701c60dd43bd87f507491dfe04f877f1192028462c93810b2e31723d8c69901b91ebe6018bb1070e33123cccc8f0f2f08fc04347918b6e16f461e892f23411dfe04f809916fd1d9e01a8033189117d60508baa8b97014402c813e8b0f306c2cd8c1887ab1a149bb400380060f0c00183c507aa161a2c5c5b9272a28322c3c61f0c4e1a5c0c78cb50b4a32fa29bc6c10c4e0da4392450b838a07fc113934887ab0f0400143ab95f6258c1858a5c84d303bcaa740c386161c5a05bc9db13fe0c2c499407b9982329c2688be280e302dc9b840118ece01a2005cad314b6042c474400380062f0c0088c9f001604cc2d48c128017000c5e1800b015e004436686bb194212f459b807080172f740088c9f001632840018bc300f61aec36684bd021a09a2008c0c30a0a004216ac95d12c10046061801109c22f740058ca100f618b430f82d4821b18b430f810c80e3447c038845085ab11441e3841a831f16dc2dc88a08187063c0018bc327ba2f740058ca1193e030c8b5812504d31674609418f80062f0c9ee8bdd001632842cf83c71939030e0018bc327ba2f740058ca10c5a1b3430f86bb097a030c609810d8262108c22840c380062f0c9ee8bdd0016030c64f400b80062f0c096800a80f7000c5e185bd0b762cdc9b7800b82662fdc609807b0015030e2ce8ca0801703c40558003178604dc63a8b870092026400593a30eba1d648c887990efe1e3c086817906020d445a28c67188e32b454d8c2e80f7000c5e1814302962fdc3c68ba4802b02bc88f40118c5a187c008801508462e1c6518ca100f62fdc28586cd0a4a000c5e185b70b7a114406a80c3034630bc63a820312ba25ca061c003178603549b48015994600446508003178604c400a407b80062f0c0088ca11946049400ac58b182500466518003178604cc2cb8c12801707d410190cf185d) (ReplayFast.packedGroup 6 0x4b825f8d2c105ce1dcc18ac7df06291bbe23c85738dde15ca38ec47b0e392fb606e8ac388d6119c5614beb9b2e3bcc0ab8e8e97cb39f477a814b1b092ec65d8815d028e05646b24bb189e205140a18d6e8e3717d438d8143029235ea123c24724892eae5d58bb08beb2f9438d85f497cb35fc73a81651dfd2f7e6a3858f1a912f762ad8db71996080c6d44bdbaace01a25ecc0f9263d2bae2998aea978f06bc2b883a3178d2f5623e920d16612f4e37b847d0a7654525e6c3432305232e36788ca978f01fc3359169050e1ef430c955e978b06040ce4bc38c5a189c22c4bbf80b2017c1294bb98a8e1492571cff715c51c6e0a2871a8527006c1494bb7830e06f25d9c0d91dfa050c0a58d8c97633bfc2d58f309757164c2cb8ef8974b42b49af4ba39e5e16ac77d4b9f9e423c8c1fb8cfa973b2e747ae85a51eb52e762d585a920612cae5958cdf0142335a595c09d01323872149c01905252bde91981229357076ca7748fb95ee23ea32ec65f0cba196c4d5477b9a6e1dec0fd82031a451dee3bd8d1095f716ac2d4908484a3189430e825106ca095a52bc20314a717044ba499d94ae2616235846714a52416482868b0d0e3cca482cf090d0a3c3247dcfb103fa34c247bc1fd1a65156e57d8dab03fa333a2aac5550ac615742ab8b2a8aab1554482855111f515562ad855511ed23064ce8985067223024cec335066e22d24c7c98f20aa165c7b4498f8b2616ac7b748b7933a22dc19b898e97370cacaa14b95865e2346193832d11a12e462d0916e9713165c2c78f76970f02a40538e7c970b3df42e08f7296fb469c2d485ab20d523b62af85550ac623b25bbce870296363a5bac5c125b12ca612391c30c6914461e985330a212ade3389366947f0ed43a39500945f3ebc80e829b1ca9286e145819e91d7122c55e43ef850642a408583ee8f7319ac3b1c07f0f0910e637b81af074610e441b43efa4461ee21f6c3ed07dd12f636984bd0706000a2f0c6650bc1184e03f8b0689b3397c14d8fb688bb395472482bb1c6902ee309854b15ce117405d8b751652184c2a384af0d7a1364970450f8e66286a26ccb4d14922a1c14184b116b616bc36b955489631814a59445d8c262db205dd24116ea2ca43098547095612bc24184b10da211dc2a5852f0b022adc91f82f7020604a4097831b147e15445bb850f145e23ac415883101be45fc3c58e0b1dce33d476f84d902e211743b180ba947f28fc48280df088615742d48ee696ef246c8fd882b22fe292422185a915112dd6309848316792ca63098483167a184c37b8a488c271cb42a3848308ee152c5948ae5169647cc3a38a470c260cdc48c4b298ab615545944b738bfe52ca5abd24f098102d69f5852b016a035a571c2b1051606e2446c0912741217617e93290d9e0a4453d482f8b620e8c84a47bfa78a0fdc98b471d876a1554918461181561334071456f865e2b8a1dac72f01ba1cb45238555111a1bb43968b610ade2cec37e866d0f7e1f5438c86f10e3a53f41da87568adf1554446872d0e321bbc2b7871d0cd21d5c5ab8ae50a661842309c555111a1bb4309872d16c1184e29786130e5a18465238555111a1bbc38e861110ba20c43c5882b22fe1cb433489cb12321c643ab872d08fa155454480df105e16a40b592471509184e2aa888d0e5e037433687bf0faa1c64396875716761bf452386f10e3a53f41dac6130cd22c144e583b504e217c448c81a716e60a0c13f8a85259228725b9c86f058e2a14166833b06d92dc653a89dd24762522376c6610dd92d5e32789cb2a0e2c125aacef7274a509a5a8c05700ed2d16326869c96731c14a4f4b2f8792486a589c075285248d22edcd451a2e176c6a745738ae6037c89a8b12965b0cf41b740b38166035a589c573218d2c3e15f80e0940b1bcc1d186630aca0f6423e90d308651e56502879520260fdc807479587f61e52502cd211a3a0fd468d426b81e628141354afb83fe07ec6644af783fe07ec68644d589aa0cd41978a2295c301841f84ad38d9a54140014ac18dae446a55ec70928fd2ade36686c30d921af49f141ad865206b255ac55d165d182e380860a95670ccc5604ab186124282142c70105092a6e1968af687af1b441eb46b9865a1ae22d6c6d90b5917ee38285fa8e9f14c43a7416f8db205ba4f2c6d92a7118c631889e48f370c9c3cd411f80be047a545c70d24a10f5623083d4818719240614a898ace4a0a541c327167129e605493b0810b0fac0424a6586d609d2269c57b09a5207619f881c80d70cfc0354a5d815a498a3b4c0ad0ed129460569338856302b415842b7815a0ada159c0ad05651ba605686e8942f02b49804a118e0a2992506c1e122cd1436382850c93cb18949ff49db8e0251324e1c70321c51f1e3829448800303d4000406b83c245da003c3f700121d740358007001e1f1a039c39b091244ec1f280730845270608e935327f126e60a28d78936318743118458933f05440b18e94915f1adc35e84f6915b168c2cf8f8c915722bc45583a31159260e8fd91e910d9047e0f7811e88ab4594237867107be0efc22a497ba36e11bc327867107be106c1c1800322621b7413a49638e1a0f7c237864f0ce216e44d883b50dba24cc22c495988a6113431a42b5815a0ad24a8c4e101d524fe47984ff11f124d607380eb09da)) (q (ReplayFast.packedGroup 6 0x404c7fd90051d5e1c540b189188edf024404e8db8841f083c3ae876f055a32863428eb4993f055c7574c999932336264ecdb90d0a36fa107c685041e406264dcd250d0a347264ccccb1a3a33a404b8268961f323c5878ce2991f024404e8d88961f33dc5878cf88c8319040cc8c8f1932035499b92672626120c64a4c998c82066464780d5015a2d5c28286c3090a325612f8bf6991f03540568b25191b1b445ab4c7b98f602640508d1c98f7340404e8f4e895f12bc6c980911a01024e0498c8d18f52386235846711c1267e4cf8d9e991b027404b8cc698f734140488d9e81270264050809319a131d674a86851d3930e678086851df11ce66cf86851b4d0d5639c8354933f267c7ba48619b8a35d44308dde97bf052c0a78dbc975738743428e208f3703f40788e008c83066413282250c820b340068bab06e22fdc399833f067a291c4e58a850cbe1e6c9128b609757035413280ad0d0209dc5fb90cb11bb1b0c927485ba5ba4b6c6dc411381ee044c0bc47dd9e9e1a147aa46c99c8e1a14721464181aa0abc592828b033e47b48e2426581aa099425f45c99b263a2c0b28f52895f02640498cca84cb0e548e2426188fa216a112c3cb0449066639987391571003600683cb04c2121424186c30da2099406a87dd017606644d7825f86ce52e20ccc2610fba12bc340800d0c82181c92d80bb0da2035415b85c9033244ec364867d04be09843ee80bb01aa1a0400686410c0e1b4415b85c9033244ec36484af24b60f2412c83710e4223743458bdf0e66263c0ff897e91bb09843ee80bb01aa1a0400686410c0e1b4415b85c9033244ec364867b0cfa09641b8808d0e42120c24480e9079204bc3998bab0e362462320c26104ca003405d86750d861b4406a82b70c82237417046c98d9a1b2402b94a091bb02ec36190cb077e4c823eec22500191f6e06a80ad16ad098600683cb04c11d4e8658bf68c2f39346948dc518ea3aea1abc35723910d867008e190296354a1aac73311b9099600683cb1872098600683c52551097e399825e844b03541e284be801b096406a8497001a0d8448282250d0e0a542f48c450152032c3b8875f05521a2c82b42258d0e0d5409a800d06c2096448280d5052a125c62280a901961dc43b987df044a1a2c014908720ae3b8c38a835701de0c64132803104c21d4a112c355044a122424180e886c30d5400680d50252049c3438295092e17a4622868b0136415c843871506ae07fc18c87db0fba1dbc3af92fd01950d56006861701aa1a1c62290df04b2241414a879f0eb61e3c9bb809f06c21f3c0a4868b013e02b414a8cb706aa24d48444617801a035424b8c7b0d0e0a542f48c4521be03dc06687730fbe0d84345861720ad31ee00690df025e1a1c34585a3210d31760a58e80987b2edc619d0d7056d201e7388d4b1dc641c40a6880694a702b40bf913b16ad0d5607b8f3320ae3b8c0548355186528560178d72935b07f45294081812a026c663400d801a0354056868118ba152c23a8081187a1b0c05d867b142a1c92040c3c70101185e39981ff0631020662e86810a9611d4040861707824aa230bc6c3220e02ea1a7c9ad0c2d020606a808118ba1a042a58475052a125c2228c8d069e323c3438e9d1ee2369c685809518f5323e3438e20869f125c04f834f01ee03343ad86870f1e0d840bc8c8f029616a46fa4c8f8b523ba21a7c687069d323606a918d027131ee0ff8c75808e2f6a636c15302963bb2632cff9004a05fc15b40e18296054476d408198ba1a042a58475001a0354056812f187a0eec1e386c3091202eca00910701ce111434382e106c2035436882b70d860a5424b90cb21ae319c040804500ed0206632808101ee03343b987df0b52038482e4081813e385c7398e3d1ac2051407f808098cf4f2c037913a98cb43a46d38095186131761e38c5686c30d5c1b08f7098af0354626c3c1097d312e6818ccd19d6052c625480781ee044c4034c4b9a0633ac07b80a7253131260a5879298731b44592400d8d0e0032040c22701010d3e2d48e72801b003497880d5052a125c528834f1ec6394c813809f01ee0d54066875b0f1e05e40738ec3029e050c0a5903b1e2e37341c380592066048c2d0851b20710d3e006834f164a1b4406a80ad052a125c61e81d121be03f461c8c44987b0f041e384c29867050c94c479d89d603b2006c1b1001917a63458d4a844b0354056813516ad06c606a8b25055e435c36286d121f217a41de83b9255100360bd8c3d04b2306406a8295092e0d2c6198e531fa2409c15687730fbe00348168bf7067e038634087a11396097418c400d855a1dac3ce82c5044a03840d88159001a3c5c0938d2d03fe026c5ed4c33869630f412c8c19052a125c0798c4918660ab2624c0d5187a1a0471e82bf188f1e845234bf78d022fda61ec0d5187a310c7064c458d1639c2621ca5101cd30f612c8c19052a125c0bd834b14a2039c76180f918730334619c7730f960b62618ce2104d23a72617c64f2aad1e1e3c392e092631cb454244258aae1092478c93111e130b630f862d083d309e1088076984700cc0178d909833305460c81d3038a3f4260ccc151f7e07247f94c15838e07540e88fc6982707240ea8f3e97ff3d240e38f6297f73d840e38f4697f30a6414e8fa68813102403b4bf78e5e) (q (ReplayFast.packedGroup 6 0x3dc3cd400980120b0c00742d7857e3fa2007c02d0ea21d741fd93d5001e4882161c75d26490946019802f1acd083e5c28f3c8363044c74f829d1d6d044e14c829b1d4103360178d78819711f4a8a409d9e9e3c240a18eae807f00fc3b78c988133165c57d408b8e66272a02ac38f1ff101060ea90f6801b3a0c0a68f24800f0f1c0038199041e0034020808b0132015409483671e124014282831902b203ac757405583320034107800700aa010404580d51c86316c62c834b0a8e02b414a849718f63d3c09c811300b24634757814d029e401480a8bf7067a1c7ca1240999a3a0f2c24b80d51c860a547f780f9019a1dcc3e58c430362305416b84888117015406a8199041e152c71383cb077a2fdca008c3d103a4e9202ac00701aa06641a5820f001a0a5424b80411c8636e402a8099011604a41b38f09200a057418c408b9a3a1dbc6dc8e43092e3d3c09c81131826022a04ccdb9026a04bc42d8f4f1e12051408940559b7203547218ffb052a125c7f780f9019a1d6c3c780551a3a1dbc62183cb0911022e0a58eae80ab04d40978a531e9d01061e58007041e12cc00680d5052a125c0208c9b17ca1b2409489050152012406587710ebe4f146244041800e083c006813517c900460ab8eb4800f0f1c06a8199041e12cc255854b0a8e125c003836b06ca00441de83cb0a0a015409c8c130082485414a834b259208f4ab280a523fa0c64213808b0132201c04e8e65029a382204ec7330d0200a407b80cb0eb627c46238b3b01be3a9a04ccbab1f1e3a547a181c904d1022e01e8b2b019a1dac3f8808b0132201c69f8d13279e350a045cf8f1efe3e149e78f4280ab389c028821104da022c15b8ff90bce41a2020c199000e0354008836b00824e9490a8138808303540cc800700220f2c1de836b041e12cc2a58547092e09b49648e270272559460980a50d0a16ac02a864117563e0c6188f8707ee01049864055813a02843204011879603540cc800706ca083c24b829506960dac008809305862fdc8c18c3d027212cc255868100aa094437d913f04ee07d492d87391142201a128c295092e1a048c1872704a24f442f788a1100e3e3a18cc73312310b0e1e580d50586025c06a8199000e0d945fb90cb23061b1461942c38332001c1b5801101aa04e402a8093092e1a04609827703ea16ac39c42518e120d3415140558332001c1b580d5002204e410784b30a8e02b413692c904a2173c02a92eb0517006c133c01f024501560cc86c50ea500460cc800701aa083c2a580550d02083c2a584b301aa066400383bd06ca12ac0088277042201bc15b86c504ce1c945fb42678c520e047fc405580aa025e0dc8ff705160ada02ac36504da01dc00d81bd23062fda008c26d00ee015412b867d17ed001e06a8199041e12cc255868116d22c9436586c5000e00441b48bf721961c9c392861d126500461578b6906de08fc4e4844b04ee01bc09c40078796025c0cc800718860da41078129026a2c9414580d5055e0d2c2598295092e1a040d8836104ee07d4008821304ce0b0c732815d1ab5099e133861701f203343b8875f274201a40238d8884cf00f464780911bbe2fc46e9421399fa34e40ae8cd08023084c4fc8e651ab638e411580108427084c30b80f918ae033465987710ef21d7c1338860842700f458780cd0ed61dc43bb875f10c2223469c8bf11a61025e1e58199000e03546218369041e04a409a8b2505160abc978834b0966152c14a84970d0206c41b0827703ea025c10989f905864e843b087df0d0a1ccc18c8e6084270a5404b86c50d02172c5fb8725042619ec4d3832d1339084e36282130e49172e5c380cb0ee21d7c2e593a1173e01b22e5c6851a79025e04e80970d0a33521b0c26d2a76225a003c199164a0a2c362827d0d96083c2a392f101aa0abc5288b690966152c006849718ce04e41e58006842719ec470400781ce024c87a82af069602b414a8c6511fa308c4fc836104262fdc081836f063650ccab4867b0e42001c2cb8e6e86c31a0413b40078cba009c3cd8681134e267488787d30f52445447083610b96071c0034c2381ce024c3408bff019a1dc43af8123008a308c03481f504ed308e0498c4b0b56315a47ec09311fa2eac5ff80cd0eb6308a632cc6506dd319e1b78681042209dc632c33f17ed112e7fc86cb04ee022c109820b0bce112c1c04c2398462f6c3a64c138a0a44fa5ffc0f901ee03bc7464bdb98262ffa244ce43202e3fbc2448eae8e7319045d58739008e2f6c63a4c579a96122467745cb9cda381c72b8d5903aa172a624c68520212f962d587dc94a74cb478449f999be1a1467046419a0a1a1468545cb80620d44624448983aa09a2161ce150d0a385a112cbb117ca05440a68d62841f003406a8497044a19040cc82c324ce12243688483028204fc15b8b25227e06541b583670b96315c364820f19350b0e06a8199015a0b0c5ab86d10d86120c2428c9516490b0e32080d5191a065405682c30b962d5a161c0d50c82089495d814103323234632806f02760034340837106e60c6c8c682cd17ee1ccc1de940100d6294c4508c4716b2272c5b08eb51f8e0b0c4fc45cb8b9644ea632c0d504223232244c06f01aa499c243848918ca319a646c0ad191a0ada16bc03d013a3fbc7578fc3057e0b5a107cc9d041e) (ReplayFast.packedGroup 6 0xcf4318435f8d0a1a2c801435986be0d6443244958cba1a144cf420f8a42125205ec0bd000e2bda070c8e1130a2afc4d3832d0d0a083c0708de690930ccc5e34215842a424a008c0110a0d06160c281b88ee30f8c938460b8db2182a008c3c70021098634382608023004489280eb0ee2152c2bf8c5707960c6443086f90e3e252c4248bb092971b0c35b813116ad218600891250afe06643b883df0cf6432c9d283bd08b11de66098e3f052e3892130c73316a60984430825d133644e44c547718022152c09f83c70972106236fca7d1336289453780df265d09864ba8945127a252c4b9896f0dbe098204ec09d0631178e2f18bd08103027c0404755a80e170c392473986e206622f7c6570439004600885068b972ecc2e5814518b9172e6c481431ae911ae6ba8dc5057e36ca233c1c71fb906ee4708685134e2614233832d08d5064e647899c80231c2427e8681000e064c25b84b50966151c0cc8acd237e15fc33d80eb002204e416f837306de096461c831b067e083403782150bde172c31a863b079e48940458733063224cc32f8a8516a607743aa912b22fe2cd45448b428023001c0c984b70332151c075857f159a0f1c25983cb077a0b7c9128733063200441b48a850ee21ce44998617047a06ea39cc6850e711dc64d891ff10861ce46f78f3302ba41c239cc9f513f20ca4235d02d20920a6473540118326001c25a84ab033212cc2a383c7159a03ac1e583bd05be489418c870906da316438f833f0da631ec00843d59b6e3c1c0ab8eac8327064c09d84bb097204f434083c7000e0f2c91293dd0332084c19f82df274a0dcc2f787330632210c46f859f17661dc4799421385be0dba0c9c3c7000e0f2c1de922507860664566819306d20dac5f885c301d604c41ea857b27d61de431191ff0e660c644218ac3140a084a1eac31908d60f5411e8739052524ce3998a468e73167c399868513f224cc83043d5837e0a4c1ea831888d715fc4d891ff0e7209b40d2846b04261ccc4218a05a10e41ec50283fb145911ae399868508d627e239cc1bf05260f562cf873301161a144fa833320f10a4e3408c8c83270f0c91283cb078e064c2bd93eb0ef2188c8ff895115861ce418c419387960f1c1ea88e503322b341e19225077a001c38485e701d60b7c1b6871f067e00449d28087027e0a4c0c940118afe24144d891ff0e721a2c342801119391ce64828739182a323e34381571dc52a4e1ac83531e9525864b0853312e527ce4f98a92987309ec4dcc33f04ed1f7611f808c813b1f744828143013a1a2c650409d8fba027434389b88ee305146f747358ee21cd44214bb197623df474e8159187117a664d86870bd1323630b8c4698f70a4c0434c45889a17625f8c725297218a49f546c98d921a1c62248e597e22392244cd9b091205140a18d7097e31a2c5f849b99372241262cc3cb07a930566dc86871bdd2fc6342901891cb404c34390868bcf179c474853511c92ece74a8d9f02ae3be24dcc1431dc5237e5f88bb313723bf2114c22911be305480343d5a6ee0f543438c588fbb437c3ee4631877a0f0c2f282f7246e18c263ac5492ad131b633d87090ea64754311846898cf01645d590fa98cb3a640b18da297632ec479581431db5316e7ba8e9502b23be262bc3df22ad314e242956e98970fa41ef854c97ff31b45ff8d7c9893146c2a64c33823a15fa618cc23026e30b2612d0d7176e0ad20c3c5f12642061c86e4c238c3e18b420d4a1b8566286c1574c1584563f122e5c6cf0d9a172a609ca15053a0a647cd47cb80621f2a5ffc14f1bf12fc65d98e8486c30d840a781431e152f961dc85c29763051c0a68e88845308a446f4bab877a2f0a5cfc0fd21ed087e30f862f043d2e1e10682150c692e16311928890831874a5a479ba2762102007c00f0f352dfe98c867d29a92cae1678a30961f01740474afb8302068a39cd017133a1ce2420c6e310820092502ca0520e12b4e371932694a70f9c22c4a159f3a3fb414d8e4088d724cc2358fb915b206344af4a05a0660af477149f988d627ea4fac46b145927ce2998aa6937f27ec29a89f4933b3c2464f8db8842f3adc80e82c51f91020e10b8082926711ac572830914b1240e4bf83091291223646388d5060e22c242dc843111a216a47ec5350a822b42446d0711e660b9c82b481d911a207472c829b1f61223640e8299052e38b2430c9bf12e9216e53e8a6f14c62814539481d9f52393414e901e900f00d4019802f1b610fc6014802d004e3372010c3f100411f2e01a8a148f372ffc6fd80f31c311de62bf93c727d5119e23389f28ee34e5c554476f837e3062004c3fb00110fc604f8c7a804331ec051809b1a0900761f8801d00411dae17986d28ebf1d7c0a181491dd91d7e744814f1e711d4e1de84568ea3000c10c8b7f18a6317c52b8c248cbb369c32e8e9c8e73467c48446cb9dc60534838465d82c63df2320c6bb15a5185e30b90291da60afc7ef46178c2e3aec15d8ea68c2f0af41628fcc871f0af41628fce844b08941c745ef8bde01bc13b45ef80ee309c92c45e58d7e1792133c26703e5179e29985411205172e060911e89e3503c549425180620942244cd87029639fa225c1531ac50e3e2788bb11afe058c73a43619cee0524759434d828605340a78f2885873b040a48e78801f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x122c85c4655a82a506231dc5310e3918c6081871a8c230c9c5cd45e981fe1842071c0f101c517262c488ac8b871bcc90844f18ad61ae21f0c3e1296112ce33887fa850f0ccc14344af8cd6284224ac5570e951096385943c8823195ca3143f98c664c221f5c3eb029205545fa43eb992e051c60043618e5e25e21afc14f02a635e21abc35511da10921aac8ed11e10b5e397914085270af415d8ea884f716042c283e927d5093e3719332847f1354106c20d11a22a1a106c4d51399064e30e8625049d0276189830714b5004672e8e51052e38ba005ca1b0349001e2838011013a001c0cc91f1274a064a003c007013a0044068800b096e314c9ec8199067a04f4ab28193878e1d4a091c76d25d103869ce8ad88017027400384b718a612e400893d927ba48e41e387530326454c8f8823f024a04c406a83cb083223942f4890502460d541af800b0d0e0382005c4190015048e2f488e508324db41aa873506be03861b08ee2813b141c0918011000e4f7404e80e125de12e4340923907960832070c0e10247001c9ee8123000e12e43408011247202741e583f9041b12bc13b91f104f5048e008809d000e4f7425b84b9078e106491c817b0f8647c41b481bf15860a4a070c131000d02761e38011013a47c400393dd01c20f2c04684b281c30f2c008809d23e2023400393dd024a172204ec3c70022001c0bd83cb27ba02748fe820c80173fec3ca876d0015014e531830113fd001e075800704c2014a003c0070022014c0708357220d038609180112472014c1e5841107f218c428340538632001c208812300221a041f5801124720fe41e3850707960384029909d184e2b4c16b43eba20e1b041e38c6d23e20faa208c011000e048c18c83cb09e24e948f8819886af0d5c20885c30a0d0d5e1ab8ac88247001c008817b02460da439386b70d8604d4927850682470f1c0038011024604d428383c3280e170c3914123802205ec8f883c7000e4e9409381350a0e0f2c9ed88e50246179a1f5c49527b10d5e5f2850683770d5c0dd4007800e09841f54631a3da0b5a259c4f106310fae02c8006841b13c41aa400781d60f1c008819923e2001c88386c118d9064e33d83c70ea6021c1f59570800f06640038193041a1a0400883f923e248e428383cb04ee12cc257d36d05af1ccc18c8843095d08360a08193800e0f1c0088199247213f41b48729074218740c983c30a0e0f2c8ff854702521ccc561885a8327141c008800703320da416b40078a0e08340038199002247c41e3808d07960f0c0c981290b93048c18c4193a3e2023447285c30e4e1c8c1b3861d0c5221048ff91f7034a2b0c0c985e689e3085434384af97fe3e5a0c9c2190326207447d893a892b1d4c11f827887f31f748f7808c86c3056c844435f85ba0d7c342868b07f21c542788ff283273abc80a81651b71048e48281230326305216bc7270d6e2372110c47b05d5085610a85c881030204257421597be35a475941bb95264722091c6850d16406c75a81651b7d03862fa85cb0d0a1d7a05ec3611ddd01661e380bc807f26a47a640118a0e0f1c008803f016212ec25681bb0af60ef407080592aca49ac04340e18af619ec0588709175626c422c8c670c66048c438871f01c106ee01f8011025a15fc59b8011007e04940dd871f03320dbc06a82de8377004401f857f024a4894256852320d20f2c25d84b902061c2436981bb04fa175439981990632210c8658c3326de022c983893306e60ccc12c86df221e07743e987a9108e4a7c8da8afe837712b425d86d303064dba070c7090e421b4c1799568807f004401f80e10a0e085409793a525de15ec38486810c820f2c09391430376083210ac03f0022038428393a5213a049c00382df0caa0662108c779142903861e58011007e04bc07041bb84f630e413b836f24d60b7c1e194a30516265c0cf88c881c30f1c0708507007e004434081bb00ea049c61c820d800e08420ddc50701c20f0c3aa40e18a0e1904008803f213a049c00380e10e4206ec2918117041a08460cc82df06e50836029820d042906ee912857f002200fc283870900a64274070871f037618ec39083c702061ccc0cc8b53067a0cfc8df8a85011624cc1de884f03ba197c88584588377190437182210375038601f8011213a141c09383c700a64f448c1821105ae15ec08e83c30b861c9433e873303320c644218371092a1b2c61380e085af52e435b86c316ad08460938ad304221ce20ddcad3032e1e6a01fc03f04c20f1c0dd42618a96141a0ddc03f0022050409480bd8786106201fc5070c620f1c008870903761c7c0cc833f242a09842bd8bab017a00fc25584b50da500fe01f814084c300fc008857f0a36050201fc1bb0e420c6c2838007092e18c41e3801127a2153c27e817b025225341e583bd244a0f0c19f836711ca48540df8c1905ae15ec22c89b10bce2e148ff873304c21b24421803f04d23ad216bc8e50afe14845ab86e30e6624cc2cf88431dc60b5c81941bb8a0e001c0dd8213033106ee8c183cb0a0e001c31883c700224f440bd81290786170c39290cb0c3a19ec90a91ff0e660c640458843037641c46f781631dc506ee0dd89850d161f0c19690088c63004408e85070c62001c16f463180220f1c2bf8631165a066232ec71f0ed518c6283817b0252) (ReplayFast.packedGroup 6 0x32ae384866f0e3922e645c927b14891c76327871d0c6932a61e283c10d3d13b627693dc91a718ac31286050d2e0f04a5940c7818e292245cca451172234a652c4b70a0d30b66168af099471c2c87246858b061a142c24b0f8c6a25645874b9991b62e644634ca18ce218d421e869c8ed71dac6508d9502ae3a32650c145028635aa64fc72d16093276392878697470cf43c34af795ee2e8a432c8651ead326e27f8a38993312d43744c979cf6052c6c14a5b9b9e3b140ab8f1893532464396891a9337296c4d4899b1eb932560e881cb1f49323e2bf88250b05323633786710b05304e35b8c1292270c6448949a593461cb44d24c7b876e154c595438fa81e2ae210bc38f042e3b1415f8fd298db250c4a489250f3225da633c625235130ce61989ca98cb1c9c1e494fa98671cb44e6446783aa119a1c7c217057a0aec7514293871e0a4c75f44f589ea30cc36889b498bb380471982c51c95316e24184f68203040407c8e5a98671adc35e84f4940330cc5004b2b93fa2cac54b4a5b81fe296a62cc39108392fe65fc8e29052e392a62bcc57204130ce6198a9c98af396c14d8fb2898312142604c53a0b6133c7664c3981f6380a448c657112130ce1678a34985f0b3c51c43218dea19941904c2d89fe2bb21bcc3bd06f1143623e85510a1928865028b3c89a31d1450f44cb89961344764450f8a1e28825b3c5b11673199459c43b796ce2a92190c1af064209fc16793de86f30de41db4c278642199495c4c1f8c9242da60aca1f0db62db25b3ca09059e28ea421c84316cd304e36184c298230964a754c019036213a266d04f209a133476340738cae01ca1bdc37b15c12ffe37194b28ca7194c1cd86e327ed2fd62f9954c906f09c441b85dd034e17cc0c989d8897b1b0425e41eb83d653d220dcbf1083521a637b828310cd15be339826f27dd0cbe197856f10d1136626c902497e3188c3148696959311fca0f4a15942a2b247bd4be9965a3bd40b38e74910b06644424be5987a0b7a5efc5ab1bd5142e023850a97a300a492e8a78978f09cca754bb3841e1cdc4684bb18d761b3484180029757000c1c18c2c97330b3c466420fa0fe2c7a05fc0bf041d0a8e00582a3034912f635d86cf0d9a12f2569c2670a82252a133cad3159d017e02f826695972b2c62d47958f2a378c76b81571e4d1e563ca8d8d02b235e252aca550a8229a25c5cbe702ba2e62006c00d1df63ddc0ac8e96965f2e2c5978ed502ae3782597c15902ba35da04cc09917552bde2d48af6813302645974bab81323e4c2c98f8897372604396897e830306040cf4abf957e3ddc55f8efb02ba36825c5cd8b1e4a058c7414b77a3861a4c34785d8855329e496782a8942b2b2450a4b759bca3ca40ab8ed8933f41d477381591e69238e47e8b4b0a662b922edc5db20e520064cf880091c3238c4704b53a00237641138fda966b2cd40a390c8966b3ca40a88d8e95932b2459a4b4384e2485259ac34d1d0e055473e4b2f8b4a163c7c64b2d82b605847484b238b4a3a52586c58f1b492bde2d28ef895a713fc5634acb9596051c0a18ed295973c8c0a68e8094231a3c5084ac9828e050c76c4ac3828a050c6b6400da536003255fcabf1e4a05146f04abf828e05446c54a9383ca55b2546cde51db2052c7bd47558eaa31947bc4a6f9cce418a531cedd029637a252dc0f502023a324d4c0fd01e23af247bc9a91f6623dc7fe4a159dfe056474d4a118d2609cc5a84a058e5a2cea4b0c3df0ce230bc1dc845882f303c40bc495d92ba2582454c8ad1151245e1e08422907b20f448b49ff83fa34d21f1c3e307d211d24fccb2f08e9245e52292ad122d20f6522832b13f1013618588d880970134025883c93f30cdc46949f59a5633c415f8d14935326a468f82031f3d27ce8108fd7057e3b224d4c1ff03f6343a4d3c34906e1267e0a681511aed227e69d906320ee295c7dd45db9be205447c84027804e176c44f499d959654845914041820201024cdc0f31d2d26164d984ff136d24ce499878692f30f041dd8380894f18d402b84a691c714fc2a088e292e73b940a58df092df0cc419b8a2492972b9429e8b1e926720d42388585119124161e283c10d3523962d48cba91a323445504815902a2c3427f8b2091a313fc54e483591ca20d2464c8c911a123d60c0889691e33b240a58dd491a323442c785971f2123b60e78b7491d3168c2cd8f7691cb167c2d1859b1f1123262c488c891c323a429e88f491bb1c2c89b48d1a11616a47ca48c98b36168c7c948b7a3f61d1c1da48ad8b36168c7b548a9a0b216a47b6474b8ce211bc3a591b68dbf165c36f486196421cb458f43fb80060fec1fa8b8a90b719bc9f747fb9dd6512c79b43ff87fe24623cdc9f30a6a1504546479582ba058c74247798ce6483a3b5ce791b02052c778475f87960f1c34d47558eaa05340a58de28eab3b5c0a88d788ea70f2c1e3869e8e97176422c4739883a1a5a39ad51305d2076c45447278c4618a434e471d880e1a722b7d0ad0add1c6e29f94948487470412146df8b263e2a365c32d0ec908de11b82410c690d7ea0b835f1dd6052c6fb46c982be3662318c611066a22da2fac3750751112e31885f516ee053c225422182160882146c72f1235030614680c081c702ac07143eb87d6307c5f4816118211ae659b84508d0b)) (q (ReplayFast.packedGroup 6 0xc1c185b70b7a308c228864101aa04c49b4899507f60b540d189bf013a280a086d10101c30f2c038c071005e2e7c00a86c7097a087a038c015166e1b1c25e802f008a000c1c1810c805f00bc03883cb0c4e187c8cb4071802a0f2c0c78cc2805f00540228071005e0494642899517fa005466180450d82189c30f818f0d322534649872505ce24c4095402f80e2005465d80031796127c01786c7097a0114313861f0d32218458f8537080501c61e48015174d011600a80030706073403881cd078e011407085f30c4e187c0c883fb02f906462de85bb002a011410e864101a2009406a8b37000601bc4ca895d0b46305c60683f5013a26fa070c045039a0f2c61085a1078e32d2038c3c7184501160e683c7000600540e680710c820f2c6618497070616dc2de85bb1962034406a8025008a0ef465383750f7e2e3c0c8806f190a26545e18baf034610ac58083aa80e3005460d8071039a000c1c1850709920f2c1de83c7194e32c42ca803506ea55ec5f180f10392308c07041c9806a000c00a802d0b7216f423183f7074a2e3c3f8873f037a1e42070c003002a330c60d80710706189c2db861f0b7a038434d82b5112e004c15481f5094e2e3c65688530392429215ac003002a00b41c18b01186e0e240e7921e855300542db80130281087e00a8b1f0a6a2cdc588421d802a1ae20e6c0150b0d05f634b80e18b7216dc0708ad710d62b72017c5b90b6e181c3638015097a000c65d8cc31796127c5074015802a05f40998137043a0f1c1e486c10c4e18bc391802f043e073210ec17d026604dc10e421fa19e55b43ab421d8d9e1aec36680150d8205f40968b491756153425b8c1c82fb08740be80150f86282c9db86cf05661b04313872309a105f600a821d132a1b0431386cf0e4605f450582b3276e13420bec6270d821c8c0be861f0eae1e1c1b282710d2e08fc1e393b9181d05f61e583c9183900be31386c10e461e1a00ac21d002a04cc3e18a0b276e1b3c15a817b0a6e134200ac21d055200540be802f078e04dc096821e86bb11142bf421f879207349c390cf14a209b49b591cc839b000c2db821f135a2f242d48cbf171a295c61a402f802a0874505817d16d20d2c15483c9077600bc2dc85bd132a4edc1b78947039a4da44d68071143a277449d830b08cd07361e485bd0b720dbc4a381c914164edc5b4834b077600bc313812f082607349c0858b178e01dc00c8a130bc6301a0bec015043a0aa41e486cf02fa0f1c09b812d132a0d7486782b1135a048c5e4435da6d229448e6888504de4daa0bec015043a282c36782b505520eec01783c9000600b44ca88850d0205f410f89ad024601c41ae8c2b11da322a0bec0150c3e22141548627082611b450593b70d9e0ad400185b71762278c39b89fa802b087415486c10c4e0b841b2872502fa04dc096878704e211c4663862d0c5e00520bec6c1043a0b8431383650e4a0aa44ca83c7077600bc3a881390a3616048c6817c8ea32ec436086270e4a0d2c1e485b70b7a24bc09784130f0e2f1c45f8e2723421e4c5f38c0d176a303c1738a668553087415481330f861d4429b8a0b276e1b3c15984d08ea305ec154c21d00060e0c367875f0ea20aa43b38137025a30c43b69387219e2c94528826d0a9a47340468003070615dc2278ca507991db63af8767026e0aa44d686270c3e1a5c0c7937a8ecf0aa45058b69276e1d9a0e6cc8b184231a461d8bcf180601c41ae81cd17a11d9e313861f0d2e162c53f475f843a1b04313861f05521d441b2869719391d4615486270c3e1a5c44242a9879620ca10ec21d0266087400183830c4e18b430f812d05520f1c65284b718621d7c2a694930f0d0aa65c582a90c4e187c34c8b82855308745c58cad055244740c785a9197d005600a936b00c50aa6317861f0436000c1c185b716f1087615486270c3e1d9c3af862f0c3e04d410e86cf0b6e16e4303876d056e1d444728b7b0b7216dc303818f0f4224b449e4b8386e622123b3c7670c3e189c34c82a9078e063c53f476787960aa22f1c0710ece039c2f147939982000c016838300e21e4c3a68b830eb62f045f98c9125f10aa636086270c3e2e2c34c818f110a1e1c65f8bcf18be322c39285a9184204a409a836718062e4c1548c689717187c31385b70b72440c3034b839716051c0a88b9696371cb45724a0f8b6e16e49cc8b1a94072eac00183830b6e16e485d8b831916038456b41c38616070a4fdc0030b6e280c4fd8385141d2e9e65d85a519612e7e5d380029707000c61585c1191507265c181d5039230fa5c1cc69038e313a233cc6308ce000c0168c0d173e318a3b3c003005a1d9a5bdc1fb03fe2dea3b3c79306bb03dc07e8bba805f00bc1ae876696f330148b88c0912e926b610f80030b6e2de2472c0030b6e2e0c61589ad1915161e2c385a311c92f262d48c7e974f126c2518bc889d713ac075476d80060e0c30f85bd112d048e091876d25c64b9a017c035005e2e9a660d3a927652ed60018383176916566608cb10b2a306a5bccc05181a2de452b8c20894f189c30f95108107020c2534ccba9ee0d12664c5071265331e4d48cc5811a089265bc3b1037932ce2bb93dc8983121492784c088db0f1c23645d98cde193c2269245161d11362268671088a176434e4caf888a11d25a2c66f1689) (ReplayFast.packedGroup 6 0x167c1e38f68816f0c241858627016e0eac49b45e58bca0c24185893a8bcb179406f8af1285a26da2f2ce7b15863a3a174c2e9082f19bc06e42e9867e0da41b2845f0d160234571810d03e60cf43848259063651c407587a104e623b4414871f05d2020c283841706164c3c38a8ee501be25b220bc85d2805020e2428b2501aa0fb42f282af238a050420b808290bb141c45642e985061c1c29785490a8e141c847885d13e60ba46368af304ce261461687d30c922c0a42ed08f0e0e0c2c389895f12ca249453589769053457422586550d8a1c54159812d06bd1a2ea3d940b0d8a1b0c159812d2add117e0f9845f0d160c2c3d0827312e11a2e22f810d03e60cfc12c831b0d162b144dd942d15e91a2e22f810d03e60cfc1b482590f4209cc34587d10f7645fc4dd87990cde2c9c5a086f701be42a491c86f9034e153ca1985f10d2a0e7c88991ce8d174a848d5892281971bdc065462786120c2c48f445f8f4207cc086828306361d9418485570a6a21ec19f833d0e1219bc139893b211e21d423d847d12d225b437d83e6821b07cc18d8a47021a23343d08273147614d42ab887b1285116e29b80e6821b189c1b28369021a19eca0583e90f7e116c1dd845e821b189c52381f3067e0da4046810d013220a437d868a90530da4075882904e6311a414c8cd12860c2c32a410d821a189c1b28829000e141c52287eda2ba1b14592410d867e189c52381f3067a0da418d87ed021a20a6a4b8c46821b02340038a4504e60f1c2e48507078e03ac2a3810d20be0d7c44647ed919214bc3998a4504e6250c84789d30c922ac2313ca470c4e1ccc52246278af62334518833f13220cfc0f98a470af6023413983690af2096418d81dd00fe4a7c3d290ab12860c2c42f80eb1586365a257d29f07b220a43d243e784e60d941b480ad14a203543f694a30c9a152c31386b5027107e6085856b07b207e20f9c33d07ce288a076d13f01da04e409d801f003201dc0f9840c889f0a2c09c43e786ca0cfc19e831b11ba23ac42e8a7d121623b437c866f2472113c1398259034e08d457183e7158a525c4cc894914c212bc4ee807f06262e821f3d2390a9e09cc384892d0af6162c4a48a6d13ba29c452c86db07cd24b64cc894914da29844ee81d90cd601fc13f828692170cf446a48ed8c0650ca42ec5b111d609cc46e8365067e0cf41b482590636235442e8ac5292e12be4cc894914c229c40ec8649095d21764cc894914da06bc33281d910ba1e9c3dd917f1566038413e827f14ce2c944ee48eb8f422372472d13f0275113e0468087089e006c9b048dd867a2a1245fcf711bb6052c767486b8e02307a42ec36f06e60c6c8d647b78a6e03b2186c30d277e1edc14f485386663f4a1a3c347214d1a1698285490d091dfe19b90fd2585125629a849480bb491402e808e898f15ac1ec866b00fe4a3c0ee832d02162a6c27887d30faa131c04f87a90f1212041198171038a03c43bf4833827a04ec9d2839311bd1fde0ee86f3035e3462207c13d02820344ab24405881e101422c456d8ad615b4583446987962fc423447bf86de27241b941c98dae53a20beca15039205f200ac3a3002912a62548a2f1a5e27da3c9c30b116511b6328846c8f230b8415843118c9a181434b430f861e279c1888938861f0c4c187894e87cf0c4c350418987ce0624012476d8ade16848e1918a8d170eec8b1422f80fe1ea440492810d1608ba3b4c10b0db20a0418487170fee21dc30c94a488731bdc21c405d80ba11623b3d03d144d13365d286ec899713342658c528ebf07ac2b2424b811a092c35d475186ca0bda001c00319451136001844c8d1b000c346471d80061c723a5c0031955176600185d88e7f000c58746df80063282151c00305451b760018b768da7000c50846cf80061d2a366c003170d1b2600188dc8107000c0414237800608da204c00308111b1e0018c448d83000c63a46bb80062ca235cc00311d51ad60018b508167000c05946b3800624d232ec0031215190600189588c6b000c545462f800653e2316c0031579189e00195688c3f000ca8b4607800629ea2f1c003226116f600186dc8b77000c87d45b98006450a2dbc00321c1168600193b48b2b000c8a242638006098a2c5c0031fe9161e001876880af000c02b443f800610fa152c0030549159600193588a6f000c995440d80061032273c00323a912f600184e6894f000c878446d800643aa233c00321251166001863488af000c36944398b621ad455943fb811a2afa1d5c07f03ba06b21d2c6d916410b5600186710c4a18cc16a43758c4a18ac34b434d96c20e8c59d42d5889a1162017c6b3005d090e1218b4a856b370c6d782bf1add0aa600187090cb9011632881e50089090e5428b3b148e49d44e5421f811a000c121421d864642d2105c20b2836054c0a78d76841749847c941cd8b961f74565417d942a05f45f4834d1cf907260aa8be8832306440e4816102aa05a46bf41c983222cd477f815d1b4906460c881c90d923bd20e4c14902a636120c8cb351ef5063e6178a0683032b2422b417d82922cb2095c2832a4d04362c486de81c31574948409da9ba439a038c20b030101862ac8438808b1c3442e402f8de64e2200ec061003900562b28bd4800701c41e3810d00060f1c0384003802a2cdc070802f008a))) (q (q (ReplayFast.packedGroup 6 0x28748c1936313a614d44638a1303820ccc0d78fe30252084a154c9ed0e6e28720f0c7090cfa0cfc03581e104da28343208b7f043502160858aeb103626aa02bc057010909e640d8aea84a33c4475c81571b85090607380eb0df614da11dc45b09ca03aa074c5f31821024e05780e9232a024a104cbf1041108b600d93e0831712b422b409389ba0a92036d3a5238616847134059896a12ac154400f845a4d8c007946906824a741a7400f80ea003c2a58059072a106202cc00f0a9609042f1822d26524d8c0f2915126b601d4386840500b212fc09288c908e6160c19e827880b3152c02c400f845a4ca48c6935b045a09042f1801b03ca4ca411b865708ce0ba48a8936300ea0ae41a8839106aa04a4007833d0b0601d432b822d2652006c8a8870d0cba024c1f981f505ca339432a8d5106b201b4985876105320d4c18a400fa6b608b40f28851032e05fc9b193290cae006c8a8870d0cba090411b846705d20d441c882b903060b8c03a915106aa04a4205852f03ca21440c585e3001e024c12883f303ea1c34374823b0796141c5ed84a7214a339211dc3cf02061c3404c8b9d239e160c3b882a9097a11dc1db8b2b079a144c70d85f3105a0d4c14c883f13de08ec4f44391a2a201d4203835486a308b4120801b03ca4ca411b865708ce0ba49b1915100ea0d44203814106d20ffa1a8c22d05d24d8c8a8807506a20d564a6814086a30ae432b822d2652006c8a8870d0cba0794428817f04a24d6c12085e305d24d8c03a83f303ea04a40498359001e0ffc19e858306aa34245fd90a4857308b40f2915110a2060c1a882b886b345440f28851045a060c1a8c75105b90ae69ad822d0482006c0f29329046e195c23382e902e601d40a091510e1a1974428810326c6065c0c186e9080e05cc2f180750e1a0d6454994692aa60e443b884a7173a473c5cc8b2b05720d442d389a100fe2f7a1c8d12f0a0e02621accba311090ba611b80d685732e641db8a0116560d643fa89a0848318a4116932922a21c349b181e526b601d415c9235083a04a41e1824105d2162c3c3424184820cf4337827885d3160c04c42b9a2a209043478ba304f108b603a8657046e07949ae83f9045a04640128391083e0ae435e83bb07c10ae61c88657083e0f242e7422d846e08b4a708ba3214d08de1488115242508b603a81e526ba0fe43d691510cae1c3411690a7046e09e43378756845b01d40f2935d07f21eb48a886570e1a0464116802528d216e411b83912416107c35f89f8845b045408c8279004a1a3c62c41f38a8e47aa0e6c1a7035e44cc5b0410d8a86480a05bc6f5081d000e0e6800281070eac48c4003800602dc08681f3067e096418d88bb05d214bc4dc8083215e08b40df86f907760ae2116c1dd2866243433281af045a1e943a188f3116254bc48c4083816e000c0418507127e0cfc19e88bb021a0d941b491cf111a2b8c1f381f3021a02dc18d8259067e22ec04188f90dee07742f9840f121a23b44dc440f8cca06bc2ef43e7a86624340d78fe70b563d12174c0b70006020c19f81f306d209dc2838835215e24fc48c847311c211c41dd908120b2500418588aa8107000c05b810d03e60cfc18d8ac513724d1ca4b854f120223cc141853108f623bc45891d91062441439a830b1231000e05b810d03e60cfc19e80030106073491c825908bd073613981cc8107073400183650fd9000e19e87090e421c7c0e680030106525c1f34083867e0d9400181cd0e3e09cc39082e9067a0da4384857f0a8e020a001c1cd04e61c8417480b7021a07cc19f833d06d209644468469081e0964139846b11da08d438484590afe1dc400185190d6a04f2235c88d08d511a623481cc88d70ec4207446983e602dc086833f067a0da413988bb0d26223412c879908d206fc91291ce88d323b4486445f911a103e486879911750ba60e6833f016e0da423882e908be1c7c33d833d0e1211a41e583bd030227249d2840f096e04e2234c27306d2473c1f3888c88bf11c433d83e388d20262174c67b0bca15ec9b341cd816e244a076c5ab1d2d02de05b831b067e07cc08680ed039a272c12c8ac516960a0c0ee846b23e9073607680b7039a2d2a121c6f90be1073607680b703e6043419f833d06362cec085828301be159c23e92230f0620640b58a890b3a090a076c33f03e6043405b80ed0af215ec12c831b039a2cec58289cb163e01fc33580e12a7e2c720e6c33f03e6043405b80ed0af60da418d854708be0774141870904b20ba40e6810308d6443a0e6c485224a04f4419852b0b3e073436983e288d71f4c3d4929f1609117e19f80b7139503b62f280b706d203b42a491f929220ba422f40ed8bca03b4345923921aa02dc0868365067e0da423a87bf293246345f68b05139601fc23547bf81ba001c04c468b8cf6134c1dd93668bcb0cfc4e4940b011903b6a4b80b706d2179419f833d292e09cc33783690e120e4c07645e588be151c1af88c9078e172222fc507041e082a05bc73306d20cf422f80b7067e0e4c38480dd0cde09cca4b80ec85d30e4ca4888e4816f0ba422f81f306ca0cfc1b480b70d16502c3df85e48d1702342f2c65506120c2c49d83ab84e61e8205bc2e908be04340f9833f067a0da418d85790af602343d0854f04b209cc2f281030a3602dca0185a3115a) (ReplayFast.packedGroup 6 0xb41c5849b190602bc5de803517ae16c40968bef015604cc605803700864eac3be804880870eec63b40398072024a01bc035006e2f5a01cc039177a00b42d985af07160e2425183f719062e0409a85ab181500e62d985af005a0e2401c8092807b31e401cc3f707ea2e0409b8c82806f050c0a5814f17de2e841c38c86805b00e4605803d18fa02840518bbd005a1f8401c8c0b013e1fa43c7803517ae00c401b8043015231440e881cb18c230a415382db069605e2054c03517ae00c401b87e1005a010c01e8c7d0fd20f1c63c80a917420f2c64489f1039e3104614823d1fed02a601e8c7d0fce1fc405483bd18ed02a62d985b101a5028e01687e10072302c01e8c7d0fd21e3c3f387770fe216cc2d880a901462e841e38c79077a31dc069c42b074d02a601c80a11815028e01a8bd7013e4ebc3ba8031006e010c0518c51015231ac4e48bef0f3e1f3c14a82d106960b8c63040a9806a2f5c9d782c5188208f41e58ff71912073c61440a383a60f2c644409f806a2f5c01880370286052c0a68bef174231ac4e48c51013e010c0e281cb188230a40bf8249037100f601c8c0b0fc21dd401a8bd7007a2ef4053849f271d012626785f4807b00b43f38039181600f45f78039181604b42ce8c82807b1ddc01a8bd7006216d42d980e3015617a4267873b190e31dc027804917423f045c040398fce00b401e80a318fa127c01c8bbc814700f424b87e70fe216c41de8c7701a617d201ec7e10eea00d45eb803d055a2ef201ec7e7005a00e601a8bd7006216d42d98131024a2e045f7804901561cea01ac0f7231a2fbc054803d18e600dc2d880eb099200d43f985f518ee138c63e849f262a02ba01ac0a3231a2fbc054803d18e600b42da85b30fd202bc63e84e3007231dc251803519061cf402481351701028e6058393177a00f463985b1014631f42c8849f015e321c3f387e10fe21dd497c938f17de029489f879d099217d463b40a392a203ea01ec03d078a322201ec0eb09920e4c5de802901e231441e08c79014616cc2d885af03a61a2401e85f718fa21342c687f1190e0ea42758c7681f7165c64340f1878203c207bc393177903ce1e18c7c81e303cc63085b30b620f141dc8c8918ee03c49fa884c81e70f0c07987c3181503ce63e85a718f103c62d885af03aa17e2057c5b30b5e127c1c5403d89c631dc01a80370ff200f2050c0a101270f1c63c403d8b6616c426484e3075231da01cc5b30b5e0e2a01bc037181603c45eb80f7177a02bc07e8c6101fe31f45b785b30b6216bc9ee809325f6132424b84b918ee4c446394037806e46345eb80ef024a2ef201bc03718c203e40798bbd07262f5a01bcbef006e2ef40778bd701f631f45b782df015a08ea01bc03d007200dc2da85b3026604c46418b8100920e4c5eb80f5015631f439d875927aa0f0c63946a9a08e3b140b28dce82b72dd4354815f02b635ba354cd8502ca39f22b8d45f0c9e232a017c84901be15c41d1802e8d47380414b8dfc82130cb41ec856b02161ab435786a30d521ac408445e38cf6178a2c9c275236d14e629c8768802f005c9d342438486164c3a746358ace1b9222fc5570aba2c9a1fec64b08bd0f7e1ef863483db2a1432e873503da0ff4530833f230629f439087a087fb15ec8f8865c83db2a14538865d0e6a132451188d5197a20ac8bf8a8903da299c41687ff07a614ec19f90cb0d861adc27e86470b4a1e841fe8271070655ac1b84735950a29b4a6e865c8e4320dc422886c8d9f12142a387da8d1703545ab465d8e6e29320f1c1e3283918ae81b8feb057e3ba2314c2990425090e3a7858f048517962d4820a8bc314bc8c484508bbf319c2dcc3c91021150e337846c8a2718ac31284e68a1b0c1c19744dd94c63e02076c0ed0b522c8a076c0ed1dc112b628684ad09ba2092286c66f09cb193c88844ad895a137633780030512517c2088274895b451ca4084ab8c9e1c242bf87710d9e0efc8b244a78cde1162235c54b24cd11a61c78a010a720eda121c6430485117e445845b83b22d9a20ec51b0ea910662c191330b01103e1f4852502525612205c11d2a1910162a991d887f31bd42f043f3827a50bc0a042c39c3e0b0c0a781431e290f9e1e5926481d30a0c5d680e925690f865728b3b23f62d2a1e6c5ff28650b3e1678212875747ec38283d303b244320c3c6f9030d0e560f68a6687231cdc5134359815a3fe422b43558a6a143218aca8114320c1c4be418f831e2a82175c2eb062a0c041748a1c86a719bc2db4351a52e0cb440290ab221d0c561748ab885d72a14174c73704260c2452642b98a96519209fc393027d0aa6495830b13a9084e1098a1c848711ec1e98812842745243d082a914121f34268866f118e274c10995411311084ea388a070aba084c4ee832901be1bdc14181dd0572040ca0589fd0cd601fc42482870f0a284c0d3839f04850ae610989dd03ba0ca414181ad221e01fc3e889fd0f7651ec55986f914250aa610989dd0552281c29a84d10e6e2b1437d89ed13fa432c46383d91312274c0858c0122dd0aa615484d08197042c23e80ca8553231c154821313ba042c23e853513a6032e141832901961c4417542a98ad6159c4fe8ac5140d084e10989890e8a49ac50f42138552084c504811d159a1342109c2a904461d1450f8acd067a)) (q (ReplayFast.packedGroup 6 0x85c01a871500662464002836906d60e4c2cf86170792166c8c1804f078e0f0413891f1165e18ac6578997114100ce1b4836b000a04cc1c98125159a00a401a803300f6020c0ce8bc50036167c02786170cfa47c4411825681070da403d800507260dac136804f8b36167c2c4804f0c2e0f1c4cf407b86d200141c9836b042e020c446403386d20dac0028133072604945668029006a085c0988033111a50a401c80b50bcd00ce1b48005024a04cc566836b072600a401a8131006609b43d78729009f166c2cf8617078e4dac597403386d20dac10b87150b36167c30b803301f60f1c4fa8fbb040625fa019c3c906d2432c07183c707821adc19485d5113d00a61b49183000a0e4c1b581bf176e435c138826d047a537415889130f2a00a452d832901a500a638a859b062a001c597400586d200149b18029037209c49358786805300141b4836b0142028c52e803300520bec3628017042e18a4027807b245609b413990ed0116244c3c382b5102e01fc8c187250cf61e8457f404f86d2005c1b582170c523ae405380ef05ca0d2c09480c5006a1dcc38a87df062d00a69b181e5005100ce1b4800526c60dac52e80a3249a00a60ce80ae802f4634049400581460dac1b4800504e209b406e878712261ccca6e90cb150a25fc59d80eb0d8a037c1598ec5060e084a002c0ab01460dac1b48005203a005c8c181bf1f9606bc014882501fa03ac75c80df166500a61b491830f422d8200bc0a306d60da4002901d0156005c0df8fcb035e00a41398b5d0e5e1ccc5b2402994fa2e6c1858b60802f028c1b58369000a1e1c4d483b101d6556451040058156028c050836b06d2096405c80a901e20a0ca8987990fa2005c0028ff700f61342002c2171fa6463407580e705823c642648019014a021c6e7802920860f2c27084e3208e057c002890f0e5a2442014cc6f005a140c250925e802f31bc638802d01f200a48c181bf042e3f4c8c680eb01ce090401982c103563c6486d93510032029436a808909c213ac4338dcf208640fc24c804f06ee005a078c0f1230606fc9348a7c81e303dc03d8ff701e21e1a07bc9df0e5a2782078c2171fa603ac0d783b114f902e605c8629014102e605180a106d60da41a58ae3188602e475281c7053203e416c87c50f921d6c53c8e7d242a35bc09381b319d902e614c80f9014e0afc05c8fe503aa0b643e2875b276102e61e58fe10b4a0f2430b40ab814203dc07880b9053202ac4cc40f181460dac1b480a9042601ec7fb821701ce007c078819c81ef2664051836b06d2407405c80ab060e0c2449380f184e6022a05cc36b06d20acc3628c332336022a055c98b0c4e1ccc139898681470da4051918d01ce02e417c80f681470da41b580a3015603c407980f714ba43b40a683370666022c13980ff131a273c18989288117022c4e2414d922602ac1b480f301ee43b44d4836b06d203fe1d092d324de466c361811d0252323c5ab803508e225842f040f7815603ec07b40fd86d60da4139919b0d8a0acc44640fb86660ca44cc40f791aa0c9c45d40f181e603c410b40f3837206fc9b191830c620832078d18d01ce3c3c00f80190372021c7e48dc10456057445d40a986d60da462180a9042d02ae055832901c709c43c3926b01a71e8454240ab84e2244a051c0a106d6028c13880ab0532034c52e926b0a1e0cdc39788c481a70dac05180a101560a6406990cb0d8a0acc10940d3814602ac1368271107a03cc194832b0f262472055c0a304e202ac8c680eb22b6537407b883d06520a32055c0a1057a0dac1b48217015202ac0d8821281470aec15e80a106d60da4051829505320a6c06981131fee085a069d18d01ce007c00c81b9010e3e646d68f03033a057404140a386d6028c52e821281470dac1b480d3064e184419488b505661b1405188bc81a70dac1b4899906660cd446188d905661b1446b80a3a3361ccc45c40a181e20da4050918d01ce02e417c801901d6034c1b580a308ba0aec70882e701ee021c071899881ef09c4a6e883d01e71cbc54340f186d202848c680e701720be400f836b188603ac06980a308ba383c71982e701e22664138826d29ba067441e8e230e5e0a5c4f040f186662352071c2bb0456354a069c36b06d2028c71b80a101d6039c621801f0032084c03d819d04da09cc04380dd12261e843c38d57011607348c1807f035e2bf2051c36b06d2034c050918d06d208d417d80eb01ce007c0dc8cb729ba20f4397891b06522a1a050c36b06d2028405480ab0146038c351821281c703dc1b583690142038c0518235057a03c472783c71c9a03cc2cf81291ca103de1b58369014202a405580e3014608d4109859b0d460af40788e51025203ce17d8e1105ce2352078c2bd02b2058c7088d53047a4852071c36b06d2034e05480ab015f01ec10940ab9fee09b49b240a986d60da45718c2504e2460c3c340a39c92395415e8e02814331740508e37057e3812050c2bd057637fa01ac2930069027e35f84fa81270be414880e680f72fe451740498da21b1403d83d68087059c0b48d6c807b039c075848f017218b201cc07516260f043734037888e1aec289843e806b3f8c1498ed7057e40aa016c02d18e60f040168c7301e6169463c402d8b6616bc016803918fa02bc1c48bbd007a00e463e85af0b66) (q (ReplayFast.packedGroup 6 0x35405680bb098505fe018807118ce43cc144833d05c22c9208fc07100620f2c34f4071823e01c4144803107962fc43ab866f28be11b413a411f806220d408f817f095a083409680fd8512452c056870d05f20bf499493570c6603f438f845682ff1d5c038c19f023e0a2415892c9006202b403882fd242a013c0bf419f823e00c4144875106ca0dd495783cb02ff04b441a411f851202b415982b703d61d44038c8d300e102de0ec80b68063009c0188756804f11c408f8027006216140d5411f88e2009c0188581078e0a2408f924321e64d8c31283c908e620441e08005112e085c15b411fa592023401380310b0203ac144811f05fa05fc00285b8823f4b2401380310b020f1c08f836708e624cc10b854d012e02ec954814f07720f142f6411f804e00c41e38a5d024a04b44994031804e00c419e83dd10424d5495786c30c6611c44bc811f0afd00c6018811d033d00c60bd80310d8612b41e3819f03d602c410b871f077643cc9b1863303e200941e08380842f083446441eb851226ba0cfc28905fa07ac2dc4195887a2b82018c70d015a0a2422b80312696457207dc0fb1a0d00c68ae802708e215fa013c3c7051202b40cf84ad0c5a1ae437d848d23a626d41ee82e114ba0e4c013816915c210ec2be84f2804f0a24056819f0c5a1234256848f040e1bec4da866f0d720f740ca821702321744228854d28be485484e82e114ba0e4c1e38125133609d404080311fee0a5438682e50d22457445481bb2866306425e80270e9a1f6418b8711153a2a4455482431549085e1448790832b0a24056846d224206549e6419f8512067c17e918d078e0eec23884f3023a160a0cfc289015a18cc0f881e503de47442dc81eb11a6067c4bc82b1056e00941b280b1255d083606a854c840f120c316420388f221b41d184ff21a5072e2e085fc831310b42148ddc80af19fc02b8188838f01fc4d041b58c2627320d9c51b191a1c720d4c8a31f560a74811406f9c8a38ec1138d5c809305ec02481a903ca08dc8a8812700de04d409880e722b60bec17e9357010e455419e86c508a213d42aa87fb135101260d481e5046e049c09a813101ce0bf40d980490a0d06ce36886bf16ad06ae08e93568013128c004418b81ae12ec0c541a983520794a55878683530794a55884103520cf444241a9a91649320c3cb9b09a20c1c05141818c9e0f0c1e5841a81c72b545b58ae8809f0f2c1e383bd01c614140c0804f0b0a000c06a806385be01ea027c3c701c614149ee8063000a059c027417f889626a2071c3c700c6141c1e583bd000a2fc40c081370726038a09bc0031049038e28380e3009f013c4d440e389be136c2c190690e16166408d8359285d018e031813707960f0c1e3864f0e71018e65284b707960f0c1e383bd04e604dc2a6848b0e1604b425b837517e2018c071852d09be0d6406b80b3003e32640ce85d282f3246447988e7036a22c20b4c709094d059e001914682bb2c6c573415ba08a3b2c0b18dd6819b055c7824031806203320acc32b0999053e37f8586829b19bc2b8414383b60c2c2ab810b219a125417787470d4e220406140ff88fa0fba07ec51710e503ee679814b0286334c1c38cfe81f3023433884e68137026c04a81a8813736dc04d8cce81ef3f547fd82271ba503ce2b190c681e30a0c0ee8665035e46d48c9932f1096055ca8c40e389220e02069c3d10e0e077494b866b10a903161e892970cd60a1440240b9828616946d0402980ea00a205ac70710d102be33a8186810b0ca404240ab86661fda054c4530d8d00ce371803280af16ec02b40a79382537a052c66f178d0286002817a81271044007407b86da00141b7404f8b920d7a01ac13918920502002c00500f6029c41081f104e20da487692d30cde451c412936329ca04542bf802508e20eb4529400580f609c400288cd132201ec139803506d20964052804f09a22e6c051828103b20c1c19695130fa644143d187a911064a7c04580930e5a305432480c3040e14bc2a08065284e2b9a049c0a3065a13445cd83070502544c882888f16da158c3348093213e15dc59d408b993e2c1a027c0a500f609c41398035000a0da48cd8825228e15ec35b86c301d6022c046804f1b9e296c03f8125025228cc5ab80a0814b01ec1398035000a0dac1b480a50ce2029c41284710622069402780a901170cb4511404f809e022a054d0410b4a167c82190450796329413083c3026a12a2053c005018d0296647914706ae024e2688b9b0126028e542872d150d024e1968307208d01ee0028c46806b00146238093006a00141b5836904e609c40638709233620948a386c505662c9409981250a0e028403d88cf041e2cbc839808d0bb21782050c8cd1446250c4c88a3506160cb429f904481270dac621404f809e0c4c184894081172514512830713a9020e1d784f680f7233c512832d1325013e15489d0806b02b41b5836926c64b2492190f305120ac413b88d3033d00ce1cc84b08053195c1f289172469001601489a906d20dac0028125072604cc0198795006a08f457180828067013c03d8369000a0494099803301070e4c07981bf0372006c00f808701ae056c13d83b10f0d01ee1b5804f00662b8a027c005072604941b58369009e00ce1388786805300141b58369026604941c98acd0052) (ReplayFast.packedGroup 6 0x2b040d3859b252a17c207fc7d10f7606bc37a80fe82f319bca3887d122fe1eec3e98809064e0a0c0ee919b23061bac07881af01ff10bc16588ef01be2bc2078c1dd16662bf448680e100fe4a5c58c81ad2a122b7a074d1ab0fa61ea419381dd04b2000c3cc918315fa4a7c48640bd811e010405581f5015e02dc3d0866f0afe04dc27280bc811f010405581f5015e46ac88288830fa6211c1938283016e1e843378167247244bc8ae86c3011e03a405e8bf52369023e11194af011e088c0df8b530b12163c54f85290a8e141c5768b0b28da23ca020c0ab03ea02bc19380b70f42088c56280eb01e2010405e947b0af6502c86286c3081e040c283871b02f2485458585e5088502f68d5910511061f4c423832705061e8405b866f11fa2b040cf864d297e1a643a080bc80832b1417282590006059c3cc91830a9e15ec4868b4100822cca078c70922ca162c2378455077e0b52055c0b70f4219bca7380aa81d315fc91c80bd921a1d945a040ab815e46ac3e8917f0f760c9c14187a1016e19bc458876512e2525c4b680ab0dee037c07090a912ee25a40d386f90be243141cf87b912c902be05b87a10e261c44184830b0e2a02f410980e9286a250c18d80ad016e1e8445880f122ba03fc057896d158a525c4b2810912e102be14180b704461bdc06f815f12e251ec4b2866b109201fc3c28977073e02ba07fc54f1162077423b887512e2525c242851712da25a4283930f19722ad2078c8b104461be438f86fb037e25dc075896d035e15742a240e98cde088c412918300f603ac0df82cd29ce25dc4a18327035e03a4752896d01be22c205ec0bd016e1cdc11182e501972f3455640bd86160c2438987a1016e19bc399873703ba1c042d8866507220c9c0d786f501e2212c30d91b5019617cc05e40f1864e0a0c0ee87490f8208cc88a82c7059602540e8826a819703a44aa40bd879e19bc384822305ca0b341a1919b0426255499e862f29d502de05b82cd172a0b9411183490f421cb405e80c71352032c07f8b63035e2a0c0788bad06161c542f9825913023f8c40894ad06e103fe3d080bd1352031c5ca82e504460d24396866d0762288407580df1d8a0c2ca73898081971e840638b9505ca088c1a481dd034e06140df81b9003e039c1d889a90e5a288406f815f0aba1bdc62a8ed9169a0c2c2c286c9130102f639b8678816f0b9411183490e6e1cb403d8aba813b001c06e406b817a481410a40158de60052003c733000d010652180cb14f9001e5fb8199000e2a1419e918316c2010459d8ac529ba2c1448c89cb00fe2b34523920526c606bc19981bd1b5d01060038a85008208ec4e54041833201045828bf7000e2a1419e93d90af62d2c382867b260625fc31f8a470d0224648c18b61066609740ec8859225602dc3d383d30be6210c8bf8ae523da038458f40418332001c5428bf7008253944e58919067a460c5b08b4b0b8606bc5234041800e08ec5424007813a066445288a717ee0d2c3838007052a03fc5b081f9139647c4a6e90cb0a9e2cec36186eb148e0a0c48c824301be08bc5a5857b160a0d343c2807900fa01ac4bf81db105e2b94a6c87d30fa2211c3dd917f0bba0b2402084d6845f06645fb81f91396291ca6e8b3b1232090c14191f10a9e08ba0fcc1f9167603fc5b0809d1232090c5238283048107e607f8b61013a001c0568bf70d022b145828919048607e45a5857928e25264245861f0c3a040c52383b9077e464c2e7884281ff02745fb819924721be48c190cb0636272c523891901fe2cec5628579160a07e45a540ff850607748c1831b2472153c33a86f90dee037c11e8b4b23ea03fc23e87d1034e45fc94985f0847b037c37b9183063619d437c947b04da2c141cf807f0be2069c143409d97ee066432d865f16c255144e54007948e06641098007163e2fdc48c8243050202744e591f129ba0cfc865854f1676460c35b80df045e2d2c2bd8b05069a151c075823c845f037c085847d045d02761098007163e2fdc48c82430502027459d86f701be09045b092390df219d42a78257034e17c41cf826d169647d423e91810fa109b6a3d87631609095e0ee821305020a1c07f807f169643145824241956603c40d782410f7902765fb8243158a2c140fc8b4b0af252648fc810306a22b92003cbf71232090c140870705ca1b8400386ab08f611e45a58b3b013a15e4a4c8ac5139648e40818b0503ba291c5b0910f01e206bc341842e800f06645fb891904861c1c0038b3b158a537458289cb03f22d2c2bc94992472040c5238b612562443a003cbf70992001c48c8a4701be132424b80eb041e09265f08ab484870ca452342418d0e129211ec3791da108ee9358bf6845f488c3c18819151d057e2b380cb8dee1c04065870f02bd07e611787d3105a07e2117c1dd045d08d6141832308fa159c08592230f06087209fd18d027d02ee06a92a9017612fa115c1ed0685085e0f6899882bf0a0c194847d0c2a18d423e94cc82a704940f54145828a360478a81531de105160a28d950292372a0a2c14502be3d82106d3a504724bbc137858b1c4d07c605882a483671bdc90c937e833f2b644ba8b3f12120214520417f98ca14b208fc11f006220d4018811f00e2319c14482fd02fe1c3404c81b3189105fe0bf8031023e01c434f83c5106a))))) (q (q (q (ReplayFast.packedGroup 6 0x21ba083c877218221fc3ff810722ea4d24200422f87a6180210ed0b1028505ae06f855d02d5083618983071509050e510822f14da050c4db80411675050e59d87a10cfa08741068aa1067e47c41389183177e1de41188142843b2cec111822f14da2cec02089b7067e460c599821d03b6192400380dd14721c0447c81432542502ca5e87d315e25164567421d800e037433794e712d9050e59d8b270a6a08bc53688f902860872117cb3b04462cec5028b3d00c20f743d042238e6e2a8210ec09d12da08744b682731676216c3968b3c843b28841e480a483e3244c39280610df607c447c891911e6030c46a41f18e521c9437d857f0a8e1ca439286b70df60ffc2bf81f1043a48b40028ca883e31c9435b86fb0e521b0c1ff857f044607c441a4223878e0f0491641f18ea62d5c0f8804e843b02843a9421b82be293210aca4716c224644e5802f16090186030833d000e085437c86fb0d8a086c3d08c4716be2b3491b82f7227e24544e3952b09f1086e03086c5043a086c19e8062815f192c1d54061815e221410a86f90df6018438f834107fe08bc0df8222845f1cdc5238b6112fe272c0178c27160a1e9c3d2845522fe449c07083e1218a2c7a030c0af110a085437c86fb04661cdc5238b6112fe08d45a5822f139601846138b050f4a164c89383e0846b08cc37c873716c2291c4429147042a1b142bd8b0507fe00bc11a89ca846722148a380af042a1be43628a27155a0ffc119857b152e00bc4d08235823a4b32119c9551572192437c8aad0b62451c10a86fb0afe2a9411789a10b26076454891fb167220b2117c6c528bd02be362924d110a085437c86fb0e3e0d040df83ff04461cdc5238b61139600bc5828595015d088e2ae8a27155a268406f81af01d63aaa10ec33d2499085637d8215154208743d086c528be1b1419e924d0df625b4362833d249a086c10e86f90df6084c51c8b33136e0c4c0d7882111f254ac429421d8df62cea10dc33d21e64b240188c67023e299403d42158df6083639b8b3a8407155c8f141f987a64a2a0f4c3e5084500be0d78665005d06de8f582ea82c314d40a141558ea603720a4d1090b8e0f24a7541478cde000c34e40f5a0b241f46a6908d14ae3ef2077c51f07d9039638092c480db01b40729065093a398a072c49f093639a2036ca6f20e50096148802480af015c76480ef1cb5015e07a8c3880a30fac0c8817d072604e409d93a501ca014496383711c4e08e42064051832205f41c98139274a503409d8149028e0fac1a780e500a24e94106805703d206dc206912300ee435ca874057841a4bbc0728051274a015c122840d00ee01b4328821b0d36181c2e68a170a6d015e10692ef274a540c0c98e270246104c25980ad01d6015c2778536829306440be8393027247bc9d24147828e05240aa81611de505267b281491e31051e0a3904683e309c404641479e3e051c7b741a9a5ae2ae2023c047012213a403440c383521c2400380dd0db214fc02081f9063607c48c1914704060ca44c88a430eda250c0a180c3147621fc2bd8847106e28c2101c6d908f21c0446688bb121a0a0c3b69119116221f406141f98992125c28380410e6e14fc0d48709000e037436c81f90506070c0758215040622ec3b688b0842b13fc06f82488407236c19f88ba83f323340d4800701ba080c2ae853f099207e451880070a7e037424b850719360e440208991067e47c4a6590730af61532101c3050616289ca1a894283f3125c26481f91476141c64d83910082264419f90cb23e2460c83986c30dd6290c28d8203249628aa0fcd1d70c1e05ba0f8c39106520c7446d41a98db2125c26485071352031c27f80df156a03ac5f040118352004205fc13d028202fc0f841d187b2225443f8877229e21aa0d6c2cf1321069e2cf819f8b4a41620ccc133024a14aa07fc0ff1ac903a60748af50aa22bc20c4c64b14fa116c10b41798606076c8b640ff9b42133c6ce40f18c96116a01bc037049503a62ac8553164d036600682250b4a111456540cb9712556c7bd40bd9d2606246ef843120cd02be55c8b4b0aa213242f1891907c205dc41588310f761e2c47f821d2882084a055c1770469023e8f5949b023a146443c4041808202bc05b873703ba088c1728391064e46ac3e987a9108e023c0658aa50cca06bc1fc90e704660e7c55080790f2e134c54b408f815e01041c882830e6e1b2c46d4041815e01040478a3b0a6a07744668557065a475a047c041016e1e84057866f0e0251c44668a390aba023c2bd90c5146a141c64d905a811f19bca388a3903ba23340478a430de619941968223146201fc1d1878501b202ac0028003011a26f2055c8cd00fe07740478a430cca19bca388a390aba02f45208639015654cc51540bd874619bc3268b450d3211842f985eb086d02ae0ee88cd011e290c337947114720e8c03f86650aba1c2411186391456193c2a485d908923742047c66f28e228e42ae82230df2460ca3d8003146252fc335807f148218e40d38a2a808302dc3d080af0cde0774111870105060c9c8d587d30fa244143d488090f7645fc44180ab0c920104047854f017a51c407481790e3e03fc07894bf033219ac0cf89090b5e276c47381a78b6e0614406419f8cd619bc03f8233034e20320ccc8ef15e22be406f86f72152) (ReplayFast.packedGroup 6 0x4b609684710006209413883930476246a053c70b0006004c412899d04e600148e2804f014e0f1c36e839311521d5402642598006004c4128151800a153402783c708e2160c464404f800a09cc8e28835009e389c12c41118222054400282090006004c002850704c633242a6881504e609c4624847116fa2bdc1738265006a4e9403b8abf02422362132c8150a0e32cc00689a884c7004c00281670af61534238883482a30444009827304e2000c002850702a21c240b382410396098441a8695238a1b4c9ee81ce84c319bc62483fb03e1073e002801302ce00d4001807b00c60a9c8cd86b7055609cc41a813d07822d0c07a889f100223820e5d30f041e0c2c1ca41518222004c0028cc90a9a2054283827304e2000c2c2808d01960f6c6f98f9302a20132088c26104ca004c13880050a0e22a402091cf0a9a1a4c34783c10e16098c088881504820e52088c0130a9a1c2c284868f0d261a543408003000a416c8218f6b20ba412c6ea8c490a32054478d856502220a343c08fb30fd6073c0e5426584c2004c1388003000a141c10788a9239e416c64086930d1e31241318abf1231098600980050a0e11c48e74259968604f205bc2710006001406580c713520ccc6194013802600ce00180628027000c00983c7078203541434013800a09cc13280d50066004c8e240338a960602009c00500e20994282854704c2000c06a803304e6004c1e583bd000a09c404b85ed00e2028c001807b059a09c412c8c33018e02dc5d68b6084cb03540028271000601c45be823f000a000c1398265266e152c01980710027466c36282b725d6004c22742879826466c05d41879366030c0a140038006061c00282bb00e2332a0efca5d0691052e6e28ebb02963d6a0e6c2871865061e0c382bb04e6000c3968b9b09a20c4c00182bb04e230cc0e68187053e001405b80a3029e077c16041cd830e0aec13982710552000c18d81cd186613444c08313016e028c0a78a490b022d3413f82b103de21820cfc19f20a50736396818784b2001400182a9053e0aec1388273057a0afc0e681870ac60b0682d85a91edd073618d8c33018e19a44bf81d90132158c079877f039a22244438b05144245fc893846f01c20f842058860857f000c5b642bd80062db415d82710552000c1a48271000630cc2a7827300060c6c12c8669018e431c444917f0a9e25fc0ec81cd1442160407081f310c10aee0018786856b23c47b5429f80061e1c27e82a900060c6c12c827104e630cc1098b9b03b20a7c0c3831316da291c2b18669039a2884283857303e611f45a5429f800609c4619827317360c6c14f850510c20d24063827f05630ac40ef8563029d0ac60ec8259039a1cb4324814f169a16b43c6860b01162b9c37a896316c507365b6877f0de22c140e69090853f28842ae83490a0e07cc06380eb0b024582106c20d053d0ab679d8dab02963a82154c00313510136459804d12310a8614482b0841b0834109429f9206084a0d4c1a925ae4b7a14ec801044a166c20e429b8aaa0d5c1f394c685270df42f7428d8c5e23d210fc337066624a2054c0a9043d0a1e02080a2850b26440208a22841319c423883e283230f1c1de83cb041202340c889a880df14a403782991b923f3c1138ff084f70f1c1e580a1045f1a7c04e40819ada3a8c1138eac804300841c38080843b4a5c5a390bc83df27345b6802d04f6305410e81d703de07944c08649045e0a1c573853b0e2e21fc3e38285160d0a1e4c0821316da152c3298b5b15f6063429a8fb4845f26041098b6d182a246c28481430ace1a84573865316b62bec0c685811f6d087604e8b6d04f6305448d821d15ce191c29d871710ee209c65e814316da09ec60a821d15ce191c29d871710ee209c43f891b050e040c117428790122db4323891b139a4ca494b8b07008a19dc4c0845b16c508761098b6d12362734386800f1302001c06e858b04390a165b68649139a292433b8b632a56116c0d78ae70a963f6213dc7570f0e009e013811f000a319c9cd90f3024a0d9c52e421d960e15b429a81d0829f04740a793c926b6084c573821d0ead053e48d811d04f60fa485893ed02862c849ad8ae70eae456c10e935726524d2c0038a490426037407080ad029e20640dc880f28aa42645ad427b93021d5c583811d0d0a2b9c231891b16da456c10e89cd000e084c03f80c501ba0a24013805b1751087608e8b6d0c8e47ac8ad81f30a5e27345908a49123608744c0827b160e4a5c40287fd217a0194549878684f716543d0421d96da0c4c44a802d10fa03148bf8b0701c20872102d1bd040a0a7c0e982d30f6509e62ff83cd1fee436213bc33f0cfa07c2136c95313d60c4c557426b97d62b0c64b425d88f22c4212bc11d01fb03f48f5424b8a9a0fca124c53f0a6a2c420d6c1ad1341091609c84130275090e08e854c847b018423a8709078e45741dd875f047a14642a6857f238e039c62d423d80c244b413a823708ea1c243af80610cde1c948ae894d225a09d41dd83c701ce047c11e808f027615fc0ca837f09ed090603083dc826f15fc09b8582847b08dc21e808f0b0615fc03083bb18b6035a11dc005198908e62be8ef683ab06343f787b524760a7c15081d517b108d63ea87890e8e1f448bf8a8926fe16740b5423388f6155c1c6423184f2)) (q (ReplayFast.packedGroup 6 0x47499a854727d6425c07592f30c461cfc6bc405d96560e3c1c88045076e001c20b9471031e037c10982d104fe1cdc1048195149a010419489a10a8e03ac02e8103057a2a44979864708c6070c38b810712aa0874758405d8652157406f92070faa1e240b8816b00f205cc2d19402808b0e3c39b8757032201142848007071e065420b8ac524d62e645958c7b035a14d410981d112aa024c02e8a910c8e2c2494b4191808a1424003838f03221d5c562829d173231ec18d853501962932022c045058206cc0c7838f072229340af88da85831cdc1c7420985820edc23480070eae0b3c03082630a9e49ac0d68417173228041c78737042608245628b2b00fe19ac0e891e112aa118c0498a9084130b041db8209059d0b063ab82cf24d606b40038061082e2e64500838f28e2063ca3d8b2b0a0e01fc29f873707222ecc1608a912a920382167c2cf000e1d5c20b8b9914020e3c1098073076e51c4061818e859f29341678a22841301140d940dd841203721c4d48901b909e613c80dc804f009c06e4013802603720a4c14901b908e611c80dc823f047c06e43818a8603720a3c14701b90dfea1a80dc86fb177c06e4031806203721a9c35301b905a60b480dc82ff05fc06e414d829a037207cc0f901b90de62c980dc814b029406e4377895a037215cc2b901b90dd65aa80dc86e71db406e436f97fe03721b6c56f01b90dae65480dc86d3113406e43658d1a0372088c11101b90d6e3a580dc816702cc06e43558dbe03721a8cbf101b90d3eaa580dc869b1c9c06e433daada037219ac5d701b90cae48280dc864f53ac06e431d8ef2037218bc85b01b90c56a6580dc8623539c06e430796e60372182c97b01b90c0ea7d80dc85f354a406e42ef90220372174c3b101b90b9e23f80dc85b74dd406e42d98aea037216ad58701b90b4eaa680dc8597542c06e42c9a6760372163c60701b90b168af80dc858351cc06e42bf8b7a037215ed4bd01b90aeea5f80dc8563115406e42aba8d20372154c5b701b90a9e2d080dc853f171406e429d904a0372147c58b01b90a362b280dc850f4d1c06e4273a3360372138d1b701b909be4ec80dc84cb451c06e4263a2ba0372130c60501b9096630180dc84871a4406e42418ce6037211fc67101b908f632880dc8477193c06e421f8c9a037210ec26f01b9080e23880dc83f311cc06e41f18d3a03720d7c69701b9027634f80dc80bb1d5c54881f103221c34022838f0a76191c04e866f0c9a2e641c8926b158a084c0d6805d1656073c231807f043a150cabb806528522e145008ff7047a09e46d981af155907c65548045032216fc1c7853b0c8e142410987a10eae073c9358ac5173219440d68b2b18f64a5c10e880500ca449c0fc92ec8367063c284838f000e03745cc85670eae018429a839122ba084c13f86f70afe1b6c30583550d4228045608a912ac62aa2022cb99000e03741c787110e2a064439b818f08fa1424380875700c249ac1c8915d035a084c13f857f039e10e40228543155a040c23f85ff036616bc55441cf871e0c4c39b8954832b1b6c109419185d20e3a0c0c2410139059e10f894282a3434427b83b30b0500961478024826f046495340cb8216032a096c53304050486291819480a71cdc029411180262d12065d0cd05da183c1ad40bd8ad612ba05bc1730bc902ce38485d8814f01ec0018372805f00bc53e4073821614e418482810c1e1834177881b27f9013e087819700e6093a026ce990b363a5a009c04d000a013c05980050026029c02682710a9202f42378137016d02f62a480990b06312c8b283bf078a507c9d291288167000c00280a7009a193c13883cb078e45945f8804f0786152420f8137025e0642053c04d002609cc1388003000a1c248cd8167048220942ec86b70a0e1acc05385490166072c45440b38cde51bc2a481f10eaa200447440a7904a12aa038c39500a301044c2404f88e6060441a404d80e2013c02680030e1a004c13980050a9a090ca40812105f201dc35f86c5016604e2026c27100a248540388013009a1c640018005009e13542a68c4916fa2adc1de80bd0115014602687190006001405380511351029e0388013014e153402740a780e2004c026871904e2000c00284d516fa141c2708577047501c6009804d0e3209cc1388003000a0dbc349868f078e11c40538137011a1c2c35a803507260b7c03884d511d2032c624823a81971d544d440a7878e004c02682710006001446480cb0a9a0f6c26a404d82220134009854d014e001413991c5002609c400187092336059c412804f09da141c4c286950da6073c4544111809a09c4088816713990446088804d002609c44c289cd0026141c1388003000a19bc13181f1011a09841fd918d053a23a42ed411180062094053c04d04e230ca026c271009a153c0b380a70222122ca578087123615845838ab7078e04b2088c0030a9e0f6c00985070a9e059c1388003000a08fc06540a7809a153c0b3801302a101360888013000620941398271000a0964053812d07960f1c5f882650486312490a898f047e01348c68a8c84cb122c001882504e242c429684e1047708ec4d4412d825a0964053800300f62094138800516fa026428d823f255e0b7a096c01304b2029c3858003104a09c400286d3025a00d406583db047d) (ReplayFast.packedGroup 6 0x2a45d98b2e815302a40cc89af036d003602a802f004606442bc805d01d60032050c117005e008c2bc80550142052617387370291028602a802f004606442bc805d041e05fc0bb80a1129605ec7c8417f805e2ae2050c0230a3200bc02a85790af6105c384814302fe087c22c824702f602820bfcae5160a2c7c9438b5882932a840618a9c822f00bc20b823b084a492c361834304e500be01780ff8026105c11d81f101b70f24169402f80aa004c011857b0af2017420b80db005e087c0fe40db80a201ea017c6e903221c2438f87b727d20cfc009836b0302061c017820f1676036c0f380d3158e190c58b4051804606442bd857900ba015420b870905c2004c0c080eb01fe014411280b9022e1c7c19f85170a92061c0178b3b02fe1ba41b5845709124f4c06981e70292256c58b417f8026087c0a3402f808205fc0a1828514c206b401741879332061c4e540d3830205fc59d81c503ce2b1c58b8aef0b5e034a0f3c181038a2d642d793c1070a2ad451641c594b229dc1c28a6882ff01040a18a5914ce29d49438a6080a3004c0c8836701de2cbc129805081ff0b8400980230af603fc046836701de08b404440ff80460b84009857b0af24fa41b840ef8f860df2006cbb30019036e76e8de902ae3cb204ac1c501fe025411387b30a02036c74b40b981da172c57b81570171028601181910e120284112871f03ce05fc0778343054e06a413541e784ae05fe16e81e682fb05f439b89a082fb010417340a1804615e40754023882e51c4050940b014205fc0c8802301d6112a011c0a102fe105ca79841702fa1f74011852c82fb4d3c075817c82ff02840bf85270d86098a0e7cebd1b8e055c789417f81424d5c0e780a104c6004c361817e839f015402e841702661c8c36286fb135e0b740dbc2eb008a2ecc81040a184ca015402e81cf014206dc08e820b0a3a1c241a182a7044606442ae8bb30352416a105c33f032204a490a8051041506de11b826300261b0c29281b7069908de0bd805d119102860e7913e80bb015420b94710a0d015602a805d0e3e1adc20b80a10a8e47dc9168623078a0e22050c05500ba1c7c24283cb078e0d445dc405d80ba015435b84850a8e1a2a02ec0550d6e121420b854700ba09ecab582370141017602a81910df603ac15e805d05ba011417f4237824a13020fec111028f0f243d8411791be168c46f859b009a36840ab8efa80ab01540a382630af215ec1638547059e148c08b823b084207f402e819101d608da0fec417022e151c0a380130595011e0fe804685b70b6c7ae859b1ebd0b6e2d185a92069045e16d82e3022e0f0417c4117882e0154131857b0322051c16382cf02060474384852305c60a9c11e81170236119c0eb805d04e60c6c17382ed0fa62024181873700822682181c1e913950b9e32e8a8485c7051c163854723890b6e1318417028e0b1c16785230a8e1c2416d91c50d9a050216dc1470a8e055425f42d18b3e0b42167c547027502869f6862301420caa163c1470a8e09ec25f817b0782004c25f83c5013907960d3859b20a1051e02a841703ca023ca38805500ba07949ee8191028e08de171804510c9051e0a390c523f9051e0f2805527da54342bc814700ba4f740c8870904d602a631180a90045079e022876a828f188c009814683cb04949f680a10c4605ec0a3c273028e06de1e4830280ab12141f693ed01aa015424280ad098a146c1314055890a0fb49f6811b090a1c24056805508ad06be2ab81e6806f1c2401b81468047470c1a6400f801e008c03cc007004d008e00793c9000e01e2007c007001e1d5c00981e5067a008c047c2df014d008e11e81e50e1a01240938135213606da007c18102f6079400382cf00c2098c0c082dd008a08f40b4808f001e06bc0118ae102420b9c1e58b9c835f0794003841710e20b3c179806104c608f40b4808f001e08dc38682c7224215fc1bd845701ce22bc1e383cb035d0b462d58f5e859f001c0c081e505ba011411e82cf032208dc0bd80e70ed50b3e0b4870d01f24704320915283d32c1494b8ae481c714bc8f580e2832f23044eb83331319034652c853d14a9013e2a580750cae013c087839b01a2065c0f442c1800e080a111c223167502de105844b0b1e232405b812f161a33942858f4680a30e54028820e857f07ec0ff877b17ba0594673417d82fa06420b1cdcb0532357a07bcffb01ee207447d891e80871aa40218ecd02c6376215ec01306e109de1698327213908262ab8b4e839f15e414341ad8e66004c15d419187fe24640c889a90302073c44682130db61ccc0d68277067e0c548f794dd0af6239c2a781430d4224020e7c9190e660ffc4d48181047a07840d641b786aa160a0c8c191135106ce1b683c905b506461ff83190302064437c82d5035b246446a80411175064618c83ff03021c24009891911aa010445d8277067e53748f8831d02860da4061819311e6035461e418fa66e151c06a827b238905c608e823d068e023c15f416b823a1c2c2a48685212e0a3a083c289015a041c35c82070a99041e00383768127136c283407982a6047a02ec547036d01163ab8045076e001c1098b9900ba0bac0e7808f0701017602283b7041243141c78391008a0edc003841728e2063c06f87370e160824595805d00c249ac13181ad00fe))) (q (q (ReplayFast.packedGroup 6 0x1bec03d8007001201cc04f80a98e6e2a9204fc00700120b5402089ba80e7005437d807b000e1cdc0398a9d05aa01044d94073800e002400a86fb032201ec03982130e6e0584049895504920f648b7882d107e05f4164829f1551024e0c8800705aa0dfc8478233128501ee0038417001229c45338553236220b440482e700260b540c88999252e4a040218461047607c200ac007001209240a1807b14e20e5400a8a7d0df215fc131407b800e0024074857f0e6e06440a180070012092403d819504260c24140826304ca1bac18d80cb04ba218a03dc1910286001c28380090492105c38480ad00f62a9446881610216005484589551e6a2ab42a6823d0df21b0203dd1f10082061a03cc191000605ea037c21306022a1202cca3d14662894084899280872b9439b819100862a4402c806f00f22b3c515805902be296203cc7330df60b5420b8a5900de0c440b08041124101be56887330011017618b83c9064d01660ae8181152101360bd8123000e00240c8804d15460b740228059072604e409d93a5028a25445ce82450782153403b809f0c7901660c880090ed60b0c9d2936b027204f45ce80b3096e092a026c123000e018420b872525ca048c179806100ba115c026804505ba0d0417a8007082e00243918059173a01bc2a68207090e0eec090807880b30164049405d809a04bc091834105ea001c004805d096a092c13a835a80bb048c003841700c24b9416e8045009a1c8c1a082f500122e748c6806f00ba2b1421e844100f30a341b29401037609b455c830f0286255454880af134101760918007082e018439186bd001215fc02e84f680df08ec203845880bb0eec5ce404d8246011416e834105ea0bcc08a8119000e018420b92e5009a05040c582da809b06449d2840905a246340a540438e5a2b9a012c33b004900ee11d82c4800700941b3804d0542010c007800306760604003805d072604949949357026604c42688b9b018e1dec1ab829b01420ac40e0872d0626038c8d989ff007501760128367009a0a84021800f00060604037935709a22e6c02e81af09b207ec7d682991c6101be0128367009a0a84021800f00060cec0c0918d242a049c2688b9b00ba1dec5ee82bf02ca06c466d404d80f201340929329001e0672026c0250676003c1b3818103be0134994819c809b009419d8ff70302003c5cd8c3306ce077c268804d0086000c90a812900f6001c1ba806e80f70d5c5a9831302c601fc582404d8356010e012836700060cec0c0870d00860bd490a811d025204942c181df000e0a3c0268ff700df30cc26888e300dd013626888e30021010e0219329001e001c013819c80870094994854f0676060402681b9008607cc20c81f30be600941b382a1001e0cec0c08b9b018e1344619807b169a2db418981ee80f71cb48a6911716c1010e012836706764ca402681b9000606041a583cb000e010c09981350542003c5cd84d111ee16941e4881c80bb084426840438542003c84d858304e211440218fa11fe23ffc14b84d0808711445cd84d1186600441c9813101ae0064043855b0086089c066404d809a00940018181000e02741018584809b01ec012804d0006017417e86d10522039c27b83bb045d0176012800300b901ee01280030d8a0bf402ec00705dd0136012800300b901267098e0302ae3552021ccf31d9635e42858ea8804b001c03d802521e60b7a012c07b002603bc1b84017802e0c6c05f82bc802f02fc18d8017000a060413d837d26c60bec17b918d0d8a1b4409b811d004a05442c040178636005c18d80bf03220014054818106fa012487982fb242a065c02681670626010a05fc1910152060416b833306c102a618d92c900c502860c891bb041101b65b68337148d01760038154809b01345258333139d01560818b1480a3124c06780c0809b0ce419b8992805f2c1403f89ca805b1cdc5234023a50254f48fa400d821608d4095400b9d963c740ab8dd6801301540178023001a15e489f80130a3606442bd805d001600b4454812523fa015c026812706fe026c004815b20b20cfc133820f185a4c3c0628984801307942cd8ffd1cb634cc1e4905d0782074c004904a809b00bc009837d06a5002e02a802f0302004c011800d0a3615e402e84170e12013438f800b014e20d405f83c904ed002e0288023009a1c7c01781810026003428d85210af2017402a84170e1204941b3812706fe01b4088800b055e0044109406d87921ec41e081cb043e0a8c07a4051805e004c026837d001a008c2bd802f067e481402a8579227e060400985230322017420b82a902d22b4c31b821f047a0dac02884dd01a6061a028c01306d62b4c19f8181024e061c0698715201a35040ff896a809b01540178023001a15e40c080130a3606442bd805d082e01ec8c1837101de04948fe8be50552094c1b5804d15a603440c38715294e0cb40368aee809b004c1148186805f05ec01740479b823fb46938fa5192a011a017c023001a15e489f8023001a017428d8055106a0e1c2bc8191176600bc2d18972805f003402a805d004615e428d802f029206440268b3b01be291a017c11d001b008c0c8800d01fa00bc028857b0af2017402a926b008a02340758bb3039d00360118579005e01440c8805d00aa105c38480a10e4a1b14361800d01d6) (ReplayFast.packedGroup 6 0x1c004879b105a21fc54b84050d4a1c5c018819115d62932025c01500921b8c1038007043e16fc00686590086191c38084830df600243cd84970ffe202454b855308c6548c85e8383060e0cd455681830b62198c219804b086a241c04887e50eba01a40fa94d127ee161c52640498002050a006c049001a003c0be804f800e0aaa024c00d001e0054027800715322aac1558a4f113622740038009154e268c0ba8190801b003455c403f802a120c282846a80570054241854b0dc6043c127820701aa48aa006c0070476105c0048aa5152e255429a8553032205845268377042622540e888771342209c46580552599000600a800d0086152c00084c9000e105c004802b00c20c14401402b801a010c0038001157200245528535149a00ac0038009154a11f455c80150572013c54b8aa9166216bc36b882b016a289a006c00700022ae40048aa50a6a47ec4168747107e22040068aa9158200c40d4829f02f900c600a800f009a03540f5400d800e00240008aa523f620b455c85350aa200340188273007e001c0048aa5002a003c9358955134209e40788aac807f064418d8ab9149a0d0c065821d035100c6003800900022a948fd882b08fa2ae400a80610df2289c5268aad01ca084c0cd802b92aa05840c8400d800e087c0008ab900122a9415d8aad03220034030821b144d0036003800100122a944c18a97032247ec4168ab90c8e105c384872304e60d5418d81d7144e00345b38a4d24d62682000c0070002004c20b821f04c21ec2010c02b1695000600381910302002402d804311c601bc11e800b00b2000400d802100572a14042897e8043001c00481810992064402d88e30016006c23e8043025a20b441f8013013a17cc06f80150042252453a8b710312035407586f9244e097c076402197a6058436b8974803725c45a58a7103922cfa005ca3b148e250c0b08a2280030004003806f047a002c00d80090992080c2bf401b8992001c05380eb0302005413186c50d862c94ab5820d0772132a000c4c9000e000400891f104060232008c00700120d72000c0070992002c00980150012000412f86c306d655aa000c007099203ac0378243047a002402d88e303220604009801506e20cfc000820d01aa025c101857f016e01aa000c4c9000e064400980092806195401f88bf056a09ac2bf844103a616a40978021084e3a3c7b380df0001002e003806f047a13240c881810026002435b80ad04c609cc16a820d0afe1104222803100160d9c07581bf034a00fc15a82ad0f9616a401580951e81002e003800909921adc131857f088a0604037823d015a083402d88e30322029c0758011026604940054011800e002426486b704c615fc2208445014e03ac3e582d500de090c00980310ede060411e80ad041a1afc312805b11c6064400a8497082e1c24008805721de068c00d828b06d610241ea804907e2026c13480810f6501be0038013082e051c0f84011800e084c0c881810026005424b8011025204d410c820d008e026c02482690225016e00380fe80b3001c009815480631be40038709088210f4a008a95030a0d92011c007082e004c16940158062005400780591572001c0048b4b0046064401680ab15090166003837f0061008e00a8b1f004600c40038009001e08f400a8191005a0c8c5a58a850a62155c0858283046620ec11081d70c320774416806f15b6272c41f87ff05562d648ee8042804706440038031047a00540048a47001e2d2c55c8143150a0be40f08ac5050611844e58023160900c600a8007001200c40c08b4b0322016c2648ac5053a537418d89cb00b22a14085828300e2213c57787d507b213c40118747172101664a18893146e28cc512805903b6131c23d810b040202f202dc015000e00240188b4b0322155c009820f1676016c138804323f620ac8bf8a89146e485c52082030221016e00a800700122cec2bf91f124720852018c015006200b45144031802a001c0048b4b002a2c7c00a8ab90a6206442ab807b002a001c4bf80310f561f8c043837728ba010c4e58839064a20ac582917f00b603840a14087802a25fc1918177008a01341b1825b24d6272a018c5310322155c00a8747103e510c41c80e1160a010c018814280f7064400a800700122d2c5428b1f00e325fc0ed8232802b001c004801500f62b14009818104e20644021807300e207b40a180c3162205844b44071800e002400a807b002609c42a68191158a141c0c0824901d601c4772828501be050a03dc015158a1cdc54e8191010e01ec00786d915421d9c5264087800e0024054407b800e00240c8807b08be001c00480a90e6e024c0438015000e027c021823b07be0de204fc78d1539024e39b8093000e00245524093800e021c030804d06ee01ec39b88d10b0e11dc0218191025a20ac8bf814315120e42043c14900f72b1400a405b815a436c2be86fb03220d042c38289020e123c4da80e702a60464043835e8063436c1a080070e1208e411d80f8802b001c0048249002a060403d819101260ddca2e82890086153402d803108c637b439b81c6812701ec00a8181080606040038009001e01340c88561015205bc39b864912a901ee00a8181082900560038009002a2bd45768a611462064439b816113ca2a5c375809280e7001c1bf4015802a)) (q (ReplayFast.packedGroup 6 0x15a2000c0190e62004400086cf0425004600c80150022083c59d8b1f160a199c0c886ef148d004600480150916004495e8043003206ac582855f00560642008c007002a0024000854f032200449988043143a009c015c00700260064381896f163e2c1423183d1148e2a1437892c31016222c01787ff001a0bc44bf8b590c96076c15d943716c1004629180150022046c08e802b091600243858033231a20d4064800700260dc418d88230322153c00c86fd008a2c145b082a70b621bb44bf81f91116010c030807713863d440fb80fa8067001c00a80110236040c0c8802b0916002400980010e1600640b98089024e049450e8b0500661b1437586fd056e0acc1ce90d706ce09344e54033943a04fc0418358805701640044015800e00240098015296e15dc160809d0796026200ac0070012083c009827100862c7c59d80070026064401f800700321bbc070866110322d8440782bb21322d62000c009000e00640c88563002600540fa8295007e229c45280010de209fc015820d0092076ca6281590a1a1f4c3e8910516c21e8c3da888f057603cc5ac8609031a081489c402b800e00640c8856300a600940018037014e4534166888b111220243dd81e914be55440a14015852a0054005800f005200ac0314029800e003200ac007003206442b1829500521c2c4ab805505d6293c00a832f06e600f2014c4650031007e19c801706622662002c0750a5e00cc00f8005028202c409e40058cae01d40028b85072e108a00fc033003e00a429781a1007100ce01480330cae01d4014852f170a0a4c42b88908053002402f852f11c601d432b81e300ca033c01440658cae01d40a08005263a2e1448b405f8a5e017c92b8061808614f42a08b1e80bf02b406a84c080bb09841b74001800201b202dc0010141015e00081b480ab00040b84053800205aa027c001029d013600081cc8097000405d40498002028a023c0010115011600089a6808300041d2403f8002031a01ec001134900de0008c3280630004430402d80021bfa015c001069100860008b5a803b00045a6401b8002160a00cc00116d90056000834480230004817400d8482004c19383c906d9002e0008b9a80131d5c000c0010696002c00a8009059a011497882e68013005400480d500020d2c0f58018801300440008191005a0c8c0bb800d0696002c003841700121c2416e801b047a003c11582171eb2139c6e1807f003a40ac094901d04a2014c86d80ea803b15042998a72803700041a582dd032205dc0268f5700020d2c026802d05ba00440c88323203a01e41a14011801a002c93581ec801b00041a58007008600340168011008a0064007821312fe006c0a689ca803709fc00a800703b2096c186832116b20d3c5b0401980020d2c00582e68023001c02180010696002c1bb82e6801b1cdc000400b80021cdc0008191005a002c0038009169602ac00e400b948e0004003800b001206440a180ab1695002e0c8800700122d2c005860f00020d2c01682e5000e0a741a18283063e08c4021804f005625fc3228b58801700041a582e5000e0a741a1800b0086013c4bf800700120004016801506960b9414e83430016010c0278b4b021600ac143854f05060c7c0bb849702f24b540ed88a7160a2d643e887d528ce1e24352848102da01f401f81d50425002e000834b05ca001c14e834300122d2c000802d063e0b94003841702162bac042882d10621ffc882927f0016259c10e805c801714cc1a590bd00ca0b640d44001800e00340188019006e08ec021821f047a06440088181000200240a1800b11c62b14010801b00960104530894914ea16bc0624023969649dc58240198002006400ecac5028500660068019000e06440088181002a002401180470a5e152c021803d0272040c145801d009201cc02f8169043e4bac13e86c504c6153c005801b230a20b44188809220a012c94b91f514c1012e4928085133101260068019011d00f600c800d014e0b7c00c8047025e003401180070322005400480ad007a112c2bf805920de0f0405c4047801a008c0038013082e050409d82770796005462688348047005406a808e80330034039800d000e0064130804900620d9c00a80470a0a008a023c0d51435008e0068007003209840188367030200540d28213041a008c09a8131034e12fc1e0881c8047003400880490096001c00c81bf00620d9c009841700460f240f84023800e0604106821304c206940088013001208ec12188e3033e04cc62b85a501ed006600680490096001c00a84830df600c41b380110302004c0008497082e008c052876f0f6202741e3821f07820eec95481bf034a201c62d80e7072600647158077042608340238c5701360404959404b800e0ba2018c001000e0a740a14011800e0604009801500121c2416a833f29ba47c435b86c30df20c742bf801106d20644075809d032606f41e5828b078a55ac06c400d801a2b14024400d9572001c0048aa5152e0034021800700121e6c01887ff0c8e42f42a9804b0cb2005402484830df6125c44c8aa90b5e1b5c02a8a4d001e161c4aa8191042601344358067112a1cac4d0887d02060414966827d03a90156006803100962aa42d78043000e00243cd87ff0c8e42f403285fb134206440b082d912a900c600680430c8e) (q (ReplayFast.packedGroup 4 0x2c1858f6f0b52055482d40158022011c2b081908007001c0c880030022004c00080150c92005c120872d008e0124185803f25421f4c88287ff1106006402180db00750066003854108c609540868ac1070600c402e8020802f0644001804d0001005600381910006000400a82410099005600383110015004600881910006012400a8329007d005600380110322000c0248001009a1cb400982710086150400a8213007e0a0c00b800b03860584020818f0039005e00381b2802b001c008819100060124000804d002609c402186470a822ac40ed802900150046003801304e208fc053805904060374188809d106a07c41e28259077e18844d88e2705be02b402586b30a9a312401a85770a2e014401682a4800b084c189800a800300045a5800100b606440048019000a010c00883b5147e22dc3a3917b0d562bac2888103002a01240a1803703d2003c9948677251a002c1fe8b60802b00641da874715d600940244005800e064400480190476001400f803b079209ba002c0010012005402d8191000a0124001808e800b001c00c83b50e8e004c138810b05ca006402380230cce0f640028515041a1aac3eb4015800e002401380010322005400c896f16962c7c31d810b1509005600380090026001c0aa836b0095004600c8009002e) (ReplayFast.packedGroup 2 0x9000e003c024801100020134006800b0616192400280470006064400d803f25421f4c88287ff1106001c39680130032055402185491151003e00280010e5a0044027801a800b001c000872d002a000c0088191002e009408f800f011a015c0028dd8802f001c00080150006004c0268049001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32771 : (runProg 6 (evenMask 217) (s32771,get4 s32771 0) p32771).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z141 := (m.pinC 3 0 (by decide))
  have Z142 := (m.pinC 3 1 (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z172 := (m.upC 3 1 [11, 35] (by decide))
  have Z173 := (m.upC 3 1 [19, 35] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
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
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2457 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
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
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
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
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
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
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6535 := (m.poolC false [29, 30] [60] 0 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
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
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h48 h60 h64 h78 h79 h91 h94 h100 h112 h124 h126
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u67 := (R u100 (R u68 Z163 68) 100)
  have u66 := (R u100 (R u68 Z167 68) 100)
  have u72 := (R u100 (R u68 Z170 68) 100)
  have u76 := (R u100 (R u68 Z172 68) 100)
  have u84 := (R u100 (R u68 Z173 68) 100)
  have u14 := (R u78 Z652 78)
  have u36 := (R u100 Z1818 100)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32771 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3677,(R Z7649 u94 94),(R u1 Z5 1)⟩,⟨Z1091,(R (R Z5379 u60 60) u124 124),Z1091,Z1091⟩,⟨Z1948,Z6284,Z1948,Z1948⟩,⟨(R u100 Z2695 100),Z7042,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨Z302,Z3878,Z7823,Z302⟩,⟨(R u57 Z1242 57),(R Z5582 u126 126),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u57 Z2102 57),(R Z6552 u94 94),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z2859,Z7182,Z2859,Z2859⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z5033 u60 60) u79 79) u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1501,(R (R Z5747 u60 60) u124 124),Z1501,Z1501⟩,⟨(R u48 Z2249 48),Z6781,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7305,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5191 u60 60) u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1706,(R Z5989 u94 94),Z1706,Z1706⟩,⟨(R (R Z2450 u79 79) u112 112),Z6921,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩,⟨Z3445,Z7463,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3724,(R Z7692 u94 94),(R u65 Z32 65)⟩,⟨(R Z1128 u94 94),(R Z5417 u126 126),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1974,Z6342,Z1974,Z1974⟩,⟨(R u117 Z2739 117),Z7080,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z352 4),(R (R Z4709 u60 60) u124 124),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1313,(R (R Z5622 u60 60) u124 124),Z1313,Z1313⟩,⟨Z2152,Z6614,Z2152,Z2152⟩,⟨(R Z2911 u128 128),(R Z7205 u94 94),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨Z645,Z5061,Z645,Z645⟩,⟨Z1558,(R (R Z5787 u60 60) u124 124),Z1558,Z1558⟩,⟨Z2334,Z6825,Z2334,Z2334⟩,⟨Z3257,Z7362,Z3257,Z3257⟩⟩,⟨⟨(R (R Z914 u66 66) u84 84),(R (R Z5244 u60 60) u124 124),(R (R Z914 u66 66) u84 84),(R (R Z914 u66 66) u84 84)⟩,⟨Z1777,(R Z6061 u94 94),Z1777,Z1777⟩,⟨(R u48 Z2469 48),Z6941,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3505,Z7508,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3782,(R Z7735 u94 94),(R u4 Z155 4)⟩,⟨Z1164,(R (R (R Z5496 u60 60) u91 91) u124 124),Z1164,Z1164⟩,⟨Z2008,(R Z6409 u94 94),Z2008,Z2008⟩,⟨(R u53 Z2758 53),(R Z7108 u94 94),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z436,(R (R Z4937 u79 79) u91 91),Z436,Z436⟩,⟨Z1350,Z5659,Z1350,Z1350⟩,⟨Z2185,Z6690,Z2185,Z2185⟩,⟨(R u121 Z2936 121),Z7245,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R u78 Z704 78) u94 94),(R Z5088 u91 91),(R (R u78 Z704 78) u94 94),(R (R u78 Z704 78) u94 94)⟩,⟨Z1594,(R (R Z5829 u60 60) u124 124),Z1594,Z1594⟩,⟨(R u48 Z2362 48),Z6858,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3325,(R Z7413 u94 94),Z3325,Z3325⟩⟩,⟨⟨(R (R Z969 u67 67) u91 91),Z5303,(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨(R u100 (R u68 Z1857 68) 100),Z6134,(R u100 (R u68 Z1857 68) 100),(R u100 (R u68 Z1857 68) 100)⟩,⟨Z2576,(R Z6982 u94 94),Z2576,Z2576⟩,⟨Z3579,(R Z7568 u94 94),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z219 65),Z3830,(R Z7764 u94 94),(R u65 Z219 65)⟩,⟨Z1195,(R (R Z5539 u60 60) u124 124),Z1195,Z1195⟩,⟨Z2030,(R Z6493 u94 94),Z2030,Z2030⟩,⟨(R u53 Z2817 53),(R Z7135 u94 94),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z514,(R Z4991 u79 79),Z514,Z514⟩,⟨(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124),(R (R Z5702 u60 60) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124),(R (R (R (R Z1445 u76 76) u84 84) u91 91) u124 124)⟩,⟨Z2222,Z6746,Z2222,Z2222⟩,⟨(R u57 Z2956 57),Z7278,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z721,(R Z5136 u126 126),Z721,Z721⟩,⟨(R u64 Z1626 64),(R (R (R Z5866 u60 60) u124 124) u126 126),(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u48 Z2410 48),Z6899,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3378,Z7441,Z3378,Z3378⟩⟩,⟨⟨(R u117 Z1053 117),Z5339,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u117 Z1903 117),Z6213,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2639,Z7004,Z2639,Z2639⟩,⟨Z3613,Z7600,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3684,Z7658,(R u1 Z11 1)⟩,⟨Z1101,(R (R Z5394 u60 60) u124 124),Z1101,Z1101⟩,⟨Z1954,Z6302,Z1954,Z1954⟩,⟨(R u53 Z2721 53),Z7047,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R (R (R Z329 u67 67) u72 72) u79 79),Z3883,Z7840,(R (R (R Z329 u67 67) u72 72) u79 79)⟩,⟨(R u121 Z1268 121),(R Z5586 u126 126),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u121 Z2119 121),(R Z6561 u94 94),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2878,Z7186,Z2878,Z2878⟩⟩,⟨⟨Z614,(R (R (R Z5044 u60 60) u79 79) u124 124),Z614,Z614⟩,⟨Z1507,Z5757,Z1507,Z1507⟩,⟨Z2295,Z6790,Z2295,Z2295⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7337,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z859,(R (R Z5205 u60 60) u124 124),Z859,Z859⟩,⟨(R Z1735 u36 36),Z6002,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u64 (R u48 Z2457 48) 64),Z6926,(R u64 (R u48 Z2457 48) 64),(R u64 (R u48 Z2457 48) 64)⟩,⟨Z3465,Z7474,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3735,Z7699,(R u4 (R u1 Z37 1) 4)⟩,⟨Z1137,(R (R Z5441 u91 91) u126 126),Z1137,Z1137⟩,⟨Z1982,(R Z6361 u94 94),Z1982,Z1982⟩,⟨(R u117 Z2744 117),Z7086,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4904 u79 79),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1329,(R (R Z5640 u60 60) u124 124),Z1329,Z1329⟩,⟨Z2161,Z6642,Z2161,Z2161⟩,⟨(R u57 Z2920 57),Z7223,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z682 78),Z5072,(R u78 Z682 78),(R u78 Z682 78)⟩,⟨Z1565,(R Z5794 u126 126),Z1565,Z1565⟩,⟨Z2345,Z6833,Z2345,Z2345⟩,⟨(R Z3261 u128 128),Z7367,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z926,(R (R Z5255 u60 60) u124 124),Z926,Z926⟩,⟨(R Z1789 u36 36),Z6077,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u64 (R u48 Z2473 48) 64),Z6947,(R u64 (R u48 Z2473 48) 64),(R u64 (R u48 Z2473 48) 64)⟩,⟨Z3540,Z7516,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z180 1),Z3791,(R Z7739 u94 94),(R u1 Z180 1)⟩,⟨Z1172,(R (R (R Z5507 u60 60) u91 91) u124 124),Z1172,Z1172⟩,⟨Z2014,Z6422,Z2014,Z2014⟩,⟨(R u53 Z2762 53),(R Z7118 u94 94),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z464,(R Z4951 u79 79),Z464,Z464⟩,⟨Z1364,(R Z5670 u126 126),Z1364,Z1364⟩,⟨Z2189,Z6717,Z2189,Z2189⟩,⟨(R u121 Z2940 121),(R Z7252 u94 94),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z709,(R (R Z5112 u60 60) u124 124),Z709,Z709⟩,⟨(R (R Z1605 u79 79) u91 91),Z5834,(R (R Z1605 u79 79) u91 91),(R (R Z1605 u79 79) u91 91)⟩,⟨(R u78 Z2383 78),Z6871,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3339,Z7421,Z3339,Z3339⟩⟩,⟨⟨(R u4 Z980 4),Z5309,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u100 (R u68 Z1863 68) 100),Z6150,(R u100 (R u68 Z1863 68) 100),(R u100 (R u68 Z1863 68) 100)⟩,⟨Z2599,Z6988,Z2599,Z2599⟩,⟨Z3585,(R Z7578 u94 94),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R Z249 u14 14),Z3839,Z7779,(R Z249 u14 14)⟩,⟨Z1207,(R Z5549 u126 126),Z1207,Z1207⟩,⟨(R u48 Z2039 48),Z6526,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u53 Z2821 53),Z7141,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u91 91),(R (R Z5000 u79 79) u126 126),(R (R (R Z543 u67 67) u76 76) u91 91),(R (R (R Z543 u67 67) u76 76) u91 91)⟩,⟨Z1469,(R Z5707 u126 126),Z1469,Z1469⟩,⟨Z2232,Z6752,Z2232,Z2232⟩,⟨(R (R Z2998 u124 124) u126 126),Z7285,(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩,⟨⟨Z725,(R (R Z5154 u60 60) u124 124),Z725,Z725⟩,⟨Z1640,(R (R Z5870 u60 60) u124 124),Z1640,Z1640⟩,⟨Z2415,Z6905,Z2415,Z2415⟩,⟨Z3385,(R Z7447 u94 94),Z3385,Z3385⟩⟩,⟨⟨(R u117 Z1062 117),Z5346,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1911 117),Z6236,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2660,Z7011,Z2660,Z2660⟩,⟨Z3633,Z7621,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3710,Z7665,(R u1 Z15 1)⟩,⟨Z1114,Z5407,Z1114,Z1114⟩,⟨Z1963,Z6316,Z1963,Z1963⟩,⟨(R u53 Z2728 53),Z7057,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4127,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1280 121),(R (R Z5595 u60 60) u124 124),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2126 121),Z6582,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z2897,Z7193,Z2897,Z2897⟩⟩,⟨⟨(R Z622 u14 14),(R Z5050 u79 79),(R Z622 u14 14),(R Z622 u14 14)⟩,⟨Z1515,(R (R Z5765 u60 60) u124 124),Z1515,Z1515⟩,⟨Z2319,Z6803,Z2319,Z2319⟩,⟨(R u64 Z3171 64),Z7344,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z887,(R (R (R Z5219 u60 60) u91 91) u124 124),Z887,Z887⟩,⟨Z1744,Z6018,Z1744,Z1744⟩,⟨(R u48 Z2461 48),Z6933,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3471,Z7479,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3741,Z7718,(R u4 (R u1 Z90 1) 4)⟩,⟨Z1154,(R (R (R Z5461 u60 60) u91 91) u124 124),Z1154,Z1154⟩,⟨Z1995,Z6374,Z1995,Z1995⟩,⟨(R u117 Z2750 117),Z7092,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4918 u60 60) u79 79) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1336 u94 94),Z5646,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2169,Z6658,Z2169,Z2169⟩,⟨(R u57 Z2927 57),Z7234,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z689 78),Z5076,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1569,Z5807,Z1569,Z1569⟩,⟨(R u48 Z2349 48),(R Z6842 u94 94),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u64 (R u48 Z3274 48) 64),Z7385,(R u64 (R u48 Z3274 48) 64),(R u64 (R u48 Z3274 48) 64)⟩⟩,⟨⟨Z938,Z5273,Z938,Z938⟩,⟨(R u100 Z1799 100),Z6094,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6964,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3547,(R Z7525 u94 94),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u65 Z202 65),Z3799,(R Z7754 u94 94),(R u65 Z202 65)⟩,⟨Z1178,Z5520,Z1178,Z1178⟩,⟨Z2022,(R Z6453 u94 94),Z2022,Z2022⟩,⟨(R u117 Z2783 117),Z7124,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u78 Z473 78),(R (R Z4965 u79 79) u91 91),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1396,(R (R Z5684 u60 60) u124 124),Z1396,Z1396⟩,⟨Z2207,Z6725,Z2207,Z2207⟩,⟨(R u121 Z2944 121),Z7258,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z713,Z5121,Z713,Z713⟩,⟨Z1618,(R (R Z5854 u60 60) u124 124),Z1618,Z1618⟩,⟨(R u48 Z2402 48),Z6886,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3353,Z7430,Z3353,Z3353⟩⟩,⟨⟨(R u4 Z987 4),(R Z5313 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u53 Z1874 53),Z6170,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2608,(R Z6994 u94 94),Z2608,Z2608⟩,⟨Z3593,Z7586,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u78 Z263 78),Z3861,Z7785,(R u78 Z263 78)⟩,⟨Z1217,(R (R Z5563 u60 60) u124 124),Z1217,Z1217⟩,⟨(R u100 Z2062 100),(R Z6536 u94 94),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u117 Z2835 117),Z7161,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z5011 u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1473,(R (R Z5722 u60 60) u124 124),Z1473,Z1473⟩,⟨Z2236,Z6759,Z2236,Z2236⟩,⟨(R u57 Z3012 57),Z7296,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z731,(R (R Z5169 u60 60) u124 124),Z731,Z731⟩,⟨(R (R Z1656 u94 94) u128 128),Z5954,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2419,Z6909,Z2419,Z2419⟩,⟨Z3417,(R Z7451 u94 94),Z3417,Z3417⟩⟩,⟨⟨(R u117 Z1069 117),Z5351,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1919,(R Z6254 u94 94),Z1919,Z1919⟩,⟨Z2665,Z7027,Z2665,Z2665⟩,⟨Z3642,Z7639,Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3718,Z7683,(R u65 Z28 65)⟩,⟨(R Z1123 u94 94),(R Z5413 u126 126),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1970,Z6330,Z1970,Z1970⟩,⟨(R u53 Z2735 53),Z7071,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z345 4),(R (R Z4459 u60 60) u124 124),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1300,(R Z5606 u126 126),Z1300,Z1300⟩,⟨Z2140,Z6594,Z2140,Z2140⟩,⟨(R Z2907 u128 128),Z7198,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u78 Z633 78),(R (R (R (R Z5054 u60 60) u79 79) u124 124) u126 126),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1526 u14 14),(R (R Z5780 u60 60) u124 124),(R Z1526 u14 14),(R Z1526 u14 14)⟩,⟨Z2323,(R Z6819 u94 94),Z2323,Z2323⟩,⟨Z3211,(R Z7353 u94 94),Z3211,Z3211⟩⟩,⟨⟨Z899,(R (R Z5232 u60 60) u124 124),Z899,Z899⟩,⟨(R u100 Z1752 100),Z6042,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u48 Z2465 48),Z6937,(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3491,(R Z7491 u94 94),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3763,Z7728,(R u4 Z149 4)⟩,⟨Z1158,(R (R (R Z5478 u60 60) u91 91) u124 124),Z1158,Z1158⟩,⟨Z2003,Z6390,Z2003,Z2003⟩,⟨(R u53 Z2754 53),Z7101,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4933 u79 79),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1340 u94 94),(R (R (R Z5650 u60 60) u124 124) u126 126),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2177,Z6673,Z2177,Z2177⟩,⟨(R u121 Z2931 121),Z7239,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R u78 Z699 78) u94 94),Z5080,(R (R u78 Z699 78) u94 94),(R (R u78 Z699 78) u94 94)⟩,⟨Z1573,(R Z5812 u126 126),Z1573,Z1573⟩,⟨Z2354,Z6850,Z2354,Z2354⟩,⟨(R u64 (R u48 Z3284 48) 64),Z7395,(R u64 (R u48 Z3284 48) 64),(R u64 (R u48 Z3284 48) 64)⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u91 91),Z5288,(R (R (R Z964 u67 67) u84 84) u91 91),(R (R (R Z964 u67 67) u84 84) u91 91)⟩,⟨(R u100 (R u68 Z1848 68) 100),Z6118,(R u100 (R u68 Z1848 68) 100),(R u100 (R u68 Z1848 68) 100)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6976,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3574,(R Z7529 u94 94),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z212 65),Z3806,(R Z7759 u94 94),(R u65 Z212 65)⟩,⟨Z1182,(R (R Z5529 u60 60) u124 124),Z1182,Z1182⟩,⟨Z2026,Z6470,Z2026,Z2026⟩,⟨Z2806,(R Z7131 u94 94),Z2806,Z2806⟩⟩,⟨⟨Z493,(R Z4978 u79 79),Z493,Z493⟩,⟨(R Z1420 u60 60),(R (R Z5695 u60 60) u124 124),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨Z2215,Z6736,Z2215,Z2215⟩,⟨(R u57 Z2952 57),Z7262,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z717,Z5126,Z717,Z717⟩,⟨(R u64 Z1622 64),(R (R (R Z5860 u60 60) u124 124) u126 126),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u48 Z2406 48),Z6893,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3372,Z7435,Z3372,Z3372⟩⟩,⟨⟨(R u53 Z1027 53),Z5327,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u53 Z1885 53),(R Z6194 u94 94),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2613,(R Z6998 u94 94),Z2613,Z2613⟩,⟨Z3599,(R Z7593 u94 94),Z3599,Z3599⟩⟩⟩,⟨⟨⟨Z281,Z3874,Z7792,Z281⟩,⟨(R (R Z1233 u72 72) u84 84),Z5576,(R (R Z1233 u72 72) u84 84),(R (R Z1233 u72 72) u84 84)⟩,⟨(R u57 Z2086 57),(R Z6545 u94 94),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2845 117),Z7177,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R (R Z5026 u60 60) u79 79) u124 124),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1496 u94 94),(R (R Z5740 u60 60) u124 124),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2240,Z6768,Z2240,Z2240⟩,⟨(R u121 Z3036 121),Z7301,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z779 u14 14),Z5186,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R u65 Z1689 65),Z5970,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2439,Z6913,Z2439,Z2439⟩,⟨Z3424,Z7457,Z3424,Z3424⟩⟩,⟨⟨Z1082,(R (R Z5360 u60 60) u124 124),Z1082,Z1082⟩,⟨Z1939,Z6266,Z1939,Z1939⟩,⟨(R (R Z2690 u36 36) u60 60),Z7034,(R (R Z2690 u36 36) u60 60),(R (R Z2690 u36 36) u60 60)⟩,⟨Z3651,(R Z7645 u94 94),Z3651,Z3651⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3680,(R Z7650 u94 94),(R u1 Z6 1)⟩,⟨Z1093,(R Z5380 u126 126),Z1093,Z1093⟩,⟨Z1949,Z6286,Z1949,Z1949⟩,⟨(R u100 Z2698 100),(R Z7043 u94 94),(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z303,Z3879,Z7833,Z303⟩,⟨(R u57 Z1248 57),Z5583,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2112 121),(R Z6553 u94 94),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z2870 64),Z7183,(R u64 Z2870 64),(R u64 Z2870 64)⟩⟩,⟨⟨Z599,(R (R Z5034 u79 79) u126 126),Z599,Z599⟩,⟨Z1502,(R Z5748 u126 126),Z1502,Z1502⟩,⟨(R (R Z2266 u36 36) u60 60),Z6782,(R (R Z2266 u36 36) u60 60),(R (R Z2266 u36 36) u60 60)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7322 u94 94),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u65 Z845 65),(R Z5192 u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1712,(R Z5990 u94 94),Z1712,Z1712⟩,⟨(R (R Z2451 u79 79) u112 112),(R Z6922 u94 94),(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3462,Z7466,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3726,(R Z7693 u94 94),(R u65 Z33 65)⟩,⟨Z1129,(R (R (R Z5428 u60 60) u91 91) u124 124),Z1129,Z1129⟩,⟨Z1975,Z6350,Z1975,Z1975⟩,⟨(R u117 Z2740 117),Z7082,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4711 u60 60) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1316,Z5628,Z1316,Z1316⟩,⟨Z2154,Z6618,Z2154,Z2154⟩,⟨(R u57 Z2916 57),(R Z7217 u94 94),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R Z651 u79 79),Z5065,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1559,(R Z5788 u126 126),Z1559,Z1559⟩,⟨Z2336,Z6826,Z2336,Z2336⟩,⟨(R Z3258 u128 128),Z7364,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z915 u66 66),(R Z5245 u126 126),(R Z915 u66 66),(R Z915 u66 66)⟩,⟨Z1782,(R Z6062 u94 94),Z1782,Z1782⟩,⟨(R u64 (R u48 Z2470 48) 64),Z6942,(R u64 (R u48 Z2470 48) 64),(R u64 (R u48 Z2470 48) 64)⟩,⟨Z3531,Z7509,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R (R u4 Z158 4) u36 36),Z3786,(R Z7736 u94 94),(R (R u4 Z158 4) u36 36)⟩,⟨Z1165,(R (R (R Z5500 u60 60) u91 91) u124 124),Z1165,Z1165⟩,⟨Z2010,(R Z6410 u94 94),Z2010,Z2010⟩,⟨(R u53 Z2759 53),Z7112,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z440,(R Z4938 u79 79),Z440,Z440⟩,⟨Z1355,(R (R Z5660 u60 60) u124 124),Z1355,Z1355⟩,⟨Z2186,Z6694,Z2186,Z2186⟩,⟨(R u121 Z2937 121),Z7246,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z706,(R (R (R Z5099 u60 60) u91 91) u124 124),Z706,Z706⟩,⟨(R (R Z1600 u79 79) u91 91),(R Z5830 u126 126),(R (R Z1600 u79 79) u91 91),(R (R Z1600 u79 79) u91 91)⟩,⟨Z2365,Z6863,Z2365,Z2365⟩,⟨Z3331,Z7417,Z3331,Z3331⟩⟩,⟨⟨(R u4 Z973 4),Z5306,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u100 (R u68 Z1859 68) 100),Z6138,(R u100 (R u68 Z1859 68) 100),(R u100 (R u68 Z1859 68) 100)⟩,⟨Z2581,Z6983,Z2581,Z2581⟩,⟨Z3581,Z7572,Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z225,Z3833,Z7771,Z225⟩,⟨Z1197,(R Z5540 u126 126),Z1197,Z1197⟩,⟨(R u48 Z2032 48),(R Z6494 u94 94),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u53 Z2818 53),Z7137,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z515,(R Z4992 u79 79),Z515,Z515⟩,⟨(R (R (R Z1446 u76 76) u84 84) u124 124),(R Z5703 u126 126),(R (R (R Z1446 u76 76) u84 84) u124 124),(R (R (R Z1446 u76 76) u84 84) u124 124)⟩,⟨Z2224,Z6748,Z2224,Z2224⟩,⟨(R u121 Z2980 121),Z7281,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z722,Z5142,Z722,Z722⟩,⟨Z1627,(R (R Z5867 u60 60) u124 124),Z1627,Z1627⟩,⟨(R u48 Z2411 48),Z6901,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3380,Z7442,Z3380,Z3380⟩⟩,⟨⟨(R u117 Z1056 117),Z5340,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u117 Z1905 117),Z6218,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2648,Z7005,Z2648,Z2648⟩,⟨Z3618,Z7601,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3686,Z7661,(R u1 Z12 1)⟩,⟨Z1103,Z5396,Z1103,Z1103⟩,⟨Z1955,(R Z6309 u94 94),Z1955,Z1955⟩,⟨(R u53 Z2722 53),Z7050,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R (R Z330 u67 67) u72 72),Z3884,Z7843,(R (R Z330 u67 67) u72 72)⟩,⟨(R u121 Z1270 121),Z5587,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u121 Z2121 121),(R Z6562 u94 94),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u64 Z2879 64),Z7190,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨Z615,(R Z5046 u79 79),Z615,Z615⟩,⟨Z1509,(R (R Z5758 u60 60) u124 124),Z1509,Z1509⟩,⟨Z2299,Z6791,Z2299,Z2299⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7340,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z864,(R Z5206 u126 126),Z864,Z864⟩,⟨(R Z1736 u36 36),Z6006,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u48 Z2458 48),Z6927,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3467,Z7475,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3737,Z7701,(R u4 (R u1 Z38 1) 4)⟩,⟨Z1146,(R (R (R Z5451 u60 60) u91 91) u124 124),Z1146,Z1146⟩,⟨Z1984,(R Z6362 u94 94),Z1984,Z1984⟩,⟨(R u117 Z2745 117),Z7087,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4910 u79 79),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1330,(R Z5641 u126 126),Z1330,Z1330⟩,⟨Z2163,Z6646,Z2163,Z2163⟩,⟨(R u57 Z2921 57),Z7224,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z683 78),(R Z5073 u91 91),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1566,Z5795,Z1566,Z1566⟩,⟨Z2346,Z6834,Z2346,Z2346⟩,⟨Z3263,Z7368,Z3263,Z3263⟩⟩,⟨⟨Z928,Z5263,Z928,Z928⟩,⟨(R Z1790 u36 36),Z6078,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u64 (R u48 Z2474 48) 64),(R Z6949 u94 94),(R u64 (R u48 Z2474 48) 64),(R u64 (R u48 Z2474 48) 64)⟩,⟨Z3542,Z7518,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z181 1),Z3792,(R Z7743 u94 94),(R u1 Z181 1)⟩,⟨Z1175,(R (R Z5508 u91 91) u126 126),Z1175,Z1175⟩,⟨Z2016,Z6426,Z2016,Z2016⟩,⟨(R u53 Z2763 53),Z7119,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z465 u14 14),(R (R Z4952 u79 79) u91 91),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1367,Z5671,Z1367,Z1367⟩,⟨Z2194,Z6719,Z2194,Z2194⟩,⟨(R u121 Z2941 121),(R Z7253 u94 94),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z710,(R Z5113 u126 126),Z710,Z710⟩,⟨Z1606,(R (R (R Z5835 u60 60) u124 124) u126 126),Z1606,Z1606⟩,⟨(R u78 Z2392 78),Z6872,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨Z3341,Z7423,Z3341,Z3341⟩⟩,⟨⟨(R u4 Z982 4),(R (R (R Z5310 u60 60) u124 124) u126 126),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u100 (R u68 Z1864 68) 100),Z6154,(R u100 (R u68 Z1864 68) 100),(R u100 (R u68 Z1864 68) 100)⟩,⟨Z2601,Z6989,Z2601,Z2601⟩,⟨Z3586,Z7579,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R Z250 u14 14),Z3840,Z7782,(R Z250 u14 14)⟩,⟨Z1208,Z5555,Z1208,Z1208⟩,⟨(R u48 Z2044 48),(R Z6533 u94 94),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u53 Z2822 53),Z7143,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91),(R Z5001 u79 79),(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91),(R (R (R (R Z544 u67 67) u76 76) u79 79) u91 91)⟩,⟨Z1470,Z5713,Z1470,Z1470⟩,⟨Z2233,Z6753,Z2233,Z2233⟩,⟨Z2999,Z7287,Z2999,Z2999⟩⟩,⟨⟨Z728,(R Z5155 u126 126),Z728,Z728⟩,⟨Z1649,(R Z5871 u126 126),Z1649,Z1649⟩,⟨Z2416,Z6906,Z2416,Z2416⟩,⟨Z3412,(R Z7448 u94 94),Z3412,Z3412⟩⟩,⟨⟨(R u117 Z1064 117),Z5347,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1913 117),Z6238,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2661,Z7022,Z2661,Z2661⟩,⟨Z3635,Z7625,Z3635,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3712,Z7674,(R u1 Z16 1)⟩,⟨Z1115,(R (R Z5409 u60 60) u124 124),Z1115,Z1115⟩,⟨Z1965,Z6318,Z1965,Z1965⟩,⟨(R u53 Z2729 53),(R Z7058 u94 94),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u4 Z339 4),(R (R Z4361 u91 91) u126 126),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1282 u91 91),(R Z5596 u126 126),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R u121 Z2128 121),Z6586,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z2901,Z7194,Z2901,Z2901⟩⟩,⟨⟨(R Z623 u14 14),(R (R (R Z5051 u60 60) u79 79) u124 124),(R Z623 u14 14),(R Z623 u14 14)⟩,⟨Z1518,(R Z5766 u126 126),Z1518,Z1518⟩,⟨Z2320,Z6812,Z2320,Z2320⟩,⟨(R u64 Z3173 64),Z7348,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z888,(R (R Z5220 u91 91) u126 126),Z888,Z888⟩,⟨Z1746,Z6022,Z1746,Z1746⟩,⟨(R u64 (R u48 Z2462 48) 64),Z6934,(R u64 (R u48 Z2462 48) 64),(R u64 (R u48 Z2462 48) 64)⟩,⟨Z3472,Z7480,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3756,Z7721,(R u4 (R u1 Z91 1) 4)⟩,⟨Z1155,(R (R Z5462 u91 91) u126 126),Z1155,Z1155⟩,⟨Z1998,Z6378,Z1998,Z1998⟩,⟨(R u117 Z2751 117),Z7096,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4920 u79 79),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1337 u94 94),(R (R Z5647 u60 60) u124 124),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2173,Z6662,Z2173,Z2173⟩,⟨(R u57 Z2928 57),Z7235,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z691 78),Z5077,(R u78 Z691 78),(R u78 Z691 78)⟩,⟨Z1570,(R (R Z5808 u60 60) u124 124),Z1570,Z1570⟩,⟨(R u48 Z2350 48),(R Z6843 u94 94),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨(R u64 (R u48 Z3278 48) 64),Z7386,(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩,⟨⟨Z940,(R (R Z5274 u60 60) u124 124),Z940,Z940⟩,⟨Z1802,Z6102,Z1802,Z1802⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6965,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3550,(R Z7526 u94 94),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z206 65),Z3801,(R Z7755 u94 94),(R u65 Z206 65)⟩,⟨Z1179,Z5521,Z1179,Z1179⟩,⟨Z2023,(R Z6454 u94 94),Z2023,Z2023⟩,⟨(R u117 Z2785 117),Z7126,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z476,(R Z4975 u79 79),Z476,Z476⟩,⟨Z1397,(R Z5685 u126 126),Z1397,Z1397⟩,⟨Z2210,Z6727,Z2210,Z2210⟩,⟨(R u121 Z2945 121),Z7259,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z714,Z5122,Z714,Z714⟩,⟨(R u64 Z1619 64),(R Z5855 u126 126),(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R u48 Z2403 48),Z6890,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3355,Z7431,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z5324 u60 60) u91 91) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u53 Z1879 53),Z6174,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2609,(R Z6995 u94 94),Z2609,Z2609⟩,⟨Z3594,(R Z7588 u94 94),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z264,Z3866,Z7787,Z264⟩,⟨Z1223,(R Z5564 u126 126),Z1223,Z1223⟩,⟨(R u100 Z2068 100),(R Z6537 u94 94),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u117 Z2836 117),Z7165,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z5018 u60 60) u79 79) u124 124),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1485,Z5728,Z1485,Z1485⟩,⟨Z2237,Z6760,Z2237,Z2237⟩,⟨(R u57 Z3013 57),(R Z7297 u94 94),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z758,(R Z5170 u126 126),Z758,Z758⟩,⟨(R (R Z1658 u94 94) u128 128),Z5958,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2420,Z6910,Z2420,Z2420⟩,⟨Z3418,Z7453,Z3418,Z3418⟩⟩,⟨⟨Z1070,Z5352,Z1070,Z1070⟩,⟨Z1924,Z6258,Z1924,Z1924⟩,⟨Z2666,Z7028,Z2666,Z2666⟩,⟨Z3644,Z7641,Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3719,Z7685,(R u65 Z29 65)⟩,⟨(R Z1124 u94 94),Z5414,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1971,Z6334,Z1971,Z1971⟩,⟨(R u53 Z2736 53),Z7075,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4461 u126 126),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1302,Z5613,Z1302,Z1302⟩,⟨Z2147,Z6602,Z2147,Z2147⟩,⟨Z2908,Z7199,Z2908,Z2908⟩⟩,⟨⟨(R u78 Z634 78),(R (R (R Z5055 u60 60) u79 79) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1553,(R (R Z5783 u60 60) u124 124),Z1553,Z1553⟩,⟨Z2325,Z6821,Z2325,Z2325⟩,⟨(R u64 Z3221 64),(R Z7357 u94 94),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z908,(R Z5233 u126 126),Z908,Z908⟩,⟨Z1755,Z6046,Z1755,Z1755⟩,⟨(R u64 (R u48 Z2466 48) 64),Z6938,(R u64 (R u48 Z2466 48) 64),(R u64 (R u48 Z2466 48) 64)⟩,⟨Z3493,Z7501,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3775,Z7730,(R u4 Z150 4)⟩,⟨Z1160,(R (R (R Z5485 u60 60) u91 91) u124 124),Z1160,Z1160⟩,⟨Z2004,Z6394,Z2004,Z2004⟩,⟨(R u53 Z2755 53),Z7103,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R (R Z4934 u60 60) u79 79) u124 124),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1346,(R (R Z5651 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2178,Z6674,Z2178,Z2178⟩,⟨(R u121 Z2932 121),Z7242,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R (R u78 Z701 78) u94 94),(R (R Z5085 u60 60) u124 124),(R (R u78 Z701 78) u94 94),(R (R u78 Z701 78) u94 94)⟩,⟨Z1581,(R (R (R Z5814 u60 60) u124 124) u126 126),Z1581,Z1581⟩,⟨Z2356,Z6851,Z2356,Z2356⟩,⟨Z3317,(R Z7401 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5289 u60 60) u124 124),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨(R u100 (R u68 Z1851 68) 100),Z6126,(R u100 (R u68 Z1851 68) 100),(R u100 (R u68 Z1851 68) 100)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6978,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,Z7534,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z213 65),Z3808,(R Z7760 u94 94),(R u65 Z213 65)⟩,⟨Z1184,(R Z5530 u126 126),Z1184,Z1184⟩,⟨Z2027,Z6472,Z2027,Z2027⟩,⟨(R u53 Z2807 53),(R Z7132 u94 94),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z500,(R (R (R Z4988 u60 60) u79 79) u124 124),Z500,Z500⟩,⟨(R (R (R Z1441 u76 76) u84 84) u91 91),(R Z5696 u126 126),(R (R (R Z1441 u76 76) u84 84) u91 91),(R (R (R Z1441 u76 76) u84 84) u91 91)⟩,⟨Z2216,(R Z6738 u94 94),Z2216,Z2216⟩,⟨(R u57 Z2953 57),Z7263,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z718,Z5128,Z718,Z718⟩,⟨Z1623,(R (R Z5861 u60 60) u124 124),Z1623,Z1623⟩,⟨(R u48 Z2407 48),Z6895,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3373,Z7438,Z3373,Z3373⟩⟩,⟨⟨(R u53 Z1032 53),Z5329,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u53 Z1887 53),Z6198,(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨Z2623,(R Z6999 u94 94),Z2623,Z2623⟩,⟨Z3601,(R Z7594 u94 94),Z3601,Z3601⟩⟩⟩,⟨⟨⟨Z289,Z3875,Z7806,Z289⟩,⟨(R (R Z1234 u72 72) u84 84),Z5577,(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u57 Z2089 57),(R Z6546 u94 94),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2846 117),(R Z7178 u94 94),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z5028 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1497 u94 94),(R Z5741 u126 126),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2241,Z6770,Z2241,Z2241⟩,⟨(R u121 Z3037 121),Z7302,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R (R Z5187 u60 60) u124 124),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112),(R (R (R (R Z809 u72 72) u76 76) u79 79) u112 112)⟩,⟨(R u65 Z1698 65),Z5974,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2441,Z6914,Z2441,Z2441⟩,⟨Z3427,Z7458,Z3427,Z3427⟩⟩,⟨⟨Z1087,(R Z5361 u126 126),Z1087,Z1087⟩,⟨Z1942,Z6270,Z1942,Z1942⟩,⟨(R (R Z2691 u36 36) u60 60),Z7038,(R (R Z2691 u36 36) u60 60),(R (R Z2691 u36 36) u60 60)⟩,⟨Z3671,(R Z7646 u94 94),Z3671,Z3671⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3682,Z7654,(R u1 Z7 1)⟩,⟨Z1098,Z5386,Z1098,Z1098⟩,⟨Z1951,Z6294,Z1951,Z1951⟩,⟨(R u100 Z2704 100),Z7044,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z323,Z3881,Z7834,Z323⟩,⟨(R u57 Z1250 57),(R (R (R Z5584 u60 60) u124 124) u126 126),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2115 121),(R Z6554 u94 94),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u64 Z2876 64),Z7184,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z612,(R Z5035 u79 79),Z612,Z612⟩,⟨Z1504,(R (R (R Z5750 u60 60) u124 124) u126 126),Z1504,Z1504⟩,⟨(R u100 Z2270 100),Z6787,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7328,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u65 Z849 65),(R Z5193 u91 91),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1729,Z5994,Z1729,Z1729⟩,⟨(R (R Z2452 u79 79) u112 112),Z6923,(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩,⟨Z3463,Z7468,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),Z3729,(R Z7694 u94 94),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,⟨Z1134,(R (R Z5429 u91 91) u126 126),Z1134,Z1134⟩,⟨Z1976,Z6354,Z1976,Z1976⟩,⟨(R u117 Z2741 117),Z7083,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z387,(R (R (R Z4721 u60 60) u124 124) u126 126),Z387,Z387⟩,⟨Z1317,(R (R Z5629 u60 60) u124 124),Z1317,Z1317⟩,⟨Z2157,Z6622,Z2157,Z2157⟩,⟨(R u57 Z2917 57),Z7218,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z5070 u60 60) u124 124),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1561,Z5792,Z1561,Z1561⟩,⟨Z2342,Z6827,Z2342,Z2342⟩,⟨(R Z3259 u128 128),Z7365,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R Z916 u66 66) u84 84),Z5246,(R (R Z916 u66 66) u84 84),(R (R Z916 u66 66) u84 84)⟩,⟨(R Z1787 u36 36),Z6070,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u64 (R u48 Z2471 48) 64),Z6943,(R u64 (R u48 Z2471 48) 64),(R u64 (R u48 Z2471 48) 64)⟩,⟨Z3538,(R Z7512 u94 94),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z175,Z3787,(R Z7737 u94 94),Z175⟩,⟨Z1167,(R (R (R Z5503 u60 60) u91 91) u124 124),Z1167,Z1167⟩,⟨Z2012,Z6414,Z2012,Z2012⟩,⟨(R u53 Z2760 53),Z7114,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4948 u79 79),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1358,Z5664,Z1358,Z1358⟩,⟨Z2187,Z6702,Z2187,Z2187⟩,⟨(R u121 Z2938 121),(R Z7248 u94 94),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z707,(R (R Z5100 u91 91) u126 126),Z707,Z707⟩,⟨(R (R Z1602 u79 79) u91 91),(R (R Z5832 u60 60) u124 124),(R (R Z1602 u79 79) u91 91),(R (R Z1602 u79 79) u91 91)⟩,⟨Z2379,Z6865,Z2379,Z2379⟩,⟨Z3335,Z7418,Z3335,Z3335⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5307 u60 60) u124 124),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u100 (R u68 Z1860 68) 100),Z6142,(R u100 (R u68 Z1860 68) 100),(R u100 (R u68 Z1860 68) 100)⟩,⟨Z2582,Z6986,Z2582,Z2582⟩,⟨Z3582,Z7574,Z3582,Z3582⟩⟩⟩,⟨⟨⟨Z228,Z3835,Z7772,Z228⟩,⟨Z1198,Z5547,Z1198,Z1198⟩,⟨Z2033,Z6498,Z2033,Z2033⟩,⟨(R u53 Z2819 53),Z7139,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z517,(R Z4994 u79 79),Z517,Z517⟩,⟨Z1447,(R (R (R Z5705 u60 60) u124 124) u126 126),Z1447,Z1447⟩,⟨Z2225,Z6749,Z2225,Z2225⟩,⟨(R u121 Z2981 121),Z7283,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z723,(R (R Z5145 u60 60) u124 124),Z723,Z723⟩,⟨Z1637,(R Z5868 u126 126),Z1637,Z1637⟩,⟨Z2412,Z6902,Z2412,Z2412⟩,⟨Z3382,(R Z7444 u94 94),Z3382,Z3382⟩⟩,⟨⟨(R u117 Z1058 117),Z5342,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u117 Z1907 117),Z6226,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2649,Z7006,Z2649,Z2649⟩,⟨Z3620,Z7603,Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3689,Z7662,(R u1 Z13 1)⟩,⟨Z1105,(R (R Z5405 u60 60) u124 124),Z1105,Z1105⟩,⟨Z1959,(R Z6310 u94 94),Z1959,Z1959⟩,⟨(R u53 Z2724 53),Z7051,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R (R (R Z332 u67 67) u72 72) u79 79),Z3885,Z7844,(R (R (R Z332 u67 67) u72 72) u79 79)⟩,⟨(R u121 Z1271 121),Z5590,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u121 Z2123 121),Z6570,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z2891,Z7191,Z2891,Z2891⟩⟩,⟨⟨(R Z620 u14 14),(R (R (R Z5048 u60 60) u79 79) u124 124),(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1511,Z5760,Z1511,Z1511⟩,⟨Z2316,Z6800,Z2316,Z2316⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7341,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z882,Z5207,Z882,Z882⟩,⟨(R Z1738 u36 36),Z6010,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u48 Z2459 48),Z6928,(R u48 Z2459 48),(R u48 Z2459 48)⟩,⟨Z3469,Z7476,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3738,Z7703,(R u4 (R u1 Z39 1) 4)⟩,⟨Z1151,(R (R Z5452 u91 91) u126 126),Z1151,Z1151⟩,⟨Z1986,Z6366,Z1986,Z1986⟩,⟨(R u117 Z2747 117),Z7089,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4912 u79 79),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1334,(R (R Z5644 u60 60) u124 124),Z1334,Z1334⟩,⟨Z2166,Z6654,Z2166,Z2166⟩,⟨(R u57 Z2922 57),(R Z7228 u94 94),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u78 Z685 78),Z5074,(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1567,Z5802,Z1567,Z1567⟩,⟨Z2347,Z6837,Z2347,Z2347⟩,⟨(R u64 (R u48 Z3267 48) 64),Z7372,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩,⟨⟨Z930,Z5264,Z930,Z930⟩,⟨(R u100 Z1792 100),Z6081,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R u48 Z2476 48),(R Z6961 u94 94),(R u48 Z2476 48),(R u48 Z2476 48)⟩,⟨Z3543,Z7519,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u1 Z182 1),Z3793,(R Z7749 u94 94),(R u1 Z182 1)⟩,⟨Z1176,(R (R Z5518 u60 60) u124 124),Z1176,Z1176⟩,⟨Z2018,Z6438,Z2018,Z2018⟩,⟨(R u117 Z2780 117),Z7122,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R Z466 u14 14),(R (R (R (R Z4963 u60 60) u79 79) u91 91) u124 124),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1394,Z5676,Z1394,Z1394⟩,⟨Z2196,Z6720,Z2196,Z2196⟩,⟨(R u121 Z2942 121),(R Z7254 u94 94),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z711,Z5114,Z711,Z711⟩,⟨(R u64 Z1615 64),(R (R Z5836 u60 60) u124 124),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R (R Z2395 u112 112) u126 126),Z6874,(R (R Z2395 u112 112) u126 126),(R (R Z2395 u112 112) u126 126)⟩,⟨Z3351,(R Z7424 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u4 Z984 4),(R (R Z5311 u60 60) u124 124),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u100 Z1865 100),Z6158,(R u100 Z1865 100),(R u100 Z1865 100)⟩,⟨Z2605,Z6990,Z2605,Z2605⟩,⟨Z3589,Z7582,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R Z254 u14 14),Z3841,Z7783,(R Z254 u14 14)⟩,⟨Z1210,(R (R Z5556 u60 60) u124 124),Z1210,Z1210⟩,⟨(R Z2053 u36 36),(R Z6534 u94 94),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u117 Z2833 117),Z7150,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R (R (R Z545 u67 67) u79 79) u91 91),(R Z5004 u79 79),(R (R (R Z545 u67 67) u79 79) u91 91),(R (R (R Z545 u67 67) u79 79) u91 91)⟩,⟨Z1471,(R (R Z5714 u60 60) u124 124),Z1471,Z1471⟩,⟨Z2234,Z6755,Z2234,Z2234⟩,⟨(R u57 Z3010 57),Z7290,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z729,(R (R Z5162 u60 60) u124 124),Z729,Z729⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R (R Z5872 u60 60) u124 124) u126 126),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2417,(R Z6907 u94 94),Z2417,Z2417⟩,⟨Z3413,(R Z7449 u94 94),Z3413,Z3413⟩⟩,⟨⟨(R u117 Z1065 117),(R (R Z5349 u60 60) u124 124),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1914 117),Z6242,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2662,Z7023,Z2662,Z2662⟩,⟨Z3637,(R Z7633 u94 94),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3713,Z7675,(R u1 Z17 1)⟩,⟨Z1118,Z5411,Z1118,Z1118⟩,⟨Z1966,Z6322,Z1966,Z1966⟩,⟨(R u53 Z2731 53),Z7062,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u4 Z340 4),Z4405,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1288,Z5604,Z1288,Z1288⟩,⟨Z2131,Z6590,Z2131,Z2131⟩,⟨Z2904,Z7196,Z2904,Z2904⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z5052 u79 79) u126 126),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1521 u14 14),(R (R Z5776 u60 60) u124 124),(R Z1521 u14 14),(R Z1521 u14 14)⟩,⟨Z2321,Z6813,Z2321,Z2321⟩,⟨(R u64 Z3174 64),Z7350,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z895,(R Z5221 u91 91),Z895,Z895⟩,⟨(R u100 Z1749 100),Z6034,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u48 Z2463 48),Z6935,(R u48 Z2463 48),(R u48 Z2463 48)⟩,⟨Z3488,Z7483,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3758,Z7723,(R u4 (R u1 Z92 1) 4)⟩,⟨Z1156,(R (R (R Z5470 u60 60) u91 91) u124 124),Z1156,Z1156⟩,⟨Z2001,Z6382,Z2001,Z2001⟩,⟨(R u117 Z2752 117),(R Z7097 u94 94),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4921 u79 79),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1338,(R Z5648 u126 126),Z1338,Z1338⟩,⟨Z2174,Z6666,Z2174,Z2174⟩,⟨(R u57 Z2929 57),Z7236,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z693 78),Z5078,(R u78 Z693 78),(R u78 Z693 78)⟩,⟨Z1571,(R Z5809 u126 126),Z1571,Z1571⟩,⟨(R u48 Z2351 48),(R Z6844 u94 94),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u64 Z3279 64),Z7389,(R u64 Z3279 64),(R u64 Z3279 64)⟩⟩,⟨⟨Z942,Z5281,Z942,Z942⟩,⟨Z1808,Z6110,Z1808,Z1808⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6967,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3566,(R Z7527 u94 94),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z207 65),Z3803,(R Z7756 u94 94),(R u65 Z207 65)⟩,⟨Z1180,Z5522,Z1180,Z1180⟩,⟨Z2024,(R Z6456 u94 94),Z2024,Z2024⟩,⟨(R u117 Z2786 117),(R Z7128 u94 94),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z485 78),(R (R (R Z4976 u60 60) u79 79) u124 124),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1415,Z5686,Z1415,Z1415⟩,⟨Z2212,Z6729,Z2212,Z2212⟩,⟨Z2946,Z7260,Z2946,Z2946⟩⟩,⟨⟨Z715,(R (R Z5124 u60 60) u124 124),Z715,Z715⟩,⟨Z1620,Z5856,Z1620,Z1620⟩,⟨(R u48 Z2404 48),(R Z6891 u94 94),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3357,Z7432,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z990 4),(R (R Z5325 u91 91) u126 126),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u53 Z1881 53),Z6190,(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨Z2610,(R Z6996 u94 94),Z2610,Z2610⟩,⟨Z3595,(R Z7591 u94 94),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u78 Z274 78),Z3868,Z7788,(R u78 Z274 78)⟩,⟨(R (R Z1229 u72 72) u84 84),(R (R Z5574 u60 60) u124 124),(R (R Z1229 u72 72) u84 84),(R (R Z1229 u72 72) u84 84)⟩,⟨(R (R Z2080 u72 72) u112 112),(R Z6538 u94 94),(R (R Z2080 u72 72) u112 112),(R (R Z2080 u72 72) u112 112)⟩,⟨(R u117 Z2843 117),Z7173,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z5019 u79 79) u126 126),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1487,(R (R Z5729 u60 60) u124 124),Z1487,Z1487⟩,⟨Z2238,Z6761,Z2238,Z2238⟩,⟨(R u57 Z3014 57),Z7298,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u48 Z765 48),(R (R Z5180 u60 60) u124 124),(R u48 Z765 48),(R u48 Z765 48)⟩,⟨(R u1 Z1663 1),Z5962,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2421,Z6911,Z2421,Z2421⟩,⟨Z3420,Z7455,Z3420,Z3420⟩⟩,⟨⟨Z1076,Z5355,Z1076,Z1076⟩,⟨Z1935,Z6260,Z1935,Z1935⟩,⟨Z2667,Z7029,Z2667,Z2667⟩,⟨Z3647,(R Z7643 u94 94),Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3721,(R Z7688 u94 94),(R u65 Z30 65)⟩,⟨(R Z1126 u94 94),(R (R (R Z5415 u60 60) u124 124) u126 126),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1972,Z6338,Z1972,Z1972⟩,⟨(R u117 Z2737 117),Z7076,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z347 4),(R Z4463 u126 126),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1305,(R (R Z5614 u60 60) u124 124),Z1305,Z1305⟩,⟨Z2149,Z6606,Z2149,Z2149⟩,⟨(R Z2909 u128 128),Z7200,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z5056 u79 79) u126 126),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1554,(R Z5784 u126 126),Z1554,Z1554⟩,⟨Z2330,Z6823,Z2330,Z2330⟩,⟨Z3237,(R Z7358 u94 94),Z3237,Z3237⟩⟩,⟨⟨(R (R Z911 u66 66) u84 84),Z5234,(R (R Z911 u66 66) u84 84),(R (R Z911 u66 66) u84 84)⟩,⟨(R Z1763 u66 66),Z6050,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R u48 Z2467 48),Z6939,(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3498,(R Z7502 u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3778,(R Z7733 u94 94),(R u4 Z152 4)⟩,⟨Z1161,(R (R Z5486 u91 91) u126 126),Z1161,Z1161⟩,⟨Z2005,Z6402,Z2005,Z2005⟩,⟨(R u53 Z2756 53),Z7105,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4935 u79 79) u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1347,(R Z5652 u126 126),Z1347,Z1347⟩,⟨Z2183,Z6678,Z2183,Z2183⟩,⟨(R u121 Z2933 121),Z7243,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R (R u78 Z702 78) u94 94),(R Z5086 u126 126),(R (R u78 Z702 78) u94 94),(R (R u78 Z702 78) u94 94)⟩,⟨Z1583,(R (R Z5815 u60 60) u124 124),Z1583,Z1583⟩,⟨(R u48 Z2359 48),Z6854,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3319,Z7402,Z3319,Z3319⟩⟩,⟨⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R (R Z5300 u60 60) u124 124),(R (R (R Z967 u67 67) u84 84) u91 91),(R (R (R Z967 u67 67) u84 84) u91 91)⟩,⟨(R u100 (R u68 Z1853 68) 100),(R Z6129 u94 94),(R u100 (R u68 Z1853 68) 100),(R u100 (R u68 Z1853 68) 100)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6979,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3577,Z7557,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u65 Z214 65),Z3809,(R Z7761 u94 94),(R u65 Z214 65)⟩,⟨Z1186,Z5536,Z1186,Z1186⟩,⟨Z2028,Z6482,Z2028,Z2028⟩,⟨(R u53 Z2809 53),(R Z7133 u94 94),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z506,(R (R Z4989 u79 79) u126 126),Z506,Z506⟩,⟨(R (R (R Z1443 u76 76) u91 91) u124 124),Z5698,(R (R (R Z1443 u76 76) u91 91) u124 124),(R (R (R Z1443 u76 76) u91 91) u124 124)⟩,⟨Z2219,Z6740,Z2219,Z2219⟩,⟨(R u57 Z2954 57),Z7267,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z719,Z5130,Z719,Z719⟩,⟨(R u64 Z1624 64),(R (R Z5863 u60 60) u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u48 Z2408 48),Z6897,(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3375,Z7439,Z3375,Z3375⟩⟩,⟨⟨(R u53 Z1038 53),(R (R Z5337 u60 60) u124 124),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u53 Z1888 53),Z6202,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2634,Z7002,Z2634,Z2634⟩,⟨Z3602,(R Z7595 u94 94),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z290,Z3876,Z7808,Z290⟩,⟨Z1235,(R (R Z5578 u60 60) u124 124),Z1235,Z1235⟩,⟨(R u57 Z2095 57),(R Z6549 u94 94),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u117 Z2847 117),Z7179,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z563 4),(R Z5030 u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1498 u94 94),(R (R Z5744 u60 60) u124 124),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2242,Z6773,Z2242,Z2242⟩,⟨(R u121 Z3039 121),Z7303,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z814 1),(R Z5188 u126 126),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1700 65),Z5978,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,Z6915,Z2444,Z2444⟩,⟨Z3430,Z7459,Z3430,Z3430⟩⟩,⟨⟨Z1088,(R (R Z5370 u60 60) u124 124),Z1088,Z1088⟩,⟨Z1945,Z6278,Z1945,Z1945⟩,⟨(R (R Z2692 u36 36) u60 60),Z7039,(R (R Z2692 u36 36) u60 60),(R (R Z2692 u36 36) u60 60)⟩,⟨Z3672,(R Z7647 u94 94),Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3683,Z7656,(R u1 Z8 1)⟩,⟨Z1100,(R (R Z5387 u60 60) u124 124),Z1100,Z1100⟩,⟨Z1952,Z6298,Z1952,Z1952⟩,⟨(R (R Z2714 u84 84) u124 124),Z7045,(R (R Z2714 u84 84) u124 124),(R (R Z2714 u84 84) u124 124)⟩⟩,⟨⟨(R (R (R Z328 u67 67) u72 72) u79 79),Z3882,Z7838,(R (R (R Z328 u67 67) u72 72) u79 79)⟩,⟨(R u57 Z1251 57),(R (R Z5585 u60 60) u124 124),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2117 121),(R Z6557 u94 94),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z2877 64),Z7185,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z613,(R Z5042 u79 79),Z613,Z613⟩,⟨Z1505,(R (R Z5751 u60 60) u124 124),Z1505,Z1505⟩,⟨(R (R (R Z2291 u76 76) u112 112) u124 124),Z6789,(R (R (R Z2291 u76 76) u112 112) u124 124),(R (R (R Z2291 u76 76) u112 112) u124 124)⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7333 u94 94),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u65 Z851 65),Z5204,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1734 u36 36),Z5998,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u48 Z2456 48),Z6924,(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3464,Z7472,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3733,(R Z7695 u94 94),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1135,(R (R (R Z5440 u60 60) u91 91) u124 124),Z1135,Z1135⟩,⟨Z1977,Z6358,Z1977,Z1977⟩,⟨(R u117 Z2742 117),(R Z7085 u94 94),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u1 Z389 1),(R (R (R Z4723 u60 60) u124 124) u126 126),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1328,(R Z5630 u126 126),Z1328,Z1328⟩,⟨Z2159,Z6638,Z2159,Z2159⟩,⟨(R u57 Z2918 57),Z7221,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u78 Z680 78),(R Z5071 u126 126),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1564,(R (R Z5793 u60 60) u124 124),Z1564,Z1564⟩,⟨Z2344,(R Z6829 u94 94),Z2344,Z2344⟩,⟨(R Z3260 u128 128),Z7366,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z917,Z5247,Z917,Z917⟩,⟨(R Z1788 u36 36),Z6074,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u48 Z2472 48),Z6944,(R u48 Z2472 48),(R u48 Z2472 48)⟩,⟨Z3539,Z7513,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),Z3789,(R Z7738 u94 94),(R u1 Z176 1)⟩,⟨Z1169,(R (R (R (R Z5506 u60 60) u91 91) u124 124) u126 126),Z1169,Z1169⟩,⟨Z2013,Z6418,Z2013,Z2013⟩,⟨(R u53 Z2761 53),Z7116,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z462 u14 14),(R (R (R Z4949 u60 60) u79 79) u124 124),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1363,(R (R Z5669 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2188,Z6716,Z2188,Z2188⟩,⟨(R u121 Z2939 121),(R Z7250 u94 94),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z708,Z5102,Z708,Z708⟩,⟨(R (R Z1604 u79 79) u91 91),(R Z5833 u126 126),(R (R Z1604 u79 79) u91 91),(R (R Z1604 u79 79) u91 91)⟩,⟨(R u78 Z2381 78),Z6869,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨Z3337,Z7420,Z3337,Z3337⟩⟩,⟨⟨(R u4 Z978 4),(R Z5308 u126 126),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u100 (R u68 Z1862 68) 100),Z6146,(R u100 (R u68 Z1862 68) 100),(R u100 (R u68 Z1862 68) 100)⟩,⟨Z2585,Z6987,Z2585,Z2585⟩,⟨Z3583,Z7576,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z244,Z3837,Z7776,Z244⟩,⟨Z1203,(R (R Z5548 u60 60) u124 124),Z1203,Z1203⟩,⟨(R u48 Z2038 48),Z6502,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u53 Z2820 53),Z7140,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91),(R (R (R Z4999 u60 60) u79 79) u124 124),(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91),(R (R (R (R Z540 u67 67) u76 76) u79 79) u91 91)⟩,⟨Z1450,(R (R Z5706 u60 60) u124 124),Z1450,Z1450⟩,⟨Z2226,Z6750,Z2226,Z2226⟩,⟨(R u121 Z2982 121),Z7284,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨Z724,(R Z5146 u126 126),Z724,Z724⟩,⟨Z1638,(R (R (R Z5869 u60 60) u124 124) u126 126),Z1638,Z1638⟩,⟨Z2414,Z6904,Z2414,Z2414⟩,⟨Z3384,(R Z7446 u94 94),Z3384,Z3384⟩⟩,⟨⟨(R u117 Z1059 117),Z5344,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1909 117),Z6234,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2659,Z7007,Z2659,Z2659⟩,⟨Z3632,Z7618,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3708,Z7663,(R u1 Z14 1)⟩,⟨Z1108,(R Z5406 u126 126),Z1108,Z1108⟩,⟨Z1962,Z6314,Z1962,Z1962⟩,⟨(R u53 Z2725 53),Z7055,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R (R Z333 u67 67) u79 79),Z3886,(R (R Z333 u67 67) u79 79),(R (R Z333 u67 67) u79 79)⟩,⟨(R u121 Z1279 121),Z5594,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2125 121),Z6578,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2895,(R Z7192 u94 94),Z2895,Z2895⟩⟩,⟨⟨(R Z621 u14 14),(R (R Z5049 u79 79) u126 126),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1513,Z5762,Z1513,Z1513⟩,⟨Z2318,Z6801,Z2318,Z2318⟩,⟨(R u64 Z3170 64),(R Z7343 u94 94),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z885,(R Z5208 u91 91),Z885,Z885⟩,⟨(R u100 Z1740 100),Z6014,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u64 (R u48 Z2460 48) 64),Z6929,(R u64 (R u48 Z2460 48) 64),(R u64 (R u48 Z2460 48) 64)⟩,⟨Z3470,Z7477,Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3739,Z7712,(R u4 (R u1 Z89 1) 4)⟩,⟨Z1153,(R Z5453 u91 91),Z1153,Z1153⟩,⟨Z1990,Z6370,Z1990,Z1990⟩,⟨(R u117 Z2748 117),Z7091,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4916 u79 79),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1335 u94 94),(R Z5645 u126 126),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨Z2167,Z6657,Z2167,Z2167⟩,⟨(R u57 Z2926 57),Z7232,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z687 78),Z5075,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1568,(R (R Z5804 u60 60) u124 124),Z1568,Z1568⟩,⟨Z2348,(R Z6839 u94 94),Z2348,Z2348⟩,⟨(R u64 (R u48 Z3272 48) 64),Z7383,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩,⟨⟨Z935,(R (R Z5265 u60 60) u124 124),Z935,Z935⟩,⟨(R u100 Z1793 100),Z6086,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6962,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3546,(R Z7522 u94 94),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z186 1),Z3795,(R Z7751 u94 94),(R u1 Z186 1)⟩,⟨Z1177,(R Z5519 u126 126),Z1177,Z1177⟩,⟨Z2021,Z6442,Z2021,Z2021⟩,⟨(R u117 Z2782 117),Z7123,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u78 Z472 78),(R (R (R Z4964 u79 79) u91 91) u126 126),(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1395,(R (R Z5677 u60 60) u124 124),Z1395,Z1395⟩,⟨Z2198,(R Z6721 u94 94),Z2198,Z2198⟩,⟨(R u121 Z2943 121),(R Z7255 u94 94),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z712,Z5119,Z712,Z712⟩,⟨Z1617,(R Z5837 u126 126),Z1617,Z1617⟩,⟨Z2401,Z6879,Z2401,Z2401⟩,⟨Z3352,Z7428,Z3352,Z3352⟩⟩,⟨⟨(R u4 Z986 4),(R Z5312 u126 126),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1871,Z6162,Z1871,Z1871⟩,⟨Z2607,(R Z6992 u94 94),Z2607,Z2607⟩,⟨Z3591,Z7584,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u78 Z262 78),Z3854,Z7784,(R u78 Z262 78)⟩,⟨Z1212,(R Z5557 u126 126),Z1212,Z1212⟩,⟨Z2059,(R Z6535 u94 94),Z2059,Z2059⟩,⟨(R u117 Z2834 117),Z7160,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z548 4),(R (R (R Z5009 u60 60) u79 79) u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1472,(R Z5715 u126 126),Z1472,Z1472⟩,⟨Z2235,Z6758,Z2235,Z2235⟩,⟨(R u57 Z3011 57),Z7295,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z730,(R Z5163 u126 126),Z730,Z730⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5914 u94 94),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2418,Z6908,Z2418,Z2418⟩,⟨Z3415,(R Z7450 u94 94),Z3415,Z3415⟩⟩,⟨⟨(R u117 Z1067 117),(R Z5350 u126 126),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1917 117),(R Z6253 u94 94),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2663,Z7025,Z2663,Z2663⟩,⟨Z3641,Z7637,Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3716,Z7676,(R u1 Z18 1)⟩,⟨Z1121,(R (R Z5412 u60 60) u124 124),Z1121,Z1121⟩,⟨Z1969,Z6326,Z1969,Z1969⟩,⟨(R u53 Z2732 53),Z7066,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u4 Z341 4),Z4407,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1299,(R (R Z5605 u60 60) u124 124),Z1299,Z1299⟩,⟨Z2136,Z6592,Z2136,Z2136⟩,⟨(R Z2906 u128 128),Z7197,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u78 Z632 78),(R Z5053 u79 79),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1523 u14 14),(R Z5777 u126 126),(R Z1523 u14 14),(R Z1523 u14 14)⟩,⟨Z2322,Z6814,Z2322,Z2322⟩,⟨Z3183,Z7351,Z3183,Z3183⟩⟩,⟨⟨Z897,Z5231,Z897,Z897⟩,⟨(R u100 Z1750 100),Z6038,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u64 (R u48 Z2464 48) 64),(R Z6936 u94 94),(R u64 (R u48 Z2464 48) 64),(R u64 (R u48 Z2464 48) 64)⟩,⟨Z3489,Z7486,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3760,Z7725,(R u4 Z145 4)⟩,⟨Z1157,(R (R Z5471 u91 91) u126 126),Z1157,Z1157⟩,⟨Z2002,Z6386,Z2002,Z2002⟩,⟨Z2753,Z7098,Z2753,Z2753⟩⟩,⟨⟨(R u65 Z424 65),(R Z4923 u79 79),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R Z1339 u94 94),Z5649,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2175,Z6668,Z2175,Z2175⟩,⟨(R u121 Z2930 121),(R Z7238 u94 94),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u78 Z696 78),Z5079,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1572,(R (R Z5811 u60 60) u124 124),Z1572,Z1572⟩,⟨Z2353,(R Z6845 u94 94),Z2353,Z2353⟩,⟨(R u64 (R u48 Z3280 48) 64),Z7392,(R u64 (R u48 Z3280 48) 64),(R u64 (R u48 Z3280 48) 64)⟩⟩,⟨⟨Z956,(R (R Z5282 u60 60) u124 124),Z956,Z956⟩,⟨(R Z1817 u67 67),Z6114,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6972 u94 94),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3568,(R Z7528 u94 94),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z208 65),Z3805,(R Z7757 u94 94),(R u65 Z208 65)⟩,⟨Z1181,Z5528,Z1181,Z1181⟩,⟨Z2025,Z6462,Z2025,Z2025⟩,⟨(R u117 Z2789 117),(R Z7129 u94 94),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R Z490 u66 66) u76 76),(R (R Z4977 u79 79) u126 126),(R (R Z490 u66 66) u76 76),(R (R Z490 u66 66) u76 76)⟩,⟨(R Z1418 u60 60),Z5694,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2214,Z6733,Z2214,Z2214⟩,⟨(R u57 Z2951 57),Z7261,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z716,(R Z5125 u126 126),Z716,Z716⟩,⟨(R u64 Z1621 64),(R (R Z5857 u60 60) u124 124),(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨(R u48 Z2405 48),Z6892,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3359,(R Z7434 u94 94),Z3359,Z3359⟩⟩,⟨⟨Z1023,(R Z5326 u91 91),Z1023,Z1023⟩,⟨(R u53 Z1883 53),(R Z6193 u94 94),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨Z2611,(R Z6997 u94 94),Z2611,Z2611⟩,⟨Z3596,(R Z7592 u94 94),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u72 72),Z3873,Z7789,(R (R Z277 u66 66) u72 72)⟩,⟨(R (R Z1231 u72 72) u84 84),(R Z5575 u126 126),(R (R Z1231 u72 72) u84 84),(R (R Z1231 u72 72) u84 84)⟩,⟨Z2083,(R Z6541 u94 94),Z2083,Z2083⟩,⟨(R u117 Z2844 117),Z7176,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z5021 u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1495 u94 94),Z5731,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2239,Z6766,Z2239,Z2239⟩,⟨(R u57 Z3015 57),Z7299,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u48 Z768 48),(R (R Z5184 u60 60) u124 124),(R u48 Z768 48),(R u48 Z768 48)⟩,⟨(R u1 Z1674 1),Z5966,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2438,Z6912,Z2438,Z2438⟩,⟨Z3422,Z7456,Z3422,Z3422⟩⟩,⟨⟨Z1079,Z5357,Z1079,Z1079⟩,⟨Z1937,Z6262,Z1937,Z1937⟩,⟨(R Z2689 u36 36),Z7031,(R Z2689 u36 36),(R Z2689 u36 36)⟩,⟨Z3649,(R Z7644 u94 94),Z3649,Z3649⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3722,(R Z7691 u94 94),(R u65 Z31 65)⟩,⟨(R Z1127 u94 94),(R (R Z5416 u60 60) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1973,Z6340,Z1973,Z1973⟩,⟨(R u117 Z2738 117),Z7079,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z351 4),(R (R Z4697 u60 60) u124 124),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1310,Z5621,Z1310,Z1310⟩,⟨Z2151,Z6610,Z2151,Z2151⟩,⟨(R Z2910 u128 128),Z7204,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨Z644,Z5057,Z644,Z644⟩,⟨Z1556,(R (R (R Z5786 u60 60) u124 124) u126 126),Z1556,Z1556⟩,⟨Z2332,Z6824,Z2332,Z2332⟩,⟨Z3256,(R Z7359 u94 94),Z3256,Z3256⟩⟩,⟨⟨(R (R Z913 u66 66) u84 84),Z5243,(R (R Z913 u66 66) u84 84),(R (R Z913 u66 66) u84 84)⟩,⟨Z1765,Z6054,Z1765,Z1765⟩,⟨(R u64 (R u48 Z2468 48) 64),Z6940,(R u64 (R u48 Z2468 48) 64),(R u64 (R u48 Z2468 48) 64)⟩,⟨Z3500,Z7507,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3780,(R Z7734 u94 94),(R u4 Z153 4)⟩,⟨Z1163,(R Z5487 u91 91),Z1163,Z1163⟩,⟨Z2007,Z6406,Z2007,Z2007⟩,⟨(R u53 Z2757 53),Z7107,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4936 u79 79),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1349,Z5657,Z1349,Z1349⟩,⟨Z2184,Z6682,Z2184,Z2184⟩,⟨(R u121 Z2934 121),Z7244,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R (R u78 Z703 78) u94 94),Z5087,(R (R u78 Z703 78) u94 94),(R (R u78 Z703 78) u94 94)⟩,⟨Z1588,(R (R Z5825 u60 60) u124 124),Z1588,Z1588⟩,⟨(R u48 Z2360 48),Z6857,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3323,Z7412,Z3323,Z3323⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R Z5301 u126 126),(R (R (R Z968 u67 67) u84 84) u91 91),(R (R (R Z968 u67 67) u84 84) u91 91)⟩,⟨(R u100 (R u68 Z1854 68) 100),(R Z6130 u94 94),(R u100 (R u68 Z1854 68) 100),(R u100 (R u68 Z1854 68) 100)⟩,⟨Z2560,Z6980,Z2560,Z2560⟩,⟨Z3578,Z7567,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z218 65),Z3823,(R Z7763 u94 94),(R u65 Z218 65)⟩,⟨Z1191,Z5538,Z1191,Z1191⟩,⟨Z2029,Z6486,Z2029,Z2029⟩,⟨(R u53 Z2810 53),(R Z7134 u94 94),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z512,(R Z4990 u79 79),Z512,Z512⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124),(R (R Z5699 u60 60) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124),(R (R (R (R Z1444 u76 76) u84 84) u91 91) u124 124)⟩,⟨Z2221,Z6742,Z2221,Z2221⟩,⟨(R u57 Z2955 57),Z7269,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z720,(R (R Z5135 u60 60) u124 124),Z720,Z720⟩,⟨(R u64 Z1625 64),(R Z5864 u126 126),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u48 Z2409 48),Z6898,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3376,Z7440,Z3376,Z3376⟩⟩,⟨⟨(R u53 Z1039 53),(R Z5338 u126 126),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u117 Z1900 117),Z6210,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2635,Z7003,Z2635,Z2635⟩,⟨Z3603,Z7599,Z3603,Z3603⟩⟩⟩,⟨⟨⟨Z301,Z3877,Z7812,Z301⟩,⟨(R u57 Z1239 57),(R (R Z5581 u60 60) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u57 Z2099 57),(R Z6550 u94 94),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u117 Z2848 117),Z7180,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z564 4),(R Z5032 u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1499,(R Z5745 u126 126),Z1499,Z1499⟩,⟨(R u48 Z2243 48),Z6775,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R (R Z3050 u91 91) u124 124),Z7304,(R (R Z3050 u91 91) u124 124),(R (R Z3050 u91 91) u124 124)⟩⟩,⟨⟨(R u65 Z840 65),(R (R (R Z5190 u60 60) u124 124) u126 126),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1703 65),Z5982,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6917,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩,⟨Z3441,Z7462,Z3441,Z3441⟩⟩,⟨⟨Z1090,(R Z5371 u126 126),Z1090,Z1090⟩,⟨Z1947,Z6282,Z1947,Z1947⟩,⟨Z2693,Z7040,Z2693,Z2693⟩,⟨Z3675,(R Z7648 u94 94),Z3675,Z3675⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32771 ok32771)
