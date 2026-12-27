import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s29962 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3391851) (lf 90119) (lf 90119)) (node (lf 88859811084653856798556166) (lf 1144031961552699436) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028807) (lf 140752723427366) (lf 7047028807) (lf 7047028807)) (node (lf 1908905) (lf 122056528871456) (lf 1908905) (lf 1908905))) (node (node (lf 9597722763) (lf 837768495663366196) (lf 9597722763) (lf 9597722763)) (node (lf 97318524510351) (lf 9371900852629469298742) (lf 97318524510351) (lf 97318524510351)) (node (lf 15101206733) (lf 5903597691702104670220) (lf 15101206733) (lf 15101206733)) (node (lf 2023635) (lf 7969930293024530235454) (lf 2023635) (lf 2023635))) (node (node (lf 7748434236364146507923) (lf 16912449543) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 65424633159703) (lf 9371954907919625748556) (lf 65424633159703) (lf 65424633159703)) (node (lf 122609976533143) (lf 96766553096206) (lf 122609976533143) (lf 122609976533143)) (lf 1153060609606910140)) (node (node (lf 12684845205) (lf 119852807585822) (lf 12684845205) (lf 12684845205)) (node (lf 138551150198964) (lf 1022407285433204758) (lf 138551150198964) (lf 138551150198964)) (node (lf 53332689952801) (lf 96767089967126) (lf 53332689952801) (lf 53332689952801)) (lf 3211569))) (node (node (node (lf 1335443) (lf 3473789) (lf 1335443) (lf 1335443)) (node (lf 2751782949) (lf 126455514972206) (lf 2751782949) (lf 2751782949)) (node (lf 15638143177) (lf 1022421581634715708) (lf 15638143177) (lf 15638143177)) (node (lf 1941675) (lf 8191210142822503530532) (lf 1941675) (lf 1941675))) (node (node (lf 9731940491) (lf 12214902838) (lf 9731940491) (lf 9731940491)) (node (lf 11879702673) (lf 138550948364346) (lf 11879702673) (lf 11879702673)) (node (lf 14698586323) (lf 7231862344203410636812) (lf 14698586323) (lf 14698586323)) (node (lf 8523800679) (lf 17181474884) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832447049751) (lf 1144026464598868044) (lf 47832447049751) (lf 47832447049751)) (node (lf 9076626847213796245654) (lf 9371972930014716657754) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15101272279) (lf 1153043559927758862) (lf 15101272279) (lf 15101272279)) (lf 17249067233)) (node (node (lf 18144022421519) (lf 14362001438) (lf 18144022421519) (lf 18144022421519)) (node (lf 105015844192430) (lf 1022418280818081818) (lf 105015844192430) (lf 105015844192430)) (node (lf 1013431976446263456) (lf 114359276273686) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3350935))) (node (node (node (lf 319495) (lf 117656670355486) (lf 319495) (lf 319495)) (node (lf 15637749925) (lf 116560312827956) (lf 15637749925) (lf 15637749925)) (node (lf 12249124497688531386436) (lf 1044959920871243838) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 16980484325) (lf 17181229094) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473615) (lf 954865384644313146) (lf 3288473615) (lf 3288473615)) (node (lf 6863008549520194945170) (lf 139651667968076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 12544308434414017740820) (lf 5903624714399380570126) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 17249001705)) (node (node (lf 2214797333) (lf 1008923973335646294) (lf 2214797333) (lf 2214797333)) (node (lf 833265998702641304) (lf 1022439170599796748) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610245066907) (lf 8191210134026410508308) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)) (node (node (lf 86441664369572614550798358) (lf 981902372551442462) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 55531042086981) (lf 1022425977802244128) (lf 55531042086981) (lf 55531042086981)) (node (lf 130307766132933) (lf 8191201130125690634266) (lf 130307766132933) (lf 130307766132933)) (lf 3473749))) (node (node (node (lf 1646727) (lf 1089580) (lf 1646727) (lf 1646727)) (node (lf 26941055082509) (lf 9371972909123995729972) (lf 26941055082509) (lf 26941055082509)) (node (lf 14027382927) (lf 15235416144) (lf 14027382927) (lf 14027382927)) (node (lf 140753327947984) (lf 127555697705016) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 14027071633) (lf 14362386518) (lf 14027071633) (lf 14027071633)) (node (lf 99517816152213) (lf 126458467762266) (lf 99517816152213) (lf 99517816152213)) (node (lf 48934106488855) (lf 84671925010446) (lf 48934106488855) (lf 48934106488855)) (lf 1040507)) (node (node (lf 7969822190145161576596) (lf 1144034161180262490) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 105015911211163) (lf 1044959917650018318) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825364451359) (lf 6493974572352735019030) (lf 69825364451359) (lf 69825364451359)) (lf 3244315)) (node (node (lf 12013887651) (lf 12214255660) (lf 12013887651) (lf 12013887651)) (node (lf 56630687899719) (lf 1022435873675477028) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 7010591498306157215776) (lf 57731273498697) (lf 57731273498697)) (lf 3539291)))) (node (node (node (node (lf 548899) (lf 3359091) (lf 548899) (lf 548899)) (node (lf 127005338443943) (lf 1144052852273938476) (lf 127005338443943) (lf 127005338443943)) (node (lf 5973352521) (lf 1022431476434206768) (lf 5973352521) (lf 5973352521)) (node (lf 892971) (lf 6789194542823244169252) (lf 892971) (lf 892971))) (node (node (lf 10403045515) (lf 954862085975212084) (lf 10403045515) (lf 10403045515)) (node (lf 96218744414351) (lf 9371927874227233570870) (lf 96218744414351) (lf 96218744414351)) (node (lf 1843409) (lf 5682272791614206427148) (lf 1843409) (lf 1843409)) (node (lf 2056371) (lf 118760007204926) (lf 2056371) (lf 2056371))) (node (node (lf 10182981044251920580612) (lf 17046683655) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101717107957911) (lf 8486511196778003169364) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076798002144061571222) (lf 7010609502809062080526) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 14093884496544902529118)) (node (node (lf 12684894349) (lf 12080021534) (lf 12684894349) (lf 12684894349)) (node (lf 69823216705591) (lf 855766399216762902) (lf 69823216705591) (lf 69823216705591)) (node (lf 1585320401457250336) (lf 7010609507207108591638) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3473717))) (node (node (node (lf 1089541) (lf 3383707) (lf 1089541) (lf 1089541)) (node (lf 3288670245) (lf 9371900848231422787630) (lf 3288670245) (lf 3288670245)) (node (lf 1679563) (lf 1022435875286089788) (lf 1679563) (lf 1679563)) (node (lf 2056363) (lf 114360215797796) (lf 2056363) (lf 2056363))) (node (node (lf 1171471) (lf 981884783251111990) (lf 1171471) (lf 1171471)) (node (lf 3959857203) (lf 9298113878533520130106) (lf 3959857203) (lf 3959857203)) (node (lf 14430134467) (lf 7674638245168773726220) (lf 14430134467) (lf 14430134467)) (node (lf 7986798647) (lf 122059750096976) (lf 7986798647) (lf 7986798647))) (node (node (lf 118209782161559) (lf 1008922873824018516) (lf 118209782161559) (lf 118209782161559)) (node (lf 31339772813353) (lf 9298194966416557129828) (lf 31339772813353) (lf 31339772813353)) (node (lf 14564368585) (lf 7969669061156398088212) (lf 14564368585) (lf 14564368585)) (lf 17249050849)) (node (node (lf 52229017165839) (lf 15435874334) (lf 52229017165839) (lf 52229017165839)) (node (lf 139650796011694) (lf 1022431474957811738) (lf 139650796011694) (lf 139650796011694)) (node (lf 1859683) (lf 1153043560464629782) (lf 1859683) (lf 1859683)) (lf 3162439))) (node (node (node (lf 1368199) (lf 123154362794014) (lf 1368199) (lf 1368199)) (node (lf 8560118009301034123428) (lf 125356405981236) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724033677) (lf 1022431477776384068) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 103365904662576) (lf 7449927727) (lf 7449927727))) (node (node (lf 5435957261) (lf 1026922978548154426) (lf 5435957261) (lf 5435957261)) (node (lf 33538930286629) (lf 125358553464916) (lf 33538930286629) (lf 33538930286629)) (node (lf 117112149942421) (lf 5903633721598635327502) (lf 117112149942421) (lf 117112149942421)) (lf 16577798329)) (node (node (lf 5972959257) (lf 1135024762768031830) (lf 5972959257) (lf 5972959257)) (node (lf 94905178124558541550665754) (lf 1022399588314824718) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1126021967331803290) (lf 118757188632596) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3162383)) (node (node (lf 10625756950164884619280) (lf 1026940568519524382) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125907840311491) (lf 16845635616) (lf 125907840311491) (lf 125907840311491)) (node (lf 1062977070778040484) (lf 8191210137324945391642) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3424599))) (node (node (node (lf 1646725) (lf 125353251864620) (lf 1646725) (lf 1646725)) (node (lf 90673421238059478307651620) (lf 8043618185729653817398) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 14966939791) (lf 140752723771472) (lf 14966939791) (lf 14966939791)) (node (lf 140753059315888) (lf 7969849227131725791292) (lf 140753059315888) (lf 140753059315888))) (node (node (lf 1543675923) (lf 14630838362) (lf 1543675923) (lf 1543675923)) (node (lf 103915996881045) (lf 126458870415456) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110882003) (lf 6493974567954688507918) (lf 122610110882003) (lf 122610110882003)) (lf 2089211)) (node (node (lf 10404368998033136959498) (lf 1135030260460388448) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9224227824150619963546) (lf 1022407285298987028) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 140202833862875) (lf 7231844335302459260950) (lf 140202833862875) (lf 140202833862875)) (lf 3178785)) (node (node (lf 88253503491431971867082756) (lf 14227767340) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 12027736550504451858438) (lf 140752723410980) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 15638257893) (lf 103364830920736) (lf 15638257893) (lf 15638257893)) (lf 3490145)))) (node (node (node (node (lf 1597573) (lf 3252619) (lf 1597573) (lf 1597573)) (node (lf 127005875298467) (lf 9297978763947629002798) (lf 127005875298467) (lf 127005875298467)) (node (lf 14027399367) (lf 140752723509296) (lf 14027399367) (lf 14027399367)) (node (lf 909355) (lf 1153018272636338212) (lf 909355) (lf 909355))) (node (node (lf 13624369291) (lf 1026919680147488820) (lf 13624369291) (lf 13624369291)) (node (lf 792729753094504590) (lf 9372080996614564446262) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 14027432081) (lf 5903651734897633214476) (lf 14027432081) (lf 14027432081)) (node (lf 1126035161941164210) (lf 127556100358206) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 14295408787) (lf 963882479503720524) (lf 14295408787) (lf 14295408787)) (node (lf 101717107859607) (lf 9298167937122211463254) (lf 101717107859607) (lf 101717107859607)) (node (lf 1777753) (lf 104463134605326) (lf 1777753) (lf 1777753)) (lf 115457101795695841518534718)) (node (node (lf 103364831690900) (lf 12214255646) (lf 103364831690900) (lf 103364831690900)) (node (lf 34638307647519) (lf 1022435872735952918) (lf 34638307647519) (lf 34638307647519)) (node (lf 141302345490641) (lf 7674701301061115166742) (lf 141302345490641) (lf 141302345490641)) (lf 3277113))) (node (node (node (lf 565253) (lf 3506559) (lf 565253) (lf 565253)) (node (lf 7046832169) (lf 100067638165556) (lf 7046832169) (lf 7046832169)) (node (lf 1663171) (lf 140752723607612) (lf 1663171) (lf 1663171)) (node (lf 7315693645) (lf 17181212708) (lf 7315693645) (lf 7315693645))) (node (node (lf 9961448981879765196806) (lf 1144014369836744758) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 12550840499) (lf 9372080998813587701818) (lf 12550840499) (lf 12550840499)) (node (lf 8043744303020015894674) (lf 7010609501709550452748) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 17181638744) (lf 2023639) (lf 2023639))) (node (node (lf 7896026202252887867526) (lf 1035944471588290644) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1405154423445192728) (lf 1022407284762116108) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 8265118743802991411352) (lf 7010483405318030360596) (lf 8265118743802991411352) (lf 8265118743802991411352)) (lf 3383707)) (node (node (lf 52228882915351) (lf 981896874993221662) (lf 52228882915351) (lf 52228882915351)) (node (lf 13624713411) (lf 1022407286104293408) (lf 13624713411) (lf 13624713411)) (node (lf 1892579) (lf 7674566195271317061658) (lf 1892579) (lf 1892579)) (lf 3375437))) (node (node (node (lf 204817) (lf 138547391594526) (lf 204817) (lf 204817)) (node (lf 3959808043) (lf 9371864822732938641460) (lf 3959808043) (lf 3959808043)) (node (lf 8707800064226900869260) (lf 140752723673156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906709681) (lf 122057602613296) (lf 15906709681) (lf 15906709681))) (node (node (lf 9731956877) (lf 13690830853) (lf 9731956877) (lf 9731956877)) (node (lf 33538661720085) (lf 119861129461846) (lf 33538661720085) (lf 33538661720085)) (node (lf 972894631594852500) (lf 7674521152677973508110) (lf 972894631594852500) (lf 972894631594852500)) (lf 17248755897)) (node (node (lf 12416393367) (lf 1008926172224684122) (lf 12416393367) (lf 12416393367)) (node (lf 105016045559987) (lf 1022408384407977998) (lf 105016045559987) (lf 105016045559987)) (node (lf 53332690034775) (lf 6936669408524805292054) (lf 53332690034775) (lf 53332690034775)) (lf 3227925)) (node (node (lf 15100813457) (lf 1135030259721961502) (lf 15100813457) (lf 15100813457)) (node (lf 125908377215173) (lf 1022408385884373028) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273252903) (lf 122056126218266) (lf 57731273252903) (lf 57731273252903)) (lf 3227993))) (node (node (node (lf 1384601) (lf 810743599364210734) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 117659958689846) (lf 1433647) (lf 1433647)) (node (lf 122059750981774) (lf 15235530846) (lf 122059750981774) (lf 122059750981774)) (node (lf 958515) (lf 107764756545596) (lf 958515) (lf 958515))) (node (node (lf 10403094675) (lf 15301640197) (lf 10403094675) (lf 10403094675)) (node (lf 846776247694688404) (lf 138553766936676) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 135804653084887) (lf 7674566188674247294990) (lf 135804653084887) (lf 135804653084887)) (lf 68727329366077)) (node (node (lf 14698111115) (lf 1144039658604183652) (lf 14698111115) (lf 14698111115)) (node (lf 33539064504365) (lf 1022425976996937748) (lf 33539064504365) (lf 33539064504365)) (node (lf 14967070935) (lf 8560009908611962896406) (lf 14967070935) (lf 14967070935)) (lf 3309861)) (node (node (lf 810740302977712260) (lf 15301640236) (lf 810740302977712260) (lf 810740302977712260)) (node (lf 14430036163) (lf 1022421580158320678) (lf 14430036163) (lf 14430036163)) (node (lf 15638257865) (lf 7969849211738563002400) (lf 15638257865) (lf 15638257865)) (lf 3457381)))) (node (node (node (node (lf 1597575) (lf 3375485) (lf 1597575) (lf 1597575)) (node (lf 8486322021408760414342) (lf 117659421818926) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14564270277) (lf 1022435875017654328) (lf 14564270277) (lf 14564270277)) (node (lf 109412288176133264657432618) (lf 7010609514903689986084) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 9887652990688889487364) (lf 1144013270325116980) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11215841098488869093392) (lf 119859250413626) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839167571) (lf 7010483400919983849484) (lf 5839167571) (lf 5839167571)) (node (lf 7852564565) (lf 7674737355146901635140) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230218758660702340) (lf 1035940073407561804) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 135802505322647) (lf 9372081014206750490710) (lf 135802505322647) (lf 135802505322647)) (node (lf 12691792317210438467608) (lf 107761669537806) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 1153061709118619838)) (node (node (lf 18144022454295) (lf 1026922976333217822) (lf 18144022454295) (lf 18144022454295)) (node (lf 105015911309487) (lf 140752723296278) (lf 105015911309487) (lf 105015911309487)) (node (lf 123709622460577) (lf 1153025968278323222) (lf 123709622460577) (lf 123709622460577)) (lf 3440955))) (node (node (node (lf 1613957) (lf 245765) (lf 1613957) (lf 1613957)) (node (lf 12416524455) (lf 102266661453876) (lf 12416524455) (lf 12416524455)) (node (lf 14698504331) (lf 15235268670) (lf 14698504331) (lf 14698504331)) (node (lf 7315497005) (lf 8191210143922015158310) (lf 7315497005) (lf 7315497005))) (node (node (lf 783705509597364358) (lf 12483354682) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12282388643) (lf 123158993305676) (lf 12282388643) (lf 12282388643)) (node (lf 64327135043605) (lf 107761535320076) (lf 64327135043605) (lf 64327135043605)) (lf 17114783927)) (node (node (lf 1677910037) (lf 1144030862645379156) (lf 1677910037) (lf 1677910037)) (node (lf 12416639145) (lf 1022420478901846028) (lf 12416639145) (lf 12416639145)) (node (lf 12765696389844702937114) (lf 90169885884436) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3260681)) (node (node (lf 34636696838159) (lf 1026937269984591902) (lf 34636696838159) (lf 34636696838159)) (node (lf 8338874188302428700867) (lf 1022420480244023328) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 8191093043734633545754) (lf 57731139018789) (lf 57731139018789)) (lf 3244369))) (node (node (node (lf 79791760605869320014184452) (lf 95666437472300) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 12550758563) (lf 9371909858729212428340) (lf 12550758563) (lf 12550758563)) (node (lf 14027415751) (lf 1022439174492110918) (lf 14027415751) (lf 14027415751)) (node (lf 17248886993) (lf 8191210153817619808312) (lf 17248886993) (lf 17248886993))) (node (node (lf 10805715085) (lf 14228168788) (lf 10805715085) (lf 10805715085)) (node (lf 103916265447603) (lf 138552827412566) (lf 103916265447603) (lf 103916265447603)) (node (lf 52232775721043) (lf 1153003977508569102) (lf 52232775721043) (lf 52232775721043)) (lf 140753998905528)) (node (node (lf 14563877013) (lf 1035947769988956250) (lf 14563877013) (lf 14563877013)) (node (lf 103916399648923) (lf 1022431474152505358) (lf 103916399648923) (lf 103916399648923)) (node (lf 53332690001951) (lf 84672461881366) (lf 53332690001951) (lf 53332690001951)) (lf 3162391)) (node (node (lf 11476967587) (lf 11677319212) (lf 11476967587) (lf 11476967587)) (node (lf 8412670170696942895236) (lf 1022421580024102948) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1108013067185963206) (lf 8191093047033168429088) (lf 1108013067185963206) (lf 1108013067185963206)) (lf 3391835))) (node (node (node (lf 1138699) (lf 954858787440328750) (lf 1138699) (lf 1138699)) (node (lf 34637770711055) (lf 126456051843126) (lf 34637770711055) (lf 34637770711055)) (node (lf 12396644407632368042000) (lf 2097403) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 679987) (lf 127555966140476) (lf 679987) (lf 679987))) (node (node (lf 12013723795) (lf 15436128358) (lf 12013723795) (lf 12013723795)) (node (lf 34638441930775) (lf 139654889193596) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804250415255) (lf 1153009475066789902) (lf 135804250415255) (lf 135804250415255)) (lf 1711436586065690684)) (node (node (lf 10805797013) (lf 1144052852273938439) (lf 10805797013) (lf 10805797013)) (node (lf 12685107381) (lf 1044959918052671508) (lf 12685107381) (lf 12685107381)) (node (lf 1144037465621479638) (lf 7305658333195195957270) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 3440941)) (node (node (lf 1026919682362613892) (lf 1008918473160097836) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 1646665) (lf 1022435873809694758) (lf 1646665) (lf 1646665)) (node (lf 15638241449) (lf 1153025968949411872) (lf 15638241449) (lf 15638241449)) (lf 3178857))))) (node (node (node (node (node (lf 548871) (lf 3457387) (lf 548871) (lf 548871)) (node (lf 88859811120682653817520134) (lf 1008926169741606956) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5436416069) (lf 1022420481317765168) (lf 5436416069) (lf 5436416069)) (node (lf 909421) (lf 127554087092256) (lf 909421) (lf 909421))) (node (node (lf 10403029131) (lf 12080021509) (lf 10403029131) (lf 10403029131)) (node (lf 105015240155303) (lf 8486466144289054965814) (lf 105015240155303) (lf 105015240155303)) (node (lf 1712333) (lf 7674485122781442850828) (lf 1712333) (lf 1712333)) (node (lf 2023603) (lf 114361960628286) (lf 2023603) (lf 2023603))) (node (node (lf 1220629) (lf 16912539772) (lf 1220629) (lf 1220629)) (node (lf 93696104730989123407855638) (lf 8265105231896812109908) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 135804653068439) (lf 8191147080333092323342) (lf 135804653068439) (lf 135804653068439)) (lf 140754468946108)) (node (node (lf 12684845197) (lf 139646432804894) (lf 12684845197) (lf 12684845197)) (node (lf 1564735) (lf 1022408384944848918) (lf 1564735) (lf 1564735)) (node (lf 53332287299617) (lf 7010591492808599076886) (lf 53332287299617) (lf 53332287299617)) (lf 3244337))) (node (node (node (lf 1597587) (lf 3506557) (lf 1597587) (lf 1597587)) (node (lf 3288670247) (lf 138550143057966) (lf 3288670247) (lf 3288670247)) (node (lf 8560262142083443769540) (lf 1022424880169648188) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1859787) (lf 107763145932836) (lf 1859787) (lf 1859787))) (node (node (lf 13758472331) (lf 918834388467810358) (lf 13758472331) (lf 13758472331)) (node (lf 97318457376912) (lf 139650460008506) (lf 97318457376912) (lf 97318457376912)) (node (lf 14295916739) (lf 90169349013516) (lf 14295916739) (lf 14295916739)) (node (lf 8523800663) (lf 122059079008326) (lf 8523800663) (lf 8523800663))) (node (node (lf 84022336846697872777953286) (lf 963886877416013908) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 9076653869361651826838) (lf 9372081016405773746266) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14564384969) (lf 5682272796012252938260) (lf 14564384969) (lf 14564384969)) (lf 17249067233)) (node (node (lf 34636831121431) (lf 14630469662) (lf 34636831121431) (lf 34636831121431)) (node (lf 1144019321196298414) (lf 1022420479841370138) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1153045214564909216) (lf 122055857782806) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3547567))) (node (node (node (lf 581639) (lf 117656804573214) (lf 581639) (lf 581639)) (node (lf 12416589993) (lf 117659824472116) (lf 12416589993) (lf 12416589993)) (node (lf 12249124496039062568972) (lf 140752723623998) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 15906676941) (lf 101166881374256) (lf 15906676941) (lf 15906676941))) (node (node (lf 5435957263) (lf 963872583764852794) (lf 5435957263) (lf 5435957263)) (node (lf 1482805) (lf 117661971955796) (lf 1482805) (lf 1482805)) (node (lf 12544308436063486509076) (lf 7010429358823966933006) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 17249001689)) (node (node (lf 3825410069) (lf 1026938371710943318) (lf 3825410069) (lf 3825410069)) (node (lf 1531963) (lf 1044959917515800588) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 107762072190996) (lf 122610245001371) (lf 122610245001371)) (lf 3244301)) (node (node (lf 1318945) (lf 1026938369496236062) (lf 1318945) (lf 1318945)) (node (lf 97926090784102505085681668) (lf 1022431475360464928) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 7231979445490303877146) (lf 128108474179749) (lf 128108474179749)) (lf 3490133))) (node (node (node (lf 1187973) (lf 360455) (lf 1187973) (lf 1187973)) (node (lf 33538393350157) (lf 9372080995515052818484) (lf 33538393350157) (lf 33538393350157)) (node (lf 14966988943) (lf 16846028880) (lf 14966988943) (lf 14966988943)) (node (lf 140753327947952) (lf 17181376568) (lf 140753327947952) (lf 140753327947952))) (node (node (lf 14027202705) (lf 14362402902) (lf 14027202705) (lf 14027202705)) (node (lf 103916265447589) (lf 138553095848026) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232641372183) (lf 8191048001141289992206) (lf 52232641372183) (lf 52232641372183)) (lf 1007707)) (node (node (lf 1269787) (lf 1026943867054456839) (lf 1269787) (lf 1269787)) (node (lf 102816351084699) (lf 140752723230734) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364418591) (lf 6789122477532624715798) (lf 69825364418591) (lf 69825364418591)) (lf 3277083)) (node (node (lf 8338730055520019054755) (lf 1008906378532012076) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12027664485213765386246) (lf 15235055652) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 57731273498665) (lf 101165807632416) (lf 57731273498665) (lf 57731273498665)) (lf 3318163)))) (node (node (node (node (lf 1138821) (lf 3391859) (lf 1138821) (lf 1138821)) (node (lf 127005875314855) (lf 98967723868206) (lf 127005875314855) (lf 127005875314855)) (node (lf 7047094345) (lf 1022435874480783408) (lf 7047094345) (lf 7047094345)) (node (lf 909411) (lf 7010555471708161441828) (lf 909411) (lf 909411))) (node (node (lf 11476787339) (lf 963869285229969460) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904783) (lf 9298167919530025418806) (lf 105015105904783) (lf 105015105904783)) (node (lf 1712273) (lf 5903633720499123699724) (lf 1712273) (lf 1712273)) (node (lf 1859795) (lf 8191327250706466537534) (lf 1859795) (lf 1859795))) (node (node (lf 83418980840614172431630340) (lf 17046757502) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015777091751) (lf 9371972926716181774420) (lf 105015777091751) (lf 105015777091751)) (node (lf 9076770979996205891734) (lf 103363622961166) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 14093884496544902529086)) (node (node (lf 12684796045) (lf 981883680853491742) (lf 12684796045) (lf 12684796045)) (node (lf 34638576082975) (lf 1022425977131155478) (lf 34638576082975) (lf 34638576082975)) (node (lf 123710025179345) (lf 103364159832086) (lf 123710025179345) (lf 123710025179345)) (lf 3408183))) (node (node (node (lf 106501) (lf 3408255) (lf 106501) (lf 106501)) (node (lf 3825541157) (lf 9298122879135705120814) (lf 3825541157) (lf 3825541157)) (node (lf 13758980291) (lf 15235252284) (lf 13758980291) (lf 13758980291)) (node (lf 1663147) (lf 118758262374436) (lf 1663147) (lf 1663147))) (node (node (lf 81604190059559036492267526) (lf 1008906381015384118) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 3557187603) (lf 9298122885732774887482) (lf 3557187603) (lf 3557187603)) (node (lf 14430134419) (lf 96766418878476) (lf 14430134419) (lf 14430134419)) (node (lf 7986667575) (lf 127557308317776) (lf 7986667575) (lf 7986667575))) (node (node (lf 118209782145171) (lf 1026937272199315540) (lf 118209782145171) (lf 118209782145171)) (node (lf 31339772813337) (lf 9372081021903331885156) (lf 31339772813337) (lf 31339772813337)) (node (lf 14564368537) (lf 8191029990041315360788) (lf 14564368537) (lf 14564368537)) (lf 2105569)) (node (node (lf 52231030448159) (lf 16912449566) (lf 52231030448159) (lf 52231030448159)) (node (lf 1597507) (lf 15234973722) (lf 1597507) (lf 1597507)) (node (lf 827491) (lf 6936696432321592819738) (lf 827491) (lf 827491)) (lf 3227975))) (node (node (node (lf 1630343) (lf 125353251864606) (lf 1630343) (lf 1630343)) (node (lf 1400875) (lf 126455917625396) (lf 1400875) (lf 1400875)) (node (lf 130305886822541) (lf 1022435875822960708) (lf 130305886822541) (lf 130305886822541)) (node (lf 8523735087) (lf 1153024870511509552) (lf 8523735087) (lf 8523735087))) (node (node (lf 3288604689) (lf 1135009369605242938) (lf 3288604689) (lf 3288604689)) (node (lf 33538930286613) (lf 126458065109076) (lf 33538930286613) (lf 33538930286613)) (node (lf 119311307415701) (lf 6789077437138304417806) (lf 119311307415701) (lf 119311307415701)) (lf 16577667257)) (node (node (lf 5973155865) (lf 1135024762902249558) (lf 5973155865) (lf 5973155865)) (node (lf 94905178124558541550600218) (lf 1022401787338113038) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1126020317460381850) (lf 122055723565076) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3211535)) (node (node (lf 10625756950164884619280) (lf 1135026961187029022) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 125908377182403) (lf 1022439171941974048) (lf 125908377182403) (lf 125908377182403)) (node (lf 1044961022799544484) (lf 1153025968546758682) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3490135))) (node (node (node (lf 1253521) (lf 126452763508780) (lf 1253521) (lf 1253521)) (node (lf 90673421238059478307651596) (lf 8412553067204515938358) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14966907023) (lf 15235481688) (lf 14966907023) (lf 14966907023)) (node (lf 974965) (lf 104466221613116) (lf 974965) (lf 974965))) (node (node (lf 1812111379) (lf 15033171973) (lf 1812111379) (lf 1812111379)) (node (lf 846777897163571364) (lf 138553498501216) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 119311441748167) (lf 6789122473134578204686) (lf 119311441748167) (lf 119311441748167)) (lf 2056411)) (node (node (lf 12550627475) (lf 1144037459110920197) (lf 12550627475) (lf 12550627475)) (node (lf 9224218816401005428890) (lf 1022418280415428628) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 15101321431) (lf 7674566193072293806102) (lf 15101321431) (lf 15101321431)) (lf 3211553)) (node (node (lf 99517145063587) (lf 14362001452) (lf 99517145063587) (lf 99517145063587)) (node (lf 118210990497987) (lf 1022413883576811558) (lf 118210990497987) (lf 118210990497987)) (node (lf 15638257893) (lf 8191201133424225517600) (lf 15638257893) (lf 15638257893)) (lf 3514795)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 127005875364007) (lf 102266258800686) (lf 127005875364007) (lf 127005875364007)) (node (lf 14564270279) (lf 1022420481854636088) (lf 14564270279) (lf 14564270279)) (node (lf 811083) (lf 6936804524210208047140) (lf 811083) (lf 811083))) (node (node (lf 7453250302387237781643) (lf 1035926879268028468) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 855780697969082510) (lf 112162668904506) (lf 855780697969082510) (lf 855780697969082510)) (node (lf 15101206729) (lf 7010456379322219577356) (lf 15101206729) (lf 15101206729)) (node (lf 8389566565) (lf 17181425726) (lf 8389566565) (lf 8389566565))) (node (node (lf 12147957909) (lf 981896878013235276) (lf 12147957909) (lf 12147957909)) (node (lf 135802102669463) (lf 8486529212276024311894) (lf 135802102669463) (lf 135802102669463)) (node (lf 53332287348821) (lf 8191210130727875624974) (lf 53332287348821) (lf 53332287348821)) (lf 141304358756543)) (node (node (lf 103364831690892) (lf 12482723870) (lf 103364831690892) (lf 103364831690892)) (node (lf 69823216672815) (lf 15234940950) (lf 69823216672815) (lf 69823216672815)) (node (lf 123710025113761) (lf 104463671476246) (lf 123710025113761) (lf 123710025113761)) (lf 3309881))) (node (node (node (lf 1155205) (lf 3539327) (lf 1155205) (lf 1155205)) (node (lf 7046897705) (lf 7822239241346715402292) (lf 7046897705) (lf 7046897705)) (node (lf 1794251) (lf 1022431477373730878) (lf 1794251) (lf 1794251)) (node (lf 7315693613) (lf 6789194543922755797030) (lf 7315693613) (lf 7315693613))) (node (node (lf 96216999387275) (lf 1144014369970962486) (lf 96216999387275) (lf 96216999387275)) (node (lf 12148170915) (lf 116561923440716) (lf 12148170915) (lf 12148170915)) (node (lf 1744981) (lf 103363488743436) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 127558247841886) (lf 2023607) (lf 2023607))) (node (node (lf 963870386017198214) (lf 1135023663256404052) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1405154423310975000) (lf 1022408384273760268) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 1794139) (lf 87970862596116) (lf 1794139) (lf 1794139)) (lf 3178761)) (node (node (lf 34636696870927) (lf 1008918473160097822) (lf 34636696870927) (lf 34636696870927)) (node (lf 14161584323) (lf 1022408385615937568) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 87971265249306) (lf 1859779) (lf 1859779)) (lf 3457357))) (node (node (node (lf 335889) (lf 138547525812254) (lf 335889) (lf 335889)) (node (lf 11745452195) (lf 8412670159695316156468) (lf 11745452195) (lf 11745452195)) (node (lf 1062963875027697804) (lf 1022431477910601798) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 17248919761) (lf 17181311024) (lf 17248919761) (lf 17248919761))) (node (node (lf 10805715087) (lf 13691297868) (lf 10805715087) (lf 10805715087)) (node (lf 93091568025198314593337380) (lf 123159664394326) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117112082825364) (lf 82472901722126) (lf 117112082825364) (lf 117112082825364)) (lf 15638143161)) (node (node (lf 14563877015) (lf 1008926172358901850) (lf 14563877015) (lf 14563877015)) (node (lf 105016045559979) (lf 1022413881966198798) (lf 105016045559979) (lf 105016045559979)) (node (lf 69825498701915) (lf 7010456384819777716246) (lf 69825498701915) (lf 69825498701915)) (lf 3277077)) (node (node (lf 123156108083344) (lf 1035953265466703902) (lf 123156108083344) (lf 123156108083344)) (node (lf 125908377247941) (lf 1022413883442593828) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563847118798918) (lf 127553684439066) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277145))) (node (node (node (lf 1646745) (lf 837765197128482862) (lf 1646745) (lf 1646745)) (node (lf 34637904994343) (lf 119858981978166) (lf 34637904994343) (lf 34637904994343)) (node (lf 122059750949006) (lf 16846143582) (lf 122059750949006) (lf 122059750949006)) (node (lf 974931) (lf 114361826410556) (lf 974931) (lf 974931))) (node (node (lf 12013707411) (lf 15301910628) (lf 12013707411) (lf 12013707411)) (node (lf 846777897163456660) (lf 139653278580836) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 122610110881943) (lf 87970459942926) (lf 122610110881943) (lf 122610110881943)) (lf 1711436586065756268)) (node (node (lf 14698373275) (lf 1144039658738401380) (lf 14698373275) (lf 14698373275)) (node (lf 68723570860085) (lf 1022431474555158548) (lf 68723570860085) (lf 68723570860085)) (node (lf 140202699612375) (lf 1153009475603660822) (lf 140202699612375) (lf 140202699612375)) (lf 3162407)) (node (node (lf 1026913085091496068) (lf 15435874348) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503777987) (lf 1022424878693253158) (lf 15503777987) (lf 15503777987)) (node (lf 15638257833) (lf 104464342564896) (lf 15638257833) (lf 15638257833)) (lf 3506533)))) (node (node (node (node (lf 1204363) (lf 3391869) (lf 1204363) (lf 1204363)) (node (lf 8486322024707362447494) (lf 119858445107246) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 15638012101) (lf 15235219512) (lf 15638012101) (lf 15638012101)) (node (lf 1941731) (lf 103365099356196) (lf 1941731) (lf 1941731))) (node (node (lf 9887797105876965343236) (lf 1144013269854748679) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1369121227842846736) (lf 123157785346106) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 6107603027) (lf 7674566187574735667212) (lf 6107603027) (lf 6107603027)) (node (lf 7852564533) (lf 8560181070686570725444) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 1035940073541779532) (lf 1237015) (lf 1237015)) (node (lf 7010591510958326464662) (lf 8412724223781565628506) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12691792317210304249880) (lf 108861181181966) (lf 12691792317210304249880) (lf 12691792317210304249880)) (lf 1148555360443547838)) (node (node (lf 18144022454287) (lf 1135009369000722462) (lf 18144022454287) (lf 18144022454287)) (node (lf 140200551866551) (lf 1022405086678351898) (lf 140200551866551) (lf 140200551866551)) (node (lf 141302345441441) (lf 7969876227838769135638) (lf 141302345441441) (lf 141302345441441)) (lf 3473723))) (node (node (node (lf 1105927) (lf 1089566) (lf 1105927) (lf 1105927)) (node (lf 15637749927) (lf 8412553066105004310580) (lf 15637749927) (lf 15637749927)) (node (lf 1679437) (lf 16845881406) (lf 1679437) (lf 1679437)) (node (lf 1941733) (lf 1153025969352065062) (lf 1941733) (lf 1941733))) (node (node (lf 1187857) (lf 918836587491065914) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 125358016593996) (lf 12282388627) (lf 12282388627)) (node (lf 12544308436063486623812) (lf 122055186694156) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 16577781975)) (node (node (lf 2214797335) (lf 981902375437156438) (lf 2214797335) (lf 2214797335)) (node (lf 12416639129) (lf 1022425976460066828) (lf 12416639129) (lf 12416639129)) (node (lf 12765696388194831515674) (lf 101165002326036) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3293449)) (node (node (lf 52228882882575) (lf 1035944469373550622) (lf 52228882882575) (lf 52228882882575)) (node (lf 1613893) (lf 1022421579755667488) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 8191183115727181119514) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3260753))) (node (node (node (lf 1187975) (lf 98964972404780) (lf 1187975) (lf 1187975)) (node (lf 12550758539) (lf 9371927873127721943092) (lf 12550758539) (lf 12550758539)) (node (lf 14966989003) (lf 1044959921408114758) (lf 14966989003) (lf 14966989003)) (node (lf 17248886961) (lf 107764488110136) (lf 17248886961) (lf 17248886961))) (node (node (lf 11879456909) (lf 14227767303) (lf 11879456909) (lf 11879456909)) (node (lf 101716973740197) (lf 139652339056726) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232775721031) (lf 5903651735997144842254) (lf 52232775721031) (lf 52232775721031)) (lf 135255501242552)) (node (node (lf 12416458905) (lf 1035947770123173978) (lf 12416458905) (lf 12416458905)) (node (lf 103916399583387) (lf 1022435872199081998) (lf 103916399583387) (lf 103916399583387)) (node (lf 69825498701855) (lf 8191048005539336503318) (lf 69825498701855) (lf 69825498701855)) (lf 3211543)) (node (node (lf 12013838499) (lf 12080021548) (lf 12013838499) (lf 12013838499)) (node (lf 8412670172895966150788) (lf 1022424878559035428) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1108013067185963174) (lf 7010555469509138186272) (lf 1108013067185963174) (lf 1108013067185963174)) (lf 3440987))) (node (node (node (lf 1006739467) (lf 1026916381478387758) (lf 1006739467) (lf 1006739467)) (node (lf 91277957943850287122169894) (lf 138550679928886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1513254010118275088) (lf 1044959923018727518) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 111830139851395718072385586) (lf 17181409340) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14161207443) (lf 15436144742) (lf 14161207443) (lf 14161207443)) (node (lf 31339772698647) (lf 8412670172889455689804) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609976631495) (lf 8191093037137563779086) (lf 122609976631495) (lf 122609976631495)) (lf 14020088513050675347516)) (node (node (lf 10805797005) (lf 1144052852877934716) (lf 10805797005) (lf 10805797005)) (node (lf 139100906021045) (lf 140752723279892) (lf 139100906021045) (lf 139100906021045)) (node (lf 1843297) (lf 91269531746326) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 1368103) (lf 1144030862041055276) (lf 1368103) (lf 1368103)) (node (lf 4899528773) (lf 15235072038) (lf 4899528773) (lf 4899528773)) (node (lf 15638241481) (lf 107762877497376) (lf 15638241481) (lf 15638241481)) (lf 3228009))))) (node (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 88859811120685952419553286) (lf 1144034160575987756) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5973286981) (lf 1022424879364341808) (lf 5973286981) (lf 5973286981)) (node (lf 893027) (lf 17181179936) (lf 893027) (lf 893027))) (node (node (lf 11476770955) (lf 12080685108) (lf 11476770955) (lf 11476770955)) (node (lf 97318524477583) (lf 9298122883533751631926) (lf 97318524477583) (lf 97318524477583)) (node (lf 14027432081) (lf 7231790286609372577804) (lf 14027432081) (lf 14027432081)) (node (lf 2056419) (lf 8191291221909447508030) (lf 2056419) (lf 2056419))) (node (node (lf 46732801122323) (lf 17046683653) (lf 46732801122323) (lf 46732801122323)) (node (lf 105015777091763) (lf 8265123246295321624660) (lf 105015777091763) (lf 105015777091763)) (node (lf 9076798002144061571270) (lf 7010591488410552565774) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 139105000063164)) (node (node (lf 10805747853) (lf 11677319198) (lf 10805747853) (lf 10805747853)) (node (lf 34638576148527) (lf 1022418280549646358) (lf 34638576148527) (lf 34638576148527)) (node (lf 1585320401457315920) (lf 101165136543766) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3309873))) (node (node (node (lf 1597603) (lf 3539325) (lf 1597603) (lf 1597603)) (node (lf 3825541159) (lf 139649654702126) (lf 3825541159) (lf 3825541159)) (node (lf 1663051) (lf 1022425979681292348) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 1153029267752779812) (lf 1859755) (lf 1859755))) (node (node (lf 13758505101) (lf 918834388602028086) (lf 13758505101) (lf 13758505101)) (node (lf 1466419) (lf 7896161328929044070458) (lf 1466419) (lf 1466419)) (node (lf 14295916691) (lf 1153011673955860492) (lf 14295916691) (lf 14295916691)) (node (lf 8523800631) (lf 17181491270) (lf 8523800631) (lf 8523800631))) (node (node (lf 84023517438318590189256710) (lf 963886877550231636) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 9076653868811560468630) (lf 9371972933313251541088) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14564384921) (lf 5903633724897170210836) (lf 14564384921) (lf 14564384921)) (lf 2105597)) (node (node (lf 52229017165847) (lf 15033171998) (lf 52229017165847) (lf 52229017165847)) (node (lf 139650796044470) (lf 1022421579353014298) (lf 139650796044470) (lf 139650796044470)) (node (lf 1153045214564843680) (lf 127553416003606) (lf 1153045214564843680) (lf 1153045214564843680)) (lf 3227973))) (node (node (node (lf 1171591) (lf 119855827861534) (lf 1171591) (lf 1171591)) (node (lf 15637815465) (lf 119858847760436) (lf 15637815465) (lf 15637815465)) (node (lf 114912724082885) (lf 140754334236734) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 8560118009296671146032) (lf 16980484301) (lf 16980484301))) (node (node (lf 2214731789) (lf 981886982274367546) (lf 2214731789) (lf 2214731789)) (node (lf 33538661834789) (lf 119860995244116) (lf 33538661834789) (lf 33538661834789)) (node (lf 119311307530437) (lf 8191020979543525720078) (lf 119311307530437) (lf 119311307530437)) (lf 17249001657)) (node (node (lf 5972893717) (lf 1026938371845161046) (lf 5972893717) (lf 5972893717)) (node (lf 33539064487979) (lf 140752723214348) (lf 33539064487979) (lf 33539064487979)) (node (lf 1126021967331868874) (lf 108861583835156) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3260685)) (node (node (lf 53328528793617) (lf 1135024762163740702) (lf 53328528793617) (lf 53328528793617)) (node (lf 117111478853827) (lf 1022435873407041568) (lf 117111478853827) (lf 117111478853827)) (node (lf 130307497435301) (lf 7674701303260138422298) (lf 130307497435301) (lf 130307497435301)) (lf 3359063))) (node (node (node (lf 1253509) (lf 116557158711340) (lf 1253509) (lf 1253509)) (node (lf 33538124849165) (lf 102266795671606) (lf 33538124849165) (lf 33538124849165)) (node (lf 14966939847) (lf 1022439175163199568) (lf 14966939847) (lf 14966939847)) (node (lf 129757943038128) (lf 7231979464182001549372) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 7674638256168252850316) (lf 14630469637) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 103916265447573) (lf 139652607492186) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511432038939215151174) (lf 1153006176531857422) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1007675)) (node (node (lf 50031738740763) (lf 1026943869403299936) (lf 50031738740763) (lf 50031738740763)) (node (lf 9224227824150620029098) (lf 1022401787740766228) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 123710025195735) (lf 6936696430122569564182) (lf 123710025195735) (lf 123710025195735)) (lf 3408159)) (node (node (lf 1351717) (lf 12482723884) (lf 1351717) (lf 1351717)) (node (lf 12027736542807803314182) (lf 1022439172210409508) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 1621353597059530792) (lf 8191183119025716002848) (lf 1621353597059530792) (lf 1621353597059530792)) (lf 3375457)))) (node (node (node (node (lf 1204357) (lf 3424627) (lf 1204357) (lf 1204357)) (node (lf 100617059360931) (lf 7896017207143898185774) (lf 100617059360931) (lf 100617059360931)) (node (lf 7047159881) (lf 15235153968) (lf 7047159881) (lf 7047159881)) (node (lf 1007727) (lf 96768029491236) (lf 1007727) (lf 1007727))) (node (node (lf 13624270987) (lf 981883683739484212) (lf 13624270987) (lf 13624270987)) (node (lf 105015105872015) (lf 9371954895824997842998) (lf 105015105872015) (lf 105015105872015)) (node (lf 14027432137) (lf 7010438364923710062604) (lf 14027432137) (lf 14027432137)) (node (lf 1859763) (lf 1153040264614051902) (lf 1859763) (lf 1859763))) (node (node (lf 10182981059645284720644) (lf 954875280248963148) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 105015777091735) (lf 9298140915524447191126) (lf 105015777091735) (lf 105015777091735)) (node (lf 9076798002144061472918) (lf 8191201123528620867598) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 14093884496544902398014)) (node (node (lf 846764701211852940) (lf 1144013269854748702) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 69823216705583) (lf 1022431474689376278) (lf 69823216705583) (lf 69823216705583)) (node (lf 141302345490649) (lf 8191201127926667378710) (lf 141302345490649) (lf 141302345490649)) (lf 3424567))) (node (node (node (lf 172037) (lf 3441023) (lf 172037) (lf 172037)) (node (lf 7046766629) (lf 9298194936729743179822) (lf 7046766629) (lf 7046766629)) (node (lf 14698520779) (lf 1022439173821022268) (lf 14698520779) (lf 14698520779)) (node (lf 1126029664382959786) (lf 122056797306916) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 9961376916589078724614) (lf 1035927978779656246) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 3959873587) (lf 9298140900131284402234) (lf 3959873587) (lf 3959873587)) (node (lf 14698569923) (lf 1153018271025725452) (lf 14698569923) (lf 14698569923)) (node (lf 2089207) (lf 17181573200) (lf 2089207) (lf 2089207))) (node (node (lf 819738705199775878) (lf 1026937269984591879) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 11511025036863824265240) (lf 1022395190134030348) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272265) (lf 1153003977911222292) (lf 15101272265) (lf 15101272265)) (lf 3416479)) (node (node (lf 17044242358287) (lf 17046683678) (lf 17044242358287) (lf 17044242358287)) (node (lf 4765294659) (lf 1022439171539320858) (lf 4765294659) (lf 4765294659)) (node (lf 843875) (lf 7010483408616565243930) (lf 843875) (lf 843875)) (lf 3260743))) (node (node (node (lf 139269) (lf 125353386082334) (lf 139269) (lf 139269)) (node (lf 3154485291) (lf 138550545711156) (lf 3154485291) (lf 3154485291)) (node (lf 1062963875027697860) (lf 15235317828) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 17248919785) (lf 107763951239216) (lf 17248919785) (lf 17248919785))) (node (node (lf 5436088337) (lf 1135009369739460666) (lf 5436088337) (lf 5436088337)) (node (lf 64325524332597) (lf 138552693194836) (lf 64325524332597) (lf 64325524332597)) (node (lf 118761551708356) (lf 6936651389728249266190) (lf 118761551708356) (lf 118761551708356)) (lf 17248887001)) (node (node (lf 10268893333) (lf 1144031961552699399) (lf 10268893333) (lf 10268893333)) (node (lf 94905178115550791936065562) (lf 1022405085873045518) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 9224371956382669815962) (lf 17181081620) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178773)) (node (node (lf 1297089471455625232) (lf 1144034160575987742) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 117111747322053) (lf 1044959918857977888) (lf 117111747322053) (lf 117111747322053)) (node (lf 1062975421309026468) (lf 107762474844186) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3178841))) (node (node (node (lf 1384593) (lf 139646903238700) (lf 1384593) (lf 1384593)) (node (lf 90673421238057828838834188) (lf 112162400469046) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 122059750981830) (lf 1044959922616074328) (lf 122059750981830) (lf 122059750981830)) (node (lf 958563) (lf 8191210156016643063868) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 15033475168) (lf 1812127763) (lf 1812127763)) (node (lf 846777897163571348) (lf 139653010145376) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 119311441748119) (lf 6936696425724523053070) (lf 119311441748119) (lf 119311441748119)) (lf 2056379)) (node (node (lf 14698111123) (lf 1144037459715145824) (lf 14698111123) (lf 14698111123)) (node (lf 9224227823600260169882) (lf 1022420479438716948) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 140202833862871) (lf 87970996813846) (lf 140202833862871) (lf 140202833862871)) (lf 3244321)) (node (node (lf 125906229436579) (lf 14630469676) (lf 125906229436579) (lf 125906229436579)) (node (lf 14430052551) (lf 1022418281623388198) (lf 14430052551) (lf 14430052551)) (node (lf 1908967) (lf 7231979448788838760480) (lf 1908967) (lf 1908967)) (lf 3375461)))) (node (node (node (node (lf 1204359) (lf 3187075) (lf 1204359) (lf 1204359)) (node (lf 6715398561535624495238) (lf 112161863598126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15638012103) (lf 1022424879901212728) (lf 15638012103) (lf 15638012103)) (node (lf 811051) (lf 101166076067876) (lf 811051) (lf 811051))) (node (node (lf 1155085) (lf 1035926879402246196) (lf 1155085) (lf 1155085)) (node (lf 855780147877691534) (lf 116560715481146) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 15101206673) (lf 84671790792716) (lf 15101206673) (lf 15101206673)) (node (lf 8389566549) (lf 8560289153779092930622) (lf 8389566549) (lf 8389566549))) (node (node (lf 14295441557) (lf 1008918475777507404) (lf 14295441557) (lf 14295441557)) (node (lf 105015642841239) (lf 9298185951520720978006) (lf 105015642841239) (lf 105015642841239)) (node (lf 103971162662587912732344344) (lf 8560145012202737745934) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (lf 140204310257855)) (node (node (lf 103364428988556) (lf 963872580610506782) (lf 103364428988556) (lf 103364428988556)) (node (lf 69823216672799) (lf 1022439171270885398) (lf 69823216672799) (lf 69823216672799)) (node (lf 141302345490593) (lf 8191210135125922136086) (lf 141302345490593) (lf 141302345490593)) (lf 3359035))) (node (node (node (lf 1220741) (lf 95666437472263) (lf 1220741) (lf 1220741)) (node (lf 11342766245) (lf 7896026217641687826484) (lf 11342766245) (lf 11342766245)) (node (lf 1663115) (lf 1130517868430622782) (lf 1663115) (lf 1663115)) (node (lf 8389501005) (lf 8560081975002093977638) (lf 8389501005) (lf 8389501005))) (node (node (lf 11745239183) (lf 12482723845) (lf 11745239183) (lf 11745239183)) (node (lf 12148170899) (lf 117661435084876) (lf 12148170899) (lf 12148170899)) (node (lf 46734814781461) (lf 1153024868095590412) (lf 46734814781461) (lf 46734814781461)) (node (lf 17114783975) (lf 17181687902) (lf 17114783975) (lf 17114783975))) (node (node (lf 963870385950048390) (lf 1135023663390621780) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 101717107974297) (lf 1022413881831981068) (lf 101717107974297) (lf 101717107974297)) (node (lf 12765696389844703002698) (lf 8191075026037589147668) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3211529)) (node (node (lf 52228882915343) (lf 1144026463994478622) (lf 52228882915343) (lf 52228882915343)) (node (lf 14161600707) (lf 1022413883174158368) (lf 14161600707) (lf 14161600707)) (node (lf 1859747) (lf 8191075029336124031002) (lf 1859747) (lf 1859747)) (lf 3490125))) (node (node (node (lf 598033) (lf 139646903238686) (lf 598033) (lf 598033)) (node (lf 12550791339) (lf 9371900851529957670964) (lf 12550791339) (lf 12550791339)) (node (lf 1062962225558880396) (lf 1022435875957178438) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 17248919729) (lf 103366441533496) (lf 17248919729) (lf 17248919729))) (node (node (lf 11879456911) (lf 13690830855) (lf 11879456911) (lf 11879456911)) (node (lf 93091568025196665124454420) (lf 125358687682646) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 118761551593620) (lf 8191029986742780477454) (lf 118761551593620) (lf 118761551593620)) (lf 140753999036632)) (node (node (lf 10805780629) (lf 1026940570734198874) (lf 10805780629) (lf 10805780629)) (node (lf 105016045559963) (lf 1022420479036063758) (lf 105016045559963) (lf 105016045559963)) (node (lf 53332690034719) (lf 7231817313704694988822) (lf 53332690034719) (lf 53332690034719)) (lf 3293461)) (node (node (lf 2617548835) (lf 1144039658134208542) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 1022418281489170468) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 108203214782563847118798886) (lf 17181130778) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3342681))) (node (node (node (lf 1646761) (lf 11678031918) (lf 1646761) (lf 1646761)) (node (lf 26941189316623) (lf 123157516910646) (lf 26941189316623) (lf 26941189316623)) (node (lf 122059348295822) (lf 15571116136) (lf 122059348295822) (lf 122059348295822)) (node (lf 974899) (lf 118759872987196) (lf 974899) (lf 974899))) (node (node (lf 14161191059) (lf 15301640199) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 138553901154406) (lf 1499191) (lf 1499191)) (node (lf 135804250415303) (lf 8191075022739054264334) (lf 135804250415303) (lf 135804250415303)) (lf 14020088513050675347516)) (node (node (lf 120409073868947) (lf 1144040758250029158) (lf 120409073868947) (lf 120409073868947)) (node (lf 68723570860077) (lf 1022435872601735188) (lf 68723570860077) (lf 68723570860077)) (node (lf 17114587355) (lf 90170020102166) (lf 17114587355) (lf 17114587355)) (lf 3227943)) (node (node (lf 8412526037914533249156) (lf 16912449580) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15503909063) (lf 1022425978204897318) (lf 15503909063) (lf 15503909063)) (node (lf 1908965) (lf 8191210140623480274976) (lf 1908965) (lf 1908965)) (lf 3424615)))) (node (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 8486322024707295297670) (lf 123156980039726) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14564335817) (lf 1022439173552586808) (lf 14564335817) (lf 14564335817)) (node (lf 2056429) (lf 8191201135623248773156) (lf 2056429) (lf 2056429))) (node (node (lf 9887797121270128132100) (lf 1144013270459334708) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1369121227708629008) (lf 125356808634426) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 6107619411) (lf 87970325725196) (lf 6107619411) (lf 6107619411)) (node (lf 7852433461) (lf 1153030369411907652) (lf 7852433461) (lf 7852433461))) (node (node (lf 30238650343447) (lf 1135019265344110668) (lf 30238650343447) (lf 30238650343447)) (node (lf 9076653869361651925158) (lf 9298167939321234718810) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709622509781) (lf 122055320911886) (lf 123709622509781) (lf 123709622509781)) (lf 17249067261)) (node (node (lf 34636831121435) (lf 13690830878) (lf 34636831121435) (lf 34636831121435)) (node (lf 140200551866543) (lf 1022407285701640218) (lf 140200551866543) (lf 140200551866543)) (node (lf 141302345375905) (lf 107762206408726) (lf 141302345375905) (lf 141302345375905)) (lf 3506491))) (node (node (node (lf 122887) (lf 1105950) (lf 122887) (lf 122887)) (node (lf 11879653541) (lf 9371783757939645825076) (lf 11879653541) (lf 11879653541)) (node (lf 42336231399437) (lf 1022439173955239998) (lf 42336231399437) (lf 42336231399437)) (node (lf 2072813) (lf 107763280150566) (lf 2072813) (lf 2072813))) (node (node (lf 1140973581) (lf 918836587625283642) (lf 1140973581) (lf 1140973581)) (node (lf 12550824099) (lf 126457528238156) (lf 12550824099) (lf 12550824099)) (node (lf 12544182333624451366932) (lf 17181016076) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 16577781943)) (node (node (lf 3825410071) (lf 981902375571374166) (lf 3825410071) (lf 3825410071)) (node (lf 12416622761) (lf 1022431474018287628) (lf 12416622761) (lf 12416622761)) (node (lf 104576584825607806998102042) (lf 103364025614356) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3326217)) (node (node (lf 52231030431767) (lf 1135023662652096542) (lf 52231030431767) (lf 52231030431767)) (node (lf 55530505183301) (lf 1130507970812559392) (lf 55530505183301) (lf 55530505183301)) (node (lf 107598678076773038304280612) (lf 7010609509406131847194) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3375445))) (node (node (node (lf 1253511) (lf 102263507337260) (lf 1253511) (lf 1253511)) (node (lf 837765199679471754) (lf 9371954894725486215220) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14027415695) (lf 140752723689542) (lf 14027415695) (lf 14027415695)) (node (lf 15638077617) (lf 114361557975096) (lf 15638077617) (lf 15638077617))) (node (node (lf 14026940557) (lf 14228185172) (lf 14026940557) (lf 14026940557)) (node (lf 101716973740181) (lf 123159932829786) (lf 101716973740181) (lf 101716973740181)) (node (lf 65427317923927) (lf 6936669404126758780942) (lf 65427317923927) (lf 65427317923927)) (lf 140753059381432)) (node (node (lf 14563942553) (lf 1135026961791287386) (lf 14563942553) (lf 14563942553)) (node (lf 105015911276715) (lf 15234875406) (lf 105015911276715) (lf 105015911276715)) (node (lf 69825364451415) (lf 1153006177068728342) (lf 69825364451415) (lf 69825364451415)) (lf 3227927)) (node (node (lf 11476983971) (lf 918833285130780716) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172896167501956) (lf 1022425978070679588) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 1108012517094375590) (lf 7674638256163890004000) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3473755))) (node (node (node (lf 1812045835) (lf 819754097153851444) (lf 1812045835) (lf 1812045835)) (node (lf 97318524510375) (lf 139650191573046) (lf 97318524510375) (lf 97318524510375)) (node (lf 1513262256791027728) (lf 140752723886174) (lf 1513262256791027728) (lf 1513262256791027728)) (node (lf 2056439) (lf 107764890763326) (lf 2056439) (lf 2056439))) (node (node (lf 12013756563) (lf 16912449541) (lf 12013756563) (lf 12013756563)) (node (lf 30239992635415) (lf 8486466156383682871372) (lf 30239992635415) (lf 30239992635415)) (node (lf 122609976631447) (lf 1153012773601722382) (lf 122609976631447) (lf 122609976631447)) (lf 1711436585663037500)) (node (node (lf 12684894363) (lf 360478) (lf 12684894363) (lf 12684894363)) (node (lf 16980091067) (lf 1022401787874983958) (lf 16980091067) (lf 16980091067)) (node (lf 53332690018385) (lf 1153012774138593302) (lf 53332690018385) (lf 53332690018385)) (lf 3457327)) (node (node (lf 56628540203047) (lf 981902372551442476) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416071) (lf 1022439172344627238) (lf 5436416071) (lf 5436416071)) (node (lf 15638241449) (lf 114359947362336) (lf 15638241449) (lf 15638241449)) (lf 3309929))))) (node (node (node (node (node (lf 548875) (lf 3482023) (lf 548875) (lf 548875)) (node (lf 100617059377319) (lf 1144037459110920236) (lf 100617059377319) (lf 100617059377319)) (node (lf 7047028805) (lf 1022425978875985968) (lf 7047028805) (lf 7047028805)) (node (lf 893003) (lf 1153043561135718432) (lf 893003) (lf 893003))) (node (node (lf 13624254603) (lf 12080701492) (lf 13624254603) (lf 13624254603)) (node (lf 105015240155279) (lf 8265123229802647207990) (lf 105015240155279) (lf 105015240155279)) (node (lf 1712329) (lf 81373255860236) (lf 1712329) (lf 1712329)) (node (lf 2056403) (lf 1153035866567475262) (lf 2056403) (lf 2056403))) (node (node (lf 10182836929063844724740) (lf 17046741118) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 101717107957927) (lf 9298140914424935563348) (lf 101717107957927) (lf 101717107957927)) (node (lf 8191327264458147414166) (lf 8191183109130111352846) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 2089087)) (node (node (lf 12684894357) (lf 837768490630152222) (lf 12684894357) (lf 12684894357)) (node (lf 34638576148511) (lf 1022420479572934678) (lf 34638576148511) (lf 34638576148511)) (node (lf 1585320401457315872) (lf 8191183113528157863958) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3424565))) (node (node (node (lf 7158066364012550996100) (lf 3359103) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7046766631) (lf 9298113871936450363438) (lf 7046766631) (lf 7046766631)) (node (lf 6107537483) (lf 1022431477239513148) (lf 6107537483) (lf 6107537483)) (node (lf 2056395) (lf 108862657576996) (lf 2056395) (lf 2056395))) (node (node (lf 918813498284261508) (lf 963870384741597238) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3691421747) (lf 8265096210403906191418) (lf 3691421747) (lf 3691421747)) (node (lf 14698602707) (lf 7010555458514021908492) (lf 14698602707) (lf 14698602707)) (node (lf 7986798679) (lf 118761215164496) (lf 7986798679) (lf 7986798679))) (node (node (lf 118207768879251) (lf 981901276059746388) (lf 118207768879251) (lf 118207768879251)) (node (lf 1515577) (lf 9372081019704308629600) (lf 1515577) (lf 1515577)) (node (lf 15101272277) (lf 7010438369321756573716) (lf 15101272277) (lf 15101272277)) (lf 17249050849)) (node (node (lf 34636831121423) (lf 15301640222) (lf 34636831121423) (lf 34636831121423)) (node (lf 139650796044462) (lf 1022425977399590938) (lf 139650796044462) (lf 139650796044462)) (node (lf 1153045214162190496) (lf 17181098006) (lf 1153045214162190496) (lf 1153045214162190496)) (lf 3342661))) (node (node (node (lf 1237127) (lf 123154228576286) (lf 1237127) (lf 1237127)) (node (lf 15637881001) (lf 123157382692916) (lf 15637881001) (lf 15637881001)) (node (lf 114912724082829) (lf 1022425980218163268) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 7010609521500759752752) (lf 8523735143) (lf 8523735143))) (node (node (lf 3288473613) (lf 1008908580038639674) (lf 3288473613) (lf 3288473613)) (node (lf 29140480991253) (lf 123159530176596) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307530389) (lf 5682272792713718054926) (lf 119311307530389) (lf 119311307530389)) (lf 16577798361)) (node (node (lf 3825475609) (lf 1035945570965700694) (lf 3825475609) (lf 3825475609)) (node (lf 94905178124558541550665770) (lf 1022398488803180558) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1126021967331868826) (lf 114359142055956) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3293453)) (node (node (lf 1297054836638023696) (lf 1144031961552699422) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 117111747289283) (lf 15235022880) (lf 117111747289283) (lf 117111747289283)) (node (lf 1062977070778040516) (lf 104463939911706) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3408215))) (node (node (node (lf 1384581) (lf 117656670355500) (lf 1384581) (lf 1384581)) (node (lf 90671650296583557193433100) (lf 7822257256844736544822) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13624729743) (lf 1044959922079203408) (lf 13624729743) (lf 13624729743)) (node (lf 140753327751344) (lf 7674701321951836094524) (lf 140753327751344) (lf 140753327751344))) (node (node (lf 1204243) (lf 14630821978) (lf 1204243) (lf 1204243)) (node (lf 101716973625493) (lf 125359358771296) (lf 101716973625493) (lf 101716973625493)) (node (lf 103367511432038939215151126) (lf 6051252710184853962766) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 2072827)) (node (node (lf 10404224882845061103626) (lf 1035951068658057312) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 9224227824150620029082) (lf 1022405086275698708) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15101321435) (lf 7010483406417541988374) (lf 15101321435) (lf 15101321435)) (lf 3522847)) (node (node (lf 55528894341157) (lf 13690830892) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217821732469624815622) (lf 1044959919126413348) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1621353596925313064) (lf 7010609512704666730528) (lf 1621353596925313064) (lf 1621353596925313064)) (lf 3408225)))) (node (node (node (node (lf 1335429) (lf 3506547) (lf 1335429) (lf 1335429)) (node (lf 127005338427555) (lf 100067235512366) (lf 127005338427555) (lf 127005338427555)) (node (lf 13490512069) (lf 1044959919931719728) (lf 13490512069) (lf 13490512069)) (node (lf 909387) (lf 8560081973902582349860) (lf 909387) (lf 909387))) (node (node (lf 11476885643) (lf 1026919680013271092) (lf 11476885643) (lf 11476885643)) (node (lf 855780697969082534) (lf 9371972910223507357750) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 15101206733) (lf 82472767504396) (lf 15101206733) (lf 15101206733)) (node (lf 1728691) (lf 122058542137406) (lf 1728691) (lf 1728691))) (node (node (lf 12147925139) (lf 963882479369502796) (lf 12147925139) (lf 12147925139)) (node (lf 135802505339063) (lf 9371927891819419615318) (lf 135802505339063) (lf 135802505339063)) (node (lf 9076798001593970114710) (lf 7674701296663068655630) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 14093884496544365527102)) (node (node (lf 87971266199692) (lf 837769590141796382) (lf 87971266199692) (lf 87971266199692)) (node (lf 69823216705567) (lf 972859989528608790) (lf 69823216705567) (lf 69823216705567)) (node (lf 123710025179297) (lf 7231979443291280621590) (lf 123710025179297) (lf 123710025179297)) (lf 3227961))) (node (node (node (lf 303109) (lf 3473791) (lf 303109) (lf 303109)) (node (lf 3825606697) (lf 9372080992216517935150) (lf 3825606697) (lf 3825606697)) (node (lf 13758980235) (lf 1044959920737026108) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 127554355527716) (lf 8389501029) (lf 8389501029))) (node (node (lf 9961448974183116652550) (lf 1135007170581987382) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12282405043) (lf 8412724206189379584058) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 101164465455116) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 122060286967896) (lf 2023655) (lf 2023655))) (node (node (lf 963853893275631750) (lf 1035944471454072916) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 11511025036863824265240) (lf 1022405085738827788) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 15101272217) (lf 8191048004439824875540) (lf 15101272217) (lf 15101272217)) (lf 3514795)) (node (node (lf 34636696870935) (lf 963882476215304222) (lf 34636696870935) (lf 34636696870935)) (node (lf 13356277955) (lf 1044959918455324698) (lf 13356277955) (lf 13356277955)) (node (lf 1876195) (lf 7231844337501482516506) (lf 1876195) (lf 1876195)) (lf 3293511))) (node (node (node (lf 335877) (lf 126452763508766) (lf 335877) (lf 335877)) (node (lf 3959791659) (lf 139650057355316) (lf 3959791659) (lf 3959791659)) (node (lf 936861435992506508) (lf 1044959921273897028) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906709713) (lf 114361021104176) (lf 15906709713) (lf 15906709713))) (node (node (lf 5436219409) (lf 1144016568994218042) (lf 5436219409) (lf 5436219409)) (node (lf 31339638464533) (lf 139652204838996) (lf 31339638464533) (lf 31339638464533)) (node (lf 118761551708308) (lf 7010438366023221690382) (lf 118761551708308) (lf 118761551708308)) (lf 17248886969)) (node (node (lf 10805780631) (lf 1144031962157006934) (lf 10805780631) (lf 10805780631)) (node (lf 94905178124557991190806554) (lf 1022407284896333838) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 1826911) (lf 5903651740395191353366) (lf 1826911) (lf 1826911)) (lf 3195157)) (node (node (lf 15100813465) (lf 1026943867054456862) (lf 15100813465) (lf 15100813465)) (node (lf 125907840344261) (lf 140752723378208) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892455) (lf 114359544709146) (lf 1892455) (lf 1892455)) (lf 3211609))) (node (node (node (lf 1646737) (lf 139647037456428) (lf 1646737) (lf 1646737)) (node (lf 90673421238059478307602444) (lf 116560447045686) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114362766901390) (lf 140752723837016) (lf 114362766901390) (lf 114362766901390)) (node (lf 958547) (lf 8560145037491505184828) (lf 958547) (lf 958547))) (node (node (lf 10134659219) (lf 15033491552) (lf 10134659219) (lf 10134659219)) (node (lf 828761849185206420) (lf 126459138850916) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 122610110881991) (lf 7010483402019495477262) (lf 122610110881991) (lf 122610110881991)) (lf 2072701)) (node (node (lf 12550627467) (lf 1135032459483644004) (lf 12550627467) (lf 12550627467)) (node (lf 1548349) (lf 1022424877485293588) (lf 1548349) (lf 1548349)) (node (lf 17114603743) (lf 8191075027137100775446) (lf 17114603743) (lf 17114603743)) (lf 3277089)) (node (node (lf 125906229469349) (lf 15033172012) (lf 125906229469349) (lf 125906229469349)) (node (lf 15503794375) (lf 1022420480646676518) (lf 15503794375) (lf 15503794375)) (node (lf 15638257833) (lf 7674701306558673305632) (lf 15638257833) (lf 15638257833)) (lf 3424613)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 8486285992611741450374) (lf 116559910174766) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14027399365) (lf 1022431476971077688) (lf 14027399365) (lf 14027399365)) (node (lf 614443) (lf 8560118002699601379364) (lf 614443) (lf 614443))) (node (node (lf 42334217707533) (lf 1144013269854748677) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450033) (lf 117660227125306) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 6493974566855176880140) (lf 1728595) (lf 1728595)) (node (lf 8389566517) (lf 1153043563148984382) (lf 8389566517) (lf 8389566517))) (node (node (lf 14295670933) (lf 1026932874287022156) (lf 14295670933) (lf 14295670933)) (node (lf 105015642742935) (lf 9371972927815693402198) (lf 105015642742935) (lf 105015642742935)) (node (lf 12691760790363645214744) (lf 1153025967741452302) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 1153061709118619870)) (node (node (lf 103364831641740) (lf 981886979388424222) (lf 103364831641740) (lf 103364831641740)) (node (lf 69823216607263) (lf 1044959918186889238) (lf 69823216607263) (lf 69823216607263)) (node (lf 141302345441489) (lf 8560145016600784257046) (lf 141302345441489) (lf 141302345441489)) (lf 3391803))) (node (node (node (lf 1351813) (lf 1105925) (lf 1351813) (lf 1351813)) (node (lf 11879653543) (lf 8264961099116549947444) (lf 11879653543) (lf 11879653543)) (node (lf 14698504387) (lf 1130522266477199422) (lf 14698504387) (lf 14698504387)) (node (lf 8389500973) (lf 8560118003799113007142) (lf 8389500973) (lf 8389500973))) (node (node (lf 11745222795) (lf 12483338298) (lf 11745222795) (lf 11745222795)) (node (lf 12550856883) (lf 119860458373196) (lf 12550856883) (lf 12550856883)) (node (lf 48933972254741) (lf 104463000387596) (lf 48933972254741) (lf 48933972254741)) (node (lf 17114783959) (lf 17181769832) (lf 17114783959) (lf 17114783959))) (node (node (lf 1253401) (lf 1144030862511161428) (lf 1253401) (lf 1253401)) (node (lf 12416639157) (lf 1022418279878557708) (lf 12416639157) (lf 12416639157)) (node (lf 12765696389844703002650) (lf 7231862348601457147924) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3227913)) (node (node (lf 52231030431771) (lf 1008922871206674462) (lf 52231030431771) (lf 52231030431771)) (node (lf 14161633475) (lf 1022418281220735008) (lf 14161633475) (lf 14161633475)) (node (lf 1876069) (lf 1153009475872096282) (lf 1876069) (lf 1876069)) (lf 3211601))) (node (node (node (lf 335897) (lf 139647037456414) (lf 335897) (lf 335897)) (node (lf 11745452171) (lf 8486466143189543338036) (lf 11745452171) (lf 11745452171)) (node (lf 1062963875027648652) (lf 15235334214) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906513073) (lf 104465953177656) (lf 15906513073) (lf 15906513073))) (node (node (lf 14026940559) (lf 14227767301) (lf 14026940559) (lf 14026940559)) (node (lf 93091568025198314593222676) (lf 126458199326806) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1761367) (lf 8559964868217642598414) (lf 1761367) (lf 1761367)) (lf 140753999036600)) (node (node (lf 12416393365) (lf 1026940570868416602) (lf 12416393365) (lf 12416393365)) (node (lf 103916399648939) (lf 1022425976594284558) (lf 103916399648939) (lf 103916399648939)) (node (lf 69825498701911) (lf 7674539171474529533974) (lf 69825498701911) (lf 69825498701911)) (lf 3326229)) (node (node (lf 11208532131) (lf 1144052852273938462) (lf 11208532131) (lf 11208532131)) (node (lf 8412634141899923931268) (lf 1022420480512458788) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 128108608413863) (lf 1153043560733065242) (lf 128108608413863) (lf 128108608413863)) (lf 3359067))) (node (node (node (lf 7379454317793767374980) (lf 11678048302) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994319) (lf 125356540198966) (lf 34637904994319) (lf 34637904994319)) (node (lf 1712209) (lf 2097379) (lf 1712209) (lf 1712209)) (node (lf 811091) (lf 122058407919676) (lf 811091) (lf 811091))) (node (node (lf 10403111059) (lf 15435874309) (lf 10403111059) (lf 10403111059)) (node (lf 34638441930791) (lf 139653412798566) (lf 34638441930791) (lf 34638441930791)) (node (lf 119311441649815) (lf 8560009904213916385294) (lf 119311441649815) (lf 119311441649815)) (lf 1711436586065756220)) (node (node (lf 981886983751221386) (lf 1144052852743716988) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 68723570810925) (lf 15234924564) (lf 68723570810925) (lf 68723570810925)) (node (lf 17114587351) (lf 8191093041535610290198) (lf 17114587351) (lf 17114587351)) (lf 3309863)) (node (node (lf 1026919682161262724) (lf 17046683692) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8486466154191170060422) (lf 1022431475763118118) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 15638241481) (lf 8560145022098342395936) (lf 15638241481) (lf 15638241481)) (lf 3457383)))) (node (node (node (node (lf 1597579) (lf 3441021) (lf 1597579) (lf 1597579)) (node (lf 1384489) (lf 125356003328046) (lf 1384489) (lf 1384489)) (node (lf 15638077641) (lf 1044959920468590648) (lf 15638077641) (lf 15638077641)) (node (lf 1941707) (lf 1153024869706203172) (lf 1941707) (lf 1941707))) (node (node (lf 9887797121270329483268) (lf 837769595174993974) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 11879702697) (lf 126456320278586) (lf 11879702697) (lf 11879702697)) (node (lf 14430150867) (lf 7010501415318493364236) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 122058944790596) (lf 2023543) (lf 2023543))) (node (node (lf 47830836387863) (lf 1144026464464650316) (lf 47830836387863) (lf 47830836387863)) (node (lf 9076653869361651925142) (lf 9371954915616207143002) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14564384981) (lf 17181032462) (lf 14564384981) (lf 14564384981)) (lf 2105599)) (node (node (lf 52229017165851) (lf 14227767326) (lf 52229017165851) (lf 52229017165851)) (node (lf 140200551833775) (lf 1022408385213284378) (lf 140200551833775) (lf 140200551833775)) (node (lf 1153045214564909264) (lf 108861718052886) (lf 1153045214564909264) (lf 1153045214564909264)) (lf 3522875))) (node (node (node (lf 188423) (lf 112159246352414) (lf 188423) (lf 188423)) (node (lf 12416524453) (lf 112162266251316) (lf 12416524453) (lf 12416524453)) (node (lf 44535388872717) (lf 1130525565012131902) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941709) (lf 122056931524646) (lf 1941709) (lf 1941709))) (node (node (lf 2214731791) (lf 954865384510095418) (lf 2214731791) (lf 2214731791)) (node (lf 12550824083) (lf 138552156323916) (lf 12550824083) (lf 12550824083)) (node (lf 12544308436063486623764) (lf 5534689832924518449166) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 16577650871)) (node (node (lf 5972893719) (lf 1008923973201428566) (lf 5972893719) (lf 5972893719)) (node (lf 12416622745) (lf 15234859020) (lf 12416622745) (lf 12416622745)) (node (lf 122610245066955) (lf 104463537258516) (lf 122610245066955) (lf 122610245066955)) (lf 3178765)) (node (node (lf 52231030431759) (lf 1144030862041055262) (lf 52231030431759) (lf 52231030431759)) (node (lf 55531042054213) (lf 1022424878290599968) (lf 55531042054213) (lf 55531042054213)) (node (lf 107598678076771388835266596) (lf 103364428267546) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3424597))) (node (node (node (lf 1384583) (lf 360453) (lf 1384583) (lf 1384583)) (node (lf 33538393350181) (lf 9298185932829023305780) (lf 33538393350181) (lf 33538393350181)) (node (lf 14966988999) (lf 1022435876628267088) (lf 14966988999) (lf 14966988999)) (node (lf 17248690353) (lf 122058139484216) (lf 17248690353) (lf 17248690353))) (node (node (lf 11879587985) (lf 14362001413) (lf 11879587985) (lf 11879587985)) (node (lf 103915996995749) (lf 125358956118106) (lf 103915996995749) (lf 103915996995749)) (node (lf 52232775720983) (lf 7010456380421731205134) (lf 52232775720983) (lf 52232775720983)) (lf 1024123)) (node (node (lf 14564139161) (lf 1135026961925505114) (lf 14564139161) (lf 14564139161)) (node (lf 105015911276699) (lf 1022439170734014478) (lf 105015911276699) (lf 105015911276699)) (node (lf 52232909938719) (lf 6125039690877872898070) (lf 52232909938719) (lf 52232909938719)) (lf 3277079)) (node (node (lf 12013854883) (lf 1144013269854748716) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1022431475628900388) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 8191147090228696973344) (lf 1908841) (lf 1908841)) (lf 3490139))) (node (node (node (lf 1812062219) (lf 819754097288069172) (lf 1812062219) (lf 1812062219)) (node (lf 105015240155307) (lf 7896161326730020814902) (lf 105015240155307) (lf 105015240155307)) (node (lf 12396644407632368042000) (lf 140753059471464) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 2023651) (lf 8191246185913173721150) (lf 2023651) (lf 2023651))) (node (node (lf 14161240211) (lf 16912523388) (lf 14161240211) (lf 14161240211)) (node (lf 34638307581975) (lf 9371927886321861476428) (lf 34638307581975) (lf 34638307581975)) (node (lf 135804653068487) (lf 7010555459613533536270) (lf 135804653068487) (lf 135804653068487)) (lf 140754468946156)) (node (node (lf 10403094669) (lf 117653515894814) (lf 10403094669) (lf 10403094669)) (node (lf 16980091061) (lf 1022405086409916438) (lf 16980091061) (lf 16980091061)) (node (lf 53332690018337) (lf 7010555464011580047382) (lf 53332690018337) (lf 53332690018337)) (lf 3178801)) (node (node (lf 88858040197222780681601030) (lf 1135024762163740716) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286983) (lf 1044959919260631078) (lf 5973286983) (lf 5973286983)) (node (lf 1908937) (lf 118757993938976) (lf 1908937) (lf 1908937)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p29962 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18c03382a2a043257480fc4a109a540762d785f50b8d406e40387f09eef154c7bb4749807a20543a480aca0331ba43768287074d405e4c99015872a29922e9c6470ba51cde408873700b1404e23e8fdb9fb60162808c985071a264a807c7ef1026207a806c283042d402e7f58fe90db140263e68759902a1d62803c52f00ed3fa60ad8fe890172074405867a9fe33fc44f2837313b53fc61ba837714711ce639c8058902f07247f8875c8a37146c08487cf0e9f205c3a7451b880a146a802cfed0e69400e3b681cca00303a40924fff95da2b742ae8ad29e7b054c096478385360cc43c787828e833cf43a043e187c23d2a7fec3f708e93fee24a80769ff33fbc57c478d90261e327fbc48b0ccd3fd634d880d9026203433d47d190221f427f9c8150e913fc6408876c9fdf2a841c48a7a9fdb205c3a04feb82ba3fa606f80769fcf01147f2c04b08dd216e1ba837310b53f8e20e86d49fc3038403b495592ae255403b47398e720424402875288ff016423f8fdb9fb61cda7efc4090292160c28d847f1fbb1f447edc8110f713f6606b80769faf057c03b4fd5849e0dd41a54fd39d8a1a5430386f28e0b1b9c3824fd186963f2429e4fcf864a0c7407b8151025d3f361da83af09993f2e15f82bd1ecd3dd63748f749f931e7c3d187e09f8f1b941c48f8a8dff1b9c37f4fc581be074a3e4c8130f913f0e25085449f83057c1218fbf81c601da7dec7a30f3d1fde40387f69eab1b941c48f549f771b941568387068d3ee61fa85d8904f209c3ca870b8dc21c2c33a83469f6f3c0440c4fb5893a154429a4fb38dca05942aa85389f631f942c44faf903a1f9a7d6c6a10c8e1c227d5c6230d16152a7b1c7e91ec53ea615e84cd1f4f0f1c0134fa5890611ba7d1c42908993e8620d80769f3f10b4250854a9ed71bb475f836b1d820af415f8f6a8edf1dbc7a3cf4700b13afe376862b04b2096c75f478f90221e3a3c9c7e30f253e7624e84e6900718fc3304619900618627cdc4330c593e6635b87169ed31bb434782bd057e3da42a64f958dda3e542a34f978dda05cc2a485470c563e56347836c8e5b1cb440d4f5d8dc6109c31a8f5c9f2709543164f919ece18b27c0c3d308991cc637187e90e623d8a3ebcf810f911cc63eb87090e6219ac40c86f29f1f20a43eb4f638dc614e429b860f1ec51c3e370870e9f1b0fd475d4f8b8d4a1c323f4c6df104e20ac398872d10321f647c5472f8e5e1fa27a4c0591e920cca7c5c5390a6e181c33786f29f1303dc09a4f878a26139a7bbc6371eee1c227c2c4a3094a009a286c2450545141e28686810a0d3e0e32586e10d4a0e4c3854f81902620b27bfc4350862009a7bec6e10de63dee7ab8f798dc21a84323870a8dfb18d434a86fc9eef3d5c37c4f75873a1c627b9c39f0e313dc62d885b5042d3dbe40087088fff186440c88290ffd1f7e39787de9ebf1bb47af4f6d903a1f627b5c4391ed310dc0134f67885e10ac0134eff8e123bfc3ec4f6581220edc07f80268feb1fd44164f638ce61c227b0c5b30b6a009a3d9c8070f653d7e1be87049ebb20ac39687d9104e1cc440c86f30cde14d27adc6e10e153d66321862c9eaf3d3c41347f590261fd27aac2ad068d1c2637087089ea71f5c41487b09ea31f5c7a7c82910311df6403877c9e9b03bc08c4f4b866201647a4c7911e8f201439c4f4585761a4407d831e9e870c341a04f41809208dc14182149e7f1d3c79ec8170ed503d607a80f30d21013e029804f00fa026279dc2b106c93ce609686bf025d3cde157831e9d771af475d4f3589d213c43484f33806a055c03b45d78bae105427f4f3183ae07ca797c3750f2d3cb62d785b307ad3cae0ee825c9e53119479383f708be0ebc2264f27881e104422644ff809213fa792c049047201da791c5430c593c86216862c89ff086401283f689f713fc27d86909e3f012c20a80769e3b0bc41a04f1b82f205f41784f19830a06241784f15846a3c5278bc15b03a53c5602481d704313c4e1418049046e086a3d4c8150f513c4636f8f0f0a720d243eb86710df71cc440c86fa9e1f1b7c3ca879d0e621cbc40c87df0a6e14e433786070df53c3637086a5072a1c42785c41f00ed3c2678486fb10321cc43ca8809068e185433d4f098c0a182433d83470f33203440987989e0f1284770c6eb0ace3b82782c06b0a613c0e24c851309c93c0641487949dff1cb44154ebd9d7a153277ece65196210fc7334ed18b561a6c3198ed09df70ac41784ef98a26161277bc5af0b8d3bd635f86909de7079414b826884d70a5c1354ef18dd610b42a54eef822e0642776c6e70c8a1c12775c4190da93ba60b2834e9dcf04840e04ee58792009a771c6eb094e15c4770c4330a893b7e37584a70ae210cc2a64edd8b5e0f4c2e64edb8d2e18dc1bb86f49dab10b422a4ecd8dc23b6a3cbc6e11daa1cc440c8ecd0f2e1cb44158edb8e1a1c3c33586030de93b361a486711d993b664158ed7903a1e5a76ac6e10f2a209c1a486750e193b4e15483469da3079c2df4ecf878239c2766c34b0c121bd2765c6e10fae1f64398872d103220ac37986030e113b260b282510a6e19e41a74ec78dc2192c126870b10031864415881d10013b16371849b0a693b0e41488269d83152c347836a9d7f152c75ec4ad095e009a75dc5b10426177275cc6b90e35) (ReplayFast.packedGroup 6 0x42d621387faa1670aa41a750b18b7642be25d90ad8f861fca855c6350de542a632183d31ded429e31a909f214b3d4437950a388661512850c6450dfd427e24e909d884e14d284dc56f0e2d42661178f4aa12f08f40fc509589761efc3ed5093804604b2848c0f70259423e2138538a0eb1cec3c2829ca0cf034c03b504d8c6a3df281cc5652053129c2a2500d878216ea802c6ad0e2d40063e484e49ffb0ebc1fb4fe98fbe14d27efc1471e953f562138ec49f530afc7d44fd3805640127e8c6e51fa13b261c58ec89e131b7c7844fcf808a423a7dac0131ff93dde36f8f769f17417c7e74f738dbe3f4a75ec6eb1d79171e2d785c69e9f03347ef4f2980963ca2760c6ed1d813ba63728ee88bab16b42ea4f438d6241d2769c681209920a63759066903b1ba481c48158dd23dca409c6ed205120463728ed2901f00fc80045d38b5a174a404c0492019201e1218fe8900b1b847a747fd8dca3f523fdc6e31f691fbe0a88f428fd71b847c5434b8dca0d2a2ddc5ab0b75041e016810683d300bc0f443c380620f0a04ec02b013902660158098813700ac04d409f8056027a092c03f0249048e01f8122821700b408540ab807a02aa057c03d015d02b601e80ac816300f4058420180820802101c041040507fe02081fe821b00b4086420580820812084c02d02110f9602183e487cf010c1f343e380860f8a1f4c04307d11c36370870c8e7b20a439e47c590521f123a2c8050e891eee40287ba8f5b20143d647ab90221fea3d2c8110f491dd640887748ebb20443ae475190221d423d1c8110f551d9e3d187668f971fac3e547c38fd61f0a3dac7eb0f69186640386188f0f204c3c347bf90261efa3d3c8130fdd1e863d087a68fab1e843ea47e38fc61ff23c2c7e30f091dde3f187768ee31f8c3b84773902a1dca33dc80f0cf51cf6404867a80b31cf402c473b8e76016239ac73500b11cce39980588f3f1e7c3d188330e211f662b0838f02ca0d2433c86e10696185c33a86110e2220ac40e87d90a790d1e3728346869f1b941a743498dca0d221a6c6e506991bce36f86f28df31b7c37c47118dc21c4229cc6e30a7114f6371853c8a6b1b8c29a45378dc614da29dc6e30a7516f62d585bc8b7f16ac2df4f3d808e3cf2824c6e92091416e241906a9f8718fc82d4f998dd23e6279cc0471e713d3601a8f4c9f13011c7c44f3b8dda3cea798c2351e61175e11d85d6842b012410a42178092085a10cc04904310876024821c87ef012c1fb47198dd21c6238bc6e90e2d1c6e374871a9d731ba475c421b8092086a0f9c03703e5152637585488a8f1bac2a3436d8dda0db22a6c6eb0a99151637585448a971bac2a547038dd63f0a373c6e70e05078e2da81e2877316cc1dc45dd8b621772097c047025d04c60238130826b011c09a4133808e04ca05cc0450171029e01980a6823300d408c412d808e04b22e4c5af0b91172e2d785ca8bb716c42ed45d98b6217620f8c03703e107e601b81f883eb00dc0fa41f7806e07da1ebc03907ad0f5601c83d487b700e41ed43d980720f621eec03907b90d96376836486cf1bb41b343698dda0da21b5c6ed06d53b6e36f8eda8b9b16bc2e647018dce1c0283dc6df20f53e7e3758f9ea03b18ec80e4fab8dd63eaa7b8c0491ee13cb601c8f2c994b098c12f8ca4a11f02e4045808d0c59423602c81070e9e1cd2845c3f70b660ed434850898d22040484150878c4a096c12c8691210b12a42558026a1071894841451b828a00c428d50838c46024c7b05081832e064404180a68bab191c2ea507f8cfe1b5281fc5b1042640fa83ec5af0b921b5c11f906c963b17d436a49d193a2156c2a989ca93a32c742b089d0a0f71b8c3708b229f731ac42d885ed1f7141e629586d89c77345c13a8e3aa0c70cec83150779d6638b42dc8e9ea0eb0cec09483208b8f3bac2e35069825241a2839c6b10a3e1b62516c64b0c8e28b27fec01f086a3ff2838c5a7200f14b4803506f82a6054436c506d8daa1b5c0af8340a0d710a423850698a4a141a833c4a10d214196359905f064a0c747e7812920c70ce403b50618d66180419c86d6a0bf011c0248324a0bb36cc6b681ad19e5416e2418666a0b314a436a50538bfe121c33046fb8dbe1bea324c5ad0c921aa482950578c5e4156349905184a23ebe1c6905090373ebc40d505383fa1752828c64b104f1b7c413504f82863d2a821c0350072410a826c4ed0db1412e349862f0deb1b7c37a50458b6240fa3cac8ff0dbe00e480e8c79208a23cc44288610c5e1a4c81888a1208222dc12783750f2a412448386fb1ea9412635687188f2b0ab44308375049e00e480e88f30d2618bc36f83830f29411e3568f74a08b00e480e88f310c2079c01b8e308ef7201c3bd50438a4e1352820c379006a00dc77d46f78dbe1bda769c2511da540fe2f686af0bb509ee81d81fb052e09ea81ec4890ccd40ee2f68662a0730e6c38c4f4f893a157429b48278dea3d3c41350379cde16e473250358aba1c22819c0350066065a3cac3470df71bec3ca4f7b8dbe3dec37a451b896e146a275c4eb0d211fc616086908f131fc440387888ef309a43f788130ef11e663cc867aa06300d401b902f855e0cdc177502d83ce2f5a815c22117fd40a6140828706d9401602c9005013d409e2448660a04b09541cc8294a047)) (q (ReplayFast.packedGroup 6 0x1a0c18d51eb898a1a428f4c42908a5479e00c80768b8317041eb51b781a246da8f2c0fd0d21478e0748108a3c31d543c98332a3bf076c0fa431386260c2434847718ee21d1a8eec0eb0211476e3a78108a3b30bec0ea8202a34f0ebc7fe85eb07b102b603d80ac8ec3041c8d381248ebb01ec05740ad815a47643a5416981da05a4092875d0ec147667f6809a8e173b0c780870aa3af1a3433f8320a3ab3d6c8e9ced9068d474611e81f4a39f045c17682f1239708fc0f951c98d660c728a0c5532281470606f8f169f4300e47d051bb819a404a8dccff1149a27d41b88aa0a36f0204053404d890618fc02691caa03302d41d34fdb894e14224f5c37513d519d680785ba87db19d41a3404d890610a40268471048646f2026c04d0c7e120c36786652032120c31f86cf0cca1c4c0268429237611bc025872b0d8a3f6c8db86ed23920e9c1f682a120c60e928dbc04b048610a4316827f23720ea418284fb21153f6e12190451fb60a0c10a83a303ba1bb43164fdb861e0c2c2ed4f2780fe02b269bc02d006200bc69b45cf86160a341d4404d8d9e120c31f85cf0cca10a402684528f571024633404d885216c48db91cf1e4e11c48e091d3048616bc2da843b01b607cc8e880411e2e01345b08bcd18ce2f9c0618149081211ee0178fda809b010420682270bca1eac3f187b9009a2f0c5ef8b59029200bc05f873a809b11ec028804d23a947465e88bf717fe2d44116840923a13f6e1108fdaa3ab3f6c06180cd1699474e21d8c5f17f231b4113840b16b64746061847b0f721eac2f24f278cfe1a142d8842908d603541438f2701723ff40408450a39f090c21491bd08dd173e241863f0852173c23786cf0cca035414380b90102114a8e6cc5517f2174463651cb8d9e199280cc0d5050e40647e751c98dd640642bc8470a38f0c3409945e78e761f8c2f351c5a10a14228e1c6830d1e14227fec40f1ff93c9e121804b085246ec1f6807702a21424347868b1e4d47062b58f2883d307540f44f2789f646f423845cf8e3e1b3c793833b090618fc3328243009610a48dd85cf07da01dc06d84528b9f120c31f86650486173c21491bd1e5211c28dec28701aa0a8a793c4830c7e199421483a905423c9c8de51bf8d263df28dec3a904fe090c0258f33074a10a4376862d0b6616bc3458fa3099e0f628ddc039006611428dcc06f054546de1858283226946d63529150a36718dc37c51b18dda0ac41b586250d213bd637682b71de9466e15b919aa35f086414851ad893212fa833d067052546ae0a78132a35308442ee51a78e9e1d6a8d2c1ad19dd468e12a915ea34308b47a3519f8d2a43028b1c63122c546763a28752a3370e6412a836ca333109c221519782c60daa8b7c6b322dd465631a86f8a32703dc09751918ce6463e3078534a31b0cdc8b9518b9062208c8c4c70f0e1a180c33586f2a30f0484181481d8d7220728c2c2b70d2145e63f087df1f7a20c48bc51838d760fd42ec518183ce1a6c2de517f872a1faa8bec617069d45ee4158ed71dd145e61c7870f0e1a184433a834ea2ef0e5c8bac64b0e1d45ce15782eca2e31a5437b48158d7220528b7c3370db145b6157833705d545ae0b2834ca2d3079c1695167893614da8b2c39d0e35458e1e085bea2c30de4158911922b9457e1bc8f3aa2bb0de48a1515b8562421c79d5159822e0bb28abc3590d2145562138fb2a2a73dfc31651518de63d5c386514f8c2614d28a6c081004d452e31b86f2a293191c8a2882d1e19451e31a90c28feb053409646498fea19228a2c5ad0d5220328a1c2b106cd45063f4870ca27f185c29c50eb82ca0d3c30b8fb29f77093c1ba8fba8c0b1814379476f8ede071a273d0eb09cd44f609086ab1f0f12647c3513b82423e7289cc1210d563e7289bc153026544d611c821aa26701bc1eb51318c161c22897c117099d44b624f84cea2570f1c2665129822e065a893c2b105d9449634a90ab1ea23f52891c1731ed544860b98ef0a23f126425d511d86aa0e9288dc2b10d2144661b5825507513f6e7ed847aa22f18bc34986f2a22b096412d8f84a227045c26a51018936440287ec6af21f944461fa846ca21f1a44886c3b307a93b2e76585350c0e183c3798f570e11440634a90bd1d9614d441591008faf1f5c273510b8f461ee2884c7e70fca1cb476191078de644163018708a2073b0c29a91018c1e1c2287fc3c10c621a6424c84bb0f821ef480d87c50b7613942ef83df0bb143f62f585d8a1f71f7c29b50f98942133287bcf570de943d60ed81f0a1e71f0c41150ef85520dcc87750f18332139a7d3c11705663e9c26950ef8dea3edc1a450ed878212ec22087b30f8143ae3e5867aa1d307442d350e783323662059c25701660a4a872c8230de5438e0ab8340a1c33db429a47a18d2a42aa02cc3c30f42016286fc413082a1b5286ecfcf08dd171e2fd85c6879f190c1e78ef6a1b7202c41550d98fbe19ea84ac3c12129435e04480b8a1ab03bc09650d382a204b2868c37906d5433e1218340a19b09541b250cb871e1e7c3ec50c985520d22863c73b0f0a0a6a806c6312019425684a8fd4a18b20ac7b68fd4a1873d4437a50c18c6e1bd285fc4a107a6133285ecf6d0e5a3dca85dc01f017142e61e0851309321a6425d50b787a6127c28e84cc9f03120421486431f01) (ReplayFast.packedGroup 6 0x3740cb5369804a07ca9b3c4290c7e18b20bac175004d4d9631a842708813f860a78fe0a6c71c7c38b511b8dda446a9b0c16f02d63d829afc63f0852416c9aec44726b703547e753598d021b629abc63d0dfd4d562f58322a6a7190438253519dce1d9c4198f0ca693053c9a4812f095e15129a7c821203616fa9a6c2b721994d2e2d985af07b14d260a784fd2326152a8f1c13923c54d1e0a8830d02594d167a387d30a314d0e1ea932b076211b29a0cfed264d4cfe31d85c8a67b164c0e9533b8b32074a99cc5db07ed479607f91e4a66f01ec99b4edd8c863b728edc27923b54cde05e809a8e9307243a487688e831d0404d5335882601da981c13b26054cce36580f4a66316540e951db8ba208123e7c6c324091eb624883d68d931b2434843e38ebe1eb41f145178a2e476c3e7532f88360f62996c41507ed048e09181c6a62f4c5c083532b875e103c1ea5329883214c2993c07d0135205e09d8199102e0492992c24700ed4c8e250854aa643057498fc0d303a502b605e80aca63b08e41a0531b8bea18ec3315319a40a04ba98bc74f0ed6071a98ac31506321a42989c71f20914c463b581cca61f03bc097530d861e0c1434848578942151a42ac85710aa01da8f7c04323dd4c2e1588f34a613003400a8076a60f002c0098076a60b0b6c3485303807e06643b7530187620f5a97fc6b10d5e0fda97ec11905ba1a4297dc5db1ff947760a091dc810f0214043862ca5f313cc97852f78b860f5a97ac23525093d0618b8f408e7300b439c52f3875a17441f252f182a6464a977c45d0c594bb62bb8f98a5d70ecc1ed52e98c76409a3b8c4670c59111e140862c84df138409241e981ba111c04380a6813b02743b881e884cf099c304826ea5cf054c279812ea5cb010420085d10e761ddc10144fd89fa03ec09752e381ee3cf2782c06f1e094b8610b801d01714b7e123823f0b914b7624f851f09a14b6e31f84549e17038c78552d981123d8296bc33717414b56023804923ad405e80b8aa314fa0e1c4d65017a02e0e241c78990a5a72a6c968c38914e92dae9628bd518260b445b552cf817e2d62966cb67028a2f12961c2cb0286041a95fd2bf189e100c633502ba58640ac5f34b75829205045ba52cb81a2020405c409980fa02628e8c5af0b6a4742964c0cf01822d62963c2d114a54b169628b6d05922da2962c2cb059e2f5a961c22d044e2f42960c031005e2f6a95fc40b080e312295ec43f1fa54aee95d8734967b03140668b3ca5771d3c08652b985ce2e825a8c041007a2d4295bd2b7181e088c5ff52b78462089c5f552a188264a82804c1252012145295aca4114920f0451f52b39fe602aa3a0c7410391048e3b4875902452e862d785b525292d965d08b9d059e2d925dfc5b9177d4ac609d8124a55f010c01f8b8aa55b19fc345850b08be1422955cbc7255331842c18c6aa54f16bc2da824103e942c631883c12161314662884b718dd4a962a892a3893a14da796d0a11e594a7e94f8bb28fc71f8c39d52a18b6216cc27783f6a53f17445e0529d98de31a42c18bcea537105c1eb5291806a4a4294ccbe716f20b3c60f5297882e0f6260acbd50b7230520e5c73703953f8e33f8fe2a1bf19fc86f5295847e07d2949c141044e47ea948c0f101063d82947c17102da009a946c62105254a2e1d783d8a51310cc23841cb8eda072a943c23904313d360a68f4ca50b075c0f85283857a09641b252818b9a090477b527f81b6038c228527d8d8a1a4293dc0d908a549e606990d6a4ef195c3165275885a15227b4c68f1ed13af6315825904b63af2939c49d0a7949c61e085baa4df08fc0fc526d804207d2926d045207649ac11b924ca4d717b4330526986f61c02933c49f0d214996359831ea4c71a8c24e8ecaa28f451c84f5261a1ee1c2292fc63f091e198292ec14f025d496e34785411d7e0db292cc2a70d561cf292bc15102653da62a684391ed149562538504a06b1a8c81a50038e6e400a8c2c6b30dda4612929cec31f5949467de88331eb5493e219846c8f0308f41514299818e0a6404c8fed0f01493607182a2a4973d6c3088346a4930adc1b25247a0361f722ddc5bb088249163da87f29dd70f7420d8eea8ad315a438b5243848207e2920c41b07b948fe34084a30daa106c1eb523d8e5618ec2fa85c905ce1b7291dc7df10461be291cc6e90d7248de1578690a46b093c1a352338aa63eb2918c3d3203948be0eb82149dcf0e54773522d8d060baa915c15d245303840e95227856a043c17652258c86113422a8ef701ba17f42fd8076a447128489752218d021b6a79bc6b3066e3cda90fcec30e11487608b918ca4371a5c1b986f4a43305cc7cf52178ba23ada90ac1732427129c778515b8dda456a908c6950de5483e9058153025e3cf4276831524114836300879500ed482e07c80fb24131b1c34851c5835a02b2093c0210036049c8e252078262481607d80f90d21115e129820f051d042e25b80e90215113e22b861f089d480e15982b90681480615e825906d508062e88200a3ff007405351fd8ee607fc13880b8a3f70314015803f01d21ce28fcc6210c56114a8fbc15b01a63e828fac64f0c5947ce17381188b83106c31f85c09fc7107c7f151f18d02133a3a4c07f0e9147be2008736a3db0abc8e443238d7a084c2ed431b8646))) (q (q (ReplayFast.packedGroup 6 0xdfc38045e98bd2198aa3fc6eb0c7e510aa37c37528de467aa3ec6b90e314006800882c9def18ec77b547b841a0c72a3cc171087215327d7c375049e18dc7d754778c6e4292a3ac375233d20461b98810a8e73d448b353f585724fd2a38c63d0e3a1bfaa37cfb70ff94eae9ee93aaa8db0b7c348540d83a65032a35c62b0a9551a60b98edea8cf00dc01a82f09bb715d438d48018c8e200267fcddb1afe068467f54658c9643da77fceff1fa94e1e2f493871ded518e0b2856122f214daa30c7df1fa9517e6a68eb1096e3a82a2ec80d1eda453aa2dc4830cc951662ae9100a8833eaca20854aa8af1af42ed545582e6466aa29c17324e920962488f249023209440854518ac24402a27c23705454fee9af8fc28957142428386870d1612ac254804b27f551361be8eeca89715d438b5449891a0f62a23c5731f3151162f48664a88710b47788fab288312b425793fba7f618b2a1fc63f090647a2a1ec2b106f250caa1dcd111b2606846f95439890610a42285437882e0f72a1ac15d03a550ce1ce90cc866b0abc089833505d950c620c83dca7bb00e401b85cca7574eac9ee509589364252a17c63f285b10b4229542b8f7e12eaa14c1570231509e0b9825521a150960b983790325508e09584ab02013bce31d86651de61722a10c6870d164d9aa0fc0cb0462072aa0ec6230d213c2615686951e11506e35882b1210e4342a0cd36d0d214fa624c93e8a82f177ca08541588661522784c4991e113f6e3588fdaa81f177ca07541389ba2032a08c6b3066e1b6aa07c3270db550360198035031d1d060cc8740a1a30ac486851878d56461a2ecc6af0bb1502e34186daa81306b468e4f098d563c222eec04900961772a03c1d7064150160eb8216a8070de4891474180fa03143a0540181d6041a9ffc02d006213029f4c5ad27d14e8e15c93a2a7fb10cc2b38548a7f7095c1298026a15b42b42df53f98d8a48fa922d245233104a619a81130252058233dc4bb0f8619ea9fbc4a70d214fd615d8026a7e7185c1a553f187b2113a9f7c645261d4fb61dd847708994fae8db818ea7d31a9c40653e781e2046230ac6e50fb61f844068fbd0c2a0d3a9f2c41907a94f8e0a29344a7534ea40bb53e182ee03c40cb4eb9873e3ae29efc0a5014602e29eec5cd0b92106c1ea53db890247a29ecc02302ed4f5e8f28176995f397421f8caea7ab187c3324f218c7e3c829e9c07100d60a8a9e8c0db014d4f3e12182a2a71b33b46b281bb1bd5379607b93469b1b33cc6b681bb1c0134366868d8d03523332686c1a5034234326c3cd871bca358c0dd8cea9b0f4e346c381a9199534d66928d35037633029e6c25506d14f2e340854ca78b1a641e093c50a77126c29d53c98d62142286cc2a721b114ee213853aa78f1cf43f653c5a48e16fa17ec49b0d3216ac1e082fc9c7b4d1c09683b182260bb2180c3b107b50bf62138d9d1c7a14ec18082fd21b14f0e20c83d8a78317ac9dfc6af0bb54ef60cb80db21014eee6858de9277306846c54ee58c863bdc77285c8a75707b4013534d87324d32940d28127560f529dbc3b107a9446688c8366a1fb17ac87e93b58b92172c20783af0c860f529d9c15902314376312862b21b94ec60a9812ea12701cc84953af893614ea9d6c3b709613e567ca862b0a914eae9408075083607c42e453a9803e12c275ecebd1ed20db2772c1ed1dc94a062e6928103e1438681a849d0aba438441553a782a204ba9d2c2551e7515b62b68f98a747094c10681e28b7b18bc34985bca743151494785470a9212bc21c80268a8b12b421b8544a73f3b5c1a7539da40207ca9c4c8190c224e2213dc27b20893f462b081650e1e1c34308860f0ce63f429cdcedb1eae45da9ccc17325fb0adc1b550f7a1ee3d6a7fdc4931ff548d61548371246948362ff920c9f531a3c7d448018dc22002048c62701211e9601c87a48a2f051428b409d84420272972c22725c948fe0ab92fc898b131491f51498dc24522843c6ed210d422e025908a9d931b9476452518d4a49421e1c40d0785447e34a911ea6171bb4985481781da205a8edc22723b54d462b19350a38b02f48e24ee78ac63b9a093c065024d47ee09d91faa197158486550958d3242529c7c2ad271d3f860238fe09e4f030c79352f3880e4bca137c13f04dd4e5e0a08108a3ef091c8fb410b827e042a100c2270401469e20d91a6a72b156c8bf537d82a64df2987c37f0e094bde0a6930ea567106c97b51f382ae47ca8f6c33723d946a635e91a88ebb02f43ae51c7847a07ca407c151238d175635085d4901304e440745d38d42174a3bfc23710110a6e060829b25661dfa9c9c72721414e463949356a45f08d4917528b881e4a2a798c0371e6149461c492511ea94e3e1278389068d20062d688011ef102468f2809102ed4e360d081a51a0d4db615a936ca7173d9c7e5816b06d520967de88250ded4d8e3569362a7133c041a35387a65617629c2c6030c1247529c1c6bd0bb94e060bc817f01c93f5e1218fd6a6ff08f40f8537d89f204c29bdc399054513262648690a3ff01d403791ff03e54de601f813f0e6d4dde33293758c3e11c28f3c5210a0d1e96247849523ce0f521e1c23302961cda001c0310f4a1cdc00183c2a6e7035486b53718c5611d2785c2451e154dbe048808f0c594db61598026a6d7) (ReplayFast.packedGroup 6 0x127c77a55898a3e1b52ac3c5550a71561635687210ad1560e2ff860100ed56062408472aafb10cc23a54a3aafa528aabfcfad153d55f67b6872d2af7427433790aa9f4b012c02284291f491ad635a85dcaaf3187c22d8660aaef104c20e846caaeb10cc375866526b611baab9c5ed0bb155c6219870289b7136c6a2556f8902113aab6c57d1bdd55ae2238fceaad31acc41448d991b2237403b47f581de1fd299ac04b2669559e21484492acb0ebc23751f981b6038c8fc467b8d3219ea3c1c22f0f0539c67388d3d096e39d29f9d3f31e21558e1ba824f071a192c413479d8d461e72784c3891e11494e9298818aac31a5c853555f8336344aaaec4a12971556e2ae849d0f3a45f41a7882b0c221c42a95d52b105d104620883f6aab31a8c2b18710a83b19c437a54198dd6188c21c94188a9b1baca0e854caaaf1a8438855558d02150438b53e381924f8aaa9c0a308a91ffe2d5862f0ffe412aaa8c8190df11bee37d834caa9f16fc3d3881f209555363d0900f22c5474e4108f5ba0364602413c8271eb619c48e94f5b9eb619ac413524b8d4a492aaa5c24103e5552615e825906d9551e6848de703423622aa2cf8f1d8614e429b860f0ce61c42930c6a124c11cc63238730aa8712742ae86a31d9555060418026a37f18bc8df53f78dd64fda9c4d385292a4e2437a553f806e00d41774e818b023a02a5ec429297954f631f844ca2d705948b586790a6d1ff61ba87fd1f6e412aa9dc37513ed54e60ec825c8ceb18bc33a9116a9a318fca68552daa5a4032a9bc4330c7e533aa9ac0d5050a513aa99c38d07262992a98c3c10f4243cc88f552f871a2862a96d00f0f41522e325948a84d309b40638268a2073e3c881521f9032192c90f552ba0364032a94c3f108d951ae0b9946b21a1549e7ae917eaa4b0e0c1cb91a3142d548e401943f1f86036c28655219d1e069c68e4a2b94560c8c542551f8ab645daa8ec62f242146b628991ac9eab0dd47aa51a98d760fd488891a902563dfa1f6c70f0e1a18441f6551ba22e207c3df88210f66126c1e0912526ca15f425d551982420f046ce46158d561852a8bc07303a54f7e241842920b611b49ef928b2981544e24c9512aa2b126c1e084c0a06f40dc70c55138a2612eaa88c427093618c41e086e10b5653e47ea90950fba1f6c80d87b30c321efc80684430882191c260822d081603240a287e2a48b0f049229162aa1f0f0474f52e38d4a4b8aa2cc6a328b1139e24c85130dca0ab409086ab09cd14f60b1853caa1b0dbc1b5550b8abe427aa39d47324215426806900f0de94c5e0758141262d541e3528f549d933e3c7808ec8aa0b18fca615503934e0e3c54e55019eae45c2a7fd3d31f8953f62fa8668a9f71ab47e047e38fc61792a7ccfd5248e458aa7bc1a71a3d53d623694f388260fdaa78c6b10db5429631a86730cd6429484e53d79eba462c38687df0ce652927e0c63b0bea4c6c58e85c70cc23f0436b5141a6de4f5a872c7e91ec6450438787df0cd6180c87254ef822a1352992c41f2649348669081a11b5153b631e87250dfd53ae3958b1ca9d3177c8c054e783c20b02a72c253292d538e2a99100a9c30a9c34e880aa9bf1c3c85e882aa9bb127c28f8508a9b715e4236427d846e077413e8214a66714a49998118a9b304cc09686b12409535e20c8039008a03547eb54d589ea11caa69d00d07824912a68c429299f120c22641fd83fa2bdaa66c17327f9524e76d837703ce524c40f54cb86f2045c89348038906200a2dec5bd201e445a135c09504d553260748738a98f18f438254c593ee079c5274ed9871e3b62a61c6ed1f253c863758f20a4c7154c931412780ba049aa22c63b2889458e34c9162a98318fca1c500d8d3240328c0c633230147de02291f6a96b0df40b994b51d8152fe0a08738a97b120c2364fbb8c6e3eeaa5dc63d261d52e62ba90a2a96f0a0ca2753dd86fe1b9a3fdcf6d0ff5190632093dca9471f9c2c2416980fe05a23b0c0e90ec11aee35d94a2a96b187c38254b38866152aa58c3af07ad45f676b8f6d22f905a60d68168a95f154c8a85009827e40228bed17d0a794b8e15686e50aa6126c97154ad884e3b1a862d0c50e2152ae8db93d1086a11c2a54c3bb09a5529e7b685389fa315ac2cf4ed98fb23b647e848338ac62c3228ec49f0a3a44ba3cecfbd10661e743ef849d0aba1c44307853ca94b154c84e54a387ea143aa50c5670b493d561568389270a1bd47aa9494a93f187c331549d81e24eca33dc5ab078219ea0b0c11302c15266051842f08a53d9e3218f672932009aa4dc14d026152661e4844ca75718ec9d554978dd63e6aa4ad38521ed3d5640c86111e023d52a3ac2ad069d512e00a9474a79715d421993cb28953eee1ba86fb1f7518562af8614a9271e1c16954918c7e00e40199438a8eb017408c545d87e20ee2928c24f24a1453e40f8819101a3e3c8a745e98c7617a2971cfc728ba20b4305880c9dd3093c1ba94751f6e0d1a3ccd2e30a1d086e11d821a8c2b0e1c15686e50936059430a853d0c2e184c3cc8ee89ee7207c7b94615870e0ab40b28614a8bb1b8c384882d28ba20aaa47cf310641523615482d4a9170e5c7ad5489a5161132a43c38f246943c62b190f0a503008c0109280a3ab0e34325825123a9521640687db0a69520e78087eca903)) (q (ReplayFast.packedGroup 6 0x52e103868d0b5e052c3fec2eb15e60b5c57c41ff86ee27da0a5c20725aa19fc346814b070254fc1778181021e062c84195a12a6a568a0a5c1ff204656ec0a592d5038a189434687fd06da226415191bd01b6420c077818e9133091463a47fda5aa19fc346835526c20c74031944e83ff0dbc96a81c50d1618942d783992336457c0c09361292200e44bb889912e2247c26986970c5e542449b414b840e16c42da87fd029608dc10b81ff13be28f60be919a93bf1a341c0818705dd07fe3fe814b0b6a56ec7a08207038a189434682eb24922be47f88c2f0cb630c20a5c7fd01be081c96a81c50cfe1a3418e89df0546081c34687fd0cfe0c740e292d52b76053c7e289df147a0bac06f82f504e256849a6890700ee3fec94f83f916a230bc5eb8c1317de2d546138421005e08ac0ea81ff018630a43b9814b0e6528f606f868d030e0bbc9bd838093bf18943468067053e09141d3936106d643440c39299149d1ff696a8c2d24561cac97292d50cfe1a343fe831f029e074c037806d00c6419a3fec72b24564b9410386250d1a0bac96a81c507060c5c3fe836b074e0a34adb86590bfe1b3430d86230b5e16cc4ef8155030a074c22980bb07ae30ac60d8b9317c630346358c4d167e31841f0803f027e097c20292bc93bf1a3417594c48ffb1a3417585af02c605e45b589df14c2226453187fd26c228f2972d2d50cfe1894346831d0642053c0e9806301a60a44ade83a6a53f3fc457c522b840e48ac94f872b0c4a1a34972818702fa0bbc1b68380a5cb1a340c382ef07020e647b892c180da01c40e9529fa4564b5433f86230d1a186c2d885b30642053c39581d300c6038406980d902fa3d2c332908302564cb4a6d522ba5aa30b633f8c2d2363057436c4c2d8c36199c3318c1d81c248323f1cc0d17c6098459f43e1845608bc5e94207840e186c14e959f0cc90efe83795ba840f0aac10382e98b3248aa155c67f0db6196436c4207838a081c20e82f50cfe1a3434285b1053a307c36b81470cbe303c4848905045e032c1df851f07c2422c62d429d8b5e16d4aa54249845e032c14e42078b5e16d4aa58bcc838b19fc2ef8af905561b6c36b872b2b4e1f8c10381c5083a19fc34685af0b6216d457b81f31e6201b4038832109ee074c94f41c58b5e16d40fb81e50cfe177c36d841d0dae197c349862f0e561a3412482ed06de412c410901b0b7e0eec01884070d1a0bb42d88af70bc62bb401b82f50cfe1a2c34685af0b6a07cc798807106420ba40e2942309a614c20e2c9090cfe1a2c34689ad25ce07142a68fdf15ca155460e42e98cfe1a3419092d50b6a16ccacb80f7004d092601b841d25aa19fc311868d0b5e0ba479889f7063a0c8427b80ef1ec2092497c808908e909261c1867f0d1646c455192f70ffa0dd427989ad033e30b2103c67f0bbe0aac36d87e3083a1b5c32f95a725aa0bd434685b125ca54fc8b682ef02b2061c103824900ee087c3d692c1182a56645df4249a5aa19fc346806d01ba035c7b8831d064203bc84183552b49081e34682ef02b254fc20e92d5040e01dc7ec80dd021e06048414207840e0922972d2e52b4d0b5e52782d713ed56660a38c0501962bdc4849598980b2f4c2dc8c04a98b2dac5274c4988920f5a3f1d5a70cfe177c15586d70e561b6c346861b0cca56ec0a98c4909ee567c3f18c4f09960bbc972d4c517c51f8e30d85df0cca188c2d885b50fc608dcadf47e3982a177c95f82f51f8a1f8a27bc5b10b6613dc1fb4c498cfe177c15586db0c361994add81532b4e1b5c39582f50b6216d4037807507f2106420995c10efe074cacf8c150fc708cc9608bbf028e2fcc0208c4917be2f7406685d10fc531262dc81d51892311c06692e497e72f442dc8bf2ab83186c2ef86650cfe188c34685b10b6a0c74adfc2172b4211ba816d36106d91eb62658c4e85af0ddc81642abab4e177c30d82ab0cc6199457c83370da2293c169c2d31db627da169c90b120e0b4c19b8a4f25ae0c9c4fb881f0f0e208480d86930c5e1a2c1bb81e717c216fc16b8103096e1344567451b80720b4e2d785b3082e1eb483142ab9216241c57c85df25ae0cdc19d8fe30e561b4432f83272b4e18bc3498a4f13ee0ddc0f38edb05563f145d842ab903e1e1c410901b03ce2f845ef85bf05a60b5c2c182ab0a3556f69b0836a9fc7186c3308fe301c6418aaddc67f0d1a16c42da831f0efe475a5dfcbbf176156e60c281792105554e311861b2aa556de60f8b9717ce2ebc5b08c2f035a0b244c64f4b8b6a16cc7a555b58c361bfaad9c0d100ed56c6154837305a556be154873c97d3079c4fb4b4597d230441308b44ab5b08ec7b855ab86fe293aad4c5b115ed3d2e9478faa989f10649a543bf8b5e2bcc5678f4b07f20efc9a58c4e87c3303c0218c1f0b62051c0658af707c22b6aad3c5af15e5565e346867f063a0d540449597074d569633f868d0b6216d410b95a3874e0c72ad0c67f0d1a0a1c142831cab3f16bc2da91c6ab3b19fc36b559b97c616e462653978c461a2c2d7861b0b66105c20c8453099e0f6a002c005272d56662f08f4aa5b303dc96c50678c4a419c7b855978c4a081c148538387ea4e0aacac2cb059e386aac9c6210cc5456ea33915aab23037c9e74fd9883a3f62ac7ce051d5a160475a558d9c0a3ac42c18eacab17) (ReplayFast.packedGroup 6 0x6b45a645e38c4a16c478a83a5051d11fe14c8af90bc611fc03f45e3913a233c161872b0cfe071436d86970dbe0a9c03f836f03fa16bc2d885b515ee2bcc48289090bc61784317904b1042207c0fb814d20361e1c8a28bd517a616fc16a832b096a431c56780bb019614ac0e98bb0919f0714ace489d80fe177c23fc36f0b5e2bcc4fb91d320950ca601a85b50b6602240788026840f1894147820718810a6e0fe8a24853301fc1bf85b50b5e07dc0a68be2840f16c42da81f58476086203fc1fd2b52081c03f8c20829b293c5f48af280ff07140a5868d029a2e1c03f87f505d901fe03f8a4e829b01fc0e28c1302961a342d785b10b6a00fc17d813d17de086410e828d1e263c5410f823b16aa300c1758c2f0182225c53085e1218d01fe0e28c1308fe052c2d885b5065205345f78219043a0a347898f1500e22d546018bd716d643545c3807f17464a4459c826100f60a6203fc07f035a0a6a0a6c1c518260b0c0a585af0b6a0bec5c3889d025a01c40a681f52589227616181c5182619fc2d785b501de4b1495381f5185e01d42e88c2509ee1b6a23fc047009211fa103c61b12d62d2c44e870512f60ddc1b98207119d2d2e4b58907149e27dc1b882d3154525ae0e2868d0b5e16d4175954b038a1a34176867f0c361b6c3d68705038a1a341768117159e16bc57982eb03ca188c30d8af92a9a2d2c22a8ac08e032e0c5cb85d1171507f6138814b0b6207f42d885b5029609c410e83a917e111fe5c382fb17dd07160e2870108fe303c4b5852720fd303e395847e97d701cc03a834092d7313c83f447f88fe1c040a5896b00e601d41a0868d0b5e16d42d9837f27de473c1ed496b88fe1c043928f2c8fc730a45e0447f838a186c23f87e30da219823f1c5af0b661c0423f841907ae308c01c81c50c3612447eb86d10cc511fe0e2907f1846071438085af0c3616cc23f840f25160f5c24186650486188c345861b08a6133c06d8f328f571eac206840b18bd1eae3d58c6c88ff11fcad4479588020ffc636447f98461e54380814b16de071434585af0b66473462b83ff08fe30b432f841726960f5c267843b08921244799833d0fc630a40a4804320562fac2e88b4317ce303c063896a97d72f445f58b33019625ae1308fd28fc7052c5b781c50c4a1a340bc818706d64a7c3f185d117dd11fe1ff804302962dbc0e2879520561c04311868d0b5e186c2d984770cca090c61880730682310c1ed843b08a611fc78c8c2888ff05242c180cd12d611fa621c68b225d30c601c85af0b664d2c1eb8807096610ec7a78c28985b319c2e88bf698532ecc2e88bcc98471c042d785b300c23e941eb4c01899e4d2a5edc5b50b5e07ca459c62f0d264d3c88b47018e0222cc5d0c2e317412df6203840d18952dbe2d885b5250d2d16311861b299d25d662385b917b91c0638092b911672d142d7959b15e51c063808b450d161a342d784d10f2a0bc456788b315e625d45ed8b6f05a2293a4bac5b917c212dc5b447958b5e16d48e54701838a186c3688701083a1982380c15f168a07140a5861b0b6216d42d986d10cc2198c380824301c6086498493070f2a009c99a89751802174462e4b45838a31d2540cbbf179907f60fe8a24840f1894346820706d522ce6148c23096e2db2436c69910d90b4e312868d2b790716169865d038a188c7f341c585a617fc36782470cfe0714483900a838b0b4c367865d038a22c636985a683fb07f453e42d3838a1b3c30d903c838b2bb40e286250b62052c2da824704320b4c32e829101ae3c5c36786d318de2f3c2bf846318f90b4e36786d3253a470443741c595da071436786d30b62052c2da824704320b4c1a088b1144a2a0494e8c0104e61974608438595460e1453e48b18d9e310c0a583a885a71a2c0ab84ce838b2bb4169833f0d9e1b4c2d8814b0b6a091c10c861b144a2a0494e8c01083e19740e288b311623fdc03b4a81867e1b3c30d95910cce0384a40890b241928a636782470cfe402c43742d38b6616bc99786cf0da616c40a585b5048e08641a0815718020b4c0e287fd14510b4e36986cf0b6616bc997814b0ffa2a020e2c5b103f9052e0a5867f0c361c944858907038a198c7f186d6838b052c4fb8907121616bc2da872520c207cc30d85ff038a199c169906301ba2d12169c61b02961c940e286670bfe3cb44fb89051212241c48585af15e616d483081f305ea19fc36c8b7d05a6054c7f08a4f2b06079c05d849117b62f545d88ac1077a0f847ef4b7d8c36052c392867f0bbe27dc2d78af30e021a3418f91d7070656b41cc8aa32b5646041dfd483246907162ff85df0b5e2bcc0a589f70c66241c48587250c361c041b7867f038a293c616958320c60efa16bcbb504be2ee2169c14b038b186ca40414b85ae0dbc57c85af15e618bc483890b16fa052c0e2861b066e0cecac186d30d9e293c61682d30ccd30b614b82a113ee28940f39181049a1de216bcaf90b5e2bcc0a592d7066e0b5a5bec1c518e92d2e48586250d1a4a441b58977aa762a8a437c61b0cca1b3c333486d8c5e54223fecc5116f51f8e1c08af91fe230ba103c86f10da4d820a5c20702961ff4346897705de062c3f189f693bf2df45a581a11735085e11d821692ef293c57c85af15e607144fb8971a30222663d3881f1db51ff634685af0ff9)))) (q (q (q (ReplayFast.packedGroup 6 0x72439a8fed01362cfa13ac79518aa103462d41c9829204ec5c840b1815e313495487ab18462f6c13a8b63016207245ad8b4f183a2f3a0e4c0af189a09d431181c9029204ec5c88047102507260578c4d18462f6c13a8b630f564aa43118749039240ac0248812839331346118bdb039200f405792a920051da68b083a4839300bc4678b7102fe2e72058c0af04ea2d8c1958c4d18462f6c3d592a916c231b45f3803d029200bc3a48baf172e07243b4876d1fe61cdc5b4827101612e5e0d081a7172e37946204bcf829200bc5e7481397de1e8a13ac32b189a02bc0e180390d1a01143d1806f20fe09d47b0808101124e5c0c982e510262d2a437c04300822fd2409d3cf0e4a204c1c04275989a00e413a80451e961e8c0378c291862310c03f80af065641fc61181c30d1a21bc3928c4701de06449e791bd10260e04a0892a915364b4461c4c478bc219fc345868d0202043c5f591bd0649310e022867f0c461a2c96c850b29b530c638f907e985b3fc45754c0f981e315a614c72b20fd308e03a805f0f453076021803b16ae103c3d14c018292051c60c4bef881e11ba5e7c22d20052dc6017802b16611d26057819b0e912da610f8f7120552d8e06692ce919f00b40178b688f4700e434585af0c3616cc9a583d7099e52640888f6084eb011401c867f0d1616bc30d85b10b66103c7fe928b08d60f5c28484cf2932233a057cc4d16c62f1c3d180af04ea05545b88b4b0e563f125b8c15501a616740e94b4b8c36199213ac1fd01a6188c34585af16e2133c9a5928b082e4cc423641fd81a62eea057cbc716c602bc62681fd17e22d2c2ce859504ea56025a5c1fd16962dc6345807302ba30025a5c1d30b5e16cc0378c1c83fb2fbc20b934b16e207f23d1cbc716c631343d18b4b0cb22fba5a5cc4d16c61b345a547a396c62f1c06987a3177705742cd81d28f4731345e387a30cb22d8a195c67f0db50bfe5dd8bb10bc22ecc0ea80e7010203445b3868b0d1a2dfc08082ff030647f45dc874d06552d8e0578b63179d30861238f32983b0f5c311861b01c249ea5b1cc4d16c6057460e80e12675307630d87ad17e2188c22980d902ba313c29381d2980703640e94b63989a41fc60191f716c5300e33f86d88f47106c311868b0b5e186c2d987a296e301145ae47a3a6960f5c267818508a50f0e319837520a902be0578bc7189a16bc2d98c03082e2e8c9a583d708760f0c59d84b301c202a43458b711716011c0a781fd0f452dc699b87430ea247148f18ba702f22dc21e1c5af0b66105c1eb934b17460384054803909020f0c025867f0d161a3434290830222133c27b9088980731340548bef0152188c23782758c461a2c2d7928b08e24a8426740af989a300c13a80ae97df06145f7427584ea188c1ef80a908dd0fa634584ce84eb1a2c20b80e126960fa413a84ce87d316bc2d9841707ae2e8c07081550c360fa23d1d33b099d1dd609c94c887d34f6c0e943c38d16074c0bc815d099d09e6311846e84eb1664a1a40af8b5e16cc5e1841717464d2c1eb8b2f087600ac03d80bd01361d0c39f8ff3015e09c413c95ad176609d432e8bb484f31d443d184b3007a2f3420083c3178a1eb45b391e316fe09e45db814304661cda13cc27906230c445b74279979a10041ef87e317660fa413c84d7101e2eea1e1c4010eea00f434585110786133c5db92b9176208b49bc8b7f01de1fd49a382f506222eec8ed8bb2981f31ac2708b92980b0dd437a44c189321302601c62307be02a423b846e97e31a2c2d785b307b60f5c20c84ce97df188c2d7861b0b66114c1ed83d700c24e5c0fec11103f92fa631786931ef52e8e2d785b3082e31225b2cc7118ae138c5c946758d2619d25aac14f2325178e02380f70bc52d2e34585af0b66133c9974b498c4611c240bc4e1102d25ee33f868b12d7011c025850a921301148a648cf81de3d8244ec0ef25cd0ca60228328882316c42d984108bc716d42d980332a81178611b82851ee116ee31885ba8b5308c48f7447f850e435a195c2d1020d099e311861b04cd0a6e02082270e690a66074908c84cf11348db420795be079c4f641fd806a56e20e2c8f3230221820a5c89d0332066c5a4407f80fe0e0c0e28a2503fa052c312868d120e26b41c3902d154507f6312804500920a520e2c14b00fe0e444d6414b829629f203fc14b00fe29f20a6c61b183a199a03fc1fd144a081c14c807f08fe31dc48385b115ee1aa42d78af315f21a4c31786df1212242c0a5829b2b3e0a5c1b781c50cfe1a342d4904b1042207c80d877b0cbe196c14f82a10db640ac4fb85e30bc2233c1778a4f029a4d841538b6517aa16fc5ef8b6904ce203419580eb096a032439c48cf82b21eb43fa933517e6305417d87008bc707140a5868d0b5e307c5f38bff029a0bec17787f5172d11fe2d78af305322be403f836f15460ab482588191e020d1c12789f6853716c42da82370431081e0a5829b0bc6081c23f83a48bc7178c23fc47f00fe0de452745e38bbe071423f829b00fe07f40a5867f0b5e293c2f1896b15e62d2c36d88cf12f52d2e2ef81c50cfe16bc5798c050f5a1b6a4bdc7ad030e2efa4b5c1c502961a342f182ee919f032c11885df038a052c33f868d0b5e16c45278af715e6241448485e30bc21b6c17790c70f5a051c60a489d96fe) (ReplayFast.packedGroup 6 0x273c24091b6815f0a1c05c40ad80f6178405d80050b5e16c45fe8be5175a316463d80ad0b7217444e940ad833a02e41438c3c813f046c0288055000a118c2308b6518ae04941d683e280f7032c6064005989a02bc0568005065a1e52002c0af07c2050417b81c7189a01ec0578c4f09661eb45f8843b07c2027c59f847f175600e40028b93008e4be496c8c7103522d72002cc4d00f60cc463a81cd013e2cfc1f08c4f096602bc8fd81a508020012198c07b05371b3463b41cd989a01ec0568c0d0c361eb45f88623013e114c0e6851b0da631d20e6c21f046208b41984005813e0f84626807b0f5a2fc421d8c4f096602bc002847f16824a8459d4005815e313403d87ad013e00143ad861b17e2188c22983e10876313c25985b10536073407491e303421d4c958874509ae4cdc7fe8b3a839b313403d8419039a316427b8b94839b4a845c592f9174d027e626807b189e12cc1f080af174607342f18bab23ba1d4c002874b083213dc62b804302a6011c0a0802d007231841fe809f1e8e2d7410f95b2839b31345d181cd015e0f840a0802d015a01ec23d875318c230345c98581007e31c463b92a118ae0ff47a38231045e31d43678c1a88f70f84626807b189e12cc8f18b9285ef1dac002cc4d00f6313c25983e1015e1d3c8ee87ad17e210ec00291e3167e2eac2f18b92839b02bc1f08141005a02b4626807b0f5a2fc421d8c4f096611ec5d187950e6e0bdc0e6876b0eda001459a85a9167507360578c4d08f62e8c056879503991cde0578c4d08f62e8c056879507c2050439c8737262202bc626807b0f5a02b43ca83e102822fc421d8c4f09661d3c002810d166e0b0c16792a716611cde0578c4d00f61eb423d8ba3015a1e541f0814117e210ec62784b30e6d1ce60578c4d00f61eb423d8ba3015a1e541f0814117e210ec62784b30da61cde5a19311000b3fb43a780050135146e10f8c4d00f61eb45f88c4f045e088c60f8bed092201242958fa088f7186c0568665015a01ec30d86cd0ccd07361f0814103990c4606581cc85ef313403d8c4f0b62147c7fe429b80f60a6c5ab92a116bd0a6e230846318b102b617b8c4d00f61eb45f8843b189e12cc05783e1167e03140568c57053611ec5d540ad989a01ec17b8b3f0c361eb45f8862308a610ec20c8461254213dc5ae8c71172606ec056429b815e313403d82f7167e031430d87ad17e2188c229865d18ea0f840a0802d0876313c25984010a362d7499b87431fda1d448f7829b23c608cc5fd8b930622306a28dcc4d00f6186c3d68bf10c460bdc229865d18ea2cfc1f08c4f096602bc01c80450bc24b645fd9293172511fe062847ba3ba467499342f7989a01ec3d68b7705ee060c626807b189e12cc057847b08fe2d745d591dd0e9a3fcc04f447b815e050417b818301b631345d1807b189e12cc20c87ad00721a2c3468045010217847b080e70202054c27b807710de315c10f824508f61ce41fe840118cd0bde06d8c4d174601ec20c80390c460bdca6b8fe51fad0bde05783e10282313403d87ad0b6a16bc8e388cf189e12cc5b5810d0ea60bdc23d847f0b022f8c60d8c7104564a8462b804307fa3d1a23fcc4d1746318223dcc4d065b2e8c05780cd18c10bde626807b189e12cc1f080af028216d42d791c70f5a2dac08687550f26036c5d1847b00a603345b18c17010217841968bf705ee02e41438c3288f7313403d8c4f09660f8405781410b6a16bc8e387ad16d604343a7931087c3313403d87ad16ed0cc62d785b503e62f4a13ac0d508fd09269a08734816721bc18892ae816308c4114822f17ce4ae460f40ab8cfe2c0c054c72b0da9027e0cd8f2680f702bc62680390d1616bc2d9807b08364cbc1eb84b3099e44bc08a843b254e027c5d1817f014a4aa461187a31e3e011c022803b009207245b180a918be2f8462a8bf907fa11ea054cf4f1752314c40b8b8c813f01ec2d98c4d0b5e106c1eb86230c36114c32e8c0d167e02bc03d8c4d0836186c2d785b307ae188c229865d0f2a1a2c997912f254e133c088843b022a00e42da80ab013e011c096802700f2026c3a1878f0a36300417a83311835027e626803900f6106c2d785b307ae1a2c99784cf022a44bc953861b0c46114c0558b3f015e19743ca843b0b624ab40e48ffd01522f84130809f0e8e1e140588249183102c63678c6e815719741f0822904462f544128bd0815302a41308be281534abc7e983ff18ad01ee62680b10d16105c9a584cf022201ec05487ab189a00e402384170d164d2c2678ba30cfe420c23092f708c61412054cc4d0162105c9a5868b099e04442d9803900f6011c2d783d7022a2e8c33f80a92106424424280770156379436d40ab989a00e433f80ab04721b6a055c68d20c901ee62680b1082e4d2c34584cf0222045489785af0b6a1d240fb80af0b6231349568ffd04ea07249578ba3167e31345d18b71015e02fc2d785b3082e0f5c21d80390b6216d403d93370e861cfc39b8ff3043e40ac5b48049043209c401380770156038c05981a107c20c2c5c24749989a02c420b934b0d16133c08881150e911eae1948b5c8e9331345d185b1255a3ff413a8b3f16ba02bc062802b0b62313420b92ad1ffa4abc2d785b307ae10ec5d180390b6a011406b802700ee01e410f87488f2b032c0628b348e93)) (q (ReplayFast.packedGroup 6 0x99c45444b99db6221223fc645006600e476a447b85060c821f3cedb0dea0dd444043e38aba451a1f0c42721c10efe7d688f88427466c15b8f8d04261af47c542f7806e00e431d85cc801f00cc01c8645287100362d58ff48017003c483806500c600d4019800d001600e417b83bf0af623fc0e9818f032e134c1be84a102ed0bde17b83bfa08623b217bc57b006a00e403280630066003400581d3031e0bdc80f817685ef00cc01a857b00ca018c0e98197031e1b7c17b803909aa00341ce943d1eea45940b98359110a153c97392dd0da2239c430869709a60c7c4708edb092e228435582a7229d0eb67d9861722d50cc60da81ad1add0cb667a81b119910bde01a80390d02134a133c039006a407a008cdad234a359a007c907040a003c00886ad0aea459445b40118e3e0d0c032800f2b0a01a440a94470a62099a007c06500c60034005871f208e05dc007857b2819003e38f9047102a003c34a88ed0ada20ec47388a1116e1854470400f8e3e0034005904702ee019403182f7281a0034005871f208e05dc0328815025a1ab43748035002200e42b684b1001e22bc465894912ba059430a81211aaa12e4691400f801a003cada93dd0fe10bde82388150d5a1ba4006800f0022211c428856d2b6a4f7425887f084cf01940068131116e2284470883b11da048401a80390ab2144c5c78d291b3612e4273420580d20194033806311b1048e34c90b08203040403b81231075071e35f82af27ed048e080807702460bdc2199039065a048c080807704ce08140e3432d820201dc09182f70662153c75c891f0ac60cb44874331806600e4ab742058ac610cc17b854f0a9253340b188c3071e219ca3789490c82250c1e0820511160efc768432d824610cc080807720720bda17fc3c11da10bde17b81c684cf048c08080770a9e3ae421982670e0624da133c123020201dc13382f78ac6156c771893e84cf153c75c810100ee048c2198f07126e158c81c8922840b0dfc0ea4201871e0aa41b9949483ab0abca3341c78a9e3ae44834123820201dc2a78eb911ce241c2b0883a8203153c75c8047008a012c08084750866258442a855f0aaa253c8f3896c82130124022862b052904060258045008e153c23a843302020424422855323ce2122084c54f0096011c2b0855b23ce254a080c1010ac6158449e41019086157442240c1881e52c2055ca25013f0e3c5094055833204ec09140538c6249c2028cb93015601ec0288185178d0146055807b00a205ec5e3405180a201ec5e340518d161a3408080530156014400283bb0b5e16d40ae818909a6015406180c118c2166420e853109ae30348e38b77175630ac5f181ad038d01560568b5c80a7027c0298b5d0d1a02ac04f805303aa04240c485b50b5e471c78c80c318c231ac2da85af238e1a2c00283bb09a24ab4208865d16ee00141dd85af096e015462d8c2517ba25d4963405581d20152084c07b00a200145e28b67169a2e6c25b80e90186052c0848bc30e9a4ab4208875904de2f020eac5b50b5e471c34580050776134403d868d02f6060c5e28b6717622d345dc82f1096e0b440618a531786197454040538b6a02ac2d791c700f6014402980bb0d161a34056810102f6435c14382fe813f01ec04f8bb5178a2d9c06080cf01d22d345e18461178201562708054813f02ac345868d02f6040405681d504022d6c270809e8403135c06180c11812302c20884e1180d027e5a98b57013e4b220eacc0d01822d1c074805516b502b601985b50b66242202ac055000a12dc28b40ab967e031c60680ab015a197432f907e815702b40558b3f018e02f4064807b017600141dd868b0d1a2f0c5c68b591812317c2f08bf71e2e305cadd82fb03a605542688b732b3e0bbc25b8bdf059e28ca056cb3f019202b403d8bc302ba031c60480ab1f8902b605d80ab286a02b20e6c005077616e45f98c1505f62e02056cb3f018e02f403d8b4d176a118c230807b0cba17843f18bcd17822dfc00283bb0cfe1a2c2d785b11796143c2718b132b3e2efa055cb3f00f602ac0568599178d02b6064807b1786166c63440ab8cfe1a2c055856b0a1102ae59f80ab015a075463581cd1725075600283bb0c46186c22a41cd8af6031c05e807b00a2015400285af0b6207345a68bb5178219742f083ad09c21f8c1f38afd16261ea41e087cd0a2907362ce8c76815b2cfc0648c60815715ec59f80bd0192015400283bb0c461a2c30d85b10b6610449968451171a2d6462f846b18ca137c0568ba9065213445b984b7015502b626f80050b5e03b40d8900913860f044d7409fa55a104203dc09f018a01ec05f8b2d0bc22ccc59e865d1686118459d85d1000a16bc2d8959f166216e4577409f813e2d8c00283bb04cd027e05f8b5d015a011423185e3006602047b080e7172631c40d2809e838f0b443b041258d4a0ab4aad40ad80f61974056865f18fd02b62da807b0b5e471c32e808108c6118405680bb038e067c09241c78bc2001433f86250d1a16c45cf8b9d174e4bcc0ea80af0ba21ebc38d836d174a2a7c3bb807f071a0802092c5b500f616bc8e3865d0102118c23080ad0d1a19fc345854d0bc2014c05d8005077618942d880af0e360db403f80b904e204945f985b912ea4bcc5ec85d10f5e2a7c3bb8389040904962d789c90aa6) (ReplayFast.packedGroup 6 0x44fc2e4474d809601143a5c42908dd1c9e24f87268e93127c28f84ce8e8f016c00980a68e8b187c237473f834e06e46b54739808a011c6fd8d190342367239bcc9d1bfa10fc6fd47278096011c28f871b8d62142a381c5a7030a1352373cfd5248e40320bac00b04b205d2322c00507762d12320c00b1e2a1abc7e08f308c330c54348461581a63c5a281c15109fa0c4c09681330a0648122e6c00b1e8a3e422e4c38f0ce619e48bd870c84fb18fc82285b118f240ec935827d085249da2d4c00b264915b606a90d70852111a124c02b04910b7611c815705ba0d022a6c23f05ce49b48f944c3805602f439944bd8672472225ad47d0af111fe35986da813b099404e443d8806102c74d43e78d6256221e1c00b0d123f2c7c943bd805e46821bdc257016e024a17bc4c30cde12f216ac00b00ee3f5c12286d684d3002c0718f0b1fae1b5a126d3c125ea43f20e2c63b0bea1722034ce83196e10fc73e4067803e10bca4c929708a90166005811705da489c3478fa6805300c421f840300b1002e014903100164104014406590421be2031c1a70372358201cc6ad0e42426a014c88504d223fc0148039203a23cc25a806500c6019c03485a911b100a6014824d120e019c01c901d0e3e1ab483685df10c222640e2424d84d20194031824d0e3e20741c0904303a640ca13dd0450bda1acc38f931306161b5a136ce4b195a09947084269a8e20932133c69b22d1002e126800b07424c4a126c029120d07562448567249d00de39386e6805300a447f803706de531a01bc72510c215b43258037110a531c1bd88b724a2075201bc64111e6218401b81e71c3e09341be88b6849b18f42b68861049a192c1c6923504ce1e6c350877d04f623e2133c2a923a9075681888a0806b1a8c2a640338d260f8a014c039203a15b443081d50066191401480350072099c2e6892b1db6206476182690d464b744a14269a916212a133c26706ee2212133c24d0c9612d401986e120961ffc4108819084e406c7618f8304ce10f40028ed11112223443e82b72ad1099e82588210ef612d4126863504da079c4424029896a18d4014826910ba099c464426990b64142133c5ab0c9618d4370824d07ce3ebc410888120361dec30c837703ce3b4421e826c805312d431a800b005220d4438885910f621cc1bb8edb03ce093c23f82a91042207c80d877b0f0e3b448c082692b620b541de8233209d07560058875096a0bdc82086350c96075443488c9049a0dd430a41d5806612d417b90410786218434985ab0c6a3ebc381836f03aa227c13386a5072652b446247038d263ebc126864b0dc21ffc213826711890f0e005887910ca24ac1e188be8c8b1a4c34b85cc8c2b0e3441345cd85ee223a2a6c5570e1100ce2a688a12062221401c901d006600e447994c111a616a619188608a9b002c2a688748adb002c43a454d9f0620ac39687a1096b5244469400d854e00321dfc6950c6a430c7ea43238782146a080d1711032003e7808ec30ab60e3c1f6400b820240c4007800b10c222841df832311fe153423fc6a51ea90efe34c869511e6190447f4323a976040601c888502024074479410190c2079c08088ff0646191423f4323801e00dc01c88d307821c94712410190c2079c2db85ab001e002c032806300ce01a41bb904b1042207c40c901b0f0e3b0c0e28ed10bbe12d4450810106460efa25ac69d0dc21a94153873d096a0b5223fc1e7001611fc9c988e711da154c01980370072113c22a845b1c59146e76d900f1da112e634c9510801f003ca7685a911fe15b425c851a8adb12e4818856d20960dbc9a68ff08adb019c032806300d2040400588191d863eb481f886a897300e401a92dd2062019c032806300d204040058033207e12e47d6894711261a8c34b87092982246485382670ad912e6818882b0e5a12e22d4d4ed001e40c4033806500c601a4080800b111224cc4328edb1042206480d8ec31f5a24bc9aa832329d224aa2b6c00b0c8e40fc4ac400f801e0bdc479454da08222da28dc039203a21a226fc03f0ee9003e032806300ce01a4007904311b1081635785ed0da9003e26f80350072081496e800f115613542698511092e1284454800b114e155c35180330072146cab988ad1f5a20ac7b6909d2982228a28dc8a7006600e41ef84e529821f1c45185159eda4272007c8ed001600e401a92dd0a9a1454416882b0f923db488b851b001e099c26988e7092e4274469451b806a00e48108039006a4b744a4800b0d4a00d401c84d50a2244ec4284515801600e401a92dd0a9a146c28a454d8aae153228dc00b1f8e1abc019803900ce22dc2f694c111a613dc47f863d0e4a49a483644f78d2642aa26fc2052086137c01c803525ba206476184f70a2b002c28a851b127e15362ad88408a37155c2b188468a2b002c8bf8fad109d13de26f886100ca00e401a92dd10323c047c7800b006600dc03386af0bda530427b85110db6134434784a106823c741b78379271e231c45d88c5216a230a27bc4f7007200d496e893f0a2a407c49d451580162064761855322fe210227bd57307be002c352881f0f92099c27b84e5093a239a27bc5570aba254226fc039006a4b7440c8ec31f1e002c01988a72982228c26f8647115a1abc2f680a9115642d480f88a88153149c05444dfa06a))) (q (q (ReplayFast.packedGroup 6 0x20b441587bf0e5a10cc28e88370f4e0f4c46847a7894218d485586f90d2e220ca3588b506ea217a2dfc57526c50f4e1e990bf0a5621a228ec8d70d2a46b226dc8eb09b623444658f532169136e2a88837005a136c28e88d7235a1ef43df8f8f1ee514760158031005a42a41e985fd0bf632e46a180a5022a01da26dc8370d2a1a5c46b89071105130647b85ad11ce1b7c26084db11ae1a5424d88cf0f821ef43df901b1f1e3b0c40f85bf11e2147446f86a70e7a0a9401c890510be191c2ae880511fe1fc4388816306de22d41c183668a3b1ac429094ea89b7136c46888f70f4e237c85b851d11e2220c464837710bd1e9e3d3882d121200e448247a78f4e16fc7c088f089b7109c46688cb11ae1ec43d985271f1e208426d88830d2e42aa26dc02d225e147408b849711be13546a485351ffa136a2dfc02f006218bc2df49098c8e40d246cc6ad0db113062608f0711c91e1e11f83408acb125487444c191ce235c47284c111061594a6688b48acb1a541b988d90f0e207c8b844c1906e224c45a84c111be1ac425385652072151445d44c18d2a00c401684c10f7e207c3f8885e920f045c0158031005a0f4c76e84d3190a07b4051876691ff1a5446790f3233d239ea7688fc8b8f171c88647d78ac604843eb88e691f303d49d948f38bea4ba2476c69707c5239e2b18f0c91c300bc01888b291b300bc01683732919234e0158031005a32e40c58d42919f126c9ff48c98c5e412c80788c880cb1ecc03248cd8d2a126c9ff87c10f66232e01580310c6a4662464c02f006216fe34985be918f2a4c1b98a3e8017002c7ec48c580164d82169c00b05a5230e0058a289183002c7a548bf8016560a45dc00b283122de0059334915f002c8d448ad801653ea455c00b1f8122a60059152914f002c7b348a580164fd2451c00b28812286005947e8957002c255489f8016510a44cc00b2835224e0059402911f002c772488d80164ef2445c00b274122260058ffa910b002c7f0488180164e2a43ec00b26d921ee0058fd690f3002c891487580164a3a439c00b1e1521c6005925a90d7002c88a486980164892433c00b1ed12196005908490c3002c7d3485d8016421a42dc00b210121660058f6490ab002c83848518016418a427c00b200d212e0058fea900f002c403484980163afa423c00b1f5121060058f6a8f4b002c7bf476780163e122b4c00b1ec107060058f24804f002c0134077801601da00bc179002d05366558e4f087e393204dc43f191d005e00b80d301be026c35686af0d660e941d4836106aa3bec78a8290813705f400b80df01c2034c8c6809b07520e941b08efb05223cc4a228f1481374634a63801701be0384069806b00b601b403786e90e3e19a433385ed029a18848f2809b1df63c6c1d082b3235d026e005918d0e3e199c31f86210cd253ec37486412a960a4401282b307420f5c176869122461b4c26a92ed0961005e0be8569002e1c7c9b186ad0dae1b542c78f16802f002c0be918d0ad2070c1d28efb224e08fc19f8f170e56026c36a8599200e198400b863b03e5026e005872b074a05cc6f2823f03ca1a7c35786b10d9647c40e08ffb0136005c80e81f28383497c1c181630cd219842cf82750c76153c3a2932b1082211c56781c116422bfc5879519151107068b387e10ece070442487a51581212658b8121151d211e42386470e2220bc415901b1eda21245628ac32a162aca424d16715be458c55b4847957a2b8456594f915dd21064ce89a3133e1e944d34569801646342b49583067e057417691270d060e9438f86d88ad346342fa80170026005402e81d30e56552c77d8f1b074a05dc3418568907732d41308e1e906b1a2ca548004904b0de41754817801610747df44e78d32546a076c55909cd0156076805490270ac48ad48118d46556a3ffc55327ad1e1634b949282eb18a43c2408f811e05d204fc397013d1fc631b8c048f9b1a64a8a47af8c62534a3d6c63124891eae2af91388f4b18c49e244c5898a4baa001c13900050dee21a837a815f035405742138732084a3d1c4a928b91e6e2ba957c8f2b055c0ac86dc85fb1b8c17e47938dc6453a3c7c6a321e11e1631090dc8e871a5c40841078c764e1a048c6230121026e24987a48053154c7654007801610841228fea800703a40834001887e000c3a1809b0002001c014477d9356264c1ba897c8ec31cb476b82a9243618241a340fb864a0c7407d93a68e9b002c0b9925b1d791d1e005862520591ce67ad882e8b93011402584730b9215e4219846e8b9320f42e48ee311d117263a6872711de3b8c485804500961d14239854f002a004c39c81770b921df400c806107aa1d1c3b0477d884e44943aa88c08e8f017402d8015261e074c08c8747031d1d86466893502ca0e3c6e6954510321e1239cc74d0e4e23bc485804500961d1402e805b1ebe1d840e987388ec324343b094e312391d8602486a50d4222949c1891a8e73006403083d500b6004c0538739008a012c3a284730a9e1d846fe843f19391d86213873900ba016c00a805f00c21d8429c87df10461df40cb8119261e23643c2c3c10f4240744b7477d86de0df446e83bf12051dd621f8c948edb369c68f81a11c091dae6d381ad1a3d1d86022804703321d6e0cd8cd28eab05948bc8fb28b9322f40b2946322f2) (ReplayFast.packedGroup 6 0x34140d18cca97ab00b495d4b7384662dca544c04515112f4e98380a6969f18645a781a70346331a5e7c23d04860bca061c33d0db502fe05f80c5019a32a205fcc970192377205ec0bf018602f25e4cbc919e1030e06480c3190102f664d80bd19e102fe06280cd017e320a5e5cdb719f206b46b948bb8d6622ea5e4c73f1bdd2f065e08cd3034634425e0c1a70342364a5dfcd8103420694681475984661d625d7d30702ed2e464c9838913592dc65c88b71197d2eb611e824305dd2ea66748d610376377a5d3c57914c23ad25d2c1cf03a201da5d1c3a723d92e7e05a80e4973b08bc3ac440f8096103c03b4b9b867a01da5cbc3b509a52e560d481a11a552e460d081a71a4d2e3e5c78d150346335a5c7c1a1034e365a5c6c0e11e2d2e2e070859d1e2d0c4613089f0821b05040868f3f062104c607b813097031a0436b4b73881a3d223e7c7cf025d2dc60d18cc296d3127c897412da44e04b2404c8cf14491d660a191e102191cce01f802d09be1ccc25987590a62135c40445098a1231cc5e4858118c514262bd85090dd61ba45308c728a132da4343867d029e05742844b698c4e11c42bd931e96cf189c23843318dd21bac2bc431981de0c6497b83310fe90c6618c937c96cb0b843484b6396c6390c1148e1496c708ac1178e0c96c32d845b18231044638da5b1cb611c66089c7224b61844a08cc1178e3496bf054c45b4b5b89321f5e35187d696b3126c4644b5399da36ac0d68d64969f354c6d681a119bd186630c81b3033a06bc66446198022066c0cc8cce866313b430c432d865a0cc40cc819f19a90cb65a7833106592d3e66d8d4f037636d25a6cf172362074a5a3cead197a10fc750483b877221f2000c403000109b61368ca51075107e20f924c868f0dd41278637283a0d1a3aac555084e1d52456c71f11592d160b281249687168c2cf85a982b603842d443c38d1a0f0a2f5c5610bd6126c85e9171105620643878f8f231d17ae2b084b30e0e0e0c1ca838f072e5144a2c91710d42208440c901b1f1e3d8c0b18b43013e2864510915d2306282c4ec85df0bd6460450f4b439686466c54f8f8d152d2d0e5328a7114f245848c1824d146227842ef918114ed2d068b38f51233d2cf67808ec3055a0e249254b3b8c6e558a324c6491f052cde35185570e19002e022800a966b10341199344966707640f84b31934226b42ae89a28b87170c9b492b28a2f481492e40e989c203a428b4b2d82ba14c2198c19b06612c4e0ef8218961f046c82e8199034233824a4d08b12920fda581cdbb1a5e0b3c6dc4afd95fa154c2ab89fc95fb28142a88a0095071a9435086a315052a3e6e18dc5087e324a544c0d500ed29864ac8ffe94671a848654a2b808e012418d4a2983c2097400d82c093a71f942c3423b809208ec03b49cf89da0c824e6c5112855270e0ed81f69383093ca3a434f849e0d3a4d7c045009611d23c4c6990d3a2982133c2670f123b424bac2650b7227c24b6c6b129b925760f3877292b325642ad85590aaa2c3a4acc959139a15444e349598aae154c4e04953837a35724a8c031005e00ac650494980460094160494780ea01c42984943905a20e249fc5b9080e179a145c28b25dd24ee303866f0a69191632293fa926f43441bc8259239d24ce3f587df294924be34b83732a0d24ae1c7855b02ca4392491c4370872009a48fc2b303e520de3958527106e159489788bf067e4d6248cd1ab1b312096158882491770cdc36b481b886e22ea2c4c58910361be2487c691099a0eec00247f987364c4a3d4c06b06810f161e2852909a11dce24d84270782458ca7c85e50fe615f43da84408bcb0f0485791628407159c44540098ba217943fc87a90ee60f940048202920f090412382ee920b122c15080b511ff1d1433348fd8d26429a47bc635247642d2478d01d15e123ae2ab85531619239612f82c913b5238617181f08837106c1ecc3b307b1237e06f878091af03a496148d1827e0ffc27085188ec30dcc3b0460b8c1e182ca4248cfaa66283c1c48a128a6f158429b48cb8b5e1a42464c7eb0aa643ea45ac7eb0aa65182459c5530fd61c3438787df232122be15782ea90d3056426593288e2308f417546138d4a1fac3ef85530dc2126c29a860f0c261c44a70882a8fd71fac41888230aa646223f5c86929da20c42a987ea90d353b42a9883110722bd23f5c70d0e1e1fac35188689107144427248698c9617b47dc8a2a90bf046c7c3441f8d5e17b481d903f083e41b227dc6ed0852120c4018fc3048a0a8c03780d524fe201482d846f1e5a4d9c1ab84fa9073191caab450581824baca1885048d7b045c3a446bba0b64b2ca1f45ef846a50122eec11305dd176e04380a68417082c2f79456883f091411b85da84231af42ee938307ea460c108823b0d76219421a911108ea107c06b906900ed1aee8c19383047608441fa86bd0bba22bc28286bb0256054c3d2800b08e920de29380a90d0244ba402c42924fe03547fe846e8893112405188a68a3b1b0c47c44db8bea19821e9c4c111ee0f4c46f88eb005e00c426d88e529da23f428e88d10f4e241435094e31166235c91888f08f4f1c7c976451da9da23f446587b10f663e3c410957b0aaa20e226dc3d31dc6237a1e9c3d311e2238447343d391ce23ac01684db11ca16fc48285571f5a)) (q (ReplayFast.packedGroup 6 0xacc15a825d11510dfe3d38ee30a3e0dfc3548a3306fa2c2628f8ac50a3e2b1c2a9851f159a3ee46a18acb1a8e2aca519c37f06fa147c1bf86a914662b74582c36f13462a9e2ad8ae322e2206476193952a3e3eb45398a1b04262b82519c51f06fe1aa41b78d81136f26dc2f58fb91a862bd467c8abe936f147c2a98d4318851aa6567836f06fa35821bfc51f06de1aa46c68db30c7a1c9481d837f154e2c144db8a3316110dfe1bf863d0e4a40ec1b7899f152a28cc5654db38a3e36cc5538b051db226da6d9c51f158a147c6cdc99f152a24ac5664d97934a2a6c5748a338c8e28ca1bfc63d0e4a40ec4d18a9915c2156c1c7883910563b5c1bf8a45246a27b26c6c6a929da04060808add1b0b0dbc6c0caeb0bd62692080c51f06de36044d18a9902022b8a6c0c36f0aa6350c62185eb1af222d455f4c43988626726bcc9ab1ae70e3c55046a98a3e2b3ca7686a89ae326d484a89d492bb1e242aa80ab131a260c4ae89d49ac326b45768af915ca15541df8d43158124ee37c893b0ded2c8653d8ae3157e288c1c988b48d532c84576467b94fa2b945278ac115ee2bcc153849b0d5219ea69cd3d508d92c862888d3894b72c8c57f8a0514b60c8c5904d3995f234e45724d5f8bea41f26aec6e10d42436c7d64cf98aa6191c67c495d8c7225726a3cf5d1f59350e7e186cd1a7910ae31f85f5117e1244052842a9a7b18fca2d4d3b8c8e498269cc36f22e2207c3df8695093612ec1dd901d15e6139ca688ac09a63440c3f24d2f8c8e1a847bb4ced98f218ec69592df19d934b631789f09a57071480e8c67221d34a6214844720d534969698aec9a034f440c7442b8856114a587c045161d33f60ae8fc4885710ac9f8427f84fe18b2677c6b10a4a09a2404cd8d1a02368c0d08d1c84ef06d467742739c7609cc13b8cfc870b233c1c2880896b305945ac4d21858607da652c9d113ad2efe5df8ca51a41348e75a8e05034a369a000c0c90001019e051806681f71a3c07d4d0d9a1a4e3210ed13504392d262c79434968b0e245a243c589460f12320c0490c8128ae11091d88513022c144427984f22d222e1c2410b8523ce39588f291c308fc47047478d1a1d1a3d1c4310f45173651585cc84d31074134486180e64cca124c68f10c103160628248875b15541d642018d2e0802451c6eb1145227e375889e910318ac4404d1b9d6a38140cf8dd49a33347c702819b1ba934566c98dc703623a3a687cc051b1a06ac0d28d929a0b154c67fc6a12201018e0318cfe9a0306940d48cd2980b5484700406380c634025c7cb8f1809340e0cf81a919c133e63508efe93671d6c41e40ab936226d42a989b2813f02ac04f838b154533de021803d1a3531360218c4c99e3189c23a4ced8bfa1b5a674c41926852d862398b4909d508be5b0822e99cb1bb48ab4cd991d62c8a603c62b180d335e2bc8cd188664c8a665cea9197610fc74f428985123caa0fec1fd031d33262d985b10c4653d2661d2f521ea0c72660d2fd075132e60a3813b1b0932d60b98578843b48bc10e82b305d532b61af83a48283050469d492392464c8a636ccad18da067c0d28d58995b36cc6b681b11c01326e64d8db71ae606c47034cab81ae435a64dcc9b0332067c6d44c93889e324a654d1b71f6a029a652c1a9034a33625dfcd731c0e06ec67c428b85163f3a5d4cbbf175132860a0813b1a59326e6ae81a51bad325e20e844e99272d1c13689e685c30b8412091de98130304980846e8b8b2ccc2e2862c8e2b1c5460443719fe20dc45264c858a824ea24efc3b3096108560ee82148297052c4ef4c838dae03d491f4c8193de0ddc523476b8ed6375263fc0db05a931f663e8dcb0346357263ec19d21cd31ee234956a9887267c4d583bf13452f2e5e58c4319ca06846ae4c739e0a50d260ece29183a351a621c19b03323362587c0d505a91d6e6218b0f0eb64172636cdd10332368a633c2df21e931961aa885a865b0cb46214c638d1e0c8262ccd6d037233ca629cdcf03323682628cdef1ad606bc6d84c4f8106029a41dc8c10a8620ea626c03f1b3d312e13b8cf2923f186c311844c85e70bb448f82f2989303bca4d483b82e2150441d8690988f10649db4c43961e3562098c153026130966128eaa97cb0f4c3b7422f97ca08bc704822d1c8909161228a88988335b46f981af1b6509e69508278987b051c7a44c39862e0862619c38f20292ebe9848bae86e33fc41b889f4986328c41bb89e09853009c3b383b8984b101c2008e9898470e040c84c1d859e3972600c01d18012fc60f891df17e1031e1838b12817f02fc0634c19834606846874c178332370a5f2c22f17c93056020803f1abd02fe06580be818f02fc06780c71935302e00f93d898130d7c3484c0783c61e92602ccf71ae206e46fb443d87fa10f25a7cd251a6206e46604011969e0042600c02102ed2ff60d78daa8e7f334439f8d9097f311c45efc47308620fda30cc03f17bd0046008861919b606e46a74bf78332068c0d28dc897eb012c239422f846208a41178b611c2d2f965b08be497e74dbc01349c3938607dc5f8c5b50d212fbe00f83f696c3087c9428b6097cb08ac1198e0e97c3097c4f8475d85922922261c4c31fe61d725efc043008235e25eecbdd1c2a08b47304bdd845608cc7174bdb9a7634e41648d3c97b3) (q (ReplayFast.packedGroup 6 0x18c4948dff1ada33cc64e8231081a04fc261448d8922123403b49b78d9e19342fa82eb0c5a262e0ec954a824b04941d242f38d9e18042fa82f2927f08b449f49659d52160c75748f1874e37fc6f9809f133e144c4d048eb8a2654c2463ce051d6215fc75a47b18942335c2a343e1862611fa092d30d08fd0406080857914c239da080c7b1024a04047ff8ad315ba2bb45758ab913de3d741f086a306ee192c3868a47143a0e0c9d247b19316256409281010af21ec2431c65310c51ec67578e011d6a05242c18ea90cbe19643298e511d66032c118840d0f61218e06e85da8f631bb424585db197600ac131886320e904963d88101024a2baa3d8ca610af23abc700858309063aa2092cad315da0494a2c8adc824b049456346f1948a0ddc4f641258c7e1bb424194d126ce52641e3825910d6009c08884ce820304040928aa0897f42d43ef87ea824b259408084bf024a231a25fc8eb0f622c62092cae3024a2b621b8c6b3163904961b88af9093a1a8c88187e50f7a518c3788acd0a2637fc2c280cd024a12fc17b8699077623c2092c2c302064c5c09247b18aa23362378c1171dde058c092d18d1fde049453d410192ca040454b8a991546498ca2c8693152a2a7437888f724622a4a378caa315322a5c931869714721a4c54e849d0aae1a8c88187b128b22a54378901d24620eec54984270886025489441018202262e73a8de90afe231e2bc8e7682030dd44fb837513da0dd408088c713162b0ca7186a50d4229c456b85ed2821262ea2c89e8918f0dd42a98eef022e058c8c687e91f8e2782080c55306e6290caa194590d2629045249231118e0f843ff8f5d0c960e240808a0b207e28c24b2c95d12c910ae2ff842a92cb2b4c56e8fff093a2bb43518aeb2a8651648818693158e2064573919524622ae24aeca9b15d60dd44f749299782312c6f949159a8239641678e2091d3187c333435989060d647e148c1859e09844ee4747a9aa2d82115cbe3183608ac0028bc7167e32e40008c608e67368ca048dd08bcf07a42b9c6530c5913a60d981b91ab103de6008c0b01ee2fca124c63f2932092221ec637049e1bea1c5cc410716068c0cc8dc6871735640ce8d9286ff10f4612435b8842107433443198832325a122c005080e0fec62d422187161d0a080ca452466292a055c92912ca0f0448a407fa9da0884291851f01564d2c00286230b5e186c03f892912ca0f04a67891480ff0884291851f01564d2c46083190d9a1b4438f807f048a0404584837929a216bc2744245800a00c42d7959f19fa197c95f8c7518362f745e3959b028e01ec4b185e6844302ac311824501560014018868b0d0a16bc2d885b50d620d6c1bc89c304421b34368871f06fe33f432f85c90e8e2f8c5e38bdd18ea306c3bf807b028e2fec020893e844302ac345835b0d6216bc342837913860014292851f0a4615cc02380450092012c02d944b00a250d45f18bfb16ba2f1c5c98c5716ee088409d81a107f61cca2b9d2ed06b602ac29286b10a460dfc5878cef04f10dfe055807f06de2c244db8b0486b702ac18c871f00fe28cc080c0ab00fe0dbc0808db2863331dc05542458ae240a2055d4ed0a3e02ac563851f015609141ab86b1094e0c6488d852306fe4854375835b09d32bac25ec9ef148e2ae41918ae686b7071411e8d2a86af15cc9b143198156147c56380ab048a1ac41c081c727ee0a9418c8a9b13de34947744245848a0df4055851f158e1e9c0558add0a2202ac6c2835686b34d74237435786de2c7c5938a0709361a548cf881f0f7e12ec1dd901d164a0f04a688b00863302ac5754245863215dc055831909de55cc1b7824515d90c661b780ab26c62bb47dc82459b2e2b72103c04517e902ae055837d160d02ae77187a706fe2c1c67e86ed0156197c32a85c9048a1ac410383790dda147c47c8523268652ac80e818f212e0d6c1ac816b0c5a2d84a9a8c06848b3cd415e82bf06ae22a2103c6ed26ce3e941ab885c81570dfc5838cfd0dda149428f852306de081c15b84e9048a02ac25e8f350632156c60244bd951254d425e43199886154c4d140ab848a147c58384e90a461ac4676837906fe3ee410382b719fa1bb41b78383063223a479a80aa91d326e44dd8be913790c662ad831881573ad46528553015627244c5832313010916583837906fe148c358851f09d233b484b9431040e0adc67e86ed0a4a14445678a5b12ba35c418c8f35180a091483b8af286330adc37683551e6a38046e88c6d03360c649f58d1c89d31bb49fd84e916b119ee68e819b1ba1081e1bf8b0706f2149428f86b10a460dbc2888fb9040e153c2748b5919da19ec62188e9159a29bc5648acb072a46fa474c8e9154e17ac590467b959e41ec33d4b598dda4d9c40183572411081e583837906fe1bb428f86b10a464d7c6769431212e2d6475a8ea11c62154c10392b496b32b3c52d895d1d692d0675292171c812c1e3d394ed16820dfc7718a338a3e28cc6cd8ac49467147c2918525160e0dbc8b888191466003c474897d16762612583c36f16b226f45838ed915512d665508ae3135635e45ac4b418a3e3b8c567836f135a2b9457c8aa30aaa05945a089f69ac30a7c15080769a0b3d5c45948e9853e0a8445b80772ae6240c4748d0511f528ce5508a9929c61a847dc8a9e8d53) (ReplayFast.packedGroup 6 0x1741a04b2f8cfe1a34462835520bd1ff65ba92cc844700141dd8c6f0ffa31a46088b7b028a033c1118bd481d3437c1fc8005077631bc3fe8c5d16f603a45cc424184820baa4bacbb117722cbc4ba8bcc9687167436a8b430db128ae5e2813f16fd1f8e020803f170508a695b823104522dbc96b8be6844708a41118bd08eef022c072473b97662dfc028800500624abc39d87770fc628aa5c2cb85176e04f45bf4b858276051c5c24dfd84a60a8a234c46908c64d743334df79d0e160c7464d65866235926f9c63b1e61170631d863f0b824a6c3344de98ece133a187c30f0749378e3758f229bbf1bb41b0862c9acb3e6c2bc4d518dda359c32a862c87fb116c2b943e587fa0f94885847c97fb377c6f18bfd1ac933766a881a119b9378e0d1819d1aa1377e6f38d89033236f262ac3fb080a31526eecd091b1206b46de48c1887e23026a7d4491a9d376623180109ba353042148ffd06b1372635f83209b8b2ccc7ac81f89b8712242cf4dbb9a9a398c1678e309b7318843334db7a6ea199a1ffc3ff080a3a726d9c50b018213326cdc233045a384a699c6b10a3e1b6a0a1c031005e388a0a0c143028e05020a1cde3028634ca217c63f0dda10bc12d862c9b2f160c6f345d9893e142a27ac5d9083513ae27a84ea88f3102423c8fdd1b193646292852300ed363620485188f5301b43d444d989b2504a6c2c4d50961274e88189d29aef2a5454992311539321e6bb8af88f2712742a887928e871d0c50d45fb859e321a26dc63b09b50f3e2fd83ce9b03127424d8ac28a1b14343304d798d5600326bbca23072629ea6aec63513cd17ce1e08a9c8b5b16b46ae45f1855e0bba2ecc5fd1f410fbe1f785f10bb1082610485f3277d35c626186d89adf054490341fb83f647b2436c86d0bbe22ea6b6c6950d2e29023bcc6830db118ce31981e710063f0c2ef82970ef2460227dc63d0e4a531c92684fa90230aa4408490f8cfe243a2e9c3cb07723bdc1ef85df0ba5359e12a82a29aaf187c2264d4f885a4b6a6a0c259057a078a696ce591b2a0bec71c4d2b882211d230fc61f0cc1347634186d68bf317e47234d15a51a199a689d57908dd2fd66218292972f53cc7fe8b9696b32d645fa8df499e731046d681bd1a9d00261138008990b045408b834090e321c42a540ff81fe3212487c68d0d16243a677c23f03e131464d589a113462674ab08988984b309462844e989d234446c981ad1b8d13a62748ce1035e334a080c101159933564be89ab06ee26225efcbdf197606bc66a4ced9a7a52f48d394c08bf340dc70c8311196117de2fc85f700ed33660ec91c699af105c9db4ccd88ba195c9ae4bdf836632ea20acbdf082a4dda5efc47126ee17b45ef4b5997ea2d6265dcd131b9206b46ca4cb99ba2368c0d78d1488f74994359847a842f17b410b4ca58572499264ec63f0cc9325e359923698b704fc0a28d2698b309fc1d34c4b98960674aaf4c4b9b92069c6714bf597ea2fdc6ad81ab1aa5310e3108664988306c40db8d66862b03e418a8134984b30940ce81991b2130966e281a31aad30569fc80f324f92fd60ce81991b292fce0cd819919992fa606d85da97cb2e546624b9f8ece44ac0134415882a11ca5cdcbc118b250ea5b9c62f0d26553a37dc69705521bea5b0ceb11b4e13847524b599b6a06bc6b74055819a015233ec67d0d120c7a592ccfb1aee06846ec4b21818251147fe4b1f8cfa1b6a587c68109992a9e5538e8e96131b043484b078942133a582c2b906412c0625b80e8954f3a242bf8df294b703746274a5395061c32519c6950d261a5c5294a31aa7209740f082ea93bb07ac17549c98c6e34b24dcc62d010e54e210ac239042926de7448e830b0637ca478c6210521018e47880630d161a34342867f121e00141dd85af29a225965738ac707822ae2478c063000a00c42d785b5178e31ac03d92a9029210441558c7701661b3c63a8487091624fc26181f717c51b962d586e505524f1c768482793d227c41e089e68d53144c84a4581855e0cdc8b686b3291d018ea638062820327a41ba8a9480c7040443c80628adb094c79043479dae1cb41a3406380c625745758aed153626941c78e6b074e0e9481f89ef15d218dc1278647104d018e080887900c5130e19f8b9a87a739d46f485831ce5049634086d480c7018c73a8de90292160c2bf8e731cee39ec32f86591c9239e40658231081a120c245845f08c6216cab98d0b19ee4bdc9dc8be480c704048dc8063118e0494179c2f312ca15fc2c08ea685e737fc700857d1bf904964458021003a1bac32c94110efa0e9409a8d0f01ae117405c82530ae5018e08091b92446018cac681250c7e50b4216844d0efa0bcc0c8889f25ee4b2c3ad42f3814618fc21686eb02da05fc179888f1a7a4a2c2b6846e824b018c08091b90efa04940c98191236e4bdc3ad41258866563491186eb02e205b42a083d302fe46dc9e882f3231a1994092928d098623c21e9d58d032e4bdc08993f907a6196c32688bf136e2e7c35443d385861b6ca0881250d5e48b41e98f15098637fc6b68dfd1c06378c64e8c15027e03245b944c3a02e3a242c18e8280c746e403184c2925322fc36a44c38906122c231877d10b64bdc3b6406382021bac32f865928221df41d284830916117c231886310b633dc97b8bc1171e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d72021c03b18ee1b345a5403d816200ee01d832b0cfe1b64018865b000a0eec48f8685121e0cac0008c2b181a00f40c28b3f04c6010a01ecc1b000a1a342d782ed16ee4a9caca92b4807700040ad8c7700763f143958c7680771b3c5a54031800200c40ae807f0076166420e8531030e20d201dc03100fe00040ae867f007600f436b859b030e20d478281d2807b02c4018403b806201fc0008421030e20d4596858f199100c6000867f006200ec36d8b8b20fd00ee00080310b520aaa018c001030e00c401d8001000a0eec48f8685121e567c2d7818918d631d46308b3f16ee566c21f84b715f500ee018867f0076196c36c403b8062000436780df0cfe056c4944031969600040c3803b00621a3414e82ee807700c400092a7030e00ec00283bb123e303460d8be318c22cfc4608b76807706240004031880600042d885b511861b3c86f80b300620b0c172916f05c64a1c1114031848e1b3c00088c30c3605f40c386ff07021fbc0744001818a00c4161807918ee1b34000804901d6012c122803b008e014404e4031807a01ec062807918ee1b34000804901d6012c1228005006200ec0238051170a1cd43a780ad23a2512c259865f0216039c0bf822a81cf0114023814b01cd042e12280eb170a2edc39d8bb081cf012c1228005006200ec02380510edd02b696a804b0092011c34685af0b62567c1778b6b10fe224444a81cd0e02307c61788d716f10006062807b007a1a34000959f05d5000663b807b0cbe01ec8e8803d0c361c1403c80e718ee1b34062800505a602b40c981cb01e246e49d98c13185e309c6cd8b390966051c00040ad80f6039c03c91d118ee1b34062817f021604440568278821700141dd92bf00623d340288bc717262f749818baa81d703ac119822717d903ae60f822517fd039e062807b007a1a3430d959f05de1c141698b74818b01e4058c6d118ed02ae06d8bd280f700f4346807b016202ac17682eb000a0eec2d785b52aa6043c0f9805f0ad102c603c861b0da21b4c331407b80f620d408b80ab8b5e16d40fb8079007a31dc3668005077616bc6158c0d18ea2f8cacd8be0813b001401880aa80f701e463b86d10d9a001401885af018a039c1618bc7181a31d460d807b0162101c04e40e7800a00c41178f4d276601440788bc718ea2e4c5d584072605031601e80790da2001434685af05da4ad46158c1b05962dda055cbc7187a306a04ecc3d11b623d41e088d4808700142d78826807b16c42d9807900fe53cc63b86cd048a010c32f86d1013a062c01e959f030200145e38c6118362f7459f8bab028e10fc062409d8b6216cc03c807f29e6010c01e959f000a00c463b86d10d9a2f1c5f1814118ea01ec49f4043813a16c42d9807900fe53cc0028031178e315c606807b00860fec63b86d10d9a306c63a8233028e42643b782f5226e2e4c0d281a118e2118c5ae409d813a00141dd92bf145616c42d9807900fe53cc01885af0b6a2f1c62b8c0d18ea010c1188c770da2306c0a38f47127e1e445f18d210665027614d807880ff148403f407980f20aac4a292ab0d0a243c4b2403d807a17844374079928a001401886250b6216d40758157257201e404e818106522db419b928716a205fc8488051255a07242088b6f015641fc0e5902b0cbe0a443b78bc107d20e82055c6cf18ed027604e81930d0a243c03c80eb2572055c1728f4d02324ab40738411016631dc3678b6f039201446358bc717562f8c63a8b9318ae0ef40cc875f04dd027603c80eb257200141dd85af031631dc367865f013a2ec454082d713e102762d885b501d6062c312868d06d631dc367809d066e4a1c08780ad257240ac63a87f5000a0eec5be807b16a200c40e48b7a813b30ac30d8705237101e607592b902ae251400283bb0d0a16bc2d885b50b66042c0c080f116da0b0c19b9287121e247c955817f0156009c03c8c6117c62cfc6158bfb087e0272085c0eb0d0a042c48792ab03260b947a681c9000a2f1c6308bab167e2e4c21f8740839700142d7897482172f1c20180eb2572251400280310c4a1a342d7807b18ee1b3c9558fab03160dac6358bab17c631d40a4822d0b72258c58d8aaf02ca072a075cbc718ee03ac59787fd0452065c3fe8b2f01d631dc03d86cf000a00c433f868b0d0a16bc2d885b50bc64ab420880b316de101411f8bf125ae471c1619287256e042a202c945165e03ac63b87fd0452178c956841116de1b3c26f83e90c361c145ab43e98c461894346817305a60d941f480450e2634aa114d4ed04510fa6530857918e108a65d0807b118a1b3c1c08005006216c42da82c3067e0cdc943909120564ab43f1841116de042e39a874f000a31ac5bb810b172503ae0c88c77165e197c5e38c770d9e16d4470807b07d200141dd85af18d62ddc5d58c0d18ea101425b80eb0452566c49694be96f7052c3b74b2fa55625141f48965800a0eec48f85af12c91fbe312868d06f21fbc1b64a2b80f62f0c0678bb4928b1cac51548c5965e2312488c0050b5e244449283c112892dd68dc8c2a945728ac33f861b0daa197481e4b6f98aa00125b6c0f10d0a243c08c44df80a200141dd8c2f16da2f5c5c38e71045a137a5abc68d05e246e2515c72b0b4d07260e48a2a807b010c01e8b5688070014201840518bd23161bc88c500be) (ReplayFast.packedGroup 6 0x37e2043c08706f525360c88c030329251624f8db2890b1adc24244f9966213e489b44058d5a1ba4989936307420cdc15788bb22de17fc202832b06422c0429848d58c3e11b2077c15925ee1fd40778f4d1e7213b43f148cd898e0b7226ccbbf13490fee35294ae83ff07fc5ac852116860fec46a8a3e87f7294452c894513190b1e31d81c516861cac63c8d5f07f6418487a41ff807207fa162c75b06aa4eea0ffcb4315822d6429081ff058a1bf4410881f103223cc80d87bf1f1e13648b182c70f99136658b950b13a90b1615382a50a422d0c3958c79058a072453e94f907f62bca0ffcb5903fe2334290857b077e1bf440f88f309b2157c4a68b1b162d13663df86950dbe27544e385ab0782136488f49b5956a157c4da4b5980722b925abc72b1b852d4614883a896970db40be924892df122433445218a421cac2448fd092af1d6c5cd8361175d249e4ab895b124e54ac41c493592de24d44af86e7123924e6490893912c21b9c4b94b4396a22d0c2ff8601091e1cac5a585a696a32d445a186011f4a02944274b51891e18fc8f44b4b9f4a2e925a4c0db0f012d0e3958802967f05cc4914b3d80fe53c20fac1f5250e1b6a49fcb91072a24fa4e7c7e3055e273a59cd3cb2aaa52e2598c4851e79119638f926b0cce414c98993630dd211941fb908b065209fc00f802506ba0972597d06f0e9d07dea0581f721a52c6e40f87bf10421ecc80d849b0c6a1a541e09163201a1f349b29199097608b420593e29613121409a4b0182b217bc8174afb83de0712557c6b10d192a066608368945752d43108f5e87f71acc395901d11962c741d983fb27c90e4e1c986a528c9283e2ad838f06e6003c3b0881910563b324e9c55313a5272e9c28b3d2aa127160c9819125961fd43ad47cb8d62137a02ac7df0e5e1f2c95285870b0a01547ce413b89421f8a017c13b005d027604e87ce93731a8c81a855d093a40024d7ca9906ea27b20e4c1c9166125ee31b8d5c92eb36e414849638842187cabb41c98392258c57249658ac2258e2b18ad0928b157c892493f870e2a8a496d1ed0bde45b248fd10d119507262b0855f15b502ce5ac81c9016524462f78320921f2b941df8ac091f309fc33348f58c7617dc33048d591aa4d8a3d2c7a52a52009a470c5612a4d171e2e388ca91b70e3450d48d786f2449a46ac54f224923161cb8a1a91871ac443285e08087126c02190c49183048453d45039ace140a454c64b0f0522566558bbe9123059478840018002378a234c00108d121fe0008dde87fb00041fe487b80023742438c0011b8921be0008d6490c700046a844eb800213aa217c001085d21860008d6e907700045f446c980021b2241ac001262920ce0008c5890530004666482780022d92402c001192d1ff600094e48adb00042b647ef80022c221acc00106b115ce00085728fc7000491b47cf800249f23b9c00118291dc600089b88edf000443140f7800203da3afc0011a5109fe000827e8bcf00042f3475d800233923a7c00126310a2e000828a8e83000463d45c58002171239dc00119051cd6000946c8e2b00043e745178002145a2edc0010bb51c1600088f88a3b000428e45cd80021732380c0012a090c4e0008312838f00040e346ff800255a237dc00126b91b9600095748d230004ac5468d80024fda345c00110c11a1600094d88cff00048a0462d800222a2312c0012985188e000936e8c3700049ad460d8002525a305c0011e41132600084c88bcb00049b345e380024d7a2f0c00122351756000930a810f000404344478002111a2dcc00123c916d600087708b67000497745b180024c122d7c001261915a6000923e8a07000493b44df8002499a242c001240911560009238888b00048c244118002482a202c001241d100e00091f48803000490443fb800247aa1f4c0011de90f860008fce877b000441440f5800203d2199c0011e890cae0008f348653000431642dd80021a4216bc6b11ae10b4e1c88a7c8557094485941fb90323b0c41087f7282e3de42ea838303f50a7631f926a84ef18843304225844a09da0d3c1a71b050a6e00086e90e2909e631d866484ef2c642af8b2284df27142ae89ca848b1a5c3498a48846320ac21394a6845f36bc6d8843f192108ae6458d6b087e35a2114cd55087e3222113cbe51a6908962b08832844700bc70c41f780020f820e6c001056249f489341cb872a29ea059cb59016633cc5fb8d52839306ac67941a9835207240db81ab037e336a0e4c1a9189636d40d98cf4835307240d482771b5906a60cf81a919bd07266258df482970e545074141871e2a52085c0010a0503ee1b986fa81d7344c23940e982c62f7a073c8711f29031634d86e48167067c62040b18ab244f2056c68101f5027618382dc80f7111466b40798dd620ea017c02f127d0146242880480871834305403d8d321dca01dc6990bc9002620080088063063c00d93d0800b038c20e887a8003188c018805b000a00045a489ae800b00c40258047000200145b7803b030a31ac62b8b9316022dda01dc68b000a0eec26680310c46186c22a897b0096011c6078910806300ec00082e9006100ee01882ab007600045c68030807700c4000867f0b262d0a018c0432b3e000401d8043000e00f4018868d05d600141dd85af1856306c63a8be32b36)) (q (ReplayFast.packedGroup 6 0x2942252c4a5057e0b7245ec383119122e6214862486d3096c0b783689157154c2b089a484f317d413c400d8e3e003228ac4a728f2004a1bdc4cf098a1352006d005102a00e49768575108a0dec4d2898f132a265c4cc90b50d561b8c24e87db0fbe00344118987222e4f744cd437ba5da2a5c802857515324bb43568719070640142a7881511561454288837b0a5614a442a85d70cd21b5cac98463263a0a4228ac49d040a236454f83270d4e29940908a39054e0c0c28a878a91574bb4356881511721b5446c85ff067e22aa45cd2ed0d5a2054288837b115b14ac29488ab90aa175c33486d710d7122c26145d7908e122c05a89050bae25d21bdc49d108a40142ba854f102a0dec3d585150f8d13f6435807310b10dee5348a67212a29aa0cdc1630386066c63e819d1a2e44dc231837a8423153c1088a60862700440d484fd0625229e34c90ad0975229618588ae8a73459c29c84271565228e9f0819291433fa43f5489f8f46009a44cc09f202226b222cc4590651224e10683a6911f1afc3f1411981ea0462145c0d70515222e68291168cf3518c33c838f21d522266dc85a92b25221e243805a9103054c40b471582a61c5243fc0f52851004e0098b6490fb004c4ee487980262cc243bc013167d1e9600987a490eb004c4614873802623d2002c01300090b5e00982d690d7004c6b845a9802616a2433c0131bd113d600984f490cb004c6c845f7802617da073c01301cd21760098b9e90b3004c49444c38026130a031c01300c51236009848c81ef004c07b485580263582215c01308550926009824890a7004c49148518026301a427c01318fd01e60098078909b004c5d2484b802622aa41bc013106d112600984488407004c101408f8026023a1e1c01307851d36009874c902f004c40b405980260162003c013000d0b5600982d484d3004c134484980263082423c013117d206e009881a908b004c456462d802618b2421c013114d210600993aa907f004c452483d8026228a40ec0131141204e009889e900f004c44c48018026224a3cdc013111d1d9e009888a8e4f004c44447038026220235bc01310f91ad600988788b93004c43a45ad802621ca2c8c013102515fe009886a89c7004c433448580263e82240c01310c90df6009885c868b004c42c42738026215210ec01310a1081e009884e8403004c42541098026201a03bc01310910186009884680bf004c420405d80261d9a013c013004d016e00980768097004c1bc8812808f1c7c023404980923a2c2c18e84809315fc740404786f2004c15886e928663f0c0238f990d6e137c19593d308561b52023c2b12866207431f827d0852087437486ad0e3e4114829908b06b101160dc8d5a803334c42c240138092004c084805d008a011c91489b2802720f4103810900ba016c99e82070a9e004c383810908ee012c022804700be05cc2a08b9b074a0e0c1d38ebb04e623bc47d86470d4220e4418872f0b0a144400c88e30d7e25aa00cc511002605cc45c801900c2144c46e8201160e43e4242890284e701140238207068a042202fc20700ba016c02f806104e62eba1a2c5910ed909ce02f805b008e0174022806112ae1bb4084845b0ae61db2103c045008e20f4404883d0026042402e805b00960064023806102f20ba40e985070b3a081c75a8561127a120478383d528be2492103c04b008e158c6d18ea309c23aba009c90b0e3e004c01c890a8093122408440158c622c02009c90b009601143cd92ed0026042423b848329da011468f8047123a25a44a5895f10a642d42a88da71f1e06847d84013a5da081c084804b008a1e6c4a086b512ce012400a8013008e369c75282731682138c3638eb5134a1c6422d864f0ed621fc0bb4207a5da0d141038842868b042402580450f36011c6d3804b1d4a138c23b84e10b0a1f9c396911700ba1ad40228d1f00b6012402f806109060d144ad89550bea2d021a2c5850fce3db4a5192a5035a20fa139c04b008e2d82103c0450212017402392290ed900de1be80368213081c4e3804b008a042402d8049008a017c43b82730546394a103c04b008a081c2a78472840f271c1a285ad008a012c237843301d6177c7d285f5040e24844b0893912e61c9c34990a7129d081e022804b138e03ac2fa85ad08de10cc47f820700ba011c2b785771f8a1db44438843108a23f442645ada9da240a1a2cfa5009655cc3838383138e0064022806101d611bc2ef85f5084a18ac21983d726ae243439383450b92149c3818b46868b247448d8913122e2ad435086471f5a1a4c317849d105643dc2d688011eda0dbc152834524e6465c45e490d926a249c48d8913121a191ca6f4927924e3d748928fad1261271e39585c9040e1c4c395805d00b6074c0228047173620f2084c10908dd221e7d2883e8403080446e9223110d12160c089c6861b0c3492b90d3090a0e925bac4a70dd61ac44654b6f8bc6350a5b6c193293a065a5b5c0dd014d2d9643e82dc93bb007443e84c313b929be85c8a6e8f271aac3c94b5d88ea0114614469d8d3a4fa25acc64b2ab10d060ad83409663018c0bc8b06963716bc36c4b178aaa3b22232c63f0e3e1ab43748429090611941ac4b018936109c87649d582c61fa239fcbc918321cfa4e0c16522aa3f244e049c79dda4d4c1eb437b9bee) (ReplayFast.packedGroup 6 0xb2c72f422d82de21d4031404f809e26d457f4227919a4eca112c2e721c5055e69a8b95197e0694113411f82ae4f9a08ec63f083210846ab4049809237c4ab68df4818f089413789d680af24fc4c8404f956a158c2ae89b080071cac3c4815b03a2211c09294ed009e2d0c290857b091223cc01c8ee10cd2187c13b8753048604241fc83ef018e11bc46a8423236e0a14143854f099e0f6c0118025075649748e3811f00ae2fac16184fd22be1a0c6058f1d06de04743da87af019211f43dc87510fa2000c6a488d11a89047608e822c818f1e240ad81d1108e1cac24486690ea609dca768521018e49748d5880f05760cdc5a5838107ca39ea063c72b0f12056c0e88847091219a4121810907de13041fc875304ee00e4479857b077e2d5c23580c7052a11e4207830f0da911e60bd817d002e07e42854295852a13a4798817b02fa142a207c24321a24dec86740c7848653b40ad80c707ca22ec00b90d107490f961b790cf269a46e2063c36f052a13a40638f311e3643348dc43bf8e561e240ad81d1108e049424486690486103c266810907de3b8401c94ed009e2d0c5ab854f28be08b64dd89bd156626fc6a38ac4823b268c4d583bf1339015e35986d4809f1cac3b1872b02ae159442386d50e56055c2b28847030e53b43d681791686061429084790af61a0c35986af0d5a4464260830f091219a42cf8109219e0fe491e82e70a161df4274846b2a6a186421183db0756047c3d787b50192047423e80570f721edc3e88fed07ca0994116804f1ba50f962708d8d1c55047e6478d9f1b4236946bd80c90ba20f9208ec7af0f6a0324809811f023a29c23daccb7035e32523d7cdcf035e3a0a285ce1b1ce639e473a8d8b1966032423e822d0a151eb60ab872b0f5e15943d647af82ae1cac12180df10b21acc64247ad908e25ba3c4c72b0ec500060b6817329ce00020eac72b0a4212242b381d516ae15144b183f68eff0abc15b838116d91d1e6f68c171b1d19c6296872b18f22d0c3698669092a1d1c42d40078a5a14bc39585210b4a001c33847638912169a3abc173031d1d4eac886688e8f1b2c26187048ce319a430f88d510aa11c406a9535017241145f7455f8ce2157c2b0856313f9157e502855f140119c64c189810aba25fa1d6c28d25c10d3612783750aaa059478783ad069a1f7c33888230fe119e6459882b1dae1fac3ef86788c0f0e2415686a51395180e351849d2206206437c86030c0e4382307c5130d46154c78189b90f8e183c3fd4741838a09e40ec937e8e534bdc8c9818c8e4b19cc8a846f5870246e473d46e7890650da354d241286e19a234dc3310af2150440243b9895a0ee231ec635084e22422c1c0cb1ca505262c1814880a71bac02945158dd614522fbc02510f90e1e1c389c08ba71afc4e741cd8dda073215ac3431ff1092615a82488b8b1c1c44c40878c46021a2ddc0771d81129637684a48b6f353ca1744a38946174a195c32b0e8d16b606a87408afb17140fc453baa4a050228cc5290a56016a287cb2b002a2c8a1e8c3d10bee3bda286cd4d0596398a003c0070b5a167a285d3790f711416275846c8477108411d44e19aea38ac2708e2689bb2194358850f0e0a12a443e848088f331248b78f4c8293052406684788977428c530428385061dfc78985ef004222949d94201847a0802206c41d0b322cb2204c2370401099e142937282cf2b4c2b18aec828b32ec082c105036a06c4667410599be06ec6a940998dda19f4692409795da0e5c1c78395143a2a6c8cd8a7480fb17843f183a480a7129c92a810b0a1500f6257802680770a0c9df402b890618fc0154015a9da00541dd8a4f15f2146c4fb4015a9a2005201bc4830c7e14347e1402ba5163e8a00acac1006e2b3c24d8053002a1a6c2138631078200f42bd89f703ce0c8c17f87ad29f200ec3f9802b012e153c28887b50f8611040a2807d08ee103203ed29f156225e415480c504ce137459a403d807a281c03e80990a66280457e86a88133177c35894c70e4a01fc36a403d8c62079c01e8aec806f00dc560407d93f628242738a06806f2b3c318801513ee0c8c0f38af9007a00dc5764053959e2b0424d80150d3616ac37184270f5e1b9c806812300a61fb43f984090afa3e3c3e1853b0f9a051403e810501321f4c3b185190abe1374ad78166881b1ca42cf40998192103200ac5b714a229542138789093600542bd80990f5e4034091805301921fb43f984091f1e1f0c29d87cd028a50043a9840d8f7611f204cca51002a16ec2bd8a55093616dc3c483c101321f043ee87cd0976051429d840d28021d5c3ea85190abe263204cc5df14aa18c41e0842720361ecc8b18441045a102c52a83c10c621ecc8cc84270882032423b901b22c615ec2db8789112e226c23e90130a0a1edc5318fed028a1ef43df8f8f103e4ebc37a82650131051624d83c10f9a051425d45bb8c6229541e084271faa1b9c3ee87df0bbe1ecc411844108ee141488b8a628a0b1ca431e8660802b29545288a5d002a1444289850514b2153c35886e70bbe449445f8a62802b294452e849b0b6e1e2400a812308ee177c2738a630c7a1c94330450594a2295452e85b70f120f0421385110a26296435885050afa139c2dd8a630bbe22fe39286d48a0b16dc52e8a550a26296435885052a1e))) (q (q (ReplayFast.packedGroup 6 0x5cc07882b100ae1bb4a19900526264dcc14d836109620edc19483b50e890a0e97686b10b220ac437687cb0226125429184eb10aa55cc1d48283066e174a195c36b1ace036c0c9411d823a0ac4a19848f05e1047615882f1023a0dac12a8b490319047615882f100ae047479d84db19b1047608e832b092b45bc35883a9054213f2195c11d0dda0ac402b82750655123e5a48196823b0ac4176848f02be0bc402b816f032e2d249e8811d10a9123e15882ed00ae169c65a958f0b4e379413a84d888fb230456c40d78dda117406b862507c111962448578881b118c230850687d31bb4316825b004d0f1e38f88d880af015c1abc33f0226449a134d16f0cb211fa02bc269067a015c30094110dba1c7c158800300ea01b42fb9119224e05e411642998b023cc40f981d916a24a0a134c48b110d07ae356806280af0ac420e805705da0bc40af823f0916016a077c2470481015e158815900ae077c40b405781de1acc15886cb05d61b0c32086b10d8e1ab402b8159083a564ca4f836b01e20ea4148846301121184005848903d614c44348b5c81df056420e82b10dda0b7407a811701de09a414c8255284e0ba4868816f06ae1754275848b09b909a632f826885331bb4158811701de03d416e805702b2107414c90d102de05e40b983570baa13ac254936309ba0ea424888410b010d5e20e93ad0a62100c2b986710dad0a661588117083a096c1b0837d053210342478b6b0325015e0ac841d05623cec9d2928304b621d402b81170a6212542cb82d5108e564a02bc6cb0d8e1b0c17580572b250a660ac8117100e14c20efc2430e21048e0ac806281f708f48de405781c61e02016c03f005a0a62014c8470cd100668998c4e800f53b400c8029134603ec45589a5000e26ac02b9231134e1a4c88b9263103226847618fb91f5a26a202bc0190e0e03ec4d58029134622ac4d2899d214a3d743ff8fad0e120e0c4d4864b1f722614628903f2346015a07dc0fb11e6269a07dd3911356006401489a30d26550c29089a0803326b400c94711355006600c87a71341006600c80fb09ae048c232899c824700a44d189a50aa2429c4228693134d03ee39184890ade167a00cc00701f6077c1b780290af653b44d589a3024626b44558511000e147c4d0849d0d46550c00c89d30d261a5c23b81c3134e262413c9231022e22320efc0290af653b44d589a3024626b445580070c06077a14ec16307064392091d47106ae048c23b89ab0a22445c411872f0b0a153c9b141df8a3e2682091c9ab0af61c7c3568845134e1a4c4d280291346001c28f89a10aa231e42958529024633f442781df133a18fc14e887a83bf26ac01489a3000e10ec8a3836f19aa1df42f084c71119048e003851f134226ac01489a31a8619a44ce86d3228e001c66a94cb0ef903ee29389a4808f127c89683e90fe900a6014955d000d00a6a7689ab000e12843758029133a3e7c31f85e529a250fc91881630c46092c1e383cd134e023c317899302fe03ec26789891a8614ac35b91f9175a016a014c47d135a001c78389a50942155c351802913521abc82283bd03be011c40c8ec30e121c343258985207e264449f82bf10ed011e31a86ef21561be434b89890bc21df2014c635135a001c377843309421bac7d6882f10561fdc39690ab0df213dc34b836f134e262431d84a3100a0ca43be82b1011e4462003c99f008e2674a7689ab000e048c4d48029134213044d185bf135a1e842ab92528983267c00380291342144ca7689ab0d2a011c4ce92630aa226b484a8357908a269a014c1231352001c4cf94ed13561a541ab89a3093600a43d389ac80531a840144357824626a4023899d29da26ac31a899f0d2a1bac2538edf06ae058c4d68173209a264c49f899112fa201412780fb1311075692987a08247011cab9932b203a269c2f68007133e53b44d5899d230623ac4d04007808e26744cf84c1134e2694290872b1342126424480070bbe17fc30081230a2221342d34007933e011c4ce89a50982269c29089a1099a26b435184e109121cac00186690a22001c0ea854f212a268a270c4890e561abc2f680030cd21444003854f21fd133601c89a4898323cc4d2447d9dc62682023c47d008e28ac023847d28a62d0c4d284c1135a26ac4cf8695008e153c2b889a10d460f94a8983bb2a6d13062df804788fa2d0c4cf80470f4e268c4d689a5289a26aca7186a11f7226a2023c99f168626944d089a308fa18fc37688b90bca13ec125897d13561a5493189ad008e1c7c422898919aa18cc4d3447d88fa1c7c23e8b39133e2d0c23e84c1099a26ac4d086e90c7e26944d18551217a1f1c3f38ef908ee10a41ac83df1e0649ac35389a8899b1c7485044c18f4e11f64c98b43134a267c4d6847d29da26ac34a8ee3134622aca7190bd25c61a844158991135222cc81f85c488fb267c5a189a51342144c4d685570d4618fc23e842d29da26ac34a910907ca544c9f6858488fb26844d689a5134615e430783df297911e628d83bb29a1108e40f882d220d0f963de87bf1d86207c88340038e56000c36e41bd857251ea082c105037a06fc0db8cc6837733840dd8d58877f247c1ee43ab80061cac369866885a3565470a82d11ca90c3e2868e7a85f7368c71f82fb1cbd09be1378e76852b15340cb426f9a96) (ReplayFast.packedGroup 6 0x27fa0f1d4ed14bd06aea768b14833f53b45944191a9da2b320c6d4ed1551020604086c5031a06440cf85410eb9067e0c680e70d8a1bac2198081031a06442b38575264621fc368810b09f6001c1b786cf06a20d4c02687cf07fa21bc256819f0e8a18549f5419f88d6067c99c830b263a056c162419f80de01cc0e9875a83230634040819106aa50520c8cf97031b53b41c08080827f0ae43b340ff9d1239f425b8d3e81fb1e1c98e81e281cf01dcaa480e706da10dc21c80cf857e009a04fc3a7113239aa040c081000d023e42a825c810353b406780810e561c7c37586d1238203f404791b9027e1b4438f872b0caa03f404791c106761bac362858501fe0c2441f809f086e1bea04fd1c12a8e027c42a806302d30fac02940ff8da206aa047c2b7088a49241b384ad011d03f68e083050355033ea76808101fa1cac38f86d10d9e310c9cc91b9019e001c07f830b060a0e9c16b82910c2a018a07fc71f0e564e6437586c501fe185409fcbfd0216067a07fc33b0dd60c4c14988991bba145c1848aae819f53b4368872b010203f43678c43273246e419d86eb019e3c5c601861502f201bc64e8b07027e129c07f8414827f0ce438f86cf0f9e16bc18390f5051e071444c83dd0bf1033e395871f0da23b8c031408181fa1b3c04080cf02e64f542dd40cf8f52090c2198862810303f437586c50d9e020407a85b917d6033c0848190819f12bc9ea854a8103063404080cf02d204fc32a860c827f03f413c8457051e49bc11c8b13027d063638f83a4827f1cac38f86c50da21a340f1931d02b6018a040d4ed02d2033c30591b917d61c7c37586c50d9e0b043e783bd077e12b410b901d004e0ca494a8655074a0a4c04090170bf1033ea76816923722fac07e871f0dd61b1436886cf07460e147338e6f1cd2063472380cf04fe0b043e7868d095a21846c4803f027e182c13c83d719de088c732427f97d61ea4012801d0c1609e405383d724de17e20c6c7a9279d05a63d480fd0d9e310c121818d1bfa05a20c6d4ed01fa1b3c62190cf02a22fac08491b90e561c7c37586c50da216e425787cf145218ac310827f17fa269480b8e671b2e39a20b4c2430f521bac16087cf095a009c12b82a281fb1cac36880fd0e3e2e3403140fd876e194c375843306521cac38f85330d8a1b4426b8aaf00a607842ea818d08c203f41b192130edd03f680b82c1074a342473480f301fa03e462d8dbd02d236222ead4ed0baa46e20c6cb8d03c206342eac3631dbd063616080f301fa06321dbc487091608720d5c2d700c5067e1db819f035606dc6d5419f9bce067c6de43b79cda37040ce8dea842f0edc25782168ba33acc0048ea28247055409145cfa9da2baa2e2d4ed15c5165e15c940685a30b445ed40f18326065c07f80f08b230b145cd45858caa188a2b7cdcf0eea3732080d4ed0201154642388550cc515363599079108e142a29cd4ed12ee2be2132d4ed0de9098ea768ad8841b08345824261a9da0984593855916310986a76855b0ac62c4212fc26104c6329c12f8c9e84c709941318e0a84c338647238261196100de31f803680a32b6c5388389152d00de7e18051006d09ee40a827a8a37058c45e450d9e0a02e2285c6d720b20872136c6b300ea01c42fe83390db62cf4298414b84da052a26ec15309b914161d48625074913ee2b88fda88ab1f3c1764405886620f2186d07307ce091c642427b8d721c643748455055e0cdc8b7840504f60c3426384fa85771bfc15d82b910a513ee48882ee880b09ec20244c18982270a023c04712890d26154838f069113de2aa855b15c9059e0b385590ab62b6a279c6e11d8644c439e41b991b62a620d0c1a11ac633ac0dc8de08947054c27984a289db0e3c00344eb802a2bca270c1650ac21f647e4853889bb44dc359874e89b32f2c00344cd8bf6328a199c333074913166578e5a898349bc9218b80896305bc02e44a3a326125697b818e891f224c190430d8d660c345978ed310690cce3598b1a865706f419985cd04ae009a17ec38f02ca204216cc519099d0b5e35f868c834f3f341fb4145a5ee46ac7c48c22801b00341d040e9801a284a022c0e9028a011467141a197b206840d342d3836206d466942cf8cca37cc4784299a5960a042f291b6852b13b4447428385b20b72107c20f004d09ce0c0806284db0e5c169414b82962892078c0f10ad109066838cc5059e33ea116c1d7046a17bc2f481f2842f10e401341eb8c9a0ca209cc6391d8d047603a806d120e016c4248240805b04e401640d180ae04746dc82b106d619a447486ed29fa034436386d3080216e417591592a9605cc01284b10baa1412068c1eb25da07ac35886d90562015c08e8db906d605bc43a86690bfe0b5c37687cb02d63cec8b78e3d0c0253f410b829501a20a6210bc2f103c6173c9c041eb80ae169c0f58057023a199c31f94fd042e045c1bd421780ae0474333863f29fa1bb415882dd098a19a46dc836b02d63cec8b78e3d02e6169c3008163096256340318025158e50cc10b81f305e205fc13689f113c627e417e8a02823b047408b82b103be0cac08e828300ae0ac4089817f0e52123c13988470bea0a842c083a91e764a0c66c82eb0da622c41164273891e047414181730562077c02b827711763cec1d482a104e62e9a247c11d0506)) (q (ReplayFast.packedGroup 6 0x1d94308939e8c0b423c9518ab48ad71a8c27d42cb9a1a361c16581568a1f056445b421b843644d436b41ff891215ac2d2401595ca005458581ff0a1d180e3598f3722de0a5459745fd89d62b922fcc9c90de5172e13f85bb03ce17522d1d57112b1166e6eb81af1b51026604c8c3e81bf037c296859b0b321b4c084866889df02dc44f429789de11ba070c0e10b45037e3688297286a037c7294297852e1b4ca1a80e10cd116c642380030b1e39da112c23f044916a679888a48b47037c0698db68b431cac75a443d86ea10f22c3c6e10aae1a744a14181899e52cc0c0887884e705e413944cb8906132a2b4c25304ae00f22afc9f314960ddc1b3454996a62fcc66e44019e0a100229fcda31d1e068c70045158e561acc054450b8bea0532274c5c91de102ce2ce80b289971ba438f93130c7e10a447c444d82e6458213dc71f0ff209ea186c30d0e9110be4278b6c863318fc02b83570dda201419b918d2996489c18c9201100e1c0c4ef844c86330cdca6586ed100a05bc0bf842b0e260c64a0840bb8e5602ea103c845040d0b4e37b86f90cd64412030c6ed0f96147c2178060837f06fc67081b71a2106fe0df81b51b8d06ee39982d30375130e681867a88970eb419044219432466c5384401928e0a8a1fec55d0c050fb63368604858f192c92840a9968631e480e81c50bea2c7420c80a90dae0b1c88685b0877b135c090891886e71d84415837307da3edc766438d8aa6155c1fe42f98cee19cc7b742e7884e561a172c251071a192c38542e19eda1cb449d42d59c0a53dc74942cd9902173a12fc8951935039e0b980e681a30de4068423b8aaa4272103c6970d2628ea0a6c6db004a1b5208ec3cb0b9103cea4c884281b317d423f40bb8a42169c23285a281330e0c2848098811b02ec046846c817702e4147862b08d9027e04f80f30d9a034c06f80e126ee153c04f80d901e6166c43486d11e0a038410384c501be053426386cd0d8602ec288871f27aa3bdc11d8ae70b9e2b4c34990a7023a2b7211dd2f70a9e070c11d82c104c61a8c2c3809b0fca04f4761870d0e120be4454423b838618d42c387e70fca1cb476190ab222e1be433582cd15e6292438685e12a05081e079859b10d2027c06c80e11e0a113c36680df156a1c7c2d78ab915824f5477b8abb0d26498c55b811d82f24c8a079c09f01c2034c0798527023a045c0c380d90996131c06f806d0cd253f420091df192504761988b668137368404d8d9c81e7027c0e88f04813f0614a1a82070a5a149c2cd8155030e027c343868f0d020464261811d1701027ea1a92f7030e149c0bc82070a5a166c2c781550a8e027c344868301e60b5439d81190ad208ec2fe82e10e2e201403e85e1202e097c2af8d2d13c1027ea1a858f02f2061c103852d0b3616640aa884700524d8c13b81df10aa0dac319809e85c730c42ba42838d6a18ca0f4c11704c90656359850a80b318fc08b915900b21a240518623032905a69d8874f0046189ca7a40f590d209ca078c42102be016a06ec029108e433c36e40b38db216a436a40938752457a040c0b3000d009604086d124460092041c3a50e020ea2029c48710d50096078802501020cdc36286d10d9e1c7c04180530a8a200428a806305c607140498183074a405c2db8aa707b603fc56340938ece00742a49275031e07a49e893d480a71b443628081004a03c438f80831002014a041c6eb05ca03d42b484a700c5014e040871f066e0e9436886c501020094078871f067a0cfc19b86eb0d9e1a1480b80530506129c2a0853f0126020c4db848d0edd020e4d28ac7002203fc96591b7089620f2029c337202e0cfc375894d00c6065c2a0808300a616c400993b5251605a407f84c3158e040406e83d2807b1bac01e801281e3020419e833f0e4e1b4401285670b41024e375942501e20b941418541031d009621986eb01020cfc19b8685067a1b1436886cf0126009400e80212406004c1de86f510021cac60181d30c2a2e34037871307aa13a417381ed0b9513a6400871085cf009419f81d300de00740108c03171a1c4c1ea8fc5067a480c1738f1b0dde061c2fc84e90c311bbe07f806915650b9e17182e70ddd1c4e227879b07b11bbe97580ff0ddd1bd60498081067e0cf4901833710020e941d087210e26094c7e286150a920a440eb8f1a8127020419b86c50126178437a83830e23376c80b46f58dd61b4404086f52446024c3b9854b0d8a0a0c2d885e1067e074c0378b8d1f8a300c3678017285e07141ee85f901fe0402049c0810dea1d9c19f8b8d0c2a3f1460186cf095e12b42a080271886024a37ac5950ecd1bbe55981011df91ae629f881a828b53b40a240c7a9da031a23ed4ed08f91adea76877e8a1f53b428746a7a9da4a7a0e5d4ed039519c6a768d728ccb53b44ae4663a9da321a15ad4ed056918cea7691b88c4b53b46164619a9da1df2307d4ed13a117eea768a2c8bd353b47f745d5a9da2bc22ddd4ed13e916bea768abe8b0b53b44804575a9da29ea27dd4ed150912dea768a2288af53b45554439a9da2ab21fed4ed16190faea768a26870353b45454367a9da2bd2189d4ed164d0c2ea768a10861353b45484307a9da2c42182d4ed15410b5ea768a2e858b53b455842c1a9da2be215fd4ed16450ae6a76838084ff53b45264223a9da) (ReplayFast.packedGroup 6 0x18142d58693093a1e4c92c80b102c60a9451f893715650fb608187f91581040e2d78103000e0fb42b1859b1572279c4bd8a150ab6547c9cd882b147e1cb41bc9211243a2aca2cdc7070ac60ea41f68007020616bc55c89e7142a156c9cd8a3f06f211348a18ab702c6188a2b1c3ed000e040c2d782550ac62ae44f38a6d0ab64e54415872d1db628fca1390d113aa2ada2b1c103233640fc0b1817307da001c2d78ab912f62adc55e855b0e610fb61f6859f0b5e550c34988f315750fb62908ab48207040c1f680b3000e158455b43ed952616bc00383ed02ca0e3c79789e687db167c081ca9309da040a14ac6950d4612642ab83ec8207166c2b18ab50b66168419b81030a3e0362081c5af15660cdc80e85f501b20eec59e8511231a040c4bd82948b4316bc54985a10b5916ce2d08563156a166c2d785b3038e2ae455d888b156d16ce2d78a930b5b0dcc51f45a19572156c00345638b42158c00345a1952616bc351870d10560d1c4f3459b8b3629b22cfc0b3156d166e54985af13ce0dd430345158a2a16021f7c3ef230614c212dc16f04b62a022ccc6550b59159e50584b706ee2762283c1ed267d13fe2f686af029913e627c86d888a718fc22944fb95da0e5453a44f983d61b6a265ccd9188512ee2d292f90b4d12d625a839b0af112ae1d384450751125668a86cd17e910be06792f0872318fc00384f90b5a020c00843879f120e1c69e430b82c643ba164c2c91c6105d63158621291205d2101c203000d0c2629685270d9610ba15fc0070c1e0afa16bc30b06120e4416b4409aae617b435783df11060532027c5990b1e02cc01c8521108e14b42d08029009e10249df934319522d1a247c1d10869119e0038e051a3237540cc91b7092a369a1f9c6010a4e2c1c87c8565022a12120d2c7371996069404d4387800e0ea4101d3731a1d02ce24480b30e565282059c0390866159ca6693fd1dc240e40be817916aa1a3c340820301660e9480b838705da18cc735430b872e0e5418542038d6600e42b394cd040604fc0598387091e49921c3c02501be167a1a5c1e716e5021e05b808704ae1954149423b892e08ea01bc63f249a00da1a1c5ed2ae6117c3344307a6c615dc38f827d099600da111c22307e640142a78575000e0594824838306960dd44f0422380724bb482483430742132c802854f000e2ad4183822309f50c1e0039049070627ac31e4223860e0e1c11144318bae17fc42a43f3893a001c0b290050a9e41241c182ad22fa1e2c3e391870c2a1eaa0facd8b1b7e06b468541b786024bac2a541b1804230e2046c5ed208a52dc33440458572216a004c007008a020400480d303622eec0e98f1700e605541f9865b0d8217d42f6864d036e1a1c34783e124ca07d422c808c83eb141c23384aa811b1a3c34380d321160234236924f03ea10c40108d8488b33ff423694bd26010fce06981b11e2e2eec91081b7a792151c5308cb9000d002606981b11776167422e8f170cb2194c910940b163e035c1948547279249941448a6108c2405c6968e391cfe002474a41b1800e06dc6e58d9903623a5a0dbc59b036e0fca21ac1cf108e000a206c68f0d02127c84543f392a6372a1dbc2b709f10df632980d68483153c9ac84ba83672c0c48a81b3048104165b88b4e808b04140224225844a065a1b1c86525e10d762bc8808868b2f748098c1c85ef19a42f688e906b62cb404f8b9708dd0a56908881f0f7e0bda067c29509f101060678d23000d00fe020803f1af9083e0038053041d085637683610805083e24480cf171a2efc10780cf200a12245c682150d621b2c64d911d00c5085610780cf200a120c2448b8d18da31e48db8b8d223a32b410a85b904bf089c0cb4215881a018a107c489019e2e3412f839904c9033e06786ed0dd20edc1d240fd81fa13fa0e0cd4100b903f61f9820e819f1c7c243848b019e08741d240cf8916121c10e86530d8a1b44367837d019e095410a93bf01fa0d741b18b8b010103f6243908b01ae4dc2067c6c50ca6122c24380530cbe16cc19484350862033c16e80fd02b6202400340fd886210d4067821d0e3e070407e834516a20db21bed1c30a0e0df422c46ef874e0e9418b8290857f0c4c2aa82be8d0b38146d381a31d2519ee8b3819089e31284911885726461ec4278881a894f129c3cc92548cf305cc37580770bc919de1bc8057002e05e48af88d70d9e310a0c0c4a1030119ce31f88b88cdb1bb42f285e30c8a15fc3f78d3c807700ec1d4466b8c66045c08043af875e4bfc36d428386de0a0a1ebcc0921760f5a135c4831a7a09ac8f4464386da0d940be88c6819f0af40674609854a1e14a0789708bef05941a540f582f203d221bc38f0cf10d662148358816716640594269866e09a2036c06d0bed0d5e1bc835687a301cc1e84247872e2d62078c24701e10ee621b83b886973c3c1a5860927e504e6213864b0e1e20ac7b685350cee19cc09c46278c6a22420fbc68f03ed140e48782c0897b12f42e740e381c6140a1acc63f06b1188e2b087e92a3d15668c587df213903ce32181ed01e50ef60b987b083370bd40908559077a366474b8df91f12066c6e545a38a9e168a279c51f24450fb621186df09e6203440c83ec8c3354049ca4615864e144446c453d8d62178440384970a7918461ca8ee726a2)))) (q (q (q (ReplayFast.packedGroup 6 0x15e43fc871f108a0c1c06884bc8083005402793630082018a06bc63f0dda416c2f188b9259633b2020c041009f006400380150dda15e43fc871f2626411c18380d12b1a118c22d848b009e0dbc1a985910806203c36e404f938a216c10a879527cd01069b18a61002a380400388c705e60df42618355180900ee9b18007002a343c196835500c5006600c8015009e15e401d8445099e1fd413980808077006400a8041009e15e4347857f2842457c1b2810305e60dbc2eb4019802a01040278a610af2001c376801900d600ec1d486bb0d660adc081874f00c60d5406b832d09924faa06bc4d50316332a01dc0b50542105200cc0150082013c2bc80192996035c1d480dd0db600ec5878ffd1a720a1c23940dd8bda17d42ff9243108e2fe422c8115016e0a340e084d081af1bb41cc854d08fe196c32683e10829006600a8041009e29842bc8019056e0e6410e866d279e17fc081816f0829006600a8041009e15e41d4825501ae1b3c01d8019022e09cc08a8beb081e069c69c40198d9e00ec37683a904aa179400a801901b900ee1d4803b208a0a3420a401987a22fac1e2911322c20de477d8019044903765fc828704f234e422c840d09a1035e00a80d109b6081406e8beb08b253ba027c7f90d5a1c7c4228307078e1b5406887a917d621241bd4041802a122c24180410d5a1c7c4228859022a0dea020c48b000e00542bc804f01ae197c32e86dd032a495c0208d0e81af013c2bc848b0966001c00a80d702660cb45d4804106aa09cc6c382cb173a055a099c6ed062a203c0ae83a9161204cc09a825505221abc03881b082bb532c37686b3106a036418b854d08fe12942d7857f10a207aa06bca610af23014003404f8af2120c081848b002a0df406b80d10c42193c36a86dd032a1a0c92b820f0c86057200ac6ed009e4c4c00380150a4e14ac26e857914c207f429f4015800e013c989821b01be0ba404f8c7311ae2d0c39588f30b1e0054081825f28622594665421b800e013c10d92f1044e2d0c24488f302062e6ca1891b70537026c39b81a300d1089e9788007262615e4530853e8437013c376821b076e4ec489b871506da10448cd86212b26409c200421b8716001a0aec2cd0bad044637885c4809f1bb4027872b0e3e1b3438a857916de04440ae81fd85d23f149908414822329842bc800702222024081837d04ea05be8db8d391642332a088c10314c215e4003832d06fa46dc0fe88691995013e00386ed009e03440888489090e122c241822708ca118c22f84b50d5a21148239573226e086c17b84c11a822f2c0b7805d05350bde298875b02b23192113c1110906122c2438489009e001c113853102b2054c6328c6c844f0444244936314c2122c02786ed0a56146411384dd20c2211c230804107520a3471f82fb0ba1089e37684dd000e0bdc1964111809e1bb426d811126c619144b181030b4a29841138ccb04bf46dca558db6844f0304ab984588223136c02780d1000e04445a185c70a4e040ca18822709461cdc04d8b6d03320d542b742278dda46dc113816f06be4f441a188ff0cd21b1c8454227800e1bb426e875a8223013c2bc84b5060e04448db84b5226e001c3ad816f189e05fc9e884c71e09044625a8579226e411c356804f01a21bb4088816b06be0d5412f4111800e1bb40c9818f06a2089c3ad801b02221432027c15d05d2027c027858f18e63f1499084c786862e5c47f404f82ba1bb432280e1286a149c02742f786c20d549b186ed09ba14a42958527000e0bdc0688d0d059a563c3038ba9098e0e641488641263a2c944728d86898f0ea42559061098e4dac28c460790aa205c83083a885ef3f1417482f68baf2bb42e78ad3148e23b456e45c78bfe14b400145b98b8e40722d9c49b0aa622822d6c5ad10b916be93792430db516b608888668b430a0c378459f91564492109c213096d1596182827f0c664322276c55d016617121fac539236627da1a6c4f7069a24ac14e84ed22fe0fd481f8a6489db20ac31982e0869b2a8c1a689f687eb24acabf42d3800e0f0c1c1839509da3eb41fa81631ec61f7c41182d306de4d3417143f584e24f348cd836f14f20ff4ab983f5084113b641587e905c2058c1b793cc878709543ff88b3020620ac3f4863f07860b840b1950c853b13dc276825523460a7486844ed925613dc4f2863709da299461986a5236a1ffca2886931aed13b64f2903f066e159454f836f0d4245cca28866a868f1c7c3958ae50b8a2b74003859f105613b454c838f068e27b2276c71f15ca1cac56e80070b3e20ac39684ed148a1714376825506f20ac48d1805721a2005c4f6863724222b143e594cb0af21b4417944ed89da17122cfc55b22fe3eb4539903f15c113b676d89ec846340fc27694550ce6466c2cd85c50c1e040c0b1823089db40fc1b383050b3e13b47bc459f90563b5ca438006847719cc22280070476040a2cdc5cf06ce48cc2e24565953e2a641828d2f1535158e05980c6886b098c85a85c487e7098c28981908207040c2d743ed8a4e1594001843507e602ea081c00702062b041f68a93007216fc55c8ab7069a279a1f6c10307da2b0401c8ab887db0fb40818ac10b7e2ada1f6c3ed02062b042b19117108a2aea2b1c103158229b42aa86df103e20643e48f8f26c621142bb8abb156a) (ReplayFast.packedGroup 6 0x2040b9807c8103006c00484d880fb056400383a50d66037419a8b6d0c66313c2a4407980fa251c04091bd00f102060048c79010a191203ec00d016614bc296801510aa0e9a03cc00900f2003400d803f128e3c14016808d086611bc287841307ee007c1da807d0ca20a8c9e88d1d08f6065c88e8d0080fb31e447c84aa80f300340048c790036122432b8829128e00b421980e3106500b61ae8006803700240a992f127624bdc0118021003631e42088803007600b40578f41208a53cc07582e91a0100b60048153276231e4208803b01f244dc359803f063a08dc016888101ae31ca01dc35b0cd21224298402da762002463c84111006006c97b92f11a01002e6ec80808013001c01f800d0e56251c7828c730176040c016803b001601e4004807d19d2313c0d2407d8e56003400480071a1e435c361865308c211741be957300fa15cc33f82530ecd01f631486eb0cfa0a3c6008218801700ec3958f05128e054c5af84dd01be002c6784079807602ec3958f05128e0034361803f00f210646749431276e4cac32981070a0a11d41d680db051501e601d872b18e600343618007007e01e43298c6d000e202422e8cab0516141414680da80f300ec01680bb02061cac63986cd000e4ddc8db81a4807700b405d872b18e63c144a3800d0d86001c01f8579066210cc38a80bd203a00ec06280e90a1e1474ab9846f00f201f43b483ad18c503a600380e9189e46dc3ad40e9832e1d5c06ec3a7074a0ae410681f30be1031600386c30e5631cc05d802d001a15e41988715086602f401d8f05083a15cc329845f0a620ee40ac85db032e0d4c15c8569074d02f639589470d8610644349431077e071413c876f18ce065a01dcf0500761074231845f0a62004403c815902e6011201dc103007600448db8091812208bc06281af045502466128091017a067411440bd8e8e10fc646409183460664547403b8206313c14d402d8176040c3958c731e0a251c00686cd000e00fc32a865f007615e4198859910de10cc38a883b08de359c05e850f265620cc0cb81a1020a1cfc5c782b9081608cc161802d013500ee32f865501761cac6398947001a1b0c0038ce901be03748de847125120cb401d809081bf1cac36686c302a60fbc0b440dd8206001c0048d0f04060a0430691b714c2332a05dd4d10e56021482d94bd1a86251c782842910c631cc00686cd0d8600fc20c853102a6037406f8009070e0a1497d40859a8600342a78579010a02ea06fc03f001a350c214872b128e3c1443180dd090618fc3618ca50cfa3cdc2e685e30e8202ec2bc40dd8c7e020c41983a70d1211ea06dc6890641035e2c78963109903362278040818b37b464c843f1bdd02a6ab980fd208900e601c8f05128e003401f800704c202a40818d43010a02ec2bc94bd16be026205dc429090618fc375942f0df65344ab393c2810b10a46a184830c7e251c01f901d038a0f3c1e484db0a621b0c0a980990af20cc4437942f10e202140ec803c8133120c82d85e3237a0262054c03918e6001c4a3800d007e10ec054863b203a071420c8c4727ca21a42988153017603142bc8c0b18d9031601f8039128e02a431d81c5087640746238869017610642988153221a0034003826118e63c1437580c5100a176c80b83a5019a065c39a86c308d22e6a066c00708fa3652062c6eb0af902ee37688d716660ca2054c43b001a00e400382610a2250c42ea83c10c6202ec054880104c6172c24c88a6817700e46398511078237ec182800d000e098474f86990b56173c16082630b761a8c07684992a2603142ba87bd04fe1f1434d878f1b9902a62bc8e9e807300342888b43016623cc08185630072171201fc6d1000900e684a85d4805f187433040058da6001433482430c3e02a480e8c790d9600e40af80df2a7a040c5a380db109e47fc45b803f0d160cdc4308ead1d6e3a847028e311b4e3134066802e807f4fac2374005815231e4365803902be037c369841d000a14c4729857b0e4e162c19c833d047208fc68d8eb71d4238144308705007e34dc20380ba8073057c06f86d3015200e420e80050a62394c2bd87270b160ce419e8239047e3adc7508e050262047c01f8d37080e348c05dcca1283d00e60548038801b003498940a98d96057c20c8531168602a4a1840398da619a430f953d02062d1c06d8c4e806f1ad400a400d801a00e401b80d70741003601c800d0d5a1c7c01b80bb09fa1b540358430817716fc38f904704e20c1c08180e90446013c3568845115a2b1405d86fd103e1efc56890b915bd02ee2df85c4809f26bc2e240398e3e00e48238264807300dc01c871f0b7e0e8400c92c106821ab400a86d8801b1c7c01b80390b7e0c1c08180bb01ae013c00640d78e3e00e42df839d00320054158837929fe005c46c888906d502ee01b803926c60c1c0818a750a9e211405d86e30b9e2b4c5738a47048a1aac24e909f0b56436205dc0390b7e2b72027c22315b900de01c85bf07060e6c1cf80070e3e4d8c13d854f006e040c02793630a9e00e413d85bf060a2a6454b82070c66451a027c103009e059430287e11f7a02ec13f82ab096d02ee21386330c4d013e2e28743148901065a381028033005400c8039017500660278019002a01049b180d70206018c1b783790bad013e0208019158e)) (q (ReplayFast.packedGroup 6 0x120c0ab802b00e640742fa8ffd075e0cfc1264045808a01cc01d80e3020618d40ce863b038a40742fa83bb276e4cac886815502c207040ab842700c611dc1b7806508810586039901d07aa008c0e2863b00e2009430680d9166604d40b0415580e2056c0aa8b1f281608cc1948b3308aa05f4202423381c607040ac8215a24a035a0cec10302a300ec09bc0d701c618d4908881f0f7e03b485c80da808b01c403d8073007631e402285ed04660f740a88271026e067403188c72b1a234c7028eb108b6100c32e845f08c6160c1ff898b1ca633dc5b190c6833b4d643bc8155042a08dc1b782ed03ce1ad40ce42379cf605f475a94b301f108ce31f84831f8610a43af84471e521d2a0a8c04506760cfc0ad8151045f00ec463958d01f2193c2a0840482a331e401d86c9118e563422d80f90c9e00042a5404580761b743ca833f02b656340a8815b100601ac01d8063008a0dbc00388c708c6164203dcc79038a40742fa84db0dba01ec029857c83b731e42fa81c50c761ac41f385b90dae076c16d92df03e108ae2468113031d031e00a83570032054c063848f1f8a03e433b8eb4802f1ac400b804a82771bac09d42298c52095c0ec8481104d06e6352856a831b109c3708553116a24cc1f5818d04a20be20b3ca330bf1042e3ff89ae81d317a40b380e881c30cec19c80e100b60f34a6840e1814a50fa069c33b0d9e17fc07080d32a4503863678c790676211c2fa86d30d6615ec08580e1118d042e369810b128a060407c409983720702006c00d0131089e00683f4844b00341a64223801a0fb210ec00d04b5086e00683908433003416b4215801a0902108c00d057d083e0068a80841b00342784207801a0ef2101c00d0ddd0606006818083fb00342d141f9801a1ec20f5c00d0899079e00685fc8127003404941c9801a2e9a041c00d010503d600680f48383003457241bd801a14e2028c00d00a1048e00681228363003444c41af801a405a0d4c00d0665069e00684f6834b003427541a3801a09ca0a5c00d0295031e00680c683430034108419d801a1a9a0cbc00d0a05065600681c882df00344374169801a198a0b3c00d05690596006883280c70034031415d801a0e120acc00d12b1055e00694da82a700348b0413f801a4462099c00d203104c60068af6823f003453e4115801a0ea2086c00d0745041600683a481fb00341d340f9801a15e207bc00d154503b60068ada81d3003416240e3801a0b0206fc00d149d037600689f681b7003457940d7801a2b3a069c63f10aa1544248866680bf017c31940cb900a3cdc8f683370d6618fc0de832b01ee173425482890a2e06a2062c00d069a00ea05ec00d00760a744d740af901205f40dd4097801a2892046c4972a5a1e842ef881f139a488203ed43107b60f7494590930e3500ee01d800d15da001c03e838f012e05cc54d407d801a173c0468a470d2e2bb40578ac700fa02f433c897b097a09347be8ae880fb0034576807d0d4a1a8453a903f15d102f6006808d148e2a6c15486250b9e1a5c9c48aec815f0034003808d148e2bb403e8283015e515454d903f0dfe0aec574813f02c6191c350854f0f3e0d22057c00d0dd602bc1de80e70d6a0d443e540af801a29d40468a4715da173c4978a9a811b3b8c00680af158e01f4a138a9b15da001c1c786eb0b9e059c05e86b3100a40fc256866515d215a441c860b1056023408140bd801a02bc5638ad309322bb4351800702ce173c34a807d284e2a6c1c786eb0dbe29d41d28121055a452457486af08122c243e38b89101502be006807d284e2a6c5768007071e0b0c37584b3094213c4911811709a6058c20c842f0a561d24402885515a629d41d28121055a1844693810d1afd01f600680af148e287457685cf0076200403e40af801a28745768007015e2b4c123882b0e5a173c76d89ee816f00344008ba2815f3b8c01d407d80fa2a6a046c72d0df9021635985f506e22dd401f86d680fb2cec4f740478a3e44ba01dc00d15da2b7401d85cf000e01f416685eb001a00ec0238ac713de0b3400c92c10af2298452385d7020648c457381f903ce38740c4943e80fb003402380190af20de41ab805703a63f140698414808f011c0038add15360e3c0b28ad30f3a19943ec403b80762b1c02385cf000e01f416685eb15b901f6003807d15ba126ca318a9a80fb1ac42f08807092e058c56e869513de51dc29b4047801a2bb201dc00d0a3e2da45768007008e00ec3128047000e00ec56e8ed9153500ee006849f0d621a442f08061151a0e0427d803b150e28dc08185610ab21a5c3924047893e1ac403e86ed0bc21f2c15e8061008e02060e285f519de53c203eca9b000e127c56e807d225e003418986251db101f65b4800d148e24bc5764079a32a3d4484e403b8c6e2782006d3630aee003200bc0d1002e201a016c6351466454200dc00900f2350c1ad801b007e0034016803b1e0a14c40ac807d010205cc9f540819a860e9c1d280b7051a1acc05386b7064101f6004807906b600b401d8531026e003401f801514c215e41d383a51c02397c728827105ea032c3c1403b801a02cc2978489002a4064014402d801201e400d8007005a02cc29784890b4a005401d88ff0eb60d0c605932c805b003400480792636350c1ad801b007e251c782802d0a62) (ReplayFast.packedGroup 6 0x214a348edf01ee06bc1854085823e001c01d80ed024202c406b8207028a06bc0828d92808b001c071880101ee01140818085023e3eec06e4085802e009401d86b30276071c03dc00901b204da022c017100203dc375800701c618fc77185e529a250fc0de80dd0496029431b90c11f76208408f877b0d6604ec402826b0012011427a405381c61a4c34a80db01ae40740e281ed023a083201cc00702ce206476191771416287c50b832313b1009e9ca8a7713c229bc00dca7f064628d200bc01b004e014c00d80171dc600e406981030c6a00ec0b986b500ee5054233836f02de153c0e194ff031218ec2c486a908ee0332029c01b002e33440b98027836203f4749401b802e009c03d801b094205cc0f484d28037005c03d817102e6009c069801b000e03349e891b702f636e468a82030ed9006e243801700f6001c0b986eb1dc60994029808509ba2cb400d8684810b4d640d4916f035e3a4a03dc01708663b8c0699415000e01ec231846726921daa03dc0171dc652cc340868f000e1014a0a8cd1004e034c08184330dd601ec32885ff06862cbc845846f120a46dc5a68091003608ba03dc0171dc652cc6688084804f005c069802719a2101431d81b6804f005c069803b02e6009c14f82a100f603d431d865101822354075854f237a056c132814f19fa488a0adc03b07ba50c403981d32b1903d621986eb0ffa111cab285c880f7009c150829f002e001c0b98ee301ea10cc37580d3090e195c41487fd02ca1d9c2a0816107ba071403d836304022e6a013c01702da05c40ad81690b821ff40134169890e005c0b98ee301ea034c2a283b308c6058498d83dc82c3122c00380171dc61bac0c082d909ba50d483081051735056e00b80d31dc605c40ad83bb007219a433385df0b8618ec7298cbd0cea0c44718415b94b6313c9e88b211209034e31f860b1f865344a1f95230502094cab385c90809005e00b803b01a607220abd19511ee20640e08a9905ca286a0aac0c5000d02f66b6917510561cb431986f6802f00e400b8d6d0076001c0d381c90d623ee442581e7017a040c85588191d863eb45778ae109ce2b2a05ec6b1109631e40158358802f072405e801722de05460d781051d2502f663c80390076001c0d381c90d6201fc0a8884b1cf6005c06789c9037a040405e89af0b02233c34a892b07f629920a8c6b100fe3ee44258e7b02ce079c929855e829f001c75a82d50d0a118c8db84a32b19001603f8004807331e401c803b029e200c32283590bea03e4069802a829f00ec0a780d30072053c7dc81030076038c2e2836719f206420a7c03901f2084475a4129a96e04549e782b71b91049607186a30076155c24e90b50fb61f2427283df0fbe20c4ab9859a810b04940028b8080730214071803b04fe04a40c88ee304c60fcc01c8499040a45bc0a4c3670aea191c3eb80068253021413f88010dd61284402857501d213cc131803b000e04140cd40858586021413240d387ce41cc069830c810b16ec01d8173025215d415d8679056e064408180850baa0bfc3f987c3029d04a60b982c30076052409485d50c76076c20f8cd101c60d9c3238263007606441f98b5b000d052615382f502e6038c90a881d1f3e09f413181690322161c1b341298076040c09487f30f8605240c8814fa17251a4131414982e63342094c1730b760bfc093ccd10321022e071855d0e122424325821306cd020e3ad8595037501ae2f2810280cb22bc0c585f08093012407185f50d9a177c06d86750776019488980df12e20372032c72b01c617d406d85df0cea0eec36686590c9a035ca968103008a10a422880a5108d0126395803b0bda17d436685df0092020c032806b060a10dc003406b8e5600ec2a985ed0bea1b3432c85df00d60abc093808b222e206476181af1165049e395803b222609241dd81030cea540c3ff406b8e5600ec36785f50d9a01ac08b911305de552c0ec85c3284244ba035c5530bda17d4035808b95de33fc564406b8aa617b42ef91170b7a20640f28ec300d63eb408191251595020e1a385c515be2b8450d864914e607ec88b406b8bba10aa032c0490e5600ec36086cf0c0217d415883790bc20bac24b954b273a146c94140498bda17d42ef80650e5600ec2a980491392091437988191d863eb45778a4b12e227ca032c5c515be29144b889ec809317542dd827f0e72166a022c0451dc601140398065020601240ad814f29a201ac2fa94f080d74a2c1ec871a8093019408180490906563401d4049808a019408184290092013404180d90252079a024c1c1008a00ec0328103000e10a424184d700d6038c024846f0116089408184830c7e0f840d88c35186e05245de408b8c7e1bb438083e08093011401d806502060124003850108d62e6a024c4830c7e1ac4a5e905b0a12049c2da808b0f4a09640ee825303c23d0c086815d00910196071803b0382001c2aa8214808b00ec032810304660114032810302a210cc37580730c76071480e832907aa007c0ec80710afa0d5c12e4065808a01ac31f848308520194375942d0c1619e43b881c502e9019602284830c7e00ec07c93df20b6142430d8278808b00ec07180450c7e22e42418065000e055411281c082ab18fca16817b1025019602284830c7e0194a1688130306018a032c0450852))) (q (q (ReplayFast.packedGroup 6 0x3b5c0c884a103f2488c0b18057054a0c141a785ba801300040048191008a001c338806710563b5c0fc81630ac900260008173024d000600b8025008a00ec0048001004600f4081801b00a60144a2a805f105a00d432584b680bf0adc02980450076155c24c85130d461acc3df87c9217213947c383df023655cc19085ef038a1752029c0450076155c35186950c6a0a548a88423054a0e0c3e4885f24c9014600482b9004500f633c82b8803712cc00b80250876006c04b82630d2a00f456a401b8046000435984b30dd6006c0e288cb04da319a00dcad504c6014400d80010012014c003405180360142029c2f5008a547440c8ec322ee3eb40298a0d207e295a029c03b008a283c2108a9680a3153c2a3403d87820232011c4b300021acc00d802300121bac02f80651ce2048c08c40238036005c00086b3096600940118ef1095a014404240238966005c0128023012e4baa011c0170966009400086b3004600f4028c0650a1500f6a1892412815008e9959573002e009437583bf119601bc0398075082e0c041ed8023025e11bc225831e805b025c465401b8012011401d81730c66001c2ad802d1cee00b400d80010d6612cc2a180650a16018c94586e702f650bc23783dd24f202d4a8b402d82e6002415c401b82e6002415c800902e618cc2598065034639c2000c0090036005c01284b3000212b401e8085008a00ec00381af0ab60194a688069020600b4029401b802e00942598001095a00f4042868f0012011401d81730e9a0e0c0288103000e04fc2ad836f003501460b986eb085a4b6ca9e80770bcd00f60008681001212cc00b80250dd640740e280970a160f3c3828b2d00f607642f2400180121bac000863b08660ca43a0848300a2040a000c001035e0e0c0734001802e1bac01e87ef054a01142f68a830bbe0024259803b000205cc89084e30206153c0168a53105e406c80681e3033e161c0d54001808a005c01e85ed15061bac3f786c10bfe196432685df001212cc01d8949086611b4003854f0002294c778882f105a040c80d87c9005a40340384067966e00ea02bc6c305b900f601e8105035e002431982b91cd500f62598017004a00f4032940a807b44840818173001212cc022803b007a0dbc02b825506da001c1c1855b0037014c30c802d14ee2784351801a80a700ec022855b0372014a02bc03b2242040c00484b3008a001c2ad803903720864029c70d105e20b480d87c900e2172c8b1403d82e604fa004c017004a1bac029803d100a00241588379284e024c41287ef00ae132a004c0170dd600f4402803b0966014c0338103008a001c0d780090ab601a4386882d10561efc3e4872d0f4213fc03890b9012101c653b80b1035501a634f8a830bda053201ec4b3002e009401e865900e100f601e80530966019c9758103100200ec2598017035e041400489b701fe061403440718012488201ec4b300a6005c34080250dd600ec01e806504d201c4817916d2746061c17986b909f2077405b407184d212bc34086eb03b2165c27c925d0d720bca032c009002d00f6032801705ea1a04061806725d612b43478103058600943b3803d0b92085c0388143205e45b42ee8187019a1b3478285310a1e2f741fc841d0e6e13140a3832f0f2202fc32a883d080102fe05f8f47113a3132066c0250dd6504413484f90cb61ddc42340c38c02251c0614071aa9607cc4a3922080cb005c40084af0d021a3c033802500ca3cc48f68321019a07cc038812e819b1a043478321236e00740ec93d10405019e00b80250dd618fc216880100ce03343598805095a16dc01e80650ada1dc2066c801002e00ec0668ef1035e04140048483287e05ec4db40cd802e009425694d1010b106c9e1922080a712cc00b8025203a17d40e2850703de014c0288103079e0f2427485c9095e48840798449165a08aa028d01d077612cc022843b265655cc042826315ae024434a904d0a9e0e0c7cb8050810b011401d85570109025e2fa901d095a4f94910409184c6075456b4085808a2a0c01d8513093202140a48044810b1a541f2911e80f712b4257910d0b9211240c74053802e07140f785f50a0e407431d80250dd61acc40280d9095a12bc20c93e5007a1724596844904565262022c0e3002e00ec0038045009207040d38053010a1bb406e807b01be0ddc0488103032e429c06b80ed0a3e1ac43e582bd0c12020406d409180f6037c01d8045002e01240e08007034e014c07180dd229620647c788210ef60244918847901b5024607180df06ee18dc06b81a51d8a185c2418ef280f700ec02280170092070400381a700a6038c04280dd229620647c7863700f6040c1bc831902a6058c952947301da018406b4085807601140e0800701c6089407b8227012e2c5c40c407b802e011402481c10076001c0d3805301c642ac21390a7103203b47c7853d22aa03da029c0e30cde1a4c34a869701b6035c06f90a9038a07b408b810300f20dbc0de918d039a12c40a9404581c6011434b805301bd011637580e3008a037c03d81030bca120ca688679037a03743a083bb0696036a03dc04501be005c012800701c600ec855881f010a3b8c076809101ee081c03d409181c61b7c1548221012e40fc06e8131087a1a740b18cd101ad021607190ab103e1f2431a804501be) (ReplayFast.packedGroup 6 0x3e01d8045000e005c2ba9395105a1e34006800b0b8a1fac3ef86a50092000400486ed0d620b0c15386130322147c6998061094a1f2c0fb83270f52040c15e896d0bb20c0c78b82e7010233bc2358199035a172c673400d800e01140048001001a16ec3588383009609fc1cb81cb046212da006c01700021ac4004838300960114005803b001e040c03080070ab60e5c00682d30ace17ac50b400f800e005c00086b100120e0c0258045001600ec2ad8397001a0b4c2cf814b0d22285a006c3471189002600080090026006c007800c8037004c0d7400d80760004004800d008a006c2a988b3105642f417086bd0201006e00689af0026011400d8a9914e6286c16389ec802700240008017038e012419b8b3d244e0abc17582ed08fe34cc7dc8012801b002400080171f7200340e38337055e0124699847f167a0bb417592270027009400985230a4a1ac442a8229005a219424580b5004e1252016c5250a46215457d806d046a50c42778290804f122c09982ce804b0cdc23f85230a4a2cf47dc8d3d10aa004e07e892c801b005c000800901d2004c01285251dc6012469e852310aa01fc36886bd085218fc3588211025a3f140068afb03be4f7c344867f04350036241842915120a5c0064025802e000477180491a7a120c01d94f1009a47044db401380020024007810301d21ac4022803b020a004c61d82dd092e24cc2e240138002002434780470d1e1a2400b80010012003c082810301d23ee43588045007616ec31c80250026021c2fd818d0b89009600b80010012003c347868900921ac460587a300fa071416f82db104e1b6c292894c801f1ac43468edf0ae20acc2e483f1094d00260038633001e009c01d80450ab6000400b8009004a28e434b802d1a662a5430c917114ca20647618fad22ee2a7c81f8a12805b17d42f68a9d153e18bc69d4009801e002454c400f804e002401d80450ab600041c786330f2e0dcc00781631032465408192131489009e00480238b8a002e77180008013002418280450c663b62004c009035e14cc01d80450ab6031449588b30ffe284c4158103017a1cb491891171539002600b8533009200ec022855b00020024062892b0362284c3ff80bd0206038469940098076011421b830480030114004800b0046001c0168001020a098c18282fd1db209fc1b7921c800300ec0058023008a001c338802d0fd61f7c013800101f20e3461f8263060a10d417e8b45020609fc0658574804f000407c80270d76040a013c00b004601140038671000200ec0138755005b000400585c4804f10e425f84568047002c0048001008a00ec13185c50d46008c25b8007004e022c9ca8574804f1714131849d0dc220b44158f6d086a08ec08185752462031c2ea8d7904fd008e022800b04c61a8c00080150dda00ec1c680090c961c244158f6d086a040c31f84830bca526412c85ac8017002400b80010092011401d800b004600540ac8ad1068e286c4f686a30c961c24415872d1db6291408b8379282207342bf8092804700ec013810300160004022801715a20d1c011810b02ad009e0058001135e002400b923100160004022834714362a6482b8ade80470d1c04c400b8012000402280230206009c00d802d02ba038401a83fd001500d61b780590c6500b601680010076011400b8049004e006c01181030c7e154c4598c3b10560b842418d3d287e17941b79499014a18cc9e78a30805b000401d8045002e0124013801b0012008c08192310aa60e0c08687eb11660bd4070882b08fe1cb4288911715aa1a8c02a40278076011401181030aa6009c1c183c30059009e0118103004e00b600080f90d75009e01d80450aa600b2011c0450076154c8528f5d0e12192c3ff83831f5a008c0138a21005b468c16940278002005c01d80450ffe008c00a86ed0706154c852843b00120124ab986af208a009c36d80c1005a135424b809c805b01e4765836f06d24a0c02e85e10489009e35784a5208a18ec80e81c50796075c1f440238002006c0d840098002011401d80090206008c0ac80271b023d742cf90a51d963eb43498acb15921abc0834027807600040ac80230012040c0228017158a2b441a38a1b0f421a8c90f4023800200ec004810304c60fcc09285c48037005c0aa8346801754bc54b4009802e0004024803b090634f407c85090bc5000600481030cf2005c0048103001610b400086eb007602ec24185e5287e0294080801b0a962074340850b02e9006e0c1817b07a5002e375801709420604a1f92191a861794295852900ae028c0f0808e801300ec004801b00460a0c8ca88191d86002c022800703fa07e40c0800f22ee3eb40b8816d0a52284c54f903f041202a2011c01b0942005c0058001004a1bac1618117244620143668105035e3a4472b87591a7d006e0058009000201140038141020200ec8ca88191d86003c0338aa48017002421d8017004a081c00586b31002515415b801b00760114003855b0071006e375802c8017081c00480071002002c12a801b0c76183200dc03b008a059c40f88190f7e3b0c013400b80760114003855b1002081c0b98009087600e408a863b203a17d40e292812a924cac0f881350dca4b04005400984c6002440080090002006c359813b0321006e0228001002e1bac07480671056)) (q (ReplayFast.packedGroup 5 0x238417140058006001c06f8561072e04e2001c0070032000400680030e5619a2001c00100460b0c004800303a200740c382b900360a8c11e8dbb003e1674002401f8002000c0e880090586007415c86ed0046006c0c382a3047a36ec32a83e10b2a05f40df81b2800b000400280030586007415c835303a2008c00d944f054608f46a0820b00ea1bb432a859507c218b40958bf8803b00040028003001207440e780230586007c01282d1047a009c9bf82a30b2a007401080b3269a09bc79c81770c66330c6df8287036a342a012c001000a148497b401f8002124c442865f047a398c1648e7a803728f49a64003801a001400085211686000c29792f7232600c49d840098002003439585210006088c01f400580020b0c004801b0032002c00f85a702be088c0028308803f00042e3810880370004004801907550026006800b0012006433440098002122400080090046006c01280d50016003413b802f0c3e0a6422995350206515c18d8287237a03f407d8129017201d410f92e9041e007c1eb83f7098a026c1bf8951189a04f401581870e6e46ec629402b8012003460e84cd01920d12012c27504ce0c6a00dc01b00161db200dc001004a008c161801b0056165404180b3015e05e416892f526fe237c8128c00803700040e780250b261c9c05781bb047a006a015c0250056003413b802d02fa1daa016c02305860b440bc81f525fa18ca015c2c3004f00040e781d110e6425a012c001001a009401385930b2a19a2013c001001a009405781bb02f20c3c2ce9376804b2024000800d004a16342c58668804b000400680028047000400685210006008c05980148047008c16182b88047000400680030a4200dc3958150803705e416840198912000200bc0b30001004e24e8534801f2d0c000400d801a002c000800f039e0744423400f800202cc0ff8018801b0b0c132800b8e560002004c57b0003005c00580490002002437686b100260d1c006837900960ac440385e1022a137c10e816b0952504419b85d3063221042d4400d808a002c0098017068e286c325800f13da18dc0068a4502221a5c76d90f7072620643508a731d862b840d091748027003c00680010012011401d85530ffe22cc081882b0fd2018485e82e102c627a41bb88071481003e00680170016012400486ed0002011401d8211001e1a4401187eb00261f7c0c89167116a16cc0b18103084a466c31f84831a7a179430d8741005611ba009c00900021ac42f08497100e1bb40258361001a011401d893300d5003e0058211001a002437680010d62011401d85c50fd61f7c007827f0562201c26f81630cf5) (q (ReplayFast.packedGroup 4 0x29c6dc81d101a2001c1018514800f0004003800b001e2dac05381d10b4e000c0688db9236e002414981b1001a043c0bf85a525ce0042006c00b1b720a4c3348003055e003c002836f22e60bc42e1822d001a1afc1928c45019d003601f80ad09a50026000800b0006148400481eb01a200542474009801a0024000800d11e6000418285bb049e148413184ed000620dc0c8858511ce003c08180050baa02cc25c804e801b06f400240098012000400280b3135d0026000800f020618d40018837012a00140048101000a0dd434a89e10002003c081800b055a1a941c480430a9e122412f40098002003c0818427000620dc2908a97152a157400987dd0f6623cc2f98442800b003c00080b30002000c41b800501ae14840ca8196800b001c0008003106e14843958103002e06540068005001217dc5688ac511e63c2456f886d14e5003600080030a42005c0ca800d106e0c1427085c4801b0004395837906ae03440e885b0801300042908103002e000c41b85c711e60f740048ac5158600cc5644009800617ac54c8adf06f23b3a002c0010e5631e40018837070614ec1ca86030bd629ca001c00116860004001800501be09fc081872b0a42088c5218d6d07c602cc52240058006276c06f800704fe0dbc31985a1001e040c0028a0b269a) (ReplayFast.packedGroup 3 0x1091200040058003091e169a001c00100120034001800506de003c008811310aa001c0058521006e027c0c984bb0a2a05740868e92802300045e7884d111900362e380008013000424480070016000c0048683001e0004081883729fa3bac5a340098002002c3348003000a0dbc077800700120d6c42680d1001a03940c980890166228a006c0ef00b603c41d840098002002c3348003000a0dbc07785a7039e0744242800f00160104003c001000600141b78009066a0abc007800703be171c05540078002122400380a1000600141b78009066a002c01440078002003c8db8009001600141b7800316d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29962 : (runProg 6 (evenMask 217) (s29962,get4 s29962 0) p29962).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [2] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h86 h96 h103 h110 h120 h122 h124
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u39 := (R u103 Z1977 103)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u103 Z2835 103) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s29962 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3803,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z940,(R Z5164 u86 86),Z940,Z940⟩,⟨(R u4 Z1828 4),(R Z6446 u64 64),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R (R Z7483 u46 46) u110 110),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u65 Z202 65),Z4258,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1158,Z5472,Z1158,Z1158⟩,⟨(R u103 Z2058 103),Z6716,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨(R u121 Z2937 121),Z7782,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z436,(R (R Z4463 u32 32) u96 96),Z436,Z436⟩,⟨Z1361,Z5692,Z1361,Z1361⟩,⟨Z2233,(R (R Z6978 u46 46) u110 110),Z2233,Z2233⟩,(R Z3206 u122 122)⟩,⟨⟨(R u78 Z684 78),(R (R Z4913 u79 79) u86 86),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R (R Z1548 u86 86) u96 96),Z6178,(R (R Z1548 u86 86) u96 96),(R (R Z1548 u86 86) u96 96)⟩,⟨Z2463,(R (R Z7234 u46 46) u110 110),Z2463,Z2463⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3877,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u4 Z973 4),(R (R Z5242 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u68 Z1864 68),Z6534,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2741 117),Z7536,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z256 78),(R (R Z4318 u32 32) u96 96),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u120 Z1218 120),(R (R Z5519 u32 32) u96 96),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u121 Z2115 121),Z6798,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3010 57),(R (R (R Z7814 u46 46) u64 64) u110 110),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z512,Z4512,Z512,Z512⟩,⟨Z1391,Z5827,Z1391,Z1391⟩,⟨(R u124 Z2274 124),(R Z7035 u64 64),(R u124 Z2274 124),(R u124 Z2274 124)⟩,(R u124 Z3296 124)⟩,⟨⟨Z710,(R (R (R Z4982 u32 32) u79 79) u96 96),Z710,Z710⟩,⟨(R (R Z1600 u79 79) u96 96),Z6250,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R Z2502 u110 110),(R (R Z7279 u46 46) u110 110),(R Z2502 u110 110),(R Z2502 u110 110)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z4086 u79 79),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1012 68),(R (R Z5342 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1945 u46 46),Z6594,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2784 117),(R (R (R Z7629 u46 46) u64 64) u110 110),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4384,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1282,(R (R Z5597 u32 32) u96 96),Z1282,Z1282⟩,⟨(R Z2161 u46 46),Z6886,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u124 Z3083 124)⟩,⟨⟨(R u4 Z557 4),Z4596,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1441 u96 96),Z6018,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2334,Z7142,Z2334,Z2334⟩,Z3373⟩,⟨⟨Z728,(R Z5021 u79 79),Z728,Z728⟩,⟨Z1729,Z6322,Z1729,Z1729⟩,⟨Z2598,Z7359,Z2598,Z2598⟩,Z3712⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4138 u32 32) u86 86) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1088,Z5407,Z1088,Z1088⟩,⟨(R u103 Z2010 103),(R (R Z6658 u46 46) u110 110),(R u103 Z2010 103),(R u103 Z2010 103)⟩,⟨(R u120 (R Z2906 u119 119) 120),(R (R Z7728 u46 46) u110 110),(R u120 (R Z2906 u119 119) 120),(R u120 (R Z2906 u119 119) 120)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4434 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1322,(R (R Z5627 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2198,(R (R Z6928 u46 46) u110 110),Z2198,Z2198⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z595,Z4648,Z595,Z595⟩,⟨Z1487,Z6094,Z1487,Z1487⟩,⟨Z2417,Z7190,Z2417,Z2417⟩,Z3445⟩,⟨⟨(R u65 Z854 65),(R (R (R Z5089 u32 32) u86 86) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1773,Z6382,Z1773,Z1773⟩,⟨Z2669,Z7435,Z2669,Z2669⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z950,(R Z5192 u86 86),Z950,Z950⟩,⟨(R u4 Z1836 4),Z6470,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2725 53),Z7501,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z212 65),Z4274,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1167,Z5487,Z1167,Z1167⟩,⟨(R u120 (R u103 Z2064 103) 120),Z6748,(R u120 (R u103 Z2064 103) 120),(R u120 (R u103 Z2064 103) 120)⟩,⟨(R u121 Z2941 121),(R (R Z7787 u46 46) u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4467 u32 32) u96 96),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1370,Z5769,Z1370,Z1370⟩,⟨Z2238,Z6992,Z2238,Z2238⟩,(R Z3232 u64 64)⟩,⟨⟨(R u78 Z692 78),(R (R (R Z4939 u32 32) u79 79) u96 96),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1566,Z6197,Z1566,Z1566⟩,⟨(R (R Z2478 u46 46) u64 64),Z7248,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3568⟩⟩,⟨⟨⟨Z35,Z3881,Z35,Z35⟩,⟨(R u4 Z982 4),Z5276,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 (R u103 Z1900 103) 117),Z6550,(R u117 (R u103 Z1900 103) 117),(R u117 (R u103 Z1900 103) 117)⟩,⟨(R u117 Z2750 117),(R (R Z7553 u46 46) u110 110),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z281,Z4338,Z281,Z281⟩,⟨(R u57 Z1242 57),Z5549,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 Z2123 121),Z6823,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3014 57),(R (R Z7837 u46 46) u110 110),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z529,Z4564,Z529,Z529⟩,⟨Z1396,Z5855,Z1396,Z1396⟩,⟨(R u124 Z2282 124),Z7048,(R u124 Z2282 124),(R u124 Z2282 124)⟩,(R u120 Z3304 120)⟩,⟨⟨Z714,(R (R (R Z4986 u32 32) u79 79) u96 96),Z714,Z714⟩,⟨(R (R Z1604 u79 79) u96 96),Z6270,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2507,(R Z7291 u64 64),Z2507,Z2507⟩,Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4096 u79 79),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1018,(R (R Z5346 u32 32) u96 96),Z1018,Z1018⟩,⟨Z1963,Z6606,Z1963,Z1963⟩,⟨(R u53 Z2819 53),(R (R Z7648 u46 46) u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4398,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1299,(R (R Z5611 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2171,Z6902,Z2171,Z2171⟩,(R u124 Z3087 124)⟩,⟨⟨(R u4 Z564 4),Z4614,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1470,Z6034,Z1470,Z1470⟩,⟨(R Z2345 u110 110),(R (R Z7163 u46 46) u110 110),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3382⟩,⟨⟨(R Z780 u14 14),(R Z5030 u79 79),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1744,(R (R Z6336 u46 46) u110 110),Z1744,Z1744⟩,⟨(R Z2608 u122 122),Z7367,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4166 u86 86),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1098,Z5423,Z1098,Z1098⟩,⟨(R u103 Z2018 103),(R Z6670 u64 64),(R u103 Z2018 103),(R u103 Z2018 103)⟩,⟨(R u120 (R Z2910 u119 119) 120),Z7736,(R u120 (R Z2910 u119 119) 120),(R u120 (R Z2910 u119 119) 120)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4440 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1331,(R (R Z5633 u32 32) u96 96),Z1331,Z1331⟩,⟨Z2216,Z6934,Z2216,Z2216⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨(R Z621 u14 14),Z4668,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨Z1497,Z6114,Z1497,Z1497⟩,⟨Z2430,Z7194,Z2430,Z2430⟩,Z3469⟩,⟨⟨Z885,(R (R (R Z5117 u32 32) u86 86) u96 96),Z885,Z885⟩,⟨(R Z1790 u39 39),(R Z6398 u64 64),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨(R u120 Z2693 120),(R (R Z7449 u46 46) u110 110),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3854,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z958,Z5220,Z958,Z958⟩,⟨(R u68 Z1851 68),(R Z6490 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2729 53),(R Z7511 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z219 65),Z4292,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R Z1178 u119 119),Z5508,(R Z1178 u119 119),(R Z1178 u119 119)⟩,⟨(R u120 Z2072 120),Z6764,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R (R u121 Z2945 121) u122 122),(R (R Z7792 u46 46) u110 110),(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R u78 Z473 78),Z4480,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1375,Z5800,Z1375,Z1375⟩,⟨Z2242,(R (R Z7005 u46 46) u110 110),Z2242,Z2242⟩,Z3237⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R (R (R Z4953 u32 32) u79 79) u96 96),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1570,Z6214,Z1570,Z1570⟩,⟨Z2488,Z7259,Z2488,Z2488⟩,Z3585⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3885,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z5314 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 (R u103 Z1909 103) 117),(R Z6566 u64 64),(R u117 (R u103 Z1909 103) 117),(R u117 (R u103 Z1909 103) 117)⟩,⟨(R u53 Z2759 53),(R (R (R Z7563 u46 46) u64 64) u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R Z306 u39 39),Z4366,(R Z306 u39 39),(R Z306 u39 39)⟩,⟨(R u121 Z1268 121),Z5586,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2131,Z6839,Z2131,Z2131⟩,⟨(R u124 (R u121 Z3028 121) 124),(R (R (R Z7845 u46 46) u64 64) u110 110),(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩,⟨⟨Z543,Z4572,Z543,Z543⟩,⟨(R (R Z1419 u32 32) u60 60),Z5974,(R (R Z1419 u32 32) u60 60),(R (R Z1419 u32 32) u60 60)⟩,⟨Z2290,Z7073,Z2290,Z2290⟩,Z3341⟩,⟨⟨Z718,(R Z4994 u79 79),Z718,Z718⟩,⟨(R u65 Z1692 65),Z6294,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7301,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4114 u79 79),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1038 53),Z5362,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1973,(R Z6626 u64 64),Z1973,Z1973⟩,⟨(R u120 Z2898 120),(R (R Z7682 u46 46) u110 110),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u68 Z361 68),(R (R Z4421 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1305,(R (R Z5617 u32 32) u96 96),Z1305,Z1305⟩,⟨(R Z2186 u122 122),Z6911,(R Z2186 u122 122),(R Z2186 u122 122)⟩,(R u124 Z3097 124)⟩,⟨⟨(R u68 Z580 68),Z4622,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1474,Z6050,Z1474,Z1474⟩,⟨Z2402,Z7178,Z2402,Z2402⟩,Z3415⟩,⟨⟨(R u78 Z799 78),(R Z5040 u79 79),(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1752,Z6350,Z1752,Z1752⟩,⟨Z2623,(R (R Z7392 u46 46) u110 110),Z2623,Z2623⟩,Z3727⟩⟩,⟨⟨⟨(R u68 Z171 68),Z4190,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,(R (R Z5434 u32 32) u96 96),Z1129,Z1129⟩,⟨(R (R u103 Z2027 103) u119 119),(R (R Z6690 u46 46) u110 110),(R (R u103 Z2027 103) u119 119),(R (R u103 Z2027 103) u119 119)⟩,⟨(R u57 Z2918 57),(R (R Z7744 u46 46) u110 110),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4445 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1339 u122 122),(R (R Z5641 u32 32) u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2221,Z6940,Z2221,Z2221⟩,Z3176⟩,⟨⟨(R u78 Z634 78),Z4690,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1505,Z6142,Z1505,Z1505⟩,⟨(R u103 Z2438 103),Z7200,(R u103 Z2438 103),(R u103 Z2438 103)⟩,Z3495⟩,⟨⟨(R Z911 u86 86),(R (R (R Z5121 u32 32) u86 86) u96 96),(R Z911 u86 86),(R Z911 u86 86)⟩,⟨(R u103 Z1802 103),Z6414,(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u124 Z2700 124),Z7456,(R u124 Z2700 124),(R u124 Z2700 124)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3873,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z967,(R (R Z5238 u32 32) u96 96),Z967,Z967⟩,⟨(R u68 Z1859 68),Z6514,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2736 53),Z7522,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z249 u14 14),Z4310,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R Z1203 u32 32),(R (R Z5513 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u57 Z2086 57),Z6784,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2954 57),Z7797,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z490,Z4494,Z490,Z490⟩,⟨Z1386,Z5816,Z1386,Z1386⟩,⟨(R Z2267 u60 60),(R (R Z7012 u46 46) u110 110),(R Z2267 u60 60),(R Z2267 u60 60)⟩,(R Z3259 u119 119)⟩,⟨⟨Z706,(R Z4973 u79 79),Z706,Z706⟩,⟨Z1590,(R Z6230 u64 64),Z1590,Z1590⟩,⟨Z2498,(R Z7264 u64 64),Z2498,Z2498⟩,Z3593⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1004 68),(R (R Z5327 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u117 Z1917 117),(R (R Z6586 u46 46) u110 110),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2763 53),Z7602,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z328 u79 79),(R (R Z4372 u32 32) u96 96),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1276 121),(R (R Z5591 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2156,(R (R Z6859 u46 46) u110 110),Z2156,Z2156⟩,(R u121 Z3038 121)⟩,⟨⟨(R u4 Z548 4),Z4588,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u124 Z1429 124),Z5990,(R u124 Z1429 124),(R u124 Z1429 124)⟩,⟨(R Z2319 u46 46),(R (R Z7091 u46 46) u110 110),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3355⟩,⟨⟨Z722,(R Z5015 u79 79),Z722,Z722⟩,⟨Z1706,Z6310,Z1706,Z1706⟩,⟨Z2576,Z7317,Z2576,Z2576⟩,Z3691⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4122 u86 86),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 Z1067 117),Z5389,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u103 Z2004 103),Z6642,(R u103 Z2004 103),(R u103 Z2004 103)⟩,⟨(R u120 Z2902 120),Z7702,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z4430 u32 32) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1315,(R (R Z5623 u32 32) u96 96),Z1315,Z1315⟩,⟨Z2190,(R Z6916 u64 64),Z2190,Z2190⟩,(R u124 (R Z3101 u122 122) 124)⟩,⟨⟨(R u68 Z587 68),Z4630,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1479,Z6078,Z1479,Z1479⟩,⟨Z2408,(R (R Z7184 u46 46) u110 110),Z2408,Z2408⟩,Z3422⟩,⟨⟨(R u65 Z843 65),(R (R (R Z5060 u32 32) u86 86) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1762,Z6366,Z1762,Z1762⟩,⟨(R Z2660 u119 119),Z7408,(R Z2660 u119 119),(R Z2660 u119 119)⟩,Z3735⟩⟩,⟨⟨⟨Z175,Z4214,Z175,Z175⟩,⟨Z1146,(R (R Z5438 u32 32) u96 96),Z1146,Z1146⟩,⟨(R Z2052 u39 39),(R (R (R Z6700 u46 46) u64 64) u110 110),(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u57 Z2928 57),(R (R Z7764 u46 46) u110 110),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4450 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1347,(R (R Z5652 u32 32) u96 96),Z1347,Z1347⟩,⟨Z2225,(R Z6945 u64 64),Z2225,Z2225⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u78 Z679 78),Z4731,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R u78 Z1532 78),Z6162,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨(R Z2450 u79 79),Z7220,(R Z2450 u79 79),(R Z2450 u79 79)⟩,Z3530⟩,⟨⟨(R Z916 u86 86),(R Z5131 u86 86),(R Z916 u86 86),(R Z916 u86 86)⟩,⟨Z1818,Z6430,Z1818,Z1818⟩,⟨(R u120 Z2705 120),(R Z7460 u64 64),(R u120 Z2705 120),(R u120 Z2705 120)⟩,Z3793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3806,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z941,(R Z5165 u86 86),Z941,Z941⟩,⟨(R u4 Z1831 4),Z6454,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2721 53),(R (R Z7484 u46 46) u110 110),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4261 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1160,Z5476,Z1160,Z1160⟩,⟨(R u120 (R u103 Z2059 103) 120),Z6725,(R u120 (R u103 Z2059 103) 120),(R u120 (R u103 Z2059 103) 120)⟩,⟨(R u121 Z2938 121),(R (R Z7783 u46 46) u110 110),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z440,(R (R Z4464 u32 32) u96 96),Z440,Z440⟩,⟨Z1364,Z5754,Z1364,Z1364⟩,⟨Z2234,Z6979,Z2234,Z2234⟩,(R (R Z3207 u110 110) u122 122)⟩,⟨⟨(R u78 Z686 78),(R (R Z4920 u79 79) u86 86),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1553,Z6182,Z1553,Z1553⟩,⟨Z2472,Z7239,Z2472,Z2472⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3878,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u4 Z976 4),(R (R Z5245 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1865,Z6538,Z1865,Z1865⟩,⟨(R u117 Z2747 117),(R (R Z7542 u46 46) u110 110),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u78 Z263 78),Z4322,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R (R Z1229 u86 86) u96 96),(R (R Z5520 u32 32) u96 96),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,⟨(R u121 Z2117 121),(R (R Z6802 u46 46) u110 110),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3011 57),(R (R Z7827 u46 46) u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z514,Z4554,Z514,Z514⟩,⟨Z1392,Z5837,Z1392,Z1392⟩,⟨(R u124 Z2276 124),Z7037,(R u124 Z2276 124),(R u124 Z2276 124)⟩,(R u120 Z3298 120)⟩,⟨⟨Z711,(R (R (R Z4983 u32 32) u79 79) u96 96),Z711,Z711⟩,⟨(R Z1601 u96 96),Z6254,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2503 u110 110),(R (R Z7287 u46 46) u110 110),(R Z2503 u110 110),(R Z2503 u110 110)⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4088 u79 79),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1013 68),(R (R Z5343 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1949 u46 46),(R Z6598 u64 64),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2785 117),(R (R Z7639 u46 46) u110 110),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4386,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1288,(R (R Z5608 u32 32) u96 96),Z1288,Z1288⟩,⟨(R Z2162 u46 46),Z6892,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u124 Z3084 124)⟩,⟨⟨(R u4 Z560 4),Z4598,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1447,Z6022,Z1447,Z1447⟩,⟨Z2336,(R (R Z7148 u46 46) u110 110),Z2336,Z2336⟩,Z3375⟩,⟨⟨Z758,(R Z5023 u79 79),Z758,Z758⟩,⟨Z1734,Z6326,Z1734,Z1734⟩,⟨Z2602,Z7362,Z2602,Z2602⟩,Z3713⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4139 u32 32) u86 86) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1090,Z5417,Z1090,Z1090⟩,⟨(R u103 Z2012 103),(R (R Z6660 u46 46) u110 110),(R u103 Z2012 103),(R u103 Z2012 103)⟩,⟨(R u120 (R Z2907 u119 119) 120),(R (R (R Z7729 u46 46) u64 64) u110 110),(R u120 (R Z2907 u119 119) 120),(R u120 (R Z2907 u119 119) 120)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4436 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1325,(R (R Z5630 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2207,Z6929,Z2207,Z2207⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z599,Z4651,Z599,Z599⟩,⟨Z1490,(R Z6098 u64 64),Z1490,Z1490⟩,⟨Z2420,Z7191,Z2420,Z2420⟩,Z3446⟩,⟨⟨Z859,(R Z5095 u86 86),Z859,Z859⟩,⟨(R Z1787 u39 39),(R (R Z6386 u46 46) u110 110),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨Z2670,(R (R Z7440 u46 46) u110 110),Z2670,Z2670⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3835,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z952,(R (R Z5195 u32 32) u96 96),Z952,Z952⟩,⟨(R u4 Z1837 4),Z6474,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2726 53),Z7503,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z213 65),Z4278,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1169,Z5492,Z1169,Z1169⟩,⟨(R u120 (R u103 Z2066 103) 120),Z6749,(R u120 (R u103 Z2066 103) 120),(R u120 (R u103 Z2066 103) 120)⟩,⟨(R u121 Z2942 121),Z7788,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z464,(R (R Z4468 u32 32) u96 96),Z464,Z464⟩,⟨Z1372,Z5778,Z1372,Z1372⟩,⟨Z2239,(R (R Z6997 u46 46) u110 110),Z2239,Z2239⟩,(R Z3233 u64 64)⟩,⟨⟨(R u78 Z695 78),(R Z4944 u79 79),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1567,Z6206,Z1567,Z1567⟩,⟨Z2485,(R (R Z7253 u46 46) u110 110),Z2485,Z2485⟩,Z3574⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3882,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z984 4),Z5283,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u117 Z1903 117),(R (R Z6554 u46 46) u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2751 117),(R (R Z7557 u46 46) u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z302,Z4342,Z302,Z302⟩,⟨(R u57 Z1245 57),Z5557,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2125 121),(R (R Z6825 u46 46) u110 110),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3015 57),(R (R Z7838 u46 46) u110 110),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z535,Z4566,Z535,Z535⟩,⟨Z1397,Z5862,Z1397,Z1397⟩,⟨(R u124 Z2284 124),Z7050,(R u124 Z2284 124),(R u124 Z2284 124)⟩,(R u124 (R u120 Z3307 120) 124)⟩,⟨⟨Z715,(R (R (R Z4989 u32 32) u79 79) u96 96),Z715,Z715⟩,⟨Z1659,(R (R Z6278 u46 46) u110 110),Z1659,Z1659⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7297,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4098 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1023,(R (R Z5347 u32 32) u96 96),Z1023,Z1023⟩,⟨Z1969,Z6610,Z1969,Z1969⟩,⟨(R u53 Z2821 53),(R Z7651 u64 64),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4414,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1300,(R (R Z5612 u32 32) u96 96),Z1300,Z1300⟩,⟨Z2177,Z6906,Z2177,Z2177⟩,(R u124 Z3088 124)⟩,⟨⟨(R u4 Z566 4),Z4616,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1471,Z6038,Z1471,Z1471⟩,⟨(R Z2346 u110 110),(R (R Z7167 u46 46) u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3384⟩,⟨⟨(R Z783 u32 32),(R Z5034 u79 79),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1746,Z6338,Z1746,Z1746⟩,⟨(R Z2610 u122 122),(R Z7369 u64 64),(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4170 u86 86),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1100,Z5425,Z1100,Z1100⟩,⟨(R u103 Z2021 103),(R (R Z6674 u46 46) u110 110),(R u103 Z2021 103),(R u103 Z2021 103)⟩,⟨(R u57 Z2914 57),(R (R Z7737 u46 46) u110 110),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4441 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1336 u122 122),(R (R Z5636 u32 32) u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2217,Z6935,Z2217,Z2217⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨(R u78 Z631 78),Z4669,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1498,Z6126,Z1498,Z1498⟩,⟨(R u103 Z2432 103),Z7196,(R u103 Z2432 103),(R u103 Z2432 103)⟩,Z3470⟩,⟨⟨Z892,(R (R (R Z5118 u32 32) u86 86) u96 96),Z892,Z892⟩,⟨Z1793,Z6402,Z1793,Z1793⟩,⟨(R u124 Z2694 124),Z7450,(R u124 Z2694 124),(R u124 Z2694 124)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z961,(R (R Z5222 u32 32) u96 96),Z961,Z961⟩,⟨(R u68 Z1853 68),Z6494,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2731 53),Z7512,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z225,Z4294,Z225,Z225⟩,⟨(R Z1179 u119 119),(R (R Z5509 u32 32) u96 96),(R Z1179 u119 119),(R Z1179 u119 119)⟩,⟨(R u120 Z2073 120),Z6770,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R u57 Z2951 57),(R (R (R Z7793 u46 46) u64 64) u110 110),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z478 78),Z4484,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1377,Z5802,Z1377,Z1377⟩,⟨Z2243,Z7006,Z2243,Z2243⟩,Z3247⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R (R (R Z4966 u32 32) u79 79) u96 96),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1571,(R (R Z6218 u46 46) u110 110),Z1571,Z1571⟩,⟨Z2489,(R (R Z7261 u46 46) u110 110),Z2489,Z2489⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3886,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z990 4),Z5317,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u117 (R u103 Z1911 103) 117),Z6578,(R u117 (R u103 Z1911 103) 117),(R u117 (R u103 Z1911 103) 117)⟩,⟨(R u53 Z2760 53),Z7567,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z310,Z4368,Z310,Z310⟩,⟨(R u121 Z1270 121),(R (R Z5588 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2136,(R (R Z6844 u46 46) u110 110),Z2136,Z2136⟩,⟨(R u124 (R u121 Z3029 121) 124),(R (R Z7849 u46 46) u110 110),(R u124 (R u121 Z3029 121) 124),(R u124 (R u121 Z3029 121) 124)⟩⟩,⟨⟨(R Z544 u79 79),Z4582,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R (R Z1420 u32 32) u60 60),Z5978,(R (R Z1420 u32 32) u60 60),(R (R Z1420 u32 32) u60 60)⟩,⟨Z2295,(R (R Z7078 u46 46) u110 110),Z2295,Z2295⟩,Z3351⟩,⟨⟨Z719,(R Z4995 u79 79),Z719,Z719⟩,⟨(R u65 Z1694 65),Z6298,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7303 u46 46) u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4116 u79 79),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u117 Z1062 117),Z5376,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1974 u110 110),Z6630,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u120 Z2899 120),(R (R (R Z7684 u46 46) u64 64) u110 110),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨(R u68 Z365 68),(R (R Z4422 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1310,(R (R Z5618 u32 32) u96 96),Z1310,Z1310⟩,⟨(R (R Z2187 u110 110) u122 122),(R (R Z6913 u46 46) u110 110),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,(R u124 Z3098 124)⟩,⟨⟨(R u68 Z581 68),Z4624,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1475,Z6054,Z1475,Z1475⟩,⟨Z2404,Z7179,Z2404,Z2404⟩,Z3417⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R Z5042 u79 79),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1755,Z6354,Z1755,Z1755⟩,⟨Z2634,(R (R Z7393 u46 46) u110 110),Z2634,Z2634⟩,Z3729⟩⟩,⟨⟨⟨(R u68 Z172 68),Z4198,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1134,(R (R Z5435 u32 32) u96 96),Z1134,Z1134⟩,⟨(R (R u103 Z2028 103) u119 119),(R (R Z6692 u46 46) u110 110),(R (R u103 Z2028 103) u119 119),(R (R u103 Z2028 103) u119 119)⟩,⟨(R u57 Z2921 57),(R (R Z7755 u46 46) u110 110),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4446 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1340 u122 122),(R (R Z5642 u32 32) u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2222,(R (R Z6942 u46 46) u110 110),Z2222,Z2222⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u78 Z635 78),Z4692,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1507,Z6146,Z1507,Z1507⟩,⟨Z2439,(R Z7201 u64 64),Z2439,Z2439⟩,Z3498⟩,⟨⟨(R Z913 u86 86),(R (R (R Z5122 u32 32) u86 86) u96 96),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u103 Z1803 103),Z6418,(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨(R u124 Z2701 124),(R (R Z7457 u46 46) u110 110),(R u124 Z2701 124),(R u124 Z2701 124)⟩,Z3782⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3874,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z968,(R (R Z5239 u32 32) u96 96),Z968,Z968⟩,⟨(R u68 Z1860 68),(R (R Z6518 u46 46) u110 110),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2738 117),(R (R Z7527 u46 46) u110 110),(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z250 u14 14),Z4311,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5514 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨(R u57 Z2089 57),Z6787,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2955 57),Z7801,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z493,Z4496,Z493,Z493⟩,⟨Z1388,Z5817,Z1388,Z1388⟩,⟨(R Z2268 u60 60),(R (R Z7018 u46 46) u110 110),(R Z2268 u60 60),(R Z2268 u60 60)⟩,(R Z3263 u119 119)⟩,⟨⟨Z707,(R Z4977 u79 79),Z707,Z707⟩,⟨Z1592,Z6234,Z1592,Z1592⟩,⟨Z2499,Z7267,Z2499,Z2499⟩,Z3594⟩⟩,⟨⟨⟨Z88,(R (R (R Z4070 u32 32) u79 79) u96 96),Z88,Z88⟩,⟨(R u68 Z1006 68),Z5334,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1924,(R (R Z6588 u46 46) u110 110),Z1924,Z1924⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z7604 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z334,Z4374,Z334,Z334⟩,⟨(R u121 Z1277 121),(R (R Z5592 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2157 u46 46),(R (R Z6878 u46 46) u110 110),(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z551 4),Z4590,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u124 Z1430 124),Z6002,(R u124 Z1430 124),(R u124 Z1430 124)⟩,⟨(R Z2320 u46 46),(R (R Z7124 u46 46) u110 110),(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3357⟩,⟨⟨Z723,(R Z5016 u79 79),Z723,Z723⟩,⟨Z1712,Z6314,Z1712,Z1712⟩,⟨Z2581,Z7350,Z2581,Z2581⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4126 u86 86),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 Z1069 117),Z5396,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u103 Z2005 103),Z6646,(R u103 Z2005 103),(R u103 Z2005 103)⟩,⟨(R u120 Z2903 120),(R (R Z7708 u46 46) u110 110),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z4431 u32 32) u96 96),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1316,(R (R Z5624 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2194,Z6917,Z2194,Z2194⟩,(R u124 (R Z3102 u122 122) 124)⟩,⟨⟨(R u68 Z589 68),Z4632,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1481,Z6082,Z1481,Z1481⟩,⟨Z2411,Z7185,Z2411,Z2411⟩,Z3424⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5075 u32 32) u86 86) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1763,Z6370,Z1763,Z1763⟩,⟨(R Z2661 u119 119),Z7425,(R Z2661 u119 119),(R Z2661 u119 119)⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z176 1),Z4230,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1151,(R (R Z5441 u32 32) u96 96),Z1151,Z1151⟩,⟨(R (R Z2053 u39 39) u56 56),Z6702,(R (R Z2053 u39 39) u56 56),(R (R Z2053 u39 39) u56 56)⟩,⟨(R u57 Z2929 57),(R (R (R Z7765 u46 46) u64 64) u110 110),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4452 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1349,Z5666,Z1349,Z1349⟩,⟨Z2226,Z6956,Z2226,Z2226⟩,(R Z3183 u46 46)⟩,⟨⟨(R u78 Z680 78),Z4732,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1533,(R Z6166 u64 64),Z1533,Z1533⟩,⟨Z2454,(R (R Z7223 u46 46) u110 110),Z2454,Z2454⟩,Z3531⟩,⟨⟨Z917,(R Z5156 u86 86),Z917,Z917⟩,⟨(R u4 Z1822 4),(R (R Z6434 u46 46) u110 110),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u124 Z2706 124),(R (R Z7464 u46 46) u110 110),(R u124 Z2706 124),(R u124 Z2706 124)⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z942,(R Z5171 u86 86),Z942,Z942⟩,⟨(R u4 Z1833 4),Z6462,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2722 53),(R (R (R Z7485 u46 46) u64 64) u110 110),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u65 Z207 65),(R (R Z4262 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1161,Z5479,Z1161,Z1161⟩,⟨(R u103 Z2060 103),Z6740,(R u103 Z2060 103),(R u103 Z2060 103)⟩,⟨(R u121 Z2939 121),Z7784,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z450,(R (R Z4465 u32 32) u96 96),Z450,Z450⟩,⟨Z1368,Z5761,Z1368,Z1368⟩,⟨Z2236,Z6983,Z2236,Z2236⟩,(R (R Z3209 u110 110) u122 122)⟩,⟨⟨(R u78 Z689 78),(R (R (R Z4924 u32 32) u79 79) u96 96),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1564,Z6190,Z1564,Z1564⟩,⟨(R (R Z2475 u46 46) u64 64),(R (R Z7244 u46 46) u110 110),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3879,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u4 Z978 4),(R (R Z5246 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1871,Z6542,Z1871,Z1871⟩,⟨(R u117 Z2748 117),(R Z7545 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u78 Z269 78),Z4324,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1235,Z5542,Z1235,Z1235⟩,⟨(R u121 Z2119 121),(R Z6805 u64 64),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3012 57),(R (R (R Z7829 u46 46) u64 64) u110 110),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z515,Z4556,Z515,Z515⟩,⟨Z1393,Z5842,Z1393,Z1393⟩,⟨(R u124 Z2278 124),Z7038,(R u124 Z2278 124),(R u124 Z2278 124)⟩,(R u124 (R u120 Z3301 120) 124)⟩,⟨⟨Z712,(R (R (R Z4984 u32 32) u79 79) u96 96),Z712,Z712⟩,⟨(R (R Z1602 u79 79) u96 96),Z6258,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2504 u110 110),(R (R Z7288 u46 46) u110 110),(R Z2504 u110 110),(R Z2504 u110 110)⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4092 u79 79),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1015 68),(R (R Z5344 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1951,(R Z6600 u64 64),Z1951,Z1951⟩,⟨(R u117 Z2787 117),Z7641,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4390,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1293,(R (R Z5609 u32 32) u96 96),Z1293,Z1293⟩,⟨Z2164,Z6898,Z2164,Z2164⟩,(R u124 Z3085 124)⟩,⟨⟨(R u4 Z561 4),Z4600,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1452,(R Z6026 u64 64),Z1452,Z1452⟩,⟨(R Z2342 u110 110),(R (R Z7154 u46 46) u110 110),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3376⟩,⟨⟨Z767,(R Z5027 u79 79),Z767,Z767⟩,⟨Z1740,Z6330,Z1740,Z1740⟩,⟨Z2605,Z7364,Z2605,Z2605⟩,Z3716⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4150 u86 86),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1093,(R (R Z5418 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u103 Z2014 103),Z6662,(R u103 Z2014 103),(R u103 Z2014 103)⟩,⟨(R u120 (R Z2908 u119 119) 120),Z7733,(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨Z384,(R (R Z4437 u32 32) u96 96),Z384,Z384⟩,⟨Z1326,(R (R Z5631 u32 32) u96 96),Z1326,Z1326⟩,⟨Z2210,(R Z6931 u64 64),Z2210,Z2210⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z615,Z4652,Z615,Z615⟩,⟨Z1495,Z6106,Z1495,Z1495⟩,⟨Z2428,Z7192,Z2428,Z2428⟩,Z3462⟩,⟨⟨Z864,(R (R (R Z5102 u32 32) u86 86) u96 96),Z864,Z864⟩,⟨(R Z1788 u39 39),Z6390,(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R (R Z2691 u56 56) u60 60),Z7441,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3837,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z954,Z5199,Z954,Z954⟩,⟨(R u4 Z1838 4),(R (R Z6478 u46 46) u110 110),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2727 53),(R (R Z7508 u46 46) u110 110),(R u53 Z2727 53),(R u53 Z2727 53)⟩⟩,⟨⟨(R u65 Z214 65),Z4282,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1172,Z5493,Z1172,Z1172⟩,⟨(R u120 Z2068 120),Z6755,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u121 Z2943 121),(R Z7790 u64 64),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z466 u14 14),Z4476,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1373,Z5794,Z1373,Z1373⟩,⟨Z2240,Z6998,Z2240,Z2240⟩,(R Z3234 u64 64)⟩,⟨⟨(R u78 Z699 78),(R Z4951 u79 79),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1568,Z6210,Z1568,Z1568⟩,⟨Z2486,Z7254,Z2486,Z2486⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3883,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z986 4),Z5305,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1905 117),Z6558,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R (R u117 Z2752 117) u119 119),(R (R Z7561 u46 46) u110 110),(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R Z303 u39 39),Z4350,(R Z303 u39 39),(R Z303 u39 39)⟩,⟨(R u57 Z1248 57),Z5564,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2126 121),(R Z6828 u64 64),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R (R (R Z7839 u46 46) u64 64) u110 110),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩,⟨⟨(R Z540 u79 79),Z4567,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R Z1415 u32 32),Z5954,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u124 Z2285 124),(R Z7052 u64 64),(R u124 Z2285 124),(R u124 Z2285 124)⟩,Z3331⟩,⟨⟨Z716,(R (R (R Z4990 u32 32) u79 79) u96 96),Z716,Z716⟩,⟨(R u1 Z1663 1),Z6282,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7298,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4100 u79 79),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R u53 Z1027 53),(R (R Z5350 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R Z1971 u110 110),(R (R Z6614 u46 46) u110 110),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2896 120),(R (R Z7663 u46 46) u110 110),(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R u4 Z352 4),Z4416,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1301,(R (R Z5615 u32 32) u96 96),Z1301,Z1301⟩,⟨(R (R Z2183 u110 110) u122 122),Z6907,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,(R u124 Z3095 124)⟩,⟨⟨(R u68 Z574 68),Z4619,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1472,Z6042,Z1472,Z1472⟩,⟨Z2347,(R (R (R Z7169 u46 46) u64 64) u110 110),Z2347,Z2347⟩,Z3412⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z5035 u79 79),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨Z1749,Z6342,Z1749,Z1749⟩,⟨(R Z2611 u122 122),(R (R Z7373 u46 46) u110 110),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4186 u86 86),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1101,(R (R Z5431 u32 32) u96 96),Z1101,Z1101⟩,⟨(R (R u103 Z2024 103) u119 119),Z6682,(R (R u103 Z2024 103) u119 119),(R (R u103 Z2024 103) u119 119)⟩,⟨(R u57 Z2916 57),Z7738,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4442 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1337 u122 122),(R (R Z5637 u32 32) u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2219,Z6936,Z2219,Z2219⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨(R u78 Z632 78),Z4672,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1499,Z6130,Z1499,Z1499⟩,⟨Z2433,(R (R Z7198 u46 46) u110 110),Z2433,Z2433⟩,Z3471⟩,⟨⟨Z899,(R (R (R Z5119 u32 32) u86 86) u96 96),Z899,Z899⟩,⟨(R u103 Z1796 103),Z6406,(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z7453,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3866,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z964,(R (R Z5235 u32 32) u96 96),Z964,Z964⟩,⟨(R u68 Z1854 68),Z6502,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2732 53),(R (R Z7518 u46 46) u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z228,Z4296,Z228,Z228⟩,⟨(R Z1181 u119 119),(R (R Z5511 u32 32) u96 96),(R Z1181 u119 119),(R Z1181 u119 119)⟩,⟨(R u120 Z2076 120),(R (R Z6775 u46 46) u110 110),(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R u57 Z2952 57),Z7794,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z479 78),Z4488,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1379,Z5805,Z1379,Z1379⟩,⟨Z2264,Z7007,Z2264,Z2264⟩,Z3256⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R Z4970 u79 79),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1572,Z6222,Z1572,Z1572⟩,⟨Z2490,Z7262,Z2490,Z2490⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3907,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z999 68),Z5318,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 (R u103 Z1913 103) 117),Z6580,(R u117 (R u103 Z1913 103) 117),(R u117 (R u103 Z1913 103) 117)⟩,⟨(R u53 Z2761 53),Z7576,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u103 Z317 103),(R (R Z4369 u32 32) u96 96),(R u103 Z317 103),(R u103 Z317 103)⟩,⟨(R u121 Z1271 121),(R (R Z5589 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2145,(R Z6847 u64 64),Z2145,Z2145⟩,⟨(R u121 Z3036 121),(R (R (R Z7850 u46 46) u64 64) u110 110),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R Z545 u79 79),Z4584,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1423,Z5982,Z1423,Z1423⟩,⟨(R Z2316 u46 46),Z7079,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3352⟩,⟨⟨Z720,(R Z5001 u79 79),Z720,Z720⟩,⟨(R u65 Z1700 65),Z6302,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7304,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4118 u79 79),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 Z1064 117),Z5381,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1975 u110 110),Z6634,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u120 Z2900 120),(R (R Z7693 u46 46) u110 110),(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z4423 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1313,(R (R Z5619 u32 32) u96 96),Z1313,Z1313⟩,⟨(R (R Z2188 u110 110) u122 122),Z6914,(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,(R u124 (R Z3099 u122 122) 124)⟩,⟨⟨(R u68 Z583 68),Z4626,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1476,Z6062,Z1476,Z1476⟩,⟨Z2405,Z7180,Z2405,Z2405⟩,Z3418⟩,⟨⟨(R u1 Z814 1),(R Z5046 u79 79),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,Z6358,Z1760,Z1760⟩,⟨Z2635,(R (R (R Z7394 u46 46) u64 64) u110 110),Z2635,Z2635⟩,Z3732⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4202 u32 32) u96 96),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1135,(R (R Z5436 u32 32) u96 96),Z1135,Z1135⟩,⟨(R (R u103 Z2029 103) u119 119),(R (R Z6694 u46 46) u110 110),(R (R u103 Z2029 103) u119 119),(R (R u103 Z2029 103) u119 119)⟩,⟨(R u57 Z2922 57),(R (R Z7759 u46 46) u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4447 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1341,(R (R Z5645 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2223,Z6943,Z2223,Z2223⟩,(R Z3180 u64 64)⟩,⟨⟨Z644,Z4708,Z644,Z644⟩,⟨Z1509,Z6150,Z1509,Z1509⟩,⟨(R u103 Z2441 103),(R (R Z7211 u46 46) u110 110),(R u103 Z2441 103),(R u103 Z2441 103)⟩,Z3501⟩,⟨⟨Z914,(R (R (R Z5125 u32 32) u86 86) u96 96),Z914,Z914⟩,⟨(R u103 Z1808 103),Z6422,(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u124 (R u120 Z2703 120) 124),Z7458,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z969,(R (R Z5240 u32 32) u96 96),Z969,Z969⟩,⟨(R u68 Z1862 68),Z6522,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2739 117),Z7528,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z253 u14 14),Z4312,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5515 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R u57 Z2095 57),(R (R Z6789 u46 46) u110 110),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2956 57),(R Z7802 u64 64),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z499,Z4508,Z499,Z499⟩,⟨Z1389,Z5821,Z1389,Z1389⟩,⟨Z2269,(R (R Z7031 u46 46) u110 110),Z2269,Z2269⟩,(R u120 Z3292 120)⟩,⟨⟨Z708,(R (R (R Z4979 u32 32) u79 79) u96 96),Z708,Z708⟩,⟨Z1594,Z6238,Z1594,Z1594⟩,⟨Z2500,(R (R Z7268 u46 46) u110 110),Z2500,Z2500⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1008 68),Z5339,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1931,Z6590,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2781 117) 120),(R (R Z7608 u46 46) u110 110),(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),Z4376,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u121 Z1279 121),(R (R Z5593 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2158 u46 46),(R (R (R Z6880 u46 46) u64 64) u110 110),(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u121 Z3040 121)⟩,⟨⟨(R u4 Z554 4),Z4592,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u124 Z1435 124),Z6006,(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨Z2321,(R (R Z7133 u46 46) u110 110),Z2321,Z2321⟩,Z3359⟩,⟨⟨Z724,(R Z5019 u79 79),Z724,Z724⟩,⟨Z1724,Z6316,Z1724,Z1724⟩,⟨Z2582,Z7353,Z2582,Z2582⟩,Z3707⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4134 u86 86),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R Z1070 u86 86),Z5402,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u103 Z2007 103),(R Z6650 u64 64),(R u103 Z2007 103),(R u103 Z2007 103)⟩,⟨(R u120 Z2904 120),(R (R Z7719 u46 46) u110 110),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u68 Z373 68),(R (R Z4432 u32 32) u96 96),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1317,(R (R Z5625 u32 32) u96 96),Z1317,Z1317⟩,⟨Z2195,Z6922,Z2195,Z2195⟩,(R u124 (R Z3104 u122 122) 124)⟩,⟨⟨(R u68 Z590 68),Z4642,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1484,(R (R Z6086 u46 46) u110 110),Z1484,Z1484⟩,⟨Z2413,(R Z7187 u64 64),Z2413,Z2413⟩,Z3425⟩,⟨⟨(R u65 Z849 65),(R Z5076 u86 86),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1764,Z6374,Z1764,Z1764⟩,⟨(R Z2665 u119 119),Z7428,(R Z2665 u119 119),(R Z2665 u119 119)⟩,Z3738⟩⟩,⟨⟨⟨(R u1 Z180 1),Z4254,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1156,(R (R Z5442 u32 32) u96 96),Z1156,Z1156⟩,⟨(R (R Z2055 u39 39) u56 56),(R Z6706 u64 64),(R (R Z2055 u39 39) u56 56),(R (R Z2055 u39 39) u56 56)⟩,⟨(R u121 Z2935 121),(R (R Z7772 u46 46) u110 110),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4461 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1355,Z5675,Z1355,Z1355⟩,⟨Z2228,(R Z6970 u64 64),Z2228,Z2228⟩,(R (R Z3184 u46 46) u64 64)⟩,⟨⟨(R u78 Z681 78),(R (R (R (R Z4908 u32 32) u79 79) u86 86) u96 96),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u78 Z1536 78),Z6170,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2459,(R Z7226 u64 64),Z2459,Z2459⟩,Z3540⟩,⟨⟨Z935,(R Z5157 u86 86),Z935,Z935⟩,⟨(R u4 Z1825 4),Z6438,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u124 Z2707 124),(R (R Z7475 u46 46) u110 110),(R u124 Z2707 124),(R u124 Z2707 124)⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3830,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z948,(R Z5177 u86 86),Z948,Z948⟩,⟨(R u4 Z1834 4),Z6466,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2724 53),(R Z7487 u64 64),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z208 65),(R (R Z4264 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1163,Z5481,Z1163,Z1163⟩,⟨(R u120 (R u103 Z2062 103) 120),(R (R Z6744 u46 46) u110 110),(R u120 (R u103 Z2062 103) 120),(R u120 (R u103 Z2062 103) 120)⟩,⟨(R u121 Z2940 121),(R Z7786 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z461 u14 14),(R (R Z4466 u32 32) u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1369,Z5766,Z1369,Z1369⟩,⟨Z2237,Z6989,Z2237,Z2237⟩,Z3211⟩,⟨⟨(R u78 Z690 78),(R Z4938 u79 79),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1565,Z6194,Z1565,Z1565⟩,⟨(R (R Z2477 u46 46) u64 64),Z7245,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3880,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u4 Z980 4),Z5275,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u53 Z1879 53),Z6546,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2749 117),(R (R Z7548 u46 46) u110 110),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z277 u86 86),Z4334,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨(R u57 Z1239 57),Z5544,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2121 121),Z6820,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3013 57),(R (R Z7833 u46 46) u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z523,Z4560,Z523,Z523⟩,⟨Z1394,Z5852,Z1394,Z1394⟩,⟨(R u124 Z2280 124),Z7044,(R u124 Z2280 124),(R u124 Z2280 124)⟩,(R u124 Z3302 124)⟩,⟨⟨Z713,(R (R (R Z4985 u32 32) u79 79) u96 96),Z713,Z713⟩,⟨(R (R Z1603 u79 79) u96 96),Z6266,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨(R Z2506 u110 110),(R (R (R Z7289 u46 46) u64 64) u110 110),(R Z2506 u110 110),(R Z2506 u110 110)⟩,Z3641⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4094 u79 79),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1016 68),(R (R Z5345 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1954,Z6602,Z1954,Z1954⟩,⟨(R u53 Z2817 53),Z7643,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u4 Z346 4),Z4394,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1296,(R (R Z5610 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2166,Z6901,Z2166,Z2166⟩,(R u124 Z3086 124)⟩,⟨⟨(R u4 Z563 4),Z4602,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1469,Z6030,Z1469,Z1469⟩,⟨(R Z2344 u110 110),(R (R Z7159 u46 46) u110 110),(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3378⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5028 u79 79),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1743,(R (R Z6334 u46 46) u110 110),Z1743,Z1743⟩,⟨(R Z2607 u122 122),(R (R Z7366 u46 46) u110 110),(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4154 u86 86),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1097,Z5421,Z1097,Z1097⟩,⟨(R u103 Z2016 103),Z6666,(R u103 Z2016 103),(R u103 Z2016 103)⟩,⟨(R u120 (R Z2909 u119 119) 120),Z7735,(R u120 (R Z2909 u119 119) 120),(R u120 (R Z2909 u119 119) 120)⟩⟩,⟨⟨Z387,(R (R Z4438 u32 32) u96 96),Z387,Z387⟩,⟨Z1328,(R (R Z5632 u32 32) u96 96),Z1328,Z1328⟩,⟨Z2212,Z6932,Z2212,Z2212⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R Z620 u14 14),Z4656,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1496,Z6110,Z1496,Z1496⟩,⟨(R u103 Z2429 103),Z7193,(R u103 Z2429 103),(R u103 Z2429 103)⟩,Z3467⟩,⟨⟨Z882,(R (R (R Z5115 u32 32) u86 86) u96 96),Z882,Z882⟩,⟨Z1789,Z6394,Z1789,Z1789⟩,⟨(R (R Z2692 u56 56) u60 60),Z7444,(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3840,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z956,(R (R Z5209 u32 32) u96 96),Z956,Z956⟩,⟨(R u68 Z1848 68),Z6486,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2728 53),Z7510,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z218 65),Z4290,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R Z1177 u119 119),Z5498,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u120 Z2070 120),(R (R Z6760 u46 46) u110 110),(R u120 Z2070 120),(R u120 Z2070 120)⟩,⟨(R u121 Z2944 121),(R (R Z7791 u46 46) u110 110),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z472 78),Z4478,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1374,Z5795,Z1374,Z1374⟩,⟨Z2241,Z7003,Z2241,Z2241⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z4952 u79 79),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1569,Z6213,Z1569,Z1569⟩,⟨Z2487,Z7257,Z2487,Z2487⟩,Z3583⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3884,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z987 4),Z5312,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u117 Z1907 117),Z6562,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),(R (R Z7562 u46 46) u110 110),(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z304 u39 39),Z4362,(R Z304 u39 39),(R Z304 u39 39)⟩,⟨(R u121 Z1265 121),Z5566,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),(R (R Z6835 u46 46) u110 110),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R (R Z7843 u46 46) u110 110),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩,⟨⟨(R Z541 u79 79),Z4570,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R Z1418 u60 60),Z5970,(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u124 Z2287 124),Z7065,(R u124 Z2287 124),(R u124 Z2287 124)⟩,Z3337⟩,⟨⟨Z717,(R Z4993 u79 79),Z717,Z717⟩,⟨(R u65 Z1689 65),Z6286,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7299,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3649⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4102 u79 79),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨(R u53 Z1032 53),(R (R Z5351 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R Z1972 u110 110),Z6622,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2897 120),(R (R Z7674 u46 46) u110 110),(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z353 4),Z4420,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1302,(R (R Z5616 u32 32) u96 96),Z1302,Z1302⟩,⟨(R (R Z2185 u110 110) u122 122),Z6908,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,(R u124 Z3096 124)⟩,⟨⟨(R u68 Z577 68),Z4620,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1473,Z6046,Z1473,Z1473⟩,⟨Z2401,Z7173,Z2401,Z2401⟩,Z3413⟩,⟨⟨(R u78 Z797 78),(R Z5036 u79 79),(R u78 Z797 78),(R u78 Z797 78)⟩,⟨Z1750,(R Z6346 u64 64),Z1750,Z1750⟩,⟨Z2613,(R (R Z7384 u46 46) u110 110),Z2613,Z2613⟩,Z3726⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4188 u86 86),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1102,(R (R Z5433 u32 32) u96 96),Z1102,Z1102⟩,⟨(R (R u103 Z2026 103) u119 119),(R Z6686 u64 64),(R (R u103 Z2026 103) u119 119),(R (R u103 Z2026 103) u119 119)⟩,⟨(R u57 Z2917 57),Z7739,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4444 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1338 u122 122),(R (R Z5638 u32 32) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2220,Z6937,Z2220,Z2220⟩,Z3158⟩,⟨⟨(R u78 Z633 78),Z4688,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1500,Z6138,Z1500,Z1500⟩,⟨(R u103 Z2435 103),Z7199,(R u103 Z2435 103),(R u103 Z2435 103)⟩,Z3472⟩,⟨⟨Z905,(R (R (R Z5120 u32 32) u86 86) u96 96),Z905,Z905⟩,⟨(R u103 Z1797 103),Z6410,(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨(R u120 Z2699 120),Z7455,(R u120 Z2699 120),(R u120 Z2699 120)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3868,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z966,(R (R Z5237 u32 32) u96 96),Z966,Z966⟩,⟨(R u68 Z1857 68),Z6510,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2735 53),Z7520,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z244,Z4309,Z244,Z244⟩,⟨Z1182,(R (R Z5512 u32 32) u96 96),Z1182,Z1182⟩,⟨Z2083,Z6781,Z2083,Z2083⟩,⟨(R u57 Z2953 57),(R Z7795 u64 64),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z485 78),Z4492,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1384,Z5806,Z1384,Z1384⟩,⟨(R Z2266 u60 60),(R Z7008 u64 64),(R Z2266 u60 60),(R Z2266 u60 60)⟩,(R Z3258 u119 119)⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z4971 u79 79),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1573,Z6226,Z1573,Z1573⟩,⟨Z2497,Z7263,Z2497,Z2497⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3922 u32 32) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1002 68),Z5320,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u117 Z1914 117),Z6584,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2762 53),Z7586,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u103 Z323 103),(R (R Z4370 u32 32) u96 96),(R u103 Z323 103),(R u103 Z323 103)⟩,⟨(R u121 Z1274 121),(R (R Z5590 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2151,(R (R Z6852 u46 46) u110 110),Z2151,Z2151⟩,⟨(R u121 Z3037 121),(R (R (R Z7851 u46 46) u64 64) u110 110),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z546,Z4586,Z546,Z546⟩,⟨(R u124 Z1424 124),Z5986,(R u124 Z1424 124),(R u124 Z1424 124)⟩,⟨(R Z2318 u46 46),Z7087,(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3353⟩,⟨⟨Z721,(R Z5014 u79 79),Z721,Z721⟩,⟨(R u65 Z1703 65),Z6306,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2560,(R Z7306 u64 64),Z2560,Z2560⟩,Z3690⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z4120 u79 79),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1065 117),Z5385,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R Z1976 u110 110),(R (R Z6638 u46 46) u110 110),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 Z2901 120),(R (R Z7701 u46 46) u110 110),(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u68 Z367 68),(R (R Z4429 u32 32) u96 96),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1314,(R (R Z5620 u32 32) u96 96),Z1314,Z1314⟩,⟨Z2189,Z6915,Z2189,Z2189⟩,(R u124 (R Z3100 u122 122) 124)⟩,⟨⟨(R u68 Z586 68),Z4628,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1478,Z6074,Z1478,Z1478⟩,⟨Z2407,Z7182,Z2407,Z2407⟩,Z3420⟩,⟨⟨(R u65 Z840 65),(R Z5056 u79 79),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1761,Z6362,Z1761,Z1761⟩,⟨Z2649,(R Z7396 u64 64),Z2649,Z2649⟩,Z3733⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R Z4204 u32 32) u96 96),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1137,(R (R Z5437 u32 32) u96 96),Z1137,Z1137⟩,⟨Z2030,(R (R (R Z6698 u46 46) u64 64) u110 110),Z2030,Z2030⟩,⟨(R u57 Z2926 57),(R (R Z7763 u46 46) u110 110),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4449 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1346,(R (R Z5646 u32 32) u96 96),Z1346,Z1346⟩,⟨Z2224,Z6944,Z2224,Z2224⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R Z651 u79 79),Z4730,(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1518,(R (R Z6154 u46 46) u110 110),Z1518,Z1518⟩,⟨(R u103 Z2444 103),Z7212,(R u103 Z2444 103),(R u103 Z2444 103)⟩,Z3505⟩,⟨⟨(R Z915 u86 86),(R (R (R Z5126 u32 32) u86 86) u96 96),(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1815,Z6426,Z1815,Z1815⟩,⟨(R u120 Z2704 120),Z7459,(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3876,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z970,(R (R Z5241 u32 32) u96 96),Z970,Z970⟩,⟨(R u68 Z1863 68),Z6526,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2740 117),(R Z7530 u64 64),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z254 u14 14),Z4314,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u120 Z1215 120),(R (R Z5516 u32 32) u96 96),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨(R u121 Z2112 121),Z6797,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z2999,(R (R Z7812 u46 46) u110 110),Z2999,Z2999⟩⟩,⟨⟨Z500,Z4510,Z500,Z500⟩,⟨Z1390,Z5822,Z1390,Z1390⟩,⟨(R u124 Z2271 124),(R (R (R Z7033 u46 46) u64 64) u110 110),(R u124 Z2271 124),(R u124 Z2271 124)⟩,(R u124 (R u120 Z3295 120) 124)⟩,⟨⟨Z709,(R (R (R Z4981 u32 32) u79 79) u96 96),Z709,Z709⟩,⟨Z1597,Z6242,Z1597,Z1597⟩,⟨(R Z2501 u110 110),(R (R Z7274 u46 46) u110 110),(R Z2501 u110 110),(R Z2501 u110 110)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4076 u79 79),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1010 68),(R (R Z5340 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1937,Z6592,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2782 117) 120),(R (R Z7627 u46 46) u110 110),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z339 4),Z4382,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u121 Z1280 121),(R (R Z5596 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2159 u46 46),Z6884,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u121 Z3041 121)⟩,⟨⟨(R u4 Z555 4),Z4594,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u124 Z1436 124),(R (R Z6014 u46 46) u110 110),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨Z2332,(R (R Z7141 u46 46) u110 110),Z2332,Z2332⟩,Z3372⟩,⟨⟨Z725,(R Z5020 u79 79),Z725,Z725⟩,⟨Z1726,Z6318,Z1726,Z1726⟩,⟨Z2585,(R (R Z7358 u46 46) u110 110),Z2585,Z2585⟩,Z3710⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4137 u32 32) u86 86) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1087,Z5406,Z1087,Z1087⟩,⟨(R u103 Z2008 103),Z6654,(R u103 Z2008 103),(R u103 Z2008 103)⟩,⟨(R u120 Z2905 120),(R (R Z7727 u46 46) u110 110),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4433 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1319,(R (R Z5626 u32 32) u96 96),Z1319,Z1319⟩,⟨Z2196,Z6923,Z2196,Z2196⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z592 68),Z4644,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1485,Z6090,Z1485,Z1485⟩,⟨Z2414,Z7189,Z2414,Z2414⟩,Z3427⟩,⟨⟨(R u65 Z851 65),(R Z5087 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6378,Z1765,Z1765⟩,⟨Z2666,Z7431,Z2666,Z2666⟩,Z3739⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4256,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1157,Z5464,Z1157,Z1157⟩,⟨(R Z2056 u56 56),(R Z6710 u64 64),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u121 Z2936 121),Z7779,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4462 u32 32) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1358,Z5686,Z1358,Z1358⟩,⟨Z2232,Z6973,Z2232,Z2232⟩,(R (R Z3205 u110 110) u122 122)⟩,⟨⟨(R u78 Z683 78),(R (R Z4912 u79 79) u86 86),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u78 Z1545 78),Z6174,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2461,Z7229,Z2461,Z2461⟩,Z3545⟩,⟨⟨Z938,(R Z5163 u86 86),Z938,Z938⟩,⟨(R u4 Z1827 4),Z6442,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u124 (R u120 Z2709 120) 124),(R (R Z7479 u46 46) u110 110),(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29962 ok29962)
