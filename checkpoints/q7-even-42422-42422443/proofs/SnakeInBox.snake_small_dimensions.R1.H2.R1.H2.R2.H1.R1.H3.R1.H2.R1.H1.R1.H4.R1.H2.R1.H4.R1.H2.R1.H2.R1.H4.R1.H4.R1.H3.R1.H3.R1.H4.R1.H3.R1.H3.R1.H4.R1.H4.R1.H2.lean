import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1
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
private def s29961 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 963870384875814966) (lf 8560172056890246201400) (lf 90119)) (node (lf 166033638162470) (lf 981901273039798324) (lf 166033638162470) (lf 166033638162470)) (node (lf 122610379350227) (lf 1022408384407977998) (lf 122610379350227) (lf 122610379350227)) (node (lf 16712114361) (lf 891817189354029070) (lf 16712114361) (lf 16712114361))) (node (node (lf 1646745) (lf 131950455947342) (lf 1646745) (lf 1646745)) (node (lf 21072592922) (lf 9150566945342316298294) (lf 21072592922) (lf 21072592922)) (node (lf 134705812644037) (lf 124809334456352) (lf 134705812644037) (lf 134705812644037)) (node (lf 3457325) (lf 7305604289999667413014) (lf 3457325) (lf 3457325))) (node (node (lf 7748434236364146507923) (lf 1144034161180262490) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5302214667) (lf 1144030862041055310) (lf 5302214667) (lf 5302214667)) (node (lf 1941731) (lf 1044959921408114758) (lf 1941731) (lf 1941731)) (node (lf 3473755) (lf 990876586591125530) (lf 3473755) (lf 3473755))) (node (node (lf 158331889188880) (lf 125351037091884) (lf 158331889188880) (lf 158331889188880)) (node (lf 14430150867) (lf 9150621006130030886998) (lf 14430150867) (lf 14430150867)) (node (lf 974947) (lf 5682263785514463297550) (lf 974947) (lf 974947)) (node (lf 116557292929029) (lf 7231871364596804927524) (lf 116557292929029) (lf 116557292929029)))) (node (node (node (lf 1204363) (lf 100063880069125) (lf 8560181070686570725444) (lf 1204363)) (node (lf 450611) (lf 119855089664052) (lf 450611) (lf 450611)) (node (lf 1567320846287667276) (lf 1022401787740766228) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 1148555359906676926) (lf 8191345238716696985614) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 1155085) (lf 1035944471454072916) (lf 1155085) (lf 1155085)) (node (lf 55530505150531) (lf 9372062982216054931510) (lf 55530505150531) (lf 55530505150531)) (node (lf 9076870068535266394278) (lf 1022413883576811558) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3408183) (lf 855774099220496406) (lf 3408183) (lf 3408183))) (node (node (lf 118209782145171) (lf 1080990363332509798) (lf 118209782145171) (lf 118209782145171)) (node (lf 59929625501773) (lf 1144039658134208590) (lf 59929625501773) (lf 59929625501773)) (node (lf 7584194605) (lf 7305550241306580729868) (lf 7584194605) (lf 7584194605)) (node (lf 3359079) (lf 999903581216423962) (lf 3359079) (lf 3359079))) (node (node (lf 1026913085091496068) (lf 1144031961552699436) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 121510330785989) (lf 9150666044325327929434) (lf 121510330785989) (lf 121510330785989)) (node (lf 2056371) (lf 7231799294908138962958) (lf 2056371) (lf 2056371)) (node (lf 117656804573228) (lf 7674728330355460833316) (lf 117656804573228) (lf 117656804573228)))) (node (node (node (lf 1105927) (lf 1035940071326973957) (lf 1105927) (lf 1105927)) (node (lf 101717107957927) (lf 918834384776822838) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087631) (lf 1130494776001740822) (lf 6376087631) (lf 6376087631)) (node (lf 3211529) (lf 747678904554356756) (lf 3211529) (lf 3211529))) (node (node (lf 1187857) (lf 981902375571374166) (lf 1187857) (lf 1187857)) (node (lf 56630687899719) (lf 9371900864724097204300) (lf 56630687899719) (lf 56630687899719)) (node (lf 62129454227497) (lf 138001461411888) (lf 62129454227497) (lf 62129454227497)) (node (lf 3547567) (lf 8560081966206000955414) (lf 3547567) (lf 3547567))) (node (node (lf 12416393365) (lf 131950456045680) (lf 12416393365) (lf 12416393365)) (node (lf 8707854109071898083468) (lf 8412697198885266473044) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523735143) (lf 8191029985643268849676) (lf 8523735143) (lf 8523735143)) (node (lf 3482023) (lf 882796790993436704) (lf 3482023) (lf 3482023))) (node (node (lf 1035927981128999046) (lf 131949717749804) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 103367511432038389123694614) (lf 1080990362728530022) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 16712114405) (lf 747675606019473422) (lf 16712114405) (lf 16712114405)) (node (lf 112155286732805) (lf 8191183122324250886182) (lf 112155286732805) (lf 112155286732805)))) (node (node (node (lf 598041) (lf 116557158711374) (lf 598041) (lf 598041)) (node (lf 66524279119897) (lf 1144014369366589494) (lf 66524279119897) (lf 66524279119897)) (node (lf 1859683) (lf 1022413882771505178) (lf 1859683) (lf 1859683)) (node (lf 3408159) (lf 855785094202720276) (lf 3408159) (lf 3408159))) (node (node (lf 14027202705) (lf 1144031961552699397) (lf 14027202705) (lf 14027202705)) (node (lf 7047094345) (lf 9150611993433217990732) (lf 7047094345) (lf 7047094345)) (node (lf 136904835899593) (lf 1022438074040942648) (lf 136904835899593) (lf 136904835899593)) (node (lf 3260753) (lf 8191237156723686408214) (lf 3260753) (lf 3260753))) (node (node (lf 1220749) (lf 131948911951916) (lf 1220749) (lf 1220749)) (node (lf 12396716465226540187664) (lf 1080980467123880020) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 132507192074449) (lf 7231916387398939181068) (lf 132507192074449) (lf 132507192074449)) (node (lf 3441021) (lf 108864402407456) (lf 3441021) (lf 3441021))) (node (node (lf 15637749927) (lf 954875276826345524) (lf 15637749927) (lf 15637749927)) (node (lf 1761433) (lf 1022418279878557708) (lf 1761433) (lf 1761433)) (node (lf 16712130791) (lf 8191093037137563779086) (lf 16712130791) (lf 16712130791)) (node (lf 136348368306228) (lf 8117450194722365145136) (lf 136348368306228) (lf 136348368306228))))) (node (node (node (node (lf 548875) (lf 1026920779524898870) (lf 8117504242315940200504) (lf 548875)) (node (lf 3288703017) (lf 1117009263874179124) (lf 3288703017) (lf 3288703017)) (node (lf 9224371956933029675210) (lf 1022418280012775438) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2056411) (lf 1044939576684904462) (lf 2056411) (lf 2056411))) (node (node (lf 1006739467) (lf 8322138117) (lf 1006739467) (lf 1006739467)) (node (lf 1564857) (lf 8855464076158700388406) (lf 1564857) (lf 1564857)) (node (lf 9003074085041039229092) (lf 1022408385884373028) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3440943) (lf 8559982887014198624278) (lf 3440943) (lf 3440943))) (node (node (lf 10182981044251920580612) (lf 1080989262411497477) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13758980235) (lf 1080981565829988430) (lf 13758980235) (lf 13758980235)) (node (lf 2056431) (lf 1130531063778312272) (lf 2056431) (lf 2056431)) (node (lf 3244381) (lf 7674584209669826576410) (lf 3244381) (lf 3244381))) (node (node (lf 11476983971) (lf 139646433083436) (lf 11476983971) (lf 11476983971)) (node (lf 14698569875) (lf 9372026971011221946454) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 6789068429939049660430) (lf 811059) (lf 811059)) (node (lf 8926494727) (lf 7231916400593078714404) (lf 8926494727) (lf 8926494727)))) (node (node (node (lf 1597587) (lf 1144014369836744758) (lf 8560226107782356140102) (lf 1597587)) (node (lf 31339638579221) (lf 1117018059967332404) (lf 31339638579221) (lf 31339638579221)) (node (lf 121510733455565) (lf 1022413882368851988) (lf 121510733455565) (lf 121510733455565)) (node (lf 8389599345) (lf 675621310113693716) (lf 8389599345) (lf 8389599345))) (node (node (lf 9887797121270329483268) (lf 1080980467862077524) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 97926090784102505085681668) (lf 981896874993238092) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1908841) (lf 1022424878693253158) (lf 1908841) (lf 1908841)) (node (lf 3522871) (lf 8560027923010472411158) (lf 3522871) (lf 3522871))) (node (node (lf 963870386017198214) (lf 1117019160485757030) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 59929625468941) (lf 1144040757645852750) (lf 59929625468941) (lf 59929625468941)) (node (lf 8389501005) (lf 6051198665889813790732) (lf 8389501005) (lf 8389501005)) (node (lf 3506535) (lf 8191345245313766752282) (lf 3506535) (lf 3506535))) (node (node (lf 1368103) (lf 119855089664044) (lf 1368103) (lf 1368103)) (node (lf 16443416773) (lf 9372063002007264231514) (lf 16443416773) (lf 16443416773)) (node (lf 9224480056518695862450) (lf 8191029986742780477454) (lf 9224480056518695862450) (lf 9224480056518695862450)) (node (lf 126452763508780) (lf 7674737337554715590692) (lf 126452763508780) (lf 126452763508780)))) (node (node (node (lf 581639) (lf 1080976069815566412) (lf 581639) (lf 581639)) (node (lf 105015642841239) (lf 8412634131997808754742) (lf 105015642841239) (lf 105015642841239)) (node (lf 8523604055) (lf 104463671779350) (lf 8523604055) (lf 8523604055)) (node (lf 3326217) (lf 882786895388737556) (lf 3326217) (lf 3326217))) (node (node (lf 5435957263) (lf 1035945568885194757) (lf 5435957263) (lf 5435957263)) (node (lf 127008023060679) (lf 8855401037858544992332) (lf 127008023060679) (lf 127008023060679)) (node (lf 108807751456828358694338600) (lf 1022431476434206768) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3342661) (lf 8117396137233185439766) (lf 3342661) (lf 3342661))) (node (node (lf 221203) (lf 1144046255808168048) (lf 221203) (lf 221203)) (node (lf 44535523106831) (lf 981901275321548884) (lf 44535523106831) (lf 44535523106831)) (node (lf 1040495) (lf 747674506507845644) (lf 1040495) (lf 1040495)) (node (lf 3473779) (lf 104465416192032) (lf 3473779) (lf 3473779))) (node (node (lf 3288670247) (lf 139646433460268) (lf 3288670247) (lf 3288670247)) (node (lf 16577716439) (lf 1144040757646032998) (lf 16577716439) (lf 16577716439)) (node (lf 2023543) (lf 882783596853854222) (lf 2023543) (lf 2023543)) (node (lf 9060335668) (lf 990896382766972966) (lf 9060335668) (lf 9060335668)))) (node (node (node (lf 1187975) (lf 117656804573262) (lf 1187975) (lf 1187975)) (node (lf 11511308765289616048152) (lf 9150539923744552026166) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 811043) (lf 1022425977399590938) (lf 811043) (lf 811043)) (node (lf 3244321) (lf 8117450179329202356244) (lf 3244321) (lf 3244321))) (node (node (lf 1812111379) (lf 1026940570868416602) (lf 1812111379) (lf 1812111379)) (node (lf 15638012103) (lf 9150621000632472748108) (lf 15638012103) (lf 15638012103)) (node (lf 9150666052579048063176) (lf 138003474792540) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3424597) (lf 8560181045397803286550) (lf 3424597) (lf 3424597))) (node (node (lf 2214813719) (lf 1026920777309929516) (lf 2214813719) (lf 2214813719)) (node (lf 16174948557) (lf 1144030862041382996) (lf 16174948557) (lf 16174948557)) (node (lf 132507057856689) (lf 8560081960708442816524) (lf 132507057856689) (lf 132507057856689)) (node (lf 3359103) (lf 127556100358176) (lf 3359103) (lf 3359103))) (node (node (lf 12416589993) (lf 1080976068271767604) (lf 12416589993) (lf 12416589993)) (node (lf 1745049) (lf 1022431474018287628) (lf 1745049) (lf 1745049)) (node (lf 17114783959) (lf 6789194530728616263694) (lf 17114783959) (lf 17114783959)) (node (lf 139646432870405) (lf 8191246178216592326704) (lf 139646432870405) (lf 139646432870405))))) (node (node (node (node (lf 1138821) (lf 1080963973643681797) (lf 936857586895552582) (lf 1138821)) (node (lf 7583703057) (lf 1035945568885194804) (lf 7583703057) (lf 7583703057)) (node (lf 9224371956382669815962) (lf 1022425976594284558) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2089087) (lf 8191237152325639897102) (lf 2089087) (lf 2089087))) (node (node (lf 11476770955) (lf 139646903238734) (lf 11476770955) (lf 11476770955)) (node (lf 12752191664) (lf 8855473083357955145782) (lf 12752191664) (lf 12752191664)) (node (lf 1892455) (lf 138001461313572) (lf 1892455) (lf 1892455)) (node (lf 3260721) (lf 104463671230486) (lf 3260721) (lf 3260721))) (node (node (lf 14295408787) (lf 1117018060839911524) (lf 14295408787) (lf 14295408787)) (node (lf 1679437) (lf 1035947767908483150) (lf 1679437) (lf 1679437)) (node (lf 1859755) (lf 1044959922884509788) (lf 1859755) (lf 1859755)) (node (lf 3318163) (lf 7674638252865355120666) (lf 3318163) (lf 3318163))) (node (node (lf 55528357437477) (lf 116556554731564) (lf 55528357437477) (lf 55528357437477)) (node (lf 51132995510293) (lf 8855464095949909688410) (lf 51132995510293) (lf 51132995510293)) (node (lf 2056437) (lf 8191020979543525720078) (lf 2056437) (lf 2056437)) (node (lf 100064484048940) (lf 8560081973902582349860) (lf 100064484048940) (lf 100064484048940)))) (node (node (node (lf 106501) (lf 112159246368844) (lf 8560289170271767347292) (lf 106501)) (node (lf 11363716797751741530148) (lf 126452159529012) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 1810645) (lf 1022431474555158548) (lf 1810645) (lf 1810645)) (node (lf 3227907) (lf 8191029990041315360788) (lf 3227907) (lf 3227907))) (node (node (lf 1171471) (lf 116556554731525) (lf 1171471) (lf 1171471)) (node (lf 125908377215173) (lf 1144026463994495052) (lf 125908377215173) (lf 125908377215173)) (node (lf 57731273498665) (lf 1022438072832983078) (lf 57731273498665) (lf 57731273498665)) (node (lf 3309881) (lf 7305658333195195957270) (lf 3309881) (lf 3309881))) (node (node (lf 2214797335) (lf 1144040757645852677) (lf 2214797335) (lf 2214797335)) (node (lf 121510062301381) (lf 136347764326478) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175177933) (lf 675616912067182604) (lf 16175177933) (lf 16175177933)) (node (lf 3359083) (lf 104464610787360) (lf 3359083) (lf 3359083))) (node (node (lf 88859811120682653817520134) (lf 1117018059967332396) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 9003002017000365523092) (lf 1035953266943115364) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121131093) (lf 6789095451536813932558) (lf 8121131093) (lf 8121131093)) (node (lf 136348368306220) (lf 8191291207615796346916) (lf 136348368306220) (lf 136348368306220)))) (node (node (node (lf 1630343) (lf 112158508154885) (lf 1630343) (lf 1630343)) (node (lf 9076653869361651925158) (lf 918834387863830582) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 17114587351) (lf 1022431474689376278) (lf 17114587351) (lf 17114587351)) (node (lf 3326221) (lf 999880487445200916) (lf 3326221) (lf 3326221))) (node (node (lf 3288604689) (lf 1080981567239487574) (lf 3288604689) (lf 3288604689)) (node (lf 1035945575462789254) (lf 8412697194487219961932) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 136904835916005) (lf 1130525564072607792) (lf 136904835916005) (lf 136904835916005)) (node (lf 3457357) (lf 891817189890899990) (lf 3457357) (lf 3457357))) (node (node (lf 14698111123) (lf 1144050653250650117) (lf 14698111123) (lf 14698111123)) (node (lf 100949364644900102929465414) (lf 9150611997831264501844) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718439) (lf 882782497342226444) (lf 17114718439) (lf 17114718439)) (node (lf 3424633) (lf 1044931877552914464) (lf 3424633) (lf 3424633))) (node (node (lf 3825541157) (lf 963870381587218484) (lf 3825541157) (lf 3825541157)) (node (lf 122609976631447) (lf 1144050653250683000) (lf 122609976631447) (lf 122609976631447)) (node (lf 8121147447) (lf 999877188910317582) (lf 8121147447) (lf 8121147447)) (node (lf 117656670355508) (lf 7305739412282139934768) (lf 117656670355508) (lf 117656670355508)))) (node (node (node (lf 1187973) (lf 125351037091845) (lf 1187973) (lf 1187973)) (node (lf 136901614297257) (lf 8412679167994082541622) (lf 136901614297257) (lf 136901614297257)) (node (lf 1859747) (lf 124805575901216) (lf 1859747) (lf 1859747)) (node (lf 3195173) (lf 8560181044298291658772) (lf 3195173) (lf 3195173))) (node (node (lf 10403094675) (lf 1080983766262743130) (lf 10403094675) (lf 10403094675)) (node (lf 1712329) (lf 1080976069077368908) (lf 1712329) (lf 1712329)) (node (lf 9150666052579047833768) (lf 1022425980218163268) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3408215) (lf 8191345243114743496726) (lf 3408215) (lf 3408215))) (node (node (lf 6375612439) (lf 954875276826345516) (lf 6375612439) (lf 6375612439)) (node (lf 16174948497) (lf 9150566962934502342742) (lf 16174948497) (lf 16174948497)) (node (lf 1085498367919587504) (lf 8191183108030599725068) (lf 1085498367919587504) (lf 1085498367919587504)) (node (lf 3473791) (lf 999907975236206624) (lf 3473791) (lf 3473791))) (node (node (lf 11476942986) (lf 116553870327860) (lf 11476942986) (lf 11476942986)) (node (lf 1117010369560772760) (lf 1022398488803180558) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16577650871) (lf 8191147080333092323342) (lf 16577650871) (lf 16577650871)) (node (lf 918834388602028086) (lf 8560226095687728234544) (lf 918834388602028086) (lf 918834388602028086))))) (node (node (node (node (lf 1138823) (lf 1116992771199516677) (lf 1044949475510779984) (lf 1138823)) (node (lf 131953274978448) (lf 1144031961552699444) (lf 131953274978448) (lf 131953274978448)) (node (lf 68725718605901) (lf 1022439170734014478) (lf 68725718605901) (lf 68725718605901)) (node (lf 140203773386943) (lf 8191246159524894654478) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 13624270987) (lf 1026937269984591877) (lf 13624270987) (lf 13624270987)) (node (lf 14161584323) (lf 9150666024534118629430) (lf 14161584323) (lf 14161584323)) (node (lf 108203214782563297027211302) (lf 1022431475628900388) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3424565) (lf 990874387567869974) (lf 3424565) (lf 3424565))) (node (node (lf 3691192343) (lf 1144039658134208517) (lf 3691192343) (lf 3691192343)) (node (lf 42336231399437) (lf 1144034160575987790) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941613) (lf 6051171644292049518604) (lf 1941613) (lf 1941613)) (node (lf 3424613) (lf 7305739400187512029210) (lf 3424613) (lf 3424613))) (node (node (lf 88255274378863047984037892) (lf 1035945568885194796) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12544308438262509764628) (lf 8855473103149164445786) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 2056439) (lf 6124994650483552600078) (lf 2056439) (lf 2056439)) (node (lf 9060335660) (lf 7674674287159932289060) (lf 9060335660) (lf 9060335660)))) (node (node (node (lf 1155205) (lf 981896877879017548) (lf 1155205) (lf 1155205)) (node (lf 11437512781245968695334) (lf 1144046255204073524) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 52232909938767) (lf 1022401787874983958) (lf 52232909938767) (lf 52232909938767)) (node (lf 3514795) (lf 7305604288900155785236) (lf 3514795) (lf 3514795))) (node (node (lf 79174434898054) (lf 1144030862511161428) (lf 79174434898054) (lf 79174434898054)) (node (lf 8412670170696942895236) (lf 8486457149184428113996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66527500755017) (lf 1044959919260631078) (lf 66527500755017) (lf 66527500755017)) (node (lf 3473723) (lf 855780696290361366) (lf 3473723) (lf 3473723))) (node (node (lf 3825475609) (lf 1117024657037197319) (lf 3825475609) (lf 3825475609)) (node (lf 8117504253868195217548) (lf 8855401042256591503444) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584211047) (lf 7231799293808627335180) (lf 7584211047) (lf 7584211047)) (node (lf 3506539) (lf 990882084149297184) (lf 3506539) (lf 3506539))) (node (node (lf 127005875298467) (lf 1117019159478976556) (lf 127005875298467) (lf 127005875298467)) (node (lf 52232641372183) (lf 1117018060235931748) (lf 52232641372183) (lf 52232641372183)) (node (lf 8389566517) (lf 7674539167076483022862) (lf 8389566517) (lf 8389566517)) (node (lf 139646432804869) (lf 7674638259462424887334) (lf 139646432804869) (lf 139646432804869)))) (node (node (node (lf 598021) (lf 1144026464464650316) (lf 598021) (lf 598021)) (node (lf 9076653868811560468630) (lf 1026920777310126134) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14967087313) (lf 1044959918186889238) (lf 14967087313) (lf 14967087313)) (node (lf 3277077) (lf 855775198597922836) (lf 3277077) (lf 3277077))) (node (node (lf 11879456911) (lf 1117010364392734806) (lf 11879456911) (lf 11879456911)) (node (lf 5436416071) (lf 981896877275037772) (lf 5436416071) (lf 5436416071)) (node (lf 136904835915945) (lf 138001461477432) (lf 136904835915945) (lf 136904835915945)) (node (lf 3490127) (lf 1044939577221775382) (lf 3490127) (lf 3490127))) (node (node (lf 14832328853) (lf 139646903238780) (lf 14832328853) (lf 14832328853)) (node (lf 1712209) (lf 9150621005030519259220) (lf 1712209) (lf 1712209)) (node (lf 7584161841) (lf 7231862344203410636812) (lf 7584161841) (lf 7584161841)) (node (lf 3219847) (lf 936849882931986464) (lf 3219847) (lf 3219847))) (node (node (lf 7046897705) (lf 1080963973643681844) (lf 7046897705) (lf 7046897705)) (node (lf 16711868629) (lf 1022399588180606988) (lf 16711868629) (lf 16711868629)) (node (lf 7986798679) (lf 6789140487533087719438) (lf 7986798679) (lf 7986798679)) (node (lf 126450682724357) (lf 990896383438061616) (lf 126450682724357) (lf 126450682724357)))) (node (node (node (lf 1253521) (lf 126452763508814) (lf 1253521) (lf 1253521)) (node (lf 1116994424628641944) (lf 9371909859828724056118) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 107598678076773038304280612) (lf 15235268640) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3309863) (lf 6493947550754970746902) (lf 3309863) (lf 3309863))) (node (node (lf 12013723795) (lf 119855089664005) (lf 12013723795) (lf 12013723795)) (node (lf 5302231115) (lf 1144026463994871884) (lf 5302231115) (lf 5302231115)) (node (lf 909411) (lf 1044959921273897028) (lf 909411) (lf 909411)) (node (lf 3539287) (lf 104463939665946) (lf 3539287) (lf 3539287))) (node (node (lf 6375563279) (lf 1080976068271767596) (lf 6375563279) (lf 6375563279)) (node (lf 6107603027) (lf 8855464093750886432854) (lf 6107603027) (lf 6107603027)) (node (lf 1085497268139327664) (lf 8560226075896518934540) (lf 1085497268139327664) (lf 1085497268139327664)) (node (lf 3244417) (lf 999920069864292384) (lf 3244417) (lf 3244417))) (node (node (lf 11068532859376786243596) (lf 136347495546932) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12765570287955625000986) (lf 1022401787338113038) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 13872496543863466164280) (lf 7674674275065304383502) (lf 13872496543863466164280) (lf 13872496543863466164280)) (node (lf 954863182198259717) (lf 1044939579503476792) (lf 954863182198259717) (lf 954863182198259717)))))) (node (node (node (node (node (lf 155655) (lf 981884783251111990) (lf 7674737348549831868472) (lf 155655)) (node (lf 166033638162446) (lf 1026937269984591924) (lf 166033638162446) (lf 166033638162446)) (node (lf 122610245066955) (lf 1130494775464869902) (lf 122610245066955) (lf 122610245066955)) (node (lf 16712016057) (lf 936853185627815950) (lf 16712016057) (lf 16712016057))) (node (node (lf 1646761) (lf 136347495546885) (lf 1646761) (lf 1646761)) (node (lf 21072592922) (lf 981884782647132214) (lf 21072592922) (lf 21072592922)) (node (lf 134705812644005) (lf 124809468690464) (lf 134705812644005) (lf 134705812644005)) (node (lf 3522861) (lf 7674539171474529533974) (lf 3522861) (lf 3522861))) (node (node (lf 1220629) (lf 1035953265466703877) (lf 1220629) (lf 1220629)) (node (lf 6107521035) (lf 981902372551442510) (lf 6107521035) (lf 6107521035)) (node (lf 2056429) (lf 1022438075651555408) (lf 2056429) (lf 2056429)) (node (lf 3490139) (lf 999883785980084250) (lf 3490139) (lf 3490139))) (node (node (lf 2617548835) (lf 131948912164908) (lf 2617548835) (lf 2617548835)) (node (lf 14698586323) (lf 1035945570361720918) (lf 14698586323) (lf 14698586323)) (node (lf 974931) (lf 666610812324053006) (lf 974931) (lf 974931)) (node (lf 126452897726469) (lf 7305658340891777351716) (lf 126452897726469) (lf 126452897726469)))) (node (node (node (lf 1335435) (lf 100064484622390) (lf 8191291225207982391364) (lf 1335435)) (node (lf 12282388643) (lf 1144034160575987764) (lf 12282388643) (lf 12282388643)) (node (lf 14832853205) (lf 124804502126612) (lf 14832853205) (lf 14832853205)) (node (lf 8523849849) (lf 8560280120191559106574) (lf 8523849849) (lf 8523849849))) (node (node (lf 9887652990688889487364) (lf 1035944471588290644) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 55530505183301) (lf 1144014369366966326) (lf 55530505183301) (lf 55530505183301)) (node (lf 8781695141208057757862) (lf 1022418281623388198) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3424567) (lf 7674584207470803320854) (lf 3424567) (lf 3424567))) (node (node (lf 819738705199775878) (lf 1080990363466727526) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 51132727140365) (lf 1080990361923141710) (lf 51132727140365) (lf 51132727140365)) (node (lf 8389501029) (lf 7674485122781442850828) (lf 8389501029) (lf 8389501029)) (node (lf 3408231) (lf 1044939577490210842) (lf 3408231) (lf 3408231))) (node (node (lf 1026913085091496068) (lf 1026940568519524396) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 14832804037) (lf 1080983765658763354) (lf 14832804037) (lf 14832804037)) (node (lf 1859795) (lf 7305586271203111387150) (lf 1859795) (lf 1859795)) (node (lf 119855693643820) (lf 8117450188125295378468) (lf 119855693643820) (lf 119855693643820)))) (node (node (node (lf 122887) (lf 1035940073407561804) (lf 122887) (lf 122887)) (node (lf 105015777091735) (lf 7822338321638029361206) (lf 105015777091735) (lf 105015777091735)) (node (lf 8523604059) (lf 1022413882503069718) (lf 8523604059) (lf 8523604059)) (node (lf 3227913) (lf 792714901499150356) (lf 3227913) (lf 3227913))) (node (node (lf 1140973581) (lf 1026938369496236037) (lf 1140973581) (lf 1140973581)) (node (lf 56630687948871) (lf 8043744298613848326220) (lf 56630687948871) (lf 56630687948871)) (node (lf 66527500738633) (lf 1022424879364341808) (lf 66527500738633) (lf 66527500738633)) (node (lf 3227973) (lf 855785094336938006) (lf 3227973) (lf 3227973))) (node (node (lf 1253525) (lf 1144046255204073477) (lf 1253525) (lf 1253525)) (node (lf 44535523139655) (lf 8486484175180238897236) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927759) (lf 8559964867118130970636) (lf 7449927759) (lf 7449927759)) (node (lf 3359091) (lf 936839987327189024) (lf 3359091) (lf 3359091))) (node (node (lf 1035927981061849222) (lf 1144046255204073516) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14967038163) (lf 9372026979807314968678) (lf 14967038163) (lf 14967038163)) (node (lf 16712114389) (lf 792711602964267022) (lf 16712114389) (lf 16712114389)) (node (lf 112159112134708) (lf 8560118003799113007142) (lf 112159112134708) (lf 112159112134708)))) (node (node (node (lf 598057) (lf 116557292929102) (lf 598057) (lf 598057)) (node (lf 11511025036863824265240) (lf 8043735279319965663286) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 827491) (lf 1022418280818081818) (lf 827491) (lf 827491)) (node (lf 3490079) (lf 8117396136133673811988) (lf 3490079) (lf 3490079))) (node (node (lf 936845489248256140) (lf 1144031962157006934) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 13490512069) (lf 1026932873548824652) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899561) (lf 1022439173552586808) (lf 136904835899561) (lf 136904835899561)) (node (lf 3342673) (lf 7674737329858134196246) (lf 3342673) (lf 3342673))) (node (node (lf 1810581) (lf 136347495333932) (lf 1810581) (lf 1810581)) (node (lf 12396716465226405969936) (lf 9372026969911710318676) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 132507192074417) (lf 7674638245168773726220) (lf 132507192074417) (lf 132507192074417)) (node (lf 3473789) (lf 114361960628256) (lf 3473789) (lf 3473789))) (node (node (lf 11879653541) (lf 963882476215304244) (lf 11879653541) (lf 11879653541)) (node (lf 16711868569) (lf 138001461116940) (lf 16711868569) (lf 16711868569)) (node (lf 16712130775) (lf 8560027918612425900046) (lf 16712130775) (lf 16712130775)) (node (lf 136348502523956) (lf 8191237171017337569328) (lf 136348502523956) (lf 136348502523956))))) (node (node (node (node (lf 286739) (lf 1035927976698888197) (lf 8191291218610912624696) (lf 286739)) (node (lf 3288702993) (lf 116556554731572) (lf 3288702993) (lf 3288702993)) (node (lf 9224371956933029675162) (lf 104463134908430) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8389566557) (lf 7305793436785970806798) (lf 8389566557) (lf 8389566557))) (node (node (lf 1812045835) (lf 8926494798) (lf 1812045835) (lf 1812045835)) (node (lf 1564849) (lf 9150611981338590085174) (lf 1564849) (lf 1564849)) (node (lf 8707908163813707907236) (lf 1022413883442593828) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3457327) (lf 747680004065984534) (lf 3457327) (lf 3457327))) (node (node (lf 83418980840614172431630340) (lf 1080989263820882020) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 14698504387) (lf 1117010363385823310) (lf 14698504387) (lf 14698504387)) (node (lf 1958091) (lf 999920070199853148) (lf 1958091) (lf 1958091)) (node (lf 3277149) (lf 8191093043734633545754) (lf 3277149) (lf 3277149))) (node (node (lf 12013854883) (lf 981901273039798316) (lf 12013854883) (lf 12013854883)) (node (lf 8043744303020015894674) (lf 1117010363654537302) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 855765302590472206) (lf 679987) (lf 679987)) (node (lf 139647037456389) (lf 7305703376888051138596) (lf 139647037456389) (lf 139647037456389)))) (node (node (node (lf 1597603) (lf 1144014369970962486) (lf 8560289158177139441734) (lf 1597603)) (node (lf 31339638464533) (lf 1144039658134208564) (lf 31339638464533) (lf 31339638464533)) (node (lf 14832853205) (lf 1022418280415428628) (lf 14832853205) (lf 14832853205)) (node (lf 211114689265784) (lf 6789077440436839301140) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 13758472331) (lf 1117009263874179077) (lf 13758472331) (lf 13758472331)) (node (lf 97926681079912863791333380) (lf 1080976068271784012) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 62129454243941) (lf 1022425978204897318) (lf 62129454243941) (lf 62129454243941)) (node (lf 3211577) (lf 6494001593950499291158) (lf 3211577) (lf 3211577))) (node (node (lf 963870385950048390) (lf 126452159528965) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 100344827939109294114947140) (lf 1117024657037197390) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8389500973) (lf 7231790286609372577804) (lf 8389500973) (lf 8389500973)) (node (lf 3539303) (lf 8560289133987883630618) (lf 3539303) (lf 3539303))) (node (node (lf 6912548903) (lf 1144034160575987756) (lf 6912548903) (lf 6912548903)) (node (lf 14295802005) (lf 1144034160576266330) (lf 14295802005) (lf 14295802005)) (node (lf 2007157) (lf 8559964868217642598414) (lf 2007157) (lf 2007157)) (node (lf 126452897726508) (lf 8117459195324550135844) (lf 126452897726508) (lf 126452897726508)))) (node (node (node (lf 1171591) (lf 1117004865827602437) (lf 1171591) (lf 1171591)) (node (lf 105015642742935) (lf 8486421108292781178934) (lf 105015642742935) (lf 105015642742935)) (node (lf 8523604047) (lf 138001461198870) (lf 8523604047) (lf 8523604047)) (node (lf 3195149) (lf 891794094777696276) (lf 3195149) (lf 3195149))) (node (node (lf 2214731789) (lf 1035945570965700694) (lf 2214731789) (lf 2214731789)) (node (lf 963880284776317062) (lf 9150548943038434689100) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 108807751488355205487591464) (lf 1130517867491098672) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 3227975) (lf 8191183113528157863958) (lf 3227975) (lf 3227975))) (node (node (lf 6107127827) (lf 136347764326405) (lf 6107127827) (lf 6107127827)) (node (lf 52232238784527) (lf 9371927890719907987540) (lf 52232238784527) (lf 52232238784527)) (node (lf 909391) (lf 792710503452639244) (lf 909391) (lf 909391)) (node (lf 3539315) (lf 936845484885409824) (lf 3539315) (lf 3539315))) (node (node (lf 3825541159) (lf 918834384642424884) (lf 3825541159) (lf 3825541159)) (node (lf 14967038103) (lf 1117024657305698416) (lf 14967038103) (lf 14967038103)) (node (lf 8523817079) (lf 891790796242812942) (lf 8523817079) (lf 8523817079)) (node (lf 116553870114821) (lf 7674737338654227218470) (lf 116553870114821) (lf 116553870114821)))) (node (node (node (lf 1253511) (lf 119852807864325) (lf 1253511) (lf 1253511)) (node (lf 12416639145) (lf 954863184882860086) (lf 12416639145) (lf 12416639145)) (node (lf 1876195) (lf 1022431474957811738) (lf 1876195) (lf 1876195)) (node (lf 3277089) (lf 8560172037099036901396) (lf 3277089) (lf 3277089))) (node (node (lf 3422724115) (lf 1035947767908483077) (lf 3422724115) (lf 3422724115)) (node (lf 14027399365) (lf 1035940072803582028) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579048063144) (lf 138003609010270) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3473749) (lf 8117504223624242528278) (lf 3473749) (lf 3473749))) (node (node (lf 2214813711) (lf 1080963973643681836) (lf 2214813711) (lf 2214813711)) (node (lf 14027432081) (lf 8412697199984778100822) (lf 14027432081) (lf 14027432081)) (node (lf 132507057660081) (lf 7231952416195958210572) (lf 132507057660081) (lf 132507057660081)) (node (lf 3383707) (lf 936856480001851424) (lf 3383707) (lf 3383707))) (node (node (lf 15637815465) (lf 1117004865827602484) (lf 15637815465) (lf 15637815465)) (node (lf 16711852185) (lf 1022438071088152588) (lf 16711852185) (lf 16711852185)) (node (lf 17114783927) (lf 855780695753490446) (lf 17114783927) (lf 17114783927)) (node (lf 139646903238708) (lf 8560181059691454447664) (lf 139646903238708) (lf 139646903238708))))) (node (node (node (node (lf 1204357) (lf 1080963975053443126) (lf 999907981678854214) (lf 1204357)) (node (lf 11216124826914660876304) (lf 1080981565829988404) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 1810525) (lf 1130512367651176462) (lf 1810525) (lf 1810525)) (node (lf 8523800687) (lf 8560172033800502018062) (lf 8523800687) (lf 8523800687))) (node (node (lf 13624254603) (lf 139647037456462) (lf 13624254603) (lf 13624254603)) (node (lf 4765294659) (lf 9150620988537844842550) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 1022424878559035428) (lf 57731273252903) (lf 57731273252903)) (node (lf 3309873) (lf 882787994900365334) (lf 3309873) (lf 3309873))) (node (node (lf 14295441557) (lf 125352647884805) (lf 14295441557) (lf 14295441557)) (node (lf 51132727140427) (lf 1080983764853276750) (lf 51132727140427) (lf 51132727140427)) (node (lf 2056395) (lf 1044959923018727518) (lf 2056395) (lf 2056395)) (node (lf 3514795) (lf 8191147086930162090010) (lf 3514795) (lf 3514795))) (node (node (lf 55528894308389) (lf 1144030862041055276) (lf 55528894308389) (lf 55528894308389)) (node (lf 12544308438262509879364) (lf 9150612001129799385178) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 2007267) (lf 5682272792713718054926) (lf 2007267) (lf 2007267)) (node (lf 112159112134700) (lf 855785095276462116) (lf 112159112134700) (lf 112159112134700)))) (node (node (node (lf 172037) (lf 954875280114745420) (lf 172037) (lf 172037)) (node (lf 11363716796102272647188) (lf 1144040757645852724) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 1810637) (lf 1022438071625023508) (lf 1810637) (lf 1810637)) (node (lf 3293443) (lf 693635708623208468) (lf 3293443) (lf 3293443))) (node (node (lf 139279) (lf 116557159039060) (lf 139279) (lf 139279)) (node (lf 125908377247941) (lf 7896161338824648720460) (lf 125908377247941) (lf 125908377247941)) (node (lf 66528037642343) (lf 1022439172344627238) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 7674593214670058078230) (lf 3359035) (lf 3359035))) (node (node (lf 3825410071) (lf 1144040758115811430) (lf 3825410071) (lf 3825410071)) (node (lf 114912724033677) (lf 1144050653250650190) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906676941) (lf 6051207673089068548108) (lf 15906676941) (lf 15906676941)) (node (lf 3391851) (lf 882795691481792544) (lf 3391851) (lf 3391851))) (node (node (lf 100616656707747) (lf 125352647884844) (lf 100616656707747) (lf 100616656707747)) (node (lf 1761367) (lf 9371981942711529554020) (lf 1761367) (lf 1761367)) (node (lf 8121131061) (lf 855768601125404686) (lf 8121131061) (lf 8121131061)) (node (lf 8321859589) (lf 8560280132286187012132) (lf 8321859589) (lf 8321859589)))) (node (node (node (lf 335879) (lf 112159112527948) (lf 335879) (lf 335879)) (node (lf 9076653869361651925142) (lf 9371864823832450269238) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 140202699612375) (lf 990874388038123542) (lf 140202699612375) (lf 140202699612375)) (node (lf 3178773) (lf 7231862348601457147924) (lf 3178773) (lf 3178773))) (node (node (lf 5436088337) (lf 1080981565829988359) (lf 5436088337) (lf 5436088337)) (node (lf 1035945575395639430) (lf 8486484170782192386124) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 136905372803303) (lf 1044959919931719728) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408207) (lf 936853186164686870) (lf 3408207) (lf 3408207))) (node (node (lf 14698111115) (lf 1144050653720461432) (lf 14698111115) (lf 14698111115)) (node (lf 100949364644900102929465358) (lf 1026937271595335764) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139654084813030) (lf 936825693675978764) (lf 139654084813030) (lf 139654084813030)) (node (lf 3449251) (lf 104465953128480) (lf 3449251) (lf 3449251))) (node (node (lf 7046766629) (lf 981884780365135924) (lf 7046766629) (lf 7046766629)) (node (lf 135804653068487) (lf 639588119544446988) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523800679) (lf 1044913185855111182) (lf 8523800679) (lf 8523800679)) (node (lf 119855693643828) (lf 7674674293757002055728) (lf 119855693643828) (lf 119855693643828)))) (node (node (node (lf 1253509) (lf 125353251864654) (lf 1253509) (lf 1253509)) (node (lf 136901614297241) (lf 8855401025763917086774) (lf 136901614297241) (lf 136901614297241)) (node (lf 1876069) (lf 124805710135328) (lf 1876069) (lf 1876069)) (node (lf 3227941) (lf 8117504222524730900500) (lf 3227941) (lf 3227941))) (node (node (lf 12013707411) (lf 1117012562409111557) (lf 12013707411) (lf 12013707411)) (node (lf 15638077641) (lf 9372026965513663807564) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052578913616040) (lf 1022431477776384068) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3424599) (lf 8560289131788860375062) (lf 3424599) (lf 3424599))) (node (node (lf 6375612431) (lf 963882476215304236) (lf 6375612431) (lf 6375612431)) (node (lf 1080978823225868432) (lf 981902374833176662) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 8892402629997261095088) (lf 7305793435686459179020) (lf 8892402629997261095088) (lf 8892402629997261095088)) (node (lf 3506559) (lf 1044943972181000224) (lf 3506559) (lf 3506559))) (node (node (lf 26941055082509) (lf 117653516173364) (lf 26941055082509) (lf 26941055082509)) (node (lf 1794139) (lf 675618016075104270) (lf 1794139) (lf 1794139)) (node (lf 2039929) (lf 8560081961807954444302) (lf 2039929) (lf 2039929)) (node (lf 100060793061381) (lf 8191345257408394657840) (lf 100060793061381) (lf 100060793061381))))) (node (node (node (node (lf 1204359) (lf 1116992772072472630) (lf 7674737355146901635140) (lf 1204359)) (node (lf 1466419) (lf 1026940568519524404) (lf 1466419) (lf 1466419)) (node (lf 68725718556749) (lf 1130525561790906382) (lf 68725718556749) (lf 68725718556749)) (node (lf 1148555360443678942) (lf 8560181040999756775438) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 11476885643) (lf 1026937272199315540) (lf 11476885643) (lf 11476885643)) (node (lf 13624729795) (lf 1080963974449463350) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 1022438072698765348) (lf 131407277777063) (lf 131407277777063)) (node (lf 3473717) (lf 999881586956828694) (lf 3473717) (lf 3473717))) (node (node (lf 5838675991) (lf 1144039658604183652) (lf 5838675991) (lf 5838675991)) (node (lf 51132458688525) (lf 1035953265466703950) (lf 51132458688525) (lf 51132458688525)) (node (lf 7584194661) (lf 6493893502061884063756) (lf 7584194661) (lf 7584194661)) (node (lf 3457381) (lf 7674674281662374150170) (lf 3457381) (lf 3457381))) (node (node (lf 88255274414891845003001860) (lf 1080981565829988396) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 14832804051) (lf 9150621008329054142554) (lf 14832804051) (lf 14832804051)) (node (lf 2023651) (lf 6493929531958414721038) (lf 2023651) (lf 2023651)) (node (lf 116553870049285) (lf 8117396144929766834212) (lf 116553870049285) (lf 116553870049285)))) (node (node (node (lf 1220741) (lf 981896878013235276) (lf 1220741) (lf 1220741)) (node (lf 11437512781245968695318) (lf 136347764326452) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 69825364451415) (lf 124804636344342) (lf 69825364451415) (lf 69825364451415)) (node (lf 3547567) (lf 7674539170375017906196) (lf 3547567) (lf 3547567))) (node (node (lf 79174434898054) (lf 1144030862041055239) (lf 79174434898054) (lf 79174434898054)) (node (lf 8412670172896167501956) (lf 8855392030659290234956) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 66527500754985) (lf 828759095103651888) (lf 66527500754985) (lf 66527500754985)) (node (lf 3506491) (lf 7674638250666331865110) (lf 3506491) (lf 3506491))) (node (node (lf 10268893333) (lf 131949717749765) (lf 10268893333) (lf 10268893333)) (node (lf 8707800064226900869260) (lf 9150548947436481200212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 8523751535) (lf 7305586270103599759372) (lf 8523751535) (lf 8523751535)) (node (lf 3539307) (lf 999889283538255904) (lf 3539307) (lf 3539307))) (node (node (lf 819747502366670982) (lf 126452159529004) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 12618104422856248672326) (lf 9372063007504822370404) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7852564565) (lf 8117261024846317568014) (lf 7852564565) (lf 7852564565)) (node (lf 139646903238700) (lf 8560081975002093977638) (lf 139646903238700) (lf 139646903238700)))) (node (node (node (lf 204817) (lf 1144026463994478599) (lf 204817) (lf 204817)) (node (lf 1515577) (lf 1080963973643878454) (lf 1515577) (lf 1515577)) (node (lf 1827025) (lf 124804904779802) (lf 1827025) (lf 1827025)) (node (lf 3293461) (lf 7305658332095684329492) (lf 3293461) (lf 3293461))) (node (node (lf 14026940559) (lf 117656066375685) (lf 14026940559) (lf 14026940559)) (node (lf 7047028807) (lf 9371927886321861476428) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803301) (lf 1022424879901212728) (lf 136905372803301) (lf 136905372803301)) (node (lf 3539279) (lf 7305793441184017317910) (lf 3539279) (lf 3539279))) (node (node (lf 1269901) (lf 139646433460231) (lf 1269901) (lf 1269901)) (node (lf 62127843434573) (lf 1035944470850093140) (lf 62127843434573) (lf 62127843434573)) (node (lf 62129454063665) (lf 8191093036038052151308) (lf 62129454063665) (lf 62129454063665)) (node (lf 3375485) (lf 990893079265738784) (lf 3375485) (lf 3375485))) (node (node (lf 11342766245) (lf 1116992771199516724) (lf 11342766245) (lf 11342766245)) (node (lf 14430150809) (lf 124803965255692) (lf 14430150809) (lf 14430150809)) (node (lf 7986798647) (lf 855774098683625486) (lf 7986798647) (lf 7986798647)) (node (lf 126452763508788) (lf 999903582692818992) (lf 126452763508788) (lf 126452763508788)))) (node (node (node (lf 1384593) (lf 126452897726542) (lf 1384593) (lf 1384593)) (node (lf 2572338) (lf 8412697182392592056374) (lf 2572338) (lf 2572338)) (node (lf 107598678076771388835266596) (lf 124807723647008) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3375405) (lf 6789095455934860443670) (lf 3375405) (lf 3375405))) (node (node (lf 14161207443) (lf 119855693922394) (lf 14161207443) (lf 14161207443)) (node (lf 6107537483) (lf 981901273039798350) (lf 6107537483) (lf 6107537483)) (node (lf 811083) (lf 1022431477910601798) (lf 811083) (lf 811083)) (node (lf 3359067) (lf 882790193923620890) (lf 3359067) (lf 3359067))) (node (node (lf 6375530511) (lf 1117004865827602476) (lf 6375530511) (lf 6375530511)) (node (lf 6107619411) (lf 9150611998930776129622) (lf 6107619411) (lf 6107619411)) (node (lf 974965) (lf 8560280119092047478796) (lf 974965) (lf 974965)) (node (lf 3309953) (lf 1044956066809085984) (lf 3309953) (lf 3309953))) (node (node (lf 1351139265060642828) (lf 8322138164) (lf 1351139265060642828) (lf 1351139265060642828)) (node (lf 12765570287955624935450) (lf 78071969611790) (lf 12765570287955624935450) (lf 12765570287955624935450)) (node (lf 16712130793) (lf 8191183109130111352846) (lf 16712130793) (lf 16712130793)) (node (lf 954863185486839862) (lf 7674728341350577111096) (lf 954863185486839862) (lf 954863185486839862)))))) (node (node (node (node (node (lf 548871) (lf 981884783385329718) (lf 8117459206319666413624) (lf 548871)) (node (lf 166033638080526) (lf 1035944469373550644) (lf 166033638080526) (lf 166033638080526)) (node (lf 122610245066907) (lf 792711606386950158) (lf 122610245066907) (lf 122610245066907)) (node (lf 1121531563521933496) (lf 990896381156360206) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 7379454317793767374980) (lf 136348368306254) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 17114325175) (lf 9371927874227233570870) (lf 17114325175) (lf 17114325175)) (node (lf 128108474179749) (lf 138003608223776) (lf 128108474179749) (lf 128108474179749)) (node (lf 3359023) (lf 8117261029244364079126) (lf 3359023) (lf 3359023))) (node (node (lf 46732801155093) (lf 1035953267547095140) (lf 46732801155093) (lf 46732801155093)) (node (lf 13758980291) (lf 1026938369496236110) (lf 13758980291) (lf 13758980291)) (node (lf 1941707) (lf 1022439175163199568) (lf 1941707) (lf 1941707)) (node (lf 3539291) (lf 1044919782924877850) (lf 3539291) (lf 3539291))) (node (node (lf 11208532131) (lf 136347495546924) (lf 11208532131) (lf 11208532131)) (node (lf 14698602707) (lf 9150666042126304673878) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 6051198666989325418510) (lf 974899) (lf 974899)) (node (lf 136348368306183) (lf 8560036937906308562980) (lf 136348368306183) (lf 136348368306183)))) (node (node (node (lf 1597579) (lf 100064618840118) (lf 8560226106682844512324) (lf 1597579)) (node (lf 12282388627) (lf 1035953265466703924) (lf 12282388627) (lf 12282388627)) (node (lf 14832853197) (lf 1022407285298987028) (lf 14832853197) (lf 14832853197)) (node (lf 8523849841) (lf 8560289127390813863950) (lf 8523849841) (lf 8523849841))) (node (node (lf 9887797105876965343236) (lf 1080980466318344197) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 55531042054213) (lf 954875276826361932) (lf 55531042054213) (lf 55531042054213)) (node (lf 9076843046387410583718) (lf 124807321796646) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3473719) (lf 8117306065240637866006) (lf 3473719) (lf 3473719))) (node (node (lf 963853893275631750) (lf 1117019159478976517) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 51132458639373) (lf 1117019159478976590) (lf 51132458639373) (lf 51132458639373)) (node (lf 7315693645) (lf 8190993956846249820172) (lf 7315693645) (lf 7315693645)) (node (lf 3424615) (lf 8191246166121964421146) (lf 3424615) (lf 3424615))) (node (node (lf 125355399856260) (lf 1080983764853276716) (lf 125355399856260) (lf 125355399856260)) (node (lf 16443482325) (lf 9372026973210245202010) (lf 16443482325) (lf 16443482325)) (node (lf 1859763) (lf 7674521152677973508110) (lf 1859763) (lf 1859763)) (node (lf 125353251864620) (lf 8191237164420267802660) (lf 125353251864620) (lf 125353251864620)))) (node (node (node (lf 188423) (lf 1035940073541779532) (lf 188423) (lf 188423)) (node (lf 101717107859607) (lf 7896125297933001785398) (lf 101717107859607) (lf 101717107859607)) (node (lf 69825364418639) (lf 1130500273559961622) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260681) (lf 828743699054985236) (lf 3260681) (lf 3260681))) (node (node (lf 2214731791) (lf 1026938371710943318) (lf 2214731791) (lf 2214731791)) (node (lf 98531217821732469624815622) (lf 8412679180088710447180) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66528037642313) (lf 1022425978875985968) (lf 66528037642313) (lf 66528037642313)) (node (lf 3260741) (lf 7305739397988488773654) (lf 3260741) (lf 3260741))) (node (node (lf 1515673) (lf 1144046255673950320) (lf 1515673) (lf 1515673)) (node (lf 44535523139599) (lf 8855419056655101018196) (lf 44535523139599) (lf 44535523139599)) (node (lf 909415) (lf 7674539165976971395084) (lf 909415) (lf 909415)) (node (lf 3391859) (lf 1044926379994693664) (lf 3391859) (lf 3391859))) (node (node (lf 1384489) (lf 136347764326444) (lf 1384489) (lf 1384489)) (node (lf 14430134423) (lf 1117019159747559526) (lf 14430134423) (lf 14430134423)) (node (lf 16443547861) (lf 828740400520101902) (lf 16443547861) (lf 16443547861)) (node (lf 5234917381) (lf 891817190964641830) (lf 5234917381) (lf 5234917381)))) (node (node (node (lf 79791760605869320014184452) (lf 117653516173317) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 94300641405253634983526424) (lf 8412670160794827784246) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 843875) (lf 138001461231642) (lf 843875) (lf 843875)) (node (lf 3522847) (lf 1044939577087557652) (lf 3522847) (lf 3522847))) (node (node (lf 1204243) (lf 1026940568519524357) (lf 1204243) (lf 1204243)) (node (lf 14027399367) (lf 9371972922318135263308) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803273) (lf 1044959920468590648) (lf 136905372803273) (lf 136905372803273)) (node (lf 3375445) (lf 8117459187627968741398) (lf 3375445) (lf 3375445))) (node (node (lf 1810573) (lf 8321925164) (lf 1810573) (lf 1810573)) (node (lf 14027432137) (lf 1117009264142909524) (lf 14027432137) (lf 14027432137)) (node (lf 132507191877809) (lf 8117360102938608271372) (lf 132507191877809) (lf 132507191877809)) (node (lf 3506557) (lf 120959030493216) (lf 3506557) (lf 3506557))) (node (node (lf 12416524453) (lf 981896874993221684) (lf 12416524453) (lf 12416524453)) (node (lf 1745097) (lf 1022424876948422668) (lf 1745097) (lf 1745097)) (node (lf 16712130743) (lf 855775198195269646) (lf 16712130743) (lf 16712130743)) (node (lf 8926494772) (lf 8560172052492199690288) (lf 8926494772) (lf 8926494772))))) (node (node (node (node (lf 548883) (lf 1035927978779656246) (lf 8560226100085774745656) (lf 548883)) (node (lf 7583703085) (lf 1144030862041055284) (lf 7583703085) (lf 7583703085)) (node (lf 9224371956933029609626) (lf 138001461133326) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389501021) (lf 7674728318260832927758) (lf 8389501021) (lf 8389501021))) (node (node (lf 9597722763) (lf 9060712526) (lf 9597722763) (lf 9597722763)) (node (lf 12819308721) (lf 1026920778920919094) (lf 12819308721) (lf 12819308721)) (node (lf 9003056068993060733092) (lf 1022418281489170468) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3522863) (lf 792716001010778134) (lf 3522863) (lf 3522863))) (node (node (lf 10182981059645083369476) (lf 1080989263955099748) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 14698504331) (lf 117656066375758) (lf 14698504331) (lf 14698504331)) (node (lf 1958059) (lf 1022439175968505948) (lf 1958059) (lf 1958059)) (node (lf 3293533) (lf 855775199000576026) (lf 3293533) (lf 3293533))) (node (node (lf 8338730055520019054755) (lf 1026937269984591916) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1744981) (lf 9372062999808240975958) (lf 1744981) (lf 1744981)) (node (lf 13651122103079349665842) (lf 7305577264003856629774) (lf 13651122103079349665842) (lf 13651122103079349665842)) (node (lf 8925904940) (lf 7674638258362913259556) (lf 8925904940) (lf 8925904940)))) (node (node (node (lf 7158066364012550996100) (lf 112155421147141) (lf 8560280156475442823248) (lf 7158066364012550996100)) (node (lf 64325255864341) (lf 1080990361923141684) (lf 64325255864341) (lf 64325255864341)) (node (lf 14832853197) (lf 1022424877485293588) (lf 14832853197) (lf 14832853197)) (node (lf 211114689265776) (lf 855766402504769556) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 13758505101) (lf 1117009264746889300) (lf 13758505101) (lf 13758505101)) (node (lf 125908377182403) (lf 1117004865827618892) (lf 125908377182403) (lf 125908377182403)) (node (lf 66527500755045) (lf 1130512369261789222) (lf 66527500755045) (lf 66527500755045)) (node (lf 3227961) (lf 6789149499130388987926) (lf 3227961) (lf 3227961))) (node (node (lf 1253401) (lf 126452763689062) (lf 1253401) (lf 1253401)) (node (lf 100344827885064449117683724) (lf 131949717749838) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 7315497005) (lf 7305577262904345001996) (lf 7315497005) (lf 7315497005)) (node (lf 3228009) (lf 792723697592205344) (lf 3228009) (lf 3228009))) (node (node (lf 6912532515) (lf 1035953265466703916) (lf 6912532515) (lf 6912532515)) (node (lf 16443416725) (lf 8855473108646722584676) (lf 16443416725) (lf 16443416725)) (node (lf 8389599349) (lf 693632410088325134) (lf 8389599349) (lf 8389599349)) (node (lf 131950321729580) (lf 8560181053094384680996) (lf 131950321729580) (lf 131950321729580)))) (node (node (node (lf 1237127) (lf 1117004866700378188) (lf 1237127) (lf 1237127)) (node (lf 135802505322647) (lf 8855355989767643299894) (lf 135802505322647) (lf 135802505322647)) (node (lf 14967070935) (lf 1022424877619511318) (lf 14967070935) (lf 14967070935)) (node (lf 3244301) (lf 936830091722489876) (lf 3244301) (lf 3244301))) (node (node (lf 3288473613) (lf 1035945571099918422) (lf 3288473613) (lf 3288473613)) (node (lf 1035937878814244998) (lf 963882478765523020) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 108807751488355205353373736) (lf 1022438073504071728) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3293511) (lf 8560117995003019984918) (lf 3293511) (lf 3293511))) (node (node (lf 221195) (lf 136348368339064) (lf 221195) (lf 221195)) (node (lf 43435743043599) (lf 8486529211176512684116) (lf 43435743043599) (lf 43435743043599)) (node (lf 16175194343) (lf 828739301008474124) (lf 16175194343) (lf 16175194343)) (node (lf 3252619) (lf 990888681219162144) (lf 3252619) (lf 3252619))) (node (node (lf 7046766631) (lf 100060793061428) (lf 7046766631) (lf 7046766631)) (node (lf 14430036119) (lf 9372063014101892137072) (lf 14430036119) (lf 14430036119)) (node (lf 8121147495) (lf 936826793187606542) (lf 8121147495) (lf 8121147495)) (node (lf 116557158711348) (lf 8560226090190170095654) (lf 116557158711348) (lf 116557158711348)))) (node (node (node (lf 1384583) (lf 119855693643854) (lf 1384583) (lf 1384583)) (node (lf 12416639129) (lf 9371900852629469298742) (lf 12416639129) (lf 12416639129)) (node (lf 1892579) (lf 1130525562596212762) (lf 1892579) (lf 1892579)) (node (lf 3293473) (lf 7674737328758622568468) (lf 3293473) (lf 3293473))) (node (node (lf 5570207763) (lf 1035947770123173978) (lf 5570207763) (lf 5570207763)) (node (lf 1646789) (lf 9371981929517390020684) (lf 1646789) (lf 1646789)) (node (lf 8855486620552901755048) (lf 127556100358243) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3490133) (lf 8191291199919214952470) (lf 3490133) (lf 3490133))) (node (node (lf 6375612443) (lf 1116992771199516716) (lf 6375612443) (lf 6375612443)) (node (lf 132505178579089) (lf 8486484176279750525014) (lf 132505178579089) (lf 132505178579089)) (node (lf 132506789224625) (lf 7674674273965792755724) (lf 132506789224625) (lf 132506789224625)) (node (lf 3408255) (lf 990899676335603744) (lf 3408255) (lf 3408255))) (node (node (lf 15637881001) (lf 112158508154932) (lf 15637881001) (lf 15637881001)) (node (lf 2040009) (lf 1022439170599796748) (lf 2040009) (lf 2040009)) (node (lf 16577781975) (lf 7305703364793423233038) (lf 16577781975) (lf 16577781975)) (node (lf 139647037456436) (lf 8117504237917893689392) (lf 139647037456436) (lf 139647037456436))))) (node (node (node (node (lf 1335429) (lf 1080963973643681799) (lf 1044943977952641094) (lf 1335429)) (node (lf 16174686377) (lf 1117010363385823284) (lf 16174686377) (lf 16174686377)) (node (lf 51133398294605) (lf 1022431474152505358) (lf 51133398294605) (lf 51133398294605)) (node (lf 1720444884563640414) (lf 7674737325460087685134) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 10403045515) (lf 981901273039798277) (lf 10403045515) (lf 10403045515)) (node (lf 13356277955) (lf 1035927978175676470) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 1022425978070679588) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3375413) (lf 891795194289324054) (lf 3375413) (lf 3375413))) (node (node (lf 954846693886673028) (lf 125353252061284) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 44535388921869) (lf 1117012562409111630) (lf 44535388921869) (lf 44535388921869)) (node (lf 1663147) (lf 5534662810227242549260) (lf 1663147) (lf 1663147)) (node (lf 3375461) (lf 8560081968405024210970) (lf 3375461) (lf 3375461))) (node (node (lf 55528894341157) (lf 981902372551442476) (lf 55528894341157) (lf 55528894341157)) (node (lf 12544308434414017740820) (lf 1026940570130219098) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 2007251) (lf 675618011578810382) (lf 2007251) (lf 2007251)) (node (lf 112159246352428) (lf 7231952429390097743908) (lf 112159246352428) (lf 112159246352428)))) (node (node (node (lf 303109) (lf 954875280248963148) (lf 303109) (lf 303109)) (node (lf 1499191) (lf 1117024657037197364) (lf 1499191) (lf 1499191)) (node (lf 14832804045) (lf 1022439171136667668) (lf 14832804045) (lf 14832804045)) (node (lf 3416479) (lf 6493947549655459119124) (lf 3416479) (lf 3416479))) (node (node (lf 647183) (lf 116557293256788) (lf 647183) (lf 647183)) (node (lf 7822338331541218279556) (lf 8043735291414593568844) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 62129454243913) (lf 1130525563401519142) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391803) (lf 8560036930209727168534) (lf 3391803) (lf 3391803))) (node (node (lf 2214797333) (lf 1144040758250029158) (lf 2214797333) (lf 2214797333)) (node (lf 121509793800333) (lf 139646433460302) (lf 121509793800333) (lf 121509793800333)) (node (lf 131957302001868) (lf 6789077436038792790028) (lf 131957302001868) (lf 131957302001868)) (node (lf 3441003) (lf 891802890870751264) (lf 3441003) (lf 3441003))) (node (node (lf 127004935774371) (lf 1144039658134208556) (lf 127004935774371) (lf 127004935774371)) (node (lf 52232641470487) (lf 1080989263216902244) (lf 52232641470487) (lf 52232641470487)) (node (lf 8389566565) (lf 7231817309306648477710) (lf 8389566565) (lf 8389566565)) (node (lf 8926494764) (lf 6789194543922755797030) (lf 8926494764) (lf 8926494764)))) (node (node (node (lf 139269) (lf 112159246745676) (lf 139269) (lf 139269)) (node (lf 9076626847213796245654) (lf 963870381587415094) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 139652943790294) (lf 1022438071759241238) (lf 139652943790294) (lf 139652943790294)) (node (lf 3195157) (lf 7305649324896429572116) (lf 3195157) (lf 3195157))) (node (node (lf 5436219409) (lf 1080981567373705302) (lf 5436219409) (lf 5436219409)) (node (lf 1646665) (lf 8855419052257054507084) (lf 1646665) (lf 1646665)) (node (lf 132506789404873) (lf 104465953480760) (lf 132506789404873) (lf 132506789404873)) (node (lf 3440975) (lf 990896381693231126) (lf 3440975) (lf 3440975))) (node (node (lf 119857170497674) (lf 1144050653854679160) (lf 119857170497674) (lf 119857170497674)) (node (lf 100949364644900102929432590) (lf 9371972926716181774420) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1974385) (lf 990868890009731084) (lf 1974385) (lf 1974385)) (node (lf 3473785) (lf 882806686598234144) (lf 3473785) (lf 3473785))) (node (node (lf 3825606697) (lf 1026920777309929524) (lf 3825606697) (lf 3825606697)) (node (lf 9076798001593970114710) (lf 1022395190134030348) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8523800663) (lf 6125057700878335901710) (lf 8523800663) (lf 8523800663)) (node (lf 125351036878853) (lf 8117396151526836600880) (lf 125351036878853) (lf 125351036878853)))) (node (node (node (lf 1384581) (lf 125353386082382) (lf 1384581) (lf 1384581)) (node (lf 16711622825) (lf 9150548930943806783542) (lf 16711622825) (lf 16711622825)) (node (lf 57731139018789) (lf 124806381305888) (lf 57731139018789) (lf 57731139018789)) (node (lf 3309861) (lf 8560226080294565445652) (lf 3309861) (lf 3309861))) (node (node (lf 14161191059) (lf 1117012563281772634) (lf 14161191059) (lf 14161191059)) (node (lf 1908937) (lf 1117004866096398412) (lf 1908937) (lf 1908937)) (node (lf 893027) (lf 1022438074846249028) (lf 893027) (lf 893027)) (node (lf 3473751) (lf 792718200034033690) (lf 3473751) (lf 3473751))) (node (node (lf 1812127759) (lf 981896874993221676) (lf 1812127759) (lf 1812127759)) (node (lf 1728595) (lf 9371927891819419615318) (lf 1728595) (lf 1728595)) (node (lf 1085498367919390896) (lf 8117459182130410602508) (lf 1085498367919390896) (lf 1085498367919390896)) (node (lf 3539327) (lf 990906273405468704) (lf 3539327) (lf 3539327))) (node (node (lf 1351106279510409228) (lf 126450682937396) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52233044189211) (lf 1022399588314824718) (lf 52233044189211) (lf 52233044189211)) (node (lf 8121147449) (lf 855785093800067086) (lf 8121147449) (lf 8121147449)) (node (lf 100064484245558) (lf 8560280138883256778800) (lf 100064484245558) (lf 100064484245558))))) (node (node (node (node (lf 1335431) (lf 1116992771199516679) (lf 8117459212916736180292) (lf 1335431)) (node (lf 3691421747) (lf 1080983764853276724) (lf 3691421747) (lf 3691421747)) (node (lf 1567303803656110156) (lf 1044959917650018318) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 1148555360443678910) (lf 8117504219226196017166) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 13624369291) (lf 1026937272333533268) (lf 13624369291) (lf 13624369291)) (node (lf 14161600707) (lf 9372026953419035902006) (lf 14161600707) (lf 14161600707)) (node (lf 135805324288167) (lf 1022439172210409508) (lf 135805324288167) (lf 135805324288167)) (node (lf 3522869) (lf 1044917583901622294) (lf 3522869) (lf 3522869))) (node (node (lf 5838921751) (lf 1144039658738401380) (lf 5838921751) (lf 5838921751)) (node (lf 51132727140421) (lf 1117018059967332430) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389533805) (lf 855762003921321996) (lf 8389533805) (lf 8389533805)) (node (lf 3506533) (lf 8191183115727181119514) (lf 3506533) (lf 3506533))) (node (node (lf 125905424130211) (lf 1117010363385823276) (lf 125905424130211) (lf 125905424130211)) (node (lf 14295916741) (lf 1035947769384976474) (lf 14295916741) (lf 14295916741)) (node (lf 2023635) (lf 6789077437138304417806) (lf 2023635) (lf 2023635)) (node (lf 116557158711340) (lf 8560118002699601379364) (lf 116557158711340) (lf 116557158711340)))) (node (node (node (lf 1351813) (lf 1026932874152804428) (lf 1351813) (lf 1351813)) (node (lf 11437512780695877238806) (lf 1144050653250650164) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6376087639) (lf 1022407285433204758) (lf 6376087639) (lf 6376087639)) (node (lf 3383707) (lf 8191048004439824875540) (lf 3383707) (lf 3383707))) (node (node (lf 9664848006) (lf 1144030862645379156) (lf 9664848006) (lf 9664848006)) (node (lf 1630279) (lf 9150539935839179931724) (lf 1630279) (lf 1630279)) (node (lf 66528037642341) (lf 1022418282294476848) (lf 66528037642341) (lf 66528037642341)) (node (lf 3522875) (lf 8117360108436166410262) (lf 3522875) (lf 3522875))) (node (node (lf 12416393367) (lf 131950321827952) (lf 12416393367) (lf 12416393367)) (node (lf 8707854109071898132620) (lf 963886876812034132) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584211023) (lf 7674521151578461880332) (lf 7584211023) (lf 7584211023)) (node (lf 3285391) (lf 828753594659684384) (lf 3285391) (lf 3285391))) (node (node (lf 1035920284480454790) (lf 1144040757645852716) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 12618104422856248672278) (lf 1144039658134405220) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7852564533) (lf 8191048001141289992206) (lf 7852564533) (lf 7852564533)) (node (lf 139647037456428) (lf 7305739406784581795878) (lf 139647037456428) (lf 139647037456428)))) (node (node (node (lf 335889) (lf 1144026464598868044) (lf 335889) (lf 335889)) (node (lf 31339772813353) (lf 1116992771199713334) (lf 31339772813353) (lf 31339772813353)) (node (lf 1810641) (lf 1022407285701640218) (lf 1810641) (lf 1810641)) (node (lf 3326229) (lf 7674638249566820237332) (lf 3326229) (lf 3326229))) (node (node (lf 11879456909) (lf 117656670666838) (lf 11879456909) (lf 11879456909)) (node (lf 5436416069) (lf 8486529206778466173004) (lf 5436416069) (lf 5436416069)) (node (lf 132506789388489) (lf 1022425979412856888) (lf 132506789388489) (lf 132506789388489)) (node (lf 3211601) (lf 7674728322658879438870) (lf 3211601) (lf 3211601))) (node (node (lf 14832328845) (lf 139647037456508) (lf 14832328845) (lf 14832328845)) (node (lf 62127843418185) (lf 9371981933915436531796) (lf 62127843418185) (lf 62127843418185)) (node (lf 7583965233) (lf 8117315066942334484492) (lf 7583965233) (lf 7583965233)) (node (lf 3391869) (lf 999900278654697504) (lf 3391869) (lf 3391869))) (node (node (lf 11879653543) (lf 100063880069172) (lf 11879653543) (lf 11879653543)) (node (lf 1761481) (lf 1022407284762116108) (lf 1761481) (lf 1761481)) (node (lf 7986667575) (lf 7305649321597894688782) (lf 7986667575) (lf 7986667575)) (node (lf 131950321729588) (lf 1044939578966605872) (lf 131950321729588) (lf 131950321729588)))) (node (node (node (lf 1646737) (lf 131948912164869) (lf 1646737) (lf 1646737)) (node (lf 21072592922) (lf 8486484158687564480566) (lf 21072592922) (lf 21072592922)) (node (lf 130307766132933) (lf 124807857881120) (lf 130307766132933) (lf 130307766132933)) (node (lf 3391789) (lf 855768601662275606) (lf 3391789) (lf 3391789))) (node (node (lf 12013756563) (lf 119855828140122) (lf 12013756563) (lf 12013756563)) (node (lf 5302214723) (lf 1080980466318344270) (lf 5302214723) (lf 5302214723)) (node (lf 1630363545496207434) (lf 1022438074980466758) (lf 1630363545496207434) (lf 1630363545496207434)) (node (lf 3391835) (lf 891797393312579610) (lf 3391835) (lf 3391835))) (node (node (lf 1288081172622163982) (lf 112158508154924) (lf 1288081172622163982) (lf 1288081172622163982)) (node (lf 5839151123) (lf 1026938371106963542) (lf 5839151123) (lf 5839151123)) (node (lf 958547) (lf 8560289126291302236172) (lf 958547) (lf 958547)) (node (lf 3342721) (lf 1044957166320730144) (lf 3342721) (lf 3342721))) (node (node (lf 1351139264859242508) (lf 139646433083444) (lf 1351139264859242508) (lf 1351139264859242508)) (node (lf 12765561280206010400794) (lf 124804099473422) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 16712130745) (lf 8560117990604973473806) (lf 16712130745) (lf 16712130745)) (node (lf 963870381587218437) (lf 8117450199120411656248) (lf 963870381587218437) (lf 963870381587218437)))))) (node (node (node (node (node (lf 155659) (lf 1026920777309929477) (lf 8191246182614638837816) (lf 155659)) (node (lf 1450033) (lf 1080980466318344244) (lf 1450033) (lf 1450033)) (node (lf 122610245001371) (lf 1022413881966198798) (lf 122610245001371) (lf 122610245001371)) (node (lf 2089211) (lf 999903580411117582) (lf 2089211) (lf 2089211))) (node (node (lf 1138699) (lf 136348502523982) (lf 1138699) (lf 1138699)) (node (lf 17047216310) (lf 8486529194683838267446) (lf 17047216310) (lf 17047216310)) (node (lf 9003074085041039229124) (lf 127558583386144) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3408175) (lf 8191048005539336503318) (lf 3408175) (lf 3408175))) (node (node (lf 10182836929063844724740) (lf 1035953267681312868) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 14698520779) (lf 1035945568885194830) (lf 14698520779) (lf 14698520779)) (node (lf 1958115) (lf 1044959922079203408) (lf 1958115) (lf 1958115)) (node (lf 3195229) (lf 7305649328194964455450) (lf 3195229) (lf 3195229))) (node (node (lf 12013838499) (lf 8322138156) (lf 12013838499) (lf 12013838499)) (node (lf 14698569923) (lf 1080981566635507798) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 6493920524759159963662) (lf 811091) (lf 811091)) (node (lf 9060712453) (lf 6789194542823244169252) (lf 9060712453) (lf 9060712453)))) (node (node (node (lf 1335443) (lf 1144014369366392837) (lf 8117504250012521594950) (lf 1335443)) (node (lf 100067571941522) (lf 1080989262411497524) (lf 100067571941522) (lf 100067571941522)) (node (lf 1810651) (lf 1022408384810631188) (lf 1810651) (lf 1810651)) (node (lf 8523817073) (lf 5682272796012252938260) (lf 8523817073) (lf 8523817073))) (node (node (lf 81000834017446539126980612) (lf 1080980467727859796) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 55531042086981) (lf 963882476215320652) (lf 55531042086981) (lf 55531042086981)) (node (lf 9076870067985174806694) (lf 138001461329958) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3506487) (lf 8191093041535610290198) (lf 3506487) (lf 3506487))) (node (node (lf 7896026202252887867526) (lf 1117019160351539302) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 59928551661581) (lf 126452159529038) (lf 59928551661581) (lf 59928551661581)) (node (lf 7315693613) (lf 666609712812425228) (lf 7315693613) (lf 7315693613)) (node (lf 3457383) (lf 8560226083593100328986) (lf 3457383) (lf 3457383))) (node (node (lf 125355601207428) (lf 1117012562409111596) (lf 125355601207428) (lf 125355601207428)) (node (lf 14832803989) (lf 1117012562677792858) (lf 14832803989) (lf 14832803989)) (node (lf 1728691) (lf 8117243010447808053262) (lf 1728691) (lf 1728691)) (node (lf 126450682658821) (lf 8560172045895129923620) (lf 126450682658821) (lf 126450682658821)))) (node (node (node (lf 319495) (lf 1080976069681348684) (lf 319495) (lf 319495)) (node (lf 105015642841255) (lf 8043699250522946633782) (lf 105015642841255) (lf 105015642841255)) (node (lf 6376054863) (lf 1022418280549646358) (lf 6376054863) (lf 6376054863)) (node (lf 3293449) (lf 104463537012756) (lf 3293449) (lf 3293449))) (node (node (lf 3288473615) (lf 1026938371845161046) (lf 3288473615) (lf 3288473615)) (node (lf 98531217821735768226848774) (lf 8486466156383682871372) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 66528037642281) (lf 1130512369932877872) (lf 66528037642281) (lf 66528037642281)) (node (lf 3293509) (lf 7674674279463350894614) (lf 3293509) (lf 3293509))) (node (node (lf 1269787) (lf 1144046255204073479) (lf 1269787) (lf 1269787)) (node (lf 52232238784583) (lf 9150566961834990714964) (lf 52232238784583) (lf 52232238784583)) (node (lf 8523735119) (lf 738667307118886924) (lf 8523735119) (lf 8523735119)) (node (lf 3424627) (lf 828759092217905184) (lf 3424627) (lf 3424627))) (node (node (lf 2751782949) (lf 1144050653250650156) (lf 2751782949) (lf 2751782949)) (node (lf 14967038151) (lf 9372063008604333998182) (lf 14967038151) (lf 14967038151)) (node (lf 136355885383892) (lf 104463134359566) (lf 136355885383892) (lf 136355885383892)) (node (lf 8926117940) (lf 936853187238428710) (lf 8926117940) (lf 8926117940)))) (node (node (node (lf 1106053) (lf 117656670355534) (lf 1106053) (lf 1106053)) (node (lf 11511308765289750265880) (lf 8855392018564662329398) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 811075) (lf 1022424877887946778) (lf 811075) (lf 811075)) (node (lf 3211553) (lf 7305793440084505690132) (lf 3211553) (lf 3211553))) (node (node (lf 1543675923) (lf 1026940570734198874) (lf 1543675923) (lf 1543675923)) (node (lf 1646791) (lf 8855473095452583051340) (lf 1646791) (lf 1646791)) (node (lf 136905372803241) (lf 114361960783952) (lf 136905372803241) (lf 136905372803241)) (node (lf 3391829) (lf 8191246163922941165590) (lf 3391829) (lf 3391829))) (node (node (lf 120956615032972) (lf 139646432870444) (lf 120956615032972) (lf 120956615032972)) (node (lf 132505178579145) (lf 9372062998708729348180) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057856721) (lf 8191147079233580695564) (lf 132507057856721) (lf 132507057856721)) (node (lf 3539325) (lf 122058542137376) (lf 3539325) (lf 3539325))) (node (node (lf 15637749925) (lf 1035940071326974004) (lf 15637749925) (lf 15637749925)) (node (lf 2040021) (lf 1022425976460066828) (lf 2040021) (lf 2040021)) (node (lf 17114783975) (lf 7305658328797149446158) (lf 17114783975) (lf 17114783975)) (node (lf 9060712500) (lf 7674737344151785357360) (lf 9060712500) (lf 9060712500))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1035927978913873974) (lf 8560280143281303289912) (lf 77978150488493595035746308)) (node (lf 7583703081) (lf 981902372551442484) (lf 7583703081) (lf 7583703081)) (node (lf 9224362949183415074970) (lf 1022424877082640398) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 1711436585663037532) (lf 8117450176030667472910) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 10403029131) (lf 139646433083397) (lf 10403029131) (lf 10403029131)) (node (lf 1515697) (lf 9371972910223507357750) (lf 1515697) (lf 1515697)) (node (lf 9003074083391570215076) (lf 124807321780260) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3211569) (lf 828744798566613014) (lf 3211569) (lf 3211569))) (node (node (lf 10182981059645284720644) (lf 1117018059967332357) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 981896882577490058) (lf 1144031961552699470) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 1859787) (lf 1130525567025397852) (lf 1859787) (lf 1859787)) (node (lf 3342685) (lf 855780696558796826) (lf 3342685) (lf 3342685))) (node (node (lf 1351717) (lf 1035944469373550636) (lf 1351717) (lf 1351717)) (node (lf 51132995624981) (lf 1144031961553010774) (lf 51132995624981) (lf 51132995624981)) (node (lf 2023669) (lf 7674512145478718750734) (lf 2023669) (lf 2023669)) (node (lf 100059182366725) (lf 8117360116132747804708) (lf 100059182366725) (lf 100059182366725)))) (node (node (node (lf 1089541) (lf 112159112151116) (lf 8560289163674697580624) (lf 1089541)) (node (lf 64324987297813) (lf 1117019159478976564) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832804045) (lf 1022425976996937748) (lf 14832804045) (lf 14832804045)) (node (lf 211114689233008) (lf 7674521155976508391444) (lf 211114689233008) (lf 211114689233008))) (node (node (lf 918813498284261508) (lf 1117009264881107028) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 125907840344261) (lf 112158508171340) (lf 125907840344261) (lf 125907840344261)) (node (lf 57731273498697) (lf 1022431475763118118) (lf 57731273498697) (lf 57731273498697)) (node (lf 3277113) (lf 855775198732140566) (lf 3277113) (lf 3277113))) (node (node (lf 1677910037) (lf 126452897906790) (lf 1677910037) (lf 1677910037)) (node (lf 100344827939107644646129676) (lf 1144046255204073550) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16175177957) (lf 8191020978444014092300) (lf 16175177957) (lf 16175177957)) (node (lf 3309929) (lf 828752495148040224) (lf 3309929) (lf 3309929))) (node (node (lf 6912663591) (lf 1080989262411497516) (lf 6912663591) (lf 6912663591)) (node (lf 134704470204565) (lf 9150621013826612281444) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131109) (lf 6493947546356924235790) (lf 8121131109) (lf 8121131109)) (node (lf 136347495268357) (lf 8117504231320823922724) (lf 136347495268357) (lf 136347495268357)))) (node (node (node (lf 1368199) (lf 1117004866834595916) (lf 1368199) (lf 1368199)) (node (lf 7010591510958326464662) (lf 9150503894947532996662) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 17114587355) (lf 1022425977131155478) (lf 17114587355) (lf 17114587355)) (node (lf 3260685) (lf 990873288056242196) (lf 3260685) (lf 3260685))) (node (node (lf 5435957261) (lf 1080981565829988357) (lf 5435957261) (lf 5435957261)) (node (lf 8486466154191170060422) (lf 9371909871923351961676) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 132506789404901) (lf 1022439173015715888) (lf 132506789404901) (lf 132506789404901)) (node (lf 3375437) (lf 882809990636142614) (lf 3375437) (lf 3375437))) (node (node (lf 745499) (lf 136348502556792) (lf 745499) (lf 745499)) (node (lf 52232104501263) (lf 8855464092651374805076) (lf 52232104501263) (lf 52232104501263)) (node (lf 17114734831) (lf 104463000141836) (lf 17114734831) (lf 17114734831)) (node (lf 3408249) (lf 999895880608120864) (lf 3408249) (lf 3408249))) (node (node (lf 3288670245) (lf 954863182198259764) (lf 3288670245) (lf 3288670245)) (node (lf 122609976631495) (lf 1144046255204171888) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147479) (lf 990869989521358862) (lf 8121147479) (lf 8121147479)) (node (lf 117653515960325) (lf 7231952435987167510576) (lf 117653515960325) (lf 117653515960325)))) (node (node (node (lf 1646727) (lf 119855827861582) (lf 1646727) (lf 1646727)) (node (lf 16711622839) (lf 8043744286519220420662) (lf 16711622839) (lf 16711622839)) (node (lf 1859779) (lf 1044959918455324698) (lf 1859779) (lf 1859779)) (node (lf 3326241) (lf 8117459186528457113620) (lf 3326241) (lf 3326241))) (node (node (lf 10134659219) (lf 1080983764853276677) (lf 10134659219) (lf 10134659219)) (node (lf 15638012101) (lf 9150666036628746534988) (lf 15638012101) (lf 15638012101)) (node (lf 9150634525732254580904) (lf 127558584090728) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3359063) (lf 8560226081394077073430) (lf 3359063) (lf 3359063))) (node (node (lf 2214780943) (lf 100063880069164) (lf 2214780943) (lf 2214780943)) (node (lf 16174948553) (lf 8855419057754612645974) (lf 16174948553) (lf 16174948553)) (node (lf 1085498367919587536) (lf 8117396131735627300876) (lf 1085498367919587536) (lf 1085498367919587536)) (node (lf 3441023) (lf 999906875724562464) (lf 3441023) (lf 3441023))) (node (node (lf 8560118009301034123428) (lf 1144026463994478644) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 2039961) (lf 1044959917515800588) (lf 2039961) (lf 2039961)) (node (lf 16577781943) (lf 7674638246268285353998) (lf 16577781943) (lf 16577781943)) (node (lf 918834388467810358) (lf 8191291214212866113584) (lf 918834388467810358) (lf 918834388467810358))))) (node (node (node (node (lf 1597573) (lf 1080963975187660854) (lf 999913479236993104) (lf 1597573)) (node (lf 16174686353) (lf 117656066375732) (lf 16174686353) (lf 16174686353)) (node (lf 68725718605909) (lf 1022438071222370318) (lf 68725718605909) (lf 68725718605909)) (node (lf 140204310257855) (lf 8117459183229922230286) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 11476787339) (lf 981901275925528660) (lf 11476787339) (lf 11476787339)) (node (lf 13624713411) (lf 9371981917422762115126) (lf 13624713411) (lf 13624713411)) (node (lf 108203214782563847118798886) (lf 936838889090973732) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3391797) (lf 936831191234117654) (lf 3391797) (lf 3391797))) (node (node (lf 1237015) (lf 125353386279012) (lf 1237015) (lf 1237015)) (node (lf 51132458688581) (lf 119855089664078) (lf 51132458688581) (lf 51132458688581)) (node (lf 9224444023323630321834) (lf 639588115048153100) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3391845) (lf 855785094605373466) (lf 3391845) (lf 3391845))) (node (node (lf 88253503491431971867082756) (lf 1026938369496236076) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 102762974726246480931749908) (lf 9371972930014716657754) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007219) (lf 6051207674188580175886) (lf 2007219) (lf 2007219)) (node (lf 5234851845) (lf 7305739405685070168100) (lf 5234851845) (lf 5234851845)))) (node (node (node (lf 565253) (lf 963882479369502796) (lf 565253) (lf 565253)) (node (lf 31339772698647) (lf 131949717749812) (lf 31339772698647) (lf 31339772698647)) (node (lf 1826911) (lf 1044959918052671508) (lf 1826911) (lf 1826911)) (node (lf 3482023) (lf 6789095454835348815892) (lf 3482023) (lf 3482023))) (node (node (lf 79174434898054) (lf 1144030862041055237) (lf 79174434898054) (lf 79174434898054)) (node (lf 8412634141899923931268) (lf 8412670172889455689804) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129454243881) (lf 1044926379995193382) (lf 62129454243881) (lf 62129454243881)) (node (lf 3440955) (lf 6789194535126662774806) (lf 3440955) (lf 3440955))) (node (node (lf 3825410069) (lf 1117024657037197317) (lf 3825410069) (lf 3825410069)) (node (lf 8707854109071898132676) (lf 8043744303011894837332) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1957999) (lf 855766401967898636) (lf 1957999) (lf 1957999)) (node (lf 3457387) (lf 936838887815544864) (lf 3457387) (lf 3457387))) (node (node (lf 127005875314855) (lf 1080990361923141676) (lf 127005875314855) (lf 127005875314855)) (node (lf 47834326425623) (lf 9372026978707803340900) (lf 47834326425623) (lf 47834326425623)) (node (lf 8389566549) (lf 7305604285601620901902) (lf 8389566549) (lf 8389566549)) (node (lf 9060712492) (lf 7305703377987562766374) (lf 9060712492) (lf 9060712492)))) (node (node (node (lf 335877) (lf 1144026463994478597) (lf 335877) (lf 335877)) (node (lf 9076653869361651826838) (lf 981884780365332534) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827037) (lf 1130525562327777302) (lf 1827037) (lf 1827037)) (node (lf 3227925) (lf 8117306064141126238228) (lf 3227925) (lf 3227925))) (node (node (lf 9731956877) (lf 1117010363385823237) (lf 9731956877) (lf 9731956877)) (node (lf 4899528773) (lf 9150566957436944203852) (lf 4899528773) (lf 4899528773)) (node (lf 132506789404841) (lf 124807321944120) (lf 132506789404841) (lf 132506789404841)) (node (lf 3457359) (lf 999903580947988502) (lf 3457359) (lf 3457359))) (node (node (lf 1269909) (lf 139646433460229) (lf 1269909) (lf 1269909)) (node (lf 100949364644899552838074382) (lf 8855473099850629562452) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7584161873) (lf 999876089398689804) (lf 7584161873) (lf 7584161873)) (node (lf 3187075) (lf 891813885987192864) (lf 3187075) (lf 3187075))) (node (node (lf 7046832169) (lf 1035927976698888244) (lf 7046832169) (lf 7046832169)) (node (lf 1761493) (lf 1022398488668962828) (lf 1761493) (lf 1761493)) (node (lf 8523800631) (lf 6493992582353198022670) (lf 8523800631) (lf 8523800631)) (node (lf 125353251864628) (lf 8560118009296671146032) (lf 125353251864628) (lf 125353251864628)))) (node (node (node (lf 1646725) (lf 126450682937349) (lf 1646725) (lf 1646725)) (node (lf 16711622809) (lf 963870384137617462) (lf 16711622809) (lf 16711622809)) (node (lf 107598678076773038304280644) (lf 124806918242336) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3326245) (lf 693636808134836246) (lf 3326245) (lf 3326245))) (node (node (lf 10403111059) (lf 1117012563415990362) (lf 10403111059) (lf 10403111059)) (node (lf 1663051) (lf 9372062994310682837068) (lf 1663051) (lf 1663051)) (node (lf 893003) (lf 1022439174357893188) (lf 893003) (lf 893003)) (node (lf 3490135) (lf 828746997589868570) (lf 3490135) (lf 3490135))) (node (node (lf 6375563287) (lf 1035940071326973996) (lf 6375563287) (lf 6375563287)) (node (lf 5839167571) (lf 8486529212276024311894) (lf 5839167571) (lf 5839167571)) (node (lf 1085498367650955440) (lf 8191246158425383026700) (lf 1085498367650955440) (lf 1085498367650955440)) (node (lf 3211649) (lf 1044949469739221024) (lf 3211649) (lf 3211649))) (node (node (lf 1351139265060642852) (lf 131948912164916) (lf 1351139265060642852) (lf 1351139265060642852)) (node (lf 12765570287955625001034) (lf 1130485979371716622) (lf 12765570287955625001034) (lf 12765570287955625001034)) (node (lf 8121032761) (lf 7305739393590442262542) (lf 8121032761) (lf 8121032761)) (node (lf 100064618463286) (lf 8560289146082511536176) (lf 100064618463286) (lf 100064618463286))))) (node (node (node (node (lf 1597575) (lf 1116992772206690358) (lf 8191246189211708604484) (lf 1597575)) (node (lf 434227) (lf 1117012562409111604) (lf 434227) (lf 434227)) (node (lf 1567320846287716428) (lf 1022399588717477908) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 1148555360443547838) (lf 8560226076996030562318) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7453250302387237781643) (lf 1035944469373550597) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1613893) (lf 1116992771468492854) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 1044959919126413348) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3359031) (lf 6789140491931134230550) (lf 3359031) (lf 3359031))) (node (node (lf 84023517546404981246148614) (lf 1080990361923141637) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 44535388872717) (lf 125352647884878) (lf 44535388872717) (lf 44535388872717)) (node (lf 7584194637) (lf 7231763265011608305676) (lf 7584194637) (lf 7584194637)) (node (lf 3539301) (lf 990896381961666586) (lf 3539301) (lf 3539301))) (node (node (lf 92370051022980) (lf 117656066375724) (lf 92370051022980) (lf 92370051022980)) (node (lf 14295916693) (lf 9371981937213971415130) (lf 14295916693) (lf 14295916693)) (node (lf 2023603) (lf 855766402102116366) (lf 2023603) (lf 2023603)) (node (lf 117656670355500) (lf 1044939578161299492) (lf 117656670355500) (lf 117656670355500)))) (node (node (node (lf 1613957) (lf 1026932874287022156) (lf 1613957) (lf 1613957)) (node (lf 105015777091763) (lf 139646433460276) (lf 105015777091763) (lf 105015777091763)) (node (lf 69825364451407) (lf 1022408384944848918) (lf 69825364451407) (lf 69825364451407)) (node (lf 3178761) (lf 738671705165398036) (lf 3178761) (lf 3178761))) (node (node (lf 9597698182) (lf 981902372551442437) (lf 9597698182) (lf 9597698182)) (node (lf 47834058006599) (lf 954875279510765644) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454227529) (lf 104465416609840) (lf 62129454227529) (lf 62129454227529)) (node (lf 3350935) (lf 8191147084731138834454) (lf 3350935) (lf 3350935))) (node (node (lf 1253527) (lf 131949717749767) (lf 1253527) (lf 1253527)) (node (lf 8707854107422429315212) (lf 9371909876321398472788) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 925807) (lf 8117243009348296425484) (lf 925807) (lf 925807)) (node (lf 3457393) (lf 104464745021472) (lf 3457393) (lf 3457393))) (node (node (lf 8486322021408760414342) (lf 1117024657037197356) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 12618104422856248573974) (lf 9150666050922397696102) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 7852433461) (lf 738668406630514702) (lf 7852433461) (lf 7852433461)) (node (lf 100064484048948) (lf 7674674288259443916838) (lf 100064484048948) (lf 100064484048948)))) (node (node (node (lf 598033) (lf 116553870327813) (lf 598033) (lf 598033)) (node (lf 66524279136309) (lf 100063880265782) (lf 66524279136309) (lf 66524279136309)) (node (lf 14899970256) (lf 1022408385213284378) (lf 14899970256) (lf 14899970256)) (node (lf 3162391) (lf 8560081965106489327636) (lf 3162391) (lf 3162391))) (node (node (lf 14026940557) (lf 117656804884566) (lf 14026940557) (lf 14026940557)) (node (lf 7047028805) (lf 8855464088253328293964) (lf 7047028805) (lf 7047028805)) (node (lf 132506789388457) (lf 1022431476971077688) (lf 132506789388457) (lf 132506789388457)) (node (lf 3244369) (lf 8117450180428713984022) (lf 3244369) (lf 3244369))) (node (node (lf 1810587) (lf 125351036878892) (lf 1810587) (lf 1810587)) (node (lf 12396576851988690042896) (lf 9150666041026793046100) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 111225344864161882050265136) (lf 8191102043237306908684) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (node (lf 3416479) (lf 107764890763296) (lf 3416479) (lf 3416479))) (node (node (lf 12416524455) (lf 1144014369366392884) (lf 12416524455) (lf 12416524455)) (node (lf 2040023) (lf 1022413881831981068) (lf 2040023) (lf 2040023)) (node (lf 17114800375) (lf 7674584203072756809742) (lf 17114800375) (lf 17114800375)) (node (lf 131950455947316) (lf 7674728336952530599984) (lf 131950455947316) (lf 131950455947316)))) (node (node (node (lf 1384601) (lf 131950321729614) (lf 1384601) (lf 1384601)) (node (lf 2572314) (lf 8855419040162426601526) (lf 2572314) (lf 2572314)) (node (lf 130307766132901) (lf 124808529051680) (lf 130307766132901) (lf 130307766132901)) (node (lf 3440941) (lf 7231817313704694988822) (lf 3440941) (lf 3440941))) (node (node (lf 14161240211) (lf 1144034161046044762) (lf 14161240211) (lf 14161240211)) (node (lf 6107553867) (lf 116556554731598) (lf 6107553867) (lf 6107553867)) (node (lf 1958125) (lf 1022439174492110918) (lf 1958125) (lf 1958125)) (node (lf 3440987) (lf 936833390257373210) (lf 3440987) (lf 3440987))) (node (node (lf 1288081172219478030) (lf 1144026463994478636) (lf 1288081172219478030) (lf 1288081172219478030)) (node (lf 6107586579) (lf 8855473100950141190230) (lf 6107586579) (lf 6107586579)) (node (lf 958515) (lf 5534689832924518449166) (lf 958515) (lf 958515)) (node (lf 9060335621) (lf 6789149506826970382372) (lf 9060335621) (lf 9060335621))) (node (node (lf 3288653839) (lf 963886874261880884) (lf 3288653839) (lf 3288653839)) (node (lf 12765570287405265141786) (lf 1022407284896333838) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16712114409) (lf 882809990099271694) (lf 16712114409) (lf 16712114409)) (node (lf 963870384741597238) (lf 8191237175415384080440) (lf 963870384741597238) (lf 963870384741597238)))))))
set_option maxRecDepth 524288 in
private def p29961 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3102656c1ff198d3106304860710d2238c21f88c09807013c025804d180631046568cb522330ee41a78868a16b0fbc89047338ebe1cca83ac7530d45343e2de8ceb8ea633a63a3858c8d2f1d7c34b4cc18ed21ae2632c5d9077642d424a4c0d882a2be25a0c6dd160b1d6432548e991d210ec88c48e996e6111458b48c78a1215c42c8859917c5227628484e505e215ba1f1c5910b32303430284e509ce31941f1889d0c0e247448d850907de40fc88b83710ae922762c885990c0a139427386090a1222742ba83ef07be0f9c22d845d06e2239c4638d0f082e2d02473c8e911ce0212463c43b087e2c1244ec28b07de182467483df07ce227420b8cc10876231c462911699d323a44739116913b227444d9116998333ac22b8ce8981b31941f1912903da139426982770c121424144828f04de15d4897837120ea30344738905101206bc660512f8c0e44ba660c5d30a820da441e88730a520bec3464c0d810a012c6608ca703fe3032897c371207d44b682386a096832d0420c8369156d44ae321874d0dbd44a62849127851e15c2339c74d0ce540fe48d891d010931962cc85090b22136c2b88be3851e18121f1c6090c0e16642898591177a2e54221814f18ca056c0af8be30c0a12a427384e509a62ec42a085d307c6185419e876d15c61d7c17d86fd0d6a324681f83fe97c731940ad891505120a3c13a81a713662f8c66081f31921449606d808498cb18245ca814f18ca0a243038bbd0c122e540a78c650b3214242c886050952139c27284d317620f8c1458574a2470a5416743e3963e174c2a08465122e245421f82ff0c2a1dc43b687410ebe1c9c37e90f516fa0f8c1ec808516a60db485f8ae2a2430dc4042511f828a021288ec4e522370fbc88b5119887e2c3288bc217042a021288ac1330779444e13f910d07fd0a761c2829d05954446110910f829e41341fc910d8d7a1b04382510b8c0e179c2a8861ca1ef177487b51098782441e3a986f2a20b14f41ad84fd21da0d42881c7130db11c0e3818a3aa20305140f490b981c202124b1c6c10d791c0e3818962a15f1a943b4c7410e4d1c0e3b4876b0eb642bc51e9101146a146485c8437089e114450f89f9142a053c1bd82ff0a7a0ffc38087030e821c4c39b86bb09fa162414050b98a0613fc310861b050a179c4ed8a2f215606bc2a286b9213242e2880c5190a0a140c298852f13d628a42da860f0826106c20c8a09143e0e0c87fc44f081142be3b4876b0eb6146428285030c4a28d4298852f13d628a423185b50c1e104c20c841b143e28241c1840f13f2051c2a382f904fe429627e90af0d711da6359876921fe28f413d8585214a18542a389f8a1ff140c27f90ab13b617ac142861ca1fb415c3ad50b788ca42da87dc0d9017143e628785a3081d43de08e823ca1eb0b0c24a50cf85fe27e2399c6fd0e66433a879c1af040943c618383830852103a322c64500c91ab63a686aca1df079c27850ed8e661d7c36946b18e221ac2875c37b077943a6298856ea1cf1cdc27e50e58a9e186a871c2c31c311d762db8a088c6b18d43ae50e185660cda37dc76b0df5437e2a49064a1bb153c31050db823a3b5a86cc0b51c41435e07b812a8933119424c50d58bd2186a869c1e103b61222868c46d08e206f2398c6fb0e62433e1fb858709f918f631e873109f9433627e82010e661d7c34350cb8c1e432627e875b0ed61cc231cc6390e05431e1f48084a18b1d7c37e5055a0aa1bf2861d0bb0edd4306237847100591b463a086d09f2707640e98f92a17f0de420a83f68d1b119427e87330c6a1a1c391876d040a12641a786148c6f119435a86b90c6a18dc34387230e6e081424c834d09f918ee31d868ca17b1a2485dc7530e4942e61068200a07740ec27e50b78586126285ac7270e821bd2859c44113f142c627e8701215f1d0439b50ad816a0d4a855c22104f542a61108282a14f04fc09150a5889627e2851c37707753fde2ae85571fed428675c81691e1d427e1bd909d85fe0ffa84dc6fb0ed61d6a84cc7410d15425e1028615212b1a2c3a08770a12702fc05e802100f20492848c0ef0229423e02781ba92c32584846c9670c4a2592357c26700ca1abc322c73d0c89422e14a82cc8937013c24d81bc834300f40ed81a0a113013c0ee81baa10f0e14205508581ea03cc2d443c387860f242d441a1830a0682841cc7d05b231fa0c4c18903e1420627582d120ff0b8c1728336a0fb013c0ef8084a0f7101c28b468f8eb21a3a83cc05105d202127bbc5590aba3dda83bc46d0c0e179c2d446718eb219c2839c04f20e541d602781df20e706fc00a8084a0e3013c0ee81c0a0df0d94042506d850605fc35a875f0cc141ae31e875b0c1d41a635986bb0c7a18e43ad870307f20fec2be84f70c1d05f605a817ca0cf09d413b8084a0cb175c30a506385e60212830c5b70baa0ddc82fd05b20bb183c3ad863d0d6609ea82dc4f50b1a09ec82cc7470ea61ada82bc76b0d65415631a876ca087118c2de85272085414e2358486a0a317c42d4504f831e081c0fb504d829e0a0a825c46b0566123a824c76d208f1d7c35a5045843e09ea821c19508f541060a783f9207f162c141503d89fa1db481dc75f0e6540e61bc841707ed40de0a7827ea06b1dac3b450338c721dca275c29b05a513a6274808309d5) (ReplayFast.packedGroup 6 0x3bba4b7c1c109e226ec4b7813f22ad25be4b78a9f178a06bc54a8fbb0aae3ee254ac5591f9925be03c896f027e456c54a84b31d823d440b4816f1e2a37cc04a80b693770704278812922ae26ec8aa915b152a12cc7608f5102de05a46f98f15012a02fa8add15909662e0c08e85571d7545667dd8fd7046e3b028abcbc115362f2c5c381af023a3ad42fb8eac937704a44b78b8b153e2f140d7811d0ab23ad24b7c9bb041a25ba4ddd157041a26ea8abc4b3035e3f362ae8fcca2ab2e2c54f8bc51d5704740d78eaaa2a706bc75a5151889e0c3a819c541092d1b662a383530c2a40cc36c514f81b6452a8a6c29b0599452e04c80b8a12b152422580b520ca425410251498896112458651478a4e06540fb51458a8a174c30a514388c611945d842738ba617545c1427184e609c28a0c5c105da121a620c3ed18810e862e183a10b5109c61388084a27f3cec728822b1eb9405e7268d830692392a809ce07202e0d248094f619ec2371c1a48f62a27b01340278258a277372474981751df544c67808e9902ea373a897c465225315142ed9128a1970be486546b384de0a42017c6b3005d44a60d784969d6306bc75846b3807e1cc4894852b22621f5c2da913b0d661dac3ad912ea27700ec01c827f206e051c3e9842702cd44ce09b86aea26300fc3989133208a1acc3b5875b226144ce2dc852b226644e630791378eb644d63b586b3208944ce0ca84630b7214ac209907307ce087c82286b30ed61c5433d912b08f607f41928832a2531e3401f87310f4a4114359876b0eb644a2898d13107ce226a898c52b0b72183c209841b20e620f2897d12f07ce1f32897c60f0826106c83987c2a25716d429184630e2a1a543ad847b04660e443075129a2520f9c3ce51298b6a148c3078413083641cc3c9505988da416288dc5df1cd51a8e35b87530d4608ea83cc69b0d031d043405073807200fc1b48340a0d70bfc81c40678fb6004c0088067002e01dc22784510fa6055416787d10f8e053c05a82c31b6d3ac608e82c31d61416626985e11969400621b807300e201d403b844f08a2239c4628873029e427a7d3c54d0ae13e0e1bd843b07f137563a086d699d3089c2d4471b846206ee38d87410d3500be0dd87e5007e1cc448a85bd005e12a423187b50a4e11e466cc21f198e1c7a609c7190ea619fa47dd0990d711e263a9837519d11a3682c858c8d0b08ac7aa44b18ed61a12017c03d007e00bc0dd8c93193e11b44968067002a005c03a8077037a32242498c95059e0f64459802f0a0e15bc01f873119b22452248c1c71971064e60980648177019460980a8805f06ec01780710022019c05d402f832600ba0ddc03f0e623e0c48a4193892224b447d87e5007e1cc448a8067002a00f403a84b1032618047ce81cb037a3e1205dc0bb037512be1b4856e837706ec01c803d1a32032c6df41bb807200f46ea402f807e1cc448a88fb092212bc3468f830376208c47d87e50b8622cc3c48071007600bc0088067007a17cc13780b71b0a376408286ae9f071f940ca87b49cd7153c30e468d816a222a257c92d0fca170c459803b007e12bc152868d1cd608ac30090009bab03140618d4699b30da415388528d1b00f401f84af054a3e9a248c8fb0b1e153424f8067002e01dc1ef82ca837723ec2c78067002a01d411a8491125a06ec65a4491846a170c459858f007e1cc448a80730026019c00b807707c61244346895921ca153c228856f0246222c16688dd06d204741618853054e3b6a346c7e5007e1cc448a807100ea01cc11a8077092241cc0088067002e00f444582cd01761ed429381950d19331e4b1827a996b153425048fb87c623ec4ac85df21ca153c22d856e91f723ec4454c45870610ac1d848fb91f611141ef88dc91f700fc39889150eae208c2eb854708c60f7c1f388dd11661f941bb85bb043a1d1e2c687470ea6231e3b786148d1b174c2a381af1baa3e0c1a6868c8eaf09bc2f286048e6311ac39847378e4a1d4c36a47318b82136c24343e38eae231c1f18c4506d2134c23186090c0e1cc42928cb511f6256449682fb0a8213f439b87410e020f9c44588b3087e42fa65ac5250952118c30486070b6a32b466348978e821c6a398c46310b2210c42988390a82148c2da83e7105e225c21f82ff082e41ac3984c458eae00e401f88c709a612a41f184630c12181c289833b188a148c2da8cb5198f0f9c44bc8331172228444b854105f610648654cb58b6a18243038cad10b2210c41c85d3082e0de482f821f0f8532b62da8523194f118c153841b08ee1c643a98c4b8ec2183a622c46311f6256449688530ba6150429282fb09fa1cdc3a087710c2a10fc4454c1b8e9a190c0324bf786c244ac032489d8e321d4c3b0475787c6231c5fb8c1b0a1215d444e911a8cbf1d5c32f4c4187de021260dc5090aea134c2548463051e306a3a2c75f0e8a163260dc04f009a182430385a10b32095460d8c410516312a620cc41046e0a2c66c4c41809e0a2c6534c1b9056201440787f70a8210fc1ef880106f60b0c6324bf7918e22745fb468f81a2060232ac7590ca9192e325868f0425304e5828640980719a40c04bf786e215b427383ef08b60f7c85a9079009a012c6018c13188a07fc5fb4c13809632b46098c41183532b66018cad188207fc6684c418772)) (q (ReplayFast.packedGroup 6 0x429a65bc607223532d63038e6a97ef012c87d4a9588da32d24ddc53120e50a76028829c92df181c86e496d8c0e439249cc60721a924de0ed908e903b11ac869481580764242398c05121151c9e02690d68e4b182484341bd809e06f20dfc04f037d070e02781c2859f014416742d380a20b4a166c05105990b2e02882ca85a3014416844eb80a213aa30fc6070c3d1876303861c8c43181c310461b8c0e186a0e0c04f03811036304840c8817182420544118c121042204c6090811103e304840e831b11c40c640bf809602fa253c46d094d04960268124824f0134093412b809a04aa094c04d025102f602580bc8173012c05c40af807202ba08ac03b0229048e0268122891311ac244448d88d61232252c46d0949128e23684a2894311b4250449f88da127a0cfc03d033d069e01e81a6834700f40d141a5807a069215bc03f056d0ad601f82b4857300fc15c42bb807e0aea245c46b0915123e235848e8de7012c8a7468b8c1243c22a9c52f0e61046e30490f8816f013c86840b3953602cc243851909fe2a442a2846514e602dc08d8a99095a2a243998533149a296c05a844705f20d5c87684fc841f053c8349036823712a439340b7890e2a4453985d90a8a119405b8733092a1c943a986d5041e01ec08d84f105a23faa107ca9114e61ccc2a282d114b602f422380b506ae0bfc70c844f14fd046e03d820e816f13fc37940b3953602cc2a980b70be6142c2848a9114e617642a284650252296c05a844705861b5c25490f50e4a1d4c36a835709ee0be417f8a4d14fe1c8454484ed0b6a01ec0e2811b0d151c862328c6506ee299c21490e08daf177c53986050b2a170c533837707761bd43a086d706ae0be417f8a4d14fe109487f40b79532142c2848a910a8a11945398623153a296c22382c3016e17dc632837506ee0dec5338a7f089e108c20440b794e62a4452d82c3088e0b448038619052102ce05b872101651bce2a286f2902311248a247798a522932393ca7315221ccc39347219522151453984870de7119430385df0c3610dc52d82c318ca0ddc25cc3e714cd121e143829082372a4453985d90a8a119440a881105a2296c25d80bd058643d470a8da30e42035408d876b0d5e1c5416e8476816702dc54d8813153202cc03d8a910a8a11945398623153a0b4452d80bd016a111c1618e1918ca113c1bd8a7e816f2a6c05b848714e62a4425c82d114b61a2c161807b03823eda345ca7315220b4452d80bd016a0b0c6f644b9895229cc5488815102204a40eb868b097601ec0e08fbf1d5a046c25c8a9d05820b0c351468b83ae12a42f98a730bb2151440a881109722a74224914505821dc43b782db0e821d4c1f3868b0de6299c1bb91150d5e031c10244b994e617642a28a5b058612e2351c0d512d912ee5398a9105a2296c05e80b5058637da243c0b7102604a40598a91153212b4544846b097612a45398815102217dc1f885c5090e434c35147338586296a243c46b0b8a121c86982ad1f7e3ab416780d5023626ec7de40b7895229cc5488a9b092602dc3218727952229cc2ec85450971190e1608a9c897329cc30385df0c36181421b85c10b862a245338523089e0ddc52d8a7f07760bfc20b87330de10b062ec8449228a1dbc3a983e70de6428c53340b7835212a454c86a31522204c059896b041607fc03d84b90926073409485f7016e29cc40a8811152902de6ce8ec5016e009416740b389e225bc05981c102520214321877905823f5c8ac8ec10bea2a4453985450e4e3d423bccbbf15323aac5c242c18252070427886a30bee3ed475b81af05811a8e54884ad151211ac2fb8fb509260fc45fb8fd08c87030409481c1041e075c3518939126e2efc54c8b85035e04747598ead05c23a2c09c80650c861d343bc86df0c5e42541b046a3841e04a40e084f10d462a442568a8908d612e42a28a73102a20440eb80c10bee20742498cb7152b046c03286430e9a19a40c082d11ead207640e8eac8d47083c09481c10ba217dc3518a94996f3b141f88bf78b8a0b3c14a84868d4706bc5bf811d04421a8c8554a959d5a04745bf8545103b3cf40b7816904fe1ad647d8204841f04a40e084f1041e2efc54c8b85023a454a107c129038213c41078a910a8a173453988151022030435a81c9103a1c9c7668eef02720b4477489bb858625b2393c46502d209fc35c87410e4e43d452d496d85b22fda40eca7315220b4452d82c31ee51ad62328eb5092e3d14108c72302d21d7c35a827e841f04a40e084f1041e3ad410882c1823a2dfa108ccb70a8a44a439287530d1208140b78f44841f06bc5bf811d1d9a097c51640b3838218a44b68079025a26ec5498819103a29d41078211096a12dc2ab8fb91fa6124c3578fe701660b3c6f78025016d084640e88191fe23d44069813f2245083e54a8211041e07fc2ac855d201a387c35780b7058200941679028937701e44dd90d70256008405b8fcd9f9a45542ab8f4b1bde05ac78851559e2a3d440b58df29f9b3ddc2ac855d1c3e05ac793496d8c5207040948085018226ec5498819103a25b489184b5096e155c7e98fcd1d75448e4dd8fd71fe23eec76081cb02661abc16c82dd1fd6448c7f2496d825226ec106896c9f9b04cc35749bb937645642ab8fb91fa608dc75d49bb952a15642ae900d046e) (ReplayFast.packedGroup 6 0x414a3a3c21f0e8d3ad61f680b28ed710dc5488451089e29cc53f8a5b0bb243c2321c2a71dd10b0631a874e816702cc160864315223ad4539876b15362a44059864305823ad45398a5b05a2150c161814521020fc453f84230706102c8039033816a386275aceb520663ef454e5033a0e624e275aca991d6a2a6412d89390a1614dc52d8a9b206616b405a85cd05fe429c34386d30e9e08141ab84930bf10b0688a83df058144561ef8a730c862a4452d82d1058602d470c872d200e3b9c7b881691e4944160f684f0a1ff0bfc1bd87230e52431488186f707fe0d5c0ba83c0a1f70dec1f383bb14ce1bc486290388c87190c54c8eb515362a440598f7314e6296c1618543089e29fc3218437210143e61bd903921eb0eec88386fea10329cc1bd8a990bb205141f883bb0ea21bc484090c521162932321ca5b15223dcc53982c30c86176421b844f14fe296c878c37b05fe150c16180b51d660d5a7b9c4511ee5439631c87730c29438e35e9036a00f025405f47338a4a1cca774c415200e1d62762c76d218a1d62059c0b31d8a296c22383e114e53b16059807f1d8a0fbc2788a9900f2438c52d4ec58166439454c8a5b21e20b4475a8a9114e60b0c2a185cd086e113c7748a7f0bee0dec17f83bb0dea04fc6ea8f571d8a05bc1ab50f188a23ad675a8a9ca1db426c30750e78a56183a872c3ef016518ce08f865f0c65438e05e80b51bf617dc71250e18a66438286ec09517ed435e04a80b8a1ab177c30d4c658bb231943b744298852434e1c18408a1a3087c14150bf88ee424e1c990918dda1c72840c4a9095a2a2436ac5330b8a0acc82940b381661b5452d84370882111c2258a7f14e62a7449c850b21251b5605990b515220d6452d9081153a02d436a8a990a8a424485f8a7305a2438a85fca910a8a02cc1ac86d5153202d48408a9d212224e41eb850b14ce2a6c849877914fd42d606d80bca14f411c81b5093870a1174204477985fe1de481c50918b9a11442278a7314fe0b0c1bd8eb306a91b56059835915221b5454e908114b5422e1bd8419210f0bec1fb5081a28a1dc46ea85d30a8a02d436c835505ee0bfc17c82c314fe2934539844d070a1b5e21284088dab02cc54883df14b629cc2ec85df0c0e0d642a280b505860d5436a90bb092a12a436b845b1f73142c30d47798e0237541a940b381663ee42f48779086e186c839c50b14b61104819ca7f070a40ae21384088ef31de454d502983c6069a806c1eb09d93fc61bc8feb85fe0fda3bccfeb01663ee454885f308a2296c05a877909d22a242568e25017e008404a8f7d02463cac0b48ef28ef302cc3bc83d714cd1de67dc80b30bd2114430d85070a1613fc2d68a910b9a181c23290291fe216544ec821f208a1adc675837914fe102420984250ef244e27f8ca5b20a60a7c3988ff114fe0de420b82ff201940a67dc80b308a2296c05a85f309e201ec0f380bd1bf637844ec822b1b22058c22f500da072401e1c986e90dfd3fc61c284110b520f5407e8e149fd702cc1ef8a989f7b112c52d4fb99ee602ca349c6410d26084a7dbc44d070a10227b9ca9d07be3d1654c8eb58c462a6a399c2a708ed12ee291860e81670b040598a9a85831dac53940b381660b0454c8eb50e6617dc5398a91102e0b4452d84bb058602d406c8df68e672a442a287331dd329cc548844f14b629fc161837b0ea11cce05987210e660b44815473394e61ccc5484eb58c462a72390c1eb09e10b06539876b01661c8427f82c10bbe0a2c30e472181660b0452d85df0c0e2a4453985d90a8a0b0c05a87210952181436b85c305ee299c1ab83771d671b54632d10707751c865488a730586181c2ec84650e921ca4881835705ee0be417f86d7149a29fc0f5872109d91df606c80bc85832a745488a730e660b02059c81701651dee14a82ce8ed7111c52d475f88ae186a3acc2fb217d0b0631282c08c6f152c31b46a380921a8a05dc03101751d4e17c91048ea31194632474d86de42d23a5c46b22811d262ec90f48e87152484b473d80a2420239ac46520651cb6026909288ef118c23b41078066041a24ac4650929066601a8198833700d40cd4197806a065a155c03705550aa601b82a8814f00c405340a38062028a052c031014902a601880a8823f011408f410b8066042a0d8c0470361043e019810e821b00cc086410980660422162c04905890b1e02482c6892f119424b467d8ebe19f2373c75f0dcd1c5e3af87168e271dac39a46ef8ed61bba34fc76b0d3d1b1639e86c48c9f1cf432746918e7a1a42370c73d0dc118c63a686308d971d3439646c38e9a1b0a32bc74d0cad1b063a686ca8d531b04354469d8d821a72341c6c10d05199636086648def1c4c37b46ed8e261bb2331c7130cc51d063a090e68e7f1d0439f47198ea61d4234cc7530d311ba63a986e88e1f1d4c38c46bf8d7e1c3a364c6bf0d911b8e35f86e28e5f1afc3be47118e221cba349c7110d2519e638886788ceb1c4433a473b8e221dea383c7590e0d16363a5858c8e731d242c647358e86163227ec73b09f9192639c84fc8c8f1cd427e40658c920192320c64700c918fe32080648c6718fc032400f8c66003a318c631001d1af635e86c11d5b1dd430a46fd8ebe1bf41ff447988c611e223dc46308f53aae028914c9cd7012c8a54e15809a))) (q (q (ReplayFast.packedGroup 6 0xada919c4ab2463327c61b822b19c948be3b6904704f948b6235846d00de01b4276522b9a0e1574669522998ee31c41158c22a44f07740de46a386921a8a912c46b08da020403f84eca4471c144b1827ca443054c0a8802ca43f04fc1e682e707e148760ef81be902b04ec40a521b830a067a90cc4a70ed6127a90bc48f03ce414a90ac56b0aca145a909c307084a1032908c37b07fd454e845841922a5483e22d83ed07de15e688b85778af213fc2bb44af8a6212ba3a4c4650e9148362ab8350a41708742ee8712a41304f40945207889e457a601cc1b18053ad675a83bca40b134c3ab504b8b8a412a901c44d0e49480622686d6a3ff133c2a6856ea3fb153c49c51fb88a243ea39cc7410e7147e644b870085770bb415d51f7889e186a0d3c1e7034d47d617782ba8af715ec2be9107077947ce1618750a3e30acc1d851efa25e06bc39586a9047947b68f3813f024a38541e2824923c947a623791e8a3d7139c0178084a3d30b542358cff05720b5c67b51e781f203ec8f2c5ff0bf616a2093c12723c703ec07c85a8a2b713fc285833a868313b48ad84f286730d042828338a3c3041c8efc26323bb1ac432d51cf85ae0a4c08491cf055146e600080a48acf46e431f45618ace158428b51c585de14c48e251db8a5e13ba8ecc45d0ae9475e14982a8a3ab0aa43648650a3a70ba41684429860e10a28e8c4ff0a160cf28e7c6c90cb9473630184f084cb0b6c60d42578bd6187a127c2570b3e093a02dc18300b6017433c86b10cea06c413284ad0335472e1ce83a90b51472600f8084a38f1da439c51c588fa0ada8d4c0d72351470e24282b8a38303f42d451bf81b602e28dec0e7021146ee0748108a373195408451b7800e02928dac48107520ae28d9c08d01ae02e28d8c5a50b3609528d7c1e3034546b60f281a2a357179412851a9811a02ba8d3c1c9036146961c585a8a3470dec1bb8b48a3431a34822519f818e03147a5519d81a603246e1519b806600dc01a8e528487090c09451998c821c44266519786f60ddc5a55195a32a28f42df8b66a32b16c42d98a0c8ef70b8c3bd51938e321dba84ac1af212946461a483c0a31f152430a518d82ea371a8c5c22b1a9946260e98644a30f16dc8ab518586ee45528c1c5b721cd45be292916ea303193c32c517f81ee04928bec21d047545ee0ca85bd08f145e62c28614a2ef17346755175844606f28b9c195046125e62948978a2e30de41fc516f854e11ea8b6c6350c1d45ae17f854b06ad45061109140a2d306bc87b51678d5216328b2c0b505f208148b1c63b09f910062e0840087ef13ec1fb51618b72439a373c6e70de1457e2ef861ea2bb0234016515b8bc2129a8acc769225d1dce3ac86390ee6437a832c54720c9455e294860ea2ab04741de51538a5243b28a7c11d229b0b0c1e0514b8bb617745bf51418e0a258c82649798a5625e2894c5ed0941448e0d7912f215f42bc11c511188ca176c67550d98a961d02834c2ff05f62aaa7dec0b50a96080a539c5ad0b6e2d7a52dc22121ed231e08e85dd21d5207617f80b50a960d4a3b2d06904f91bbe09f81288c270dec88845ab83be070226cc7271de112e61bb8392836b0c1c216840e812f025c05f40b3816606d487d8a9d1f7a2a6c0da84b90b2a02cc26c8a7f0dae29342c790fb153a188c54c85c10b862a24533852308360a9c1ef85ab14e614dc30986ee8daf0c1c36b45ab8b822a2423189d90b86299c2d580b3036a43ec54e83df14e617541bb874689b32a6c87d8a9d0c462a6452d85c314ce105c2e08a890a4616ac8768ff0897302cc0da90fb153a3ef454d80b3036a43ec54e862315320f9c0598a990bc20fb40da88171026299c25c84130836293422f836b1882419c26c86048973299c2db80b3036a43ec54e8a5b0a8e2a6425c8a7f07be29cc2ea8765149a231c1bb86e9220e0e4c89482a715111d960da8307084a103452d900721b110062f08400897302cc0da8a5b097243ec54e84171fe218e43b283df14e6175440e8a890a46450288dc299056943ee2f385510c353dce2df8cea87770af41dd4f45854e1494377c5bb06ee0e4c37586e5112e1bbc23b83bb09520af424f440189a2100240ec4170bc20dec268840122520af437890fb0c6a13dc8a04403860e14cc159845b066d100624f84a509fe207489141b5a2362a747a281b515350a760c3819e836b296c88d8a9d0a8e3dcc21b844d14e617540da85ab0b86170453389d915120ddc2318746836b0f9c88d8a9d1ee6113453985d514b6151c21b86151ee611345398a6706ee16dc05985e107da446c54e85d50c1210dc236881710261dbc374910722522a242318ceb043616a420083870712100c14e82b9036a2934153841b072506d61f685e107de116c19c8337015602b427f802d010a06d425351418b6e183a894c5e109a2181413a83bb057a127c25284ff2247423c0c28488a237113c7b95115857a129a853c29505953dce7b98a7f14e60dec52d8437214d43c62a885e7094e127c0f084f2a14f0bfc840c14f222541ce0918021017d2a4620b90ec8ed7078484740b38166296c3b5844707ba29ca3b5ca9114b61dac059907314e60b0c52d807d017a02d41738e18a0e70f74059406585521b240324eb58c6a1bc23a5c4e10e951dae3b58a9d1d6a3d12774c533055e) (ReplayFast.packedGroup 6 0x11ea9b8c52708ed4dbe23285430e814db6886827ea6d70e142d453698a8618f29b3c225005935b615c83389ad735b418e8d6aa6cb1adc1fe936389f633aa9b0d223267d4d7e2ec8ceaa68f14fc28f933f268e1624911535d8aa2179c250535b91f63ef29acc2ed05694cfe20a933ea1ff0b0c87f8748a68f105417d9346a6ab3df46e9817b1d390e2e1c5815485330a649aa53578b9e0ef21b2c36505714d5617782b4a6a700a40aa5351a38205526b7d009063e35ba9a7d2a709154d362f68a94a6970be4197534981ba02ba9a3d0b1267d4d167a78ef502ee3a327aec52d0e8137266e4817b1d253b2e6e78e9902f63de26fdcdfb1eba3a3c0bd8dc49bf737ec76581731b3939467148e5102f6360a698cd571a2e05ec698509d82d23b0a7f9c3790882427275ecff302e23af29a1cbcb176a12b45e05341897a2f1299fc37905f60ff299ec4ff2677142c19b533985da0ae2991d31d26460ad214bc29705694cde2139202a66b170426884012667122424682e3052a14cc15a533182860452997c1df03794cb609f8124a60f4c1c204532b89662eca994c37907f94c9e5d48b3308722e32992d21709e2414a991d31d01060bbc0cf8488a64314840fd44998a860b0c87f8498871700941c5531f8dee0f0298ec48f242e067a98dc5cb0baa2cea98cd0990d494c5e09e8124a62b08840a7837b0d1a42a2989c2070aed4c46213930fa6124884205840d07124c36186802ca61706e40c65309870e0c2c20453078b46145a837c36b20dd458e17f91631f794c162a29250a607177c30e50af835e42bc980c4ad225d48061c29200a5ff15243a086b90e020a0c2c583fca4cf146c255926725fd44861b79120a5ff12ac89751159baa426429f80b51f7a08142ae81a9222a0d5223cc5bd0d721adc44b869908f217dc1184b4d897a2d328b2c54b22c949f609a927ca3d713948f551c9807e4722940c2d72501478609b91e0a1ff110487f50f98b9e43e28aac5dd22a91d4e28f8752a5bb16dc96e51ef8bb647ba8c2c5dd2309100e2178402a1c7110c87146438b76190a97ec55125f94bb609b92eca4e704dc939449b83c2126a948c135021147360f691cc827704ec94852b183da4ac20a0c14102291d262a18748a3ff14bc8ff51b585de46d28cfc0c9233d467606a919c848704f412149798a3a25e2832c44b20c91cd62e98734a47b0bb491e4eab85ca3aaa1f1c50307c524de0c289368e630b8c39852fd8bce48626fdc16f02e237ea40ec44110394bee2ef896c9dd3137477452f989b617043ab52f78bde129a84bc0b50a96112c84b511f83d2447a97ac1e3033d4af615a92bd05714bce17883f08333073423a818303314bc62e08488a5df036c86b51c986d20dc48e482b4800b00dc3618c1b000a0aa2976c22b021d4bae87884e8a5d3007c15c52e7960a4a4a972c6910cd54b8e2f183d4a0c707ac83152e1813a026c28b512d8b8a4b12195c52905f61064195423d844208f4896827aa5bf17a465a52dd883612e296dc2f906554b6617282cca5af4b5c587844116e94b5e223843d16314b5629f8202a5a7160427e52d188de11ac15c52cf87a245fc20752cd870a114c20452cb841a37aa964c59704a54b1e2a6849ea37b04bc8de52c58a5e12228e0c0ff23814b0e19192bf81124afa960c4e9209714cc82552bf8186029295ec53309114aee16f8644a57300dc16e8644a56f17f43009084a56b08ac13442c1858217e2959c45b0ae94ac60a2860304f14abe17782b8a55b0ba416752ab828a180c17a83f0a5530ba416552a7852a0b8c15a52a5819e0c7c05252a381160292950c42b253f0e0c207529d8bd6187294dc4db0a5e15c294cd1e302494a5e0a2907ca52b0b9c16552938cce0602948c0ef02494a3e1c1840aa51b0124132528b8026006c0425289830e089a943c011003202128eec2d9068e0d7a8ead1dd021d00360068007064a47540525285864a0292941d1e324e14a06024829300c946ee0f684ee812704d48dd40918122024c28b527f879649da93ec0330302199c334865524f7306c0018108a3870bbc8e141db83b6486a93cc07b010602bc01282b48acf00cc2b35277827e45fa606cc0d175549d61c891cea4e703a41158106a4e304fc1e58124a4df011c936c6410d62098a1d7c07f01060ebc15c926b805204521e8c3d101f6049270ac0f71c29071e0e38183033549a60f681e50911429e17190a6a0c70384831526788f21c5c3915265812a430292fc04d009e46c25acc0c518292d362598b4c93eb124c4fa4a2788da289c5ac82a715de28a62558ae8944f12f42568ae7054e2d5a512c46b08da289451484b3144d497692e8cf905ba341a248d25f0922327a931c0cb0116028a930c46b08e246ba926d24d145d497e0e981cd1911497617082df19e5496692c863ea4b7032c0698be8a4b319540875257811a02e292ad25319a6072465c525383ae0734650523985ce48e2928c7410d720a02927c1ff18392d66235846d16be2d465a884ab16b149362558a34a49711ac23891aca493415c34a4c6399be336c18f8be098bb318c62e822b1841491e23a8c7a8d270344349524580920114627524388d611c4920c1e7034542fe29282a7217d48fe1bd83f8a47b11ac23783a3057148ee3888640a47311b423783c7059d48de198923585d6)) (q (ReplayFast.packedGroup 6 0xbb41f8441f8b621744a26841f082e18a4306862d28b6283c9dc8437088e50444fb470d889e5172316c41f2562513420b8629144628e49009411143210dc9dc441fa56228fca2683110b6217441109407142e0ddca02841f14421c34227873b21f618b4a1e8a30a8bb25b42ce86d6a77316c42e893b8a8b74804a1c8451162643ec8558b99035e18daa03c5b10ba20884900943908a242f487d8379280e2cb4a1e8b26a8b34ac4a038b34a89b51349bd9459086651341bb83b30b62174411a811d26ca2884227939b1de2111c4fd5459a89a4ac49bd8a3e8df31be49ab5457a2ce08eaa27c43722a95136958944f143216c42e8944d141d513ea2786292402515ca1c8a1d280e27daa2bd2010b624ac42e8944d1445513ea2b9201289d515e9588a3ea8ab4fb45b754538a564172a28c52b21f9513ea1c85b10ba242f4a26c37926c9284622786d6941f17441108a0f089e43ec36b941114220dd4a1e8a12a8972dcca038b0ca887117ca0c808128854cce49b9332a893179c87d93a1086e0eeaa23c0b51c095116267848aa88701e41b950bd88a224e487d853717462e7458b80b526e606bc85e54418c760812a1fc5d104422e8c5ce943d8966127aa1dd057050150e622891fc852b0a5415b497d8a3e25f2a1bc5471eb94e9e2a693a6a18f10ac94746318b8a0ec415890c686fb0df4318543587620f9415b537d8a524df2201c403085150ce1b491fea863142c19f542f8a921d02a16c5af0442097c0ca90452803500435b533b8a620da417a82ed267612baa15c0b50db13b167628614a0ab508c21f9054a85315248725427a84610fc7625425823a2dcaa04c29f0761500e8239402a69f505c3b652b1a56242ac2e889630eea188c2a4861507ae4522958d2b12156258c3ba862320ca2bfa66ac28b19a94ac69a792b10b62188c2e8822128120de49d486270eda508c59654098c4e2e8a9a7d2b1215616c4311838d0ba2088435b89630d321dd4a12837919d645dc23184f90c2a10dc21f88e9282227ec5938b1f04be08c426794090a5e063c9a7542592c61dd43119065162d508e2a3843f0c294ac631192b0a7ef151c2228614a5634ac4a0b876d0de217448a486150a8e4fdc5865417a08e42aa958c5d1044208d4226941725620a3c10b8549017a109c90181471c2a09f44b187750c2a112c4fd942184be37ea958d421282e11341c2823520560a44282850b256215c2a10c6112841505e30885f3046a504ca0b807b050e4feaa10c235050d507e0a29418a82f1134213941728255076282850b0ae1506e03d807904f15066979845ea82f038422f5415895217e2a09d201089a109c22f83dd06e5471e1b485768947429c251449f88ca471c89742c989aa17b42a682c9093d5046219940f86d2117aa06c0ab06120cf28b5c0b522d545f612f917ca77b4ef49d550f3a13243caa05c20d03f150262a685ed099e127a9b2c221029e45049b28282a1fb42ac87e860ea7b315349ec5407a2823fcaa02c43d27d9500e0a390a8a73704ac393939aa8031a6411853ef88ca4fba9ffc079043106ee256852703754ff60d786b720ea08e29fdc07927f309e414853f7889246121fbc7610eb633ac37d83f6a7eb17440d7912f0bee08e29f9d04704f54fc68548cc1225d4f6629793d899ab0a3c66a53ef835e45927aec2f91eb942f685e8204838307840e05373835e4dca9f6c22106f2053c8a083ff27d713ec346904ca7d3146c106917b1827304c8a353e7843e08ca9f2c20704b60a420ddc19522f606ec1195249843e0654140924904654c4e1ac9312a7c74f8c82284f90d194f8e22493a90eda18529f0c4431d8a463a9efc52727bb087c822819508f14d8e0a7904d24461adc9b183fea7b71c041038dd50aea0d6440e53d9899e15c29ebc54b27ab0be431e53d3832a44aa9ddd3bb2305455e20d9156a7a309b414853cf85fe43629e6c52f20a54f2e2d3936706161042986d309261a10220a9c153061a10429b4c46526d14f26256917aa78f03a48f053c5a0ae4132982c46526094f0e1068fbca78317ac1428cb4a77f106c82f536784464d9a9dec50b27654eee87e827e9f73102c206859d1f711be611d86a90df14ee6110918506ee4ea437853b788ca150c86453b5a08e4e1c81d53b3870a114c20852cda59a142c9d54f499e923ae40b78deaa19b11942a281af21994ec686283f6a753411c9d453af8bde2a5282ad0551fd54eb62ca83d4a757114c49c53a9a70e1d129d3c4cf0ae54e967028ed502de3d929d1c9af095a26da9d0c551093d4e7e0a79346a73b00fc01e848e8c870de4321539b871206d29ccc37726ad4e5e1b48531084b10949cac307067945de2329176a72714bc2b9904fa09e12229c8c41b082e2b6a9c7c33d06cb0d9419f537b844216dc9bd538d8b6e4e229c5c5b7159e2bb49c4c37726bd4e1e2c4827aa6f70ddc9bd5385887241aa155c47505554e0e01c803b02cd4e0620b9170a653105c994531d8b824c728c8c11d0bba46440bf52db854e4b6a9bfc5e1093d4df617c8740a6f7177482f5379809e01442535377882e11047f8537596820d7a0c2c18504a93ad61bb85cf1d694dce29c84b30b9a125a1cbc033006e0e5a7f9c14f1fe54c7e2ec846505fe10e4161931f0c914d7e232935e801f19e40074ce9805200ac6745091a122) (ReplayFast.packedGroup 6 0x187c21b8451089e2e145d0909f16550b9617282cea973087c2dc905ca96f17542248614a96b047411e549f8bb2527aa59c1b925ed52c62ed89e6a95f411482493729ee70de47b948fb9f7a23ec81b54ad81560cfaa55d2d3284552a6236846b09dd529e3b1889722f5529688581bc8537129c250829b2551080685581af11f60802a00c21f208a16e4a0054a3a84616049e754a183e63a82a4fc543216d5276047802ca6d718249b546bd8b16160c35e827ca937112c30a520d8a860b0c2328647207642ec369920d0e914cce2f3855127424ccc2505499850a095a261c12315350a9615284c308ed43a62a790e8a92f12b43a4549586f6524e0a783fe8cc311040a782ff279e1ae43808c9082fb053c17f817d0cc243148238c90a923153490c547788c651daa47c33702ca0ceaa36c30728d9523684c8200a917173c8515489860e14c41b4946ca90f048c5515485888e2e3aa41c441175552062138fb6a8ff0a14885545f8352517aa3ec44308922cdaa3dc1fd019a07daa3cd2b1153551de29390d8895f15342575097a69a06a484b5475889a51aaa39c62716c151c620b8419157941ae16c836295232a4483554058bba5012a37c4ef0aed51b62168336a2f3151c17c87410d721dc48bc827aa8d7109c22f546989561d22a33c11d20d943fe2ec90fea67f03841b9508b887a422a195c14f267e1c0444b86d1054e1ccc2ab832aa8cb10cc22f4399806600dc1cc5461835e2a3aa2fc207040143962a791f6a07316542c7844f207247da7c1c62717692d4621d90e51f052d3e5a78b5f095a2d5a5a6cb4d16a1517625984ab1771516681a918ea8af153ca2ac5df23ed44062e09100a89f136c2bb51018a9e177c880523ba476132a880c52f09b64a6c3a5856f220218129a8d2e126a151362e282b30672485c837544b86d20ce2a21c0b51b5150fe1c18423081150f62e28488a84b172c9f0542185da00fc02580d9223d507e01280232645506e1bd84391fd5504e14f81030761501e0c99262a7fb10e48a9504f8a5e4f64267904ea7ef14c4a2653f581ce159a9f9c2fb0e814f2629393c885570b7c15553a78a5e4e9a9b9c5d527ed45be2dd916e8e6716ec399530b84464c2a8bdc52722f5473617a91cca4df00d4937471b8a4e45ec0ca871aa6c314c42b8535b895a2eda96ec2a725b942f68558cc126e5279e11093fd2155265622784ff0a0a107e8fb859d081108ee22889388247107c2d8838d0ba217cc1108123217a08ec213844f21f64b344ca854f12de25b42ce840b0812051c282828b215215c435b896309521c643b385f904be455c4f1938d13cd26562278427259a510a11dd0bd024616c411d943926c24d6c20d937b28a226529add0bd047650e49ad9361a8ba048a9adc41f15522b0c22393608477048c314841f0b62174411090fd0476516c56a50fd882e106c56a50bd8246107c9588221217a43f420d8ab121561ae435b90990ed241d47de93f5040e2bb49ec935aa1fb4ac4091841f0b62455429490fca7db183ca1d875aa2ab51444bf50bd824618a420f85b12562088457986f9883608ee294905c8247048c85e85b1071a17442f98221287208ec213844f283e117ca0c90fb216a04fc37c83771bf6097c2fb849f14611be6a108a168477048c85e94390df22dcca12823b04be288285ec1230df2107c1c685f3217a4554213844f2885455637c8123217a2dcc1bb8ba30b6250fc2a885e721f610dc58b9155222a1bd211dc3770b62174411093ed047611943538b9d0dee513c87d50bda17a4d5e1c28453275640e62138cbb8a161022379c2c302a3111c3a84123a562048c51f825f0b6208849ab90aa82474ac451f825f0df22eac2d885d10be6088411a8bcf02462e3c1bb8cbb2071048e2138fb72406504c226815100f2506c22f81230de637ea9f6c22106ee0474a2b53b9a2061aea4f2c975285a27929b0c41f27722b0a9add2b115ca27bca16897ea073174466ac22119d6283e35b90aa8df31be4a2c83790b621744a1c8a0f082a4d92507c41f0b621744a028acc8df30de420f85b10ba208849f6814f086e4d84a2c90fb15e2107c2d885d1044250f4575441f8df2107c66a85b10ba20884507854f0a6250e41b494110aea10dc227820709ea4ee4581935b208913d61bc841707ee183c27a84f719d61bfc81c4a0f8df210cc314841f19aa097c2d8838d0ba217cca2d93f3289610dc9dc844f28a91be6a038cd5083e097c1c685d10be608845078433289610dc2278b73284a0ddc37c544ba83e117ca0c90b5027e37eaa03c3f319aa16c42e89407280a512a9d0c5e72741335666a8235050e10cc1b4933b0a625034a2f841f04be0e342f9946124024e6c1f880bf028a518e6fa8f5302de3b0aa30d2b1044226ac822942d0d721adc5cb876920ea47fc9fa8b9e99ab517c66a862925622e949008b89165e111c9dc545f99aa51762d885d128b70de420b936499ab107c12f92b10442516466a8baaa6af174435c86b70ed241d438c823b047217e408e81a909522e3c9a693f5179133562e89201171e0ddc08e8b350476111c35386f726ad32fe1b4833d0672474418292af095d32ee9d48cd50e9e17e42ac8cbb051232faa26c3690ae94fce11092012872114449c90fb162614dc5cc80b527e606bc3438204941f4804a1c90bc8c5b)))) (q (q (q (ReplayFast.packedGroup 6 0x5376235846d03da0bbc27754db97b631d40f98c70a97707fc639537f98722fe40b78c5aa4df07840de42a383ba02da146c28d26fe0a8c937925f0b7214ac230846b043e411482e86b90826225c8bd891b02362e5c9e78b20a4df0a8c9bf828d08d62ef4923ccd922f50a8e51f937f248e0a8a83ccccd193607cc5f54c8b83a2075464542a38422166c2d2846d08e252ec10885070a020a2c83c857505e611ac515852b042208d4230846f06d242d44fe82b713de02d48b28c0f17fa30245ff8c0703960a8c09c820b24dd4dfe4b3937f139152ee1288291042a06f29f4c5070a0215d29bfd25f08c211ac23689b50f7626f42918545208a1ae4a5c87410826046c4d582ff1311491e2358471235e491c10885070a0241e40f394baa48f166c2c992430c0948ee0ea80d1042548ce6458475198548c619982b6a44b11b423783cd059d47a6249923a9913322423a8ca8a27b0eaca68428d851a44f4108859b0b4a085405b828b04a144f6254821120f3141c2808570851b12a410885070a020a342b84ccf938e12b44de428d84b612a4108859b0a0e1694235850108da081c0f48ccf04da0a34a39856f227a41e448d9120a0f347a42569079137947a683c89c6a3632d742568b66999f12a42c98756996711b4238922723610cae9238c708423164c108832b0952537a64fd3e913910cae64f832b042211ac4e493e91779327e51f832b84220cac137937f08da11ac274932b2496327ca6d81950c52271a195c211046a11ac238846f24be53746598ccf23d2339461b8137244a48c464f8a2b03a2098c8f086ab01ca03a45828655218231bc0879221011e02545118bef183a0cac95f522588d611c40d251e9842232cca704ccf88d611b401e87eb123648cc4994cb3a9ba490ca6c94d5244a11b423584e9046a11bca6482f509da40340e294e3199e0f7c956812524ee0084057816708ae109c96b8cb2999f11aca6e846d09d20bd427681c524865364912823507be539a659d1e9186a338c64e8ccf19662fb409b822b019a49baa73c5a3024a49dc07281b508aa4b5c61a8ce3193a08ac8f054e388da11ac1f384e8a9b7084423585930eae536aa6ed4dd29c65364236846b09d20f6409d54e38076497ca6e811121820844a718ce507ce10c4643811b1a2204e4a7386291752106457b54e7810e0c440558bef01964b9c05254e5806a074460154ad8a1e1404a5654e3842253862c994df8eae4caaa6ec21108da11c42c98815236253640de807f022a03c43ab932b18b231bc0b48c8686830bd41a0411b88e211bc08d54db8c522eeaa6cd4d7236108c610f8230a9af078405b54d588d611b4a69c07d00f613b2995c46d2655046e910811aa9a30bb4968532ba65612f42558bc6a65711ac236932b17754c7e1bd931ea99f4d7c35b5079843e16f40ca914720f208c2a03cc7b17ca319c0658135280d53360039290a98b10f48a9526585ea4032108c46d1786166c2d2846b042213a4912826f2992095417a84ed00f6533493281211712531459754cd81720084932c3df024908462358bb708da2f0c108826f0e8e492c51c84ad193e493e0ca89c2892f03dc9324211842202dc2358bb708da2f0c2cd85a50b26094414586050e8e12b4669924f092e401c6374497828e053c5d28427023508462358bb708da2f0c2cd85a50b2601eca66828b0c0a15143a385cd095a321c669821104aa493c86b80b918de00840b692711a2508460d4824b092e084462c54cd8b36169412894cb83ba0a42a64c46b08da0784a63c2f509d95316236846f016a0b0c1698c10a49f493c65c54bd843a08e2a5dc57529470bcca545473947a28ac2568a32a8cf2d8c5b384bd16a94dfe3148a3ca6f3188c3128746a6cf51cc5b2512585e24492828d36720a14cce27284e701094c662f4838517994a3e2f084d1094948be0cf92f0a42715442f39378a1e7134c9bf50b78a5640ea085c10b0016066a84fc3df0e8d2f36026805107a92f2e440887f00592efe224844b16112e8622488d0970b111c5974b5f8b8213449994b2ba45e463a577d0f72632081254cc22128cd28d62a581af216d24e609e917e8e8f28d454c8bcb043e24e43a38ba108861d9481b86b912c618343ba89390e8e2e84a518b2a95331d1ca5d4a738a56436249ccb2b179a29cc54c87471742053c5778b8508a224e487d8537016a42a45df90f30d712bbe3a38ba108820bfc5e68a7315320ffe0a7837b07fe1c144b190a894e70a1484f42018a8a08024dfc6fb0b0e3faa3a3c427298a2f343a3844d29791d1ea628bcd298e2f2c4df920308164a3c9098b8506ea2d7c5398aef1656175420d85471a161d1c51a49bf979653145e694c9240210a45c289bf0eda4dcc59554c995de2f2c29494c5179a051c51a827f0b72087c82e896308361dd45af83d716564dcc5c254c788962caaa62d4c51656142c22791f7259a43ec2ce85eb170a2efc275840b15320b0c3938447023a3b9aa62c44f26123edc2068b8521f62cac5df82d305862cac8039033888e40ca84fc6110bd6427c3808dd5298a2e14595861f0c3a442c21b844f0a6e2efc5d082c3016a0bfc1ab54c58bd6530e228861ea983113c98854bf82d6381a4dfcb5f0c6a26fc8c1841717424804a5ecb85165652bc51a509f979a427c30f844f2977053c5d0509f979a) (ReplayFast.packedGroup 6 0xbae236873118fa0d241a78c7f190611ac23782eb056e0c440cd8bdb257e193432b92d1071a48dc89e8c2302ce46f493f8c3a8297000c236814b0e6231f2360c46d0e61090e3988cfa8297000c0a582428cbf04bc9fa435f88d611b41af424388d611b42378c7f05d6066c96882b717b60c44018808901860294326824329ae31cc0ff8c7506bf15b480642438cae1b041c68043190e0b6c89e8c23237a30ec1218c77026e076460d424384860b1e122921c8487321c16d82bd26b60b1c1d9824318f1052e001814b247a32020a5c2d90006052c1af42e588d611bc172435f98b6056c1af46538aaa13b21afc0c917b6022419193750149052e0a5846f08d60c44172c2ed056d052e16c80c906be1b7438386df0cae44f4a68838d083a052c63c8c230512042409b8c7685ab15d427442cfa6f2070a146d37911d1098e283846b0a0211b427494df0ae9066e235846f05d648c2077cd0d19fa0ee462a40b7809a03dc661400398f602dc67b800302e6303a05bc0b718ce000c607927f18f605bc62640b78006303c0b58c7a800702dc626804b000630b467782ce816f098c679804b000630b40cd8cf5007603bc05b90c119ee021c0468be5051a033c05286510dc6477467882e72449098e0258003185a33bc13142cf98ce05a463d42a5829e2b620cdc00302c630b20cbd263160a199c0658180823f012c8ae410781de430205bc0ef24e1002e236846f05c9000e0018cd719b607540e8932a8007066c66b8cdb026e000c62680e70016041ca7d80b68017335c66d846b08e208ac00540b781ce01146798cd719b604dc019846d08de194c32c865f0c8a0b5492e82d919e20b3c1d9811f046a08dc6678ca88007066c6798cd719b604dc019804d054a02dc32c94f90006303c021863f160a065c649822b24e6041c63380e519862f9495f828d29f9330e238846f007252720cbc003181e4984661846b034207fc654400388d611c4001800b834a324a001c0b70cb233e4661819b19e653e4152804d19ae336c09b8033045649cc0838c670006002c24b863f007219c45f281f3032d33e666b8cdb24c2324c93990dd18cd02de0cd94fb033633cc1528cd719b604dc0198645008e32a467c8083016d33e6019819b19e60a9466b8cdb026e191402494f319e10a9616a82d91f05066e0cd826398ce31ec0b590b5181d068e04580cd0145066e63d819b018a4bbc607419b99ae336c09b818119ae336c230866901d6324c66b8cdb24c2330c0ea8137006611ac236847108de490c0d18cf901064a34a7840eb8cd21ab433386710caa04dc01981d104564bb4083826904c6000c00580ed01d617442d88c1b032e066c38985270e2a0a9266bc033235a4ab41478cc318f604d4068868f0cd2518467c81ed2946335c65494870392300aa7fc45b081151861478cc303ae31ec0688135255a00cca438c1aa80f075c94652ad808e4ab490e8ca8a35b5384654828f198607fc60791b329fe5384654828f19860724023946100662f948d69406a9ff0a3c66194e1195207fc8038c0ea35b11ac23881f3235a324aa7ec15f19e953ee67994f981a631eaa30c2d528c153860ef80b6a90f11b423782d528c251cc67c82db29e151ce0f6860329455186235846d24ba180c8dd532b9926498466152ad808e01146548245189948ce04680c101713e0e9128cf0980f03140688c0697734de47c18bb8a23b0784a514cd784de4872652c59b0b2653243024c89895a12ac3a34a9d82de2fe22d7d233042305a40b58bf48387070c1088aa3042211ac0e18a8f0b6a148c2d7859b0b26322430284a90a1e14042378a9d07ce29b49578ca7291e294a54ec21108da2a5c28785a308de0f9c1ef845b08ba29b453c92ad08122a1420b8cfd058629822d7c211038616bc54e8aa28b5f08440e18aa10a0e14046528575042211ac0e18a8f0b5e11b454b84ad0a1e168c551852306d2476422d8a5314c210246538a8514da4ff41eb8a78994b070c64482110516335c6528aa099af070c1088829105632242cd85930c0a44749324a9d84222a843148a9c994b335c2fb8ca4a4cb166c235846d0b26499430241bf88da11c40ee81bea46730ec0ba8bfc99df00ec238846f012a03c40164ccf88da11c40f081be994b538c67741c388da070c23581af1766333c4de92471465070e108846d08e2070c1438ca4999f11b42388211038632242cd85070a02164c2548605265615c4667828b1949333e2cd8593191212a43028ccf042211ac23681af29f22ecca1694729943521c5b44c8984224874a70846b08da11c4893828f29f65344a7e932b04ea068c644855924663284a308bb299130844235846d191153f614494e119dd53ee14494e119de538489383e7265532265e18bb7153a06bc64454f9978e06bc55054f796d22d8ca7ac62916cd4d6ea7a8c7ca6574cac235846d0e8e4d6c5e1523788d611bc91b54f598e6124c643521d88da11c490e54f388da11bc16654f1859a33c2a77c82b035e24d2a76ca9d0e8e53ae0918b6286570cac64354e18c065382927cbb7249e28e2a70c46d08d613a40f694e0a9d3294c560812315ed539e34181fca9c70bd4a6fc1eb2951333e235846d199e26d2146cbe5064633ca108c28d29be07b4108826f29c3528c2838501051e15d2a6fc28d0422449e2838501224d)) (q (ReplayFast.packedGroup 6 0x29202dc001000648f4172850f0a020cf404680bb00b6052c6838cd3016e0754672414b80b60004108814b03b2075c65e4211800611b417082db0485052e0468003000e53441c6927d0219016e28080bb011a000c91e82e50a1e0cf402d8265029602de108804905b202da132c00108da11c40e281bd24a902de0868007026a000ca68838d145a197c63780b718b1052e02d826505b201240a28501000202ec0468003247a0b94287833d021a001c09a831129a20e34176803f015a41f45ac8a2d0cbe052c63080b71885099602d81450a02000405d808d000648f4172850f067a04340038135062253441c682ed007e11b410880ad20fa494c0a583d70ef63312108c00305da04346809239244a19720a5c03305c2156c1b186df0cae49ea02dc1450a02000405d8003247a0b94287833d29a20bb401f846d1992341c0eb80ad20fa32bc023814b05b6016c67d414b821a000c91e808d0a020b94287833d000e04d4a68838d145a197c63580b718a102ee00180bb0c06537205dc08d00065344176846b08da084427484ed07b207140f3877b017604340038135000653441c6818124fa199c16c8655029502ee046800708c2337c64c80eb0175084600093e88297001c00194d1071a32549768cdc8177023408680a9800e04d40c0408d8002043406980d11991001e00194d108da001c02dc3d70ef5001e001923d227a0b94188810d000230a40688c2f000e30c416c805b06c61b8c33785010a1e0cf40c08131183e02dc4fa405b8002000c89e855d1851001e0868001000644f461480d105ca0c44235847103362f5c0038c3728e630ac09c81810cce2c1405481f324823092003c003227a0b9402d8c2b06d6001a02dc2db0002000c89e8c2903ae066c5eb8031021a01240688bac800f0b6c0008003227a30a40eb819b17ae043491e804901a20b94188803f028a001c5f8804b224a079461281f30176059c0988497183d001e001913d05da051401f907d184e00040ff8c288003000c91e913d05ca0bb401f850f0a02016c19e80e106be000461b8093185e001c0ec81cd18564a5c6134007821a0004001913d000e30ac09c805b17ae032c01882ed0a0248f4172850f067a0d7c61b80e106224a3432692bf25462fc486b8c20800f043402d8003227a00045eb80cb00620bb4280923d05ca143c19e835f186e0384188803f2842447c5f8804d0082014495f8c1f185e193409882648003000c1768501247a0b94287805b067a0d7ca68810d0002032c0628bef17aa50849308be117ba08ac1b483e70295000600194d1071a0004108923d05ca0c4432886bf08421404287805b067a0da42808003247a0b94287805b067a53442cd850708b60f9c30d82ce8003000c02d846d0d821244000873117cd0006360849107ea043409a800305da140491e82e50a1e016c19e835f062253441c6803f011a4afc05280870002001c2b38a9d02e20bac0269225218203dc63442eb88da1cc41754a9d800611b454e873125de31a254ecc1124723062360c00305da140491e82e50a1e016c19e835f062253441c6810d17de023495f8c6f25de307232ecd1302e23162248c049021a04d40198501000648f4172850f00b60cf4070831129a20e34176803f05b60fd432f863f0ace195400380a517b249840268bdd223e4bb45f043f580060bb4280923d05ca143c02d833d06be498415184908423000c1768501247a44f4172850f00b60cf41af831129a20e340868c3317d634440498135019633f402482db0422029400382a30ace49842484211800648f489e805b021a2fac0658c33026a4b9a049c6c100050236065809323024a8a02dc15b01ba11c423591af0006066c91e913d05ca0c44a68838d05da043401f85a30b4a084406983eb1a0630c464c8c6b009602341519421012643046578cdf0cb61974080822b0d7e04fc20e808507ea07ac6828d070796016c11a81288423056c001913d021a08444facc21236605ac5f8421181ba495c0ad80dd08e211ac8d7800303360bb4086803f153a447c1088bf902d630e4238846b235e000c89e80dd007e0bb488f815b18ba066c635846d027e489404281eb03ba317c6348c6f069227d25fcc10d026a000ca68838d05da30245fc8c1517fe2fd40e892251822012416c8a2c8423043408b8210953b04340268c2d0423084454e4c2d821a2fd40b58c38981f30540b78c508c8b0b643224be5821e19549494bad8272300a5acc46b08e249548d78490858f132c1639244945b03a42b34107809a041a512c0d101962f7a265c049008e32aa1f5c0d316b10bae62c82db189d052e2368a2505d6322425e8a2c821b052c0018bfd021a036c0cd9237227a435c0b3410d809600fc287846b0a0211b4238846f18fe043417792af04c60adc1c683d907d6180c89e923d0ef631dc611833d18fa420c09b80d7011a01248f58085005a40340e280e518ea03542b3410d98fe012c01f859b0a0e143c280847108de164c643856f0aae44f4176923d29a2308c172833d071a035c046802d01ca043463a942118ee18142fb8746821b0c4463f8c8705c211ac23680d503ae0d8c36f86570d96043408491bd025a04dc61d808518ee48940ef81e526b631c45d684cb032a4e8a383c55724550bae236924d1449052e00182eb02951b7668383491a01) (ReplayFast.packedGroup 6 0x5400b80770fd6153c9e087bf2156048c35c86e30ed24c043ed9439114f0b2c90c489d8e8e204c09188a6899318f4264484d8b7a45ca41bc911248e1ec23d1c071007a01d4106819504323e4233cc1af293d02a60548e0d1c220d1c705463d897a12b44904315a1f6114416541918cf2064418a83d711b90c560c887b50322222c22285d50c7a214c18a893d0f4615247ae87d78ee2463a33cc191116619e40c8863d10a60be4445467983221ed40c8863d10a619e41538525062a24f43d185490c8e1c3c82187e48cf3064431e88530f6a14b40c88315127a19e43d185490e821dc40c8894d0b96463c225888a8f47118c23289150df224b218ac191062a214c31ec1910026004421987e52706222ca5788dd2402055218ac1910f6a08340c887e50a3e189c4a6853b007a00fc82286b90d021cfc9909147122a170424684d1095224b42af8465062a1d021fbc7dd041a1e3218cc3231fbd064631281910f460fdc0c887d70632125c311863d07ce1f8231ec6230c7a0f9c3d8463d8a92188c039807100ea01dc18b89110b860f6432e88c50ca2239a18bc52908c60c5a18cc62307ee14a40c8803f0f9a22b42a485531136118c3ce8317832a18f4821831722c21d8c34083190e810c5e18b832529ce13f231ec5290e2a1c7c387863d0d061d840fe831b22c10c6618c81fc8faf16d42dc86e28f4b153487947a3914e127e1f3937887ef06441fb862326f222b424f884c8e2316b42dc87e08dc71f3424b87d687ef06441fb802f0a620f9c41943f787ce229a0c8c6e307ee1c4401f85530f46106c41b81910f4a1f5c89b916083231c4401f85530f4620e4137841b007600f4153889d0f1a1f4c2138fa31ffa39a40d88191278d227620d802f0a3216dc89c483990121e4436087be906f1b8c3d184430d911e8e388802f0a621464282882f0f861e8c41c9481295e20da3d1c5b7087e2a42388c6230fc21c44132884c8e23106c388892708ca1ec48c18763286e2212388c6f912221b043d846f98a5e1c42371c6e30eb6415c82287dc8dc716dc8ab87dd108e1eb48c1841711e2480443f94af11a10fde37193790dc60fdc2eb803b0072109c0b38221028e2cac1ef8ba08dc70fdc31185b7007e088436694890df22132366c5b7007e154c01785190a6209ec82e905708361b3437193d310791dee01e803f0a5e122c38884a9225e249a388c03d007e5112371c02f0a621f0a366c5310f250fde0398071007e01d403b862307ee23c43e988f50aa600bc473853110721b043d143f78c46175c1fb821d0fba1f84017853127c21f0a1fbc3790c46175c2db803f07ee1f743f085490aa600bc3eb85190a62118c3e182fb0e710fde20b83790c46175c2db83f70d9a1b8c82a887e8dc7105c2db802f0a32183a366c5d720aa22121fbc075002a08d484785d70ec20fdc8888491087e21fc442803f0aa6416448246c9882e16dc29490ed0eb11b06153841b0d811b1e2e0803d007e14cc24746c1a2c2227482146bf8352416233cc03f122a154c49e465f808a197a33bc89b0246202233ac5d719a919ce48a84bd1279197601d803f1889194621d91528c67011431944c98966241224fc42f1375125e01e803f0b8a14bc247449188c6343a210c17902ea3a6a1facdd102ee36521f5c03b007e0ee62c7859d07610d7e77c918d1d210bae254924685cb04742bd42e3832a051c10f943b22550b3e16190a2858b048c41142ab90461f9412f894c855320a445c812312a50a562dd90be85270b341ea4211807a00fc299821084cb10cc4dd4243982645ea108d39d0916170427841c7843e16fc20d852927d906c620d93ba83370a9c8214199809e01342d3859d04b1060e224844b10d1052e221844b10dd047e95f834926e9029e06681f3033219dc33986c90c9a0aac00480a681b7036c1b9410d85c60a5205dc5db093d02de14294c2815302a48118349203d02a61a7834b2035017e3118a0a8017002c0b0800b02b6002c00185a30b4a040402e85af18b5017601c847108de047a005c05d019a033c0018001053e143c280846d0152017c005845d08b630ec63a8c7d1902320c02d82a307720c949ad833f158d02a663f859b0b46116c04983d480bf033c0018c7e80bb2f6c001c003019603145ea90b524b5000e001923307d5000e062923301263044000800300b63074238846b235e2ffc23a8039018211b4178805d17ea02a46008493120e447c6598c09046e2a1a02ec2f100020314919809318220a4c001805b183a11c423591af17fe11d401c805f0182166c236804d027e447c0428c0903ba30042498b1b00ba1b1c155831106e6116c4b686cd1832070c22282c480bb060c02f805d0cf219d438881b1038e097c26440a9809e06fc88f8cb2812711b423792d880b70bcc1af400780120aa2001cc0723662892000c10d000e04d4019800100060b9418894d1071a016c0cd8a25016e024c05486670cd202345ef940717cd02a6086800300b6066c0008a25015102de086800300b6066c0008a25000e04d405d80b7252604340018001144a001c09a82e5062253441c68655011a043c5f0822b24862f7205bc10d0006016c0cd8001144a001c09a82e5062253441c680b681770434001805b033600045128007026a0b9418894d1071a51cc05bcbef252602365828655299a))) (q (q (ReplayFast.packedGroup 6 0x4bc200bd22704a90056012830906ca5032009c037063e0b740324011802600fc28e853f00ee005c0c8803922160b3403a80a900ce00bc00884ed00e208bc3148211002a01cc4174211816a2212038c1910072442c00980a9005e13240388015124e12ac4884015807200540c84071908612ac41e4011832200e488580130152004403880b9005e01d403b8211105e08643c980b5259508be01c801100e202e47044073a02a33b4822834d214900fe03b81910072442c03a80130152019c0178853125a084448a84ed09561e8c3da403d816a382201cc0a90322004403880b9005e01cc01e807500ee0a1401f82790072222c429894d05560b1405a88b3209619cc2798dfc8073004c01f80390322019c01d862904ba249a01fc0390322004c12e83df07ce019c10e80a9007e228442188cb208a0ddc36385dd0d6e1244482403f80ce00ee82282010d7215648ac403983220a1400980671046087c82286290d6e206c1f3825d07be1fec406938d0ffd004e0c8802f00720a140098812807300bc01d822f1216064425482a90c7a1d1c0548847002b00e401f915f260613fc285915b08b20cfa009c02f032200ec25482a9124206bc2ed893d045e242c29180150022004c00b8bcb00ce18dc82242a9802a01d4885935d050a423a01dc02f127a08bc0548847002a0044009801717960644033807300ea01dc12e81bd059a13b449082a90e8e00ec46885e908a2480405b88f1102609e422081af04be3f0201dc5cd00ce16e401d803d0e920b0c3b48e711f5a1d5411585f8855300bc0c8825d124201d4117807709da005c16680150022004c5e5807101720f7c46882c3016a386a117c0a9005e211c0c8803d00ea01dc363904b0422442c142889c815302a4017887f1116064412e822f055218a444242a980ce222c0c8825d10f211942dc8015007e177c98e83df09fe219c30e91f70bb20a1443693150fe908be0548879005e21fc445852900ce16e443984ab0c5222141f38ca710c102a60388077005e0c441b98191002202e40398013045e02a43d687b506b618a43d8915f07be0a14092879f0f2202d408e8da4815308bc038802f00ea086403b831106e6064400880b9002e00fc87d82cd01520aa405a82e2864f0d3c7f342e3807200f46918ddf03e637ba154c52d05f2019c017835b063a24f449085b9276e183a117c22f0322019c017835b127a16e4228844f11a24ff4478422f886e02d4038802f00ea08642a582f900ee0c441b980110172019c01d8039007a00fc7068d231bbe363c1548def06a60c9c0f9822f0da645b43da42a9807200fc70683251a4506460c8802f128a256417188b90552106c1f5885885530644017894511220aa43b182e311721cfc36889590a3a14fc01e803f0c52254c1f5885906b64b6c48d85c10f76123410684a90abd0fae0c88959005e2514314895305521d8c340806700e601c403a80770d8e40fc3dd8315841a451a154c191005e251415482e38322256431483e712a50aa60c88067005e251445c819112b214742dc807300e201d403b860f0c52104c20d895310b24e0c36387bb05c640fa132c22b1e59019e01787dd0a7e1f940c887eb00e2004400b80770c521f8405c87c7016a09743ed82cd00ce0f9c3e683df0fa2111c1618e1b1c32155c22787790fa5097600a801700ee51fc18a92fc80cf00bc3ee87c7016a004403880b900ea01dc276821104320fdc3e1837306b637ba017c19100e601c401f807500ee019c12e8553005e14c413293c112b21eec81f88590d820c5c45c85450b864814499426584ba0f9c12e806705521ed43c882650f390aa603a8015211e41640178531007e154c15488b31142226c46e8832855301d400a908f20b200bc298803f0aa600f41548823122a24b44298195035e0a9c7c042a9843e1b32132c21d0d990976033819104ba09949e08959123616e424b86f9043e22e449982a911fe105c46287ba855306449e0854508ca25642dc819112b200fca44889110b214a420d90ca84cb0974033819104ca0aa440488290a5e0fac9ce42a984ca0644039807100ea01dc24582a9207e197433b42a98322125c297939d05520fae2c790e484cb099410e83eb091724448558cc10ef50fae0c8807300e201d403b825f0ba2048c1f5849721561aec4f38639120a40fc80090fa87d700f401f889b0a5e1be424588a10952448a132c8091046206c40184970df216e410f87fb101a105c1bc85cd20bd0976033847304ba0fac9e088230dc61fec41c82650fdd1b8e9e088230f22065440d865d1006087c29184792099197681c865c87d7019c0c8895912a6148c9ee87ba84bb019c10e85bd08e60fac3c2894d0a4642aca5c87b10d721adc82b8837032a225c3408699225611ec119940103fa51ec16f813704ba0036006856687d708d40c88015002e01dc12f85d10dc62564154852313ce52e449984130a9a0fac1eb88a68dc71b8ca1687b48dc7087429186e3032a11e485546e38ba2097c03a8015046a423c10e85bd215e42ac3d486b726ba1c64a0a40678f1a06443f593c100ce1f9438887e10f7e14ac45685d10fca00ec01f90ab0442048c35b905d0f9a1b8c20984630f120ec2033c1910fd64f0403a8015211e01c400892fb20b202e403348dd8a8a0c5a462c19128a62562456c58f0322) (ReplayFast.packedGroup 6 0xcbc20584450586174c02a84a909b61d2439486f707ce428c4524055865e17043ab862503ea102c1cc84450ba6463c22282c30a82174c232805500b2015c3b8876f1baa1da48838495099a1b2c36f83bf023a1e3c05a943706c60d52205c3df0c4a233c97c90950ff90cbe0fa894b0816235c25589510ba60cbc479888307ae22ac1bc841720a90cbe25589512402212c441894b0a52174c232832e8957252c23280b72872220c40c8747035e147433088f322ca4804425440b873207d4441890f081622ac4a584ab12a21a7437586e50ed21beca4f938511e6113c0d7949910311a761bb85b7006e00cc1ca44ab921e102c4558377129616dc01b803309561a6e3728394895740d49b9440b9106102c42584030daa23cc25486e2881717644a584650a520cbe19793d70d9d0cbe17c8529006200dc197840b065a23cc209835908be113c4a8942f0ee21be21ccc1f508ca12ac292839912961f9438a88830a864f521ccc39909550cbe018803705f6106419743998d3616d429287e50e3a1bb438f869d07ce0e643ec87ca8733106c1cc469b806a0f9c458916f0b761c74376803700660f7c1ca837711b512ae0fa87af0d36214436b88f90f0212ac4ab85d3086e463c3b8888911f20bfca3b87b28957114444488db0bb21b8c24c84ab035e24ec9e088208f031b5c47c84650f02255c97d88891276146c33047818f020f7c46d47818dae23e41bd843b1022319416188888daf1e044ab920111b61e1c40887710ed21b5c44494690e9224ec254879c8daf1dbc3748037006610a436b88b106ea16ec1ca4781806a2844227915f07064bec14288b1127620842dd92668d3707d401b80330a4616d43f287150e3a40d437687c10d360e5c1ef839506ea0ddc45f86d7089e10dc8a288e08d370f9c29187e508661c7c34184730d3622941c7879a8d371e0434d8369015a1e4c1f783ed09ce15e21cbc417072d1f0629187e50e3e1a742da87d90f811ebe4a585230fca1c7c34187c70f5d1f6601a803327cd1f1e018803503f907d60fa892a8f4f00d401b85bd08f50e5e1bc83968f070dec2ea905483eb21dc0fa891f0a3a1e9c1c7867b096312c49e144d9889e10a2205c031006e4d2a0fac7c710ee13643c189250c4624c42a7840b27ee07d4103867b0a9602d42588202881750e44648877088e4f04405811d0826210420c841b11d6227c1c1844f081651ac85a8727288507d6018803527ee081c0fa87a68f071f1c3c18031006a07f43d347838cfe19ec38790350fca1e0c48147c78a561e9a26cc877006e1f643b187610eb6225c37486fb206a1f944818783124a188c49893c12872202c464941b0972047422388eb113e0e0c211844f09b2102a3c1c8770f061f1c49892f920ca202a3ecc60f0b721f623f2c035006e16d423d438f806200d4a0540ed81da0e3c08441a3819a07240c981a28fc31764161854308720bfc1bd8eb306a1041e813831f1ae9004600881068fbb0044892411b8022046a3edc01126651f4e00894c08fa3004482847cd802251323e3c011220115e600885788c63004431847c380224c323dfc01127951eee00893108f6b004483747b180224c3a3d6c01122411ea6008911e8f470044910479f8022418a3cec011241d09c600882708f270044620474d80221d323c8c011222d00b6008802c810b0044042478d8022419a38cc5490e310c663c683191fda0c7c7f04319864a0c623c6cd651ac60c746b04789863e34fa3aec1af0eb91e160e481d51f7d1dee04e830e8ef3168ca048000897716d425d475da93e430c9b9475588c616f410e87448e7f004417890b88e6f150c98f455f8092157a046c0cb01191cce9bc93668e3704e40c047198baa2d42388c5b7152117a62db945a8553012415440b78bd202da383c3590e0d0a6e285829a8d7b152435e46f98a8e526a25cc5b109711b8e2a190fe8da310f446346cd8bd2530a363c45326311ac622391908d3714c465f41bb8b6606ea33bc5bd0e3519ce2de92488cbb1824983465b86de4722322c037250118f651380008abf034c32244f384b2094407d9316899305ac6d344978722039c09791ce891b35547ba831f1ed9122e1918d1e87ef34e41918edc87d70144026838525c50d9677383491dd90d3e3ac91f90e650b8e1e586ee858b02d429f83550aba3ef2155c4d71f4d0aa616d806684bb0b7401b80d3027218fa118c3ab266108be03e807b09e1084624a873706a107de127917504a506462d685b90eb902a606592a280ef0b74170902080eb00cc0188d2680e707fc7e4400d96aa491c10f8b55032a16f429388bb16d201cc03a9161015208c4119807703b204dc14086b9112e1a04821947b03fa0b7c00640a98a4e22ec03a91610952065434d88970d02410c0fb81fd040e15641928b63238e2b0203bc5271176087c0ca85bd116e08c411981d9026e03a408486590cb61ac403b86b9112e1a04821947b257501de2f990ab04cd01d610f81950b7a149c3b187610eb6225c340869920ae410c0fb947b046208cc14082df03aa04dc516407396aa2d9ca3391b10a9a2da425481950b7a01cc0ca85270d361a6444b86810ec2410c0fb81fd22c2081c1929361158101ce2fb823080e3087412f884c80cf00d48c4403f9b8a3cf40ff8f4680730044042911f03d61812017c52f09b6)) (q (ReplayFast.packedGroup 6 0x9a2429cd811c6605bc71340c7818e3732428c4f124260212410c2371041212e6dc884782de3a0a421c0431b45210606380cd1a2d20f67828e9d02ea374a41cc17302de3bca41bc17302de38c2419c16f1a8120be0b78e2c905b05bc76c4829826a2f92413c55d1af1208e2ae8e74904304dc8ef810e9037170482948198a02143c19d4813808e010c6e0481190223f540e78f9a902307440ea8f8e901b203440881d703923f0a408c80d1f6a07347eb480d839607640ea8fba901735240e58d4c84bb010c69b8ecf1db23b4c04481d9254a2c1412e480982725392403c1d12569090e10f824327ca19da401c2fb21011ffe73e8ef902de36ca1afc35f02d605a46cf442187ea10840b4816d1b510fd63ff842107e91ffe6d68e7702f63c0a3fec34906c1041e1ac87fd020e40723fec323063a35ca1d0c5a907420a623f5c1af0fd51fee0d7811d1d5d1fe62a191f28feb0dec87a941a8fe7415c81b47ef86de0dc43a6878d042a0a421fcc37b087a0fe2286c4172702426c8c1441f8a2a1434227841e8fd702d42a58aee8fbb012c3ee410b826e08ac08547e9825e49d23cfc3e10f3d10860b584208fcb01fc9ff47d988d6123c98e8027030e46923ead09927851f3e6d78ef502de39e23e5c96b296226da3e3c3770bba453a3a2c2c30e8a1bc485147c588761d62373c0230dcd1f0608b913102d205bc6dd47b99ed60c946a947b3826e04e471447af9ae20c7c805479b9e3a38f41158f0a8f2f08844e54485890a069a3c7cd2f1ae208ac6ad46e78042089a0f0c04f03c2021205dc21d01751b5e36b9323056a1b9a3c0c18703491dfe2dd85bf14551d4e03e808304311d2e3a5855d0ab23c9a3a5cf110aae3c5238fc5591fdd0036506800d13251bae01b803500623562373c187091d1b967a98f310456391a36bc0290056089a34ece8702de36f223ace6504563fe211dc47505be466201ec9b3007a26d431189b10a92257c82289630eea52dc11d430b86160c3401644539ee61bfa11dc3df132d00f634e8453007a08ec4d6403d807a25a434e85db035e1b5c4cb89810932114a36bc4510d391b460d7854504421ad482646cf817e02f4011807b211d114e22789a2807b0a1488589ad278226bc22989b109d212cc4c0803d216a1df480c855d1fb9114e2f582850c3a141c34e860704de114c0d48251049e165c94144538bd60a1430e89810a6e442c4d6869d016a0814344868721764314a4f899708a60f644d18ff313191a7634e949912d11a7687d89ad0a8a06bc34e89b10bbe186c4c0850b016a08841028aef0d0e265c82390a9209a051c9d989a28d3b43ec4d6869d217a26ba34ec22121f626b40d7854523fa265c57780b5130108ee2a8869d0476265a34ec981016a152c17f84410d3a1c0437f8dd5220e0d5c16189ad28fe1b444b446cb83aa300a34ec37b13020bfc22094928d370a9c849916e8923087c2484697899e4f3232dd29f081e03d408a45ab8aba03541b1453988ca0b0c3a944e188d617042d444cd8bc21344205c5c10c090eee1dd87a48123024405741b7836e135c9d743998f2215d21cbc52f0ae90e562fe862c866b00c401a80370066395c69483351ca50e3e6ba8d5d092635ea197c4db0add07e606f837282a30b0c81940578e96446a02ac1f507320cbc02a89130b8222242a183e707be22c446d83770bb20b0c2238751214612a437a87570ed228d44104055865e0e6402a81f903ea054402b8919071e0f7c470438f8b821d5c41383950bb611941c783e7116d0e3e1bb838e872b08743f4438f8b6e00dc01987130d35015e0fa80370002181c2ef83e700ae17043ab860507da0f7c2d582d1065a102c019838f10be1fe416181af1cb50e3e2ec8465006e000401985b706ee0e5437586e50ed21c4c10d85a9071e1fcc10e87c4871f00c401b803305861d247338d2d2236155c1998e6c80af0f9c1cb88711132230c2db85d90586111c02b415183f207d42548151123221c41cb88c30dc60e3c47288990957113ca2a84958a1650fa1cbc0b70faa00ec403438f8b6e21c43a487230d2e1f643ea4151895207d429c838f111e0f9c45b83df11c20b0c1bb8150871f138428e81f50a720f7c1688495089e12ac43583e710be16dc1cb86eb0d020e3c3cb44ab889e10dc25483e708ca12ac16186e30ea20ddc44a44ab8cc222fa24ac5df0c0e17048af828507ce00dc000803500660cb42058495058639542428e66892b1fcc01d87c488171ff401d87ce865b421499841f983ea11940fc85df065a12a420584e109b621f405a83df10fa07d401882d1119e0b0c22386e311de113c6bb91b31c31102e43889092872439446186e311c90cb62ef81f507ce0cb44848899287243949e088c311ca201c2ec85e8865b0f9c2ef81f50b821d5c30283ef07da0f7c37782750b560b4419685530a5e153c32d856e865b21f40598eb1119d07e60188035006e24643c5894309b612543dc888f10ae14ac17c93d70cf61b3c0fc931306590156197805508160f7c2248864881707d41cc832f00aa21c42a085d30efe102c41684950c4a21f224ac5c109b6471c77483ef0f21102e01880350a521e5c30a87710d0207f202ac32f073207d402a844b08160b0c1ef88c288170f9c44c85b70ba6015e01b803307be230c1bb90a30dce0e5202ac62503ea) (ReplayFast.packedGroup 6 0x156449e4047808e03cc09d828b02860f9c08a802117ee0d7a079c45b008e04ec30383e712fa050c08a802101ea03cc405884b0ab202e403d898123ca241443c497d8276050c08a8021017e25f24afc55d063125664af895892a715747a648b1a27622c40b581691b41254643c8603034e1574132484b92a2254c425404788ae011c1e8c16723524d24010932d05160d7a023c3ef08ae116c2ef860702ce46cc4cb92710dde0f4401480f909c24a5402387ff23ce305463f816b18d51ffe43c874b02d625aa023c45b0c0e268c30c824b0aba26b402385550ffe04d44d791e7068200040e28898935f1d2c0b58890935b21e48f3855d18e9268e30393030a0e479c43c874b12d305ac4b4499782ce26368d9894d92fa25324afc55d12bd2416482874a93031554236846b298e1c1a4a6c945129a212a4bec55d0f9d25ae6f785591c3d25364a9894c92d315746f543a185761b5c1d0495f8aae3fd24accfed0ab240b2472cfaf11ca39ca14ec1e70539254e0b581690aba36924a8c55d12891f3e3e7894d929a05ac0b48d9a929b370c0ba8e8c9297036401c49459d2e37340ba8efe920b05a477748f386f6443a264c9050f8213248984227810a4a2c276801d044e1382039c0731fb11c1e91587070ab2332243ccf7710f10e8e79481691de10e6e47983a507360e8c40c85a891e71de4479493d9e4605a476c49139072244c6d5493b9e4a05c47404933811e02ba498d4d1124124b682590e103b60a6a495c0451dc9249e85382b321e1249625392fd031641da193c3271bdd2486280850f066d247e280850f067d246e74e8f7d02ee3c1248cd1b306bd12de16c84b7257205bc705465f808a197a48ac2ed052d244e0b88e249213020c484491180de01ac1f8490f80fa01e41f8490b85ea13c4484c07f07e124163e08e8491574c2446148a1915605c40b48f129137226c4508f8703a63f5a481c14504f123e609f88f891ff3bd477d8ef71dfa0754322407380e6381247cc607024a1bbc2f591e290ff12f42598adc825f21fc09748f585ce0b42479d1cb067123c6231846517651e06945928702a911d623a8f9e873b1e0494484e0856f0e7445982b691df16f466c847691d70b7c16d901a91cf17ac12840a7864a029a472c22b2011235e46b8e4c84cb390c1328f4691c339747e9822b1f19237628e852112f9236ea2e93411761235e7ac822b1e6d011e02480470086379a45dc023117513162628eee91a30bd487748c9806600dc0188d2a910b221446448cf82de380a421c13102723b3232fc049108512de16c82dd1db504be0978e2902663912087c4b7096a197c0878ec70caa232a2adc55b116d226e450889a8ab704c409c8eb70ab63b32004c3250011232e8de92ed1d45221606888849193221406a80cd1aa50c3e461830e918f195404691bd1a8523160198035006234a2461c02526a5196632c816902da3bca32cce8902e23caa195c32b29b600f2262c6670caa19a401991bd251a3b8a03bc2d900ed12d625f84c5096a2eba31fc65903a207647d9410f8c7e197c08747798b261de245fc1f11177009c0aa48b991660b3245bc13102723b1a0fbc5eb03ed22ce2378ce881d304bc0744821808a2082458cdb502de39fa456ce870acf05cc6c940e98ace197c0748e7685c3034c1708c02913300dc069889890fb034443e40c7818e21f2455ce7902da3afa453c16902e23c8243fc13510fd22960e781d51e5d031e06a80c6913f07ac4284009800a227c00448a183ae073c0ea889d1f3901960cf802b0595002601b8c1b0c9a0c94942800900c9227e32691b89137227444d47818f02069423885a8913b071490d880c913707440ec8f9091330b74601485383a208ac42c47e98dce0552073c0e7064a1fa2410c0470086366232ccf9b03a6403a263c045098d064e02781dd0109019e8c58d4680a7014c170882104563b340b78dfc80a7064c029885300ce3b340e98e9e80cf46f432c816f1bfa019c6ec485383a20764410cea902de378a0c9c0330cbe20841158ec91b3a34d496180430325208632f80331a66365c75283230086023431f481386f64d92405cf4b1e2205a475d47ff9c8638d40b58d868d8b1ffc42940758cbe01d4263c0431b29043e0218da480eb00cc92c4007819201d440980071c5239347228e491c8204cc11b82dd039649b2003c12f021e196426380071e863a5c7ac81cb1041131e7498f551e82039c11b81cb23c1001e362864f05ba4ae4003880a825f04dc09a812f1d1d09760b7825d1d8512de26384c1096e2eba003c31f000e4a923ffc7ff02d605a46bf47ff9c5205d46c1435f86be1ffa44ac5571d8122466f785571be5223e6b485571ac5221644280cb01a6358a442cd4b019e3d2a436c86d1b86030c6a540c9911e03244484883910a220a064c0cf0192345a448cd5301863732447c0cb01a60314691488b8842214a444c16f1daa34dc9618ed2910b05bc0b88df09107366c0b98ebe90ff04e40988e2a90fb467c8ce8dee90f33d2c2ab8f5090ef397c2ab8e5c905f20bc6c542a99b2e36ac1548da290e7370c746817b1e9d21c60b78eb890db032c0628d1a90d7177498a486790ce253c313895c90cf15549bc862912a921962818513067921867268e2f02de363a42fce4d1c7605ac6c747b382661eca42cc13723aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1c8af90070c2243ec2ef88f521aa13fc1f39277050a0a2445593591bf604bc464865f0be6181c2aa83ed08be0dcc03d80c101ce0604334866d0d5a1cec315860b110607542ac8c0304d2099c0ee85ff09da1b5c270837503d2106c10680bb131d07a610680bb12ed077641c8e1b05ae384a073cd311ca2039c6e4832507222acc2238aa481cf3dbc7b880e71d3506f64418872821f001c8af828b000e043c2ff816708ba06f4054872d0ffd06f63a5887902da3fda087c00722be0a2c0b3845d000e43ec1f783ed07ce435428384ff22be177c3038555050a0a2409386050742043c05e894c83430fd42ad85570cb1043e07194d3017e008c98e40f591424d12029c2d71011011e191831d1aa1001e0238157008e056c0239007000e097402385550866014c22d889f0bce15442368607067203d485381a081eb0ce42998481272a4d42029c0070866116c0238007037a181c19c829f0002113c029861711864ce41d4839b23820772029c0070672429c22782ed23a2011c12e927f0c3a17ac0298145072a0e3448181e901e9014e023927f04ba001c18881bd0672429c227812f068220bc02988c32671014e1a0839f071600cc9d080c9071a060441490290cce014c08788c6837b001c188825d0daa116c22b833905da0fc40968145037a0a2c15443af9a7a05bc69142a9819221e441381810cce2c1495f895f12d506f62aa87e50521068617a92ea80ef208c75d4007808e113c45d88c3252a155412e845b24fe401c064865f000e242448793591192068430b861905120a14145812f243206f4485880d10f2300c03b896b11d605bc77741a18aaa0ebc10c839f0715001e22b877907ca0fa41c68047089e22ec46192950aaa097422d927f0c0e032432f82a925d60ebc2e286170c320a24142828b26a20684097921924de11f446284f1038a001c0c08c030cce19ac32a84b706bb21848de88cb1d8d001e42380068553032445d80f505160a3c97a812f06820604333866b160a19544178889237a0aa207ac0c910f2209c0718781038a03d409a927d0302199c32a808d237a0d7426243afa2160bd4390884a873f15742ac901887170d04438889084bb011c0ad825c8573138499c425d808e097430083e70512113c2ef86072606141c8e081410b5209bc3f4425d87da0f9c22b845b089e177c023927f0c0e155415c84ff0aa218648e8900711864d64148825d0bfe1f64806425d819217cc097881b20520d04417818104ba19a46fa86ad100e376a1a0cf690aae3d8a15cc2b90b82164c1f3845708b6113c02386070aaa230c99c83390ef614d497088bf0a2d0ae62ef8605008e49fc09783ef07da0f9c22b845b089e181c2aa88c3252a068446282b908d60004a689245001653549328ca50682435c0e282cb10ee31fc61189510722001a165c0011806226416b8cfa85734c0c02385df0c0a0f9c2278607238205048f281dd850a1fa20d0c1e70f0253549a8847f03420d020a0c4050715011e2aa804708b6115c0ee81430276225430b814105720bd444f83f1124e0ce48d9839f12990ae609d81430aaa0ae4484890f07e20bb419c91b30432253215cc13b028615541f283ab067246cc056855b129a22c441e80d30326086401b82dd104207140f488431805050630383e707da24c40a091b3123224c448282b882830b2c47a83e70c0e24c409d8919129a156c32f83e70c0e24c41f68555120a0ae40568141043218140e283af116220f44218898907b155c41e42cb87ce181c49883ed028624649d0926b059524662ff832c9087210c2ab88b685730ce415c8029266105061f392b7028124162e090850282181244ac1dd0276050c22b845b008e225447391b3067218b61d5862c91cf04ec1af489f85ea242c27881e72581225622b845b260624648e841dd88b624148d981dd050a1bbc4a2484784ca157446b41dd920a011c056845712a646cc22d8847051e0772423d10b0aaa0a448e68707112a211c1d488f906bd22560a2890907e209e417685eb113d077644a835f03ba49c437780f911cd25a60109270912b22541af495f8aba224244ad271027e1bbc94585eb05da22524a9c905008e0fb41f780ad12a6013493886ef0f1a03e41428291032646aa4a9c9052366116c4a2439d873a4af24a2c35f05162532482c45702cd227e99e82890c39225699e861c89eb16dc27a488f85fe48322d7c5af26fd21f6a5d8bfc908303444204847a67a0ee430e480b8756058419c46e789fe50c2063c87d018d156e4a2855b02d6211a2adcdb902d236921e8c26f050a07da1cfc0dd113d098e1bd93628073037401c40a990f21d2c0b480a901e7157444a40a990f2202c2ac8904808f0f4409d804705161df41af404787a2050c2aa804708b6181c22b813b01520bd41f8884b04c60eb41cf8617050a16a437380bf129902a609d814301e60fc417680a881e704ec1d580a982c221e43a5888501522c14333818101e60a242ad40a9904e022c4ac928501520c644af85592049214603d80bc904f223c2ac88269047156477743d188ae0f44023845b1046243c484855502ce46cc7e682f510a204fc4a6487792a63dd2411c45b104503ce07988789047011c2aa83e502ce46cc4cb86ef050a208c425d10b220a0a42411c74b10f225a43ff40f590ee156441140f3a142) (ReplayFast.packedGroup 6 0x962436c2c30421214e2ee822119d513b62769044908f211c9b9484b826a074a423d04904fd210e282850b0add21062ca859d0c09208e4118f66907b05dc77c481980020a7c40c41419eb6393c1158f3881ff03fc0a0409b813622fa41cc4df09ba02123c2c1cf03aa1e140ed8f9884e3013409e827102510e562ce85a707290bbe17781e0906752fc7904823904615964538e7c82ef05dc74840918aca0242411c1691dad206e41b8d90901b355c4198d248b43381c76b816f1ecd16662cc85a104a502462b58090871f3784753816f1e7507d62dc85b7141900c6018838f03e9201e06f89328fff16dc2da85b914051fa6567811d14a5138e29584e28fb732845e8436d84da09ac042436795ea4ac4528423b86da0d9c04241d383a608ea048c0df0121126627284988fb34ac4a7547bfa562291a0fbc285221607dca65824e8f7317b4a4847ab9b6607fc786474b8a9a1a74a37472180020c9418e8be88e3f410ca098232821b04349d387308de70b6c16f901c8dcf39ec6d8816f1ded1b5e36b8f648c8b22c447f86451b9605d474a46d79daa05a478f46d185b20b7480e40cb81963d340668d54819703440658d648c7f227431f469d85ea19b617885768cb3000416f82d71a0118ae2d985b114151866710816b1e51159e282850b0ae912ee25d8523279e1d8a29ac221043e274a289c5230e2113ce05a86d089db41248c744e38a4600f2262c5470a5a41148bc89630b023ab225ac19520ae44aa24cc4db25d21f6a246c48d0679125e025894a85271284149448d860a35b21cececb073a3bc40b78e2088ff05e46e3447da00639b41158fa8881736540ff8e8a87eb054c6e58e9502ea3bf20a9c1531b6e05bc740415382d605a46d140f388160fd434e81710acd01de07980768157054c3df401581560052210c5a709e5047e16c811e8817051c2104405888245aa1d3c5d9093105f6220817c874b07940cf43a38a96458a108c5430421004e0678012823f033c08f43a19ef605cc711439fa94234da1cec17102e6369a1cdc16d02e636ea1cac1b304a9010e02480431c2d0e2e459839c86830124495433b8a06144c19f433383ce0632198c58f27590c2e44e889a84d3353c0f98f3084bb170c302422f9b0e37a41158dd684333fdc38f902e83d717148f841dd914a3cb40e88f4680eb21fc03a41a1a64e068421f843b1615068658a844516e1011e023848c82bb35ac19183251ff5011e02387b882b304d4731410f86164a7a07cc033226502ee05d83a302da05c474240bb9e023a640bb8f7881534bbc22f407594522b82003c00700ea050c87d855501f202a405d810f25e650640ac813b0efa0682087c07502c201d41d383ab0aaa001c054825d0dce0a2c31040a981f201d40a1810f25e6155400390fb121650640ac813b0151043e07c800721f601d42aa815d027646cc1ca810e82bb01d41d383ab01f2001c87d855502760574087c00700ea04ec1d380f921f615540ee80db021e0ae20eec00700ea0e9c22f415d913e0ce41b58340821f0bd4117833a81b70bc406d40f981f201d40b1800721aa141c03a86070bbe0f9c48c800700ea04ec22f90b5057101d603a8007071502ee17a872080eb155403a810f08ba001c05d877d01ba05740d081eb0431043e00390fb03ba0c4403a80bb11ea1df4087833302b61324445842107ea22c449d84971159077605d80070aaa09a422f40f9800e0a2c8af40bb80ea02ec22e91b302ba253205dc10f05e2001c03a80f9017643ec2aa91b3072a0dca07cc075000e43ec2aa915f236623d407c82f101be0dcc22e8311066606f40ad83f5051203446fd81d50992222c21083f5116204d449d83910c8903e60038075236625340ae845e8177037c22f4075800e181c05d833100ea04fc377932d0bd603e430d850711f20e6c1f882ed03b90e6e28391cb074a1b9a03ac3310866001c2aa80bb21f60cc444f80751212243c1cd8219057101d60038075073742d422f40758662155405d800721f6227c36a8429071a0e6c22f83e507d20dac0c9882102ce0a2c147878111764bd40e288c5055237ec25a85f700ea0e7c41780c50196214c68c439f9bf63944372885880eb04bc6018e510dca01d21cdc3310aaa02ec00390fb072b227c15c4331800e0cc41c5d4990ddd0cc605d855506620e2c2188909121e08621c5c555066209a40874331800e43ec05d85550662243c4858341817a0ae2198c0bb000e43ec2aa833105ea08bc218833b86e6117a198c431000e059c80382b9837a1564154c91326a909a6178933e84bb117c1f2933e844f196448d41e99fca1574812410f800e117a05dc00722be0a2c05d40fb964e0bfc5ce40bb817603ec803843302cd03ee00390fb07ce02ec2aa90d503ba457c07d8289050a0bb428584ff0a7e177c303810f0662059c1f7836b028e22ac9c781e90b82122425484e30f6a089c1ba81bd04ba20043fb86f3101d097685486b90ed2083489787aa83d34ce48e1840a83bb142c27f86e708ba0cea092c84110d903ee2ef8607027e049401480fb01f20ae2087c0070176435421991d08177001c8af828b021e057c05d40e7884e1e0205dc00722be043c93b9007028e17cc3088289025e23746fd80bb1d963af442081d5030219a433686ad0e7609a4133862b043a16e49f640bb821e)) (q (ReplayFast.packedGroup 6 0x70c0038aab039a2b5457387e1159101760d185070a0215bc0e5801300020a7c490800b0236027c683831d00ba03340e18451000d0736005800108d611b418e811f15be2b9c36f8c890d86475c680411b8026046a0e5c01303463444681800b0b36141c280856f01ca155c0e187470c3a17dc1448ce08347002c283846b0a0211b4a7182d4823f0c741b1409f801611ac236889f013e18f420d841715a10406005873281cb002c236846b09d2004c06a8d1081c3038417887a8814f002c235846d01aa321a009c45d02ca029c00940d5a6f2227a066d37911b9029e28385010016538c2b788190b361d7c0e1800108d610c4053401382ca166c283875f0a024764005846d08d613a438380cd0616002c0e1937908da11ac274881900020a7c5dc8945113e24fc63182a70542321c6838bef0272004a066c00b08da11ac274870703864de41448bb9113e27041218a36814f4de45dc8733054e237204fc00b08d611b45a6800b08d611b45a7405b999a32c40ff8c16807300e40ec81cd194500e667281cb1971002e000829f01aa016c053805b02ae050c2cd859300160fb424b85110072143c04f80110b5d016e00580d50b36164c3bc80cd1262016c5f140cd8b36164c06680e5224e1812072c0cd0aaa002c01c80d507de166c2c983ed092e11b423783df05a60a8c9308001006e180c02d811f019210440c082cb0cce19ac0318b050dc2212c390836317d24afc60a40cd80160a3c932403987da0fbc2cd8593007200649a440a782c2247a005c0d508da11bc1ef82d3000200dc14f859b08d6164c1f3800b01ca196430282c702c253849258815019a49541958c03026231545ec8c59188630f40538c3e81cb0f9c005815708da11bc1ef82d3000200dc301924313760584066881513624914a6c8ccf01ca31d463e8c5b17b6536c63982d7034503969228001006e300c16b8c4f02d231a202ecabb21fa2bc2005c3e701aa11bc1ef850f08d61404320845b01ca002c1b5938f02b6166c2c9860507da09c42d185a502020174079400b88da11bc1ef82d301ca166c2c98605058e0fbc32083ed0a02141c2b8924b08b617cc0008037053e11ac3ab827505121f7464786ef03f206f400582a9065615640e98135105d0396283864108b6435406a83ed07be180c921884b01ca139c3a6925f090d039692189bb08da11bc1698001053e11c491694d52992132c1b994ad005a46fc072887d0006104400080371806060416b8667185e19541c892908c83166c28385930c82181442482892605212606a83e70a0e14042ba8001053e248432087071092046c22f83df08a92126000846b11522124153890c8c83035422f85070a0215d4236846f07be0b4c2f98603248648b4a6a89bb023611543089303000e0a1437780bd0c81212e2308c8119c230cc64d8159000603ac0c040d582c61174425859b0b2603543024411826a04e461540d58822057c06a44118a0e11ac280846d24c2079c2ba94c681ab0354425926505ea166c2c983ef092e1e4402685ae81ab212c28385010aea26ec06a884b194a166c283850f0b4611b423783df08ae1d7c16984110386132c4e98001006e320c6718c35026e0b2a425c15f08ba180c28385010ade492c2f9859b0a1e168c236846f07be115c3af82d30822070c163884b13a723e431288e89097000401b8c831a0a344c61a8c9d0006155c42542a38546132a066c00318ea03345ed40d5800631fc06a8c74823f000414f8c7f17b6011c63e811f17f926ee4dd8c8b039e323239dcb4915fe2d6c3718b3c8c8326c4922800b000200dc39d864105ae3044627816f18f91cee39d862e9377322c65e49b5892623324d9c06f00da52a24d8c9b118ee04cc61d49b1826204e462349af8a9e25f24d6d1ff12f90e5e2a78396934714bc29891c5246a15da4cbc1d9039607447c246e78c1241ea12cc6e704b237140ba8e8e84b305ac0b48d9c84a70964129498f9ea608dc79f4981899222c418e855a905b38244168f6884f30204041827892fb15dc8ed857486cf0d9c57c49778aea257e2bb854d09dd254e0f393cd034925462f88254929741fc166494595e24de4579487d90fa31d249dc6290c4e1f6a1e9c74729da4de426143cf84563cd2174c3d3079e0ba21d8c3810761056649d813902b124ee7ad81371c9d24ae41c86d4924f073c0ea81c91efd24164828a1e923700cc01a8e3e86970d2c1a38dec9173079c0cf44c389862d82033c0671a4d0ba617488b8923312a43a48a2e831717ac127825303165292489c5bf06ee533a167c5d9059d242e502812313ad2416500812313a5114e2298ff091d712a4475432f8a5e0cba47fc21f165523e647c843f08762c2247ccb13088a2dba47ac4650a8a4fca475c6d5113d2376578862715e9236e17f88db0b06161c81e942291b70bfc7f590550e02160486c48cb835e3f12463c5ad147a16e45e848bf9752048c54248ad968e4ac453141fb8a4208340fd48a7962a048c52b48a5955a4ac452048a18baa10ec762489f91b64d0a09ec13d024d22764ee92b11475226e5b292b114d5226610f85bf234122565998b0102462982448d37d0d71222e0dc829a91132cb43138b3091072cbc3148b3290ff2e943148ba88977118c25d48778b8a4f32439c2ff2162506a438c76f0eda4ec47b94259a65e) (ReplayFast.packedGroup 6 0xf7c320847f0a3a109c21984572932104c280814f0a3a52e49a389ee88ff2d8c579847f174919063128641168a046c59c464191f219045b78ac9029e14a417d93e10b024bfa320c5d5231e1db48629047208a410450e463d887a111c58945af884e14441f383df08ae16bc315d0fb000e02cc30e862b15fa13cc5ab462ba29617a230ecb6f162605dc5cc461b8c361874107843d167d18762db8221280a514c4d0461b94da294c53c85b7298916be1ef86ef08ae0a1c0af80928adf057c07945118a22134c22e83ed07de15e2128c59704a11586161803681df4b5c2b080ee8a23115c1f783ed07ce0f7c22e87910af212a4a2784130866109c288456188864b5a288c7ff09c6183c3ad905725f6144427187ff0ade4b5c2b0860f0ec61da42d78cad2972286a2d7caa915a61d24561456f8ffe138c307875b20ae15bc288d0370a2115be2b785a9888603ba2b7c7ff09c6183c3ad9057206e15ba2d2c5650b4915860fc85608b4b168c31185008b4752e450f456f89c616dc2b790e728a652e43ad858528b2288a2cdca8302462e9a2c9c1a920b22e722aec55d150115ce294852315a115be4ba8cad00791596295852912e9138621d87c50baa50a202bc05709c11586364871115611576a2889a68a2f18a45a34511a9722802287c0b52132375440e855d25a9141e17c942a8a0352e451144e98ba245f2265d4250e8d130e2db821f0c1e4f143ad44b78c1e1d6c82b90d0892f2d8c23fc14f038e28e20d0caf903422bca238d18f06f61db4862908683b317740ec446f958211b65068b3f0b72531204cc09904e111ae292852d0079033e067874688c3272c09189ea884340f48c7441194ba06bc59243c388962ab2077c44b01dd0d8e9bc887e80030004373432d8002158209ec0010279024600080908657000494c41278002049a18fc00106590c3e00087d0861700049b542e780024d4216ac00125c10b3600091c08597000495b42c78002485215bc00123d90a8e00091e485430004842428d80020f0a138c0010a2d090e00085a883ff10fc29488da83f314ac294897e83b311948b3916883a70b0c20240eb81d61d1a0e6c123152d072e2f385511249070e2618746837f23a408041a3974a10f45c441a18c522bda0bbc2210fd505b66fa8de5046e367a08dc14f0e31042e297857282032e3c21e8baa81df112458140eb974a4ac453f40e5823a1ac474140e18c5218945d440d590363942067c7d914cd02ae22490da8127208c04985651079029e05380ab08fe3be2055c16d02e636ca053c8331ecd002e16e800a813f254c0cf409d8b4e02aa024c42f0091024e0b6817680eb1674210405f8b5a18aa02ec063096d016e17682b680a7175487140498a661f3201cc09d061d00de21c87f4802f111c3e3401383a2042a008c5bb0d35002e18f80cf254a2d041b140038c462afa000c00b0b36141c2d1846d0006004422d8bcd0c3624440e1803900020da406a40018006004422d8039006e141c2cd861b0386143c2d18bcd002610240058001002e0c94024809f17d901260018069003202ba01cc0510096168c2cd8bcd001626cc0268c59183a340488c8d12806f168c2cd8bcd001626cc028804f009a004c2368d11196233f407789b48023002c00189b30a0e14042b78010802f002c235846d109e2114256883e8023000c0098001053e2484026804b0396004403a831d181e31fa008c04b00a2004c000829f1242002c4d98d07183a0c7436e88308007004c005859b0a0e143c2d1850108da11c402e845b0812186c0e1804900a6000c64380a706d215c404980e1244e4d6c63b85f7178a2ba420c8b9a8007014c02e80490022024c32c85010a0e15c415180e105e21e440018001006e166c2d2846d08e204b409f8017037e00e460140118026143c280846d08de016c4a5805b0a0e166c22d861b0386002c236801107ae017c06ad37911d5017e283859b0c36070c28785a300261024005828d1a250046283859b0c36070c009800b00020a7c2d181010722017c0a192f307aa52b4008405f801611ac23680d5186d016e283859b08b6186c0e182f10002016c19281f9001611ac23680d517dd016e00580cc80a70124283805d0b36116c30d81c30a1e168c0098409001651cca51807f038a079c04980531906016c1eb809e80b731dc283859b08b6186c0e185a30016000497983d5102a308c914839100be2162029c05d0016447404984cb2946079c28394730b36116c30d81c30a1e168c009840900b60f5c04f8003000233fc64e805319c5027e47486230341016e001800b223a132ca5181e7038a01fca3985a30b36000401b846125e60f5440a84111806060416b8c9519ba03ac61740498a0e01742cd845b0c36070c0098001006e14042368471190203940018555012633f402482d700b634442b880e1244e33846588039027217dc8f4405b8002004c0498cfd05ae01242aa8c81001600dca719473294644746668ce1038a079c09c869320f246cc02d405d88da11bc02e82e7059901760d181cb0026000414f89210a0e140402e8c8718fe0c742b78075801611b4235807515be3224573405d8026117c00181a30396004c000829f1242168c235846f0b2601741c683d7286a046c04f81610e41027e28385010ade000414f925d00262484005846d019a))) (q (q (ReplayFast.packedGroup 6 0xcbca2b8345050a138c33088ed03fe20121a2c46308ca241a18bc5230cc107fe2ed81af0c6e42aa0bec2eb09ca05f418b809987be123402887a5068a0d3423281ff0826117c21b83e7013107fe2a38773080a07fc46047738a8e4dcc3b8876d218a506c9be883a869b2074466878311d90d1602887a5091a0f7c00f804b00de51ac1f38427086e0ad42a98099120e211445180b508360a9c70740998a8e11948a287710ede441c9be8099059e20d218bc17d05d6139402887a5126a150c232848d07be217447182f9051615dc25487490e4642dc3de417d85d613943b9862305160c5c2a6893508ca152c3c5857709520d1411a87ed208a1ae43b4937d0e922174471817d0866503c2268900868b24d4232882b29de44bc391872b0c761ef42a58051009e42dc102834d068a3f2a18bc54b00da01bc3de828b135a4fdc48e885d062e1fb23b9c9550ee60f5c46c93730eda411c82282c88ee722bc40984130866109c42788f7087e0de482a87730ba6207c3ec8928902722bc035801b0032012c026806f08be0fc41d9844d1026105c0aa84c885d70bac036806f10660bac272894f12ba172c22587e789da1f9a175c4e505d625743db80510f4a24bc232848d07be215446f94370ee24dca175c54f065e245c14587e70aee0bac3db44e5911a20f441f88431126153c197887509ca20c4423945707b221a42da915310dd211e43194570d9221ba421c0510f4a21ec00f806f228a1dbc374888d091a0f7c418886907ce218c15a855325ba21d241ec88d110e01b4037883c907f01b40378823110e223441ec623112620ce1459213135d208e21b92fb11260f7c0c1481d91da1064422481b9bca3f141a48fc69033172c276481391ee113446c480b80a201341f58385129e0f5409185f110491ffe028804d07be0e1490083d5109e4ac42f887f08feb14cc9ca47e388360e723d4c7a91fd11f8610d89508fb3014402787a18a9a4bda1fac051009601341fa47998f321ef442387a08fa3112c9bc88888f9b37240b981711b411f1e22594828f8b222459a47a99be20d247f740df81be02ba3bcc5bf27111d7e2278fb88e331524a5b47038ba61b62257c53d05f20d6c1a9439994760b262578a1f0592113ca4c90fb13b628bc2a28221035e27e405a87eb040a2854343940327790b2651e937913f212bc50f8719240227ac17c8529147a151c225870305920e64517872188ca40f48a243998a8e17b484b861b0c764b4a164c4af143e1c6490089eb0a5227e451e87030fc61c8451782c907311c8617c844b0d7b119435e91448e3327e451e8a1526e61dc484c87690e3227ac39083691f7a081c9fb85770a9a2462390d37914791c6629493730eda411c9c382f926e61af6a178770895f1c6451e93790d7a27ac2a48721142a1c0c3f190e30ba628bc16484af0733153426b83e107311d7611085d716551c663908a15016e276c85987188d7b27e43908a15287228f420c8529087e053c33086bd0b024152390c721147a15240294721a1661c84306875d0e32276a3aed47f278228bc4fc888f0e8d1c86859861313b651fc9e08a2f13f21d1c17f851d24191c660a790a90d7618e49c08a0907ae285486792108e233dbc708816f1dc11b2e09c80d181a21b2a383cf63119e3b4a080cbab02021d6237ec93d1ed10bce17981e086cb0d946d446e78836461a36ed2fb0a9e116c19746b196d245145ad44998f020d7a246c48d0d620da429883ef07ce1b74a3680ad09311b7627283df08aa5042272c5df196a153c14593f6891b1ac427284db06d214c421983e709191ac61b48843086614c419b83e70d6201b400f801d2672067c01746c391be2574446892f0eba2092358d1c707de0fb43c8469b823a13a2349c3e907ca1e4232cc5dd1025098e21e82628c83053c1bd86339f7a0bfc37e86868c57053c22082ff192116be1ef80068b0f04fc19544b58bb216ba202cacd0393026456781c9000e2b220e4c9e312e62a9c04c8acf080a177c2f585e703922b2a202c52b01322b3c4b690e5086e2b0c0a782ff06ff444c2c3866083932914563825f2961026604c81c90c462b2c1f392f915662b144b989e3043e12d482241c9954e278c52285d7089613b204cc6251591025e04b8099017d05f622082ff0a9602d481b814f11f605f435c86bb2226034484c8dd50cc60dfc1028405103a05fc0e482d9026218ca30dc54d152a517c2b843998f5a0e622d7c46506f60bfc82d87388b4b17640d794b483d7202c0f545a3934a140600389aa87bb0f741f08790832311bc20984330862109c0c885010c46168c221820e8b4715942d1450183f2183c3ad9057206e14022aec09320e6029a236cc57190a05a463640e18156038422b949881c3109c219846f082603bc10785a4815702ac22b846f0862109c9bc84330c5653a4a7680e1273e53d2055c4310aba11bc22b845d084e02ac48484330b5e2d2c23694e88abb11bc21380ab0826115c22e8909086615742d7c54f21f61884145847e8abb186c45f40ab88ae1bbc2378611050e157431180aa8abb11bc487842708ae1bbc20985b70c220a1c049862321ae157422185a088ff1a744d740ab94d202ac59d41a391f2068a237c5110b5e115ca4c83e707be104c21984270c8211fc2378b4a88ff104c28883e70b5e115ca4c8433084e) (ReplayFast.packedGroup 6 0xfae4c583eb168a280482286b921324f0c57d43eb87d60fd45a543eba7820fac53143f596921524500904512c61dd431194b7168e0f7c59b43eb940208d41f58b4b0bae22b41ef947d09d90fae5008b49043e262c29590450d6e41d41fa83eb16890fd6a1c8b37023a43dc27481a9168e41642468b4315f64fbc55a43eb8a2e177c57d904500761ae45a1855121f610dc88a43dd81ce25f21e8c13f061d006600c8692832300640c840ab803202aa1d3c01907b90db600c851081c300640704365803211ba1a6c01912550d1e00c88388477006411d434580320db204ec0190139043e00c810e868700643cf432f80321fba187c0190e7d0bae00c87d283ff00641874049803201220f5c0190af1072600c8630835700643e1419980321eea0c1c0190f69052e00c87b081cf00643d640e580321e8a06fc0190f39021600c879280df00643a6406d80321e42016c019005901ae00c808480a300643c6404d931e3a42020c1711b8d007e2a78270803b2104a7f4019809a00744a0801f111a00640cc9372803b007c44680190baa0074020835906d2141c42a404d809a01ac00c854700820da400f85d5003a0d64028918f016a1dc436c8dd50c460be41aa884f05861e94422406b8f92007400c801f00d31754276404fa08e4112026c04d1102007c00c94af0fbd01363128018803f007c434801f0032237c00e804106b2014405a86250c46235446c83690f4a101446682f90e05007600f801c809709bc12a401f803e01340a580190c220104025804f07ae0f7c22e88b510ce23f44a0836910aa10541ce404f803e052c1eb880b1169007e026814b00320104025862307ae007c1f588af08ba1f8c3ff401f809a052c00c862307ae010402583df08ba22bc47b8417073900760c18019803206aa00dc4270ebd0066020806b00d2006c00c806d00de013c00e836928ae4bec22c878107ce045406f8166803b013c026921300da0f441ef92130036006400e801f0b5e248c46a881702ee2f2a027c0e50a9e4f04a1c804106d2484c1ac81eb009e113c8728427083e265432e85c90ebe15c417b81470952039c43d88cd101e02d42238a9881cf4fc43fb8801088e21b2027d21303fe013c497888d11be039c1d3404fa4260bac42281c90f2a20c4027852b0e6d0bae294841905d60cbc43488f50e02422a197c465083214a42a1887327de2002175c04b009a21ec466880f023a152c05a8bf310e507fe47e88ed10de20ec2b293ef100907ae072854f00820da43038019003a007c2b5828b12de45440f8827081cb01bc020806906e601ac0a580e50d8e10a497941ab8082116c4ae81eb117a0104025804d0356238c1ef845d10ce25241b487e310b907ae0a583d711c606ae449801d0096013403680f3088e056c0ab87ed0f7a067c40680d5071e08ac0f98dfb051e06f20a5c45b0081013e202811d0fe101060278041029625244a0801b0032007400f8bcb0896151c9bc81ab0c2a1db482390450fbd06ae2ea83df11a9052e027886702961894446853b07be237ca5b81998f6e05f63ea877082971fb482286b9112642649e187bc809f010402740e7925e06bc412404f809e484c00d801902fa248c0738451089e23540aa814a82fb001c22886c701cb006c00c804b009a0554079404f803e007400c801b1796013c44386291119013e00d8019003a007c1ef804f000e2f2a027c3df2426013c22780e511aa233446084650cc2147446f40e58032006c027844f02aa10dc072814b85860fd2072c01900360554909804d11da053c17f837b24221bfc38291070cca03940a5404f87be0144025804d02fa111c1b2811d009d039e035806900960134036806f08be039c079404f809e484c00d801900960134036828b07a251ac40b8155129905f600388d4809f484c366804f0332014400d80190096013405a8e011c060d1c0be90128333006c00c804b009a1fdc12b817d889e05541af404f809e013411a817d10f61fec434417d8096013419780b5035604746cf414ba426013403683d1101d01060cc804102fa052c4b7844f03fe07ac41841ff90de32d42f5896f196e484c20c81ff0b5a24a440f81af05d507fe20c896f03fe0bae02784571f9107fe4b78437196a17ac96f921322a606ae40081af1199052e020889303320104311814a83330104446414b9126221c411884281330b0c05a8e00808305f404c832f00a20104025804d0f0e07fc4ae82eb104a1f6449785d303563d840a588df26e60b0c3b88ed120221da409882e10e91052e0cc8051009a17c41ea844d02961f9a175c32f00a2007411a82eb035e1ee4497432f80a2013c025881a85d708d40ff895d00a21b0c3d292b1129d07fe028804f24264b7c9e0892f11be209416188ca813305f40ff82eb065e238c311844b01322362197c04b009a05f438380511ec20cbc1a4816f1da10cbe025804d02fa1c1c028835f003600647008347202611340aa42eb82fa0baa04cc051009601348098455091a0264213885d07ce4e9420d88bc85d70ecc0ff8051009601341af8707028e1e6413f86b9016a302c700834314e507ae96f8433196e01bc909806d21d213bc65a859d00d607ac1f841ff83fe01ac034804b009a01b4037849883ff113c4b7417d80da01bc0be921303fe0a2c4d741ff82fa153c90982eb09ca)) (q (ReplayFast.packedGroup 6 0x190c2b98b7c83d70d9422e841307da0fbc1f3848d234615cc16583eb15b22e5414a84a903d50b2e1ef848d07ce0fbc1f6841308ba0d942b985d50ad60ed42bb84a909a61cec165834f0ac22c7a2b9c4db03d515ae1b2845725f60f7c21381be85972e745d8864315d508c620082cb046114d6070845e8a0f188c1cc44e38a3a0292250c0a50a32053c1bd856527b618ca1a7c34f080a2bac3718aae8753129c95484a084bb1c3c34c917b0bee21320d2c53b00a505d613782b1076a4be41d4825d07ce12341ef83e30bca138c4b1817504f606a410d8255056e4cb42bb802700de06940f744e38ece1dd423d8719142e27fc373840488f7283451f86e713dd05d69c3827b04fe162c2c2847b02ea28fc4f781f922ca27f223dca17080a138c8b289f282eb1c64224876f0e86441c0ba83bc87530ed4359425d88f612a41da826f1082179412e941d25f20ac41ef848d0a6a037c81580ef0752138c283800d272252e2283c2b101de13b42c185d30baa10144018b6c87530ea4288447ba5f20ed415883df07ce14d4283847a8a6b134c0db806f0aed11ee29a89c908f6267a29ac21f248e41145a98bb112262df2283d2f904de0ed41ef84e3056252e4209848d07ce141c29a843708be01bc27380ef283a21048154535a08a13b435c85d30baa225c5bb917b1331141e271800d043e52e4822841b27161ada23dc27308a3112427641d788c616e410f83770e26075a1d4c27309d90b961108545035e44bc9f891ef0e5605d4a2042b18bbe25b4227848d27821b7415882e507520f9c1f583df0b6e106c5238ad1080a42ac231837710a61ada1d4c2e5056212342aa841708320f9c00142e5856212342ef896d086e4f0436e855505ca0f9c1ef83a92346200c5718a510006118c2dd886a8753101420a8b3c85cb4f0454190ab0d6e41d42838b730b4a164c52d42b18bbe25b415882e5075211445b943a9856212342ef896d086e053c81b86bb0c720fec28382fb08090b962ef896d086e083c158848d27821b742b9850714de2dac11085b520b90ac69e085df12da10dc24682b105ca162c23d8803075111ee172857f2782177c4b68437091a0ac48a9853485cb12342ef896d086e4f0436e88f3075215cc479827b20ba1adc2da82e514f50ea69e08a83023a177c4b684372156169423d86b7035215ec82c865917390ac61588a510c262b62158c2b1041e291a158c11d0b4a083c23d86bf15a50abe7c989971ff1089629982ae823f0b7408f41cba8fe072a07bc5c50561034e112802701ee094a02ec0d300b9016e1d4805a8217042c4d645178be624ea289c37910e114465de80111755134627689ec85630ac41a393cc8983048c50342379cc2396411b8e2c84a3163c12844bf8e6653da23dc5dd047910060a1862c83c30bd40f043fd859a05520cbc1f3032d0e4e1c983eb08362e721c9c41508322d6a1bfc82f1c8d0cde29d853d16690c0e91d92e50d1d0a9e2f78225048501962688064814b0bfc220814f06fd00460088433014a0da429882a707e6503c21b8303238e159c2548337053e0e4c4e4851313110e4e1bc84730efe149c9b8871d0dda0e4c20b88ef147d0c0e219940f074e1152082c369091a257c9fb40a5854e029451c851b08e61dfc51f84170c1e1fcc3ad40a5854e11cc3bf821f014a270c5e7841728a50296008851b08e60a9c3bf80a509862722052c21f06224f140ca851b043e1c5433d869522561e9c8bd947b0466256c25f84c1020a0292153cb690a46118c3308b0083af087c89540118a2e14442de8473001a004442d885712fe149c0ca821f06060a9c8a3947b03ae02940828233226a1a52153c21f032a149c2de867f0d021c3c34c876308f608cc1c8916115f102960ca85271836193405281fd226a19ea052c2a701490c0e1bc82df0802105c57c42a781160c0c1fe401188e600341bc8511082a0a9c0ca8010854f11cc00684150a4a14442de82a71391130e20b84c28acb10f4a4a45178a22145c18b8b69083215944c945178a2e144457c841712fe1596a5391608a2f10541bc82948a2327bc5068525082a11cc3bf8a3f054f0a9c3748c4a854f0de420a82a707250ff61bc821f0ce60a0435c86bb112e18e4821839107f906ce0d9818c8a0f114497d410b89b6042a164c5b90b5a0b22157c433030651b49ca82af09cb02b4035449986d214c42a780190ae911be1bb84650bb21d1222cc58f259110062dd909107250db68b883fb05f60c5e18b8ac106da101400186cd050a290c8fd8ab9007627821b6c3171582000c4f08aa5088e411435c90991baa143c16283eb0586113c87d8ab880cb17043ab83ed099a0f7c99a840104ea019218bc0030c4a2afa001cabf062e2af422c800315722aec9e0943914862acc11087eb15490c5e55f80031572119455d836d15821b74a2b8ab707d60c5c552436d87be2acc0018ab9089245143b69047208a2782001cabb00062b049e0897100062b042f389e106da2af45218cb505164f64a168ab680070db40018abc88b3188c560436d8bc20db456090e507be0fac5598aa505fe278497d8437029e087c911921087eb15dc1dac217042a02121b6cabf0f4a4a9c2a98ab70b6a118c82c81a907be0db455983f5076a290a1fac4d3036e037c037845e876b15242ea90ab0cea08f44b183b51d59) (ReplayFast.packedGroup 6 0x147409580a509d62dc21dbc1cb066f1b3400342838a7e072c0958283153e526459882f3089e2e9a141c23502560e640e5821f066e2e2c2ee811d05062f1487d85e70aa210dc1db81a9094e0af42278ba7209a0dec88486b6876f0e6410f853b15dd0a0e8b482e5035e0a0c352433782562cc417981e3174d0b1617f9045276a258c3b694aa82fb05f438c42a78d720a0e2ac948c8483131459841cb8256072c1cc423f85f2432437341cb8256072c2aa843b042341143ea86b882ff056c2ad412b8c4e04ac3148a3f047e08d41208bab01b62e3c08e85550876084414184e90d4a1a9c6ea86630dee12bc0bf918515f2051c34584be8507189c0958629090d0906313812b0c5215ca11fc12b0c4e18a42aa823f17560bcc21d423f825618a43138aa305062f2411f82410aaa108c2438a3f08760e0c30482c5177a100c2e280cd054e043c0d58147086e43449dc84ae858b189c0958629147e087c19b85550876108c25992a11f6e051c5c7821121a2173c83686b90d6e124484c8dd5076e0b12259c51b08c604ac2aa82f7060e19240669103095e10dc0cc42418c4e04ac3148a3f070618242f78223048617145de84bd193d08fe313812b0c5215545518283179228fc21384bf096608fc2bc844d29020c2c0a585150a16171c0dc930b090644a211fc21f084e16c42f785a7044608fc1208199090e11345c7829b0b9e0ddc2078147200e4344605868c8967189c314812b1546155425f85b10af6088c0cc844d096515ee213812b0c52189c5518283179217bc2bc844d2902052c28594b303720f3412a45798c4e18a40958555097e16c4259cb8f0b9e0ddc51f821f13924ea434393c316690a0e09586270c5215542bc8a3f043e10ec2599201019a147c17c936f0d720a0c0a3933689e313c415444b38c4e18a40958b8f0966155421d82110e920b0c3949103058115e6313812b0c522eac2b9c2f3166904ae3148007016e47ec0f1857309660b942bc4029825204ac03f8029004e423c1d4457994be0bcc5414573973a0bcc59345178b66143e10f826289d7036c00343d58b3a284207ec5a7044603f40d543558dea0f021a1c43d06671774309860b09410bce28786b90e0218aa160c0b50a7e0d5416285570d1242ec3a442aba8f22f3a0f1c42724063854213844d0332036c1ef83d728d64b340f183d2852714a42d682c10c1d078e1b783711f6e142c28a8505089a4c241c283e101ce0a4c0f1859f05564b641ea42938a1614540f1941d05e60cca0f1c3430326078c149859f0319036e22684eb084e0f5ca40850b266e051c1ef855524024eaca3a80db019a12fc28b839d08361f6c54f87d10eb91506213872489d7109c70a9202861717c418544a184420dec9f591410ac9126678b909d1ea511c609d81668397271c31289c4812f1efc56b4037951a00dc5388541151250e42b98a8e806f2a342a08a8908e22a3c01b82b1151500de2a08a8908e22a3c2a7809714ca00dc53d91f70b3a2844524841b0a822a242388a8f0a9e47dc2ce8a11149214a4a5c89d4806f025c53285cf0a822a242388a8f082e00dc87d8a870ac2296201bc09714ca105c21e85f30b8e173c2a08a8908e22a3c2a783b308ae29642b09377006e2a1c37f82bd0bce441c2539399039603fc36787c0812f15045448471151e153c24c8a49012e29ec21e82fb0942296204bc541151211c4547854f0c0e0ecc227943f21f6296428284eb150e025c0a844998a82126454445418a822a3c54686290b5e2a2a2a0c625151911c62bc8a8b07be29c42ea8449091a292400e854108e229ea2a0c541151915e63118a8c8a8315cc53885d50a82051c13f89630eea1be452c457387be188c5454541884e480c52c8a7126e61db4823904513a914ee05a8b30890f02d459a44778f563c3a222c41b08320faa21dc7c526f2220a004c39105be002206ace51106e35fc0b880d4865f226c3ed429582ae0e9c14588e6803f181c00f4273851625ba080c3b50521019613983df06ca109c2d781bf08660f9c5b48af90202190c28f8701177a019447a8bc884e70f7c1b284270b5e06fc21983e70a760cbc2028b3d052a3b140328272865f104c0a7936d07f108463e894850f89068620284471561033606681a0803b0f9c2b98413091a0c5c108832f08320072197c4130ae60844197801d87d6134c1da827700390cbe2b982b116d20f7c59e848d062e10ec5058991098a2bfa108c573065e08441588b68842315cc1978b5b0a820f7c59e85d9091a0c5c57f82f90586111424384a909b61d241088b530e460c74190871708ee15f43a8448787ea0f7c2b9832f167a2d6c246831706b22bfc17c82c30a86121c5b4844506a237543b886b0890f116c97d432f890e05d42b9848d062e10641f59457050e0cba243c573091a0c5c20c83eb07ea180c0ba9457076a121a2b9c38d04ee0ed414882b102ea0a1a2b5c46308ca2b7213bc3df04ea4aac13b401d8aee507400e434f86be0d3c0ab839106fd0d3e7678dff02de3d7a13bc27701ce0fd2165c7070646347469b816f1a9d07ae1b2845725f6117420983e7091a0f7c2b5842703d62eac5b48af9171e0de484386430dfe2ef488391ff166a0b3c5e441eb884e07aa14acb73080a2cf43218b7c83d715ac1b2845d07da0fbc1f3848d07be07ac5b98405167a)))) (q (q (q (ReplayFast.packedGroup 6 0x5149fc40c5817a01ec9fd40398d9a442c0268cb70522482401c835f216a036c2bb4039a2160a444b7844f0a9e4fdc65b8039013609e400f852f237609ca026d10b0d9a013465b854f12de32d494e844f0b9203748388207018a03ec07040dd886e1df410380dd139a295452e851714ad03ee7de94170d0d03860708201160d03861a1811d162206bc20440dd816a3ef46e386890d0e441c82388fb04fe09ec5378a7d02d2162c8a640c5886e031453b8a5f0c822a0a062c0c516e62e0c2798b0c818b10dc08e8409035e03ec1ff8b9c809b0cdc02680b3018a0a3c0fb40c58d9a11c4366825708ae17ac303813b02ce1d4c3f2828f01ba064a026c33722161b3411a841101c2118402687e5025101363be835f046a10443be88bb046a41c49d2861d082e0a3c0ab92f502da0134a318237018a05bc414822b1d41064e0c98251065511c68bf87e527a11186227861f0c42167465d443b8bb2098a1d1cc05074510465c380b3165a05dc5e0440985c63aba0e0c1c120e250721e9c0b516150ef620c837286db0ed494d43638a9a14bc2e293cd287a24dc9a684a285070a0c0f1411f8862059a002c0050dbe047a1a5ceeb0f123b7a185cb8f06962cd20bdc03b06c62e8a020c17b008100de1c6803684e7116c2bb4233a8e22b5c20d83ea84470bd40a2806a83bf1f34388418582b60d7a061c1df1205028e111818481130224061864b014507363969007012500a60e6827300761d1c2db837704420764a02811d0bba153c1d9823327ee00a487d8b251736111c05a801b028e2a62014c5b708ae113c5cd8b1515ae179c2a5852908360be40148c530e7109ce0e68273088e2972139c03b061600ec3a3820f150243942e4827286171d1c20d841706da1c3454042738b6e0ddc82f821f073107361cc85b706ee0e3410f81cd154222542ee811d088e0c2c37883bc839b17542db837727521db49b98a5d0892437a01bc12b0c46173c2db8377006e073445f841720bd073601b81230b9e00ec05985b706ee153c0e6843709ea229c2378a7d22160a2c82f93f70836291a0e6c54f0b6e09cc9fb905f0836105c52340378246173c1bb803b006e02cc22790fb0b6e4394386859d20be416c209841b0ebe1024525814705ee4c1201bc6230b9e16dc1bb83d320be106ca74939702b6188c091803b043e0ddc2df905f04f6104c20d84170d6e1de42488037039a1d7c53f8a47286629f20e6c3d329d250cc0e6412b873211c409189cd08761044247854f091227441bb85cf13ba111c230890505fe105c9bb812b21f21bfc48582bd220e179ca2490fb094e43ac3b584570d9e22ec3e04461873210ec208848f08e2122409189d113ba439438685e708c2242c23282cf0a864df437a448f88e20e64091803b13b112261cc843b082211c40f19439120a048c4e682f313b111c61cc843b082211c450589cf03c650e448284c109c627c2238c399087610444ff805f139e174425083eb0442113c87d890b0fd627c221dc3990c462272208c9df024628321e9c03b07a50c3e187845e876f17ac872437385fe45843b1875b137e29ca1b6ca4d003a293a1a5caa30cf22f220e6c1cd178d00460088a2a85430a849448242852f122424784dd052d049e09f812686670ddc2dd885286634a84863850525650b7e267861a846742ac35c9099040e0a2c100910b1f7a2c9207cd247032a149c2de821f0d721adc44b86810d32410c8a3947b109a08cc16f81d501f10c9e0ca870f0d321c7a185c21f27510b1609f83cb010d06de2a382c48367053c2219037221a0db2090c30d0a2a165c0f183e101ce06dc7558331024206cc01642b7810601ec1b9415d82ba35bc7fe4283a406113407e830a810f45fc238400388ae000a005c14f1655000e14181eb08ba109c0018283032210cc21882e51fde155400582b7064d002e8d980bf1ace0094043935900163f8a15bc1bd243e0ada193caaf162e2bfc598942516690b963e38b1708862cd215bc7a906960c9a141c00308620a0c15b806500750ade1418433056e2f3c24b8af2856f0a0c21982b715e22d842658b6115e20f7c2708b868507109c1418ba517460ade1b293788507109c01d836508ba0f7c0af803b037e03d46688fdb056e0862001c431084e0a0c22b800308ae43ec209836507be001c5c38bc1174604ac59642a781ea401c0de4003a1f60a0c01d8747084e10cca4c81c301661744001812307d5000e83485e900062d5c29490cc8507115c97d943921f61174484847e8397474c33682d0825717642b040db83da11fc8e6403b850600ec06d843d066600ec06d82830a3a072c09582a728fe0e6410f85b906f6029482294cf16490a9e06d82830a3a04ac0528a5c81b7072c09580db054e2c5452e82c1889e5262153c1cb046a13ac06d812b1629036e0e5812b01b60a9c11a84eb0256072c06d82a70076111c5cd85e70aa2088488a86b904f50a9e153844f150251fc5cd42a7a93243ec54940db80760b0c223812b073241149dc82c0807704ac01d8b0b0256072c01d83b701b604ac0e5803b076e297429f843b23f62c942088b1504420b94153904c887704ac58543b7816e2c2a01dc2830396147409583b7050a10ec06d803b014a2a0201dc2830876072c1db82850256036c8fd851d0732029401d8b9a8877072c1db82850506) (ReplayFast.packedGroup 6 0x20c0a3854081072cac2e5909e80bf4d5c00bc0171536017c5e7806d850a00e202fcb87089228dc0348b8680a70a6c9504017846a005c0298bce802f08d430882ab0e8e2e1c5e7844901662cb4832876f002e0f9c5b04017a0ea296c0d49107023a17741bb801701320f045e08bb5057a4a3a029cb2d170e02cc0298ba3089e43ec2084053888e0bfc1ff403785b240147d5822b1cdd00061d38083000214c410b828b06d25194219940d267602e4036813f08aa06142124029a28a094200cc5cb0baa023a000c3a7006e00041458019076a081c02f802901620244064816d00a616e49fe8623011d014e21f854700a6045a0b6c3eb02aa26a447484c482ab44dc37340c9806e0e9c02f820705160ed400c80290122087c01c919501922eac1f589ab0836514a064c28b007200641da9195006e00041d3805f040e00a4048821f016203245e88b8f16d2144460685cf087211bc2298d0b179211748ff40c9851600e400c83b5232a00dc1d3805f040e00a404880ef0191024602f8001042e1824213946b081a0244735829502cd02c6145803900320ed4103821f016246545998b35161e2c042e7816c8163152482286b92132080c05880a6805300e418b802902aa2ab45588623155d0556202803902aa52bc4bf4155843e1014a57840506ee16fc01c8af70b9e080457281a115f211bc27a8aed15b6133c9d781b90331017e1d38037051600e400c83b5040e10dc22d817900be20640aa8317080a25fc558821f06ee173c237820115da47fc57241558516116c22b8217017a05520bcc08f00d22d9c57b919516662f444e386c1043e2eec2378178822f13144cf40c9a2a61b2459f4037874e00641da80010516085c01b8399007202f41af80a70c46045c21b8a1908f63ad45064037803200041458039042a085c51f8a0b142e27b42a488a11442109c05e835f014e0f440aa4001819215b40af845f21ba0e9c145803900320ed4000815500530c5c2028367006e00a2000c0c90ada057c22f82f50ad2158c147821504ae0a2c00c83b50b32093c22c82d503b606241388001052e13bc24e82e681930ed400c828b0072057c0ab83a7051e085412b81f705760bb415a802b25ea4b1422c8555025e4a9c2398217004a02e432f815b118a24540f88591058e422409580c904d200dc0aa845e84d31b9423a82af23320b8416d847c806f04ac18b840506ce087c01b4257827e49fc18741f782be0e9c00c83b5051649dc86e8257051e0a2c0fb425780720e640478257069e4e9212bcb6726361142129c89d147d09462e58bc4848b37e4763816f1eb1004e32a8671002508de5de89c9032a28fa110c5cf0bba293a10dc6b92089080623191470d0616320fbc1f721ba12642fb86fc83ef20b42fb946283cb062c1a541d38baa2caa0e2c7af1ffd03765df80dc8377452459a419395c62abc575949715e9062e1fb8325063a34f20bcd1ff178d05b61bb93be82ab05549a489690309055616282cb274904a61f3827682334f6426f83dc820716bc01d40fb87aa47da070d42f0fad0126272804881bb2e145c440db8c462612069c623134d03164c189b702a2266a055c0ab1e02373c0bc8f7881570e6c30c409988c60cca047c08f171a2e2c9bc899d0a5615241cc90450d721a0484c809908c611945bd8b810a5e133c827858f0c3502660478b8d133a2e2c1cc90450d721524295874105ee02642029437161502660478b8d133a2e2c1cc904512c61dd435c9099112e15249bc853128220da4a478437053e13b48a290430b922e0416f8b7a811f023c0a38611171600ec3a3854f278229d485486b9213218bc041872f0e4e4fdc3378b0b200e0f4c2028fbd0a964df45fd8bf302321a3a047cb8b133a14ac00d8b71014a2c2a041c28b007101f62678362809b166c1f54039a2161b3419b80390bd6095c65a844f009a2cb45c38bc117460bfc0e986d3218a1592026c03904ae113c2f58cb5066e442c366807d0106230c02682d30131013601c85eb221632d419b86cd009a182c30680a5011e087c4fb408f814a2c8c21d8b08809b020c01c8257089e17ac88580d302aa023c36688bb00fa115c0268073294a01fc04393a4810701f401c85eb196a095c22b844f253a14dc27f804d066e442c36680830156511c58940ab829e3c7a041c4370c161834041873d0132053c1af8477048a0a4204ccb6f162602645cc408386be045c041858b0b1216140558b6f16262e6456a82c326fa0d52055c419014a2aaa041c08316262e6456a827b08ca2242041c41915562b9c25a840480fb00e42f58cb504ae115c227929d0a6e13fc19b910b0d9a181c30891b3216a1cb480380bf017a4744011802100fa01ec03c82530316165c10d81670156040c11883e7264a1d1c4bc86d701062e642d18a1d03762e42041d069083215ac0a792508073020c8af8457007246cc80380bf017a0f9c0108079015704540b340398d9a442c19b80390106481c8af84370be60134308862f0eee1954059861d22961044148822104b6482427a8f490f9606141af88bb02ae0e941bf91bd073d020e19b910b0d9a00e420880ab0d9a442c19b804d0072031420880b308c2187406d8291010607140f281ed04b6482416893a51e921f2c0c2882d06be105c134839f024a055c417927d02de0b6c70040db8522)) (q (ReplayFast.packedGroup 6 0x95e43b800a84a3268c005424f865a002a075c0eb001508f64be800a8217042c005409f813e002a11dc34d0015088e963800a842f0db40054215868e002a107c5670015082e11d800a821b043400542098e96002a100c69d001507fe2aa87e483fb515c00541f78776002a0f8c6970015078ea0e800a805f00bc00541dba75e002a0ebd4890015070e9fb800a8363439400541a3a872002a0d0d34d0015063ea08800a83134f040054185a7b2002a0bdd3930015039e073800a82f34bec005416da38a002a06fc0df001505462a9800a82474164005406f80de002a08ec3e30015046e4b6800a822f133c00540fd89be002a06ec4db0015033e26b800a819b135400540c989a6002a059c54f001502c62a6800a813314c400540918a5e002a03ac4e7001501b61b4800a80a70dc4005404b86de002a024c5750015006e2b8800a802f15dc005c04b002e01b4059800b0686006c025801700da02cc0a790a90d7618e400580991612012430680a480370f5c005804b01921104052860d041d005e005804b01621064066801b01ba005c0298091019e01d410f904d08f20f9c3a340f7889650aa03ac075249d014e03a8052813b03f404e4081810203da07cc001238d03ae000839681bb01d45b140cf80ea28e2066c07515e5032600d8afc818b07b4111406185d2474a02ec06100b9016e02d82ba816f04e418140b1812201d4025800b016e2e24058860f0eb61bec0a783f8816f01d400d83d716c502c603a800b0b7228e204cc04b087a1104584409180ea002c294852300a501d602584430036002c03a814f140e087c3b2860d036e2bf203ac49f0015014e00d8b6315e6005c5db404b813201d45b7804b046a014c0758747023a174485585a5047a1adc5cc81a9220e179c2a884a70c7a0af41df407580a6002c03a80c526f2012c0298747147202dc34d407580160264048844f08461d7c025823500ea1bbc2f384d90072014c3a39007051237ec29a83e5056e17dc278409180a60264025823500360fac59c80cf089e43ec2d28b5680a702c402580910bbe026400d80c900a612ac048405395fa51540bb80528193006c03a8b3881630f9c025801b16c602c457e40c58132012c5c480b1161102dea0b86a08133006c04c83d707d50266025823503c5012e02583d7016602dc00d83df097d012e0258a7f00da05ec048c01b07ce0faa03ac44f092a47da029c55116ad012e05982c1012201d459780b50a96026435c9099040a06a4005804b0e8e16b44b187671baa1adc06e8a39043e0314066852905f24df4307835326de0c8c5e185ef00a6401c0ad8bd2818b005c5db825d138502668228a388123002c025937880eb0b04025801b097d012e00d83e7167201b45b187190eda411c8228a068037006c06480990122012c0d1800b00ea105c08d40758baa13b450e404b8096006c06480990e321db4823904513ed012e062801b0192026400587190eda411c3b890990ede0ddc2a48609012216dc05a8205035201d41438117036a16542d3859d26f2161c025407581f201d40da8117828e09fa07cc0b3273604746248852818b026400d80c90e321db482390450c6a006c00589e90b6e106c87389608133006c04880dd0122234c00d80c90016266c31193791426411427685d70ba602cc07c8b7f04de13345bc401b82da03140a3801b071a05e401c8091143a411414286b70166048c04c861d0e8e2d7c5c840c582f205b401c80c5162618f405a8a99022d03160bc809100160bac227802b004643ec16980bf030a05440d880c482a32aac0a88ae6830b109c1758023017e113c87d809100560b4c20f8995207205e401c8607071a002c1838a110b4e1674062852b04fe1ae435b868120ea06140d4818d031e07f4050938f084a0cfc0ce836b090a02142c382890e8e0aa42fb8dfa830b296c08b417982da00e40488b6f0036113c0a390fb16fe2c242a280b504fe1ae484c8205035e045a0b6c091001605b40aa8a1282db002c01c85b7280a045e14280b2819303245d2800b02aa28e2064c60901222e241bb8943128e002c2db838d1472087c0b685950b3a0e2406481791786411435c86b7022e42646ea8ceb09f613e44e180dd165e02d47de835706a60814104820b057a0afc1ac85ab035251ac36f84a524e24aac18f812f183505e61bb84650bb222620b6ca39165e024421380dd043e002c5c483770b6e032457981b5028e09f435c86b71baa4e345e1811719d6124427d84f9176e056c3fa83592159045e4a385dd0b9e02cc3a3826f099a2edc07c89c281230244005811702da28e4311909e82db002c0aac14f0986087c27b8281221a4ca208bc091022e2e9451c920101922bca08bc00b07be4de2064c155001502e629494b881634d3c832409187be1d1c05b81230165020e2ea821f27c5017e0ca81d680930fec91f82ff1611005e024801720961b540f382b3085e0ee41f383e911a2060c496404987ca412c36a81e70286012200bc3810b8a14cc82586d5056610d40f382f507620f641ed88d100d617b4056833f06760c2418281ff0541002e04880b10e8e005c05b8bcf0b96020c51b821f00be002c5d140b187be005a048c01707be005c1eb81c28107017c5d184411659017e00b805f03c602dc5e7844b1659017e00b844d002e28dc02f8bcf043e) (ReplayFast.packedGroup 6 0x259c0aa899280ef0fac5108bab16e616fc8d1808280a305d4140808c801f003c0a28051040204a41f840518002003e01d807708ba4aac213843306ca115c028800f012e0a2c06c809c812f16a410c407780ee00ec13a826f0c0217f40a292ab00a20fb40c1845f015a219419c823102ce03fc166838a80ef00ec0a2827500ee1f7422d8289013901de147827504de18042fe80052556256402883ed00ee025c15d93590056026c281922e8137446c4594077a55621e4192831d104e035c4b5809b027a05bc03b409b9a121564665405187da014204bc1e90ab2155c7ef40579a8a05a469e403980ae0542007c53f0206003c03d8bab000a147c0528b34801f040c002800f050e025a007c10303762e3c4ab895b000a147c11a8039166a121c17c84af0da61b6c823903b0c76119c23485891f7a081413e91a7029a0524007403980722cd204bc51f166a06ec24382f906b612bc369903b19ce42d4605405f85f20bec58b4005812e017c57c809b01d6001202fc05f019b040c002405f812e27bc04b85b9043e033400080f102ea2bdc07d831702aa2b6c005807b086e101455885cf08de2bb40c28ae500be25fa07dc09702ea2bdc000821f0b72215c42d838d12fe07e482294530d721adc9ef8ae5030a2bb455884650b9a4dbc8bb93cf0c6e0bdc17e830115b610740d694810e120df420240f1819a16e404b8a5301e22bdca74809714a6411435b907509d20f5c3f440f1812e00748aa40cd812e2ac4108897e8137113c0054097812e0334312862302ea0e641e1809702ea033482289630eea1ae400084ed228a160400c8ae900f6061456b8aad15c2148c9e74097812e0334312809b07be0074202906107ce0c5a04bc0cd0c4625ec06686230732229429594af036e101403d8096811b0a1c04640cd819a101422485d509a103ae56c82f3155d033603d8ad908860f7c57a85cb054a23fc4f640b38092005c04881a68147026419e409d814e01041578938809b0a440ff82b100990236094810080f7113400540619a7605bc690405d80020a4202dc00b089a401c05e92a1121d009e00090070027056c071400b8016109c14193092902066422f83d707be0f842e38013024206740734013855e002e02d83f3084e0664011946b237e03cc020839d0026002c029804b050e0d14145815702b603540978171024a009c0ef8391064a0422013c06d00a64c249ac923521a60fa410a81e280270664011946b237e016c0798427073a010401393090c124a5400382f10cbe0a1c1458235013a00ec15c82a70be60f9c1f7826f0bca0a8c9988dfb014609541ca80d5025e07540ad88c5037201741338171024a1abc32981df0d560b5c2398391064a004c0468f3480bb4d64112933880b70664013932c809b437402040458cb6059a01cc4470a71007e1c68445082a0132004c0cf019a01aa002c0390012115c00f804502ce46cc0c4828905c6132405980010386062401c861708ae181c22d82e301d6031c362855b0f9e04bc12c805b03aa22c44c082dd07220012022c0090002011422d8016808b0a040c48001034602cc02290b50d9e02f405f820101d601ec01280f109dd0116004845b003e00040048039034604ec3e7828904b207540b081250502062422b86070ab603ac0718143080208041f881e1034e22c44c0806b071a0eb441086eb05ba033c03086cb0c8a04cc205401f8016230c01c80090c2e115c0d180b30c0e49dc22d929502ae056c00f811b119203ec02381e5051604c418c868f0cd6401c18c81e5008a011c071820d00ba031408fc6cb02b9046e46191b502da0b9a07dc00908ae056c14081a30016230c94a845b1176051c01c80b304ee101414580490122062411092fd04fe1ae43b481930592026c1318ad115ae2794523409b843e1e5a00fc00908b6000400b40098012055c08d80090286068c37790fb02f202cc07980010402214413840098012068c08d86ef01e643ec0bc80012366047c0b3890908ba0972004c1a302361bbc0c780390016181c461800102be056c144845f013604bc80382a70ef6007c12780d5073a05c46fd812503aa0944154800903bd002e227800121f607f415081a3016603ec00582010dde24241f8823d0286117485a80d50ebe4c249ac839d02b6077c1c88317064a05c6698880d02e205cc68a40f18bce0ea2020c0410b41002e0d880390c2e10a42f385df0bd6167c2c78383016600048638423132a0f94a1f841f2612006c02481c107d2002c073943503ce03c40c681aa81133d1c6a68dc51e5e07cc04442c5a692059a160c3a1206106ee0dd91492909046e2f5811a82131074384870b0cae193c8db8108808301046cf81731d210afe6c186a31c9503de07b8afe846708cc5d38af5082a2d9215bc3e700750ac68bf82af87be00ea106c3af041a05bc70683251c3908360c58eea82332eac4e48b35090e148410683a28017046400540018002002a0e0c1c1001501f603e800a855744b400542a1876e002a14bc33100150a563d0800a8397072c005428592ee002a090c1210015007600e800a825304a4005401f803e002a080c101001507ae0f5800a82eb05d400542818562002a13cd39700150206040800a84ef512c005427387ea002a07cc0f900150416082800a84e30f740054269891a002a12ec47f0015))) (q (q (ReplayFast.packedGroup 6 0x2c147d292a51f61014622b8012809305b40068431084e12a40d98b95248e26a2009c0070082017401d800108be0bd421b8049002601ac1f4813f017a13240a3803b000a014402a804480b700642764055838e0012028c16f0b7214a425b4013800e000401d805d0082012422f820f121e048494f805b0025009e003890f08be00041078121004e4a7a024c00705ea117c002807b07ae0f241e5813d009213fc284820900a2165c24082550936008c45d80bf13010146a0f80bf07fa1322024c00707920f1c1eb810b047a012425385c70a06091c1464041800e0014073845b07c202e4005803b001a23a40204045801a010600c802e8077001c03a806f000e00740f580010c0603740d388110be6032402a83df23a601d40ba811d04d20f9c04291f50bfe17ec18f812701820564472814106821b446014039843e16e4923803901a6025a01cc6510072173c04e403986f6106482f402f89da0032016d20900810056049808306e600f2007c00700a10036003800f002a085c003800f002a00bc0068937024600b401c80d9000a14b407884650a6e062407590bb05f2191a01cc007023a03742e0802f0122178c1ec80390c0a061c934819e805b001c1348015805a03c400a80f5001a03fc0bb80ea802b003400a8150805b001c0008185001d0056003800f0122171400a82b3086a0f6c90b823b041602b419c4015801a03fc07d80d9001e00142968015007603c401680d48077001c03e402d88ca151402286a909f9005617c80ea801f003c07a83df001e03d40a68007001a03fc07d85d101aa097c10e80d900e219dc34a84a9095a1a7c07881a1035208e2007c14d001e003407f80d901aa03ec03886950d3e1a6a007c14d001e035c06a80d9002a16f400680ff043a0dd41bb81010856170c1938a0e802b003407f85dd0b7a087423191a0801f003407f85dd01aa16f406c846307e60dec90587550d2a1bc403880fb000e003407f85dd0766035410e817b03b207dc078400d801a040400783e701f5003e06a85b3002a03d42e7800f0a1e035a007c0eb000e035410f8015001a04041f380fb001e03c401d92a1028e02640ed8295022e429c0a681d7000a14940c684790059026606a81a902f2152c35a90d08077001c01d85ef016210ac1868307080e0a6c0dc810f02220b1414b403b8bde10ac0a5888b21a5003e06a801501ea003c0a694970e461c5c9e480d8801f003408080d5002a03d4201800501b2001c17c85c50586150c232842b043e14b49b492510c92191c33d8147220642ec863929f0e9210dc28584a9001e0d42016d0d101a9005600683d702010036003801501ea003400280eb05f2064c01680f10586150c0ba80fb29161bd46ea817906ad00b60068005005a053406c80d519b2066a016c0070002061200ac07b00750036003803b001a06d40ad8278801b001c1c6803b070a03d41c383890b3a0dd42ca842d01d6064c00680f10ff212a407c400d800e026405883a90372003400a802c8077001c0ba80fb0b62000406b8379071a03540b9821f030a03ac07891770dfe3fca003c03b07be001a0b7c10114162cf410f81d2803f111400f8182819b062c0b78413041a0c742454077819a01da0c9c0cd037506460668252831b033411b4189819a0c2a008c0cd0021060e066832e82fb0334172417b819a06fa0bcc0cd090d05ce066851082db03340c84169819a07e20aac0cd118d054606687da829f033447840ef819a03ba0a6c0cd1779052606689de827b03341434133819a2862098c0cd165104a60668b32824b03345d44121819a115208dc0cd144504660668b74821303345cf4103819a2c62080c0cd16d103fe0668aa281f703345e840f5819a2e3a078c0cd179103ae0668b3481b303344e440d7819a2eaa06ac0cd147d02a606689fc814f033451940a1819a259a04ec0cd138d026e0668988812f03344d54093819a2c82046c0cd172d020e0668a2a810303345064069819a2d72032c56f07390136040806a808b097c2e881af2979003e1ac817a801b045c0f890a70445001e00792770106001c0e680a6800f0adc007932d008a001c07780210516003405f8069023201dc0d28a16801f00ec15b8083008a001c007809301e60a2c07a80ef23661564006822700ee17ec2ff846d063e01940b3400f856e003c0418045000e057c0ab815b1176013414580ef015206f44068dfb0572035445c838f03e608ac8464083808a001c22a400d808a1894006404580760234312800b07ce003c04680450b7214741f7845b086e109c003821f010626244d089930a7a11bc1bb89bd0bc2133401e8463208a02d444c823f0d72258c96980052132445417b820323a24b3c103815b1319020e022821f07ce003c00390450d721adc3409099062a4f0c0418b01161e13343bc8b28808b02341f383ef084e001c31289fd12ce025c23d830727861a1c823867d04fe07ec0a380a10089025e3ea8762811b001c04689fb142e28fc0be8964811b001c005843700d301a459a8211139101a60348b0d0422267a041d3c316410036007800703ea00341f5850116ea00ec58c80ef1446087c2378b9f099a2e5c0ca84b1225500361f986250076001c0078083029e003450c8a0d087a1432006c14f03ea087c86881550d6e003459f84cd232e4d7c5ae40838c4a) (ReplayFast.packedGroup 6 0x172c10f8513231d00260038001000607b4073820f0076117c0628437004e002408b802b000a005401a85290a5a00dc4e285d30072464c8c74035807600d401980368073000c12d84a90b6617e201bc819178900d601d80350c4600dc5cd83bd137100de17c86bc806b00ec3118b250067174c2764015800e000c0f680e70002083c062802b000a002408b80270076096c254800d02d200540818129026210642e682928057001c05680a2802b001c254803b0006096c0138009022e00340aa80a5024a04242e685f9009e1d3a004c007004e000c0f680e705ea117c21b8001020a00140158009002a00342549247006e025a00ac00d011a106400a402b800e000c0f680e70076000417a8105000a009c22f8437005600cc01e8035134e271401bc419097500d6003803b000607b407382f5006600f4231845f086e00041428519020a001401582f90b960382019c007000607b4073845f086e0bd40008105000a1314015c03b005600ec25484ed248e172c58e402b81b6261a013c0070076000c0f680e7018a01ec01340098952026c923809280070024001802988b6002a00cc07f0706044c0e44003800e00240258053006e0014001803b003200ac006817d005201ac1ed8819046500ae00c8037000a000c1eb84448047049404693df012d0066003800900a600dc0028003007612a400c8419088a0fa410a80230c46046401c808c8047001c0048053000600dc0028019088a0fa410a84190076008c5c94019800e0024077804b00a60d6401b80050076003402f85490052006430a806b0eda0fa486280770eb203da011c037000a00ec2548039011d0026003800308260004107845f001246cc05f8021012a059c0a181150cb60f5c0904009800e000c2098001041e117c0128037000a00ec00481a7090a0a740f3819f0166120c0118509051a00ac03c80af019a011a015c0070826009c10a4025827e00fa004c00902fe001c0008009004a031c02088b7030219ac3488003006e00ac4708213000a14b433486ad0cce195402e813d10c209141ae83af046a03b4116822b0452106c18d8267192e00342a485f50e7100ae00380050826050c0b08157006a057418c80b700ae0c940f98fa0804b1e147c681d11fa5002600380410002031c001841308be083c01b8005063a00ac012803f0012197c019804500a20584097804880a31bac08f40338826018c16c803302c2041a004c0070006104c000820f08be00dc020802b004a00fc002831d078e072c00480e302b622c2012c0070002031c0028079025a0f8409f814300924aa401280af019901268cd831d0cbe00cc031804501a2073c7ca4045800e00047e788091f1100ae0038037000a000c19180410002031c086802b008a01e409683e9027e050c0c09359006608bc335802500c61b84057836106920182022c007000600dc020802b00020434063841308be083c002803f006a197c0978033045e0604031866b0dc20d841a48fd110123e2a015c007000204340028323018e104c22f820f005600fc01a812f0066060403181cf03aa19ac6ec8f970dc21ff201ac00702c20eac071821523e900ce003812f030219ac3708045006600d402c8e550ffa3612022c12f030219ac191855f00c2056c0a9402b800e000406382f500fe01e409683e9027e050c0c091f526b219ac0858025005602bc24d88c5124e157c0304041800e000c2098037000a00040ee8041008a099446b891b06460c74033804900aa014403c83e9015e00949ac40558d0a3cca028c0070006104c000820f08be00fc263803703ba0104022826511ae246c002831d00920c8c033815b06420c4c063803b021a01441c680e905b20f3c7ab4051800e0004209820f08be056c21b82f5000a47d493c8299022e042c207853704660e4c22284650b9a10840064049800e392408682be808b001c002814302c2038c0238215075647d2020c00700020774001841308be083c01b8005007604b401f812f02c2055c02380890cb60eac1308232807f0f2c9678120806f001c001841300020c4403681c30162474499e80ad2366056c0b084850e6200dc020826511ae07746e2891b1eae1a8c09682ef007d010602081351b1205ac71b4041800e000406381810cd61b8402280411e3205ac6fb40459bf205ac78d4037800e000403680030826070c8e891b301624cf4398848502c2056c1888037008a04e442f80070002031c0c0866b0dc201046c6816b1c710116003831100da000c2098001038647448d9815b02c24cf424280b10e6200dc0c784370076099446b81dd1236405c15f82610f6604a41e5805a806f001c0008033026e08ac01b826511ae07746df86a31e6900de003822b026e000406381810cd61b8401b80411e1205ac6ef4041800e41aa01bcf0702d63772001c0070002000c219806d038602c48e8933d2366058424287310086031c0ac83350282239440880371805000e01d804100f6002c21b8045000e001400180fd08d652e2020c007000a000c07e846b297200a600380fd08d6033c01d800d00be05f48a18549207a004e0068029231d000e003804100a20bd4009816502c6057c00080030862109c002816d009205f40488055283e02fc0718065027e01aa02ac0070002221424184810f1e44fc3cd81c501161c6c09c8667032e)) (q (ReplayFast.packedGroup 5 0x360048007003e0004006811b00f6002c09984370b9e02848c187610dd2441c25c82cf053e029c0eb80b1030a17bc0028f450105003600f8007000200241c68011030a029c17f80a1230614ac9db40098002004c50b800d00020024002852d12c900360068549002a1c649da876c802b0004004800505f227ea009c0010012001400683df00f60f5c1cc8a21141627ec2e594268013007c0038001001a09a407c843300da51940e184a9041e10dc058802b018a004c4fd8a310ee21db40128769208e06443a4873504f6285c0d487e08007001c13c815b0d15000600380030002005c22d80070006000400b805301f200640578021126600b402e80270012001400a800b01e6092c99681db07ae11141c9800d02fa00ca00cc0070006000400b802d004e017407c8005002a104c004801908b6002c0b8824b027e076c04383d7079a11141c9817d1abe35f42498d768033001c00080030032006c0488017002a0074017800d01f2001420c8029004500be10d821f198e152400387750006000400c801b012203e4002801506520c6c00e874125a6118c37c8b1f0c462c7200cc007000603e4002801506520c6c29b80b1043e0064006827b276a1ae44b1876d0e824b4c23286f9164d0066003821f016214dc00180f9000a0054194831b003a106c00c862304f64ed435c89630eda1d0496984650df22c9200cc007005e02c429b800301f2001400a83290636006485290448033001c0018001002e014c0f18015082611940a7810900d2095c00c82ad009a0aac0ce80e5254100be00380b10a6e000c07c8005002a0ca418d801d083200342218721006d00560038003003e005c22e8015003e00b200ac015005e04ec1eb8814805f007c01780270062116c0554031800e000c004801500ba092c0ed801f0c7e09241268159004e078c0ba802f0096014c0368807019604fc012927707ae01ac00588ab00620ad40f788bb0b22027a018c007058222ac93b83d7078a0f349ac82430062010c37985c7180611cc7ad85f7233100be003801f0006005a016c0070012000c136826b01ce005a013c0070006009a00ac007000600543be8027a16a005a00ac0070002005200fc007000100560038003002e116c0324009800e000c004801d04e6037c00a8e1525de019200ac00707be07ac00e86ef0175002600380030002005c22d8007000204f402e8003002e03e4002800b08ba0514061855d25de00b41eb801f00e5000e0018145001200540b6800c802b00240b68009002a109c0be4015802a009c2e5802e804f002421980050076090200ac03b001210c42138413130e26a44e28991087e) (q (ReplayFast.packedGroup 2 0xb0c14a80a680070004005808105f20bfc0028003023500360048001000e007c05090ab0d7214ac9b780a7030a51dc041400b800202a40008009000e002c1ef801d02ea04cc9bd8148801700041cc838d02560004003801f0012003420b841b0236001403d800b01f2070c0998437095202c41bb87f9014d) (ReplayFast.packedGroup 1 0x3c00080090a0e00040548009000e00040058081014214ac1eb8133000600340a4854b016a111c9da86870da608141ab81a9057a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29961 : (runProg 6 (evenMask 217) (s29961,get4 s29961 0) p29961).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H3_R1_H4_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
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
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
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
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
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
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4145 := (m.poolC true [21, 38] [1] 0 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4177 := (m.poolC true [21, 59] [1] 0 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4269 := (m.poolC true [25, 38] [1] 0 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4277 := (m.poolC true [25, 42] [1] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4349 := (m.poolC true [26, 50] [1] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4353 := (m.poolC true [26, 55] [1] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4357 := (m.poolC true [26, 59] [1] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [1] 0 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4541 := (m.poolC true [38, 59] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4577 := (m.poolC true [41, 59] [1] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4633 := (m.poolC true [44, 55] [1] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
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
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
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
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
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
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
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
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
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
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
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
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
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
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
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
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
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
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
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
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6593 := (m.poolC false [30, 51] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h23 h29 h64 h78 h87 h94 h96 h103 h108 h112
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u80 := (R u112 (R u96 (R u78 Z800 78) 96) 112)
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u31 := (R u29 (R u23 (R u15 Z1567 15) 23) 29)
  have u32 := (R u96 Z1606 96)
  have u44 := (R u108 Z2242 108)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have u128 := (R u64 Z3264 64)
  have u21 := (R u53 (R u29 (R u23 Z1038 23) 29) 53)
  have good : Claims4 f s29961 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4336,Z7710,(R u1 Z8 1)⟩,⟨(R (R u23 (R Z1151 u21 21) 23) u31 31),(R Z5374 u90 90),(R (R u23 (R Z1151 u21 21) 23) u31 31),(R (R u23 (R Z1151 u21 21) 23) u31 31)⟩,⟨Z2322,Z6050,Z2322,Z2322⟩,⟨(R u108 Z3094 108),(R Z7002 u31 31),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨(R u68 Z172 68),(R Z4540 u103 103),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R (R (R u29 (R Z1472 u21 21) 29) u30 30) u61 61),Z5485,(R (R (R u29 (R Z1472 u21 21) 29) u30 30) u61 61),(R (R (R u29 (R Z1472 u21 21) 29) u30 30) u61 61)⟩,⟨Z2600,(R Z6334 u80 80),Z2600,Z2600⟩,⟨Z3531,Z7181,Z3531,Z3531⟩⟩,⟨⟨Z436,Z4648,Z436,Z436⟩,⟨(R u53 Z1887 53),(R Z5716 u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u117 Z2738 117),Z6646,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3738,(R Z7303 u80 80),Z3738,Z3738⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R (R Z5142 u86 86) u103 103),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨(R u121 Z2112 121),Z5808,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2920 57),Z6885,(R u57 Z2920 57),(R u57 Z2920 57)⟩,⟨Z3934,Z7493,Z3934,Z3934⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z4361 u126 126),Z7801,(R u65 Z28 65)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R Z5395 u90 90) u126 126),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨(R (R Z2374 u14 14) u48 48),Z6106,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨(R Z3261 u128 128),Z7031,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z228,Z4570,Z228,Z228⟩,⟨Z1718,Z5507,Z1718,Z1718⟩,⟨Z2661,Z6402,Z2661,Z2661⟩,⟨Z3574,(R Z7206 u31 31),Z3574,Z3574⟩⟩,⟨⟨Z535,Z4694,Z535,Z535⟩,⟨Z1938,(R Z5742 u103 103),Z1938,Z1938⟩,⟨(R u53 Z2757 53),Z6724,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3784,(R Z7367 u31 31),Z3784,Z3784⟩⟩,⟨⟨(R Z913 u86 86),(R Z5164 u86 86),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨Z2167,Z5832,Z2167,Z2167⟩,⟨(R u121 Z2941 121),Z6909,(R u121 Z2941 121),(R u121 Z2941 121)⟩,⟨(R Z4156 u86 86),Z7540,(R Z4156 u86 86),(R Z4156 u86 86)⟩⟩⟩,⟨⟨⟨Z88,Z4493,Z88,Z88⟩,⟨Z1369,(R Z5443 u103 103),Z1369,Z1369⟩,⟨(R u15 Z2416 15),Z6184,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3352,(R Z7069 u80 80),Z3352,Z3352⟩⟩,⟨⟨Z334,Z4592,Z334,Z334⟩,⟨Z1773,Z5671,Z1773,Z1773⟩,⟨Z2679,(R Z6460 u31 31),Z2679,Z2679⟩,⟨Z3620,Z7236,Z3620,Z3620⟩⟩,⟨⟨(R u68 Z586 68),(R Z4716 u126 126),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1976,Z5762,Z1976,Z1976⟩,⟨(R u53 Z2817 53),Z6761,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3830,(R Z7415 u80 80),Z3830,Z3830⟩⟩,⟨⟨(R Z968 u87 87),(R (R Z5188 u86 86) u126 126),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨Z2215,(R Z5864 u126 126),Z2215,Z2215⟩,⟨(R u121 Z2974 121),(R Z6933 u80 80),(R u121 Z2974 121),(R u121 Z2974 121)⟩,⟨(R Z4265 u90 90),Z7585,(R Z4265 u90 90),(R Z4265 u90 90)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z4514 u103 103),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1410,(R Z5463 u103 103),Z1410,Z1410⟩,⟨Z2507,Z6246,Z2507,Z2507⟩,⟨Z3462,(R Z7119 u31 31),Z3462,Z3462⟩⟩,⟨⟨(R u68 Z379 68),Z4617,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u4 Z1837 4),Z5695,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2706,Z6518,Z2706,Z2706⟩,⟨Z3692,Z7269,Z3692,Z3692⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),(R (R Z5084 u86 86) u90 90),(R u94 (R u78 Z695 78) 94),(R u94 (R u78 Z695 78) 94)⟩,⟨(R Z2055 u48 48),(R Z5784 u126 126),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨Z2891,Z6821,Z2891,Z2891⟩,⟨Z3876,(R (R Z7454 u31 31) u80 80),Z3876,Z3876⟩⟩,⟨⟨(R u68 Z1006 68),(R Z5353 u90 90),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u112 (R u108 Z2275 108) 112),Z5986,(R u112 (R u108 Z2275 108) 112),(R u112 (R u108 Z2275 108) 112)⟩,⟨(R u121 Z3027 121),Z6956,(R u121 Z3027 121),(R u121 Z3027 121)⟩,⟨(R Z4302 u90 90),Z7663,(R Z4302 u90 90),(R Z4302 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4346,Z7719,(R u1 Z14 1)⟩,⟨(R u23 Z1183 23),(R Z5379 u90 90),(R u23 Z1183 23),(R u23 Z1183 23)⟩,⟨Z2342,Z6058,Z2342,Z2342⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7007 u31 31),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u1 Z176 1),(R (R Z4545 u103 103) u126 126),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u96 (R u94 Z1633 94) 96),Z5495,(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨Z2608,Z6350,Z2608,Z2608⟩,⟨Z3539,Z7186,Z3539,Z3539⟩⟩,⟨⟨(R Z462 u14 14),Z4677,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u117 Z1907 117),(R Z5721 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2743 117),Z6668,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3745,Z7314,Z3745,Z3745⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z5147 u86 86) u103 103),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u121 Z2128 121),Z5813,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z6890,(R u57 Z2927 57),(R u57 Z2927 57)⟩,⟨(R Z3967 u126 126),Z7504,(R Z3967 u126 126),(R Z3967 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4366,Z7821,(R u65 Z32 65)⟩,⟨Z1291,(R Z5405 u90 90),Z1291,Z1291⟩,⟨Z2379,Z6122,Z2379,Z2379⟩,⟨(R u64 Z3275 64),(R Z7038 u80 80),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R Z254 u14 14),Z4576,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1734,(R Z5655 u103 103),Z1734,Z1734⟩,⟨Z2666,Z6418,Z2666,Z2666⟩,⟨Z3579,Z7213,Z3579,Z3579⟩⟩,⟨⟨(R Z544 u79 79),Z4700,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1944,(R Z5746 u103 103),Z1944,Z1944⟩,⟨(R u53 Z2761 53),Z6734,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3791,Z7392,Z3791,Z3791⟩⟩,⟨⟨Z917,(R (R Z5170 u86 86) u126 126),Z917,Z917⟩,⟨(R u108 Z2176 108),Z5836,(R u108 Z2176 108),(R u108 Z2176 108)⟩,⟨(R u121 Z2945 121),Z6914,(R u121 Z2945 121),(R u121 Z2945 121)⟩,⟨(R Z4170 u86 86),Z7546,(R Z4170 u86 86),(R Z4170 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z4500,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1379,Z5448,Z1379,Z1379⟩,⟨(R u15 Z2420 15),(R Z6197 u31 31),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3359,(R Z7074 u80 80),Z3359,Z3359⟩⟩,⟨⟨(R u4 Z341 4),Z4601,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1799,Z5676,Z1799,Z1799⟩,⟨Z2690,Z6470,Z2690,Z2690⟩,⟨Z3641,Z7244,Z3641,Z3641⟩⟩,⟨⟨(R u29 (R u15 Z611 15) 29),Z4720,(R u29 (R u15 Z611 15) 29),(R u29 (R u15 Z611 15) 29)⟩,⟨Z1984,(R Z5766 u126 126),Z1984,Z1984⟩,⟨(R u53 (R u23 Z2821 23) 53),(R Z6780 u80 80),(R u53 (R u23 Z2821 23) 53),(R u53 (R u23 Z2821 23) 53)⟩,⟨Z3839,(R (R Z7425 u31 31) u80 80),Z3839,Z3839⟩⟩,⟨⟨(R u4 Z976 4),(R (R Z5192 u86 86) u126 126),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u108 Z2221 108),(R Z5868 u126 126),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z2999,(R Z6938 u80 80),Z2999,Z2999⟩,⟨(R (R Z4272 u90 90) u103 103),(R Z7601 u31 31),(R (R Z4272 u90 90) u103 103),(R (R Z4272 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4520 u103 103),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1420 u32 32),Z5470,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6266,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3471,Z7148,Z3471,Z3471⟩⟩,⟨⟨(R u1 Z392 1),Z4628,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u68 Z1854 68),Z5699,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2713,(R Z6588 u31 31),Z2713,Z2713⟩,⟨Z3710,Z7276,Z3710,Z3710⟩⟩,⟨⟨(R u15 Z706 15),(R Z5096 u86 86),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R u112 Z2070 112),(R Z5788 u126 126),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2898,Z6827,Z2898,Z2898⟩,⟨Z3880,(R (R Z7459 u31 31) u80 80),Z3880,Z3880⟩⟩,⟨⟨(R u68 Z1013 68),(R Z5359 u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u112 (R u108 Z2281 108) 112),Z6006,(R u112 (R u108 Z2281 108) 112),(R u112 (R u108 Z2281 108) 112)⟩,⟨(R u121 Z3037 121),Z6971,(R u121 Z3037 121),(R u121 Z3037 121)⟩,⟨(R Z4309 u90 90),Z7670,(R Z4309 u90 90),(R Z4309 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4353,(R Z7776 u31 31),(R u65 Z20 65)⟩,⟨(R u23 Z1192 23),(R Z5385 u90 90),(R u23 Z1192 23),(R u23 Z1192 23)⟩,⟨Z2347,Z6074,Z2347,Z2347⟩,⟨Z3211,Z7013,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z207 65),(R Z4550 u103 103),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R (R u96 (R Z1657 u80 80) 96) u128 128),Z5499,(R (R u96 (R Z1657 u80 80) 96) u128 128),(R (R u96 (R Z1657 u80 80) 96) u128 128)⟩,⟨Z2613,(R Z6368 u31 31),Z2613,Z2613⟩,⟨Z3548,(R (R Z7193 u31 31) u80 80),Z3548,Z3548⟩⟩,⟨⟨(R u78 Z473 78),Z4682,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1924,(R Z5727 u103 103),Z1924,Z1924⟩,⟨(R u117 Z2748 117),Z6694,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3756,Z7337,Z3756,Z3756⟩⟩,⟨⟨Z877,(R (R Z5155 u86 86) u126 126),Z877,Z877⟩,⟨Z2154,Z5824,Z2154,Z2154⟩,⟨(R u121 Z2931 121),Z6898,(R u121 Z2931 121),(R u121 Z2931 121)⟩,⟨(R Z4130 u86 86),Z7510,(R Z4130 u86 86),(R Z4130 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4472 u103 103),Z7849,(R u4 (R u1 Z36 1) 4)⟩,⟨(R Z1310 u30 30),(R (R Z5410 u90 90) u126 126),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨(R u112 (R u78 Z2387 78) 112),Z6146,(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩,⟨Z3321,Z7050,Z3321,Z3321⟩⟩,⟨⟨Z281,(R Z4581 u126 126),Z281,Z281⟩,⟨Z1752,(R Z5662 u103 103),Z1752,Z1752⟩,⟨Z2670,Z6434,Z2670,Z2670⟩,⟨Z3586,Z7220,Z3586,Z3586⟩⟩,⟨⟨(R u4 Z551 4),Z4705,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1961,(R (R Z5750 u103 103) u126 126),Z1961,Z1961⟩,⟨(R u117 Z2782 117),(R Z6749 u80 80),(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3801,(R (R Z7402 u31 31) u80 80),Z3801,Z3801⟩⟩,⟨⟨Z941,(R Z5180 u86 86),Z941,Z941⟩,⟨Z2187,(R Z5855 u126 126),Z2187,Z2187⟩,⟨(R u57 Z2949 57),Z6921,(R u57 Z2949 57),(R u57 Z2949 57)⟩,⟨(R Z4178 u86 86),Z7554,(R Z4178 u86 86),(R Z4178 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4505 u126 126),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1389,(R Z5452 u126 126),Z1389,Z1389⟩,⟨(R u112 Z2433 112),Z6210,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3380,(R Z7079 u80 80),Z3380,Z3380⟩⟩,⟨⟨(R u4 Z351 4),Z4606,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1816 u103 103),Z5681,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2694,Z6484,Z2694,Z2694⟩,⟨Z3675,(R Z7258 u31 31),Z3675,Z3675⟩⟩,⟨⟨(R u78 Z632 78),Z4725,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1998,Z5776,Z1998,Z1998⟩,⟨(R u117 Z2843 117),(R Z6785 u80 80),(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3860,(R Z7432 u80 80),Z3860,Z3860⟩⟩,⟨⟨(R u4 Z984 4),(R Z5318 u90 90),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z2228,(R Z5872 u126 126),Z2228,Z2228⟩,⟨(R u57 Z3003 57),(R Z6943 u80 80),(R u57 Z3003 57),(R u57 Z3003 57)⟩,⟨(R Z4278 u90 90),Z7636,(R Z4278 u90 90),(R Z4278 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4529 u103 103),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1429,Z5475,Z1429,Z1429⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6294 u80 80),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3489,Z7156,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z418 65),Z4634,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u108 (R u68 Z1862 68) 108),(R Z5703 u126 126),(R u108 (R u68 Z1862 68) 108),(R u108 (R u68 Z1862 68) 108)⟩,⟨Z2717,Z6602,Z2717,Z2717⟩,⟨Z3718,Z7287,Z3718,Z3718⟩⟩,⟨⟨(R u15 Z712 15),(R Z5128 u86 86),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨(R u112 Z2076 112),Z5793,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R Z2907 u128 128),Z6836,(R Z2907 u128 128),(R Z2907 u128 128)⟩,⟨Z3884,(R Z7471 u80 80),Z3884,Z3884⟩⟩,⟨⟨(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R Z5363 u90 90) u103 103),(R (R (R Z1070 u86 86) u87 87) u93 93),(R (R (R Z1070 u86 86) u87 87) u93 93)⟩,⟨(R u108 Z2292 108),Z6030,(R u108 Z2292 108),(R u108 Z2292 108)⟩,⟨(R u121 Z3041 121),Z6979,(R u121 Z3041 121),(R u121 Z3041 121)⟩,⟨Z4324,Z7676,Z4324,Z4324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4357,(R Z7785 u31 31),(R u65 Z24 65)⟩,⟨(R (R Z1231 u86 86) u87 87),(R Z5389 u90 90),(R (R Z1231 u86 86) u87 87),(R (R Z1231 u86 86) u87 87)⟩,⟨Z2356,Z6090,Z2356,Z2356⟩,⟨Z3257,Z7019,Z3257,Z3257⟩⟩,⟨⟨(R u65 Z214 65),Z4565,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u65 Z1694 65),Z5503,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2639,Z6378,Z2639,Z2639⟩,⟨Z3566,(R Z7198 u80 80),Z3566,Z3566⟩⟩,⟨⟨(R u15 Z499 15),Z4689,(R u15 Z499 15),(R u15 Z499 15)⟩,⟨Z1931,(R Z5731 u103 103),Z1931,Z1931⟩,⟨Z2753,Z6717,Z2753,Z2753⟩,⟨Z3778,Z7346,Z3778,Z3778⟩⟩,⟨⟨Z887,(R Z5160 u86 86),Z887,Z887⟩,⟨(R Z2162 u44 44),Z5828,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u121 Z2935 121),Z6904,(R u121 Z2935 121),(R u121 Z2935 121)⟩,⟨(R (R Z4148 u86 86) u103 103),Z7516,(R (R Z4148 u86 86) u103 103),(R (R Z4148 u86 86) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4482,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R Z1363 u31 31),(R Z5414 u90 90),(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨Z2412,Z6170,Z2412,Z2412⟩,⟨Z3337,Z7061,Z3337,Z3337⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z4586,(R (R Z329 u79 79) u103 103),(R (R Z329 u79 79) u103 103)⟩,⟨Z1762,Z5667,Z1762,Z1762⟩,⟨Z2674,Z6442,Z2674,Z2674⟩,⟨Z3594,(R Z7229 u31 31),Z3594,Z3594⟩⟩,⟨⟨(R u4 Z563 4),Z4711,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1972,Z5757,Z1972,Z1972⟩,⟨(R u53 Z2807 53),Z6756,(R u53 Z2807 53),(R u53 Z2807 53)⟩,⟨Z3808,(R Z7407 u80 80),Z3808,Z3808⟩⟩,⟨⟨Z958,(R Z5184 u86 86),Z958,Z958⟩,⟨Z2207,(R Z5860 u126 126),Z2207,Z2207⟩,⟨(R u57 Z2953 57),Z6926,(R u57 Z2953 57),(R u57 Z2953 57)⟩,⟨(R Z4185 u86 86),Z7572,(R Z4185 u86 86),(R Z4185 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z4510,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1393,(R Z5458 u103 103),Z1393,Z1393⟩,⟨(R u112 Z2482 112),Z6226,(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3417,(R Z7098 u31 31),Z3417,Z3417⟩⟩,⟨⟨(R u68 Z366 68),Z4612,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u4 Z1825 4),(R Z5685 u126 126),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2701,(R Z6500 u31 31),Z2701,Z2701⟩,⟨Z3686,(R Z7263 u31 31),Z3686,Z3686⟩⟩,⟨⟨(R u78 Z685 78),(R Z4730 u126 126),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z2030,Z5780,Z2030,Z2030⟩,⟨(R u64 Z2877 64),Z6798,(R u64 Z2877 64),(R u64 Z2877 64)⟩,⟨Z3868,(R Z7438 u80 80),Z3868,Z3868⟩⟩,⟨⟨(R u4 Z990 4),(R Z5323 u90 90),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u108 Z2271 108),Z5962,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u57 Z3013 57),Z6948,(R u57 Z3013 57),(R u57 Z3013 57)⟩,⟨(R Z4293 u90 90),(R Z7656 u31 31),(R Z4293 u90 90),(R Z4293 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4534 u103 103),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1444 u90 90),Z5480,(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2582,(R (R Z6314 u31 31) u80 80),Z2582,Z2582⟩,⟨Z3505,Z7176,Z3505,Z3505⟩⟩,⟨⟨(R u65 Z427 65),(R Z4641 u126 126),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u53 Z1874 53),(R Z5707 u126 126),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2726 53),Z6622,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3724,(R (R Z7298 u31 31) u80 80),Z3724,Z3724⟩⟩,⟨⟨(R u15 Z720 15),(R Z5134 u86 86),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨(R u57 Z2089 57),Z5803,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R Z2911 u128 128),Z6872,(R Z2911 u128 128),(R Z2911 u128 128)⟩,⟨Z3889,(R Z7483 u80 80),Z3889,Z3889⟩⟩,⟨⟨(R Z1099 u21 21),(R (R Z5370 u90 90) u103 103),(R Z1099 u21 21),(R Z1099 u21 21)⟩,⟨(R Z2318 u61 61),Z6038,(R Z2318 u61 61),(R Z2318 u61 61)⟩,⟨(R Z3076 u44 44),Z6986,(R Z3076 u44 44),(R Z3076 u44 44)⟩,⟨Z4329,(R Z7703 u31 31),Z4329,Z4329⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4338,Z7712,(R u1 Z9 1)⟩,⟨(R (R u23 (R Z1153 u21 21) 23) u31 31),(R Z5376 u90 90),(R (R u23 (R Z1153 u21 21) 23) u31 31),(R (R u23 (R Z1153 u21 21) 23) u31 31)⟩,⟨Z2332,Z6052,Z2332,Z2332⟩,⟨(R u108 Z3098 108),(R Z7003 u31 31),(R u108 Z3098 108),(R u108 Z3098 108)⟩⟩,⟨⟨(R u68 Z173 68),(R Z4541 u103 103),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R (R (R u29 (R Z1473 u21 21) 29) u31 31) u61 61),(R Z5486 u126 126),(R (R (R u29 (R Z1473 u21 21) 29) u31 31) u61 61),(R (R (R u29 (R Z1473 u21 21) 29) u31 31) u61 61)⟩,⟨Z2601,(R Z6338 u80 80),Z2601,Z2601⟩,⟨Z3534,Z7182,Z3534,Z3534⟩⟩,⟨⟨Z440,Z4673,Z440,Z440⟩,⟨(R u53 Z1891 53),(R Z5717 u103 103),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2739 117),Z6658,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3739,(R Z7304 u80 80),Z3739,Z3739⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5144 u86 86) u103 103),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u121 Z2115 121),(R Z5809 u126 126),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2921 57),(R Z6886 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩,⟨Z3954,Z7494,Z3954,Z3954⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4362 u126 126),Z7805,(R u65 Z29 65)⟩,⟨(R u121 Z1276 121),(R Z5396 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 Z2375 112),(R Z6110 u80 80),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨(R u64 Z3265 64),Z7032,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R Z249 u14 14),Z4572,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1724,(R Z5508 u126 126),Z1724,Z1724⟩,⟨Z2662,Z6406,Z2662,Z2662⟩,⟨Z3575,Z7209,Z3575,Z3575⟩⟩,⟨⟨(R Z540 u79 79),Z4696,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1939,(R Z5743 u103 103),Z1939,Z1939⟩,⟨(R u53 Z2758 53),Z6725,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3786,(R Z7368 u31 31),Z3786,Z3786⟩⟩,⟨⟨(R Z914 u90 90),(R Z5166 u86 86),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R u108 Z2173 108),(R Z5833 u126 126),(R u108 Z2173 108),(R u108 Z2173 108)⟩,⟨(R u121 Z2942 121),Z6910,(R u121 Z2942 121),(R u121 Z2942 121)⟩,⟨(R Z4158 u86 86),Z7542,(R Z4158 u86 86),(R Z4158 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z4494,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1373,Z5444,Z1373,Z1373⟩,⟨(R u15 Z2417 15),Z6186,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3353,(R Z7070 u80 80),Z3353,Z3353⟩⟩,⟨⟨(R u4 Z335 4),Z4597,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1782,Z5672,Z1782,Z1782⟩,⟨Z2680,Z6462,Z2680,Z2680⟩,⟨Z3635,(R Z7239 u31 31),Z3635,Z3635⟩⟩,⟨⟨(R u108 (R u68 Z587 68) 108),Z4717,(R u108 (R u68 Z587 68) 108),(R u108 (R u68 Z587 68) 108)⟩,⟨Z1978,Z5763,Z1978,Z1978⟩,⟨(R u53 Z2818 53),Z6762,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3833,(R Z7417 u80 80),Z3833,Z3833⟩⟩,⟨⟨(R Z969 u87 87),(R Z5189 u86 86),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u108 Z2216 108),Z5865,(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨(R u121 Z2975 121),(R Z6934 u80 80),(R u121 Z2975 121),(R u121 Z2975 121)⟩,⟨(R Z4266 u90 90),Z7586,(R Z4266 u90 90),(R Z4266 u90 90)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z4516 u103 103),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R Z1415 u32 32),Z5465,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6250,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3465,Z7124,Z3465,Z3465⟩⟩,⟨⟨(R Z384 u80 80),Z4620,(R Z384 u80 80),(R Z384 u80 80)⟩,⟨(R u68 Z1848 68),(R Z5696 u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2707,Z6522,Z2707,Z2707⟩,⟨Z3696,Z7272,Z3696,Z3696⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),(R (R Z5085 u86 86) u90 90),(R u94 (R u78 Z697 78) 94),(R u94 (R u78 Z697 78) 94)⟩,⟨(R Z2056 u48 48),Z5785,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨Z2892,Z6823,Z2892,Z2892⟩,⟨Z3877,(R (R Z7455 u31 31) u80 80),Z3877,Z3877⟩⟩,⟨⟨(R u68 Z1008 68),(R Z5354 u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u108 Z2278 108),(R Z5996 u31 31),(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u121 Z3028 121),Z6957,(R u121 Z3028 121),(R u121 Z3028 121)⟩,⟨(R Z4304 u90 90),Z7664,(R Z4304 u90 90),(R Z4304 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4349,Z7720,(R u1 Z15 1)⟩,⟨(R u23 Z1185 23),(R (R Z5380 u90 90) u126 126),(R u23 Z1185 23),(R u23 Z1185 23)⟩,⟨Z2344,(R Z6065 u31 31),Z2344,Z2344⟩,⟨(R u64 Z3170 64),Z7009,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u1 Z180 1),(R (R Z4546 u103 103) u126 126),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5496,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨Z2609,Z6354,Z2609,Z2609⟩,⟨Z3540,(R Z7189 u80 80),Z3540,Z3540⟩⟩,⟨⟨Z464,Z4678,Z464,Z464⟩,⟨(R u117 Z1914 117),(R Z5722 u103 103),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2744 117),Z6689,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3746,Z7317,Z3746,Z3746⟩⟩,⟨⟨(R u65 Z851 65),(R Z5149 u86 86),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2131,(R Z5814 u126 126),Z2131,Z2131⟩,⟨(R u57 Z2928 57),(R Z6892 u31 31),(R u57 Z2928 57),(R u57 Z2928 57)⟩,⟨Z3970,Z7505,Z3970,Z3970⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4368,Z7830,(R u65 Z33 65)⟩,⟨Z1302,(R Z5407 u90 90),Z1302,Z1302⟩,⟨(R u78 Z2381 78),Z6126,(R u78 Z2381 78),(R u78 Z2381 78)⟩,⟨(R u64 (R (R Z3287 u32 32) u48 48) 64),Z7042,(R u64 (R (R Z3287 u32 32) u48 48) 64),(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u78 Z263 78),Z4577,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1735,(R Z5659 u103 103),Z1735,Z1735⟩,⟨Z2667,Z6422,Z2667,Z2667⟩,⟨Z3582,Z7215,Z3582,Z3582⟩⟩,⟨⟨(R Z545 u79 79),(R Z4701 u126 126),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1945,(R Z5747 u103 103),Z1945,Z1945⟩,⟨(R u53 Z2762 53),Z6740,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3792,Z7395,Z3792,Z3792⟩⟩,⟨⟨(R u23 Z924 23),(R Z5171 u86 86),(R u23 Z924 23),(R u23 Z924 23)⟩,⟨(R u108 Z2177 108),(R Z5837 u126 126),(R u108 Z2177 108),(R u108 Z2177 108)⟩,⟨Z2946,Z6915,Z2946,Z2946⟩,⟨(R Z4172 u86 86),Z7548,(R Z4172 u86 86),(R Z4172 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z4501,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1384,Z5449,Z1384,Z1384⟩,⟨(R u15 Z2421 15),(R Z6200 u31 31),(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3373,(R Z7075 u80 80),Z3373,Z3373⟩⟩,⟨⟨(R u4 Z345 4),Z4602,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1813 u103 103),Z5677,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2691,Z6472,Z2691,Z2691⟩,⟨Z3645,Z7245,Z3645,Z3645⟩⟩,⟨⟨(R u15 Z612 15),(R Z4721 u126 126),(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1986,Z5767,Z1986,Z1986⟩,⟨(R u53 (R u23 Z2822 23) 53),(R Z6781 u80 80),(R u53 (R u23 Z2822 23) 53),(R u53 (R u23 Z2822 23) 53)⟩,⟨Z3841,(R Z7428 u80 80),Z3841,Z3841⟩⟩,⟨⟨(R u4 Z978 4),(R Z5315 u90 90),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u108 Z2222 108),(R Z5869 u126 126),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨(R u57 Z3000 57),(R Z6939 u80 80),(R u57 Z3000 57),(R u57 Z3000 57)⟩,⟨(R Z4273 u90 90),Z7612,(R Z4273 u90 90),(R Z4273 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4521 u103 103),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u96 Z1425 96),(R Z5471 u126 126),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6270,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3472,Z7150,Z3472,Z3472⟩⟩,⟨⟨(R u1 Z395 1),Z4629,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u68 Z1857 68),(R Z5700 u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2714,(R Z6592 u31 31),Z2714,Z2714⟩,⟨Z3712,Z7279,Z3712,Z3712⟩⟩,⟨⟨(R u15 Z707 15),(R Z5098 u86 86),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨(R u112 Z2071 112),Z5790,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2901,Z6831,Z2901,Z2901⟩,⟨Z3881,(R Z7462 u80 80),Z3881,Z3881⟩⟩,⟨⟨(R u68 Z1015 68),(R Z5360 u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u108 Z2284 108),Z6014,(R u108 Z2284 108),(R u108 Z2284 108)⟩,⟨(R u121 Z3038 121),(R Z6973 u31 31),(R u121 Z3038 121),(R u121 Z3038 121)⟩,⟨(R Z4310 u90 90),Z7671,(R Z4310 u90 90),(R Z4310 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4354,(R Z7779 u31 31),(R u65 Z21 65)⟩,⟨(R Z1208 u32 32),(R Z5386 u90 90),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2348,Z6076,Z2348,Z2348⟩,⟨(R u64 Z3216 64),Z7014,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4552 u103 103),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u1 Z1663 1),Z5500,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6370,Z2623,Z2623⟩,⟨Z3550,(R Z7194 u80 80),Z3550,Z3550⟩⟩,⟨⟨(R u78 Z479 78),(R Z4685 u126 126),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1926,(R Z5728 u103 103),Z1926,Z1926⟩,⟨(R u117 Z2749 117),Z6702,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3763,Z7340,Z3763,Z3763⟩⟩,⟨⟨Z879,(R Z5156 u86 86),Z879,Z879⟩,⟨(R Z2157 u44 44),Z5825,(R Z2157 u44 44),(R Z2157 u44 44)⟩,⟨(R u121 Z2932 121),Z6901,(R u121 Z2932 121),(R u121 Z2932 121)⟩,⟨(R Z4142 u86 86),(R Z7513 u31 31),(R Z4142 u86 86),(R Z4142 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z4474,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z1313 u30 30),(R Z5411 u90 90),(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6154,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3325,(R Z7053 u80 80),Z3325,Z3325⟩⟩,⟨⟨(R u23 (R u15 Z289 15) 23),(R Z4582 u126 126),(R u23 (R u15 Z289 15) 23),(R u23 (R u15 Z289 15) 23)⟩,⟨Z1755,Z5663,Z1755,Z1755⟩,⟨Z2671,Z6438,Z2671,Z2671⟩,⟨Z3589,Z7221,Z3589,Z3589⟩⟩,⟨⟨(R u4 Z554 4),Z4706,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1963,(R Z5751 u103 103),Z1963,Z1963⟩,⟨(R u117 Z2785 117),Z6750,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3803,(R Z7403 u80 80),Z3803,Z3803⟩⟩,⟨⟨Z945,(R (R Z5181 u86 86) u126 126),Z945,Z945⟩,⟨Z2189,Z5856,Z2189,Z2189⟩,⟨(R u57 Z2950 57),(R Z6923 u31 31),(R u57 Z2950 57),(R u57 Z2950 57)⟩,⟨(R (R Z4181 u86 86) u126 126),Z7562,(R (R Z4181 u86 86) u126 126),(R (R Z4181 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4506 u126 126),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1390,Z5453,Z1390,Z1390⟩,⟨Z2439,Z6217,Z2439,Z2439⟩,⟨Z3412,Z7087,Z3412,Z3412⟩⟩,⟨⟨(R u4 Z352 4),Z4607,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1817 u103 103),Z5682,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2697,Z6486,Z2697,Z2697⟩,⟨Z3682,(R Z7259 u31 31),Z3682,Z3682⟩⟩,⟨⟨(R u78 Z634 78),Z4726,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z2001,(R Z5777 u126 126),Z2001,Z2001⟩,⟨(R (R Z2857 u87 87) u103 103),(R Z6787 u80 80),(R (R Z2857 u87 87) u103 103),(R (R Z2857 u87 87) u103 103)⟩,⟨Z3861,(R (R Z7435 u31 31) u80 80),Z3861,Z3861⟩⟩,⟨⟨(R u4 Z986 4),(R Z5319 u90 90),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z2232,Z5953,Z2232,Z2232⟩,⟨(R u57 Z3010 57),(R Z6944 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩,⟨(R Z4282 u90 90),Z7637,(R Z4282 u90 90),(R Z4282 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4530 u103 103),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1430,Z5477,Z1430,Z1430⟩,⟨Z2560,(R Z6298 u80 80),Z2560,Z2560⟩,⟨Z3491,Z7159,Z3491,Z3491⟩⟩,⟨⟨(R u65 Z421 65),Z4637,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u68 Z1863 68),Z5704,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2718,Z6606,Z2718,Z2718⟩,⟨Z3719,Z7290,Z3719,Z3719⟩⟩,⟨⟨(R u15 Z714 15),(R Z5129 u86 86),(R u15 Z714 15),(R u15 Z714 15)⟩,⟨(R Z2079 u103 103),(R Z5794 u126 126),(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2908,Z6856,Z2908,Z2908⟩,⟨Z3885,(R Z7472 u80 80),Z3885,Z3885⟩⟩,⟨⟨Z1088,(R (R Z5364 u90 90) u103 103),Z1088,Z1088⟩,⟨Z2295,Z6033,Z2295,Z2295⟩,⟨Z3052,Z6980,Z3052,Z3052⟩,⟨(R Z4325 u103 103),Z7682,(R Z4325 u103 103),(R Z4325 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4358,Z7797,(R u65 Z25 65)⟩,⟨Z1235,(R Z5391 u90 90),Z1235,Z1235⟩,⟨Z2365,Z6092,Z2365,Z2365⟩,⟨(R Z3258 u128 128),Z7020,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u65 Z218 65),Z4566,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u65 Z1698 65),(R Z5504 u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,Z6386,Z2646,Z2646⟩,⟨Z3568,(R Z7199 u80 80),Z3568,Z3568⟩⟩,⟨⟨(R u15 Z500 15),Z4690,(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1933,(R Z5738 u103 103),Z1933,Z1933⟩,⟨(R u53 Z2754 53),Z6719,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3780,Z7347,Z3780,Z3780⟩⟩,⟨⟨Z888,(R Z5161 u86 86),Z888,Z888⟩,⟨(R u108 Z2163 108),Z5829,(R u108 Z2163 108),(R u108 Z2163 108)⟩,⟨(R u121 Z2936 121),Z6905,(R u121 Z2936 121),(R u121 Z2936 121)⟩,⟨(R Z4149 u86 86),Z7518,(R Z4149 u86 86),(R Z4149 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z4484,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R Z1364 u31 31),(R (R Z5415 u90 90) u126 126),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2413,(R Z6174 u80 80),Z2413,Z2413⟩,⟨Z3339,Z7062,Z3339,Z3339⟩⟩,⟨⟨(R (R Z330 u87 87) u103 103),Z4587,(R (R Z330 u87 87) u103 103),(R (R Z330 u87 87) u103 103)⟩,⟨Z1764,Z5668,Z1764,Z1764⟩,⟨Z2675,Z6449,Z2675,Z2675⟩,⟨Z3595,Z7232,Z3595,Z3595⟩⟩,⟨⟨(R u68 Z574 68),(R Z4713 u126 126),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1973,Z5758,Z1973,Z1973⟩,⟨(R u53 Z2808 53),Z6757,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3809,(R Z7408 u80 80),Z3809,Z3809⟩⟩,⟨⟨(R Z964 u87 87),(R (R Z5185 u86 86) u126 126),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R Z2210 u44 44),Z5861,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R u57 Z2954 57),Z6928,(R u57 Z2954 57),(R u57 Z2954 57)⟩,⟨(R Z4186 u86 86),Z7576,(R Z4186 u86 86),(R Z4186 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z4511,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1394,(R Z5460 u103 103),Z1394,Z1394⟩,⟨(R u112 (R u108 Z2485 108) 112),(R Z6234 u80 80),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3418,Z7100,Z3418,Z3418⟩⟩,⟨⟨(R u68 Z367 68),(R Z4613 u126 126),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u4 Z1828 4),Z5686,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2703,Z6502,Z2703,Z2703⟩,⟨Z3688,Z7265,Z3688,Z3688⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R Z4731 u126 126),(R u94 (R u78 Z686 78) 94),(R u94 (R u78 Z686 78) 94)⟩,⟨Z2033,(R Z5781 u126 126),Z2033,Z2033⟩,⟨Z2878,Z6803,Z2878,Z2878⟩,⟨Z3873,(R Z7440 u80 80),Z3873,Z3873⟩⟩,⟨⟨(R u68 Z999 68),(R Z5324 u90 90),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u108 Z2272 108),(R Z5970 u80 80),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u57 Z3014 57),(R Z6950 u31 31),(R u57 Z3014 57),(R u57 Z3014 57)⟩,⟨(R Z4294 u90 90),(R Z7657 u31 31),(R Z4294 u90 90),(R Z4294 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4536 u103 103),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R (R (R u29 (R Z1469 u21 21) 29) u30 30) u31 31) u61 61),Z5482,(R (R (R (R u29 (R Z1469 u21 21) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1469 u21 21) 29) u30 30) u31 31) u61 61)⟩,⟨Z2585,(R Z6318 u80 80),Z2585,Z2585⟩,⟨Z3527,Z7177,Z3527,Z3527⟩⟩,⟨⟨(R u65 Z428 65),(R Z4642 u126 126),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u53 Z1879 53),(R Z5709 u103 103),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2731 53),Z6630,(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3733,(R Z7299 u80 80),Z3733,Z3733⟩⟩,⟨⟨(R u15 Z723 15),(R Z5135 u86 86),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨(R u57 Z2095 57),Z5804,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2914 57),Z6879,(R u57 Z2914 57),(R u57 Z2914 57)⟩,⟨Z3891,(R Z7484 u80 80),Z3891,Z3891⟩⟩,⟨⟨(R (R Z1100 u21 21) u30 30),(R (R (R Z5371 u90 90) u103 103) u126 126),(R (R Z1100 u21 21) u30 30),(R (R Z1100 u21 21) u30 30)⟩,⟨(R Z2319 u61 61),(R Z6041 u80 80),(R Z2319 u61 61),(R Z2319 u61 61)⟩,⟨(R u108 Z3086 108),Z6989,(R u108 Z3086 108),(R u108 Z3086 108)⟩,⟨Z4330,Z7706,Z4330,Z4330⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4340,Z7714,(R u1 Z11 1)⟩,⟨(R (R u23 (R Z1155 u21 21) 23) u31 31),(R Z5377 u90 90),(R (R u23 (R Z1155 u21 21) 23) u31 31),(R (R u23 (R Z1155 u21 21) 23) u31 31)⟩,⟨Z2334,Z6053,Z2334,Z2334⟩,⟨(R Z3100 u128 128),(R Z7005 u31 31),(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R u68 Z174 68),(R Z4542 u103 103),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u96 Z1586 96),Z5487,(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2602,(R Z6340 u80 80),Z2602,Z2602⟩,⟨Z3536,Z7184,Z3536,Z3536⟩⟩,⟨⟨Z456,Z4674,Z456,Z456⟩,⟨(R u117 Z1903 117),(R Z5719 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2740 117),Z6662,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3741,(R Z7305 u80 80),Z3741,Z3741⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z5145 u86 86) u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u121 Z2121 121),Z5811,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),Z6887,(R u57 Z2922 57),(R u57 Z2922 57)⟩,⟨Z3963,Z7499,Z3963,Z3963⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4364 u126 126),Z7806,(R u65 Z30 65)⟩,⟨(R u121 Z1277 121),(R Z5403 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 Z2376 112),Z6114,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨(R u64 Z3266 64),Z7034,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R Z250 u14 14),Z4573,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1726,(R Z5653 u103 103),Z1726,Z1726⟩,⟨Z2663,(R Z6414 u31 31),Z2663,Z2663⟩,⟨Z3577,Z7211,Z3577,Z3577⟩⟩,⟨⟨(R Z541 u79 79),Z4697,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1942,(R Z5744 u103 103),Z1942,Z1942⟩,⟨(R u53 Z2759 53),Z6728,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3787,Z7380,Z3787,Z3787⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z5168 u86 86),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨(R u108 Z2174 108),Z5834,(R u108 Z2174 108),(R u108 Z2174 108)⟩,⟨(R u121 Z2943 121),Z6911,(R u121 Z2943 121),(R u121 Z2943 121)⟩,⟨(R Z4166 u86 86),Z7543,(R Z4166 u86 86),(R Z4166 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z4496,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1375,Z5445,Z1375,Z1375⟩,⟨Z2418,Z6188,Z2418,Z2418⟩,⟨Z3355,(R Z7071 u80 80),Z3355,Z3355⟩⟩,⟨⟨(R u4 Z339 4),Z4598,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1789,Z5674,Z1789,Z1789⟩,⟨Z2683,Z6466,Z2683,Z2683⟩,⟨Z3637,Z7241,Z3637,Z3637⟩⟩,⟨⟨(R u108 (R u68 Z592 68) 108),Z4718,(R u108 (R u68 Z592 68) 108),(R u108 (R u68 Z592 68) 108)⟩,⟨Z1981,Z5764,Z1981,Z1981⟩,⟨(R u53 (R u23 Z2819 23) 53),Z6773,(R u53 (R u23 Z2819 23) 53),(R u53 (R u23 Z2819 23) 53)⟩,⟨Z3835,(R Z7421 u80 80),Z3835,Z3835⟩⟩,⟨⟨Z970,(R (R Z5190 u86 86) u126 126),Z970,Z970⟩,⟨(R u108 Z2219 108),(R Z5866 u126 126),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨(R u121 Z2980 121),(R Z6935 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩,⟨(R (R Z4269 u90 90) u103 103),(R Z7598 u31 31),(R (R Z4269 u90 90) u103 103),(R (R Z4269 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4517 u103 103),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1418,Z5467,Z1418,Z1418⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6260 u31 31),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3467,(R Z7143 u31 31),Z3467,Z3467⟩⟩,⟨⟨Z387,Z4625,Z387,Z387⟩,⟨(R u68 Z1851 68),Z5697,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2709,Z6526,Z2709,Z2709⟩,⟨Z3707,Z7274,Z3707,Z3707⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),(R (R (R Z5086 u86 86) u90 90) u126 126),(R u94 (R u78 Z698 78) 94),(R u94 (R u78 Z698 78) 94)⟩,⟨(R u112 Z2067 112),(R Z5786 u126 126),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2895,Z6825,Z2895,Z2895⟩,⟨Z3878,(R (R Z7457 u31 31) u80 80),Z3878,Z3878⟩⟩,⟨⟨(R u68 Z1010 68),(R Z5355 u90 90),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u112 (R u108 Z2279 108) 112),Z5998,(R u112 (R u108 Z2279 108) 112),(R u112 (R u108 Z2279 108) 112)⟩,⟨(R u121 Z3029 121),(R Z6962 u31 31),(R u121 Z3029 121),(R u121 Z3029 121)⟩,⟨(R (R Z4306 u90 90) u126 126),Z7665,(R (R Z4306 u90 90) u126 126),(R (R Z4306 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4350,Z7721,(R u1 Z16 1)⟩,⟨(R u23 Z1186 23),(R Z5381 u90 90),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨Z2345,(R Z6068 u31 31),Z2345,Z2345⟩,⟨(R u64 Z3172 64),Z7010,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u65 Z202 65),(R (R Z4548 u103 103) u126 126),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1637 96),(R Z5497 u126 126),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2610,Z6358,Z2610,Z2610⟩,⟨Z3543,(R Z7190 u80 80),Z3543,Z3543⟩⟩,⟨⟨(R Z465 u14 14),Z4680,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨(R u117 Z1917 117),(R (R Z5723 u103 103) u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2745 117),Z6690,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3747,(R Z7323 u31 31),Z3747,Z3747⟩⟩,⟨⟨Z859,(R Z5151 u86 86),Z859,Z859⟩,⟨Z2136,Z5815,Z2136,Z2136⟩,⟨(R (R u57 Z2929 57) u61 61),Z6894,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩,⟨(R (R Z4126 u86 86) u90 90),Z7506,(R (R Z4126 u86 86) u90 90),(R (R Z4126 u86 86) u90 90)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4469 u103 103),Z7838,(R u65 Z34 65)⟩,⟨Z1304,(R Z5408 u90 90),Z1304,Z1304⟩,⟨(R u78 Z2383 78),Z6138,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R u64 (R (R Z3288 u32 32) u48 48) 64),(R Z7044 u31 31),(R u64 (R (R Z3288 u32 32) u48 48) 64),(R u64 (R (R Z3288 u32 32) u48 48) 64)⟩⟩,⟨⟨(R u78 Z269 78),Z4578,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1746,(R Z5660 u103 103),Z1746,Z1746⟩,⟨Z2668,Z6424,Z2668,Z2668⟩,⟨Z3583,Z7216,Z3583,Z3583⟩⟩,⟨⟨Z546,(R Z4702 u126 126),Z546,Z546⟩,⟨Z1947,(R (R Z5748 u103 103) u126 126),Z1947,Z1947⟩,⟨(R u53 Z2763 53),Z6741,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3795,(R Z7399 u80 80),Z3795,Z3795⟩⟩,⟨⟨(R u23 Z930 23),(R Z5178 u86 86),(R u23 Z930 23),(R u23 Z930 23)⟩,⟨(R u108 Z2178 108),Z5853,(R u108 Z2178 108),(R u108 Z2178 108)⟩,⟨(R u57 Z2947 57),(R Z6917 u80 80),(R u57 Z2947 57),(R u57 Z2947 57)⟩,⟨(R Z4174 u86 86),Z7550,(R Z4174 u86 86),(R Z4174 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z4502,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1386,Z5450,Z1386,Z1386⟩,⟨(R u112 Z2428 112),Z6202,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3375,(R Z7076 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z346 4),Z4604,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1814 u103 103),(R Z5678 u126 126),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2692,Z6478,Z2692,Z2692⟩,⟨Z3649,Z7246,Z3649,Z3649⟩⟩,⟨⟨(R u29 (R u15 Z613 15) 29),(R Z4722 u126 126),(R u29 (R u15 Z613 15) 29),(R u29 (R u15 Z613 15) 29)⟩,⟨Z1990,Z5774,Z1990,Z1990⟩,⟨(R u117 Z2833 117),(R Z6782 u80 80),(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3854,(R Z7430 u80 80),Z3854,Z3854⟩⟩,⟨⟨(R u4 Z980 4),(R (R Z5316 u90 90) u103 103),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u108 Z2224 108),Z5870,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨(R u57 Z3001 57),(R Z6940 u80 80),(R u57 Z3001 57),(R u57 Z3001 57)⟩,⟨(R Z4274 u90 90),Z7621,(R Z4274 u90 90),(R Z4274 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4522 u103 103),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u96 Z1426 96),Z5472,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6284,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3473,Z7152,Z3473,Z3473⟩⟩,⟨⟨(R u1 Z396 1),Z4632,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u108 (R u68 Z1859 68) 108),Z5701,(R u108 (R u68 Z1859 68) 108),(R u108 (R u68 Z1859 68) 108)⟩,⟨Z2715,(R Z6593 u31 31),Z2715,Z2715⟩,⟨Z3713,Z7280,Z3713,Z3713⟩⟩,⟨⟨(R u15 Z709 15),(R Z5099 u86 86),(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z2072,Z5791,Z2072,Z2072⟩,⟨Z2904,Z6833,Z2904,Z2904⟩,⟨Z3882,(R Z7464 u80 80),Z3882,Z3882⟩⟩,⟨⟨(R u68 Z1016 68),(R (R Z5361 u90 90) u126 126),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u112 (R u108 Z2285 108) 112),Z6018,(R u112 (R u108 Z2285 108) 112),(R u112 (R u108 Z2285 108) 112)⟩,⟨(R u121 Z3039 121),Z6975,(R u121 Z3039 121),(R u121 Z3039 121)⟩,⟨(R Z4312 u90 90),Z7674,(R Z4312 u90 90),(R Z4312 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4355,(R Z7780 u31 31),(R u65 Z22 65)⟩,⟨(R u96 Z1226 96),(R Z5387 u90 90),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨Z2353,Z6078,Z2353,Z2353⟩,⟨(R (R Z3237 u31 31) u61 61),Z7016,(R (R Z3237 u31 31) u61 61),(R (R Z3237 u31 31) u61 61)⟩⟩,⟨⟨(R u65 Z212 65),Z4557,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u65 Z1689 65),(R Z5501 u126 126),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,Z6374,Z2634,Z2634⟩,⟨Z3563,(R Z7195 u80 80),Z3563,Z3563⟩⟩,⟨⟨(R Z490 u90 90),(R Z4686 u126 126),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨Z1928,(R Z5729 u103 103),Z1928,Z1928⟩,⟨(R u117 Z2751 117),Z6714,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3775,Z7341,Z3775,Z3775⟩⟩,⟨⟨Z882,(R Z5157 u86 86),Z882,Z882⟩,⟨(R Z2160 u44 44),(R Z5826 u126 126),(R Z2160 u44 44),(R Z2160 u44 44)⟩,⟨(R u121 Z2933 121),(R Z6902 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩,⟨(R Z4144 u86 86),Z7514,(R Z4144 u86 86),(R Z4144 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z4476,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1341,(R Z5412 u90 90),Z1341,Z1341⟩,⟨(R u78 Z2392 78),Z6158,(R u78 Z2392 78),(R u78 Z2392 78)⟩,⟨Z3331,Z7056,Z3331,Z3331⟩⟩,⟨⟨(R u23 (R u15 Z301 15) 23),(R Z4584 u126 126),(R u23 (R u15 Z301 15) 23),(R u23 (R u15 Z301 15) 23)⟩,⟨Z1760,Z5664,Z1760,Z1760⟩,⟨Z2672,Z6440,Z2672,Z2672⟩,⟨Z3591,Z7225,Z3591,Z3591⟩⟩,⟨⟨(R u4 Z557 4),Z4708,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1968,(R (R Z5752 u103 103) u126 126),Z1968,Z1968⟩,⟨(R (R Z2805 u86 86) u126 126),Z6753,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩,⟨Z3805,(R Z7404 u80 80),Z3805,Z3805⟩⟩,⟨⟨Z947,(R Z5182 u86 86),Z947,Z947⟩,⟨Z2202,(R Z5858 u126 126),Z2202,Z2202⟩,⟨(R u57 Z2951 57),Z6924,(R u57 Z2951 57),(R u57 Z2951 57)⟩,⟨(R (R Z4182 u86 86) u126 126),Z7567,(R (R Z4182 u86 86) u126 126),(R (R Z4182 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4508 u126 126),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z1391,(R Z5455 u103 103),Z1391,Z1391⟩,⟨(R (R Z2453 u79 79) u103 103),Z6218,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3413,Z7088,Z3413,Z3413⟩⟩,⟨⟨(R u4 Z353 4),Z4608,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1818,Z5683,Z1818,Z1818⟩,⟨Z2698,(R Z6497 u31 31),Z2698,Z2698⟩,⟨Z3683,(R Z7261 u31 31),Z3683,Z3683⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4728,(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z2002,Z5778,Z2002,Z2002⟩,⟨Z2859,(R Z6789 u80 80),Z2859,Z2859⟩,⟨Z3862,(R Z7436 u80 80),Z3862,Z3862⟩⟩,⟨⟨(R u4 Z987 4),(R Z5321 u90 90),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z2241,Z5954,Z2241,Z2241⟩,⟨(R u57 Z3011 57),Z6946,(R u57 Z3011 57),(R u57 Z3011 57)⟩,⟨(R Z4289 u90 90),Z7639,(R Z4289 u90 90),(R Z4289 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4532 u103 103),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u96 Z1438 96),Z5478,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2576,(R Z6302 u80 80),Z2576,Z2576⟩,⟨Z3495,Z7161,Z3495,Z3495⟩⟩,⟨⟨(R u65 Z422 65),Z4638,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u108 (R u68 Z1864 68) 108),(R Z5705 u126 126),(R u108 (R u68 Z1864 68) 108),(R u108 (R u68 Z1864 68) 108)⟩,⟨(R u53 Z2722 53),Z6614,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3721,(R Z7295 u80 80),Z3721,Z3721⟩⟩,⟨⟨(R u15 Z716 15),(R Z5130 u86 86),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z2083,Z5795,Z2083,Z2083⟩,⟨(R Z2909 u128 128),Z6865,(R Z2909 u128 128),(R Z2909 u128 128)⟩,⟨Z3886,(R Z7475 u80 80),Z3886,Z3886⟩⟩,⟨⟨(R (R Z1097 u21 21) u30 30),(R (R Z5368 u90 90) u103 103),(R (R Z1097 u21 21) u30 30),(R (R Z1097 u21 21) u30 30)⟩,⟨Z2299,Z6034,Z2299,Z2299⟩,⟨(R u64 Z3059 64),(R Z6983 u31 31),(R u64 Z3059 64),(R u64 Z3059 64)⟩,⟨(R Z4326 u103 103),Z7683,(R Z4326 u103 103),(R Z4326 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4359,Z7799,(R u65 Z26 65)⟩,⟨(R u57 Z1239 57),(R Z5393 u90 90),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6094,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨(R Z3259 u128 128),Z7023,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R u65 Z219 65),Z4568,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u65 Z1700 65),Z5505,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2648,Z6390,Z2648,Z2648⟩,⟨Z3570,(R Z7200 u80 80),Z3570,Z3570⟩⟩,⟨⟨(R u15 Z512 15),Z4692,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1935,(R Z5740 u103 103),Z1935,Z1935⟩,⟨(R u53 Z2755 53),(R Z6722 u31 31),(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3782,Z7350,Z3782,Z3782⟩⟩,⟨⟨Z894,(R Z5162 u86 86),Z894,Z894⟩,⟨(R u108 Z2164 108),(R Z5830 u126 126),(R u108 Z2164 108),(R u108 Z2164 108)⟩,⟨(R u121 Z2937 121),Z6906,(R u121 Z2937 121),(R u121 Z2937 121)⟩,⟨(R Z4150 u86 86),Z7520,(R Z4150 u86 86),(R Z4150 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z4490,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R Z1367 u31 31),(R Z5416 u90 90),(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u15 Z2414 15),Z6178,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3341,Z7065,Z3341,Z3341⟩⟩,⟨⟨(R (R (R Z332 u79 79) u87 87) u103 103),Z4588,(R (R (R Z332 u79 79) u87 87) u103 103),(R (R (R Z332 u79 79) u87 87) u103 103)⟩,⟨Z1765,Z5669,Z1765,Z1765⟩,⟨Z2677,Z6450,Z2677,Z2677⟩,⟨Z3596,Z7234,Z3596,Z3596⟩⟩,⟨⟨(R u68 Z580 68),(R Z4714 u126 126),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1974,(R Z5759 u126 126),Z1974,Z1974⟩,⟨(R u53 Z2809 53),Z6758,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3823,(R Z7412 u80 80),Z3823,Z3823⟩⟩,⟨⟨(R Z966 u87 87),(R Z5186 u86 86),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R Z2212 u44 44),(R Z5862 u126 126),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u57 Z2955 57),Z6929,(R u57 Z2955 57),(R u57 Z2955 57)⟩,⟨(R Z4188 u86 86),Z7581,(R Z4188 u86 86),(R Z4188 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z4512,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1396,(R Z5461 u103 103),Z1396,Z1396⟩,⟨(R u112 (R u108 Z2491 108) 112),Z6238,(R u112 (R u108 Z2491 108) 112),(R u112 (R u108 Z2491 108) 112)⟩,⟨Z3420,Z7112,Z3420,Z3420⟩⟩,⟨⟨(R u68 Z372 68),(R Z4614 u126 126),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u4 Z1831 4),Z5693,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2704,Z6506,Z2704,Z2704⟩,⟨Z3690,Z7266,Z3690,Z3690⟩⟩,⟨⟨(R u78 Z687 78),(R Z4732 u126 126),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z2042,Z5782,Z2042,Z2042⟩,⟨(R u64 Z2879 64),Z6814,(R u64 Z2879 64),(R u64 Z2879 64)⟩,⟨Z3874,(R Z7441 u80 80),Z3874,Z3874⟩⟩,⟨⟨(R u68 Z1002 68),(R (R Z5325 u90 90) u126 126),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u112 (R u108 Z2273 108) 112),Z5974,(R u112 (R u108 Z2273 108) 112),(R u112 (R u108 Z2273 108) 112)⟩,⟨(R u57 Z3015 57),Z6952,(R u57 Z3015 57),(R u57 Z3015 57)⟩,⟨(R Z4298 u90 90),(R Z7658 u31 31),(R Z4298 u90 90),(R Z4298 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4537 u103 103),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),Z5483,(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61),(R (R (R (R u29 Z1470 29) u30 30) u31 31) u61 61)⟩,⟨Z2598,(R Z6322 u80 80),Z2598,Z2598⟩,⟨Z3528,(R Z7179 u31 31),Z3528,Z3528⟩⟩,⟨⟨(R u65 Z430 65),(R Z4644 u126 126),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u53 Z1883 53),(R Z5713 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R (R u53 (R Z2736 u21 21) 53) u61 61),Z6638,(R (R u53 (R Z2736 u21 21) 53) u61 61),(R (R u53 (R Z2736 u21 21) 53) u61 61)⟩,⟨Z3735,(R Z7300 u80 80),Z3735,Z3735⟩⟩,⟨⟨(R (R u15 Z729 15) u31 31),(R (R Z5136 u86 86) u126 126),(R (R u15 Z729 15) u31 31),(R (R u15 Z729 15) u31 31)⟩,⟨(R u57 Z2099 57),(R Z5805 u126 126),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u57 Z2917 57),Z6881,(R u57 Z2917 57),(R u57 Z2917 57)⟩,⟨Z3892,(R Z7486 u80 80),Z3892,Z3892⟩⟩,⟨⟨(R (R Z1101 u21 21) u30 30),(R (R Z5372 u90 90) u103 103),(R (R Z1101 u21 21) u30 30),(R (R Z1101 u21 21) u30 30)⟩,⟨(R Z2320 u61 61),(R Z6042 u80 80),(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u108 Z3088 108),Z6990,(R u108 Z3088 108),(R u108 Z3088 108)⟩,⟨Z4333,Z7708,Z4333,Z4333⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4345,Z7715,(R u1 Z12 1)⟩,⟨Z1182,(R Z5378 u90 90),Z1182,Z1182⟩,⟨Z2336,Z6054,Z2336,Z2336⟩,⟨(R u121 (R u117 Z3142 117) 121),(R Z7006 u31 31),(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z175,(R Z4544 u103 103),Z175,Z175⟩,⟨(R (R (R Z1605 u79 79) u87 87) u93 93),Z5494,(R (R (R Z1605 u79 79) u87 87) u93 93),(R (R (R Z1605 u79 79) u87 87) u93 93)⟩,⟨Z2607,(R Z6342 u80 80),Z2607,Z2607⟩,⟨Z3538,Z7185,Z3538,Z3538⟩⟩,⟨⟨(R Z461 u14 14),Z4676,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u117 Z1905 117),(R Z5720 u103 103),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2742 117),Z6666,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3743,Z7313,Z3743,Z3743⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z5146 u86 86) u103 103) u126 126),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u121 Z2126 121),(R Z5812 u126 126),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),Z6889,(R u57 Z2926 57),(R u57 Z2926 57)⟩,⟨(R Z3966 u126 126),Z7501,(R Z3966 u126 126),(R Z3966 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4365,Z7819,(R u65 Z31 65)⟩,⟨(R (R Z1282 u90 90) u93 93),(R Z5404 u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z6118,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨(R u64 Z3269 64),Z7037,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨Z251,Z4574,Z251,Z251⟩,⟨Z1729,(R Z5654 u103 103),Z1729,Z1729⟩,⟨Z2665,(R Z6416 u31 31),Z2665,Z2665⟩,⟨Z3578,Z7212,Z3578,Z3578⟩⟩,⟨⟨Z543,Z4698,Z543,Z543⟩,⟨Z1943,(R (R Z5745 u103 103) u126 126),Z1943,Z1943⟩,⟨(R u53 Z2760 53),(R Z6733 u80 80),(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3789,Z7386,Z3789,Z3789⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),(R Z5169 u86 86),(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u108 Z2175 108),(R Z5835 u126 126),(R u108 Z2175 108),(R u108 Z2175 108)⟩,⟨(R u121 Z2944 121),Z6913,(R u121 Z2944 121),(R u121 Z2944 121)⟩,⟨(R Z4169 u86 86),Z7544,(R Z4169 u86 86),(R Z4169 u86 86)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z4498,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1378,Z5446,Z1378,Z1378⟩,⟨(R u15 Z2419 15),Z6190,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3357,(R (R Z7073 u31 31) u80 80),Z3357,Z3357⟩⟩,⟨⟨(R u4 Z340 4),Z4600,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1790,Z5675,Z1790,Z1790⟩,⟨Z2684,Z6468,Z2684,Z2684⟩,⟨Z3639,Z7242,Z3639,Z3639⟩⟩,⟨⟨Z599,Z4719,Z599,Z599⟩,⟨Z1982,Z5765,Z1982,Z1982⟩,⟨(R u53 Z2820 53),(R Z6779 u80 80),(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3837,(R Z7423 u80 80),Z3837,Z3837⟩⟩,⟨⟨(R u4 Z973 4),(R Z5191 u86 86),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u108 Z2220 108),Z5867,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨(R (R Z2998 u90 90) u126 126),(R (R Z6937 u31 31) u80 80),(R (R Z2998 u90 90) u126 126),(R (R Z2998 u90 90) u126 126)⟩,⟨(R (R Z4270 u90 90) u103 103),(R Z7599 u31 31),(R (R Z4270 u90 90) u103 103),(R (R Z4270 u90 90) u103 103)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4518 u103 103),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1419 u32 32),Z5469,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6262,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3470,Z7145,Z3470,Z3470⟩⟩,⟨⟨(R u1 Z389 1),Z4626,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u108 (R u68 Z1853 68) 108),Z5698,(R u108 (R u68 Z1853 68) 108),(R u108 (R u68 Z1853 68) 108)⟩,⟨Z2710,(R Z6577 u31 31),Z2710,Z2710⟩,⟨Z3708,Z7275,Z3708,Z3708⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R (R Z5087 u86 86) u90 90),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z2068,Z5787,Z2068,Z2068⟩,⟨Z2897,Z6826,Z2897,Z2897⟩,⟨Z3879,(R (R Z7458 u31 31) u80 80),Z3879,Z3879⟩⟩,⟨⟨(R u68 Z1012 68),(R Z5358 u90 90),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u112 (R u108 Z2280 108) 112),Z6002,(R u112 (R u108 Z2280 108) 112),(R u112 (R u108 Z2280 108) 112)⟩,⟨(R u121 Z3036 121),Z6964,(R u121 Z3036 121),(R u121 Z3036 121)⟩,⟨(R (R Z4308 u90 90) u126 126),Z7667,(R (R Z4308 u90 90) u126 126),(R (R Z4308 u90 90) u126 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4352,Z7728,(R u1 Z18 1)⟩,⟨(R u23 Z1189 23),(R Z5382 u90 90),(R u23 Z1189 23),(R u23 Z1189 23)⟩,⟨Z2346,Z6070,Z2346,Z2346⟩,⟨(R (R Z3183 u30 30) u61 61),Z7012,(R (R Z3183 u30 30) u61 61),(R (R Z3183 u30 30) u61 61)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4549 u103 103),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u94 Z1643 94) 96),Z5498,(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2611,(R Z6366 u31 31),Z2611,Z2611⟩,⟨Z3546,(R Z7191 u80 80),Z3546,Z3546⟩⟩,⟨⟨(R Z466 u14 14),Z4681,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R Z1919 u103 103),(R Z5724 u103 103),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨(R u117 Z2747 117),Z6692,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3749,(R Z7334 u31 31),Z3749,Z3749⟩⟩,⟨⟨Z864,(R Z5152 u86 86),Z864,Z864⟩,⟨Z2143,(R Z5816 u126 126),Z2143,Z2143⟩,⟨(R u121 Z2930 121),Z6895,(R u121 Z2930 121),(R u121 Z2930 121)⟩,⟨(R Z4129 u86 86),Z7508,(R Z4129 u86 86),(R Z4129 u86 86)⟩⟩⟩,⟨⟨⟨Z35,(R Z4470 u103 103),Z7840,Z35⟩,⟨Z1308,(R Z5409 u90 90),Z1308,Z1308⟩,⟨(R u112 Z2385 112),Z6142,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨(R u64 (R (R Z3289 u32 32) u48 48) 64),Z7047,(R u64 (R (R Z3289 u32 32) u48 48) 64),(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨(R Z277 u86 86),Z4580,(R Z277 u86 86),(R Z277 u86 86)⟩,⟨Z1750,(R (R Z5661 u103 103) u126 126),Z1750,Z1750⟩,⟨Z2669,Z6426,Z2669,Z2669⟩,⟨Z3585,(R Z7218 u31 31),Z3585,Z3585⟩⟩,⟨⟨(R u4 Z548 4),(R Z4704 u126 126),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1949,(R Z5749 u103 103),Z1949,Z1949⟩,⟨(R u117 Z2780 117),Z6745,(R u117 Z2780 117),(R u117 Z2780 117)⟩,⟨Z3799,(R Z7400 u80 80),Z3799,Z3799⟩⟩,⟨⟨(R u23 Z935 23),(R Z5179 u86 86),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨Z2182,Z5854,Z2182,Z2182⟩,⟨(R u57 Z2948 57),Z6920,(R u57 Z2948 57),(R u57 Z2948 57)⟩,⟨(R Z4177 u86 86),Z7553,(R Z4177 u86 86),(R Z4177 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z4504,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1388,Z5451,Z1388,Z1388⟩,⟨(R u112 Z2430 112),Z6206,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3376,(R Z7078 u80 80),Z3376,Z3376⟩⟩,⟨⟨(R u4 Z347 4),Z4605,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1815,Z5679,Z1815,Z1815⟩,⟨Z2693,Z6482,Z2693,Z2693⟩,⟨Z3671,(R Z7257 u31 31),Z3671,Z3671⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),(R Z4724 u126 126),(R u29 (R u15 Z615 15) 29),(R u29 (R u15 Z615 15) 29)⟩,⟨Z1995,Z5775,Z1995,Z1995⟩,⟨(R u117 Z2834 117),(R (R Z6784 u31 31) u80 80),(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3859,(R Z7431 u80 80),Z3859,Z3859⟩⟩,⟨⟨(R u4 Z982 4),(R Z5317 u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2226,(R Z5871 u126 126),Z2226,Z2226⟩,⟨(R u57 Z3002 57),(R Z6942 u80 80),(R u57 Z3002 57),(R u57 Z3002 57)⟩,⟨(R Z4277 u90 90),Z7635,(R Z4277 u90 90),(R Z4277 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4524 u103 103),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u96 Z1427 96),Z5473,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6286,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3475,Z7154,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z415 65),Z4633,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u68 Z1860 68),Z5702,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2716,(R Z6594 u31 31),Z2716,Z2716⟩,⟨Z3716,Z7281,Z3716,Z3716⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z5100 u86 86) u126 126),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨(R u112 Z2073 112),Z5792,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R Z2906 u128 128),Z6835,(R Z2906 u128 128),(R Z2906 u128 128)⟩,⟨Z3883,(R Z7465 u80 80),Z3883,Z3883⟩⟩,⟨⟨Z1018,(R Z5362 u90 90),Z1018,Z1018⟩,⟨(R u112 (R u108 Z2287 108) 112),Z6022,(R u112 (R u108 Z2287 108) 112),(R u112 (R u108 Z2287 108) 112)⟩,⟨(R u121 Z3040 121),Z6976,(R u121 Z3040 121),(R u121 Z3040 121)⟩,⟨Z4322,Z7675,Z4322,Z4322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4356,(R Z7784 u31 31),(R u65 Z23 65)⟩,⟨(R u96 Z1228 96),(R (R Z5388 u90 90) u126 126),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2354,Z6086,Z2354,Z2354⟩,⟨Z3256,Z7018,Z3256,Z3256⟩⟩,⟨⟨(R u65 Z213 65),Z4558,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u65 Z1692 65),Z5502,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2635,Z6377,Z2635,Z2635⟩,⟨Z3564,(R Z7196 u80 80),Z3564,Z3564⟩⟩,⟨⟨Z493,(R Z4688 u126 126),Z493,Z493⟩,⟨Z1929,(R (R Z5730 u103 103) u126 126),Z1929,Z1929⟩,⟨(R u117 Z2752 117),(R Z6716 u80 80),(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3776,(R Z7344 u31 31),Z3776,Z3776⟩⟩,⟨⟨Z885,(R Z5159 u86 86),Z885,Z885⟩,⟨Z2161,Z5827,Z2161,Z2161⟩,⟨(R u121 Z2934 121),Z6903,(R u121 Z2934 121),(R u121 Z2934 121)⟩,⟨(R (R Z4145 u86 86) u103 103),Z7515,(R (R Z4145 u86 86) u103 103),(R (R Z4145 u86 86) u103 103)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z4478,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1349,(R (R Z5413 u90 90) u126 126),Z1349,Z1349⟩,⟨Z2401,Z6162,Z2401,Z2401⟩,⟨Z3335,Z7057,Z3335,Z3335⟩⟩,⟨⟨(R (R Z328 u79 79) u87 87),Z4585,(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1761,Z5666,Z1761,Z1761⟩,⟨Z2673,Z6441,Z2673,Z2673⟩,⟨Z3593,Z7227,Z3593,Z3593⟩⟩,⟨⟨(R u4 Z560 4),Z4709,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1971,Z5753,Z1971,Z1971⟩,⟨Z2806,(R Z6755 u31 31),Z2806,Z2806⟩,⟨Z3806,(R Z7405 u80 80),Z3806,Z3806⟩⟩,⟨⟨Z952,(R Z5183 u86 86),Z952,Z952⟩,⟨Z2204,Z5859,Z2204,Z2204⟩,⟨(R u57 Z2952 57),Z6925,(R u57 Z2952 57),(R u57 Z2952 57)⟩,⟨(R (R Z4184 u86 86) u126 126),Z7571,(R (R Z4184 u86 86) u126 126),(R (R Z4184 u86 86) u126 126)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z4509,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1392,(R Z5456 u103 103),Z1392,Z1392⟩,⟨(R u112 (R u108 Z2481 108) 112),Z6224,(R u112 (R u108 Z2481 108) 112),(R u112 (R u108 Z2481 108) 112)⟩,⟨Z3415,Z7091,Z3415,Z3415⟩⟩,⟨⟨(R u68 Z361 68),Z4609,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u4 Z1822 4),Z5684,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2699,(R Z6498 u31 31),Z2699,Z2699⟩,⟨Z3684,(R Z7262 u31 31),Z3684,Z3684⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R Z4729 u126 126),(R u94 (R u78 Z684 78) 94),(R u94 (R u78 Z684 78) 94)⟩,⟨Z2003,Z5779,Z2003,Z2003⟩,⟨(R u64 Z2876 64),(R Z6790 u80 80),(R u64 Z2876 64),(R u64 Z2876 64)⟩,⟨Z3866,(R Z7437 u80 80),Z3866,Z3866⟩⟩,⟨⟨(R u4 Z989 4),(R Z5322 u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u112 (R u108 Z2269 108) 112),Z5958,(R u112 (R u108 Z2269 108) 112),(R u112 (R u108 Z2269 108) 112)⟩,⟨(R u57 Z3012 57),Z6947,(R u57 Z3012 57),(R u57 Z3012 57)⟩,⟨(R Z4290 u90 90),Z7641,(R Z4290 u90 90),(R Z4290 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4533 u103 103),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u96 Z1439 96),(R Z5479 u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2581,(R Z6306 u80 80),Z2581,Z2581⟩,⟨Z3496,(R Z7173 u80 80),Z3496,Z3496⟩⟩,⟨⟨(R u65 Z424 65),Z4640,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1871,Z5706,Z1871,Z1871⟩,⟨(R u53 Z2724 53),Z6618,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3722,(R Z7296 u80 80),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z718 15),(R Z5133 u86 86),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨(R u57 Z2086 57),Z5802,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2910 u128 128),Z6866,(R Z2910 u128 128),(R Z2910 u128 128)⟩,⟨Z3888,(R Z7477 u80 80),Z3888,Z3888⟩⟩,⟨⟨(R (R Z1098 u21 21) u30 30),(R (R Z5369 u90 90) u103 103),(R (R Z1098 u21 21) u30 30),(R (R Z1098 u21 21) u30 30)⟩,⟨(R Z2316 u61 61),Z6036,(R Z2316 u61 61),(R Z2316 u61 61)⟩,⟨(R u64 Z3070 64),Z6985,(R u64 Z3070 64),(R u64 Z3070 64)⟩,⟨(R Z4328 u103 103),Z7685,(R Z4328 u103 103),(R Z4328 u103 103)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4360,Z7800,(R u65 Z27 65)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5394 u90 90),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6102,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨(R Z3260 u128 128),Z7025,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z225,Z4569,Z225,Z225⟩,⟨Z1712,(R Z5506 u126 126),Z1712,Z1712⟩,⟨Z2660,Z6394,Z2660,Z2660⟩,⟨Z3572,Z7204,Z3572,Z3572⟩⟩,⟨⟨Z517,Z4693,Z517,Z517⟩,⟨Z1937,(R (R Z5741 u103 103) u126 126),Z1937,Z1937⟩,⟨(R u53 Z2756 53),Z6723,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3783,(R Z7366 u31 31),Z3783,Z3783⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),(R (R Z5163 u86 86) u126 126),(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R u108 Z2166 108),Z5831,(R u108 Z2166 108),(R u108 Z2166 108)⟩,⟨(R u121 Z2938 121),(R Z6908 u31 31),(R u121 Z2938 121),(R u121 Z2938 121)⟩,⟨(R Z4154 u86 86),(R Z7537 u31 31),(R Z4154 u86 86),(R Z4154 u86 86)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z4492,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1368,(R (R Z5417 u90 90) u126 126),Z1368,Z1368⟩,⟨Z2415,Z6182,Z2415,Z2415⟩,⟨Z3351,(R Z7068 u80 80),Z3351,Z3351⟩⟩,⟨⟨(R (R (R Z333 u79 79) u87 87) u103 103),Z4589,(R (R (R Z333 u79 79) u87 87) u103 103),(R (R (R Z333 u79 79) u87 87) u103 103)⟩,⟨Z1770,(R Z5670 u126 126),Z1770,Z1770⟩,⟨Z2678,(R Z6457 u31 31),Z2678,Z2678⟩,⟨Z3613,Z7235,Z3613,Z3613⟩⟩,⟨⟨(R u108 (R u68 Z581 68) 108),(R Z4715 u126 126),(R u108 (R u68 Z581 68) 108),(R u108 (R u68 Z581 68) 108)⟩,⟨Z1975,Z5760,Z1975,Z1975⟩,⟨(R u53 (R u23 Z2810 23) 53),Z6760,(R u53 (R u23 Z2810 23) 53),(R u53 (R u23 Z2810 23) 53)⟩,⟨Z3829,(R (R Z7414 u31 31) u80 80),Z3829,Z3829⟩⟩,⟨⟨Z967,(R Z5187 u86 86),Z967,Z967⟩,⟨(R Z2214 u44 44),Z5863,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u57 Z2956 57),(R Z6932 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩,⟨(R Z4254 u90 90),Z7582,(R Z4254 u90 90),(R Z4254 u90 90)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4513 u103 103),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1398,(R (R Z5462 u103 103) u126 126),Z1398,Z1398⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),Z6242,(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨Z3422,Z7116,Z3422,Z3422⟩⟩,⟨⟨(R u68 Z373 68),(R Z4616 u126 126),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u4 Z1834 4),Z5694,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2705,Z6510,Z2705,Z2705⟩,⟨Z3691,Z7268,Z3691,Z3691⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),(R (R Z5082 u86 86) u90 90),(R u94 (R u78 Z688 78) 94),(R u94 (R u78 Z688 78) 94)⟩,⟨(R Z2052 u48 48),Z5783,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨Z2882,Z6815,Z2882,Z2882⟩,⟨Z3875,(R (R Z7453 u31 31) u80 80),Z3875,Z3875⟩⟩,⟨⟨(R u68 Z1004 68),(R Z5326 u90 90),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u112 (R u108 Z2274 108) 112),Z5982,(R u112 (R u108 Z2274 108) 112),(R u112 (R u108 Z2274 108) 112)⟩,⟨(R u121 Z3026 121),Z6953,(R u121 Z3026 121),(R u121 Z3026 121)⟩,⟨(R Z4300 u90 90),Z7661,(R Z4300 u90 90),(R Z4300 u90 90)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4538 u103 103),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R (R (R (R u29 (R Z1471 u21 21) 29) u30 30) u31 31) u61 61),Z5484,(R (R (R (R u29 (R Z1471 u21 21) 29) u30 30) u31 31) u61 61),(R (R (R (R u29 (R Z1471 u21 21) 29) u30 30) u31 31) u61 61)⟩,⟨Z2599,(R Z6326 u80 80),Z2599,Z2599⟩,⟨Z3530,Z7180,Z3530,Z3530⟩⟩,⟨⟨(R u65 Z431 65),Z4646,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u53 Z1885 53),(R (R Z5715 u103 103) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2737 117),Z6642,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3737,(R Z7301 u80 80),Z3737,Z3737⟩⟩,⟨⟨(R (R u15 Z731 15) u31 31),(R Z5137 u86 86),(R (R u15 Z731 15) u31 31),(R (R u15 Z731 15) u31 31)⟩,⟨(R u57 Z2102 57),Z5807,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2918 57),Z6884,(R u57 Z2918 57),(R u57 Z2918 57)⟩,⟨(R Z3930 u103 103),Z7490,(R Z3930 u103 103),(R Z3930 u103 103)⟩⟩,⟨⟨(R u23 Z1135 23),(R Z5373 u90 90),(R u23 Z1135 23),(R u23 Z1135 23)⟩,⟨(R Z2321 u61 61),Z6046,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨(R u108 Z3092 108),(R Z7001 u31 31),(R u108 Z3092 108),(R u108 Z3092 108)⟩,⟨Z4334,Z7709,Z4334,Z4334⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29961 ok29961)
