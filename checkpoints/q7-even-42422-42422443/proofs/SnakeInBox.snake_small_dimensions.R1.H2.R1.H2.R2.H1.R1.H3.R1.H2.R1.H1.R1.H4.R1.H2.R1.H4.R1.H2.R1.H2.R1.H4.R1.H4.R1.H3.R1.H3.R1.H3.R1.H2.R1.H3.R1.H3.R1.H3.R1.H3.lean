import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1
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
private def s25559 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3359083) (lf 286725) (lf 286725)) (node (lf 24741897609229) (lf 1080990361923141660) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980291) (lf 9372063014101892137072) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 6493974571253223391252) (lf 7315693645) (lf 7315693645))) (node (node (lf 1155085) (lf 837764097616855084) (lf 1155085) (lf 1155085)) (node (lf 132503030833321) (lf 8855419035764380090414) (lf 132503030833321) (lf 132503030833321)) (node (lf 12396576851988690042896) (lf 1022421579755667488) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1859763) (lf 8117423158830949711894) (lf 1859763) (lf 1859763))) (node (node (lf 84023517546404981246148614) (lf 981902372551442437) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105016045559987) (lf 8855419040162426601526) (lf 105016045559987) (lf 105016045559987)) (node (lf 1549304248486395928) (lf 639588116658765836) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 1040509) (lf 7969849215037097885734) (lf 1040509) (lf 1040509))) (node (node (lf 270353) (lf 918829986595848220) (lf 270353) (lf 270353)) (node (lf 4228358177) (lf 8486529206778466173004) (lf 4228358177) (lf 4228358177)) (node (lf 130307766132933) (lf 7969930265536739541004) (lf 130307766132933) (lf 130307766132933)) (lf 3522869))) (node (node (node (lf 1597603) (lf 3375485) (lf 1597603) (lf 1597603)) (node (lf 103915460010125) (lf 8043600165833586163756) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458639373) (lf 1022438071088152588) (lf 51132458639373) (lf 51132458639373)) (node (lf 8523751535) (lf 8560081965106489327636) (lf 8523751535) (lf 8523751535))) (node (node (lf 113811198713999) (lf 1080959577006932014) (lf 113811198713999) (lf 113811198713999)) (node (lf 12282388627) (lf 8855256909476329340980) (lf 12282388627) (lf 12282388627)) (node (lf 8855378520966094717072) (lf 1022413883576811558) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 7986798647) (lf 8117315077937450762272) (lf 7986798647) (lf 7986798647))) (node (node (lf 5972959257) (lf 1135026961925505114) (lf 5972959257) (lf 5972959257)) (node (lf 4094074925) (lf 8043699252721969889338) (lf 4094074925) (lf 4094074925)) (node (lf 1810525) (lf 7010438364923710062604) (lf 1810525) (lf 1810525)) (node (lf 3227913) (lf 855787287454646328) (lf 3227913) (lf 3227913))) (node (node (lf 8412490009117514285188) (lf 1144013269854748700) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11806195463340117327904) (lf 9298140911126400680014) (lf 11806195463340117327904) (lf 11806195463340117327904)) (node (lf 1908841) (lf 7010438366023221690382) (lf 1908841) (lf 1908841)) (lf 3547567))) (node (node (node (lf 1368199) (lf 95666571690012) (lf 1368199) (lf 1368199)) (node (lf 91277957943850287122169870) (lf 9298140892434703007788) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306960629901) (lf 1044959917650018318) (lf 130306960629901) (lf 130306960629901)) (node (lf 16040714415) (lf 6493974572352735019030) (lf 16040714415) (lf 16040714415))) (node (node (lf 5436219409) (lf 1144013270325116980) (lf 5436219409) (lf 5436219409)) (node (lf 99517749035156) (lf 9371972909123995729972) (lf 99517749035156) (lf 99517749035156)) (node (lf 14832836805) (lf 124807320944696) (lf 14832836805) (lf 14832836805)) (node (lf 66527500640313) (lf 7231979448788838760480) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 2214830101) (lf 1117019159478976517) (lf 2214830101) (lf 2214830101)) (node (lf 138551150149804) (lf 9298122885732774887482) (lf 138551150149804) (lf 138551150149804)) (node (lf 16980353229) (lf 8117288045344570212364) (lf 16980353229) (lf 16980353229)) (node (lf 3293461) (lf 8117459212916736180292) (lf 3293461) (lf 3293461))) (node (node (lf 1384489) (lf 1135009369000722460) (lf 1384489) (lf 1384489)) (node (lf 98531217785703672605851654) (lf 9150666042126304673878) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9150666052579048063176) (lf 8560009904213916385294) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3293521))) (node (node (node (lf 1253521) (lf 126450682527751) (lf 1253521) (lf 1253521)) (node (lf 8781442908838841073806) (lf 8486322024702932336686) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 114912858267791) (lf 1022413882503069718) (lf 114912858267791) (lf 114912858267791)) (node (lf 1085498367919390896) (lf 7231916392896497319958) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 10134659219) (lf 1144016568860000314) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 7896125297933001785398) (lf 135802505322647) (lf 135802505322647)) (node (lf 14564384979) (lf 1022438074846249028) (lf 14564384979) (lf 14564384979)) (node (lf 2056379) (lf 747687701855387684) (lf 2056379) (lf 2056379))) (node (node (lf 33537050976269) (lf 1144050653854679160) (lf 33537050976269) (lf 33537050976269)) (node (lf 8523341883) (lf 9372080998813587701818) (lf 8523341883) (lf 8523341883)) (node (lf 14832836769) (lf 8117360102938608271372) (lf 14832836769) (lf 14832836769)) (lf 3309863)) (node (node (lf 15637815465) (lf 1144027563506122780) (lf 15637815465) (lf 15637815465)) (node (lf 7047159881) (lf 9372063002007264231514) (lf 7047159881) (lf 7047159881)) (node (lf 1941707) (lf 1044913185855307790) (lf 1941707) (lf 1941707)) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3539307) (lf 1138821) (lf 1138821)) (node (lf 90673421238059478307651596) (lf 1117024657037197340) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 14698537163) (lf 1022399588180606988) (lf 14698537163) (lf 14698537163)) (node (lf 7315497005) (lf 7674566191972782178324) (lf 7315497005) (lf 7315497005))) (node (node (lf 81000834017453136196747268) (lf 1080958477495304236) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1080961229026328720) (lf 9371972905825460846638) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027448525) (lf 1022431475360464928) (lf 14027448525) (lf 14027448525)) (node (lf 8121131109) (lf 8560226081394077073430) (lf 8121131109) (lf 8121131109))) (node (node (lf 7896026202252887867526) (lf 1135024762768031830) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1126004373065261234) (lf 8855464076158700388406) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 1777865) (lf 5534689831825006821388) (lf 1777865) (lf 1777865)) (node (lf 8389599345) (lf 936845484885475376) (lf 8389599345) (lf 8389599345))) (node (node (lf 11476967587) (lf 1026916379263352860) (lf 11476967587) (lf 11476967587)) (node (lf 516145) (lf 9150621000632472748108) (lf 516145) (lf 516145)) (node (lf 8707908163813707907236) (lf 8560262104693537964044) (lf 8707908163813707907236) (lf 8707908163813707907236)) (lf 3522871))) (node (node (node (lf 303109) (lf 3473789) (lf 303109) (lf 303109)) (node (lf 8707709976289488486564) (lf 8043618180232095678508) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 100344827939107644646129676) (lf 1022399588314824718) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927759) (lf 7010609506107596963860) (lf 7449927759) (lf 7449927759))) (node (node (lf 927837190414786694) (lf 1144009971924451374) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 33538930286629) (lf 9150422829054728552500) (lf 33538930286629) (lf 33538930286629)) (node (lf 1794259) (lf 1022425978204897318) (lf 1794259) (lf 1794259)) (node (lf 16712130775) (lf 7674638256163890004000) (lf 16712130775) (lf 16712130775))) (node (node (lf 14563877015) (lf 1035953265466703877) (lf 14563877015) (lf 14563877015)) (node (lf 8389107757) (lf 9150503897146556252218) (lf 8389107757) (lf 8389107757)) (node (lf 68725718491165) (lf 7969669056758351577100) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178765) (lf 1044938474622779448) (lf 3178765) (lf 3178765))) (node (node (lf 56628540153895) (lf 1080963973643681820) (lf 56628540153895) (lf 56628540153895)) (node (lf 13624729795) (lf 9372026966613175435342) (lf 13624729795) (lf 13624729795)) (node (lf 66528037642343) (lf 8117243010447808053262) (lf 66528037642343) (lf 66528037642343)) (lf 3342663))) (node (node (node (lf 598033) (lf 100064618266652) (lf 598033) (lf 598033)) (node (lf 97318524510351) (lf 9298239971626505338924) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898132620) (lf 1022413882368851988) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454063665) (lf 7231844335302459260950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14026940559) (lf 963870384875814966) (lf 14026940559) (lf 14026940559)) (node (lf 34638441930791) (lf 9298276004821570879540) (lf 34638441930791) (lf 34638441930791)) (node (lf 120960776290500) (lf 124809065988152) (lf 120960776290500) (lf 120960776290500)) (node (lf 16712122600) (lf 8117423164328507850784) (lf 16712122600) (lf 16712122600))) (node (node (lf 1946329101) (lf 1135033558861054054) (lf 1946329101) (lf 1946329101)) (node (lf 516155) (lf 9150566947541339553850) (lf 516155) (lf 516155)) (node (lf 1761487) (lf 6936714439023520940044) (lf 1761487) (lf 1761487)) (lf 3326231)) (node (node (lf 7046766631) (lf 981896874993221660) (lf 7046766631) (lf 7046766631)) (node (lf 8486466154191170060422) (lf 9372062999808240975958) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150666052579047833768) (lf 747675607227482126) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3473751))) (node (node (node (lf 1646745) (lf 131948911755271) (lf 1646745) (lf 1646745)) (node (lf 1450033) (lf 9371765740242601426990) (lf 1450033) (lf 1450033)) (node (lf 13893198023) (lf 1022425977131155478) (lf 13893198023) (lf 13893198023)) (node (lf 974899) (lf 846759197344727062) (lf 974899) (lf 974899))) (node (node (lf 14161207443) (lf 1117004866700378188) (lf 14161207443) (lf 14161207443)) (node (lf 1107986125593821334) (lf 9298077847537477845046) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564384919) (lf 1044959921408114758) (lf 14564384919) (lf 14564384919)) (node (lf 114852565098911132447113276) (lf 7010555471708161441828) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 85837127663781805736230924) (lf 810742494416699420) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 8523341871) (lf 9298086866831360507980) (lf 8523341871) (lf 8523341871)) (node (lf 827491) (lf 936825693676175372) (lf 827491) (lf 827491)) (lf 3457325)) (node (node (lf 3959808043) (lf 1117010363385823260) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 9150666049822886068324) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 7231979438893234110478) (lf 1958091) (lf 1958091)) (lf 3318163)))) (node (node (node (node (lf 1138823) (lf 3424627) (lf 1138823) (lf 1138823)) (node (lf 97318390292621) (lf 1144050653250650140) (lf 97318390292621) (lf 97318390292621)) (node (lf 8043708269824413548682) (lf 1022413881831981068) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 16175177901) (lf 6125057704176870785044) (lf 16175177901) (lf 16175177901))) (node (node (lf 774698310208405636) (lf 810743599364210734) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 3691421747) (lf 9372026949020989390894) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595473) (lf 1044959918857977888) (lf 132505178595473) (lf 132505178595473)) (node (lf 7852564533) (lf 6936714450018637217824) (lf 7852564533) (lf 7852564533))) (node (node (lf 1677910037) (lf 1026940570734198874) (lf 1677910037) (lf 1677910037)) (node (lf 1548349) (lf 9150666024534118629430) (lf 1548349) (lf 1548349)) (node (lf 16711884953) (lf 7010429357724455305228) (lf 16711884953) (lf 16711884953)) (node (lf 3162371) (lf 8117423173124600873008) (lf 3162371) (lf 3162371))) (node (node (lf 88253503491431971867082756) (lf 1135002771930857500) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 499769) (lf 9372062994310682837068) (lf 499769) (lf 499769)) (node (lf 57731273252903) (lf 666610813934665742) (lf 57731273252903) (lf 57731273252903)) (lf 3359035))) (node (node (node (lf 1351813) (lf 3383707) (lf 1351813) (lf 1351813)) (node (lf 8707709976289488437388) (lf 7896125292435443646508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 121509793849485) (lf 78071969808398) (lf 121509793849485) (lf 121509793849485)) (node (lf 7449731119) (lf 8117423157731438084116) (lf 7449731119) (lf 7449731119))) (node (node (lf 2214731791) (lf 927840488210939956) (lf 2214731791) (lf 2214731791)) (node (lf 64324987297813) (lf 8855355988668131672116) (lf 64324987297813) (lf 64324987297813)) (node (lf 14430134467) (lf 124806381371440) (lf 14430134467) (lf 14430134467)) (node (lf 17114783927) (lf 855771894291824672) (lf 17114783927) (lf 17114783927))) (node (node (lf 972865490711134356) (lf 1117018060839911524) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 103916399665325) (lf 8486430117691059191866) (lf 103916399665325) (lf 103916399665325)) (node (lf 14832853197) (lf 6493974566855176880140) (lf 14832853197) (lf 14832853197)) (node (lf 3326221) (lf 936856480001851448) (lf 3326221) (lf 3326221))) (node (node (lf 88859811120682653817520134) (lf 918836583665713180) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311491) (lf 8855419057754612645974) (lf 125907840311491) (lf 125907840311491)) (node (lf 132506789404901) (lf 720654009463209998) (lf 132506789404901) (lf 132506789404901)) (lf 3408207))) (node (node (node (lf 1187975) (lf 113258757996572) (lf 1187975) (lf 1187975)) (node (lf 131404458762415) (lf 9372080991117006307372) (lf 131404458762415) (lf 131404458762415)) (node (lf 44535523106831) (lf 1022424877485293588) (lf 44535523106831) (lf 44535523106831)) (node (lf 132507191877809) (lf 8117288050842128351254) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 11879587985) (lf 1135007170581987382) (lf 11879587985) (lf 11879587985)) (node (lf 93696104730989123407855654) (lf 7600896327959819272246) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 120960776175764) (lf 1022431477239513148) (lf 120960776175764) (lf 120960776175764)) (node (lf 16712007896) (lf 7674737335355692335136) (lf 16712007896) (lf 16712007896))) (node (node (lf 6241361933) (lf 1135039056419192944) (lf 6241361933) (lf 6241361933)) (node (lf 8523341879) (lf 8855473085556978401338) (lf 8523341879) (lf 8523341879)) (node (lf 139652608213198) (lf 6494001588452941152268) (lf 139652608213198) (lf 139652608213198)) (lf 3490079)) (node (node (lf 3825606697) (lf 1135019264605519900) (lf 3825606697) (lf 3825606697)) (node (lf 5436416071) (lf 8855473103149164445786) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 6936768483318561112078) (lf 893003) (lf 893003)) (lf 3211609))) (node (node (node (lf 1006739467) (lf 136348502523932) (lf 1006739467) (lf 1006739467)) (node (lf 3288702993) (lf 9371783754641110941742) (lf 3288702993) (lf 3288702993)) (node (lf 13893165199) (lf 1044959918186889238) (lf 13893165199) (lf 13893165199)) (node (lf 2056439) (lf 990874387568066582) (lf 2056439) (lf 2056439))) (node (node (lf 10182728842672787832836) (lf 1144026464598868044) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 66524279136309) (lf 8855364996966898057270) (lf 66524279136309) (lf 66524279136309)) (node (lf 14430036119) (lf 1044959922079203408) (lf 14430036119) (lf 14430036119)) (node (lf 1139548160517701820) (lf 7231916401692590342182) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2214780943) (lf 981879282806915100) (lf 2214780943) (lf 2214780943)) (node (lf 140200551833775) (lf 8855401037858544992332) (lf 140200551833775) (lf 140200551833775)) (node (lf 1859779) (lf 7969840193544191967244) (lf 1859779) (lf 1859779)) (lf 3440943)) (node (node (lf 12550774955) (lf 1117012562409111580) (lf 12550774955) (lf 12550774955)) (node (lf 14564335817) (lf 9372063007504822370404) (lf 14564335817) (lf 14564335817)) (node (lf 2056395) (lf 8117423154432903200782) (lf 2056395) (lf 2056395)) (lf 3424613)))) (node (node (node (node (lf 1335435) (lf 3424633) (lf 1335435) (lf 1335435)) (node (lf 97318390243469) (lf 6862999537914772619308) (lf 97318390243469) (lf 97318390243469)) (node (lf 42336231399437) (lf 1022424876948422668) (lf 42336231399437) (lf 42336231399437)) (node (lf 16980484301) (lf 7010510426915794632724) (lf 16980484301) (lf 16980484301))) (node (node (lf 918828891648401540) (lf 963865986829303854) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282405043) (lf 6863008549512073887796) (lf 12282405043) (lf 12282405043)) (node (lf 14027432081) (lf 1022420480512458788) (lf 14027432081) (lf 14027432081)) (node (lf 8523800679) (lf 6494001599448057430048) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214797333) (lf 1080983766396960858) (lf 2214797333) (lf 2214797333)) (node (lf 8389107771) (lf 9372062982216054931510) (lf 8389107771) (lf 8389107771)) (node (lf 12765696388745191374922) (lf 8559955859918876213260) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3547567) (lf 7674737344151785357360) (lf 3547567) (lf 3547567))) (node (node (lf 99517413531813) (lf 918833285130780700) (lf 99517413531813) (lf 99517413531813)) (node (lf 3825606689) (lf 9150548944137946316878) (lf 3825606689) (lf 3825606689)) (node (lf 128108608413863) (lf 5903633721598635327502) (lf 128108608413863) (lf 128108608413863)) (lf 3522875))) (node (node (node (lf 319495) (lf 3506559) (lf 319495) (lf 319495)) (node (lf 34637904994319) (lf 9298122878036193493036) (lf 34637904994319) (lf 34637904994319)) (node (lf 121510062301325) (lf 1022425976594284558) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194287) (lf 8560226080294565445652) (lf 16175194287) (lf 16175194287))) (node (node (lf 3288473613) (lf 1035926879268028468) (lf 3288473613) (lf 3288473613)) (node (lf 99517816152213) (lf 9150548929844295155764) (lf 99517816152213) (lf 99517816152213)) (node (lf 14564352197) (lf 1022431476434206768) (lf 14564352197) (lf 14564352197)) (node (lf 2039929) (lf 7231970441589584003104) (lf 2039929) (lf 2039929))) (node (node (lf 483347) (lf 1144039658738401380) (lf 483347) (lf 483347)) (node (lf 103916332548268) (lf 8043744288718243676218) (lf 103916332548268) (lf 103916332548268)) (node (lf 139103053766861) (lf 7231844329804901122060) (lf 139103053766861) (lf 139103053766861)) (node (lf 3178773) (lf 8117423179721670639676) (lf 3178773) (lf 3178773))) (node (node (lf 8486285992611741450374) (lf 1026922976333217820) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412634141899923931268) (lf 9150611998930776129622) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132506789388457) (lf 7305631307199385174030) (lf 132506789388457) (lf 132506789388457)) (lf 3539279))) (node (node (node (lf 1187973) (lf 125351036682247) (lf 1187973) (lf 1187973)) (node (lf 131403384938639) (lf 7527091332868290822190) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920480632667160590) (lf 1130524462681915412) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132506789224625) (lf 8117315072439892623382) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 1204243) (lf 1026922978548154426) (lf 1204243) (lf 1204243)) (node (lf 105015642841255) (lf 8855274924974350483510) (lf 105015642841255) (lf 105015642841255)) (node (lf 12618104419557713788998) (lf 1044959920871243838) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1007675) (lf 8117504229121800667168) (lf 1007675) (lf 1007675))) (node (node (lf 51129505521685) (lf 1144046255808168048) (lf 51129505521685) (lf 51129505521685)) (node (lf 34638576148527) (lf 9298239979323086733370) (lf 34638576148527) (lf 34638576148527)) (node (lf 1777873) (lf 6936768482219049484300) (lf 1777873) (lf 1777873)) (lf 3309861)) (node (node (lf 11879653543) (lf 1035941170838618140) (lf 11879653543) (lf 11879653543)) (node (lf 5973286981) (lf 9150666044325327929434) (lf 5973286981) (lf 5973286981)) (node (lf 109412288176133264657432618) (lf 846754799298215950) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359067))) (node (node (node (lf 13624254603) (lf 139647037456412) (lf 13624254603) (lf 13624254603)) (node (lf 97318524526737) (lf 9298086850338686091310) (lf 97318524526737) (lf 97318524526737)) (node (lf 1712209) (lf 792721503602212896) (lf 1712209) (lf 1712209)) (node (lf 2056419) (lf 8117414151631694954518) (lf 2056419) (lf 2056419))) (node (node (lf 12147957909) (lf 1117005966212005966) (lf 12147957909) (lf 12147957909)) (node (lf 94300641405253634983526424) (lf 8855401025763917086774) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1549287205854838808) (lf 5460875833932270125068) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 17114718399) (lf 972868784883171366) (lf 17114718399) (lf 17114718399))) (node (node (lf 516111) (lf 1144008871808172060) (lf 516111) (lf 516111)) (node (lf 139650796044462) (lf 8855419052257054507084) (lf 139650796044462) (lf 139650796044462)) (node (lf 59930162274341) (lf 8117423153333391573004) (lf 59930162274341) (lf 59930162274341)) (lf 3309873)) (node (node (lf 12550758563) (lf 1080989262411497500) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 9298276032309361573990) (lf 5302231115) (lf 5302231115)) (node (lf 1941613) (lf 675621311724306452) (lf 1941613) (lf 1941613)) (lf 3424615))))) (node (node (node (node (node (lf 286731) (lf 3391851) (lf 286731) (lf 286731)) (node (lf 26941055082509) (lf 1117019159478976540) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698520779) (lf 9372081028500401651824) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 720657307998093332) (lf 7315693613) (lf 7315693613))) (node (node (lf 42334217805837) (lf 918828890909671468) (lf 42334217805837) (lf 42334217805837)) (node (lf 132503030833297) (lf 9150566940944269787182) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396716465226540220432) (lf 1130507970812559392) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1728691) (lf 8560145016600784257046) (lf 1728691) (lf 1728691))) (node (node (lf 118209782145171) (lf 1026938371710943318) (lf 118209782145171) (lf 118209782145171)) (node (lf 105016045559979) (lf 9150566945342316298294) (lf 105016045559979) (lf 105016045559979)) (node (lf 1777879) (lf 7674485122781442850828) (lf 1777879) (lf 1777879)) (node (lf 8523817073) (lf 8117423167627042734118) (lf 8523817073) (lf 8523817073))) (node (node (lf 10805772432) (lf 927837185984806940) (lf 10805772432) (lf 10805772432)) (node (lf 516157) (lf 8855464088253328293964) (lf 516157) (lf 516157)) (node (lf 128108474179749) (lf 8117504218126684389388) (lf 128108474179749) (lf 128108474179749)) (lf 3408183))) (node (node (node (lf 7158066364012550996100) (lf 3391869) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739076749) (lf 8855256905078282829868) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551661581) (lf 1130524462145044492) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584211023) (lf 846758097833099284) (lf 7584211023) (lf 7584211023))) (node (node (lf 783705509597364358) (lf 1116988374025961518) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 12550824099) (lf 9150404814656219037748) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 124805710282790) (lf 1728595) (lf 1728595)) (node (lf 7986667575) (lf 792721499105919008) (lf 7986667575) (lf 7986667575))) (node (node (lf 5973155865) (lf 1144034161046044762) (lf 5973155865) (lf 5973155865)) (node (lf 4094074909) (lf 8412634134196832010298) (lf 4094074909) (lf 4094074909)) (node (lf 68725718605901) (lf 7231799293808627335180) (lf 68725718605901) (lf 68725718605901)) (node (lf 3260681) (lf 936852081955274808) (lf 3260681) (lf 3260681))) (node (node (lf 8412526037914533249156) (lf 837769590141796380) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4765294659) (lf 9150611994532729618510) (lf 4765294659) (lf 4765294659)) (node (lf 62129454243941) (lf 7231799294908138962958) (lf 62129454243941) (lf 62129454243941)) (lf 3227973))) (node (node (node (lf 1630343) (lf 98964972404764) (lf 1630343) (lf 1630343)) (node (lf 91277957943850287122137102) (lf 9371927868729675431980) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132676) (lf 1022405086275698708) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1974385) (lf 720658407509721110) (lf 1974385) (lf 1974385))) (node (node (lf 9731956877) (lf 837769595174993974) (lf 9731956877) (lf 9731956877)) (node (lf 846776247694688404) (lf 9371981916323250487348) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14832836757) (lf 124807723647032) (lf 14832836757) (lf 14832836757)) (node (lf 113643491687329514818043960) (lf 7305766425083811184672) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2214830093) (lf 1117019160351539302) (lf 2214830093) (lf 2214830093)) (node (lf 1564735) (lf 9371909862027747311674) (lf 1564735) (lf 1564735)) (node (lf 1794263) (lf 8560009903114404757516) (lf 1794263) (lf 1794263)) (node (lf 3326229) (lf 8560280156475442823248) (lf 3326229) (lf 3326229))) (node (node (lf 2751782949) (lf 1144016568389681180) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821732469624815622) (lf 9298239994716249522262) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 9150666052579048063144) (lf 6493992582353198022670) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3342673))) (node (node (node (lf 1384593) (lf 126452897726492) (lf 1384593) (lf 1384593)) (node (lf 8781505959783715651726) (lf 8855256906177794457646) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 16040730831) (lf 1022420479572934678) (lf 16040730831) (lf 16040730831)) (node (lf 1085498367650955440) (lf 7674638250666331865110) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 12013707411) (lf 1144016568994218042) (lf 12013707411) (lf 12013707411)) (node (lf 855784546461073558) (lf 8043699250522946633782) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 119311441748119) (lf 1044959921273897028) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072701) (lf 7010510435711887654948) (lf 2072701) (lf 2072701))) (node (node (lf 51129237020685) (lf 1144052852743716988) (lf 51129237020685) (lf 51129237020685)) (node (lf 4228309039) (lf 7896134317226884448332) (lf 4228309039) (lf 4228309039)) (node (lf 14832771233) (lf 8560081960708442816524) (lf 14832771233) (lf 14832771233)) (lf 3375405)) (node (node (lf 1400875) (lf 981902372551442460) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 9372081016405773746266) (lf 13490512069) (lf 13490512069)) (node (lf 1941675) (lf 7010609502809062080526) (lf 1941675) (lf 1941675)) (lf 3539291)))) (node (node (node (node (lf 1204357) (lf 3285391) (lf 1204357) (lf 1204357)) (node (lf 90673421238057828838834188) (lf 1135039055815114780) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 13893197963) (lf 1022405085738827788) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 7969714097152671875092) (lf 16175177957) (lf 16175177957))) (node (node (lf 81000834017453136398098436) (lf 1116987274514333740) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 1080961229026295952) (lf 9371981913024715604014) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 132505178595533) (lf 1022435873407041568) (lf 132505178595533) (lf 132505178595533)) (node (lf 8121131061) (lf 6125057710773940551712) (lf 8121131061) (lf 8121131061))) (node (node (lf 963870386017198214) (lf 1135024762902249558) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1126004373065261226) (lf 8855473083357955145782) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 2040025) (lf 5903624713299868942348) (lf 2040025) (lf 2040025)) (node (lf 1024121) (lf 7674692308155511570480) (lf 1024121) (lf 1024121))) (node (node (lf 1351717) (lf 1035923578652311580) (lf 1351717) (lf 1351717)) (node (lf 516129) (lf 9298239989218691383372) (lf 516129) (lf 516129)) (node (lf 1044961022799544484) (lf 8560280119092047478796) (lf 1044961022799544484) (lf 1044961022799544484)) (lf 3178809))) (node (node (node (lf 565253) (lf 3506557) (lf 565253) (lf 565253)) (node (lf 8707655931444491223180) (lf 8486340038001930223660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114897932) (lf 1022405085873045518) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449927727) (lf 8117414150532183326740) (lf 7449927727) (lf 7449927727))) (node (node (lf 927837190347636870) (lf 819754097153851444) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 33538930286613) (lf 9297996781644673400884) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728707) (lf 1022431475763118118) (lf 1728707) (lf 1728707)) (node (lf 16712130743) (lf 8117360113933724549152) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805780629) (lf 1035953267547095140) (lf 10805780629) (lf 10805780629)) (node (lf 8389107741) (lf 9298077849736501100602) (lf 8389107741) (lf 8389107741)) (node (lf 1567303803656044572) (lf 8117243009348296425484) (lf 1567303803656044572) (lf 1567303803656044572)) (node (lf 3195149) (lf 972881979022753848) (lf 3195149) (lf 3195149))) (node (node (lf 56628540203047) (lf 1116992771199516700) (lf 56628540203047) (lf 56628540203047)) (node (lf 14161600707) (lf 9298276019115222040654) (lf 14161600707) (lf 14161600707)) (node (lf 66527500754985) (lf 6051252710184853962766) (lf 66527500754985) (lf 66527500754985)) (lf 3375437))) (node (node (node (lf 598041) (lf 102263507337244) (lf 598041) (lf 598041)) (node (lf 105015240155303) (lf 9372026947921477763116) (lf 105015240155303) (lf 105015240155303)) (node (lf 8707854107422429315212) (lf 124804502323220) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7583965233) (lf 7305631311597431685142) (lf 7583965233) (lf 7583965233))) (node (node (lf 10805715085) (lf 1026920779524898870) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930775) (lf 9372062981116543303732) (lf 34638441930775) (lf 34638441930775)) (node (lf 120960776290452) (lf 127558583386168) (lf 120960776290452) (lf 120960776290452)) (node (lf 16712122584) (lf 8560145022098342395936) (lf 16712122584) (lf 16712122584))) (node (node (lf 4093878293) (lf 1135033558995271782) (lf 4093878293) (lf 4093878293)) (node (lf 8523341883) (lf 9298140900131284402234) (lf 8523341883) (lf 8523341883)) (node (lf 2089175) (lf 7010501415318493364236) (lf 2089175) (lf 2089175)) (lf 3391773)) (node (node (lf 3288670245) (lf 1035940071326973980) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489772093574) (lf 9150612001129799385178) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150666052578913616040) (lf 7010510423617259749390) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490135))) (node (node (node (lf 1646761) (lf 131950455947292) (lf 1646761) (lf 1646761)) (node (lf 3288719405) (lf 8855274920576303972398) (lf 3288719405) (lf 3288719405)) (node (lf 113813078204559) (lf 1022431474689376278) (lf 113813078204559) (lf 113813078204559)) (node (lf 811059) (lf 855766396733685782) (lf 811059) (lf 811059))) (node (node (lf 945853788350218387) (lf 1135019265209892940) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1107989974220062870) (lf 9371864823832450269238) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 119311441649815) (lf 1044943973456347206) (lf 119311441649815) (lf 119311441649815)) (node (lf 139105000063196) (lf 8560081973902582349860) (lf 139105000063196) (lf 139105000063196))) (node (node (lf 270359) (lf 819749693805658140) (lf 270359) (lf 270359)) (node (lf 105015911309487) (lf 8043744298613848326220) (lf 105015911309487) (lf 105015911309487)) (node (lf 843875) (lf 972854491232010252) (lf 843875) (lf 843875)) (lf 3506477)) (node (node (lf 3959775267) (lf 1135024762163740700) (lf 3959775267) (lf 3959775267)) (node (lf 14027399365) (lf 9298240002412830916708) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 7305766415188206534670) (lf 1958059) (lf 1958059)) (lf 3514795)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (node (lf 95119232770189) (lf 1144052852273938460) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679437) (lf 124803965452300) (lf 1679437) (lf 1679437)) (node (lf 16980484325) (lf 7010501419716539875348) (lf 16980484325) (lf 16980484325))) (node (node (lf 918813498284261508) (lf 819750798618968110) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 3959857203) (lf 9298276001523035996206) (lf 3959857203) (lf 3959857203)) (node (lf 14027432137) (lf 1022408385884373028) (lf 14027432137) (lf 14027432137)) (node (lf 2023543) (lf 7010501426313609642016) (lf 2023543) (lf 2023543))) (node (node (lf 2214797335) (lf 1026940570868416602) (lf 2214797335) (lf 2214797335)) (node (lf 4094124085) (lf 9298239977124063477814) (lf 4094124085) (lf 4094124085)) (node (lf 16711885001) (lf 7674512144379207122956) (lf 16711885001) (lf 16711885001)) (node (lf 3293443) (lf 7305793455477668479024) (lf 3293443) (lf 3293443))) (node (node (lf 88255274414891845003001860) (lf 1144009971319816220) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4094042145) (lf 9372081008709192351820) (lf 4094042145) (lf 4094042145)) (node (lf 108203214782563847118798918) (lf 6936642382528994508814) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3391803))) (node (node (node (lf 1613957) (lf 3408255) (lf 1613957) (lf 1613957)) (node (lf 1433647) (lf 9150512896649229615148) (lf 1433647) (lf 1433647)) (node (lf 121510062301381) (lf 124804099670030) (lf 121510062301381) (lf 121510062301381)) (node (lf 16175194343) (lf 8560145015501272629268) (lf 16175194343) (lf 16175194343))) (node (node (lf 3288473615) (lf 963869285229969460) (lf 3288473615) (lf 3288473615)) (node (lf 93091568025198314593337380) (lf 9150503893848021368884) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1022421580829409328) (lf 14430134419) (lf 14430134419)) (node (lf 16577781975) (lf 936836688792453152) (lf 16577781975) (lf 16577781975))) (node (node (lf 483357) (lf 1117018059967332359) (lf 483357) (lf 483357)) (node (lf 139100906021045) (lf 8855364999165921312826) (lf 139100906021045) (lf 139100906021045)) (node (lf 16980353243) (lf 720652909951582220) (lf 16980353243) (lf 16980353243)) (node (lf 3162383) (lf 972886377069330488) (lf 3162383) (lf 3162383))) (node (node (lf 88859811120685952419553286) (lf 927843783054671900) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 13758963909) (lf 9150566962934502342742) (lf 13758963909) (lf 13758963909)) (node (lf 136905372803303) (lf 6936696425724523053070) (lf 136905372803303) (lf 136905372803303)) (lf 3440975))) (node (node (node (lf 1253511) (lf 117656804573212) (lf 1253511) (lf 1253511)) (node (lf 131403519221903) (lf 9150395804158429397038) (lf 131403519221903) (lf 131403519221903)) (node (lf 12322920481182758551622) (lf 1022425976996937748) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507057856721) (lf 8560009908611962896406) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 14027071633) (lf 1144014369836744758) (lf 14027071633) (lf 14027071633)) (node (lf 93696104730989123407855638) (lf 7896044233139708969014) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1761367) (lf 1130524465366270012) (lf 1761367) (lf 1761367)) (node (lf 1024123) (lf 7969885240535582031904) (lf 1024123) (lf 1024123))) (node (node (lf 6241624093) (lf 1135039056553410672) (lf 6241624093) (lf 6241624093)) (node (lf 516143) (lf 9298194943326812946490) (lf 516143) (lf 516143)) (node (lf 1810649) (lf 747674507715854348) (lf 1810649) (lf 1810649)) (lf 3178789)) (node (node (lf 7046832169) (lf 1144026463994478620) (lf 7046832169) (lf 7046832169)) (node (lf 5973286983) (lf 9150621008329054142554) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 7010555459613533536270) (lf 892971) (lf 892971)) (lf 3227993))) (node (node (node (lf 106507) (lf 138547391594524) (lf 106507) (lf 106507)) (node (lf 7583703085) (lf 7896125293534955274286) (lf 7583703085) (lf 7583703085)) (node (lf 131405532684431) (lf 1022407286104293408) (lf 131405532684431) (lf 131405532684431)) (node (lf 2023651) (lf 1044917583901818902) (lf 2023651) (lf 2023651))) (node (node (lf 10182836929063844724740) (lf 981897977524863054) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825655849) (lf 9150512902146787754038) (lf 3825655849) (lf 3825655849)) (node (lf 9076770979996205891734) (lf 1022438076188426328) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2089087) (lf 8117360117232259432486) (lf 2089087) (lf 2089087))) (node (node (lf 4228128783) (lf 1080958476085461020) (lf 4228128783) (lf 4228128783)) (node (lf 105015844192430) (lf 9150548943038434689100) (lf 105015844192430) (lf 105015844192430)) (node (lf 1859747) (lf 8117414146134136815628) (lf 1859747) (lf 1859747)) (lf 3457327)) (node (node (lf 11745452195) (lf 1135026961187029020) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 9372081021903331885156) (lf 15638077641) (lf 15638077641)) (node (lf 2056363) (lf 7674728318260832927758) (lf 2056363) (lf 2056363)) (lf 3457381)))) (node (node (node (node (lf 1597579) (lf 3449251) (lf 1597579) (lf 1597579)) (node (lf 103915728511117) (lf 9150395803058917769260) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132727140421) (lf 1022425976460066828) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484269) (lf 7231871355800711905300) (lf 16980484269) (lf 16980484269))) (node (node (lf 1171471) (lf 981880385204600878) (lf 1171471) (lf 1171471)) (node (lf 12550840499) (lf 7600878312461798129716) (lf 12550840499) (lf 12550840499)) (node (lf 132505178579089) (lf 1022424878559035428) (lf 132505178579089) (lf 132505178579089)) (node (lf 8523800663) (lf 747685502832132128) (lf 8523800663) (lf 8523800663))) (node (node (lf 3825410069) (lf 1117012563281772634) (lf 3825410069) (lf 3825410069)) (node (lf 33539064504365) (lf 9372080996614564446262) (lf 33539064504365) (lf 33539064504365)) (node (lf 14832853203) (lf 5903633720499123699724) (lf 14832853203) (lf 14832853203)) (node (lf 3383707) (lf 7969930285327948841008) (lf 3383707) (lf 3383707))) (node (node (lf 125905692598437) (lf 1080962874132037660) (lf 125905692598437) (lf 125905692598437)) (node (lf 466993) (lf 8486484171881704013902) (lf 466993) (lf 466993)) (node (lf 9076870068535266394310) (lf 6493929531958414721038) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3350935))) (node (node (node (lf 581639) (lf 3539327) (lf 581639) (lf 581639)) (node (lf 34637770711055) (lf 9371909854331165917228) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323533) (lf 891790799799894030) (lf 130306155323533) (lf 130306155323533)) (node (lf 17114718439) (lf 8117540251321749930004) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957261) (lf 1080962875541815348) (lf 5435957261) (lf 5435957261)) (node (lf 103915996881045) (lf 9150566944242804670516) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564352149) (lf 1022435874480783408) (lf 14564352149) (lf 14564352149)) (node (lf 8121032793) (lf 7674692299359418548256) (lf 8121032793) (lf 8121032793))) (node (node (lf 745491) (lf 1080990361923141637) (lf 745491) (lf 745491)) (node (lf 1135011022429913260) (lf 8486466146488078221370) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1810637) (lf 7305631306099873546252) (lf 1810637) (lf 1810637)) (node (lf 3195157) (lf 8560262131081817030716) (lf 3195157) (lf 3195157))) (node (node (lf 8486322021408760414342) (lf 1035930175722176540) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 8855473100950141190230) (lf 1630279) (lf 1630279)) (node (lf 136904835899561) (lf 7674566188674247294990) (lf 136904835899561) (lf 136904835899561)) (lf 3211601))) (node (node (node (lf 1253509) (lf 125353386082332) (lf 1253509) (lf 1253509)) (node (lf 131404458745999) (lf 7600878309163263246382) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448523) (lf 1044959918052671508) (lf 14027448523) (lf 14027448523)) (node (lf 1085498367919587536) (lf 792716001547780118) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 1543675923) (lf 1116994971095728186) (lf 1543675923) (lf 1543675923)) (node (lf 105015642841239) (lf 9150422830154240180278) (lf 105015642841239) (lf 105015642841239)) (node (lf 12618104419557713788950) (lf 1022425980218163268) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 2072827) (lf 8560226086891635212320) (lf 2072827) (lf 2072827))) (node (node (lf 33537319477261) (lf 1135043454465704056) (lf 33537319477261) (lf 33537319477261)) (node (lf 4228341815) (lf 9372026955618059157562) (lf 4228341815) (lf 4228341815)) (node (lf 1777825) (lf 7231916387398939181068) (lf 1777825) (lf 1777825)) (lf 3162407)) (node (node (lf 15637749927) (lf 1080977167783411740) (lf 15637749927) (lf 15637749927)) (node (lf 7047028805) (lf 9298239996915272777818) (lf 7047028805) (lf 7047028805)) (node (lf 1958125) (lf 855761998687174670) (lf 1958125) (lf 1958125)) (lf 3391835))) (node (node (node (lf 11476787339) (lf 783720902088310828) (lf 11476787339) (lf 11476787339)) (node (lf 132503030849709) (lf 8855401021365870575662) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843434573) (lf 124805307629600) (lf 62127843434573) (lf 62127843434573)) (node (lf 2056403) (lf 7305766419586253045782) (lf 2056403) (lf 2056403))) (node (node (lf 810731505810817156) (lf 1135020364721520718) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1531963) (lf 9150548930943806783542) (lf 1531963) (lf 1531963)) (node (lf 1549304248486510616) (lf 5534662810227242549260) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 1148555360443678910) (lf 990883183661088806) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 1288063580436086798) (lf 810743593928343580) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 139650796011694) (lf 9150566957436944203852) (lf 139650796011694) (lf 139650796011694)) (node (lf 107598678076773038304280644) (lf 8560145011103226118156) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3375413)) (node (node (lf 12550758539) (lf 1117018059967332380) (lf 12550758539) (lf 12550758539)) (node (lf 6107537483) (lf 9372063008604333998182) (lf 6107537483) (lf 6107537483)) (node (lf 7584194661) (lf 7010438369321756573716) (lf 7584194661) (lf 7584194661)) (lf 3457383))))) (node (node (node (node (node (lf 548875) (lf 3457387) (lf 548875) (lf 548875)) (node (lf 33538124849165) (lf 1135033558256893980) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 9372081032898448162936) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 6936696429023057936404) (lf 8389501005) (lf 8389501005))) (node (node (lf 80999653353768227677749252) (lf 963864887183458348) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 797232803100295312) (lf 9298140893534214635566) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396716465226540187664) (lf 1022424878290599968) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 1126035161941164210) (lf 8117459187627968741398) (lf 1126035161941164210) (lf 1126035161941164210))) (node (node (lf 819738705199775878) (lf 1035945571099918422) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 103916399648939) (lf 9298140897932261146678) (lf 103916399648939) (lf 103916399648939)) (node (lf 16711885015) (lf 7969633027961332547596) (lf 16711885015) (lf 16711885015)) (node (lf 1040505) (lf 846773490995888176) (lf 1040505) (lf 1040505))) (node (node (lf 2617548835) (lf 963865983540641820) (lf 2617548835) (lf 2617548835)) (node (lf 4228325409) (lf 9150611993433217990732) (lf 4228325409) (lf 4228325409)) (node (lf 1062977070778040516) (lf 8560226075896518934540) (lf 1062977070778040516) (lf 1062977070778040516)) (lf 3424567))) (node (node (node (lf 106501) (lf 3416479) (lf 106501) (lf 106501)) (node (lf 130304812884109) (lf 9297978762848117375020) (lf 130304812884109) (lf 130304812884109)) (node (lf 100344237589254090412032012) (lf 1044959917515800588) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584210991) (lf 855765297222058004) (lf 7584210991) (lf 7584210991))) (node (node (lf 927820697673220230) (lf 1135002772535476270) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 12550824083) (lf 9297978767246163886132) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 1022421580158320678) (lf 6107619411) (lf 6107619411)) (node (lf 17114800375) (lf 6936768493214165762080) (lf 17114800375) (lf 17114800375))) (node (node (lf 10268893333) (lf 1144034160575987719) (lf 10268893333) (lf 10268893333)) (node (lf 8389107765) (lf 8486421110491804434490) (lf 8389107765) (lf 8389107765)) (node (lf 51133398229021) (lf 7305586270103599759372) (lf 51133398229021) (lf 51133398229021)) (node (lf 3293449) (lf 972880879511109688) (lf 3293449) (lf 3293449))) (node (node (lf 8412526040113556504708) (lf 918834384642424860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13356277955) (lf 9150666037728258162766) (lf 13356277955) (lf 13356277955)) (node (lf 66527500755045) (lf 7305586271203111387150) (lf 66527500755045) (lf 66527500755045)) (lf 3260741))) (node (node (node (lf 204817) (lf 98965106622492) (lf 204817) (lf 204817)) (node (lf 91277957943849737030778894) (lf 9371981911925203976236) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8117504253868195217548) (lf 1022407285298987028) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161873) (lf 6936696430122569564182) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805715087) (lf 927841587722567734) (lf 10805715087) (lf 10805715087)) (node (lf 103366241058964) (lf 9150666023434607001652) (lf 103366241058964) (lf 103366241058964)) (node (lf 14564237461) (lf 124807857881144) (lf 14564237461) (lf 14564237461)) (node (lf 136905775456473) (lf 7674701306558673305632) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4093911069) (lf 1117019159478976519) (lf 4093911069) (lf 4093911069)) (node (lf 4228341815) (lf 8486484160886587736122) (lf 4228341815) (lf 4228341815)) (node (lf 1794255) (lf 6125057699778824273932) (lf 1794255) (lf 1794255)) (lf 3162391)) (node (node (lf 3288670247) (lf 927853678659469340) (lf 3288670247) (lf 3288670247)) (node (lf 7896134315035445444742) (lf 9372026971011221946454) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 8855486620552901755048) (lf 6936714440123032567822) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408215))) (node (node (node (lf 1646737) (lf 131948911755269) (lf 1646737) (lf 1646737)) (node (lf 8781505959783715618958) (lf 9150404811357684154414) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14027448463) (lf 855766399216762902) (lf 14027448463) (lf 14027448463)) (node (lf 1085497268139327664) (lf 8117360108436166410262) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 14161191059) (lf 1026932874152804428) (lf 14161191059) (lf 14161191059)) (node (lf 1107989974220161190) (lf 8855355989767643299894) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564384967) (lf 1022435875957178438) (lf 14564384967) (lf 14564384967)) (node (lf 8389566557) (lf 792723698129174564) (lf 8389566557) (lf 8389566557))) (node (node (lf 51131384569877) (lf 1144052852877934716) (lf 51131384569877) (lf 51131384569877)) (node (lf 69823216672815) (lf 8043708269816829296716) (lf 69823216672815) (lf 69823216672815)) (node (lf 14564335777) (lf 882782497342423052) (lf 14564335777) (lf 14564335777)) (lf 3391789)) (node (node (lf 3154485291) (lf 1035945568885194780) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 9298194966416557129828) (lf 14027399367) (lf 14027399367)) (node (lf 1958115) (lf 7674692289463813898254) (lf 1958115) (lf 1958115)) (lf 3195229)))) (node (node (node (node (lf 1335429) (lf 3482023) (lf 1335429) (lf 1335429)) (node (lf 97318390292645) (lf 1144046255204073500) (lf 97318390292645) (lf 97318390292645)) (node (lf 14698504387) (lf 1130491476795719692) (lf 14698504387) (lf 14698504387)) (node (lf 16980517101) (lf 8117288049742616723476) (lf 16980517101) (lf 16980517101))) (node (node (lf 112711552835723) (lf 1135001673023848492) (lf 112711552835723) (lf 112711552835723)) (node (lf 1080961228892078224) (lf 9150666020136072118318) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595529) (lf 1022438072430329888) (lf 132505178595529) (lf 132505178595529)) (node (lf 8389566565) (lf 6493992592248802672672) (lf 8389566565) (lf 8389566565))) (node (node (lf 963870385950048390) (lf 1144031962022789206) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1126003273486450858) (lf 9150620988537844842550) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 1777817) (lf 666609714423037964) (lf 1777817) (lf 1777817)) (node (lf 1024113) (lf 8117414165925346115632) (lf 1024113) (lf 1024113))) (node (node (lf 55528357437477) (lf 1080959575597105180) (lf 55528357437477) (lf 55528357437477)) (node (lf 4094107697) (lf 9372026965513663807564) (lf 4094107697) (lf 4094107697)) (node (lf 1062975421309026468) (lf 5534689832924518449166) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3277113))) (node (node (node (lf 1155205) (lf 3539325) (lf 1155205) (lf 1155205)) (node (lf 8707709976289488486540) (lf 9297996777246626889772) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 114912724082829) (lf 1022407284896333838) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735119) (lf 8560136008302017871892) (lf 8523735119) (lf 8523735119))) (node (node (lf 1187857) (lf 837768495663366196) (lf 1187857) (lf 1187857)) (node (lf 31339638464533) (lf 9371783757939645825076) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 1022435873809694758) (lf 1728659) (lf 1728659)) (node (lf 17114783975) (lf 8560081971703559094304) (lf 17114783975) (lf 17114783975))) (node (node (lf 14563877013) (lf 1080989263820882020) (lf 14563877013) (lf 14563877013)) (node (lf 33538661785629) (lf 9371864826031473524794) (lf 33538661785629) (lf 33538661785629)) (node (lf 1567320846287601692) (lf 6051252709085342334988) (lf 1567320846287601692) (lf 1567320846287601692)) (node (lf 3244301) (lf 990896377800671288) (lf 3244301) (lf 3244301))) (node (node (lf 88858040197222780681601030) (lf 1135007169977434140) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1613893) (lf 9372062995410194464846) (lf 1613893) (lf 1613893)) (node (lf 66528037642341) (lf 6125039686479826386958) (lf 66528037642341) (lf 66528037642341)) (lf 3457357))) (node (node (node (lf 79791760605869320014184452) (lf 102263641554972) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 97318524477583) (lf 9298276000423524368428) (lf 97318524477583) (lf 97318524477583)) (node (lf 8707854109071898083468) (lf 1022420479438716948) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 132507192074449) (lf 7674566193072293806102) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 11879456909) (lf 1080963975053443126) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 9372080995515052818484) (lf 31339772698647) (lf 31339772698647)) (node (lf 118761350267028) (lf 1022421581634715708) (lf 118761350267028) (lf 118761350267028)) (node (lf 136905708339416) (lf 7674728328156437577760) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6241361941) (lf 1144040757645852677) (lf 6241361941) (lf 6241361941)) (node (lf 4228309039) (lf 9371927876426256826426) (lf 4228309039) (lf 4228309039)) (node (lf 2089167) (lf 7231862344203410636812) (lf 2089167) (lf 2089167)) (lf 3408159)) (node (node (lf 3825541157) (lf 1080976068271767580) (lf 3825541157) (lf 3825541157)) (node (lf 8486466157489704943750) (lf 9298185953719744233562) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 893027) (lf 8117315068041846112270) (lf 893027) (lf 893027)) (lf 3539287))) (node (node (node (lf 7379454317793767374980) (lf 136348368306204) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 62125695688749) (lf 9150422825756193669166) (lf 62125695688749) (lf 62125695688749)) (node (lf 13893197967) (lf 1022435872735952918) (lf 13893197967) (lf 13893197967)) (node (lf 679987) (lf 891795194289520662) (lf 679987) (lf 679987))) (node (node (lf 1220629) (lf 1135019265344110668) (lf 1220629) (lf 1220629)) (node (lf 9076653868811560468630) (lf 7896134305132256542774) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 135804250415255) (lf 1022435876628267088) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105000063164) (lf 846766893926121508) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 270351) (lf 837764092583575580) (lf 270351) (lf 270351)) (node (lf 140200551866551) (lf 8412679180088710447180) (lf 140200551866551) (lf 140200551866551)) (node (lf 1876195) (lf 990868890009927692) (lf 1876195) (lf 1876195)) (lf 3359023)) (node (node (lf 3959775243) (lf 1144031961552699420) (lf 3959775243) (lf 3959775243)) (node (lf 14564270277) (lf 9372026978707803340900) (lf 14564270277) (lf 14564270277)) (node (lf 1859787) (lf 7674701296663068655630) (lf 1859787) (lf 1859787)) (lf 3375461)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (node (lf 103915460059277) (lf 8043564137036567134252) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388921925) (lf 1022420478901846028) (lf 44535388921925) (lf 44535388921925)) (node (lf 15906676941) (lf 6494001592850987663380) (lf 15906676941) (lf 15906676941))) (node (node (lf 7527046280383705464964) (lf 837765197128482862) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 3959873587) (lf 9372062977818008420398) (lf 3959873587) (lf 3959873587)) (node (lf 132505178579145) (lf 1022413883442593828) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147479) (lf 7231862355198526914592) (lf 8121147479) (lf 8121147479))) (node (node (lf 3825410071) (lf 1035947767908483077) (lf 3825410071) (lf 3825410071)) (node (lf 4094124077) (lf 9372026953419035902006) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 7969660049559096819724) (lf 16711884953) (lf 16711884953)) (node (lf 3416479) (lf 7674728336952530599984) (lf 3416479) (lf 3416479))) (node (node (lf 125905692565667) (lf 819754091852234780) (lf 125905692565667) (lf 125905692565667)) (node (lf 499761) (lf 8486466157483194499150) (lf 499761) (lf 499761)) (node (lf 108203214782563847118798886) (lf 7674512145478718750734) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3440955))) (node (node (node (lf 122887) (lf 3441023) (lf 122887) (lf 122887)) (node (lf 34637904994343) (lf 9371873825534146887724) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323589) (lf 78073580421134) (lf 130306155323589) (lf 130306155323589)) (node (lf 17114734831) (lf 8117459186528457113620) (lf 17114734831) (lf 17114734831))) (node (node (lf 5435957263) (lf 981883683739484212) (lf 5435957263) (lf 5435957263)) (node (lf 93091568025196665124454420) (lf 9150512901047276126260) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698569923) (lf 1022424879364341808) (lf 14698569923) (lf 14698569923)) (node (lf 16577781943) (lf 990879885126205472) (lf 16577781943) (lf 16577781943))) (node (node (lf 745501) (lf 1135032459349426276) (lf 745501) (lf 745501)) (node (lf 139100906021037) (lf 9150512904345811009594) (lf 139100906021037) (lf 139100906021037)) (node (lf 14832853197) (lf 6936696424625011425292) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 1044943972181000248) (lf 3211535) (lf 3211535))) (node (node (lf 127005875364007) (lf 963872580610506780) (lf 127005875364007) (lf 127005875364007)) (node (lf 15369576645) (lf 9298140915524447191126) (lf 15369576645) (lf 15369576645)) (node (lf 132506789404841) (lf 7010483402019495477262) (lf 132506789404841) (lf 132506789404841)) (lf 3457359))) (node (node (node (lf 1384583) (lf 119855693643804) (lf 1384583) (lf 1384583)) (node (lf 105015105904783) (lf 9371756733043346669614) (lf 105015105904783) (lf 105015105904783)) (node (lf 12322920481182758551566) (lf 1022431474555158548) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507057856689) (lf 738672806019235862) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 14027202705) (lf 1144014369970962486) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407757334) (lf 8043618185729653817398) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 48934106587207) (lf 1022424880303865918) (lf 48934106587207) (lf 48934106587207)) (node (lf 1040507) (lf 8117459193125526880288) (lf 1040507) (lf 1040507))) (node (node (lf 18143888187405) (lf 1144046255204073477) (lf 18143888187405) (lf 18143888187405)) (node (lf 8523341871) (lf 9371981919621785370682) (lf 8523341871) (lf 8523341871)) (node (lf 1810641) (lf 7231871351402665394188) (lf 1810641) (lf 1810641)) (lf 3195173)) (node (node (lf 7046897705) (lf 981897974504865820) (lf 7046897705) (lf 7046897705)) (node (lf 7047028807) (lf 9298194960918998990938) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 7674638246268285353998) (lf 909355) (lf 909355)) (lf 3277145))) (node (node (node (lf 9597722763) (lf 138547525812252) (lf 9597722763) (lf 9597722763)) (node (lf 91882494582086001678942224) (lf 8855355985369596788782) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 16040714383) (lf 1022408385615937568) (lf 16040714383) (lf 16040714383)) (node (lf 2023635) (lf 7010609507207108591638) (lf 2023635) (lf 2023635))) (node (node (lf 10182836931263069331460) (lf 1080977169192976462) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 8120639543) (lf 9298086854736732602422) (lf 8120639543) (lf 8120639543)) (node (lf 1777753) (lf 1044959922616074328) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 855775192826708006) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 188431) (lf 1116987273641295900) (lf 188431) (lf 188431)) (node (lf 1144019321196298414) (lf 9298122895628379537484) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 1876069) (lf 7231979437793722482700) (lf 1876069) (lf 1876069)) (lf 3506479)) (node (node (lf 12550791339) (lf 1144034160575987740) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 9298240003512342544486) (lf 15638143177) (lf 15638143177)) (node (lf 1663147) (lf 5903633724897170210836) (lf 1663147) (lf 1663147)) (lf 3539301)))) (node (node (node (node (lf 1335443) (lf 3187075) (lf 1335443) (lf 1335443)) (node (lf 130304812916909) (lf 9297969755648862617644) (lf 130304812916909) (lf 130304812916909)) (node (lf 44535388872717) (lf 1022431474018287628) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906480301) (lf 7674638249566820237332) (lf 15906480301) (lf 15906480301))) (node (node (lf 5301985295) (lf 1026916381478387758) (lf 5301985295) (lf 5301985295)) (node (lf 12148170915) (lf 7896026217641687826484) (lf 12148170915) (lf 12148170915)) (node (lf 16174948553) (lf 1022431475628900388) (lf 16174948553) (lf 16174948553)) (node (lf 8523800631) (lf 7010510433512864399392) (lf 8523800631) (lf 8523800631))) (node (node (lf 5972893717) (lf 1135026961791287386) (lf 5972893717) (lf 5972893717)) (node (lf 68723570860077) (lf 7600977394952135344186) (lf 68723570860077) (lf 68723570860077)) (node (lf 14832853195) (lf 6493929530858903093260) (lf 14832853195) (lf 14832853195)) (node (lf 3178761) (lf 8117504237917893689392) (lf 3178761) (lf 3178761))) (node (node (lf 125906229502117) (lf 1116991671687872540) (lf 125906229502117) (lf 125906229502117)) (node (lf 466977) (lf 8855419053356566134862) (lf 466977) (lf 466977)) (node (lf 9076870068535266394278) (lf 675618013189423118) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3408193))) (node (node (node (lf 1171591) (lf 94567060045852) (lf 1171591) (lf 1171591)) (node (lf 91276186993368266130636814) (lf 8855419034664868462636) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 121509793800333) (lf 1022431474152505358) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911023) (lf 8560280123490093989908) (lf 16040911023) (lf 16040911023))) (node (node (lf 3288604689) (lf 1116991672560844852) (lf 3288604689) (lf 3288604689)) (node (lf 103366241173668) (lf 9371927873127721943092) (lf 103366241173668) (lf 103366241173668)) (node (lf 14832787653) (lf 1044959919931719728) (lf 14832787653) (lf 14832787653)) (node (lf 8121032761) (lf 8117414157129253093408) (lf 8121032761) (lf 8121032761))) (node (node (lf 745483) (lf 1080990363332509798) (lf 745483) (lf 745483)) (node (lf 138551150198964) (lf 8855401027962940342330) (lf 138551150198964) (lf 138551150198964)) (node (lf 2072797) (lf 7674566187574735667212) (lf 2072797) (lf 2072797)) (node (lf 3227925) (lf 8560280145480326545468) (lf 3227925) (lf 3227925))) (node (node (lf 8486322024707362447494) (lf 1080966172666970140) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 47834057990211) (lf 9150621006130030886998) (lf 47834057990211) (lf 47834057990211)) (node (lf 136905372803273) (lf 7969714093854136991758) (lf 136905372803273) (lf 136905372803273)) (lf 3244369))) (node (node (node (lf 1384581) (lf 126450682527749) (lf 1384581) (lf 1384581)) (node (lf 7010555477762724118670) (lf 7896026214343152943150) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300559) (lf 1022405086409916438) (lf 114912858300559) (lf 114912858300559)) (node (lf 1085498367919587504) (lf 6936768487716607623190) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 172051) (lf 1116994971229945914) (lf 172051) (lf 172051)) (node (lf 105015642742935) (lf 9297996782744185028662) (lf 105015642742935) (lf 105015642742935)) (node (lf 12618104419557713690646) (lf 1022431477776384068) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 2089211) (lf 8117540257918819696672) (lf 2089211) (lf 2089211))) (node (node (lf 51129505521677) (lf 1135043454599921784) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341807) (lf 9298276008120105762874) (lf 4228341807) (lf 4228341807)) (node (lf 1712289) (lf 7674638245168773726220) (lf 1712289) (lf 1712289)) (lf 3211559)) (node (node (lf 11879653541) (lf 1117005965339246620) (lf 11879653541) (lf 11879653541)) (node (lf 5973352521) (lf 9372026973210245202010) (lf 5973352521) (lf 5973352521)) (node (lf 1941731) (lf 936826793187803150) (lf 1941731) (lf 1941731)) (lf 3440987))) (node (node (node (lf 13624270987) (lf 810742499852582956) (lf 13624270987) (lf 13624270987)) (node (lf 132503030849705) (lf 9150548926545760272430) (lf 132503030849705) (lf 132503030849705)) (node (lf 44535523155985) (lf 1022420480244023328) (lf 44535523155985) (lf 44535523155985)) (node (lf 2056371) (lf 7674701301061115166742) (lf 2056371) (lf 2056371))) (node (node (lf 1237015) (lf 1135020364855738446) (lf 1237015) (lf 1237015)) (node (lf 4228358203) (lf 9298122883533751631926) (lf 4228358203) (lf 4228358203)) (node (lf 12691900403601495359512) (lf 5903597691702104670220) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523849849) (lf 1044926379994841126) (lf 8523849849) (lf 8523849849))) (node (node (lf 1318945) (lf 819750793317302300) (lf 1318945) (lf 1318945)) (node (lf 1144019321196298414) (lf 9298140910026889052236) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 107598678076773038304280612) (lf 7674737324360576057356) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3424565)) (node (node (lf 6862972516324592599178) (lf 1135032458745249820) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107553867) (lf 9372081023002843512934) (lf 6107553867) (lf 6107553867)) (node (lf 7584194605) (lf 8117243013746342936596) (lf 7584194605) (lf 7584194605)) (lf 3506535))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3506539) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 90673421238059478307651620) (lf 1144040757645852700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893198019) (lf 1022395190134030348) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 7010483405318030360596) (lf 8389500973) (lf 8389500973))) (node (node (lf 81000833945388945089052676) (lf 1035922481221517356) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1080961229026328744) (lf 9371927869829187059758) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 12396716465226405969936) (lf 1022425977802244128) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389599349) (lf 8117504223624242528278) (lf 8389599349) (lf 8389599349))) (node (node (lf 963853893275631750) (lf 1080981567373705302) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 9224227824150620029098) (lf 9371927874227233570870) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16711885015) (lf 8117206980551277395980) (lf 16711885015) (lf 16711885015)) (node (lf 1040497) (lf 855780690384846896) (lf 1040497) (lf 1040497))) (node (node (lf 11208532131) (lf 981880382318559260) (lf 11208532131) (lf 11208532131)) (node (lf 516153) (lf 8855473095452583051340) (lf 516153) (lf 516153)) (node (lf 1062977070778040484) (lf 8117540246923703418892) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 3473719))) (node (node (node (lf 172037) (lf 3441021) (lf 172037) (lf 172037)) (node (lf 6936768500368374268044) (lf 9371765739143089799212) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 100344827939109294114947084) (lf 1022398488803180558) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 8523735143) (lf 990873288056438804) (lf 8523735143) (lf 8523735143))) (node (node (lf 7600842263877932630150) (lf 1144009971790233646) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 9371765743541136310324) (lf 1482805) (lf 1482805)) (node (lf 1761491) (lf 1022424878693253158) (lf 1761491) (lf 1761491)) (node (lf 16712130791) (lf 7010555469509138186272) (lf 16712130791) (lf 16712130791))) (node (node (lf 10805780631) (lf 1144034161180262490) (lf 10805780631) (lf 10805780631)) (node (lf 4094009373) (lf 8855355991966666555450) (lf 4094009373) (lf 4094009373)) (node (lf 68725718605853) (lf 7674521151578461880332) (lf 68725718605853) (lf 68725718605853)) (node (lf 3326217) (lf 990895278289027128) (lf 3326217) (lf 3326217))) (node (node (lf 1368103) (lf 981884780365135900) (lf 1368103) (lf 1368103)) (node (lf 13624713411) (lf 9298239990318203011150) (lf 13624713411) (lf 13624713411)) (node (lf 57731273498665) (lf 7674521152677973508110) (lf 57731273498665) (lf 57731273498665)) (lf 3260743))) (node (node (node (lf 335889) (lf 100064484048924) (lf 335889) (lf 335889)) (node (lf 105015240155307) (lf 9150666019036560490540) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707800064226900869260) (lf 1022408384810631188) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7584161841) (lf 7010483406417541988374) (lf 7584161841) (lf 7584161841))) (node (node (lf 11879456911) (lf 927841587856785462) (lf 11879456911) (lf 11879456911)) (node (lf 1499191) (lf 9372026952319524274228) (lf 1499191) (lf 1499191)) (node (lf 14832672917) (lf 124808529051704) (lf 14832672917) (lf 14832672917)) (node (lf 136905708339416) (lf 7969849211738563002400) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 6241394717) (lf 1135033558256893957) (lf 6241394717) (lf 6241394717)) (node (lf 4228341807) (lf 8855419042361449857082) (lf 4228341807) (lf 4228341807)) (node (lf 2089179) (lf 6493992581253686394892) (lf 2089179) (lf 2089179)) (lf 3277079)) (node (node (lf 3825541159) (lf 963882476215304220) (lf 3825541159) (lf 3825541159)) (node (lf 8486430125394151096454) (lf 9298276023513268551766) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 9150634525732254580904) (lf 7674584203072756809742) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424599))) (node (node (node (lf 1384601) (lf 131950321729564) (lf 1384601) (lf 1384601)) (node (lf 8781505959233624260750) (lf 9297978763947629002798) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405666967695) (lf 1022424877619511318) (lf 131405666967695) (lf 131405666967695)) (node (lf 958515) (lf 8560081966206000955414) (lf 958515) (lf 958515))) (node (node (lf 12013723795) (lf 1080976069681348684) (lf 12013723795) (lf 12013723795)) (node (lf 1107989974220161174) (lf 9150503894947532996662) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16577667287) (lf 1022438074980466758) (lf 16577667287) (lf 16577667287)) (node (lf 8389369917) (lf 6936768495413189017636) (lf 8389369917) (lf 8389369917))) (node (node (lf 51131384569869) (lf 783720896249823260) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523341879) (lf 8855365009061525962828) (lf 8523341879) (lf 8523341879)) (node (lf 120960776274080) (lf 891789696731381772) (lf 120960776274080) (lf 120960776274080)) (lf 3440941)) (node (node (lf 3959791659) (lf 1080981565829988380) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 9371981942711529554020) (lf 14564270279) (lf 14564270279)) (node (lf 2056431) (lf 8117414147233648443406) (lf 2056431) (lf 2056431)) (lf 3342685)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (node (lf 103915728511147) (lf 1135043453861691420) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698504331) (lf 1022408384273760268) (lf 14698504331) (lf 14698504331)) (node (lf 16175177933) (lf 8560009907512451268628) (lf 16175177933) (lf 16175177933))) (node (node (lf 112711552868493) (lf 1144008872278605868) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466419) (lf 9298239972726016966702) (lf 1466419) (lf 1466419)) (node (lf 16174948559) (lf 1130524463487221792) (lf 16174948559) (lf 16174948559)) (node (lf 8389566517) (lf 738678303577374752) (lf 8389566517) (lf 8389566517))) (node (node (lf 1253401) (lf 1144031962157006934) (lf 1253401) (lf 1253401)) (node (lf 1126004372998078634) (lf 9298194941127789690934) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 16711885001) (lf 6936642381429482881036) (lf 16711885001) (lf 16711885001)) (node (lf 991345) (lf 8560136023695180660784) (lf 991345) (lf 991345))) (node (node (lf 55528894341157) (lf 1116988373152940060) (lf 55528894341157) (lf 55528894341157)) (node (lf 4094107681) (lf 9298276018015710412876) (lf 4094107681) (lf 4094107681)) (node (lf 1892455) (lf 5903624714399380570126) (lf 1892455) (lf 1892455)) (lf 3309881))) (node (node (node (lf 1220741) (lf 3359103) (lf 1220741) (lf 1220741)) (node (lf 8707709974640019669132) (lf 9371783753541599313964) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1022408384407977998) (lf 112713566560397) (lf 112713566560397)) (node (lf 8523735087) (lf 7231979442191768993812) (lf 8523735087) (lf 8523735087))) (node (node (lf 1140973581) (lf 918833288956182580) (lf 1140973581) (lf 1140973581)) (node (lf 33538661720085) (lf 7896125296833490157620) (lf 33538661720085) (lf 33538661720085)) (node (lf 14698602707) (lf 1044959919260631078) (lf 14698602707) (lf 14698602707)) (node (lf 17114783959) (lf 846764694902865952) (lf 17114783959) (lf 17114783959))) (node (node (lf 14563942553) (lf 1117018059967332357) (lf 14563942553) (lf 14563942553)) (node (lf 68723570810925) (lf 8043708259921224646714) (lf 68723570810925) (lf 68723570810925)) (node (lf 1810651) (lf 6125039685380314759180) (lf 1810651) (lf 1810651)) (node (lf 3260685) (lf 1044939574134423608) (lf 3260685) (lf 3260685))) (node (node (lf 88859811084653856798556166) (lf 1144014369366392860) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11953832472922519257092) (lf 9372081009808703979598) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 66527500738633) (lf 6493974567954688507918) (lf 66527500738633) (lf 66527500738633)) (lf 3490125))) (node (node (node (lf 1106053) (lf 112159112134684) (lf 1106053) (lf 1106053)) (node (lf 105015240155279) (lf 9372062976718496792620) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695823) (lf 1022421578950361108) (lf 1695823) (lf 1695823)) (node (lf 132507192074417) (lf 7969714098252183502870) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 14026940557) (lf 1116992772072472630) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 7527109351664846848054) (lf 34638307581975) (lf 34638307581975)) (node (lf 120960373522580) (lf 1022424880169648188) (lf 120960373522580) (lf 120960373522580)) (node (lf 136905708339416) (lf 8117450185926272122912) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 4093878285) (lf 1144040758115811430) (lf 4093878285) (lf 4093878285)) (node (lf 516151) (lf 9371972912422530613306) (lf 516151) (lf 516151)) (node (lf 17114554575) (lf 8117306059743079727116) (lf 17114554575) (lf 17114554575)) (lf 3440927)) (node (node (lf 7046766629) (lf 1117004865827602460) (lf 7046766629) (lf 7046766629)) (node (lf 1646665) (lf 9371972930014716657754) (lf 1646665) (lf 1646665)) (node (lf 1007725) (lf 792711603501269006) (lf 1007725) (lf 1007725)) (lf 3178841))) (node (node (node (lf 1138699) (lf 136347495137287) (lf 1138699) (lf 1138699)) (node (lf 7583703087) (lf 9297996778346138517550) (lf 7583703087) (lf 7583703087)) (node (lf 16040714439) (lf 1022438071759241238) (lf 16040714439) (lf 16040714439)) (node (lf 111830139851395718072385586) (lf 936831191234314262) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 83417800140907063963435012) (lf 1144026464464650316) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655861) (lf 8043708257722201391158) (lf 3825655861) (lf 3825655861)) (node (lf 14430134423) (lf 1022438075651555408) (lf 14430134423) (lf 14430134423)) (node (lf 139104999932092) (lf 891802890870915108) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 516129) (lf 918828887084204060) (lf 516129) (lf 516129)) (node (lf 140200551866543) (lf 8486466156383682871372) (lf 140200551866543) (lf 140200551866543)) (node (lf 1892579) (lf 7674692288364302270476) (lf 1892579) (lf 1892579)) (lf 3408175)) (node (node (lf 11745468587) (lf 1080983764853276700) (lf 11745468587) (lf 11745468587)) (node (lf 15638012101) (lf 9298276031209849946212) (lf 15638012101) (lf 15638012101)) (node (lf 1859755) (lf 7969849201842958352398) (lf 1859755) (lf 1859755)) (lf 3391845)))) (node (node (node (node (lf 1204363) (lf 3252619) (lf 1204363) (lf 1204363)) (node (lf 103915728511141) (lf 9371729710346070769708) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132458688581) (lf 1022421578413490188) (lf 51132458688581) (lf 51132458688581)) (node (lf 15906676909) (lf 747678905762365460) (lf 15906676909) (lf 15906676909))) (node (node (lf 918828891447050372) (lf 918829990421299246) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 3691405347) (lf 9372080992216517935150) (lf 3691405347) (lf 3691405347)) (node (lf 16174948557) (lf 124805576065060) (lf 16174948557) (lf 16174948557)) (node (lf 8121147447) (lf 8117306070738196004896) (lf 8121147447) (lf 8121147447))) (node (node (lf 5972893719) (lf 1035947770123173978) (lf 5972893719) (lf 5972893719)) (node (lf 4094124061) (lf 9298276005921082507318) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 8117234002149041668108) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 8117450194722365145136) (lf 3514795) (lf 3514795))) (node (node (lf 125906229436579) (lf 837768490630152220) (lf 125906229436579) (lf 125906229436579)) (node (lf 499745) (lf 8855401038958056620110) (lf 499745) (lf 499745)) (node (lf 108203214782563297027211302) (lf 8117234003248553295886) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3473723))) (node (node (node (lf 188423) (lf 3473791) (lf 188423) (lf 188423)) (node (lf 26941189316623) (lf 9150548925446248644652) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 1022424877082640398) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194319) (lf 8117504222524730900500) (lf 16175194319) (lf 16175194319))) (node (node (lf 2214731789) (lf 1026919680013271092) (lf 2214731789) (lf 2214731789)) (node (lf 103915996995733) (lf 8043744285419708792884) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569875) (lf 1022425978875985968) (lf 14698569875) (lf 14698569875)) (node (lf 16577650871) (lf 7010609512704666730528) (lf 16577650871) (lf 16577650871))) (node (node (lf 6107389981) (lf 1144039658604183652) (lf 6107389981) (lf 6107389981)) (node (lf 139100905971885) (lf 9298086856935755857978) (lf 139100905971885) (lf 139100905971885)) (node (lf 16980353243) (lf 7010483400919983849484) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 7231979464182001549372) (lf 3244303) (lf 3244303))) (node (node (lf 6715398561535624495238) (lf 981886979388424220) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 15369609413) (lf 9371927891819419615318) (lf 15369609413) (lf 15369609413)) (node (lf 136905372803301) (lf 7231844330904412749838) (lf 136905372803301) (lf 136905372803301)) (lf 3490127))) (node (node (node (lf 1646727) (lf 119855827861532) (lf 1646727) (lf 1646727)) (node (lf 105015105872015) (lf 6863008546213539004462) (lf 105015105872015) (lf 105015105872015)) (node (lf 12322920481182758518798) (lf 1022435872601735188) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507057660081) (lf 7010510428015306260502) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 7674638256168252850316) (lf 963872583764852794) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 93696104730988573316399126) (lf 8412553067204515938358) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 48934106488855) (lf 1022435875420307518) (lf 48934106488855) (lf 48934106488855)) (node (lf 1007707) (lf 7969930276531855818784) (lf 1007707) (lf 1007707))) (node (node (lf 33537319477269) (lf 1144046255673950320) (lf 33537319477269) (lf 33537319477269)) (node (lf 1040447) (lf 9150666026733141884986) (lf 1040447) (lf 1040447)) (node (lf 1810593) (lf 8117315066942334484492) (lf 1810593) (lf 1810593)) (lf 3260709)) (node (node (lf 11342766245) (lf 1026933971449659420) (lf 11342766245) (lf 11342766245)) (node (lf 5436416069) (lf 9371981937213971415130) (lf 5436416069) (lf 5436416069)) (node (lf 614443) (lf 8117360104038119899150) (lf 614443) (lf 614443)) (lf 3342681))) (node (node (node (lf 11476770955) (lf 139646903238684) (lf 11476770955) (lf 11476770955)) (node (lf 97318524526761) (lf 9150512897748741242926) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781587041621250719886) (lf 1022413883174158368) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 2023603) (lf 7674692293861860409366) (lf 2023603) (lf 2023603))) (node (node (lf 12147925139) (lf 1080977169327194190) (lf 12147925139) (lf 12147925139)) (node (lf 8120639541) (lf 8043744286519220420662) (lf 8120639541) (lf 8120639541)) (node (lf 1549304248486510664) (lf 1044959922884509788) (lf 1549304248486510664) (lf 1549304248486510664)) (node (lf 17114783935) (lf 882796790993584166) (lf 17114783935) (lf 17114783935))) (node (node (lf 516119) (lf 1135001672419213340) (lf 516119) (lf 516119)) (node (lf 139650796044470) (lf 9371909871923351961676) (lf 139650796044470) (lf 139650796044470)) (node (lf 57731139018789) (lf 7969849200743446724620) (lf 57731139018789) (lf 57731139018789)) (lf 3522863)) (node (node (lf 11745452171) (lf 1035953265466703900) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 9372026979807314968678) (lf 1663051) (lf 1663051)) (node (lf 9224444023323630321834) (lf 6124994653782087483412) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3408231)))) (node (node (node (node (lf 1597587) (lf 3219847) (lf 1597587) (lf 1597587)) (node (lf 130304007577741) (lf 9371756731943835041836) (lf 130304007577741) (lf 130304007577741)) (node (lf 51132727140365) (lf 1022435872064864268) (lf 51132727140365) (lf 51132727140365)) (node (lf 1957999) (lf 8117360107336654782484) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723237347941498886) (lf 1035923580733145134) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12550856883) (lf 8043600170231632674868) (lf 12550856883) (lf 12550856883)) (node (lf 16174948497) (lf 1044959919126413348) (lf 16174948497) (lf 16174948497)) (node (lf 7986798679) (lf 7231871362397781671968) (lf 7986798679) (lf 7986798679))) (node (node (lf 3825475609) (lf 1135026961187028999) (lf 3825475609) (lf 3825475609)) (node (lf 68723570860061) (lf 7896125300132025040954) (lf 68723570860061) (lf 68723570860061)) (node (lf 1126020867820241098) (lf 675616913677795340) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3211529) (lf 8560280138883256778800) (lf 3211529) (lf 3211529))) (node (node (lf 6641602578041397330052) (lf 1135006070465789980) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 401441) (lf 9150566958536455831630) (lf 401441) (lf 401441)) (node (lf 9076870067985174806694) (lf 6936651389728249266190) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3522881))) (node (node (node (lf 1237127) (lf 95666437472284) (lf 1237127) (lf 1237127)) (node (lf 91277957943850287122169894) (lf 9150566939844758159404) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 130305886822541) (lf 1022435872199081998) (lf 130305886822541) (lf 130305886822541)) (node (lf 17114718383) (lf 6125039690877872898070) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436088337) (lf 1135006071070359604) (lf 5436088337) (lf 5436088337)) (node (lf 103366241173652) (lf 9150611980239078457396) (lf 103366241173652) (lf 103366241173652)) (node (lf 14161584277) (lf 124807186710584) (lf 14161584277) (lf 14161584277)) (node (lf 8120901689) (lf 8560136014899087638560) (lf 8120901689) (lf 8120901689))) (node (node (lf 745531) (lf 1080990363466727526) (lf 745531) (lf 745531)) (node (lf 138551150198956) (lf 9150548933142830039098) (lf 138551150198956) (lf 138551150198956)) (node (lf 16980353229) (lf 7969714092754625363980) (lf 16980353229) (lf 16980353229)) (node (lf 3277077) (lf 8560262132181328658494) (lf 3277077) (lf 3277077))) (node (node (lf 8486322024707295297670) (lf 1116994970222805020) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 56630687948871) (lf 9298194958719975735382) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803241) (lf 8117288046444081840142) (lf 136905372803241) (lf 136905372803241)) (lf 3260753))) (node (node (node (lf 1646725) (lf 126452763508764) (lf 1646725) (lf 1646725)) (node (lf 8781505959783715651750) (lf 8043600166933097791534) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14027448519) (lf 1022408384944848918) (lf 14027448519) (lf 14027448519)) (node (lf 8892402629997261095088) (lf 7010555464011580047382) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 188435) (lf 1135009369605242938) (lf 188435) (lf 188435)) (node (lf 135802505322663) (lf 9371783759039157452854) (lf 135802505322663) (lf 135802505322663)) (node (lf 12618104419007622332438) (lf 1022435875822960708) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056411) (lf 8560280130087163756576) (lf 2056411) (lf 2056411))) (node (node (lf 51131384602653) (lf 1144050653720461432) (lf 51131384602653) (lf 51131384602653)) (node (lf 69823216705583) (lf 9372062984415078187066) (lf 69823216705583) (lf 69823216705583)) (node (lf 14832836817) (lf 7969786150348663422988) (lf 14832836817) (lf 14832836817)) (lf 3260711)) (node (node (lf 15637749925) (lf 1135020364117164060) (lf 15637749925) (lf 15637749925)) (node (lf 7047094345) (lf 9298276025712291807322) (lf 7047094345) (lf 7047094345)) (node (lf 2056429) (lf 990869989521555470) (lf 2056429) (lf 2056429)) (lf 3473755))) (node (node (node (lf 909820592747806859) (lf 819749699107340332) (lf 909820592747806859) (lf 909820592747806859)) (node (lf 132503030849681) (lf 9298122879135705120814) (lf 132503030849681) (lf 132503030849681)) (node (lf 12396716465226540220488) (lf 1130506871300915232) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1859795) (lf 7969849206241004863510) (lf 1859795) (lf 1859795))) (node (node (lf 5838921751) (lf 1144027563976278094) (lf 5838921751) (lf 5838921751)) (node (lf 94905178124558541550665770) (lf 8486484158687564480566) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691900403601495359512) (lf 6493893502061884063756) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523849841) (lf 7231979452087373643814) (lf 8523849841) (lf 8523849841))) (node (node (lf 270365) (lf 837765192095219740) (lf 270365) (lf 270365)) (node (lf 4228358201) (lf 9371927886321861476428) (lf 4228358201) (lf 4228358201)) (node (lf 107598678076771388835266596) (lf 8117459182130410602508) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3473717)) (node (node (lf 1417261) (lf 1144039658134208540) (lf 1417261) (lf 1417261)) (node (lf 13893214411) (lf 9298276037806919712880) (lf 13893214411) (lf 13893214411)) (node (lf 8389501029) (lf 6051252713483388846100) (lf 8389501029) (lf 8389501029)) (lf 3539303))))))
set_option maxRecDepth 524288 in
private def p25559 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x40960268ff70115408e02d80590305408615682af0741407e02c805d050940761a1835512c6406e31a86faa03300b4018865d1dfb17ac1154ef7806200cc7708efd0aee3bda7f3c6330b39165e2cb89630d4a18d47f3501783ca08fa2cbc59711f6405631b848f0cb53d5e35485070d8d165e31686d50066161449a85691eae18cc31c8949114a1a641aa86f5106e20343fd85972027142c36345978d56404c46881ab0b2d3d5e31686d50cb611e424b88eb07f23d5c22987b70fd620e428586c70d261aac37a835111a13d5e1dd90130d8e166c2838f56a0271a9c3548f5792920efc48445858ada16121afc6d503c607c446f835f1ead40463fc881b0f65403e14f82e48b0b16dc2c2500d901a1fca805c50b0999402636e86e1049e0de2803c6270b251c8640b872100993ed62428fb50099401612581b8a0073fac36547cf8f9e1d1640e8744a00314540364fff875a1484264480f904a203c33748c788a2231a7fec5590d953fee3e8873b903e1cea7fcc3d90a013fde395871e9feb04a4082478590361e1250ec323064e28727f9c6911023206c408866e8fa7205c3e94733903a1cca7f8c37704bd3fbe34c862708ee0eec37a8fa70b253fb652987969eaf0a4c7ab82fe9f3f1a7c26c8f9f0b251cae40f872a9fd704bc068806c9fcf196c2ac86c69fcb16dc36449138a2a1b2a488c913122201b2338c6711fc3142c3654fd98a021c8e02687230fa93ed639088170f7924e649b893900d93ebe24f806c9f2b086c19f4f9384f618e413144db822a048c26d4abf87560e942644ab3854a0a8c2004aa98dba18fc7d74a1b8dba1ab431d86fa8fc31a8c7ec47d98dbe3e523bbc6db1f2518863108aa90eee2aec3ec8fe115911f663868ac50c223ed43ec47c790361f1a3ecc7771576188455487e11596152c55c84a50a9a2ad41fe86d70c1e3f9c55988211fca20c43ec85188eef188455487e10a8e2b2a37fc7eb0f6d188637f8ac90c36286c0f38613157e15a430c8ab30c1a2b1436c85f9027e2aec7f58acb0c42150c2a28ab9156a0d8434d83f90eed3fae09f8fb09f2f1e843cc46ff8dfe286c3088f969fd31e1c529c80d0ff51bfe36c831d14a620c441086ff15963e5c7f3c5f90c1e182c5598abf0d1a1ba47f2c5231f63151c55d46ff94a620c4410831d0db217e42f085df0dfe2b14307860b15662afc34686e90a42148c55d84a90a3d3e762ec8f9d0f2d294e18e876d0f2204fc55d8fb103ce177c2ed8f9915461ac437d834306e2153c5298ab50c62027413582409fc73d844104f998db20d147cc4fe18fc22b2c2a58ab9094a153455a83fd0dae17e430c860d0c362acc5628a1b08f6267429280830f553e862b58fa09fbf06d41304fdd818e02927edc5ed0cfe147a7ecc0ff05ad3f5e1df85929fab18343764fd387fe110a7a5c3ef00d914d620184a90a6a147a202c6e11e920c347a582a3054a10127e8c72300993d2637085f503f207ec7a44fcf83be17223c7c7e90f1d3f3625284da8e371c6c3b14fcb8c1e196a7e4c8050bb13f1e308840908153f1631c825e904705fc07f809d02f51c5638a88229f8707d42fb4fc1876e110a7dfc68309953ef641887d89f7718dc7bb4fb9895612b4011428983c20a12143c28900c60a1a7dbc0ff06c606ac72b4fb58652286a205c6370bed101e205840700453ece2b5859690070ffc4014fb18e022b2a7d7c36f0df53eb61b886fa9f3715bc2b981b890031c6c40085d88fc31c1c56287e10c1a3e6a3f0c6e10e023e4c56447af892e10423b5c7af0fd61daa38bc7170fc13eae286806c9f5320943ed4405881e10340114401880a10040114f5f9ebe1f6a7d3cfa310691eb62b88573004517f640687ac884f17f423d83f90106109a401c61d1eed1dde2ec88030e2a20cc37a47198e321dda7d2c5950ee23e8e40d87f89e9f3d3c2ec4fa1877e165a7cfc7fb101a1f227cec80d10093e6e3808ac89f330a5417f4f978e1a2b127cac5370dd53e4e29e86ea8f57146421387d910621eaa7c8c16b1cbd3e3e3ec883110411dce40687729f1b06dc31e81ba9f1700b47c280fa8e47202c3914f89874a0f1a7c3c03103ae061c0d14091805a086c0484f8581ca038c3424f8385360c1a7c0c1050d6e041a7a3c63901320244307807903ee17da150c02f05320a8407d4ed78d6a3d1a769c55d0cc13b467688ed307a23b5a768c3d307ba3b427bac59907d23dd27bfc18703413df62b6857107713dee64383d1191111a623483a907893de67a28f7907960f2422f83a508853de61f183e508853d162348f449eef1b840f885f69eeb01040dd802107913dce02183e900d93b6e323864b1db53dc62b786dd0d5a1a127b7c0cb03053db601680908eab207c3aa4f6b83ae01040c381ba9ed301040ec81bc8927124c0364f678db6184c3764f658daa1a741b386f49ec70fcc03645cd8b9a174c33782ff1022206c3ca4f579eae1bd2105c20b0bae10a27b0c8310f213d7e38a8832841718241054f518ad21a443018f509ebb15b42c24f5b8d6e1a123cfc7190f3d3d662b683b70b193d5e4198f55904a1e4a105c08304153d4e14982fe9ea3063c2bf4f4f904a200a417c831105d3d3638b88389e97147c341830c9e93147c25a84b700453d1e2b7863d036a167a7a2c3a90799170e0308067051917062e0806b0b85) (q (ReplayFast.packedGroup 6 0x1e76017802d006638bc76081551ae914760f182a700b20024027835f0b661fc428e87010f3a253a28ec7010a391fc6027835f0b420d0c0f182a700b2002419287010a3a10543cec0a3067a0c94017879d1c0a05b46c9479d864a00b43ce87db8282052469a479d9096151c20bc13f10a910562ff85690d1e1b4c016803311c2105445381e905260bfc1fb879110621fb4410857b0dd2148420b844b11dd14761a186d3005a00c40f8836d045609a43278f7710ee0fdc0bf879d005e00b4685813502a2248c28e8e0c8f3b00bc01990210f3a142c805882509a2128c25487db0a4214644914597805a00cc20a83f70bee18dc32888ff088e165a3d7c45b0012003c2a387ae8b2f0fe4477441591c2229c0f4829305fe18ac7ce435f8d56404a0f1c35f0d02165c2d080330b0a24d4017803103c6153c446841511a240bc3c9c18f1c2110564468031207222fc0c78321068232620f1c35f0ce6165c2d989490b4200cc2c289350ad2013c006805d0ce222940dc901d03c622fc3fc8415111a10660c787f0882b229431585ed0bde16842b4802d006200cc115822f0cb20c4422388eb082a237c81188730f2610623fcc8bf11a206ac1778ca2883300bc0168c4f182e055464044158c021a442b486d903d20a4c17f87910f2e20c440687ed100a15ec2ec8419082a30723c9c8a50bca17b402c8009009e0db44b180a310e61b547f7817f11f6027461541e3914a18ac81c88d10d4206ac2ca87f70ff2209440d87930ee2078a2bccfe90af10d7e811835e9c270a6c1604d4b9c263a4c0aa8d4a86bf0d7c017802d006221cc70dc17f1bff34b40a48dfe9c23180c2b4869106420a44177857d05661fce3f9880d0efd20ee14f836b0f330d04183435f86be153c44686390066161449a802f0062063c45f87990cc20b0433b8ffc8ff70cfc16147998b2e16cc4a480330b0a24d41af854f111a063c45f903911a21a8430186390ad200bc0188671058219dc14d8e1111be1b646d587990f4220ec70d86fb0ff6258a70dc54f111a234446f8dab0f2e203440281e70db218e412385f706ee0fdc2ec86290a9a23ea708c34306a21bec4b14dab83ce0c547cc4d458daa1fee31386f48a9f00b4018827b03de08aa1afc35f00ba013c2cb85b3001a06e44528949005e00b4018854f117e40e446881ab1c2235148168e8a8a9f0d7c02e804f0b2e16cc00681b9114a2524018854f11a206ac1778ee08a9f00cc2c289350b2e1684452835f0fe222343488671206600c42a78dab07361fea3f8c6910ad2180c13581e5064215f410387f110361d9a6d5c02d006208ac118903103e20c443c888df10620a4c3bd82b28ff73a341ce8ee48a9f00cc2c28935114a0d7c02e859700b200b432c82851b561fec2a7860111d63c4c22347fb806200cc3fd4dab80b200240278031014640d46d547fba06a3a521afc5970b662524452862b0b4200cc2c289350ad219c4819835f11a21a840d585950fee1fe43fd8825103620343c987710f0e15e445f81e383c640c44468d5584d6405a0f1c8a500b200b4018805d04d20a1411f81e303d208bc19888de8af30a4417782d086bf386c0198585126a35542bc802d006240e445f818f111a0d7c2a78efc9adf17ac330454f86be40e445f8671114a40cc2cb85b3129218ac02e804f001a06e40198585126a15a4016864f20760a3c14f88df0db207a418982ff0f2e203440285d907ee111c2fb88eb041e106420a8d6e86bf40e445f86ab0ce2229481985970b66252431580330b0a24d42b4802d0062193432c9031045608c43cb81e303e20c4440688df100a1b642ec835f03e222941bc809d11f6122c2a788eb07f624721afc6fb12c61a641af4f1387fe40f270dc671114a40cc2cb85b3129218ac2d080330b0a24d42b48e1b11a21a840d58fa50b2a09a413587f7111a20943c990309c3700cc2c28935005a00c481c88bf031e223470d8f131dfb3bf43304f13a07222fc33888a52066165c2d989490c560174027800d037209a4789903b8d5641043654f13851e0a7c46f86d903d20c4c17f82411de31dcc3cb4e1b8066161449a9039117e063c4468597005a00c432c822b046207c470d4e9f9b620ab46c74e1ba0720cf26aac671114a40cc02e804f0b2e16cc00681b9129200cc2c28935001e017c81d903f1aaa19847788637046e23ec1e38f1508a23c4a6aac8a500b201741428d552072410c34888be9aab00bc016803311a206ac70d8d55205a3a7a821c5a120721aac36588bf0ad200b4018803320820a3c14f88df0db207a418982ff0f2220c43f6857b0c0223ac22385f5067a08ba820c05b0016013c34282e909c6041a81fc05d009e165c2d9800d037222944a480330b0a24d432c8ef10356234481c88bf0d2240fa778ce9f073e3bc281fc033114a161449a818f111a19c481985970b4200cc2c289350ad200b40188659045608c40f181f10622237c36c829305fe1e4441887ed0af61804475848b207b027447d503b809e00cc02c8009206a028c6db5039805e00c481bc29905813e9631586a103563e94121503582fe21ca819c355203a1a944b1476d90621db2818c02f005a00c4115823103c607c418888df0db20bfc1478293205f0b0445f4597a056165a816c15510e540ae33f9029805e00cc8055027838632ba7fbcff70099) (ReplayFast.packedGroup 6 0xf405440a3807a028a052c03d014902560168094813300b404c4105807e04122c3c56d0b0d162e2b6858a8b3b15bc2ce459b8ade166a0cfc031033d068e01881a2834b00c40d243b980660ee2183c6e1060d0c26370830886171b84185430d8dc20c322c4c56d0b1116362b6858c8de31b6c37846ed8db61bb2375c6db0dd5354e01e8d528a6b1b7c29a45858c1616122a7c6110a9d3a4636f8fda9d1b01047cd4e8b80663df272acb131c6639243858b109c931a947f04e338e022c52388c711000d38be2d08e1b8a161b4270ac3d11f69384e051807b1c2301f42fb4dff952609bc5ff4dc99a3605246fa44b18bde07ec0fc8685096212cc0114dc58bde17b403f87ac9b6f36dc757839b1d4936de1ce839f1e0935ee00f8017082135d61778793031e3bbc2c88ee08f6f1b5431684550dea3d343db4d538192117460b4d5183de032406782611ed608aa6a5c6730d8d313e22d8550982f01f40524937807a010413042078c06063c10349118c561a6437a490d8ae617bc0d1822a920715a42b58be491c30e74755449185061242456c6990d362efa442c6a90a0a1b2a42ac567109f144c800483b82521b2a418c4a90d091fee01f804105d91fe667e81491b1d1fb66db81751c911ed672881751b7d1ebe31b848b0cc11e6628786c6892318dc2488660891b18dc2de848d0cb516562b5862b0d4206ac2ca4791805e00cc488471b8e361e423bfc84f0a4621523bdc5690f6910562b787f883fb1a9480d41e383c61c040fe854f0ef610543bf87990d0640a23ccc02f00621fea3bfc8ad0fda23023bdc41503fa078c36787010f5d1b3e3528aa8882b078c15381fd0a9e19c4367833b064a016c20a87010a9e00cc2c2800b009e1dec082877f0f32063c46582ef0a9639a407f89028f33016c02c80311dda0e740c18e908eff002c02d804f020a21fc177854b1cd203fc442477b8a9e00cc2c2877b126d10562a78639006616143558fad082a1dee192868f0da617fc38088e1111e1dec149818f03ce0e1c1c482b3040e1dfc3b4c80d0ed11dee470888f0526063c0f382ff0f2220c43b1877b040e0e6c15946cf83c60a9c0fe854f0ce207d441d890d0d9e19dc3cc46cf83fa078c0198585155210540fe8aa903c6153c367490d8a9e00cc2c2836f182e1aa420a800b00b6013c08280310e02234c447890d05de063c07f8e54982f153c0198585082a1b3e380800b00b6013c082803111a6223c177818f0f2639542d080ff0d9e141c486483b83fa07d4153854f0ce220ea488c50b09a123160168033092e1132423c17f0587310c0a48c0a83fb40ac0f1867103fa1c04161804f00ba003448881b70ff200cc2c288c5009e017400681b7006200cc46988a7126e253c1ba88e1069a15a431586a103563bfc771831903d215dc7cc8fed0b290b0e02e8059005a0024007803305861ebc31a8ed30aae15742a3854d050a11342088f768f5f00bc0188e1311810b0e027805d001a24440db87f9182e1a9480d863500b200bc018805d0f5e0b0c44847af8016016c02781050c6a017400681b70ff201640178031108e313c161c29b05860cc418182850bee1ebc3304c4f917206ac6278e3f01fe152c4594c4f82fe210a423c059005e00b4018805d11560a6c1618331050a21fc423826b02fe38040a48d30982f013c02e800d036e0164017802d0062234c45388c1129e0a6c0d582c306620a14447887704d6354470a81551d31244635590391182147445687ed8a8e04fc45a41fd83c61c04027805d001a07f40db87f90066161402c802d0012003c33887ed12221a9431a901b0aae3b4c2a3855d0a9a0a1422684111eee0dca488c05d009e00340db88d3114e24dc47fc94f0fff0d3414882ef0ad218ac35081ab1dee0b442d087890b2a1e843ff48c58d4a0dcc80d488183d23e6242fc1e91ea51fb6027805d001a07f40db87f9009e017400681b700b6016400580090fda0414051885f112620fc17788fe90bf002c02d804f020a220417788c510be23fe0bf88d99c8605d46d84881805e00b4018884702fe22046ff48c585de06ac74d816d1b91220601788470a9a05fc462809d1d3d1fb6027805d001a06dc46988a710ee253c17781ab0fd91fe62d986a71fcd1fb6017802d1c2e3a6c0aa8d5287ef083c2fb41fda0461aac0f180330b0a19c40fe83f7082b1c0449b43f78a3a236402d805900ba017c2a3813f122107f635581e3054e016402e8671082a0a143fc87ed06761c0402c805d050a17fc2b4803103fa0cbc0c78e91073e3b9a0fec00d001207f4369888f110221ec4438635063207a414983470c5617dc17f83f71f391fb628e87010fd9201631b848f0cc11fe62d987f18c6619723f6c05900ba0a141538031114e223c192826b031e0d04773451d86da406a20ac67103c6105428e82a700b200240278031064a028c19e8e9102da37123dac7ed0afa1e762d086c88a3b1aac28e87012036229c43b8353005e00b40188d4a8a3b0db4380802f005a00c470d8876882b078c338851d082a1aac80d879d0b661c044a7479d8e02406c3ce4597901a1ed220ac3250d56406c3f88701114e23842cb83472032168420a4597864a17fc2b486d30066229c47083470b2e105410785771e6d1fc614f81f1061d1e76453887706a600bc016879d0aee38cc6bd81551d95))) (q (q (ReplayFast.packedGroup 6 0x2aa550c1f11d35288e0fd8fb890bf01dc7b645138a26151442f8b008a7312a426445139c5e2c546a88af11c5e2c5431686d51616144c3538e33162614e457283f90a8614cc57c86ef0dd61a6c2fc86130c362c24511856906ae1bd441b882f0fd2079c56c83331542063c3bd463d8c7a166a719ce2f1c653e360d383bb0b3d3c4e1d283c49c5f151c585ce2f16223c4c71785131616154431d86ad16023d347c6806500d23e3c29e8f9b0b360f947c94f9b80d201941f98f938306159a7c7c63b0d5a0f9c1fa859a9f1b2c4458486890ad22be434a84a515e20ff436b8f8d1ee60f141d58f71051e20443ee85190a422afa7c6caf916221a5427a85530dd6184c58485690d123dcc1dd83c509b20eac3e28f71051e203a7b9c63b0d5a167c2cd81db0b9538be2898b0b0aa21ab47f04e15894e1322585c54b1c2923361dc84c88fdf076c0db47cb8c261baa3ccc6ff1029144e3e58b151aa22c2c3e58b150d32189c28985450a922c0457c87011c5e2c4a289cb0b0f962c5434c86270fde15ac57885130f322be41ab86d10dea168441b8a5310291e663f788cd0d52144c035806900ca129c3cc8f7307de13cc3fe900a8f972c2c2a587cb15f1143e28786ca8ffb038408247cb8d3e15ac2a3854d16022bc431483bf0dfe20543e58b110e1616945898f4d16111f2e35286290ad61a7c1df86ff0f3a205237fc3fd094a1ff437f87cb08b205d426f4f8b8a7a132a7c4c26304ca07cc0dd4f8389b21f1c3ee430783ea0c1a7c0cf8501f53dfe29d85669efb3e3c3744f7982023dd63a287129e8f14ec1db84a70a06132240cc48907fe185429d8fc0901b18547e046198c321baa3f7c7ef16221c2c5898f4716222c2c2a6854b15e218a43bb8613161217042d288188fdf2034585888515f21a7c7bc8b130fde15342a28b151602189c717c357094a1bd44198fa90eee186457283fb0a3214944d447ef95f21a7c5788f750c520efc2a38b1506ae1bd441b8a531c5e1fba7bccf790a9a38ca7bcc885101a3dd42a38e329eeb2c042a886cf027e2b627a9c5a109ea1b427a7c615076e3d7229cc6190a721baa7a6c6130eed3d1e3828b149e8b03240544f378b2e1f7a2a0c6190a821baa79ac4a50a463cce1fd85189e271c2c5894ef983c21712406c80d0a963be2782c3fd0a313be670a880c9cab16842bd4e15962a22146a84e138bfe1ba26a8c7051621206657c8b0b0a9a151c1e58af116020efc2528f350d7e2062675c1e10b91298e3d987c709b1244606380a8921b07943f4485f826a26a2406ce55101a217c5888b0b14c618ac48885f90c26186430d85c116122b9451185a503ca153457c8b0b0ad60f2c57883bf102a0fe4675890c92233954406885f16222c2c48885a10b4a2c247ae86eb0b0e3dac2608c3b0d761af477c85911e6530ee1d283c8922339545858a630c5630ec578809d122130ee2a6880c92232c2c57c83bf0ad620543fe86ff08b20ff43ec8b0090bf1a9436586c90b422be45858a630c5615ac42f85f90c26186430d85c515ca288c03181e50a9a0f2c57880a9077e027440a83f9187624367a787f690bf154c375480d94c62c545858e5506d2203441b86d50c5615ac3bb85f90c32186c5728a2303ca1fa41fd83f91602151457847118e221c4a3bdc6910ef520c601d8e14904b00948124823869e208a3d5c6d70f55207e01e8e12903b09e46a8481b8ada243240cc56b1f3d205e0958f8a8b9f00b47a345cd8b9e173240ac69f1fad204e0218f78901b1b54488480b8dbe20c228ec6dd0a39202636e8fac900f1b6442f47ef8ad6401a3f5c041200915ee2b4857a81df009c07745938ad6164a0c9c029032506460148190875f00ac1d74089804a0222042c0250109021e0128086811700940454101806e0402079c02701e5027e01a809e835f00e40d741b1807206c20d6c039035903d601380f4836700e40d940f1804e03c21e0c03b07810f0e01d83c28ecb20943b2474b904a1d2a3dfc8250fdd1e9640587a48ebf202c3af475790161d5a397c80b0e5d1e9e40587be8f47202c3d347a1902e1e8a39ec8170e791e263d087888f031e843c047cb8fd61f2a3a8c7eb0ea11fa64068fc88fcf206c40c477d90361df23cdc79b0fcd1f5e3cd87d68f871e6c3e147a98f361ea23bcc7e90ef11d863f487608eb31fa43ac47e5903e1f92388c81d0e211d6e40e875a8cdf20543374727902619ba2ecc8090bb11c9640385d8809b1c9c026471f8e4a013238ec71f00991c4e38e804c800f1c4c00342ff8db20bfa374c6d30dd11bd636a86f48a331b5c28c457d8ad215f22bfc5690afd305e01e8c16892318442484eff807e3fd20fec6dd03f93bf636e901a9def00f47ee4eef8ade3f9a3d7c60f0f5d231630788c49ddb07bc7c94ee38db63f52770c03f1f013b060208f8c812303340484e9f80863e2274dc6e11f053a660218f4488d3010c2344e9583ae3dfa749c1db1ee906de02081b6837301040dc41bb808206ea0dfc041037d0f2602183c8879b010c1e643c780860f1a1e2c04307890f2e02183ca8df71b7437d41bd808206f20d0c03103410c3e370830e8a3f1b7c28f46ef8db61bba04bc02d012d024e016809281f700bc07d40a7807a029a055c03d0155167e2b7859e820f00fc0834109807e0422086c03f0219042e01f810a8153) (ReplayFast.packedGroup 6 0x1f52858c187033d42be0668f6ca15b04ac07d50ab8b3e1fbc2cd50a98b1a077c7ae4447819a035422347998f320ad44c950a78c6616cc32d50a1899a10f426547998f32152c4c2509f8c1a0ccc376508d894e1a127becf350a463df215ac2b50e0226423c0c18f0f011e6615a8991211a1e6415a8991213e26342a689830c52262c385898f0b660bca3ccc7990cca261c15a8991213e2634380870b1326263c31a854d203a1a944c1897d0d4603fc85383bb077e4282853c3fd094a137c3e487c50b2e3ea42298f3508f23f2c4c047998cca261c15a8991213e26342d087010e16264c4c78635203a16cc4be898b0d461e62332c2b51322151c84646638cca176c33150a58c1e125c32d48158ad62052851c127020d146e341851b1e920c3a3ccc56b0a9a260c1df8798a143166c4c550178d62405a84fc70d1f1d42763559016a1370eb42bd50178dc2405a848c1dd05093e3e4c882b5856a263472ac60d0eed25ee2d886330cb5259e40087628feb152c4c947278fd21c9a15ac2b50e1e263a3c0c2b305223e3a15ac5410db614f428587770dde17742fc861b0c260c444b389891caa25ec0c790951312423c1d690990afe132c3fa80ed0f020ad414782910d0a1aac4be4e5593121bbc8479007066642544be897f075a36ac3cb900d1caa1b42847d08f13121a3434486911322263c4bd86db0a1614f42a087770dde1774306898d212a426426582b70d0a1a9484850998cea12ac363909787de0ee284ac4c9212719d4365508fa11e3d344c850918e0e264a847c687131e1c344c685b705e642363808992a1171b74358908985321a12843c1e705fd42160c381b694471a0c83c8a230619420e201840d0771420615d84d09ffb1f1c7fe507d876e133a0cec617033941ee83e8129020e3bfc27182db20f541fe2df81e300d941f607380e920f71b143424191855a0642770c0e901ce1a1226dc07501863db4049905901460ffc32084da889b04940828ee105421a12222c0c50305110622685e1088910c622084310bed41e615181f9061941de30b8586a0eb02fc3de8481089e41622c0c02501761c4a21ac581086a0ee2329c5e30bea1122326c6530c9a17da839c0dd028203c2830c3ef0c1e4182838c60b0b8d41be1d183aea0db0d1c1a68adea06b019c81a506b87d20f2a834c6750995419e2ed85e90891136e30e84da81131cac04450658b462ef2828c3d50e411e3e035828a8eb30a6482846f18bc217d4114443b8c361bc2175c42d087617da171c2eb0cee0b8a023c185008a011c3b0878f0eb206c417c85a50325418e25c8684a0c316041dc505f81b603c215cc2b901f5417681d80f0a0b701c404f4ea79d620e6c753505980ea030c05250578d0219cc174505580ee033c049505383ba068a159c29105de0aca828c6ab05c93d2e0198f4aa09f0f7405f8fb489073ee4266447f88fe0124241504d87ba33c261dc3e31875412e0c28190a09308640d0504786260c84191896ca08b093c0638284a0870ca418c83251431410614d9041061a0c243558af0a0831b8414d830d0bde1a127adc6e1053e3d6a09ec52f027905a60418168a0670a7c8194d219c8e34847d2c0cb01313b0e093810a8ccf0314054413d8a7a04f45ed86670e022f72411c3690c5e1bd23a7c1751b691d36199829b0dda178c18646678a7a04f42a389ef027a151c2ab854b0a9a2e745d8817f0cce286c5e883bf2036144c1a780ff1d86391c1e6801f0219199e09e85470a9615345ce8bdb06562ec4290834306da1bdc37c836f0a262a0407f88230e9e1d3438a853b16f21814374870b0cce3e945ec502f869e40ba81fc62d0d361bd281ec36f03ea2aa433b830ea0771cbc39f503580c20a2a09ec53d027940ce1b5903183ea0c3a816cfd1205940be07f86a3204540b63ea84fca057186c19a86eca04b04fc5ac4fd78d4e1b2a09ed0011fae409409e85530e021c2c8038c00a0531c04506413d8de604f480dc29f06da406c80e50258e0204f2811c2ef05220b4a810c35303ca3f0280ec6b106da1bea80dc5eb061d406630d86eca02f0a7c34250078d561b2a7e6c3f50b9515f60c786910af93e7e33486f497770a6415f48098d6218fc40448658ba61ba2388c2990579136e0f785f688fb063c15942f38d4a404a09ec13d026a283216bc3fd0c62116214bc63b0b3d04f6289854b0a9a0d3c289853b027604f409a886510d227344f389db01fe1a8c2528f350fbe1f742cb87850f8e137c7e68bbb07760f4c1de86ad0c76167c55481a7131a0b5c16a8f9f052e0bcc26d847d0e21101e20385f68f831e2433745d98e3217623bcc7790f8112c6258830c865f1a3c303832ea00b01d40115001826a282a7b2c62d1ec92eee5dd89e713b63ff45004f7d8c0a3df27fec0ff1feb0efc26f4bbb8d421a8c5dd4fef824a04127f6c29b061906760ce85869fd306ac11f432f865e1ba27f3c29b06113f7615181b69fb70d6c5ad4fd7827e04d44de490d8c6224327eac2691f813f260f3831d1f313f0604e863104813eb614a87e09f4b1a8c3c287c705ae069c0d58bd10d96167c27a83bb09b93e7e1fe809d0c6211527cec12902153e6e1b1835b14d53e4e30a81a09f1f1e043374e9b85360afa719c127020938be39d871c9aa3185c2c64b0b85361a12584c30d15e307d41bd4ad980f6)) (q (ReplayFast.packedGroup 6 0x2a82552caa515920bbc58b4aa585ea2a928e1c1f506152fae5ff8beb0b4a2fd270fc5ad17f110fe70f81491ac110be217843f0bed470675a81431ad946fe81a91aca37b449c04951bb819a02628d5c5db0bd2110a50fc3270646287a700ce01235546e66f38ebd02e239e28b0c36b22c12c2658483088f8701343e18480a36f05ac75551b580ca01a40c14e01829a051c70051ab9d56050470f51a7a356469c52551b39c4e05246b64aa7954e2b2c1778b189dcf0c8477351b18252041a8d7c5c3235b03440c151ab84e609ac5484be78b522f9a8d4c5ad0f252a9e17b82f5154d469e1378a16a10f020c84351a5803602928d1c2a3061d46861a7835314cd467e31483bf0dfe3eca552c2f71549161e30b82170b0e16341f78ceaa33b1634854819ea337294c7d951998c2219828cbc7730f0d465607081068bb318c413581e50bb1464e01083ab2311124e24c84928bb30ff42ec8fc0a3230c8413581e5040d463e35286faa31b07bc30885f6a28b0fa41e24fbb8c2210247dd508784da07944b382089f5f12747d7431b85260c6c84351298ad644a283fc5bd20fd12c637084b0a23b04748a250998392447225cc4b92131413e090904e8f570fec3d5517787c245da884c5dd22111136070844ca31318ec8c45183822e460a8b8c3e122e1448608d9120a2bb10348ae51078386441a0c8c1cd032108660668218a283077c8a0518b88ca3d128bec3e922f910d61f984348f4b0fcc3d2448381ee120a825c1c32095206e2ee881a902b18a440a497b8c1625ea82dc0af20b541260ee90488fd707643f5451d8d6214724bfc79912fd448e03a9122a10b075c8425113818e444a879c0c321e53c4e1f18f129d3f0f8c74f4e9580623a528c4c6ad2155461e33a851e8433077410c828c89f70fcc32c84f783c2172a025c4f7009613ea8c2c0cf013145061f79140897f12fc342518389ae037c08047a38f4613e28c0c037022e1c827aecf5d034145fe31b828a800b001404f425983ee0964708517d8b320f1a8bdc64108ed45e606e811d029a03c28bbc1d522eb048c39051738c22197a8b8c1230d8214028b7c643094145b67b985c0a2d719640f0916981aa0a327b1c1e11ec51e9632c8cea875f0f5c20d87a5075d2c2e3708b0aa2cf09248b2c0c7103d458e1f283c684cb04ac0c1425d84ca17ac12e42418c4a09028b0c29f060d457e093911b0a3d457625a851ea2b7183c0f086591e96110a8acc6330b35455e33a86c69dcf063c773505f8222417a8aac41f02c645460389150a2a717047acc6151eb1454605780868427084c2fb514f80ce45360318182a2970bac049514987ce01b28a3c3e508c20f128a2c0f11ff613f2880c0cf2201450e23280c9014908c623080a4844f089c2f182308907005c009800b003a120a8a0c5830b8d1e963d284f8a27f0fa41e4513d81963db289dc073010d44e6254851ea26f1ac437d51359dc2041a16dc2db05c21a12899c3e7078944c603a80c3012544be3858bd8a0a300ec828512d8016004c036512b874e0ee2894c80f0fee3eca839c11920e5449e03b80790bed14b6373852ca163075c8585105804e4412745c6111d15449629e86eea247030c7b64807805a032c036445d88ba119c2fb447386260d1c403446b866e10ea216c60b2029094e23584730bed092612482530bed0256067842d00f20252890c0dd055a03ba88fc12909d2041a88ec03907aa164438f87610361446e27780e9020d44662368c16a22f11c41e24193838606140c95115894e1414266511380f609240534f6381aa3d8a888c141028a343a60ac145182908be1c08385199908a6114822f019a024a884c5ef0ada15cc884809300c603340d18228a21f135c6384381871e0e0466051098bde4422886c03f0082415a626cc4d192e32fc1578c4aa21702c461e5109845e414c11650fd875a13325c4c5a31711409e87e8ce307ae33c2649cc93204e327a883c2af209544167e8873f01e1440e03a80a2982b050c60a506580e60212829c56d0ae6414a5dcc56d0ade2f048328bb8989b440c62682a91889440e15582ad1931440621c80929927073c0e48c92a1ff00ac0148c9aa1fb0f7c1ed8cdca1f7009c0158c50a1f3031c127828aa1ef00440288092a1eb00e401a8c2ea1e701d405350f1a1e232f40e28caea1e3074c0e48ca089cb0f9c27250ef8282321286cc1270305206e02c881aa19b433438790d893ef16a42d689f6a1db049407080faa1d7186c3bb50e9998e330c20e8c12a1cf005c04950e58aee3212871c03b006e31a2870c093002e03ea86fc6730cfe15bc2b884f308be0f1a86ed0dd0d761af466450dd99961afc67a50db87ea171a86cc56d0ade28042d289f8a1af15b42b981df03453a2e1418660908b150474548438ada15bc77c90bc89cb15bc2b884e5079115e6350834d0b2a06ac2bc484190862114036483f907e21040364433886643561f583b8a1a7186c37550d1859a3172867cc9f18b60ab466550cd8ada15bc865c9fb1412168c50150c999960e6465e50c7828e33da862c1bb04bd430e678864b197943062de865aa17f31ec63982ad188542f685d8c7b073631da85dc39d073e32c285cc27b0cb942de2b6856f216b01a403385c49037018c06880cb10351c8e39184f8a167176c2f182628f471e8c3ea47a58f4a) (ReplayFast.packedGroup 6 0xcb42d290dd1996487c375839d0ac23242421c3f50b8a453442152698ce61b2a933c67f247f0fb4265521f865a1c2c60152178d960fd477c51e7a1ba0cb28f1c6730d91465e3558fe0a2931c345064fef8cc20fcc7784f8b9f161c2c5fe4f8b8b4a1c2c5f94ac3894e140c7c54ac195962b042d28ac29f5b28444ff85a5140d3d6e600923f180930063868a468ecb1d943b744b7896e0c225ffc70b12bd2fa61a0854f12a12f662538f5a921b24343ef4bc192be1c2c4b14ba58e0a1c044ad4b5784d609cc4504b558b7a16fc0364b118c761ab48f14ac58b66479a546cb5b0e022d62523c70b06592826124881e8f531aac40547378126026430891268e3703847f745d5808645220b0cf391af2058471842458fc2465c12243c1834e485a121c4730e364642002c04d0e421ea439b8005078108f612185d504790cb61968b54847f18ac11f432d865a14cc5ec8bfe865b151c600835714122f645ff813316ae10ec2a38c010a862f042a28ba5207e20dc5238bd917fe28240998b5724aa2b143e58be90d22063c19688350efa1da48c882b3151a40cc5884bd98a8e2f627d0c35b1f593cde1fe90811e6e11625ecc70118012d565aa8bd887cb0f941e446a18b42205234cc69f1f411746350921e88571a646a24425885617442124ef18ade15b42e3457d905240342be47258c021a3429186e8875315a436c81e70e490d662cf859d0752451211fc359110206ac778823ea4cb077c0d05263a24e02427d0c6291f4149861b086f4a4bf48cc4e1832b16c14976018802f058117661a985d8921b15a4486519b880614c4221503b842242ba7cfc5f50885082606080bb04112436301890c9f1b155c28f42018bae08023f4d1c902150bfe36a862d07f21fa43cb88371f3e0bfa5f7d19b09bd2d5609a8a0896a73e3426f4b518d3e1bfa32ac6550bed2d163078fc2885316a42d18bee840308042144b3b8d4a3f92598c3e7079126ee81d905e8f5726ec3d58b530e022d542a3813516892c962a4919494570edc22090a909251eae3bb861b145615045928e5516a249745aa854b0a8e153459d8b451662129423d89bb0a4a1eaa92ece5524b91eae30480830f5549763838b50a4b7165c22c5257842e42c28bfc0391fa140a6063916522fe02a2563d029141510ee19a843a823b2b1c92b40f3823a03740794ac79caa2b1a700c097013246ec7d2801700c203ec700525981fe39aa92bc70b1599495619986eea487005c8e5c06101f542062528f0485f73d641db908085a31c2c38282d10266284a168c70f05ea0d14382829505f61a5c1638e550a821ddc89292472486176c2f1861b0622292c0f38dab0f2e1e543b487852346472c1688a9104d2069c7f85253862e0c544bc523d8c1e48f2928c4d109560ee2927c0db220947de1fd87e89f871b847e151a3864e47da1d8c615076107e60fc91a2a3a30c648e844098dbe10222bec6030af9493603185caa49716945f6521f852a487c440524985ea0b4a923c70f141949163878bc2a4871c3c5c64ac78e1e2b1a920cf551101480e3569202a47f1c3c601523d892e19827e4c6071f9148960349224a477184c9005239813a37c291bc5b10b11489603084a08de318448c681ef0a9e09ec49b865d0cc24894378523583d20bfa919c3170632284a918c3170626267a1d2c3a5077142e630886392171471e31b8476a13718b48e34fab8b42426a203c637080d0ed626784cb076a3eaa914c4c909960ecc914522f8996133c28483b8a3cb18148f2522d8bd2112a90ac6d90c5e07a43f45209a4124852915c0ff176948a607c806c9c5f18e413040f39c5e03ca7e5c6371f9529e63178a78a44f07bc1304a798c5a29e2912c1df1f5d0426092810884db0cb40f2826d2395488e0f88284a443039c0864fe39fc60bfa7e4c31d1f923f8e7f186e8a42718cc909521f83561e543c282d09f97122c7e5521d9dc204328cdd19b0f9121967aa871510ca0bfa90dc25d03b63e22909c60b2425486636c81e7238f0fe48e341bd83b606f2392c6030e49485e04d8266a42b18b437a52138b621972376c61104550cde30d83370dd9484604b80790a3d483e8c291bb0cc148363578684a41718343754fe983ca09ac7f4482f905e1d8a8cac125232940861359020896b3a4425a851ea4133d7c7824fc38c723f0a8c6c639231947ce36e863f1f851e3e032878ea3bf078432d44b7a3e60c3a25ac4b5096e477c2fb52078c1e122c8e6520587560f12183c36f060d480e31d859aa40300cc018858c9d7334d475d841d1d7147fe31891e4a3fb125c307853123f7100c22451f98c720dea8fbc1e504d6472a8fad127012d47ce0f88340a3e304fc09989f4a3df0c3c185829b068147b67fb9150a3d70f7c39051e9829235028f3c6a70b3547961fc87e8a3c70104021859e8ebf06b43a3c75f0e8d478630a8588a1cf018487340078ec2001a8efc1f703e6008a8cec6030af545ce3199172876300841d8919c8813190420485f6a3bb050c88841b58d6a06d41744d659ad2106c6b251db80d2019c2e551d98c761ab42ce50758e4241d237fc3bf0dfe20528ebc031005a089a8eac13323a704fc4f951d1862e0c544bb51cf891247361ff8448a397020c3048208a393019c0308284a38f18243f443a7874e10428e2c1f105360cc41864aa18662)))) (q (q (ReplayFast.packedGroup 6 0x287c23f833114a2284c0c585e50bde1a042b6856f0ae605fc40d82c11ed60684130806300ce448c0c182c290370aec38d881b22462ff4544c0c504c9206e2f285ef0ade15cc13081bb00c6019c0c1877998ba05d4615447fa4f6284c0998b6084eb19cc2f285dd0d9219747ad41a98ade062c2b985ef0bca22a40d482610376019c031818305de42ec63d41a9943e49ec153834104ea06a415390bd0b4219cc40d928303062f9c28a86cc84eb17b433f856f140e0bbc09a817f17ae3e3463d41a9854e49ec50f8ca511522a241a0825715160a9c17781ff0bde17746588ccb1946435c0d4822b226241642098489089e331c060847f0ef209d2545d27b0c8649e49374a89854e49ec50f85ef0d020c3c19e4a558bca17bc12f90e519b11dee7b0877a915332942b685e50bba15cc91988a924ca19748d38a8b197922a6652923314aa49ec0c58681058222a41cd837b1965285e1668c609153285c45388a9196212c462691a7217a04ac0658b552505295650b856d151215cc0d2928b14a948ce9198ca50316287c1988a5505de0dec660523383160dd4660839b1965487e258912304c143962b78573199b076c0dd4a1f943e333487286810bde0c32872c18b06ed3fc6340856d0ae6497415e82bf2092487a50fcff121ca43ac50f89a1064225e2872d0e5159a0c8c50950e586560c944d04c6998be31c42c88c68909f213c3654ff19fe21b8c8724ff18d0217bc652830d031615bc15e8f6b0bca48cc5388b6121d643a47f85233a4a643ac91950d1a1a231d2652c56f031615cc11981bf25120dd46528cc105ea4a1c940528b85de063c64b5289831608cc2f7868106f60c3a943c6731fc12a2e2b6856f15162a442d18a88a5032fec58c81ab152949ee2ee8776a49749ec6434bf7889e3a7a5f3cbe70ada15bc196924b17ed413682683e107be33b2826d04d19e949f61ea83d319e910ce2b68571086549ee63a859119210f6e1ed83e119bd064e64d8193194d15862b086eaa4ef49dc5c651df869e29a28adc3f50b85413e0a1904e8b870784778418b831639542e150e98ada15cc85b4fef8bca17747f7865aa1cb17bc340830d24bd433e85083b8a18f1c2c5c84fef97823eba7d6c70b16bd313654b870b15292ff66058c77040631ca2bbc70b142110e63858a4e831715dc0c590bc8333076c0dc418b8aee066493f818b0871211e6398c7b055231f221cc681057a43b462689a1159a0cac5fe8c7c831749fc2bb81990316170c21c821b05023eb419890ed1fde211c4d0504f8292310a7f7c5ed0bba42fc867865902fe3fbc4e9853b08913fbe3398fe11de228441f782f721d13eb62e18439033249f221cc33f24fe15dc0cc910d0316170c340903306820b04070901f239217bc340856d0ae20c3c21c8fad1b8a4114488806b03c2481c6488c2519ee0ee48638ce30842274a7d6c5ed019a46ec891915b192205b4620443981c217942ee84c3098e43fc7d680cd23760a1421c91de9f5b15bc2b987eb203e190c6e29045122207040f0844f192232bc67a8039209e123c67845778aee49fc64cc12723592b0613083788aef44342e186730bca1a042ee866101a615dc86c82e88aef17742f2865d0cc20fcc339856d0ade15dc0ed812f0d96171a2bbc5e50ada17742b786610cba0fcc06981db20fe171a258ccb1192e080c60941998b8617942ee819920a6435c32e4199806244342e186730d0215b42b98199158207740d0827b1d1a0b942bb84b106f12ff61ce8cbe95832b042e185e50bba4a0c0ef8fee8333170c2f2856d0bba15cc8a6819924ca19720ccd14d1582170c2f285dd0cba06648a685e50bba3fba560cac10b8619cc3648031221a19cc2f2856d0bba15cc2de85bf24ca3a2c330806d107649fa560d2690aca170c33986c90cb242f20c5c6730b421b240c5494f886e0ee2275c56f0ae213ac1e44577a4fe1a04829914d232a0afa0c5c56d250215b42b7818b1f162fea0c5d28524fe15bc4a7910d0b42170c2f286810bba062c829914d03ba0afc0928faf0cb5062e0c5856f17fa1a042b68577057a32641928ac08aef2ff494285a524fe170c2bb856f0ada2b047d6834121da05fc14192868aef15bc93f86810ada0b0493d8fad024a0eb40bf91ad21c9062e5fe92850b4a49fc2e1818b0aee49ec0c5856f0ada2b040c78a4f05063eb4876817f250f436485f527ba4fe1a042b6856f05823eb4092919502fe46b464284c70a8649ec646527d8ce61a0413d828104363a3493e82e4a50b16842e192838bca177432e494f929e16944af52818ade3e2c5f84c058a760ee25fec5a10ce615b42b78bf317fa16943648c04a4ff19cc340856f0ae60b9c3f59056a1cb4394639527d8bde1774115827b06f149ee2938be090871b2c2e045c38b86210c93cc56f0ada170433986cb0ab642f293bc70d172549d60ed8e8ca4db019403185c4908715bc2b685c30b8219cc90b45c3908619cc93686c917ce332c93985c3073a46b46484be78ade2f9a939cccb073632f2938d0c919212f9e5f385ad0b462fea5f3c56d0ade2f9a937d1e31eb52f9e5f38bf0a4db19cc36490eb1eb549ae3398681049e0934172521f81c237128a6c56d0ae6085c85bc1dd03412fb616e8262908715b4339856f17da170485b88430d952fb62b68bed0ade2fdc33985dd0d92) (q (ReplayFast.packedGroup 6 0x196c155c6bb0c8a0cb2154c6730cfe00fc02184f284e300f4802424d8cfe13220e4c0e10f590696070911e830b177437540ef8ade15c41f240ed998603b465a884f034a03bc2ab814d19c103b60d280ef01da30640aa816304e23212076ccc3023607240c28ca701da09342ae8cdc8393069487780ee81db072466180ed0326326c15681a50236009c2b78573008207640dd82c724fe0aa47e8878d11510aa6066802d0ce615bc1e782f9055201b46718cdd10761e920e4c039006a1c7a0d2ccc301da07440e68cb50326326a077c58119ba330c08d83c718ce036c2d78c19034a03bc39f85610eae03040e48cb5194e49fc16141a5998615b42b982a7055a0aac64d8ccf044206922d7c3c718ce036c2c08cdd1986046c07680bb0ac203bc15685af1935158606d803719ba330c08d80270ade15c439c873f0e8a3f441e7902707a2336c1e484d302020b1c16690e5194d0f1e2c08cdd049a0f1c39f82a91986046c013856d0ae61d4c65a87551936037407782a705563e1c86b81a5199e329c67181ff0442064460c872b0ac11d561e3873f2242330a3a9ccc301da064c8908c9a849b330c08d80ad018202d405d80bf196a30dc60c8c85030a01d4653824d01450f1e2c08cdd0eae0f1c06080b5039232d438fcc37194e19260ec824d1d190f1e2c08cdd0552330c08d80270ce617942ee8fd1007600e401a8cdb194e30dc1e3806b07ce0fa47468cdf19c61b3412686c1196a197c324832c878f009c2c08cdd0552330c08d8fd1006a30dc01d8cdb0ade15c423883c685530f3c1ee83d10552337a2d7c193073632d22c0c55d09f632122b0c0730172021227dc39d198509c62ab8ce0839333742b68573018202d405d8cb5186e30640489049143e333c64d81ff220d06c6274810a832300e40e4871c830b03440c282cd04e106163a980d1034e13ec0c28183193619cc340812f0256049c3668c510582415c1568aa2830b0784339818500d2016c02990031de106162f285ed0ada15bc0c28ef90ac2196401e8043221a337461b8477118e336a0c2c75509f6326c0c290ff01a2064411981c70ce615b42b7805f07e60fa41fa8cdd19b6337c36585c10c86160460c81b1016a440c61b41b180721c7c8168fb50ec206c22c0c0390b0216bc3ad902d1f6a06c61df81b08ac3078406886730ada17742b78ef11df21b2c2b0907e8eab0784339856d0ade15c41e78ef11df21b2c32c8cdd07a2336c283913e8b5f02ec0578cdd186e00f47b1419183220e7464283db825646b20c8c191073a321217cc3cf07b60f54154c4eb19b506460c98191059a326463341938d02453415f90528323314408d90fb038e069c01c8c9b030a0ab40d6875d0eb61d543c5819305f2064415487130b5e338a454c2f90ea7285c154c6b90b860fd435f8cde832302b452a8c9b030a0e6c65a839d032232143ad88a904e3436463341918ea609c43c58a55193601140e3839d190a064461b80af18320aa4857801715160be415382ad215a3142545c2c7059a38cc63342a983fe086c82582a9199d06461ce8c850ea6295464d8185015a2a2c0ff819104ca3142545c75304e21e2c02281c70bde1a045458cd505920dfc17c8ccf054e0c3c19c4a8b8bba093c8228911050e078480a427184e2295627d8cb5016602e41c68c371832333c110912289f745341c88cce84e30bdc64d904b03fe09c465a84fb19ba02ec60c8a1f016a30da50fc075215d13ee35c856d09f6285e35e8ce2812301d404848a9838e0b340d6484f8732321240dc35114ad0e062f285ef21ca2fb493a422f870208bc65f47798b4a168c19644b18c8e0cb221cc779031705ac0b68c28823b04741a7818a835300f40208266831710e40c581a914d2206c258827d0316206c58d8439023a0d0c2f285ef058606a45348267018e234c46a86730e16213c58c481b823a0d0c2f285ef031610e416181a914d2099c8758a27115226bc891881b182522a61c3811c9037020c2a08aea887304741a1818b0ce617942f785dd035229a412f90e50d9219745f3927283530d4c08ec11d031606a493d8b1a8353062c08e86730e163f8458c411d8ce63f8493d81a90962062c1618a1f229a32942f286810ada17742b785711036196c80a849d078e22a450b8a9512c22fec13d827d149e3fbc945811d08720b04095924a942f15b42b78f8b05ea332a454cbf30e162fc240dd27b194a31340d485c300d2062c1618a1f229a1a0440d8aa7073a0b048d6871b21a1206e0d485c307d249ec25886590bda33046638cc5049e30cc8bd8451175a1c2c5d744b19eb619cc2b6856f242e1b2221cc17f14210b0e2b7857303b206ea13ad0d118f506a60c588a9250a29541bb8a1f11524a140d4927b0586206c13a89a1026a2af213ac5ef0bca062c2b685730662285c13a8ccb21ca499490f427583161a042b6857304ea49c4872926509620b0438d843884eb062c33982750d964394258812f0a0e042c21c4a17903625e409a8a42903717b433f8f8d217912c61cc818b0d0215b42b9926510360b0221cca1719410b0e50f818b11524a142f785e50d0206a4161856d0ae604741988a8b24e2439493282610582448c21c82f51422293c0bf881a887312c421c4a8b858617b433f8f8d0e16284423fc13517c1047608e8aca858749ec0d48acd1152) (ReplayFast.packedGroup 6 0x1cc044917085f3324433985e50bba131463d86c903261af463b865d0961072e64886730bca17748748c770cba31ec364864708890366061808b192219cc34080d9098a310c2c08c7b0d9242fc16086bd13390366061808b192215b42b883eb077216bc6058433191a352c24b81512199022604487d0811716bc60580250ada15c41f583b9082610cc646867f0ade1d7463b80b901b2022c64584cb02a2419439687310f3614b463e84651d3e321c01d82f918e6072c27d42f98576435a045c5af07d61d7406c8c0b18ee02e42b685710772104c2628c4318f6160408d808b0e5a1cf407a82a721ae42fa06cc56d0ae607fc9328bfc818700f401985ed0ada17742b785730ae2322417c846107de170c1e383b9108a141428884c5098230ec63d8c430892321c7bd811b018601d401d907f00da008c77c81c101b231dc060910488c3322433985e50bba324432d864518f61b24222c6bd06590be6230844505f111861e38445898a1304621814d19190f1e1f792690b8503c6076855d0aae03c21d9c56d0ae21d82078c55b076603c41f792870b850ece1d984448703191486142ab88c23a7a0d2c3e3180903c662085dd0bca196c6a58c3f055630f204fc0ed034a027c07880ed0aba15bc2278e9f0ada0f1c9438380878f17742f283c70cb50e062e090cd19e2114467441c58e0227aa078c56f089e3a7c339867f0ada15c4643845119120fac21985af0772302c2098025015e454439687d301e2131464583d3038a317427984d72302045c4f281c109fa16ac35c8ef11921071660580af004a00d404d875319221d741c08c7718ea071427dc78d18f503c633f85590995027e0d280ed013e03c43ab8c8687ab117c74f40f181da15b42ee856f0ae203c41f584330b5e0ee409d91cf092e15944ec89d723c61de4674413b8ade3a7c2d784330ea903c6076856f0ac217b42f2809b08ee15b407680f107de19cc2b7813b0b8e244c07683ef0ada15bc2e288510bca17747a580d10cc104ee04d85e50bde07840ed8cb71952098411b898281e3026c2f285ed01e211dc67485e50ada17742b7813a81e315bc2b0409f834a026c07685e50bda15b42ee856f077603c41ea809f0aba11dc678813b93b214ac4eb41118222493a04fc3bb07de027c05780b3027616bc3ae8c10813f15b42b883ef0772104c1dd809f0e5a45442b2813b8ada15c41f783b9013617942f68477183a10f41d98851100e07840ed813b197208dc655409f8ae215b41f783b90776026c3c584fb013e01c43d2409f81360eec27d878b0ada15c41f783b90826027c39a872b010e1e9609d85658ce615b42b784970aca210a09dc56d0ae20fbc1dc85e50bda17bc23b8c1d087a21441d989830276201a27dc3ef006613ea3c5c3ef006608cc93a878b195608dc27d8cb88f1708cc93a83ef0b5e1d743c58025181e08dc608475d8ada15bc3ae478b8f1608cc93a80351942328c0e8878d0aca32b23c5c73d0ada15c41f783b9046e125c3c5478d87a645d23c5c56d07de19cc2b785c50b823be40ef8cb1192a448462484c50d950f562b6856f0ae232241f585af0772302c209802500e202bc043872d0e521ccc04f823307aa49d463a823718ee1d7632c8ef887ab00d464883d50ea6322c2628c4318f6046c0ea87208ea700d48bb8c7a81e3069423c85ed0776179404d847701e21d4c0768c8d098215b42b8875d0ec30fbc602475d8ade27642b689d70ce632442d286cd13b91d4e07687530196155c3ae475381da069407885ed0776179404d847908ee155c2b789d90ada275c2f285ed0bba15c422483b907de14ac67b40f1834a03c407647458cfe15b42b8923f077114ae2d1865b13b5120632185c48277076c13040f18bda0eec2f2809b08f211dc07885210cfe17b428f813b24f6277a09dc52313a903c61dd83d1016a12043dd87e50f7a1f4c39e85ed0bca026c23c847701e214842f685dd027611244e2413b8a421d1404d8439191645e4621919509a631ec09184f881e31314295813b0ab6310c078811b18f50f3e33085c0834b026c07685e50bda19fc0d287530b5e32241e78c8d0a3e054c0a68c7d18861d5c23b8c8708a204cc09a8439165e43b48ca83330a9604743808ba08eaf026c2b78c3b09e210e21e7c5af0982131c1e782f88ea7302c8278151098e32320d2c75301da155c04d80330ade1d5c74f876100ae0fbc1f583ed24ce371407085dd0bca478c32d81a502a205d460441a58cfe19cc2798ce7034a33ca3b0c5dd0bda15b42b883b90892034c3aec183076700cc33f856d0ae201a4033805300c204bc1d983b88eaf17b42f2809b0eaa157423b47558bda15b42ee857107c60ee422f84488ea7155c3a2c55b0e890ece91483b28e8b032c33f826509950f1e01986730bca15b42ee856f07de13ec76983c6876719fc1d984cb025644b407d47398e722da42938b648e7314942948ba08e3f04ac7b745c38bca15b42ee856f0b82170c33045af8ada15c41f5894e8b0315b42b883eb08660ee4646843702c6302a2b0ce9f0a9230ea27dc67303c2170c801805323590f962ab84ca879f19fc2b6857107de433a17ccc911916322433985e50bba0be20d2ccf718de1aec26b8bb881db0f3c0768c670ab605ac64240ed81da31440d283cf849a13ec2ab8c84878f3f842e042f98d8e))) (q (q (ReplayFast.packedGroup 6 0xee0768003098a022401d804d02da309a026c5730ada41240768003098a00ec62285af18aa027c260874508260fb404480330cfe1a0401e80750c921eb46238c4b01d600e40e1811f09d6314c1e89074807703340768003098a00cc33f8681007600f403a87ad01d604a4051926b036100ee2b9856d209203b42d78089009a05b4044811901da000c1f68c33187a30b461481cd09d630e401d83d100dd013604480fd0315000e076800307660132037c14101e90136076800308664134044856d0ae203c40438073009a33c461280bf098e10f462d83b9004e0f8c0378ce8809b03b4001808700e602240788433209a15b42b884c7009a331c6098c4b017e10f401383b907c63314037c03b0e3a1cec839404d81da000c21984c700de021c039808901e24134045804c81eb0374882404d800603b426384330112013405f80c30a7644c460e406f8ce61b342f2856d0bba15bc013809f18ae064c360865f00dd022e0768003010e01cc33986cd086617942b685dd0ade00d404586c11266251432d87788117307c61f843d22610136044871d009a1cec3eb917120e6315a043c08b03a607540e78cb1010e325a045cccb03a2073465e8c9f010f131c0c94073811202dc01286730d9a03c40768003086641342b78573010e33d4665808b098e01cc62d838521920bdc66c80f50fd61cfc8bf8cae811702240768155098e316a043c003011203b4043808b02aa131c625408b81da000c21980871992022405b80250ce61b34078904d21ba01ca043c08901e203b40018433209a021c04584c718ad022e04480b7004a03b42b685710d8206942638fd90076314a043c0890ce61b340768003086617942ee81550cb64332039c86f1fb1000e00180890286000c27d8089028e3082037c9410ef224ba001c4fd000615b4339856f108603b41f5856d0ae2125c1dc40038ada15c407684fd07d60ee424c8003011201cc090856d0ae203b427e83eb0772104c27d86730ade15cc04384b100de06ec0e086cd088a022c86f8c3b08c2438c288408b800601bc2b785730376019c33f87fd099501be04380ed09fa0fac2b68571077213ec33981ad21e2022427d84b1000601cc090856d0ae203b427e83eb0772104c33f84cb0ade00940374087800601cc27d856d0ade0b0c081803f00860aa4431885b10a631a404584d70b4e021c60d410380060b0c07684fd07d615b42b883b909f600cc339852b035a021e00182c3011201cc090856d0ae203b427e83eb0772104c33f84cb0ade009405b806f8e36437c61d846105f2080a001c67f01da13f41f584cb0ada15c41dc84fb011200cc33986810ade15cc09d8173221a12646a58445016e000c03787eb03b201b409282e680df0f8465e400381da00cc27e83eb0ada15c41dc813b0ac244340448073024213ec2b78d4b088a009403782ab07aa000c0c88ff680df022427d84fd0ada15c407683eb077201cc09d8033221a352c22280250ac2048423082f90a5a1c84396800382760b1c0448073024215b42b880ed09fa0fac1dc841309f600cc2b78d4b088a000c0438c3b00de437c08187ac8ac319fc2b685730382324c87881a324fe00fc06a9228800700940439151000631046179099187114ae33f856d0ae614aa296c13b011201cc090856d0ae203b427e83eb0772104c33f84fb006615cc01e80c91a96111405b85110a5707046499229034506b6366844482e704ec2b780ed09fa05cc155846107d606b404480bd00e604842b685710772104c27d8d4b088a144401d885910c221bc2d28ce88a230094101c7210e5a44ea0b9c0ed09fa0fac09d81ad011202f403981210ada15c41dc841309f605cc1ea8d4b088a06441014445984a0f8624b90cc87ab15b42b883eb077215bc01d803510b2218461c8c410b463a7c2458868840700942b68721104a1cb40ff820322a23a5461641ad83a60744665419181da15bc1ea846082e7022405e8269027601cc090856d0ae203b427e83eb0772104c27d90f121ea05cc0128191195e30bc1f091ec8323022427d84fd0ada15c407683eb077201cc09d8173004a43d413490f1017a0b1c0908413088a31041f08191104a1c4c395826b0eb6021c00181ac888b00942b79151046e1cb439487210e6611845fb905a82e717bc2f2826904c215b42b78c25180e303c11b89891316168c24b898c827703b427e83eb0ada15c41dc86730ade125c421407380e613f407683eb0eba32ec1cf808880e703b427e83eb0ada15c41dc841309f6307c04480b722761cac09d802519ea01cc2308cad01e20642039c4fd09f6307c09d846119ea339401d8089016e00942b6857101da0fac1dc84130cfe132c019804102e630fc0648649197601cc0e98087088a1cb48768511245105ce05b80250ade15cc8a8872d0a2206ec0b9817119ae0b746364511838203c4828413b827603b227ec4fd0111072601f81c889fb05f42b344fb81da02240be85af0acd12c605e80b718211116089844488c349f467283e119d1044e090811318d9111638e872b010e05ac60443c789ae1c8a17cc03b007232a20e5c41f22a103c609080d9823e3322061c0bf2215027e01380291889022e67a910f19d1022604f80ed0ada15c40788c2b01860fac21985af0772323460584130116324406c81cb03fe0be46458c7b02a2) (ReplayFast.packedGroup 6 0x164006800f00ba017c02781b7082a0f2413381cf11a623fc49c41cf849a1a940f186c90c22168402e800b001a06dc01985850c86080c20c81cf0af2232a101c05d001600340db887f0af2080a133c05d001600340db8415006616141268031113a224c44f8d7503c6184443d404f8c0a00cc2c2824d0496002c355804f114e22740fe81e30a3a0d0c308889510f60c6c0c7877a809f093402781e30a3a1844821833b0f22151c2ab8267082e212a027c6ab00661614126824b00b60164027805d00be24e480985a120fe1064308888e840b00b40188eeb1ac608147874345868a17421d9c6eb0c360ce21d7c931117a090c445423f83d208fa17ec69108f9093612682fc874b06ac34c43a38c621bfa17ece5505fa48ec498923b0e1e24b217ed23b0016016c02c805d00be0bf4451883f1caa172c1d18541112d0e8e0058e55114216b412588a70a8e226c01685250eee14f430d8d8b010621ea17ece5505fa15a419685fb0c4a092c4af854712361b5c43685410eee4494474861b06220fec843888a85fb002c02c805d05fa395414542fd85fa09bc1358e5521d6222217ec53d05f90e162aa866085fb48ec72a824b001e017402f85cb0e1e255c43382fd0b4a24f490183558a9a152c1e242fd805e00b46b18e2102c63c7a076c60301d9070638281c08497092c382870705fa395419642fd849a092e38287070e02002c0168031114a25445d2862f06aa078c125860f0c2223ac446901f04d621cc8d180830ec6351c3b6818f05fa355218fc5690ad624d415489488627107c78a42fd834e256c45f8415207225240d588d085f300c401991e0855b002c02c802d0062017430e81f1051608aa155c63315890aa63058031006648da13ac60f0c22220a0e7c0330b0a10544954191925a030c47341738c1e078a005c173049a002c38081730016142c019802f201619d436384a30f22148429d8191039e2344475891d06a21c1c34e83fb12a214642d98717129220e46a242718d1a3df2133c02f005a1f6c702802f005a47720e7c00b04ce1c040e74267849a05ca0e7c17304e2092c13889510a9e223481c88bf031e25440b981e30c1e23ac2a7888d04ce40e40168031039e2fa46a442718e0e002a133d039117e0c448b0831311bd093629e8790849700cc49a858512a1044601b8110840f1a9c2d986c68407222420a888683a7182c2c441cf810621ca0d6c4a90a5e147a0b9c173001606b40e0ce5503631c1c19641ad974a002a0d2c0371ef105ce382800b801605cc4af81a50e1e255a0d2c00b034a39544b141a5801605cc5ff4193806200cc305858c832312a401780330a5e133a0c5c5691fe505ce00587910a5e21dc09a892282ab382c0a48d3e81df00bc0198155099d002e02d80590306002c077802f0066497434181558aa61332005c8091c9240f4077815500161c2c29e88be8017392481e80ef0232002c02d81050a7a0cf40b9817f10960c4c0b58e6882e700bc0188e031d1e0abc757415591b622f4467853d0a42256c3478fc91116153c386832c8233046445e82ef119d046617a82f7115503be017803309a2392481e8059005a002c004855b223e133c34184e1095215342ac80a51012110408c925d01de4494875833881df0cf407791b901e30c6491840ef81e203bc474870b11d504ee33a84ce8233002c02d8107005e00b446b88c30232212a092c74f1c8d04660bf80ff1b91040e8f48e0c81eb343c0a18e0481e31dfc43940ef8a4a14a448e40ed8ad220043b182068187185490040c18e1a258a056c041007a17d42f48266814745f41258599004206e204fc3e3074902461ab834914e1022e36d86e10679021e25d868480e7084442f40498e1a26f2023c701138500ee0c0804718ba00ec00183ad0bda17742ae8c6b016a30a489885570885011e024804700df01cc00140478aae011a026c7010e0a2b22024c0470e3e00ea023c03b030217bc340856d0ae6011c0248c89016a03046158c770c924124048830d009a31f493f884704ea2a6418f89948093012401d80172202000c1d6867f00dd0126024803a80e70eb433f84ce808f00ec0238049809210e2023c67f0076011c00b910100060eb4037c5590991011e0c0803b015a19cc2f78681191202d40608c2b18ee1924891809118ea43ac63e830d008e320417682cf05fa2b72026c6810579012601685730ae209c2022c67f21fa000a01dc06f0076156405d81810ab6322201dc06f0176060400183ad0ce619fc01d84f30a9201340398c88807701bc0c080870116011401d855d18b901162ae8c8a807702e40578181008a0124001855d185631dc643803b0c920e8c26b924b0f460f0a045c06f0176060464485570113000c1d6824c810f01bc05780bb0ade15c407783cd08e230f2037c06f183606046058003075a19fc27280738aae1322037cc090302302c03784d700e501be00183a300de30740c08c0b008a000c2ab8c21075e01ce2ad8c1e80df06042ae8c0a808f01d4023404d8ade15c48b14047849e028a01dc3f30eb9000e00190bb0111000e2ee80ed0006130426287450bda00ec2ac8448807703342b9856d209203b42d78003098a0fb404480330cfe1a0401d80bf0186315464e803d00ea192483987ad1956331c3a080eb055a04a403681e119e213a402382c70215)) (q (ReplayFast.packedGroup 6 0x6da257c34f05221b5c25280ff101e1e0c81144a3813a2eb2249c1df0581122e0508279244d11f60688217212111ce893914a88d300dc8c183d31ee911867ad84558e0a06c2229c1dd057911362d986c8888b1a9c15585b307761b1c27a84d8887b1b6c319860d0bed082e30487690bfa020c10544338dae47da216c0fb003a067a211cd7f1aae16446c544198d4a1b2a0cec5b70339105e30884910802405220ac5a12149101e2d0859286cb16dc216429386ca0a4a202c405128e101c48a8415129a14cc90587071275105620385471229101e09a885c880b1014386893a880b105420b84070e0225342a3840486b343040f08358882f17fc20b4407883220a48068407082f24a420b870b1281106637482ad0d0e24a44a0841796761c044a6441586562172203c02900561a342bf4405922a149c42e41c98d3e0efc31483fd094a298c229400980120722200c00916a90f8e00485d487c3002451543b580120ed21eac009080d0f1e00484b48787002424943af80123eba1d1c0090a350e860048a228703002442a43598012400a19dc00915650c7e0048f4886370024202431380121002011c009004501b6004806c85f3045c1e342e785ce0be478e841d1e2d0be6210831285cf35846ae841b1ab50ace33b86ca8563014c0c1429383560a4a157c63523f10ab63468e1285531b7490642a3801219f415282a303e2101a149c6991f4e40fa145c67f0cea19ec90e41b98c7e18ec0dc4275894e1132060c0c1210908062e9820084cf1a5c924424d88f20e02125c5e906b1090e3169260847318a45a84231819208c208cc4a7023108de09686d0846b1b5c2ec42278da64792102c6d52135080e00483f503c23faa0f1c2bb24ad0166195805883a71aa4846408d80120edc2568fb90802023422541cf894a137c16b85970f9106be1508086834705b46d441938bb6178423b41919a823b640b9c41d1d9d03be021803f095e03ba08cc043007e1414077c6a909e5030e7e587af03c2122c307863707fe481c22180cd075a000c4018fc3050903067b586a70b6642e47f28e94814f11d423685f680bf13a47ce405d813a189422c84570bae192c7e0405b8b6a1fc2003c039000e06ba005c00b141e2f7c2928b8e8017002c294852313e10166192832912d1013e03280630b9100ce2c9901108a500c601380251a1500be14f8bbb05820cc474a402d847208dc781400f9bae373411a8df0801b186c113822d0312068a005c9cf0a4e2dea004c00924ba1a0c0774009849a002c02c800900620174006800f009e029c016828b005e168402d88a512a223ec47582f9006609bc49a888d031e02746e1405b801a00b402d870d11cd016e006803300b61c34444405b8e1a00cc01785a105f2002c02c805d001a0a2c007824d006224b45ab83411dcd00be006802d001e00bc02d88e70066222420c819080b700bc016800f049a1c344758033111a106406189348067002c02c805d001a0a2c12682ad067a475a016c04f001a00b447a824d0e1a23ea016c02d005f002c00688a1049a002c38688a4805b18c41fc805900be003402784130942002400580a7001e0934017802d006200cc02e805b013a37cc6818dc71b2a030421182af056211543d887150dd20a2c6ea826f12a1016e04e847b001a002402c800b009e029c02d802f005a219c0c1817f0ff1030601680331be61084681404f849600342a68957049a0302007c00d1176093438688be801b0934125800b001a230445f8891001e013c38588bd0a96151c2d988b3116a153445c869f074622c2027c00d049a22fc027870b1179013e126800d001e002c44881e30c22407c43e826b06820812007c24b001a230412688bf0b42013c45b868d001e22f40f1860f0c2222bc43e83290a96151c4598f7d1169003e126800d0e1622fa006c24d0496003c0068bc0809f00c401981d2801b00c4019804f03a6003c02e81730e16013c08c8943001a002c0dc88a30c6a24c43ff88cf0326236c23983af068e07a43cb86110ee619742a682691f8223e20c9c6b103170db480741198016228c192868f0c6a003402e805f0ade0aa43568eef0b3624c40db81cf105220843b48f61232211cc44588db0c223ddc1b6829f08d213c4173404f801e002c0b9870b11460c9434781931262013c0e7811910423d84239851d11b5013e005870b11460c94347805d00be15d402785c71116073c0c5817f10d9073e2ff86e90a4223142a388e90e4a246a0c5c6110016228c0168031104220b47b0879f08e6236c0f8822b04d20e841a18a1a82e709340b98193126905ce007824d12b60bdc18f800b114a18d4027888d0c2205cc46f86d908e607a43cb818b214a405447588fb0c0247fa0c5c00f049a256c17b800b114a05cc46f84730f2a0a4c36c85a10316152c484418b8fce1a2c17b824d005e00cc34a818b0d86129427a891d0a5e13420b9c24d00162294027888d0c2218d4006805d00be14740db88d10ffe25242b786ad21563ddc2a58468809f002c01881ff04d6063c80f8ee4801f0934125800b006616140078963114a24d40fe869103c6184444682432322063c19088df0ece0db43be82b311a1003e0198585049a002c007804f03c6183c13a88e5112e1a943ce8418809f0934125817311dd003e019802f222a1614125800b00b6) (ReplayFast.packedGroup 6 0x1bc28581090e5d1d6e82c87448e5f1cbc3acc70f001500d601a864702cd1d4e20d842102d6349a137c26f0ea51d5e3f6874f82da05ac6d147458e821d3c3a245658aca05347044755843646ea397c73f0c961cbc76c41099f3a446c084426f8c961d52084d01b0211090613782408acb051c2b247558c8a3c7a3a9cf1d0c8e3d0a3a7c16d02d6192c6d347458c961cd23a0c74102da05ac6cd47419b5e05d4720473fa36e399239ec1a3029a0d6a39dc28715520cfa39ace4d02ea36ea2c9c16b1d11040e2c981028acb38dc0a08ed8834715940d187b48213422c19e402d82ee37b2007c02d001e0424788424da18609343238cb88e6747bc19f438b87160e7478346839db61a0a398cb0b074d1cbe0b58e8682cf05bc0b58e8282bf3b140bb8e4c82bb0ffc406415b82ba059c0af815a82cf34c40b38eaa82bb3c34752815d1ab11c8e7ac872310191cb60bf86fe8e5705140a381431ae51ca6195832714591c96262856d02b2162a391d0b1049501ee03d80a48b573c4c1db8f72896b17742f68442853b0a7415f42c580b225dc190899e83f707ec011429d896a0b120adc15b1ac1042611d8ef281c303840844213857e0b14340821283730a741604187830e06e21fbc21d07ed164e0a081431a2d041e094810681eb16ac2c980f4856f0adc04347218dba15bc3568f71056f0adc1d3471d83c21442267c34f0692133c56b438d829e3502016c02d001d0446088838c8e2712dc19e42b98422087c2fb41658bba17bc1164159825a3e1415c8086820f1b740838f9d0d623b820abc16502b2055c0af8e3c82b33cf40ac8e2c82cb3afc70781651dbd16b65078319137d16a62d685a917011bfe32186fe85b30b6470781491a851bfe4fb90ca87cf0f9c1e544f7829234f21d3c12d1f010e3e1778af285b3050471e815902ba3462051c06f0a12143436e81cb042e087410784f703c233ac1c782790bee3d646a880a3074e418c00c82d923111b5631f826080f7006403d90c4844718fc7c442138446084a366cde102ea39ca214c4291c3e2f92364c217050d1b0e1fa8fce806b05bc7c84031806a00c234ec24f22ca49fc1b944cf8b4616b4586439985960b3c77d43938bc63e7a1c7c04f0d5a18ec1d5859e8223044479183931e110e367548eb3071a3aea0ecc3010d09072e0f084ce82230e3c1cc8f0a817f01040ec806c806302fc70680311b1e37d46858e030d3a383a05fc0b5017e363a01ac479016200d482f873f0e5e1b0c0888eb51a66072c6d846c39dbe37040e58d42806b11e405880351b311a5e3a187d70a35172e0bc81751cbd07ce730841d1cc5046e67f81751a3902162f181f303de3d72038c3df0d2e046c03880850b95144601e85108d83344c3228d1887bf34f43228d4286b70d6c0b6816b1b190d6e6fa81751b1d07561ad8a6882230f7c0ea81108c93358c3228d5c815f19246d780af1a6102c605886c1017602d467e46c19a7a02bc6dd40b1816e02fc0588d028b9739343228e52823736ec3228dc0806b00d40138d1b1ca6394472191550236172a34ec1cb07be00dc08a81d51fed1a5e70486451c1d1a0e75486451d5919f671086451c3919be0ee82c08c9302dc0588cfe8c7b1c3438389648c5f09cc1378a1481af3dc42e440a18142035a301c3951b6d17ee0fb8e1104c1133e2e48b1100d902ce05980b919f90eae78983c50756133a17cc03705f117663258d848bab192c71c45cb8b961cb22e9cea1038e3ad22e8cd2f038e34ca277c4ef0515001601a845107a200122e5c1d523d50f8e1f183f50c7916be0ec81b685e30bc44cd45ab81ea056c88845a59b6605d47224315a08e265c18a89688b27052c0a78d0a81eb1f6c07a4125824a05e40b781771b310496092816d02d6368225cc4b909a102164dd8084888b156c20c4267866e099a147c7051419099e02482991caa26a44b98dab1f2e0a6472a89a90a7a012436c86830cee0a3c89285411e9a0adc91789f915863f848ae856913ce0cb44f786a3094a1a2433740498536099c4e18049137a392438789be80930a6c0248e551381099e14d804913821c1c72a89bc80930a6c023829b009215344d9404985320a6c4d185930b4a25fc31f854b0a8e26d44db80490d46129407f82670b561eac222870b137d099e33b828f0f9a1e241338fe1137d16ae25283bf0472137c2d087c5214a3ea479a89b08b4b0a7414c829b0b4909160d583bf0489169611989a30a8e152c4db89b5013a1a8c07f81cf07760efc8c487aa8b270a642c985a506c2169e1ad89ae8b4b0a642c985a5068619dc2c845a586ba0d6c4be459386860a6414d867713460d8c1b3897f1386164631f86fa8b1312947c19080889b1a9c2264245813a18c43f082450f0e175c92d44ff822e135c27f45818d061322129c20f043a094a2bfc0c5222e11c48d2427584ea465206dc4d701b64472178c51305e20cb22bacec9028238c22b2c0fd02d61ed22b0cecd084234f229bc5370a9f1f642f09138899b424c266452d8a164252295c1490286381a28dc3dd0a011446063806c89fb02743db42fd85fa1fcc7a844fb945204d44b644f1877e3cda0d4c5e30bb606a2275c02b005200946a644e9903629c2272c2551aa617da270c4971efd13663ac8e95206d1306206840f004512d614e81a0896302ac054801900c6))))) (q (q (q (ReplayFast.packedGroup 6 0x18e4396c27b23311ca6411882f234514ae2958d3702823442392ce03029234ca390c39b11c11c761df85888e131b7c2f085e9080646f2378c35306920d3c52b43a38746147a366d2510995057e366815e8d071a0c6f881751d011a0e0bc81771b5106260c490b68caf1a0c763868302f236f2328cd530cae19448b346d588ea459a118c2310036451a366c16f02d639f2364c16d02d6367a341c16f02da37ba32ec1511a690e5e30b839685c7033c8c2885f05d502fe05f82e28c9319d42644423895214d4908431d937a282c18e897286cf0d9c21146478952132a274c0652499108e7ed851286cf0d9c28941d583aa13a2202c025084610121e3c639078d18ce3828b8e83f707ec507449b86922b7a1d5c3ab23a21ca224ac49b092a01b2301c6df1f8d102e308840a851f0a3c19642d1960e0b445a645d9865a2d6c1688b148bab323c0a18c228b9738c40a48d7883f71c1450940eb81d607e40fd830e8843000c210841b183916ee2f285dd0b86196a2dac635233116ae31c921b0cb902f631985b50b3502e61e883d71e8102de05b8eab0172350205bc0bd016e35821f8c3f507e2198a2d4c2f505ee2a6a13ec27d04fe01b2141c281050601b21cfc74107360e7c46c459386a6477a2c6c5e10bd21982124cc170491076604581d90679162e12382510bed13062e584c087170e7c1c541f383e634722c3c5611b7215960ba8e4a8ac305b40b58da48a230ffc60b44ff86060df2151c681054510f61e984fe83af1a7c8cf419b8ade10f20c3c5bb033503ce0eb8186804f009c07944f78c721bc2019c6290065133e01f8ff0878f1b7c1e344c19ba605dc6cd436186d20d84274409186a6024223bce35029235fa137c2cb05923962038c26f0baa058c03843b38b520eca111d0eb224506461118190883f359420f84211e61097e2ed85e304bd088e1118560828b11dc2608153028a3832260c14b08ef11dc70281471c5511de0a681411d790fb60a2814719a50e46260913882e705cc6a0410382060e440a8814d1a15066e0cd907687bf365c0a48d06878b04cc09a8b4a87672e245c243a784de05440384221867e0cf411082c0872f06542c6415b8c06056a1c9c5d5029a09ba16cc5290a4a2c12059c3b3067902be05980ae82b7056c6db42a1828605046864245848a05040a18d12848b13dc7044223883e106c69c4211813e44ac23b4167978e03fc58b415980323332083c363048900c632180310a9a156c2ac8553020e04b416c86f70a1608441fa85c3044616ac220839320b2059c36e812d07ea12ec34283a702b20a845858f5922da0dcc74986d484231504262844120b2465410c81a30422051c05142118c8a084216cc1070aa615642ad854d00620b6482c839685b34654092422387ea17240ef91528437005c88f4157943620241114107878a1bdc28582d90aa615642ad854d00621434284806f020e150482c8643014608643a2864502ce086c0ab43c58a9a0b6482c85530ab601bc08381248437086c39d42d9806215642a9854d0ab60b621d5d1d112da0ca44e042d988823c4c1f686430a82142c1db916d05b2028a1cbc4c508810e460a38102816702f4059438d829205340a58d7284ef176c9164229a08e0c9c50c42198e6a05b40b58da6805b08640168da6843305e40ba8e7c842337040ba8e52839737440ba8e5c82cf03340e5415b872e0e4475141119cee05d46f240859bae05d473240318aa6142c01886ef010a028a084c24f1221028e387870d141d0216284850d0ab615342a380310dde190c2858085021246ec0668219043e084411481cb002e46c4051868100de0af407d41098eb200d2051c50b0a9a156c28480850ab21b7405191bb019a416410f91bd0df20492042c559006202142e1810702221d6c325815a810b1a0c0a3826e806b1cac1c68ebc806300d428585090c8600c425d872119d6156c8ca84c30ab21b7404287cb0eee177430d82b7050e1ac437b903d02121cb432284cf1d89021601a850b0a12190c01884bb0e4233ac3aa855b232a130c2ac86dd010a028c37f81090dee0adc058cc7102d63242051c0a30c8a02c2042c4bb0e42131436e858b0e4a161c36481dd010a1bdc39940b181620f7c0a88ede8213059c76581771ca502c60a181471b15028e0518143028e360a051ced902a20f7a01ac031232a154c2ad854d0c86142c2ac80a30f9600d41fa8fcd22da018c1e2801b014a1d12051c0310c86142c2ac803507ea170c26284bb07ea1c842e481df0dba0adc39086f70b8242a46a885e30e6500d62ac855b049a00c48ca86dd006a1bdc15b40718c92191c2ec40318aa6164c321850b0ab201bc2ad854d0a1201c43e58777020e0eac8b685db1ee6028c3aa82d90dfe00c2051cef71222093c00d86fb0cea48ba018c031073a1b32018c0310e6901c6284850d0a9a01bc2c9810900e2444c488824f0a2209dc39940718c86142c2ac85930ab61d54058850d0a12151c2a6856500de1b7409281a30dee1be4005873b03fe085c10e820f014601c483b85f722561d3c3a9870913a1159603782d90e3a041c39e42d98206159432282d88cfb11b450445938a161cbc3e5855b00de190c2ac854d0a120eac0838f7322da09bc34181470dfe05ac2c9864b1ccd00d601a86828bab19f432385d48e5f14342ac855b0a8e) (q (ReplayFast.packedGroup 6 0xea015c0690055036e114831481b3184415140b5841a0622058c15d0e45001605a800481131a8c257407f822e11a203ac69f17dd01161e982f8807718541f0402b80d60f8a004c3d301b5000e001855b0075000e00481850076156401d856f0ae2000c2818b30800701fc044800900060eb425a85e50bba00ac6488c890836196c943856f0ada0ecc5c18779170d00ae0c0807f0112002400183ad096a00ec94385e50ada17742b7865b0162140c06c802b0842106c3aa8cf1008a3342015c5e50bba196c00183ad204e002425a84f5250e15bc015811d0a9a00c45b3807516f22e1c0e48b7081b3002474840b180fe17942ee865b00060eb48138089001212d4943856d0ade0934196807519e21c2c2144075a50e000c2b6856f083601d45c18b870f7a1de43d0906f19d101fe03f803a811300ec004807f19ee33bc94385e50ada17742b7865b08521914523407fa50e17942b685dd0ade456c1e740758836121a022c6e7085100ee04480098aaa0022015c7010ef500262a9853d0aae00ac0588681008a43b4004837f21d20af2004c02b01620024022807f02c900ae00480b10f3e17bc340830d024200ac21c85e50cf2177434e822e80574a1c2f285ef0ada17742b78661045a170406c400981620114015800921da01d4267837e8057011405885e50d0215b42ee85730076044c1bf904924fe0af4161884b0386196c01541c3a50e15b42b785c30b8201a40e180fb0a76005c88441c38bca177429d920e81b3093418e402b87ae4a1c001802b0ada15bc2e090dd19260cb47ec8ced0c8a33d2058c76d008a0dfc03f80b10a5e17b433f86730bca177432d92870b760fa4279864324fe0b0c8a680d90ce617942a681090df50366425803b01b204742a8844f0e0a0f5c94381c30f6e213a0e1c00300563fe47ec87d50f4e12140e145ed80fe10e2058c04506fe4a1c03f914d0ada15bc2e090dd016101fe2f685ef00121c6c03f80c724d62c9405440b1a50e15bc2b685c101b20f5c001802b007649fc161884b19263f6405887b72199213e3828701141d1db629d876c86ff4a1c2f2856d0bba15bc1bf476da50e17942b685dd0ade1d541bfc6610b8209348f3422f845e320463d837f18f90f66380876c824331f40b58c628227044c42740d98242036464543d780060f5c1ec8cec82471c1c3808a0a8243048c0908c7a909f322c08b8c5c909700e401b8c5e838732ac0e18c9c8f3f30543cf814f181501ce06680730e6d0fb61f68c8f02a631fa423c0251a5916ae85985aa908b18d43f8484392f61fc241fc58d238d1956236863708ca459c330464f8c9e1952417c079238d20b67cd85128fdf006c41641b9a10a06e43f7482d8c16183c83090d50cc520960a18d56823f047c41243e787ce361a412c1150246393a3ffcad9024905b646c816d02d636720b7c7ff02de05dc72248238c2218d48de80cf1d15206e0d1875708360862401c8010d7e3ca2400c6bd0d763c923f2c5410fc91eee3dd8db28fff3adc0b58e748ffb1aec35f8f2e8ff302ac92180a88fe71e8c3e9c7d31db91fc633190710cc11fb66f181751ce91fae0a681511a1d1f9e30791fa8fcb1f2c46647e1803200748e580928fb7018c03390e089831304325802c8f6f322c0a18c1e8f47051c0a88d3e80df01bc3d1425584aa029a006cf670019176619687050bb1197632e81530f6d1f66714814d1e711f360f8885e82ab1f340aa405b80b606da0dfc5e31add016e02d81be8fa7050c6c347d18a821e421ccc4f3013e13220ccc599033109be1cc826f1ce1194e3f79173037d11ce06784728677194c224833b061d0b3e6fc8e17059e3892384c5ed0e111eb610a82250bed1cae3d68d728cbb3c9c0a58e268b5346cc0a8814d1a1900d601a872b02a61972218c14d1c0d0e3e21885a9071d1f360a081431a290946066825123791f161358a3c8f7f3adc0a08e2880b3016450e479f982a31f2191c3230f3d1eee0a08d9284530c5c11447b79e4e053471147b5953a0bd455c44318b522ad2039c0cd00e610c23d6c1491c551e960958f808f4710bc26842f785de0bdc57d479f862e0cac55543e7829238ea1e6c3e707991e1e3c38a428f3b05046cb479b8e0e2dc23c8c097248602623c6c78d028e050c6b0478d9d5605446984763a382051c3b1478b8f16051c0a08e268f173ad40a68e028ec70544699474f8c1207943b1434d94862a1c5eb8b07069a1d3c5bf47898c5e2a023c3c08316fd0d36543834d160d1dfe01083c88ecf1d9c54f82f515750f3655f83cc8efb1c34897477b97161c0c5c7476d8e0e2e2a34cc4970c1e11221e0c629077e165c529845907821a623b3c2f70ecd1dae3878b908ecf2aec1778b028ecb1c1c5f0476392ce468a213c70f17c109b6136876b084d18ce3198b92885310a45f54347952e1c1c547424183d20d1c12047618e162d2216bc70517bd08ee11d82d68ebb1c2c5f0475b8e023eb23acd245178d18761138796811b18740464753869a1d3e315873c8b13129434a83bf1e0a16243ef8a530d7620523a2cf5f08551cf68d187651fd100ce1df80328e4b02cc37747158d761af47954345868a0e6c11f457b8d1a1efc38a857b1ffe1ba2150c2a10e49110e04c8f6d05c610c4217860f00f2110a39dc1f524451cd676c81431b051cc637087308e5f) (ReplayFast.packedGroup 6 0x2840af908b067a03d40ec8e491801057e002802701421534263852f02be07640b480f483b3000c31a86dd1046483c03987ef012d05a600186350dba0cfc2da872f12220fdc1b98d7b021a04920afc15f1801048689881208143000c00284bd004e057c80b854d1e2612f405080bd02d10636001863516160a6c37b8aa123de178c32d9141058102f631a86ad1ee202f42cf8aa91fb905a6050854d097a131c214816902b23bf433b84b682b3000c37b815882d3000c585829b0dee2a8481e830f02d21fa40df41698ffe0c3a0afce49004d05660ec80f4826f0b445f041138a5e03664428550804f009c08980050a5e131c06c81370e5e0de4048852b2262195c048837902b21afc0af870106fd056675881411c4904de1d5833f01ea025c04c91bb003601940318663212e210c31c837901221efa06cc0030ce222141038551187618dc1b280d90c22123432a821081b30eac19f83d901ea026c4178096804f04dc013852f06c208b2013c003026e001425e84c70a5e1b8408983ad0a42081c84e88851876154431b836501b208b4456817f06ae3b4410f82a720820c4409a891f16fa29045e68bd50c121ca4041842b150a20dc41981f50bfa1da4105874b02b20804212818d02d2009c0aa41378a5e04dc442870105f104de297870105f2000c00284bd0e0214bc2a88113040e427461d80d9000605fc7688365097a427410386370656131c29786e1075a148410f82a7026a2dfc492878714862f3c1a68605055a07d441481590bfa1da4105824502aa342c100818d004f082401340d98e5e03648e282508227044c09b822f8a5e0f1209bc1130a5e04f4383822c82270284297870d0e0204dc5ee40a18e1a04f2002c521045e02842a586350a8e1534002811313e627ac4ef84a521021f743c287c7049626b480e813f1381092e31a834f0d4603fc26f83bf140a1ab410382c3141d044e00280a1045e151c2a686350a96148408989c90546271c4e287dd094a1e143e3824b134a407409f89b0849718d41a786a301fe137c1df89cb0d5a081c16189ce82270014050822f0a8e15342a585211c92044c10cc70b07ad044e089870b13e1044e28e821707f218d410c86ad12f62aa410e81130e161b4c1d48975121a27ea10cd03d0f3218c404e870b13d213c450142178e162772002c0a10a8e001410b813516f9085e11780a1000a151c2a6854b078a40f428e817f0c6a085c356897b022604d45d08a85179a29041fc8631013a15a43a7826b043231e210bc51d026a2ed45d08bd5160a2a1431483bf0356041c91580758cda01d20afc13517bd0016050822f0a8e0bdc002870b026a2dea002c547000a047e09a81330ec100162a685470c6a152c28e80050d5a2aa408f8113800618447bb824b0226008400c8410823f25ec369870b076610e41fc81350c6228fc5e585690e9d00162a3854d0a9640f4001832b085205fc75c851d0c6a11a430885b51eee0cc410b865b12223da46bd8e9909d61684086815f0eae05b420e8117071e047c3b38cfd1a76174411c8421000911a638583b308720d4c09a863116062f4c39e8a3e887304d45414429800618d436e80730e6e019403188448843057c3ab809d0841086648891bb2392042c3ab82190843107467d816b19f90f8e1b7867720610f866ed8dcb059a36821ecc0f522621eea17bce49014314bc050822f0a420bdc0fdc1fb109e15da1ebc9f1027e26fa1e7c6070c0a25ba1d4c9cf13e23cd44f442f7910a0bdc1038585079e284c48189d113e627f450289eb138212941fd86010c4e14643ef8717242a0ea44c8872f12ed0f3e17b8585079e1c0492f42f7910a081c1eb8a1313a227cc50289eb07f6129428c871710720bda1ebc585079e1c04194832512f247144d043cf8e0209c64e989f513fe09c44f643a18c16197a18ac543062a150c116870b07410ece09a8b9e8743150c23f437f82662d7a18ec29905d10c563808360814302842978315063a0d8609a82d6863b1c0418ac52f045a14bc17cc70b08fd0bde1ab842a85ab1ff438a8f3e82bb20044018f3a81432214050412182420492050c003045e0284338852f0aa218dc0ae861109221cb432a91bd06f2024409291950a55057619f83ab232e0bda050c22f0a5e154405091c5232e0b52050c00301420d041d0909d043d0286117852f0aa219c4241900705360434584815d200e18dc103867103ea056436884cd014216f407c827d0b19028600186710da2133432780f9014210020aec00306f6057409285e30ca9087e1a0821e82b3000c8988073012e198c0ac826085ef0ddc0b7919509de402a098c0f902610b5631b80d90e5a09461bd84b6845f14bc128822f20022f6a117c22f148e0946117825101450b0e34a82f501fe2d4c16a42a38a9a152c4e29081138d0946117852f0e1a093609a82498e1e2f7a117c22f1c922b1c2978e49049214bc3808bdb027a4092124cbdd027a04de09b8b5a845f3924091852f0e0e1c34116c13517c5087e1598b08843b2aa43cc420d9222000c063824882bf0864084815e83930bd419641c38de60d820c4c34b134506060018180830b000c10e858a830346ec10f825082cb000c16d83768247048c8a48a1282bb0dec39941218216439c086411d87b249da08bc2f70f69016e2d7805a822716bc329403b8a76))) (q (q (ReplayFast.packedGroup 6 0x155c27b41378a823d3436d8ac3110a06c413a853d0322152c29b84a707321adc0e481d5026a1c1c09b41d58a7a482c2ec41c98a7a482c0c8925508761e440ea851303921d8c095818301f6019426d41d58e1e0706383847e83633d3429e81c1087649541b281911c2a0eb42a5920b0362144c4b989f905e2266c148832105f906c60ea81b11421075638189ff135e25e48d489a0838314f42a5920b110a0a3c2a5853703821c0c4e1813f13e907060e08a108387070c0ea4399894e0e62237c29f071d0ee61dc84ed1f3906960e382cd03490fa62378f1283330fa40cc85990efd058e0b1905d22a9117e22f8f1289b7007c3f243ff893e3a2a1acc6a309b504661bd82af04c101ce03981191c36125c3388fe10d521b1415c83590ace14c42a843598232386c7f086750d8a032c1ac84010256428215cc60f07fe18dc3d78271057242ba1acc11901960ac2039c497023218d491e83590ce201cc25e43598d4a18d491e81190c1e0d6406682b08233392424b853b0fce183c8e6850702321542283c4970a76142c3f390670c1e473427083590d521542149c9ad142627ac4ef8293140913960298051030500160028566897b142c2b344278e0221e21dcc24b1dfd0e2e283803086b33b4c2ae83590cb50bce41d8420856b092c086423b8d3e08ea103c2b516ee1e6c1038e5516e90ad61038b751c922dcc3878e5516e1081e10386e30569081e3808b770e1a2dc428e8ae10e162dcc2a686cf0a8e2cec5b18a7316d62db42b485ff046a28c48e28aaf0a160bcc2d08579040e2dba15acb1f16ea1c045bb8547027e2daa03ecad900fa02aa11dc3bf0ad61b6425283fd101e44a439387b104761732013cf8f097a0ad44c9897f1f1e0c641c58985211e18d433289871efa260424b90a50b421c2c2a6898f1306009c11c898a87170ad43fa425d84ba02421c4c38b07720e1c1c48ea287730e2c75341919caa14f428585031e9a150437786eb0bb60ee419981910b5e1bcc2a38031203a109c1968ab116e22e0c572868b09c906462b9853d0dde0ee419985850ab206422c2c6eb0c3615043c88e011f4a0e6c3c541918ae614f42ad8103098a06421dcc5730a7a1bac30d85411e9a3954284850b0a0616142548547242245742ad8559077216bc0c8c17f032116be2d384550b5d169e22a8b8c8b0b15cc2818e550a1616142d345af80621daa213c42716f1169e09a84270b1704cc5a344278062109a2c2ce550a1611522b9c53d0dd6186c2ed86ef1e9a395428585030ae6151c01889ef13ce0cb44b989f90d2a1a242b484a50dae0c4409f89bd066640744cd8781135115ce72a850b098d0d1e1a387010ae515de33d84ca8ae71c3454845718e0229ba2b7d1f1138604d45a6456d8cde0a122aac7011789075683681d489fb169c4e144f78aa612d2279c70113410566308815889df42dc15e44eb8ad21a4404444e58ad2022226dc7c1205d133e39782c31aa63bb2266c62f0f8a1e2203ec07d0279131e22a9247142112d629e84b4897f155439744bd8e1a263225ac555000912be34f803286d30da427e425b8e021d7212acf4504b60f62001c00304a912360018654890f000c3264073800601ca242c0030c9d11ce00184728907000c3d6446980061e920d7c003035d117600187308887000c22142db80060b6a21cc0030da910be00186508573000c15c42e380060b8a214c0030c05102e001840a884b000c8444421800644d220ec00323791046001867c8813000c8fa42b780060ada1fbc0030bf50f6600184e484a7000c1294275800609d21ebc003085d029e00180a687ab000c5a242a980060aa20e9c00303a5021e00180868767000c39b43a98006498a1c7c0030f510d960018bd886c3000c814434d800613da17cc00307a90bde0018fc285d7000c8f942d180061022161c00323190a9e0018fba84b3000c12c42a3800612fa150c003161509c6001912684a3000c22e424d80063e02125c0031dc1091600184da845f000c845422d800641ea10fc00320c5086600182ea8417000c40f42098006202a0ecc003102d063600185ce82b3000c7bb413d800617da089c0030d09001629d8004817b25e419789a0804f183c85340058226152c013800502b214bc05e91d5138102f62978218800b056400284bd098e14bc08980270a42153478980a3027a147405e818d13e627ac50789df135a281425281d9210106362a68f130a3a02f40c682018e1627a20ecc7dd0d2a3ff20c6c51d031a1c2c4f88a03135626742b5868f0111056672481138226009c0fd411382b21524089415982b2009c0ec89c10a5e474a0ecc0270a5e05643808a1313a6270c4fa89ed1e6a401c3f1925f135e3e5c4408dab132625e4397812282b3009c0fd8003000a12f484e852f004e1484089888502b20d5c0ec89d113e627ac2528f330e2e20e42158123040e28120ecc003097a42742978113110a1c040acc9ed1426274c4fa89af1e6a1f743c2902f13424104188815904e105a61ee85011ff6417a0acc365024502862f185eb0cb5009e013854b01420564117415f97f20efc5e341598006001425e8027202e000c0508005097a131c013815f03b205a437b8b0b02b105a60af81d9097a153478980bd0c6a131c8c7818d154a0a820afc52f1c92093409e40a18006009c00284bd098e) (ReplayFast.packedGroup 6 0x53e08180c521b2060c09785a907ce1afc0a781491a5607946bf91830f9e10f20f2c1030746172c0a7814918460e342d4914f03c9053e08180c5030604bc1f3810f236a43646fe80df029e04048c184d30439053e68b814f0e56040c06283a30b9643646fe8c590b52060c09783e70d7e453c3a487d7087a11dc0f2c1e5208a094c08443a3870e16a2175d0690d950b9e26984d7043b15fc23b41e5873610fa0b0c0c521b1041e0b0817907bd036606c80ed0c86048a076c39901d901d608380ff077e01d2076c0a301b344940088033862200cc1d783f90c461c3c1758a110a8e1bac3e589f10bb6186c4fd86d712ea09cc09f89bf0666013480e80ed135607943c9821d0d5a1bfa019c7770a7a03642ac80d90c86104c1cc8613075e0fe41d1870713fe00cc1f984a11fae49b2019cf570d8e27b434986a7140e168c01940d981b211141c5856681b3186c06c82730e0e25e206cc6430c360e8c30984bd0ab6178438380d908263e942a189ed22be46bc1738e631e36027c26b8f18875f1c3c4ee8707073227821d1c47b08f21c3c4ee83a30e0e27821d1c44507160e861418566838b07144f689b50a8e04fc4f141c58e0e279c72a81c48723158c141438184f607bc376435b8e1a2d82197c57d065d0c7e18f82b4867715048da925503221b6c19d8469025603ec33a84da867746d40c883398f961b3218fcf9d0e3641a218ed1c923590c6e2db83a0862712e4265428ba32a3e7414584ca860f0c1c18983071caa1c2c53743138e1e29aa183ca6d060e39242b88a70860f39245388e550e0e29aa17ec21504310be62ba814708610bae3218454857b190424542b18d6e1092155d2250acd0a3604e862b077e205422b84590b4211e42eb8fd50cc50a1602a87f0836317ac2f180c90415004600881b0800b00440024283802212d213ec01109ed087e00883a2840700441e341e1802209f2075c01101d507760088282835300441c841558022105a046c011011905060088202823f0044200403b802200ea036c0110769016e00882f880af00441e1405580220eba029c011100d01460088f4a808700441c0404180220c7a01fc011063500f60088312804700440114015802201b2009c49700260cc431a860f0cc2196c0f0801501a240f41424015802a004c14d80110c6a183c33086dd075200f42a9833a807b1b7429d84410dee087a00ac011213e0012009c0130c6a48f2009c07300220a6c1838635203a183c83c91c5061a016c8e484ef0bea0bf415e81dd050a125422391410cb5004600a80430352139402a805300a2004c008803d007e11fc0c8874d205603ec7b68140802b010c08f84e50082005401e803f024a06440aa85670f96015c24490d50b021924174837682ab14f4021c11f00860aaa0a0c35b02aa050426b8dc88353047c0d48043051a06a408f863c855718f4146c4ed12b106a608f8043026e243c383890680af010c02880570519047e272804300a2015c588854b0a9a11fc0d4811f00620aac29e811e8557159c146c5410941047e2a3811e8353010c483828d11ed047e02a8043026a0baa021c0510562010a077c1751bf902b604382be808702b40218055007a00fc08f80ef11e214a40d1852f035103be01e803f015a047c07788d500e6258417a816c81df03bc0568427008503be0778055053e02b408f838f035304d4493411f8e02010a077c0ef015a010c371803d007e04941bc8505067d03be056804301de047c46e86fd11c5047e099805481df0c7402a8053002603ec07a807321ed02b605680550a8e010c724811e815b151c2a6854b162206a4056805100aa014c0c1847f02fe03bc2538135067103be020803d007e141a021c05300a2060c01e803f08fe0aac0d18e5508a2163c021850b0a0610ec485854d01dd010e72a80550ace138424788ed0086149421d854712410aae72a80550a5e04d4490413d8c6a04f2021c043110a0aac077890a8a0f38fc0ba8dac8a0b07bc13d8639126d03be07788fc89db1c1c3808952815b0dbc056434586320d1218ec6ab06390ce648b83bf11e5069608a81a485d72464386892083531ac41b68338815b02b40d482ea894f232444c81ab12091146021894b16220aac21d44278dc61c04213443b92ba1c144b2431d808200fc18e442792c21c2c4b24339853e1fea19ac09d06c60f82168ce6d08a23672146c3bf127d03be1df894a80ab1394213887501de4064077842710ea014402a8ee3051a056a077c47f094e21c42838531066a213419c84ed084e21d430d884d0876010c1bc81ef1dae218c09f885705a221441df88530a0a03ba19ac43b084e21d419a836b0a3914c6028805700a60154420803d007e2124177816c8a3b20f4028803d007e0154013828504d61d02283c4a710e210ec2138875008200fc199850706ee1aac18e4507884e21d4199884d09db151c09f8856894f109c43a870f1caa21aa21dc03d007e139409244278876109a23fc043007a00fc2c3443b80a60144021803d007e2c44431854b10a6060c2a68851077e161a1ccc38b08310d9638090c6862f16b4195831716b90bf62d891d885e30bd4177804c84771c2c51b41d5934e148c4d240f181e2075419189c083ab0c641928323132d07260f4823a809b07240ea804d159507567d881351339072631087768363)) (q (ReplayFast.packedGroup 6 0x3ec07180e5011606fc10d8341061a013c38583c48117022c06b83a681170cb426486dd05463dc437b85c9096e0cf4191815c801b39240c180c5236a453c02991ad232e156c15c90ed01f6038c072801d001a022c23481d30d4e06ec0898713056e0dea089c53d0209003600e8b0906ee003411481b71d8206ec13186a70be6044a114c25d0fd90036191800d04510ae62ad909307c90ade19e834103e2031415e82610aa217a47c642a98ab61b2a147c33d0646029a0f2c17302ea0792137c26f174e1c1c5d7426f8e1a1c045d4426794961c04524425789a212ac86a40ad815a1b2a09ec6dd0279094e2ad84d082630d94319411f9fc21b442de88850b6e424c03985570d4a1544264912b0a3d03860bb8d78813f3f84355850b0a4241a470d85bf013e0154095888501c204c42de80730b6e19248958671090e047c290815b07120c0c059409f823e386c7f085b700e6142c29086490b7a44ac04f888520d2392490580050256060c062883f035a154208fc5210a163f848348e1b2416196400280d10256047a002c50b00090946053913d028909362a08977049a1c344b9424d8a8225dc039870b12e908ce15c9206846342c410e422d8462266c1168707134108c611884f3045b0934116899b0a9a03644cc861904650936116899b0a9a03644cc853f04671c344cf42319caa267a116ce55133e3924385804c8447274406c8a0a843b167c8a2859c8437184440285b50aa1084e8698080840b00cc36d824d020a0fac324408182fe02020f1c21b0acd04de0be81470345020620980810106074409b81910f961b3426883eb0acd04de377803301661bac2f091390fa243b468d81910ace04dc0ba817719fa34dc8c5846506de1542040c0810a4a14dc9058a3d0e1e1c1c51f83991485020604081d180660266377833b0165020604c80810066000408190ed034502669058098820b00cc07d801f095a1f9204cc41300661b6c0e8853703c635041228099012e380403080171b7e068c0bc8135020a3b241b584cc83c73e948d78d61073635b20e8c725006706d401986eb0c1a1bbc199854f05cd06d638380330dde0ccc23581b503a2151c0998a2e83a306d401986ef066611ac1d141b580661bbc19981b50e1e078a0dac1d10dde0ccc0da83990add06d601980830dd618342f086ef0666186423587cb0db6151c2a181b5036604cc5a18adf02fe0d3c07f8d210e36457c17c41e3809e151c1bf41d183a2186401986ef06661c1c0998b2c83a3186401986ef06661c3c1cc8133165100ce375860d0dde0ccc30c846b0f9600cc4e689bd13f225cc0e889a91b561e5c0f189db040a15144f7420580661bac30686ef06661f2c4fc846b12e607444d485f90c3227344de82671b561e5c0f189db0a9a283414781e70ad21b6c219862714021a9c2858313054642520f1c1e70ad2081410941d18dde0ccc375860d006626f4235897303ce1f2c4fc85690c3227342fc81d113b6078c109ca0d0417151c09f89ee83c70c441a582fe83a31bac30680330dde0ccc23587cb0db615345068455036a06ca019c1d10dde1864383839913a600cc0f1854513e9078e3778399066604fc4e141d18dd61834377861908aa1c3c50889cf0a9a00ca0dac6db06ee0de414c86ab06be401c0a7850f045a124c0da85c483671aac803814f09b106be05486370415069638082d6801b0cdc00640c788ea031a0b9c00107bd053e09681ae828712ec22e402b80ca00aa08ac55f0721041e2ff857a82030c6c421406f8aee01ba063c0c70821037e241821281770b3c05d8e19059a37ea05dc2cb059237da05cc26f075d02de42f8442814f1fac395407f820e054c3f5404f826a04cc5a44039800205e46f340378a760edc40686152152015a012c105021612cc07382a880071b6c00140018002091411180038dc21b7436f856f0e020f12000c21d0ec6175401a8387029e000c2f08025000200e42b384bb056e147c2738550800308741c381090f1a074405b814f0baa09d4129811501be03247a280a50466095c00d838d059a15643e98001009e08c48b184d30b1e04043a381b2800301fc8c180010ebd00962a48471043a1d8c0a785d504ea094c08a84650e6a15342a2844f006e013c1e880a709ae1f4c262839d0ec600d46a08025017605cc3e181e30ba5029e1e8821d029e175413a8253022a037c01a816b026a35045db8901017606941c681e30e0e20c2027ced5028635fa01cc6f7056e159a001c21d0ec6000c10e838702121c82001c21d0ec6175401a83870072153400184ff014d00e610e85d5070e00e40d885668073113c10e85d5006a0e1c0a782b705be1aac35a82e1071a094c01c81c7022a13140d8873508da11c423a8003091a10e405c820b0f1a02dc027864b080a3ed20d8c46707b206c412842e7826a162a0f1c1cd03a20b9c0f1878c875f3c0c1378e81059a3cb21d1c13309f50e1e1c3814f1af2050c5448ec8871b20947504387843a0e1c3b142e79d2e050c6a742539a56050c728421d9512053e081816103ca053c0628183236a04bc2d483e70596172c17382530a8a0872173c2e70205094e08185a9029e05840f282cb0b96453c09a813304a62ce4177839b156e10fc8e2904484a7040c2d4814f02c2079416585cb0a9208761cd8109087d07966fe81491a55) (ReplayFast.packedGroup 6 0x282a184c03317690bfe0198bd485ef00cc50942e78066299a172c03315e90b7e0198b1a85af00cc5fc42cf80662c5a166c03315250b2e0198a96859300cc5df42bd80662d8215bc03317850ac60198b12855700cc5d342a580662a3a151c03318050a3e0198a50850f00cc5ac427180662f8a136c03317b5098e0198bf484c300cc1a0425d80662ba212cc033165507e60198a38808300cc19e4023808207e410f830f081a103c152802284af00cc0bb8a8c80ef06fc03b903a84ab051c0a88c0c849f054468d409b813615842b2424d9b7e000c0d182750f39092e0a88cfc845705341154249828e320a089c033022509067a286670acd08f609a80e4846f00040d142318066152c442831481cb00cc072422b828e363a0bdc03302f508a60198229144e1c04512422992d6151c09a8a2081b3271406c89da842700cc23042058d4e456490282a083bb092c8d841d39a5a054474b41d1849a25ba0d8c1b104a907060f782611ed608ac3ed87e1037506de4f08a07077e27b20dac34f0a2506961a78357093506468e483888133415423940679eb20ec4118403380ce00cc04c40678a8204547a6819100ce095c265406783220454375861b2416150401990ed040a1574033922522d211941cf407180e208da0cdc6cb0da23eac324418fa2d6386a04cc53d032202642b3418b864e0c8411640998a7a0262027c56f0e0a013a029c42f1e8a014c8a14189825a0aaa0bec5a10aa61b420bdc17b0e0e1c345f1417b97ba1c045ed41778e0e0d6a0b4d06b0796127433141678d3e1c720afc70d13b503ce4de870d1381028e1ae8081877e02746f540318e1e00c4321870702be03cc04080310c86028c0e084c68147059c22781350a82028a0b3c03313e201340b3854116f6084c290903d04da2a0a0b3c04f13e103ce01880f302ce43ac51f41678e0e00c4321815f8a8e14cc263854104262e42019c011006503ce87580ed826a25d2051c0ed139d020604080a30eca15143838bac814702042a3854d173d02060408707027e2cd42a68b5e810300c43218707205600440da87cb009a028c2a08b910102131a051c6430a9a152c5198ba3173209cc0c784eb15e60db480e829f10121ac41728a77050e03cc1a98ee880631c34018405d8f92137a018c70f0c861184018854b101218fc5e38167162e1a8c02e8bab01462aa41b781f50a8e1ab40b4815f17f212941fe84df07821f22051cb5d0266028a02ec6430a9a1182018c64308c200c42a68baa8063190c23080310a962f1a018ca93013a113c1a986431bfe118436e84d302ee00c40b38b17031201743b887751f461d441d2817b17f205f41ce86ad07420ad47a2816c80bb027402e823d0776057c0d386ad052d062604e87b30f721e1438c902f204209040268a4d238a2d720bbca9306a6189432184d308c215343588bab013a05dc31d815f17f21a7c0c487b30f723e8c38c8fb30482069c0c58b5c83130274312845700ba19143b88fa3102905de3218461203a151c5ae813f02d1059e387816682d3190c3be824882bb2c643808b1682b72afc1e4412f9e26425c2cd4105a27a3e9400c8f9304e1038e27182b081a7027459940538c72014a066c15b019a034c84f8004819b3a6c07184c301c63a6c14d8453213e1b84184830d0e76033401a80870dee07ea071c3a101a70a6c07180d30619038e2ae815a81c31b846a980c905ee06ba06ac48f0aa1034e14d80d508a61cea045c4fd06a20622038d0b50d4e244a025c1dd233100260978071001215746c0400980d2155c071817500e204ac045855d1a06344c6b4814d22f21afc3a180090fae35f402584d30afd022e2ae8d8280e304bc04586d108f2038c0bb817500ce01c46b58d051aee362432286bd01a501c6097808b0da211e4071817702ea155c033810500e235b40708d071b161afc32280d2820b04bc368812b00ce33e468881050d82034e19680d30cc501c60718175021e05348bc81690e860574038408b8aae11e4045844101c605d4095812f021e018483483b70d96476c30784490a2233e46828d0700e205340b4415d8fae066a082c6bf1a19022e2ab80e302ea0574093812b025e043c0828d87011635b435f8168820b155c071817502ba05dc097810f029a04146808d0522f21afc34b4105825e018488c810520be1d0c3eb819b1aee04bc6b5806701a60e6c6af419b821e01a41ee84f909a6135c2bf86bf1acd0576095812f00c234546868d1719f2446435f8105825604bc83491390d96074400540e38aae049c095812f021e34246948d1f1a5645e43a187d70d7e3fe4280851b0096348c1e98d2709a6117c69240d3a012411487c824f0c220d82045c08b02ea05ca045cd2b029a3422038c6bf1a01014e0fb83f704b2098a006d1ad236a453c0c18053001a022c071810502ba004406985410f96084c27480710b4d0576082800d0306034c8da914f235a163433181bf03363d342e3411382261c0438584a31529044e0898705152602745d54113952e02745d740e3a36a038c082c08b001a060c06991ad002204d4230858d227203960d2875d17c5038e0c8811281af0ddc7ef8378811746d4008855b0116150408283388117151c008800d236a453c029808b051e16a480d81350ecd022e2a585470ab60044006818301a646d48a78053235a)))) (q (q (ReplayFast.packedGroup 6 0x152c50d82c9001e44dc3588efd0a8e0044016901b0bb6187c02e855d00ea149c17240758bb62d1c5408b9d00ea0d7404e83e9102637c46f68de908362de202ec05d01022d1c5408b9d06ba48e2040c13f060e1eac0698b3309e22cf202ec6e50dce01744098075027e0c1c3d580d316662cf409283bf0d3e03f40e74075968e2ec45408b9d01462f4202ec12501fa01d4336866b0cd202045a38bb115022e745e88b7903d20efc113805c8103148c09f81e280eb01d45a38a81173a2f445bc81e906ba48d42b5861c80eb148c53a81e316ce2e1c0e48206805b003c3588efd0022151c89b82c91436152c2a686dd20b23d14333828320ce13d40a7810313de28044f380d90512059a007c54d0a96286c164800f0a26151c0ff81350599003e007802d0711017e2938ae2801f07f4016855d0cc6286c0de85b50a963b0c2a686671dfa00942a381690de2003c040870b046a03fc72f839b1cd5003e2a6854b1436199c77e802503fa00b42ae8663037a18d40088547247a096c103800f00ea1c2c2918bb2805b286c2a5854d0dba017c05c80bf02d607f431a80110a8e46d41e5855d1d863da4134802d04b601d43858b3f15f606445de402d8de23da448880810e1646b4087812b239208ec18b80bb0c221a0c3f6802d07c203741d48163001105ae2a5805f017e3b0c50d8f690a9a2444164818b1c9209c205fc0d10a961b743588efd206a1e3c21080be8173045c77e91be80bf0b5c77e86930a8e004431a913703fa0b2405c8a1b0a96153402f816b14ba296c5308a5f05ce29942c482390a4616848528a5882d70b2405c834f0a9a152c50d82d703fa18d489b80110a8e3bf4349805f122204948ca82f9004d017e7b4891104d201d40b881e906ba05ac02f809d1f8237c43b786e72481017e1ae805f172a07e411f86e71e05017e1ae813f01fe2e7c5cd81ab00bd05ae134816b027e2bba0b5c35d03d202747e08df11b6a1dc43b786e70f8e3d5409f923515ee2bfc0b5866d1fe905c63d5817115a62b545688adb0b12148c11c8415159d05c61b181ab1d3a372c0b8809d00be2cd203ac2ad0f560e1c1b2807506790ab6156813f06fd0ab6156813f06110ab61ae82ad01fe017c0d5813f05fd0b5e164854d12220b5c28981250a9646540088547017240d488d822f008205144f782e5827e26f216bc2c90172286c2a5854d058e20b413e82d7232a0be416642d7922204920c8c319047d02e650d854b0a9a045c77e85470022406c28982cd206a0b1c0c88f69021602e429381fe859b276c50089e700ea009a164c39900610a0e120866705050a264f783130a4627320ffcbb115022e7403a8bd083230b2415b41178dee0092050c1bf05120282012c1170d621ab435286770a9a0f8c012819100620b320c8c30f03e217ac2f1831d1da5009635883e30cee0c3c0f8854d03fe04940c88024859b0cb438582c98a260a94155807504c50ab616782d7059a01d41ad423594ca2c345818af3045215ac3038234847726ac09a8b0281030e44040823b059d020613a82e7071a0204172427585ea4962138c031065a144c38582f50722496212cc50d03c108ee16b8fb70599080674186bb1cfd017e72b805f1e021afc77a41178dee045a0fccb9503562bb208bc1170d4a1abc100823b03f1080633b81f1061d07fe1e1830e83172be45cb833514f5045e35886ad0d4a1abc1f183bb022e004c103818b04b607fc100833283ff1d4c164870b1779045e35886a50d5e045c0c5cafb0e160dba08bc6af0d4a1ac40ff818b022e0d3c12c425b86da1c2c53e425984c21bdc79041f38c7218440f7872f08e60e020f1c1e3165a1c0412c4075835618ac03a41e384b2041c3858b28820f152c1038259020e2c9c59d8b230d1a17fc2a68547013e2c7459090810e2e20ac374832b1361041e3868258812f27d4083827104b605ec04b8a43110a078c28a81550aa1078e44280d50741066e0008275020505fe8ca8102820f03942858271065605ec0f98073013e11343688a4316fe2f5c7f090930b4216dc30286ab179e2c1c34682ad020e20a43fb900d0b2a066c25f8a86812f07fc138817f04b605ec13e8073013e1e1c6a09123230a025c0f181a283e705ec0ff80730f0e07fc0398fa516fe22145db809f04e20ca428586d10b4216dc7f08bcf0d561a341568b071d8620a407f900d1a56347c004919d022a0e6c8d683ad03e50f1631a804a877700c4196870b07750f0e0fa8ad8878344640d6427584ea068a079c37707aa0dea019c03301e50eee019875882ef00cc0bb415d80660572002c03300090b1601982c484df00cc13742678066099a08ec033023904c60198130844700cc11140f1806603c2149c03305250ed60198aa4868f00cc1a343b180663e5218bc033062d07ee01981fa824700cc091405980660162191c03306450b6601982d8844300cc11043af80661cca1d5c03307550e9601984b6801700cc00543a380661ce21cfc03314f10e7601991ee872300cc8d0433f80660cfa1c6c033161d0e1e0198adc86ff00cc582436f80662bf21b6c03314fd0d960198b3686c300cc507435b80662eaa1a8c033178d0d060198b5c867b00cc5a0433b806627ca19cc03312ed0cde01989ac866700cc4f5432780662702190c03314090c6e01989de862b00cc4e843138066) (q (ReplayFast.packedGroup 6 0x14bc2a2850b0a720c7c1378f130aaa0a5406d86d30d4603fc73f8e7b1d0231941de84d5077e1b9c3728811101e1e5441a87831f3222041218fa105a607ac0f6813912aa001a02ece4902f5015e2a1854b02f5014e0298b0101b6465c3be40538a26151c109850b05660e3a003c1c7000d00f603580da80770cb438580da806f1c0406d4015802a00dc29d8f59032a023483e4015806e00547a38f591e9e077c1db853b02761344285850d0d86015c058403790323d3c01b803b07ea14ec029403b9eb200dc0ca8f4f03be0edc29d808d099204b402e803a806f3d3c00a803d1e8e0edc29d806700d214241f98037007619242f881d90acd019e29d8f591e9e077c1db85c900ce1924096842c80cf14ec7ac8f4f03be067c00c83b700ce02c413b84991ed900f61db853b0a59005629d8f59032e3d3c0ef83b70c2a037483e84d1095a0fd401e880d0896033c286801481bb3d640cb80f701f200f401b40db81b608c418940db81b60ac406e82a3203603b206ec0dd01db03b414340dd81b60ac414f83130e0a04d4196838f04d9036e06d80dd054503b6099831281b7115415b80db0a1615141558f65106e294c7f086a70da21a8413140db81b609b206ec0db0a8e09b206dc1350625036619980ff066d035e1cf86f481a7004401f4039801e0d241ab8353069e00e405c808b01a6003c38590331529022e0ae870b05bd00e6007834f06a60d5c1a48039068e095c81985130e1a0b7a01cc67106ae003c01c81a50b26470c0fa84cf075d00e6442800f0072024414f802f074900e6045800f06920d5c1a9834f01a619c404f84cf20660cfc03581b300662ab45a7832f02fa00e2069c2bd059640cc16f40c78fb2052c71840c5818e083205fc5e70be62b0205dc06b051d02e63ad82bd0e0a0d02059ce950e21029637086df009f19c402740a3891e18dc05183ab014a0e8428685090095029605183ab0c22405431b848f233212440c18141025600447df8033057e0c8a051c0110146123c31b855b014a01dc38f80cb0aee01bc1d940a5891e029405191b50a9200cc2ad8637240e029c0959195235a060c40281bf0cc6040406281930422056c2cc85810c92035c7e282ed03861fb2051c545091e028a056c525026102962a2848f229e028e002804f03f5025e2a6811e811f484c2dc828481031b242d2406b80d6151c386870104ce02044428a3b013e1514297844d0a1628d452283cd0c8e0efc36591950d563a1407f822880d701ac380897900d61c0409a809681171aac7f240818e161c04527407b867e0a84130406b9c9201ac38580ec80d7151c3858e49147d0126192806b065608b402483290e1647144ba404986560c64192806b045a0124370831100f61aac056407b86560c64192806b045a01241888b0900d60cac192822d238a0c94035832b045a045c19483110e1a25cc15480cc80d70cac019402b80561b1a014c029108d011e14c871f17761c7c110402f85361b84803835f0d56050c0ee85b7005e0ba2019c03303f6011c0398123006701ac0198547027e0cea023c06b008e01d672482f6808f01ac18a80330de622140e2807504460c6c7f086ab0d4e0a4c19080270ad6011a03ac06b062a221403a8545067501d60e28033069601ac1fd84a50e0e0c4c7f0809f0d4e14643a2832080d701ec04787010102113c03a806b00660c6409188851fc2027c0ce86930d561a9c4ff89af0116281c0db868d0a160a5443286290da21fdc203408f8e0201d40198319045a0104347808f1c923f844428073013e1aac0e289d3135e3df417789f50a5e3c9a047c0330e1a082c09140818102057c2a68122810301d403580331fc2392435586a70e0227844d78a0701020d140134081891e1cba03ac1fb0066151c385807480d701ac03dc70b006639242a38075827e27c2035c0330632048c0fd87011fc201cc04f89790d560f3c0f3808b135e0a542858fe30da21a342db89fe808f0fe4316834b207e20dc90c83390e5e42e423c85a10b6612bc1904033864e01ac023807504fa02040e2807b13861b7400786a50066151c04f8073167626dc17981a3020e26e4084868d0e7e0e547be4081910a01aa03dc701064d01d6023806b0ab6047c0194047864e1534023406b937e1c2c193405d811e0052029c3b7072e0234264402d92e20ce429181d0804b27a40128547026a2eca012cbc90e020d42007c02d001e164433a88090022286c2a686dd0992009403580750b56017406480a50fde014a035c00f101218fc50d854d00ca01ac03d815680eb003c404863f231e00c4289832d0dba00442a5831f005a06d41dd80ff1cfe1afc7354025805a003c2c88809002219d426486dd0a960c7c31f918f0062286c012807519d600c4289832d036a0eec07f820080eb0cb41f781b505a90096016800f0b22202400890690a961b7418f802504fe01d4034849d03060e8203ac4cf03c204ac07c80db016605ba016c02d0a12003c2ac825900bb003c31f918f14361984422866303b6097a016c00f1012152c7ce863f231e00c4289832d036a09d41dd400f9436152c2a682c9001e1ac477e8547005a0aac15b82a504c609b404e869f077e075c0e781a701fa0bb414f813f050d00b6016800f0d623bf40088547226e187c2ed82c91436152c2a6901b00ba157403a80810a9a) (ReplayFast.packedGroup 6 0xa6c255806f0ab2018c013826b005901be2a580b10dba0e8402981432266021c286808f092606e414b90da80cb02c4007903d1c92008c18e81350a963b0c008801b0a8e0194013806f007e002c01682f504d6396c0ba8dce80df02141cd80e880cb39240078023016240f418e81351f4a46d48a7855d0202056c0b3855b0a963b0c08b8011003615342a3806500f6464c097835500de01fc1cd808480ff002c17a805f85b2017c12e406f81d2039420f800b0746081c16880ff01c50196011830d00fe0a6c01b400f9c92152c007854701621b7400886f7056a01bc032407f81ce06f400586bf02a235c2037c55d0ab600cc1b9807f02d60eac05480d1235a04ac03740a98756453c8da855d0082040414e8a89037a0e6c0e54065856a00cc0318559056a00cc03f8035028a09141b9812d0102047c1d54063846e159c02c80670272002c3d186bf00f900f62ad855d0079006e2a6903d2036152c05880a9122212c4055806500c6018400d80c5030d03a673881751bbd039e73c81751bcd03966ee81751cdd038e385825c81c306bc0b640c58d5a0872036c5e1018a01b200ec161229e049c8d68ec31c660dec442801d01ce03a40fa800700460c340dd86b300f502fe0fd8123013d027609480e307720b8421040898076048a03fc33f02d60dca036cd5302a90176018805c80973b0c85180e9024e15748d6804b0dc2471416d839d0062056a025c1270306032c0b091ad0aba3b0c85180e9232a00cc025855700fe00c419f81551f1a0632025c22f02ca0b7405f402380964714011809d002208c40d7806d001a0344761812b011203840ba8ddf029a3642070ce71029a37e2026c3d700990276011806d238a0034095804b035e07c400882310aba19742d48225006205ac0aa813d031a0dec10f408980620382036d1c5009606bc01186e1002201b403ec16d048a1d8a036d0ed0f1501367e9919b0aa1008e0fd91c500961b8401d80b1207a15342a58547012e01f401381af045a01b404e8c351862008c19b836106760ccc3458088804708b4026870b135627c401284a5004501b610b831a8097406c0fd804b01ca406c0da404ba036012c0fd405582aa06b2025c04b238a00342ab812b00c2453c8da84a904a601b48418f8c80970044018817900aa019c025405582f204441b580e52036044c01891c50262053c879824d045643b4262812d0fb6015440d414f8dc2040c0cd90ed0ff2053a0bcc11106d6039480d8113006247141d0824100b2093411590ed035a1c240a7c137049503960f880e50062053a072d01b02f102b605680e482f308f40fd411183e20a7c18740e1812e1b840c880e102d5012e286850b0a1206b42f480310095038e07183b881e308ac12640a582f20932020c041002202940788033006a05141f690ed048a0202076c1270019029602080a5001e1be436e80f1006600442ae855b001a0184093812b014e197412281b306e201bc0ce811080df029c03b806f027102960788033002215740df800d00c204ac05381c1006205ac05280ec838304ac15c41bf81e200cc0088379001a024409587d8837b39a40ba8dd88223072c3258110836b08c42a84099828a040c17e82250131004e01d8012836739240d7c3b5035e06cc2a387668367145c1da870b05e208ea0d7c701154d001e71780068077190c01d40a38146001a01ec03d000d023e04780068143028400341ab878a001a0d3c1f3000d03ce0798006805f00bc003419f840a001a03bc077000d067632191be80e3190c0384197870a001a04fc09f000d0476321811c827b04f400341198232001a028c051000d0336066800681ab035400340e181c2001a0cac233000d064e22680068097012c0034191835e001a0c6c21b000d062e8fe800683130a340034187850a001a0acc159000d004e009800682fb12fc003407380e6001a0bdc83f000d05c61ff800682df133c003416b8e5e001a0b4c699000d048e321812282cf21140034163890a001a0afc7f1000d0406080800682b706fc00340b7816e001a0abc203000d05562c68006829f10a4003414b8816001a0a1c3f1000d05068cc8006827f055400340c18182001a061c0c3000d04ee157800682730ecc0034135a47a001a08fc34d000d016e02d8006821f481c00341098586001a083c2a7000d015602a800681fb429c00340f9900a001a07bced3000d03b60c6800681bb16dc00340db8b66001a069c639000d02f631b8006816318d400340978c22001a046c60f000d01ae305800680d309ec0034067892e001a02ec48f000d016624f800680af0a0400340538cc6001a026c6870d1e013201dc03b000e0e2c08b86ca807700c4003c0071c9200ea028c11f074100fe0ea8336807b025c1d0403780b20b12011c29106b1005605e82f6800f00dc506813500760174003852f0046034c18082090d4e44e420685e90bc200542a38053058e0dec29a850b0a72191c2a28261007a061c70d803f1512099413c81c0807f06241d0881d00a100f689590d5236a001200ac00700ba12a4150811700a60b1c36f80570a5e0c7c01f8331007a019c00a921100ae014c06d8123023a020c2948d2b01fe1552033c05d0a5e142c29c86d107de420c0d6403f80ba14bc01f8007800e151c02e400780a60b1c1b3805d0dbe015c06d837704ae))) (q (q (ReplayFast.packedGroup 6 0x2c002801105f200348a780f701a2083c39d833e80170044009871f0015004e00580050006003c38d82370462027c00980292246049401886e102760dec0fa807d006a108c03f4035801e0234026403180061c6c00582370052448c0928005001e0dda014c005013e003c001802306ee069409282490489004e1188005001e000c033805901aa461409087090046025c0ab837c80170014005810f000a003c0c581b48017000c38d80050016027c11b83db0049002e001871b000a004c012800b0bbe179c07b803c804b08c4002800f000608dc02b80010aba014c0ad8155035a06d40bd8e930231002e0098231000a000c38d80250aba156c0aa81ad0052002c01a80030e361afc018403582a234a2018c1511a3d0096009823100061c6c0188029006a1fcc03e82310052000c01280ff0d7e2b9c29482ce806b00142ac84bb02aa147a012c0050462009435f87f30ab20152009c231000a003c001871b07b608dc0188763002603fc17a80248063051c12740298006017c07f82070a4a14a4184400d8fb2054c06340058062004428582eb006200a4002812b235a000c1188ec30a1600448a791b50e3e2a2400683a709820b241bb829b238a2c247f086a709020bec08e87070176020c139811a8053157408a8559006200a402086e1007600d408180cf0c8e132c26881b50956455c21b8463086a107201ac029008200ec3708031006a033c3e6803f04320b8c23980930c2e005c03880fa807f17a423181ad036900d608a80030ab200d4014804100761b84018823104c20acc3688763074a0fcc1bd803f07361e3201fc279030a313c22d840322dd00a62ac8031083200a4099817680530454001855900621b8401d91c5007e040c38d8028807f0454171809508c61b2c8c381b48053471401d86e1022a00a4171842308c606d2014c559007600fc08a8237238a1b840188231006a1fcc09b82bb212a093c125802903a601f40c7845f013607340578044807f119406483c1036900f612a85d480333f9c1d54003800600642ac9006803300640028002803300fc001c031002201742ae8019000604ac8d6871f007a2a2402591b5229e08c4021800f02aa06b40da80bd02f6057c35a8047067e028a023c29920660664174401980860984020800d22c20a7c186803100c20282001c05d0aba156c8a780110086018c00180651f4a44f400c8047206e1b8408281a12356160c1c9805280cb00c4007815502d2191c05640038096004400181e480c70a6418e82bf20660cfa001c01100ba00c4007800300863e9489e81950032005c0d481b480970174118804b01d90176008804300c6040c0a2912304c20cfc07886e1203640cc03480650226029402e82f9013a0e82034c011046e0196021801100c6051419f90332036040c891806501e1018e008823100864654031833f075600d4891808080c700441189195046e1b8480d80690062018c03681ac80d301a480d80110462465411b80430846018e0188063036901a6819901b002208c48ca8237026e092c032c03102261514031c0c30159015e00086828087010c8cb80230093003c09980b88087465c018403f8ab6401a01ec3a700a500ce1d5802f82120dd2015c2b30da20b0406e80b502c5009e031830e802b005402182f706ae010c0fd80490a8a005444283330066010c17b802f067200fc18d903f106e20d43b98a530f0a1f1c8108027007a40cc06c80570642036c353802b033d015e00a804305ee1a6c1df88151ea61372024c057002a0cec0248361007e01cc18a804305ee027c4428333094a3ccc38b88390856064c1904057802a010c1ab82f68093010c35c81fa808700fc007402f8066005401f802f020e0c6c2a382f70046025c2a1807306660c5434d83f900360d5c01380d706d220dc23c87730b2e294c07e8189064100be00a802300ea07c401186e1007e00bc0a5845b007e02f404b80f9002204fc0b880570a2a010c849812b099500be01f8015067600bc011831b110a0ccc34d84a524120d0c1c18038805f027c011401b8dc2006c1b5816e802b1c0401f800f00661b84024801503f602fc0178545002200fc00789af110a27b407f8193063e0f340db8e84805f00fc007807313a622144f689f51efa1a3428589ff01ba1b4200ac03f001e005401981fb110a00ba00ac033007e08b4034800f03f602fc4428073002a27b403289d280d300fc0078033004608b43478049007e2214039809f13da274c30286e900cb209c41087851f7a40bc79a89af08de27d2031d221024900fe0448032807b08b4819902f066d00b6000819b1a0e3b0c0ba8d2a8037025c0f781a700d205ac0b781b1000e0ddc06080228027022c382815c801f152c2a380b10dba003c80d86b110120044009855d0036003c36e80b10a8e152c80d86b10022004c8a791b5007a1574020822f0a9a04ac25591ad0356061c080833f0166031200dc041053240dc15f833f08fa0502009c041053200cc0098567200e01640338063027205fa009c559010e040c0a2833f07620502007c54b0a8e02c436e8e49001e40f408b802300360044032802d2392042c0d1816d01c2004c15080cd0eaa002c03782f5007d01be08184bb00c500b6008854b051602c4032800f022e0044724801b0046153481e85470dba068c3a080e10542) (ReplayFast.packedGroup 4 0x3a003c0112246004c130833f05361b8400683af00160014001823102760dec01a8181000e1024160806b1d29004e00680191fda002c00b83ab0025005e0068005005e3e94046913d00f204f400180171c66448c00c8fed075603cc0d287ec80330104006830b003200ac017c00b00220512015c6e1000a000c065813b016d0066005803700270044053400d801600142f985eb001a004c00c803d01e9006600985eb0be6001401e800d00160c44009833f060600e42954013801a17ac2f1800b000a004c10a820f032e040a009c0050bea17ac0ac8041001a17cc00580df01e90036006800b0bea17ac2f985e3000a00640ac8013008100662fa85eb0be6178c00985eb0bc6001402081f5063a03da009c00501ee156c015400d8bea17cc0028013001a00bc01885eb0bc6001400c80d101ed0066005801904c20cfc18281f50ada00c42f585e3000a03da00cc0310076004c0058019007e029a00cc019006d00fe2ab80308077032c42f4031806217ac2f98005007600f617180768077002c019c011020500c6009800d0bea17cc002802f80460424007809080270014001800f005e2bc4002800f002617d42f585f30bc6002c0018375006607dc123819704a100be2fa85f3000a000c011802e8027000c181837503de0cfa006c5eb0bc6)) (q (ReplayFast.packedGroup 3 0x156c761801b0566424c1bd80ea802f00140038097001a007c01080170082006437080230ab6157402d80508033001c0058003046200440868103005208da00bc007238a008400f8005001e025c006801122ba06d4027805a8027002c001809106ea0be2004c0050ce2001c00580d302fa02640b5400780260cfc370800d075e001c004800b000a000c007809f110a0044081801d00590026009800d00320cfc1d7802b00260cfc00b86e1001a0ebc00c8005000608c42ad855d0022007401291ad005a0544004402d8016000c0168173029203ba012c00b00ca009200cc00b0066001e00b8005000e019c8c24017800a) (ReplayFast.packedGroup 2 0x5400180070002471400280488007001c00091c5000a003c001809f110a00440048ec306ee015a004c0050022001c00091c5001e00240094001800a003c003800d0006010401180110462027c000800b00120dec013400b800a001c02080230462005c007800b0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25559 : (runProg 6 (evenMask 217) (s25559,get4 s25559 0) p25559).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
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
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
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
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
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
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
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
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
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
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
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
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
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
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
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
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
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
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6059 := (m.poolC false [6, 27] [60] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6075 := (m.poolC false [6, 34] [60] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [60] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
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
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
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
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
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
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h13 h15 h32 h64 h78 h79 h92 h96 h106 h111 h112 h122
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u77 := (R u13 Z599 13)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s25559 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1082,(R Z4894 u78 78),Z1082,Z1082⟩,⟨(R u117 Z1903 117),Z5870,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2759 53),Z7070,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z228,Z4134,Z228,Z228⟩,⟨Z1221,Z5288,Z1221,Z1221⟩,⟨(R Z2052 u48 48),Z6314,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2943 121),Z7261,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z517,Z4589,Z517,Z517⟩,⟨Z1474,Z5484,Z1474,Z1474⟩,⟨(R (R Z2268 u42 42) u48 48),(R Z6720 u92 92),(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u64 (R u32 Z3268 32) 64),Z7600,(R u64 (R u32 Z3268 32) 64),(R u64 (R u32 Z3268 32) 64)⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),(R Z4772 u78 78),(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u32 Z1609 32),Z5693,(R u32 Z1609 32),(R u32 Z1609 32)⟩,⟨Z2598,Z6869,Z2598,Z2598⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3873,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1119,Z5094,Z1119,Z1119⟩,⟨Z1942,Z6014,Z1942,Z1942⟩,⟨(R u53 Z2808 53),Z7116,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z317,Z4238,Z317,Z317⟩,⟨(R u121 Z1277 121),Z5323,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2079,Z6402,Z2079,Z2079⟩,⟨(R u57 Z3014 57),Z7419,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u4 Z564 4),Z4644,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u32 Z1511 32),Z5524,(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2348,Z6755,Z2348,Z2348⟩,⟨Z3353,(R Z7688 u92 92),Z3353,Z3353⟩⟩,⟨⟨Z913,(R Z4798 u78 78),Z913,Z913⟩,⟨(R u32 Z1627 32),Z5730,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2666,Z6908,Z2666,Z2666⟩,Z3620⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3984 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1153,Z5170,Z1153,Z1153⟩,⟨Z1970,Z6094,Z1970,Z1970⟩,⟨(R u117 Z2848 117),Z7190,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z353 4),Z4310,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R (R Z1338 u92 92) u122 122),Z5407,(R (R Z1338 u92 92) u122 122),(R (R Z1338 u92 92) u122 122)⟩,⟨(R u106 Z2173 106),(R Z6498 u92 92),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨Z3072,Z7453,Z3072,Z3072⟩⟩,⟨⟨(R u13 Z653 13),Z4697,(R u13 Z653 13),(R u13 Z653 13)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5557,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u106 Z2391 106),Z6789,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3418,Z7799,Z3418,Z3418⟩⟩,⟨⟨Z970,(R Z4824 u78 78),Z970,Z970⟩,⟨Z1788,Z5811,Z1788,Z1788⟩,⟨Z2713,Z6944,Z2713,Z2713⟩,Z3694⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4031 u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1178,Z5217,Z1178,Z1178⟩,⟨Z2010,Z6186,Z2010,Z2010⟩,⟨(R Z2909 u128 128),Z7230,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u65 Z415 65),Z4418,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1386,Z5445,Z1386,Z1386⟩,⟨(R u111 Z2216 111),Z6614,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7490 u92 92),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z669,Z4728,Z669,Z669⟩,⟨(R u15 Z1569 15),Z5586,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨(R u112 Z2493 112),Z6825,(R u112 Z2493 112),(R u112 Z2493 112)⟩,Z3505⟩,⟨⟨(R u68 Z1015 68),(R Z4858 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1838 4),Z5836,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2740 117),(R Z6990 u92 92),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3809,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1100,(R Z4898 u78 78),Z1100,Z1100⟩,⟨(R u117 Z1911 117),Z5962,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2763 53),Z7076,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z253,Z4174,Z253,Z253⟩,⟨(R Z1232 u96 96),Z5302,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u112 Z2058 112),Z6326,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u57 Z2948 57),Z7281,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z543,Z4614,Z543,Z543⟩,⟨(R Z1496 u77 77),Z5495,(R Z1496 u77 77),(R Z1496 u77 77)⟩,⟨(R u112 (R u106 Z2279 106) 112),Z6731,(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u64 Z3275 64),(R Z7637 u92 92),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R u65 Z843 65),(R Z4778 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 (R u32 Z1615 32) 64),Z5699,(R u64 (R u32 Z1615 32) 64),(R u64 (R u32 Z1615 32) 64)⟩,⟨Z2609,Z6876,Z2609,Z2609⟩,Z3579⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3877,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1124,Z5107,Z1124,Z1124⟩,⟨Z1949,Z6034,Z1949,Z1949⟩,⟨(R u53 Z2818 53),Z7128,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R Z332 u79 79),Z4252,(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1299,Z5337,Z1299,Z1299⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6422,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u121 Z3028 121),Z7428,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u68 Z581 68),Z4673,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u32 Z1515 32),Z5529,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2368,Z6759,Z2368,Z2368⟩,⟨Z3372,(R Z7695 u92 92),Z3372,Z3372⟩⟩,⟨⟨Z926,(R Z4809 u78 78),Z926,Z926⟩,⟨(R u65 Z1698 65),Z5749,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2671,Z6913,Z2671,Z2671⟩,Z3651⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z3992 u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1158,Z5188,Z1158,Z1158⟩,⟨Z1974,Z6122,Z1974,Z1974⟩,⟨Z2878,Z7194,Z2878,Z2878⟩⟩,⟨⟨(R u68 Z367 68),Z4336,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1346,Z5415,Z1346,Z1346⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z6514 u92 92),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R (R (R Z3100 u92 92) u122 122) u128 128),Z7457,(R (R (R Z3100 u92 92) u122 122) u128 128),(R (R (R Z3100 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u13 Z657 13),Z4702,(R u13 Z657 13),(R u13 Z657 13)⟩,⟨(R u32 (R u15 Z1556 15) 32),Z5563,(R u32 (R u15 Z1556 15) 32),(R u32 (R u15 Z1556 15) 32)⟩,⟨(R u112 (R u111 Z2432 111) 112),Z6796,(R u112 (R u111 Z2432 111) 112),(R u112 (R u111 Z2432 111) 112)⟩,Z3430⟩,⟨⟨(R u4 Z980 4),(R Z4841 u78 78),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1815,Z5815,Z1815,Z1815⟩,⟨Z2717,(R Z6960 u92 92),Z2717,Z2717⟩,Z3721⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4035 u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1182,Z5221,Z1182,Z1182⟩,⟨(R u111 Z2014 111),Z6206,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u57 Z2922 57),(R Z7238 u92 92),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4502,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1391 u92 92),Z5452,(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨(R u111 Z2222 111),Z6646,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3183,Z7503,Z3183,Z3183⟩⟩,⟨⟨Z678,(R Z4752 u78 78),Z678,Z678⟩,⟨(R u15 Z1573 15),Z5661,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6833 u92 92),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3531⟩,⟨⟨(R u53 Z1038 53),(R Z4873 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),Z5857,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),Z7001,(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3837,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1105,(R Z4902 u78 78),Z1105,Z1105⟩,⟨Z1919,Z5982,Z1919,Z1919⟩,⟨(R u117 Z2783 117),Z7082,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R Z275 u78 78),Z4190,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u57 Z1239 57),Z5309,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2066,Z6342,Z2066,Z2066⟩,⟨(R u57 Z2955 57),Z7401,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4626,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1500,Z5503,Z1500,Z1500⟩,⟨(R u106 Z2284 106),Z6739,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3317,Z7656,Z3317,Z3317⟩⟩,⟨⟨Z885,(R Z4782 u78 78),Z885,Z885⟩,⟨(R u64 (R u32 Z1619 32) 64),Z5706,(R u64 (R u32 Z1619 32) 64),(R u64 (R u32 Z1619 32) 64)⟩,⟨Z2623,(R Z6890 u92 92),Z2623,Z2623⟩,Z3589⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3881,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1128,Z5129,Z1128,Z1128⟩,⟨Z1959,(R Z6057 u92 92),Z1959,Z1959⟩,⟨(R u53 Z2822 53),Z7141,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u4 Z339 4),Z4270,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1308,Z5359,Z1308,Z1308⟩,⟨(R u121 Z2123 121),(R Z6450 u92 92),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3038 121),(R Z7435 u92 92),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R Z595 u92 92),Z4682,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨Z1531,Z5537,Z1531,Z1531⟩,⟨(R u112 Z2376 112),Z6781,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3380,(R Z7706 u92 92),Z3380,Z3380⟩⟩,⟨⟨Z941,(R Z4814 u78 78),Z941,Z941⟩,⟨Z1744,Z5792,Z1744,Z1744⟩,⟨Z2693,(R Z6935 u92 92),Z2693,Z2693⟩,Z3682⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4008 u78 78),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1164,Z5192,Z1164,Z1164⟩,⟨Z1984,Z6138,Z1984,Z1984⟩,⟨Z2895,Z7198,Z2895,Z2895⟩⟩,⟨⟨(R u68 Z377 68),Z4362,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1363,Z5420,Z1363,Z1363⟩,⟨(R (R u106 Z2188 106) u122 122),Z6546,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R (R (R Z3104 u92 92) u122 122) u128 128),Z7468,(R (R (R Z3104 u92 92) u122 122) u128 128),(R (R (R Z3104 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u13 Z661 13),Z4714,(R u13 Z661 13),(R u13 Z661 13)⟩,⟨(R u32 Z1560 32),Z5577,(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u111 (R Z2453 u79 79) 111),Z6806,(R u111 (R Z2453 u79 79) 111),(R u111 (R Z2453 u79 79) 111)⟩,Z3465⟩,⟨⟨(R u4 Z987 4),(R Z4847 u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1825 4),Z5828,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),Z6972,(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3726⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4040 u78 78),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u32 Z1196 32),Z5234,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u111 Z2021 111),Z6226,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2935 121),(R Z7244 u92 92),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R Z462 u42 42),Z4512,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1398,Z5460,Z1398,Z1398⟩,⟨(R u111 Z2233 111),Z6666,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R Z3208 u128 128),Z7570,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u15 Z710 15),(R Z4760 u78 78),(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1597,Z5676,Z1597,Z1597⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6843,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3539⟩,⟨⟨(R u117 Z1058 117),(R Z4880 u78 78),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1862 68),Z5861,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2749 117),Z7005,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3860,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1114,Z5074,Z1114,Z1114⟩,⟨Z1931,Z5998,Z1931,Z1931⟩,⟨(R u117 Z2787 117),Z7098,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z280 u78 78),Z4220,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u121 Z1265 121),Z5313,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 Z2071 112),Z6362,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u57 Z3010 57),Z7411,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u4 Z557 4),Z4636,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u32 Z1504 32),Z5507,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R Z2316 u47 47),Z6746,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3339,Z7667,Z3339,Z3339⟩⟩,⟨⟨Z901,(R Z4787 u78 78),Z901,Z901⟩,⟨(R u32 Z1623 32),Z5722,(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2649,Z6902,Z2649,Z2649⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3885,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1137,Z5163,Z1137,Z1137⟩,⟨Z1965,Z6074,Z1965,Z1965⟩,⟨(R u117 Z2836 117),Z7161,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R u4 Z346 4),Z4294,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1322,Z5387,Z1322,Z1322⟩,⟨(R u106 Z2164 106),Z6470,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3052,Z7445,Z3052,Z3052⟩⟩,⟨⟨(R u15 (R u13 Z611 13) 15),Z4692,(R u15 (R u13 Z611 13) 15),(R u15 (R u13 Z611 13) 15)⟩,⟨(R (R Z1547 u78 78) u96 96),Z5551,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨Z2382,Z6785,Z2382,Z2382⟩,⟨Z3412,Z7737,Z3412,Z3412⟩⟩,⟨⟨Z966,(R Z4820 u78 78),Z966,Z966⟩,⟨Z1761,Z5804,Z1761,Z1761⟩,⟨Z2705,Z6939,Z2705,Z2705⟩,Z3688⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4027 u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1174,Z5210,Z1174,Z1174⟩,⟨(R Z2003 u47 47),Z6156,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2904,Z7223,Z2904,Z2904⟩⟩,⟨⟨Z387,Z4398,Z387,Z387⟩,⟨Z1378,Z5427,Z1378,Z1378⟩,⟨(R Z2210 u47 47),Z6594,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7475,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z665,Z4720,Z665,Z665⟩,⟨Z1564,Z5582,Z1564,Z1564⟩,⟨(R u112 (R u111 Z2485 111) 112),Z6819,(R u112 (R u111 Z2485 111) 112),(R u112 (R u111 Z2485 111) 112)⟩,Z3495⟩,⟨⟨(R u68 Z1002 68),(R Z4854 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1833 4),Z5832,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2736 53),(R Z6982 u92 92),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z4048 u78 78),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1211,Z5266,Z1211,Z1211⟩,⟨Z2030,Z6303,Z2030,Z2030⟩,⟨(R u121 Z2939 121),Z7253,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u106 Z482 106),Z4542,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1418,Z5477,Z1418,Z1418⟩,⟨(R (R Z2264 u42 42) u48 48),Z6713,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u111 Z3257 111),(R Z7583 u92 92),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R u15 (R u13 Z719 13) 15),(R Z4767 u78 78),(R u15 (R u13 Z719 13) 15),(R u15 (R u13 Z719 13) 15)⟩,⟨(R (R Z1603 u79 79) u96 96),Z5683,(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2579,Z6852,Z2579,Z2579⟩,Z3550⟩,⟨⟨(R u117 Z1067 117),(R Z4890 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),Z5866,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2753,(R Z7042 u92 92),Z2753,Z2753⟩,Z3787⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3803,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1088,(R Z4895 u78 78),Z1088,Z1088⟩,⟨(R u117 Z1905 117),Z5871,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2760 53),(R Z7071 u92 92),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z248,Z4142,Z248,Z248⟩,⟨Z1224,Z5289,Z1224,Z1224⟩,⟨(R Z2054 u48 48),Z6316,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u121 Z2944 121),Z7263,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z535,Z4598,Z535,Z535⟩,⟨Z1475,Z5485,Z1475,Z1475⟩,⟨(R u112 (R u106 Z2269 106) 112),Z6725,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u64 Z3269 64),Z7601,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4773 u78 78),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R u64 (R u32 Z1610 32) 64),Z5694,(R u64 (R u32 Z1610 32) 64),(R u64 (R u32 Z1610 32) 64)⟩,⟨Z2602,Z6870,Z2602,Z2602⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3874,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1121,Z5098,Z1121,Z1121⟩,⟨Z1943,Z6016,Z1943,Z1943⟩,⟨(R u53 Z2809 53),(R Z7118 u92 92),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R Z328 u79 79),Z4242,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨(R u121 Z1279 121),Z5324,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R Z6406 u92 92),Z2083,Z2083⟩,⟨(R u57 Z3015 57),(R Z7423 u92 92),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4646,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u32 Z1512 32),Z5526,(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2356,Z6756,Z2356,Z2356⟩,⟨Z3355,(R Z7691 u92 92),Z3355,Z3355⟩⟩,⟨⟨Z914,(R Z4799 u78 78),Z914,Z914⟩,⟨(R u1 Z1663 1),Z5740,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2667,Z6909,Z2667,Z2667⟩,Z3635⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3986 u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1154,Z5171,Z1154,Z1154⟩,⟨Z1971,Z6110,Z1971,Z1971⟩,⟨Z2859,(R Z7191 u92 92),Z2859,Z2859⟩⟩,⟨⟨(R u68 Z361 68),Z4314,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1339 u122 122),Z5411,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u106 Z2175 106),(R Z6502 u92 92),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3076,Z7454,Z3076,Z3076⟩⟩,⟨⟨(R u13 Z654 13),Z4698,(R u13 Z654 13),(R u13 Z654 13)⟩,⟨Z1553,Z5558,Z1553,Z1553⟩,⟨(R u112 (R u111 Z2428 111) 112),Z6791,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,⟨Z3420,Z7838,Z3420,Z3420⟩⟩,⟨⟨(R u4 Z973 4),(R Z4825 u78 78),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1789,Z5812,Z1789,Z1789⟩,⟨Z2714,Z6947,Z2714,Z2714⟩,Z3696⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4032 u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1179,Z5218,Z1179,Z1179⟩,⟨(R u111 Z2011 111),Z6194,(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨(R Z2910 u128 128),Z7232,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z4420,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1388 u92 92),Z5446,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2219,Z6622,Z2219,Z2219⟩,⟨Z3158,Z7492,Z3158,Z3158⟩⟩,⟨⟨Z670,Z4730,Z670,Z670⟩,⟨(R u15 Z1570 15),Z5654,(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u112 Z2495 112),Z6827,(R u112 Z2495 112),(R u112 Z2495 112)⟩,Z3527⟩,⟨⟨Z1023,(R Z4868 u78 78),Z1023,Z1023⟩,⟨(R u68 Z1848 68),Z5837,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2741 117),Z6992,(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3823,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1101,(R Z4899 u78 78),Z1101,Z1101⟩,⟨(R u117 Z1913 117),Z5970,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2780 117),Z7077,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z254,Z4178,Z254,Z254⟩,⟨(R Z1233 u96 96),Z5306,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2059,Z6330,Z2059,Z2059⟩,⟨(R u57 Z2950 57),Z7398,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z544 u79 79),Z4616,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R Z1497 u77 77),Z5499,(R Z1497 u77 77),(R Z1497 u77 77)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z6733,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u64 (R u32 Z3277 32) 64),Z7646,(R u64 (R u32 Z3277 32) 64),(R u64 (R u32 Z3277 32) 64)⟩⟩,⟨⟨Z864,(R Z4779 u78 78),Z864,Z864⟩,⟨(R u64 (R u32 Z1616 32) 64),Z5703,(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R Z2610 u122 122),Z6879,(R Z2610 u122 122),(R Z2610 u122 122)⟩,Z3581⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3878,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1125,Z5110,Z1125,Z1125⟩,⟨Z1950,Z6042,Z1950,Z1950⟩,⟨(R u53 Z2819 53),Z7133,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R Z333 u79 79),Z4254,(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1300,Z5338,Z1300,Z1300⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6426,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3029 121),Z7430,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u68 Z583 68),Z4674,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u32 Z1516 32),Z5530,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R (R Z2370 u42 42) u48 48),Z6760,(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩,⟨Z3373,(R Z7700 u92 92),Z3373,Z3373⟩⟩,⟨⟨Z935,(R Z4810 u78 78),Z935,Z935⟩,⟨(R u65 Z1700 65),Z5750,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2675,Z6932,Z2675,Z2675⟩,Z3671⟩⟩,⟨⟨⟨(R u4 Z156 4),(R Z3994 u78 78),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z1160,Z5189,Z1160,Z1160⟩,⟨Z1975,(R Z6126 u92 92),Z1975,Z1975⟩,⟨(R u64 Z2879 64),Z7195,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u68 Z371 68),Z4346,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1347,Z5416,Z1347,Z1347⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z6526 u92 92),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R (R (R Z3101 u92 92) u122 122) u128 128),Z7459,(R (R (R Z3101 u92 92) u122 122) u128 128),(R (R (R Z3101 u92 92) u122 122) u128 128)⟩⟩,⟨⟨(R u13 Z658 13),Z4704,(R u13 Z658 13),(R u13 Z658 13)⟩,⟨(R u32 Z1557 32),Z5564,(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u112 (R u111 Z2433 111) 112),Z6797,(R u112 (R u111 Z2433 111) 112),(R u112 (R u111 Z2433 111) 112)⟩,Z3452⟩,⟨⟨(R u4 Z982 4),(R Z4844 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1816,Z5825,Z1816,Z1816⟩,⟨Z2718,Z6962,Z2718,Z2718⟩,Z3722⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4036 u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u32 Z1184 32),Z5231,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2016,Z6210,Z2016,Z2016⟩,⟨(R u57 Z2927 57),(R Z7239 u92 92),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R Z436 u77 77),Z4506,(R Z436 u77 77),(R Z436 u77 77)⟩,⟨(R Z1392 u92 92),Z5453,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2224,Z6647,Z2224,Z2224⟩,⟨(R (R Z3205 u122 122) u128 128),Z7510,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩,⟨⟨(R u15 (R u13 Z706 13) 15),(R Z4753 u78 78),(R u15 (R u13 Z706 13) 15),(R u15 (R u13 Z706 13) 15)⟩,⟨Z1590,Z5672,Z1590,Z1590⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6834 u92 92),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3533⟩,⟨⟨(R u53 Z1041 53),(R Z4874 u78 78),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1857 68),Z5858,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z7002,(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1108,(R Z4903 u78 78),Z1108,Z1108⟩,⟨Z1924,(R Z5986 u92 92),Z1924,Z1924⟩,⟨(R u117 Z2784 117),Z7086,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R Z276 u78 78),Z4194,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u57 Z1242 57),Z5310,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u112 Z2067 112),Z6350,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2999,Z7402,Z2999,Z2999⟩⟩,⟨⟨(R u4 Z551 4),Z4628,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u32 Z1501 32),Z5504,(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨(R u112 Z2285 112),Z6742,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3325,Z7660,Z3325,Z3325⟩⟩,⟨⟨Z888,(R Z4783 u78 78),Z888,Z888⟩,⟨(R u32 Z1620 32),Z5707,(R u32 Z1620 32),(R u32 Z1620 32)⟩,⟨Z2634,Z6891,Z2634,Z2634⟩,Z3591⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3882,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1129,Z5145,Z1129,Z1129⟩,⟨Z1961,(R Z6058 u92 92),Z1961,Z1961⟩,⟨(R u117 Z2833 117),Z7143,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u4 Z340 4),Z4278,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1310,Z5360,Z1310,Z1310⟩,⟨(R u121 Z2125 121),Z6458,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3039 121),(R Z7438 u92 92),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 (R u13 Z602 13) 15),Z4683,(R u15 (R u13 Z602 13) 15),(R u15 (R u13 Z602 13) 15)⟩,⟨Z1533,Z5538,Z1533,Z1533⟩,⟨(R u112 Z2377 112),(R Z6782 u92 92),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3382,(R Z7713 u92 92),Z3382,Z3382⟩⟩,⟨⟨Z942,(R Z4815 u78 78),Z942,Z942⟩,⟨(R u106 Z1749 106),Z5793,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2697,Z6936,Z2697,Z2697⟩,Z3683⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4016 u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1165,Z5205,Z1165,Z1165⟩,⟨(R Z1998 u47 47),Z6142,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2897,Z7200,Z2897,Z2897⟩⟩,⟨⟨(R u68 Z378 68),Z4366,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1364,Z5422,Z1364,Z1364⟩,⟨Z2189,Z6556,Z2189,Z2189⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7469,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u13 Z662 13),Z4716,(R u13 Z662 13),(R u13 Z662 13)⟩,⟨(R u32 (R u15 Z1561 15) 32),Z5579,(R u32 (R u15 Z1561 15) 32),(R u32 (R u15 Z1561 15) 32)⟩,⟨(R u112 (R u111 Z2481 111) 112),(R Z6807 u92 92),(R u112 (R u111 Z2481 111) 112),(R u112 (R u111 Z2481 111) 112)⟩,Z3488⟩,⟨⟨(R u4 Z989 4),(R Z4848 u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1827 4),Z5829,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),Z6973,(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3727⟩⟩,⟨⟨⟨(R u13 (R u1 Z180 1) 13),(R Z4042 u78 78),(R u13 (R u1 Z180 1) 13),(R u13 (R u1 Z180 1) 13)⟩,⟨(R u32 Z1197 32),Z5249,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2022,Z6294,Z2022,Z2022⟩,⟨(R u121 Z2936 121),(R Z7246 u92 92),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z464 u42 42),Z4524,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u32 Z1399 32),Z5461,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2239,Z6674,Z2239,Z2239⟩,⟨Z3211,Z7574,Z3211,Z3211⟩⟩,⟨⟨(R u15 Z713 15),(R Z4764 u78 78),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨(R (R Z1600 u79 79) u96 96),Z5677,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6844,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3540⟩,⟨⟨(R u117 Z1062 117),(R Z4881 u78 78),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),Z5862,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2750 117),Z7010,(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3861,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1116,Z5085,Z1116,Z1116⟩,⟨Z1935,Z6002,Z1935,Z1935⟩,⟨(R u117 Z2788 117),Z7099,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z281,Z4222,Z281,Z281⟩,⟨(R u121 Z1268 121),Z5316,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2072,Z6370,Z2072,Z2072⟩,⟨(R u57 Z3011 57),(R Z7412 u92 92),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u4 Z560 4),Z4638,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1505,Z5508,Z1505,Z1505⟩,⟨(R u111 Z2322 111),Z6749,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3341,Z7673,Z3341,Z3341⟩⟩,⟨⟨Z903,(R Z4795 u78 78),Z903,Z903⟩,⟨(R u64 (R u32 Z1624 32) 64),Z5727,(R u64 (R u32 Z1624 32) 64),(R u64 (R u32 Z1624 32) 64)⟩,⟨Z2660,Z6905,Z2660,Z2660⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3886,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1146,Z5164,Z1146,Z1146⟩,⟨Z1966,Z6075,Z1966,Z1966⟩,⟨(R u117 Z2843 117),Z7163,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z347 4),Z4298,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1331,Z5394,Z1331,Z1331⟩,⟨(R u106 Z2166 106),Z6474,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u64 Z3069 64),Z7447,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u15 (R u13 Z612 13) 15),Z4693,(R u15 (R u13 Z612 13) 15),(R u15 (R u13 Z612 13) 15)⟩,⟨(R Z1548 u96 96),Z5554,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z6786,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩,⟨Z3413,Z7761,Z3413,Z3413⟩⟩,⟨⟨Z967,(R Z4821 u78 78),Z967,Z967⟩,⟨Z1765,Z5807,Z1765,Z1765⟩,⟨Z2707,Z6940,Z2707,Z2707⟩,Z3690⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z4028 u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1175,Z5211,Z1175,Z1175⟩,⟨(R u111 Z2005 111),Z6162,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨(R Z2906 u128 128),(R Z7227 u92 92),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u1 Z389 1),Z4410,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1379,Z5428,Z1379,Z1379⟩,⟨(R Z2212 u47 47),Z6602,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7477,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z666,Z4722,Z666,Z666⟩,⟨(R u15 Z1565 15),Z5583,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u112 (R u111 Z2487 111) 112),Z6821,(R u112 (R u111 Z2487 111) 112),(R u112 (R u111 Z2487 111) 112)⟩,Z3498⟩,⟨⟨(R u68 Z1006 68),(R Z4855 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1834 4),Z5833,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u117 Z2737 117),(R Z6983 u92 92),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3735⟩⟩,⟨⟨⟨(R u65 Z213 65),Z4122,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1212,Z5281,Z1212,Z1212⟩,⟨Z2033,(R Z6306 u92 92),Z2033,Z2033⟩,⟨(R u121 Z2940 121),Z7258,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z487 u78 78),Z4546,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1447,Z5478,Z1447,Z1447⟩,⟨(R (R Z2265 u42 42) u48 48),Z6714,(R (R Z2265 u42 42) u48 48),(R (R Z2265 u42 42) u48 48)⟩,⟨(R Z3259 u128 128),(R Z7584 u92 92),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R Z4768 u78 78),(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨(R (R Z1604 u79 79) u96 96),Z5684,(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2581,Z6854,Z2581,Z2581⟩,Z3563⟩,⟨⟨(R u117 Z1069 117),(R Z4891 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1879 53),Z5867,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2754 53),Z7044,(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3789⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3806,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1093,(R Z4896 u78 78),Z1093,Z1093⟩,⟨(R u117 Z1907 117),Z5872,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),Z7072,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z249,Z4154,Z249,Z249⟩,⟨(R Z1229 u96 96),Z5290,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2055 u48 48),Z6318,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R u121 Z2945 121) u122 122),Z7274,(R (R u121 Z2945 121) u122 122),(R (R u121 Z2945 121) u122 122)⟩⟩,⟨⟨(R Z540 u79 79),Z4604,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1478,Z5486,Z1478,Z1478⟩,⟨(R u106 Z2271 106),Z6726,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u64 (R u32 Z3271 32) 64),(R Z7633 u92 92),(R u64 (R u32 Z3271 32) 64),(R u64 (R u32 Z3271 32) 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4775 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1612 32),Z5695,(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R Z2607 u122 122),Z6872,(R Z2607 u122 122),(R Z2607 u122 122)⟩,Z3575⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3875,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1122,Z5100,Z1122,Z1122⟩,⟨Z1946,Z6022,Z1946,Z1946⟩,⟨(R u53 Z2810 53),(R Z7119 u92 92),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R Z329 u79 79),Z4246,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R u121 Z1280 121),Z5325,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),Z6414,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3026 121),Z7424,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u68 Z574 68),Z4647,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u32 Z1513 32),Z5527,(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2357,Z6757,Z2357,Z2357⟩,⟨Z3357,(R Z7692 u92 92),Z3357,Z3357⟩⟩,⟨⟨Z915,(R Z4801 u78 78),Z915,Z915⟩,⟨(R u65 Z1689 65),Z5747,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2668,Z6910,Z2668,Z2668⟩,Z3637⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3988 u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1155,Z5186,Z1155,Z1155⟩,⟨Z1972,Z6114,Z1972,Z1972⟩,⟨(R u64 Z2876 64),Z7192,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u68 Z365 68),Z4326,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R (R Z1340 u92 92) u122 122),Z5412,(R (R Z1340 u92 92) u122 122),(R (R Z1340 u92 92) u122 122)⟩,⟨(R u106 Z2177 106),(R Z6506 u92 92),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3086,Z7455,Z3086,Z3086⟩⟩,⟨⟨(R u13 Z655 13),Z4699,(R u13 Z655 13),(R u13 Z655 13)⟩,⟨(R u32 Z1554 32),Z5561,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u112 (R u111 Z2429 111) 112),Z6793,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3422⟩,⟨⟨(R u4 Z976 4),(R Z4838 u78 78),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1813,Z5813,Z1813,Z1813⟩,⟨Z2715,Z6949,Z2715,Z2715⟩,Z3718⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4033 u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1180,Z5219,Z1180,Z1180⟩,⟨(R u111 Z2012 111),Z6197,(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2911 u128 128),Z7234,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u65 Z422 65),Z4490,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R Z1389 u92 92),Z5450,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u111 Z2220 111),Z6634,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u64 Z3170 64),(R Z7501 u92 92),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨Z671,Z4732,Z671,Z671⟩,⟨Z1571,Z5655,Z1571,Z1571⟩,⟨(R u112 Z2498 112),(R Z6831 u92 92),(R u112 Z2498 112),(R u112 Z2498 112)⟩,Z3528⟩,⟨⟨(R u53 Z1027 53),(R Z4871 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),Z5855,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2742 117),Z6995,(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3830,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1103,(R Z4900 u78 78),Z1103,Z1103⟩,⟨(R u117 Z1914 117),Z5972,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u117 Z2781 117),Z7078,(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨Z264,Z4182,Z264,Z264⟩,⟨(R Z1234 u96 96),Z5307,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2062,Z6334,Z2062,Z2062⟩,⟨(R u57 Z2951 57),Z7399,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z545 u79 79),Z4618,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R Z1498 u77 77),Z5500,(R Z1498 u77 77),(R Z1498 u77 77)⟩,⟨(R u112 (R u106 Z2281 106) 112),(R Z6737 u92 92),(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u64 (R u32 Z3279 32) 64),Z7648,(R u64 (R u32 Z3279 32) 64),(R u64 (R u32 Z3279 32) 64)⟩⟩,⟨⟨Z877,(R Z4780 u78 78),Z877,Z877⟩,⟨(R u32 Z1617 32),Z5704,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨(R Z2611 u122 122),Z6884,(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3585⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3879,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1126,Z5113,Z1126,Z1126⟩,⟨Z1954,Z6046,Z1954,Z1954⟩,⟨(R u53 Z2820 53),Z7135,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z334,Z4258,Z334,Z334⟩,⟨Z1302,Z5339,Z1302,Z1302⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6430,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z3036 121),Z7432,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4678,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1517,Z5531,Z1517,Z1517⟩,⟨(R (R Z2374 u42 42) u48 48),Z6779,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩,⟨Z3375,(R Z7701 u92 92),Z3375,Z3375⟩⟩,⟨⟨Z938,(R Z4811 u78 78),Z938,Z938⟩,⟨Z1712,Z5751,Z1712,Z1712⟩,⟨Z2677,Z6933,Z2677,Z2677⟩,Z3675⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z3996 u78 78),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1161,Z5190,Z1161,Z1161⟩,⟨Z1976,Z6130,Z1976,Z1976⟩,⟨Z2891,Z7196,Z2891,Z2891⟩⟩,⟨⟨(R u68 Z372 68),Z4354,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1349,Z5417,Z1349,Z1349⟩,⟨(R (R u106 Z2186 106) u122 122),Z6534,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R (R Z3102 u92 92) u122 122),Z7462,(R (R Z3102 u92 92) u122 122),(R (R Z3102 u92 92) u122 122)⟩⟩,⟨⟨(R u13 Z659 13),Z4705,(R u13 Z659 13),(R u13 Z659 13)⟩,⟨(R u32 Z1558 32),Z5565,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u112 (R u111 Z2435 111) 112),Z6798,(R u112 (R u111 Z2435 111) 112),(R u112 (R u111 Z2435 111) 112)⟩,Z3462⟩,⟨⟨(R u4 Z984 4),(R Z4845 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1817,Z5826,Z1817,Z1817⟩,⟨(R u53 Z2722 53),Z6967,(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3724⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4038 u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1186,Z5232,Z1186,Z1186⟩,⟨(R u111 Z2018 111),Z6214,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2928 57),(R Z7241 u92 92),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z440,Z4508,Z440,Z440⟩,⟨Z1393,Z5455,Z1393,Z1393⟩,⟨Z2225,Z6654,Z2225,Z2225⟩,⟨(R (R Z3206 u122 122) u128 128),(R Z7512 u92 92),(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u15 (R u13 Z707 13) 15),(R Z4754 u78 78),(R u15 (R u13 Z707 13) 15),(R u15 (R u13 Z707 13) 15)⟩,⟨Z1592,Z5674,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6835 u92 92),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3536⟩,⟨⟨(R u53 Z1043 53),(R Z4875 u78 78),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1859 68),Z5859,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2747 117),Z7003,(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3775⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1110,Z5065,Z1110,Z1110⟩,⟨Z1925,Z5990,Z1925,Z1925⟩,⟨(R u117 Z2785 117),Z7095,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z277,Z4198,Z277,Z277⟩,⟨(R u57 Z1248 57),Z5311,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2068,Z6354,Z2068,Z2068⟩,⟨(R u57 Z3002 57),Z7403,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4629,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u32 Z1502 32),Z5505,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u112 Z2287 112),Z6743,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3331,Z7661,Z3331,Z3331⟩⟩,⟨⟨Z897,(R Z4784 u78 78),Z897,Z897⟩,⟨(R u64 (R u32 Z1621 32) 64),Z5720,(R u64 (R u32 Z1621 32) 64),(R u64 (R u32 Z1621 32) 64)⟩,⟨Z2635,Z6895,Z2635,Z2635⟩,Z3593⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3883,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1134,Z5147,Z1134,Z1134⟩,⟨Z1962,(R Z6059 u92 92),Z1962,Z1962⟩,⟨(R u117 Z2834 117),Z7154,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R u4 Z341 4),Z4282,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1313,Z5370,Z1313,Z1313⟩,⟨(R u121 Z2126 121),Z6462,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3040 121),(R Z7440 u92 92),(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u15 (R u13 Z603 13) 15),Z4686,(R u15 (R u13 Z603 13) 15),(R u15 (R u13 Z603 13) 15)⟩,⟨Z1535,Z5539,Z1535,Z1535⟩,⟨(R u106 Z2379 106),Z6783,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨Z3384,(R Z7716 u92 92),Z3384,Z3384⟩⟩,⟨⟨Z961,(R Z4817 u78 78),Z961,Z961⟩,⟨(R u106 Z1752 106),Z5794,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2699,Z6937,Z2699,Z2699⟩,Z3684⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z4018 u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1169,Z5207,Z1169,Z1169⟩,⟨(R Z2001 u47 47),Z6146,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2898,(R Z7204 u92 92),Z2898,Z2898⟩⟩,⟨⟨(R u68 Z379 68),Z4368,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1366,Z5423,Z1366,Z1366⟩,⟨Z2191,Z6570,Z2191,Z2191⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7470,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z663,Z4717,Z663,Z663⟩,⟨(R u32 Z1562 32),Z5580,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 (R u111 Z2482 111) 112),Z6810,(R u112 (R u111 Z2482 111) 112),(R u112 (R u111 Z2482 111) 112)⟩,Z3489⟩,⟨⟨(R u4 Z990 4),(R Z4851 u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1828 4),Z5830,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),Z6976,(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3729⟩⟩,⟨⟨⟨(R u65 Z202 65),(R Z4044 u78 78),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1205,Z5254,Z1205,Z1205⟩,⟨(R u111 Z2023 111),Z6298,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u121 Z2937 121),Z7248,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z466 u42 42),Z4538,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u32 Z1401 32),Z5462,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2242,Z6682,Z2242,Z2242⟩,⟨(R Z3237 u47 47),(R Z7579 u92 92),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u15 (R u13 Z716 13) 15),(R Z4765 u78 78),(R u15 (R u13 Z716 13) 15),(R u15 (R u13 Z716 13) 15)⟩,⟨(R Z1601 u96 96),Z5678,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2560,Z6848,Z2560,Z2560⟩,Z3542⟩,⟨⟨(R u117 Z1064 117),(R Z4882 u78 78),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),Z5864,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2751 117),Z7038,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3866,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1117,Z5086,Z1117,Z1117⟩,⟨Z1937,Z6006,Z1937,Z1937⟩,⟨(R u117 Z2789 117),Z7112,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u15 Z301 15),Z4230,(R u15 Z301 15),(R u15 Z301 15)⟩,⟨(R u121 Z1270 121),Z5318,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2073 112),Z6378,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u57 Z3012 57),Z7414,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u4 Z561 4),Z4642,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1509,Z5521,Z1509,Z1509⟩,⟨(R u111 Z2323 111),Z6752,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3351,Z7674,Z3351,Z3351⟩⟩,⟨⟨Z908,(R Z4796 u78 78),Z908,Z908⟩,⟨(R u64 (R u32 Z1625 32) 64),Z5728,(R u64 (R u32 Z1625 32) 64),(R u64 (R u32 Z1625 32) 64)⟩,⟨Z2661,(R Z6906 u92 92),Z2661,Z2661⟩,Z3615⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3980 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1150,Z5168,Z1150,Z1150⟩,⟨Z1968,Z6078,Z1968,Z1968⟩,⟨(R u117 Z2845 117),Z7168,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z351 4),Z4302,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1336 u92 92) u122 122),Z5396,(R (R Z1336 u92 92) u122 122),(R (R Z1336 u92 92) u122 122)⟩,⟨(R u106 Z2167 106),Z6486,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u64 Z3070 64),Z7449,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 (R u13 Z614 13) 15),Z4694,(R u15 (R u13 Z614 13) 15),(R u15 (R u13 Z614 13) 15)⟩,⟨(R (R Z1549 u78 78) u96 96),Z5555,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z6787,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩,⟨Z3415,Z7764,Z3415,Z3415⟩⟩,⟨⟨Z968,(R Z4822 u78 78),Z968,Z968⟩,⟨Z1776,Z5808,Z1776,Z1776⟩,⟨Z2709,Z6941,Z2709,Z2709⟩,Z3691⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4029 u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1176,Z5213,Z1176,Z1176⟩,⟨Z2007,Z6174,Z2007,Z2007⟩,⟨(R Z2907 u128 128),Z7228,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u13 (R u1 Z392 1) 13),Z4412,(R u13 (R u1 Z392 1) 13),(R u13 (R u1 Z392 1) 13)⟩,⟨Z1384,Z5429,Z1384,Z1384⟩,⟨(R Z2214 u47 47),Z6606,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7479,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z667,Z4724,Z667,Z667⟩,⟨(R u15 Z1567 15),Z5584,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u112 (R u111 Z2489 111) 112),Z6823,(R u112 (R u111 Z2489 111) 112),(R u112 (R u111 Z2489 111) 112)⟩,Z3500⟩,⟨⟨(R u68 Z1008 68),(R Z4856 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1836 4),Z5834,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u117 Z2738 117),(R Z6986 u92 92),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3737⟩⟩,⟨⟨⟨(R u65 Z214 65),Z4126,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1215,Z5282,Z1215,Z1215⟩,⟨Z2034,Z6310,Z2034,Z2034⟩,⟨(R u121 Z2941 121),Z7259,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z493,Z4548,Z493,Z493⟩,⟨(R u13 Z1450 13),Z5479,(R u13 Z1450 13),(R u13 Z1450 13)⟩,⟨(R Z2266 u42 42),Z6716,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u64 Z3265 64),(R Z7586 u92 92),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z758,(R Z4769 u78 78),Z758,Z758⟩,⟨(R Z1605 u79 79),Z5685,(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2582,Z6863,Z2582,Z2582⟩,Z3566⟩,⟨⟨Z1070,(R Z4892 u78 78),Z1070,Z1070⟩,⟨(R u53 Z1885 53),Z5868,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2757 53),Z7049,(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3808,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1098,(R Z4897 u78 78),Z1098,Z1098⟩,⟨(R u117 Z1909 117),Z5954,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),Z7073,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z250,Z4170,Z250,Z250⟩,⟨(R Z1230 u96 96),Z5291,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R Z2056 u48 48),Z6322,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u57 Z2947 57),Z7279,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z541 u79 79),Z4608,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1495,Z5487,Z1495,Z1495⟩,⟨(R u112 Z2274 112),Z6727,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u64 (R u32 Z3273 32) 64),(R Z7634 u92 92),(R u64 (R u32 Z3273 32) 64),(R u64 (R u32 Z3273 32) 64)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4776 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u64 (R u32 Z1613 32) 64),Z5698,(R u64 (R u32 Z1613 32) 64),(R u64 (R u32 Z1613 32) 64)⟩,⟨(R Z2608 u122 122),Z6874,(R Z2608 u122 122),(R Z2608 u122 122)⟩,Z3577⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3876,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1123,Z5101,Z1123,Z1123⟩,⟨Z1948,Z6030,Z1948,Z1948⟩,⟨(R u53 Z2817 53),(R Z7124 u92 92),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z330,Z4250,Z330,Z330⟩,⟨Z1288,Z5326,Z1288,Z1288⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6418,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z3027 121),Z7425,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R u68 Z577 68),Z4648,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u32 Z1514 32),Z5528,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2358,Z6758,Z2358,Z2358⟩,⟨Z3359,(R Z7693 u92 92),Z3359,Z3359⟩⟩,⟨⟨Z917,(R Z4805 u78 78),Z917,Z917⟩,⟨(R u65 Z1692 65),Z5748,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2670,Z6911,Z2670,Z2670⟩,Z3647⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3990 u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1157,Z5187,Z1157,Z1157⟩,⟨Z1973,Z6118,Z1973,Z1973⟩,⟨(R u64 Z2877 64),Z7193,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u68 Z366 68),Z4328,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1341,Z5414,Z1341,Z1341⟩,⟨(R u106 Z2180 106),(R Z6510 u92 92),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R (R Z3099 u122 122) u128 128),Z7456,(R (R Z3099 u122 122) u128 128),(R (R Z3099 u122 122) u128 128)⟩⟩,⟨⟨(R u13 Z656 13),Z4701,(R u13 Z656 13),(R u13 Z656 13)⟩,⟨(R u32 Z1555 32),Z5562,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 (R u111 Z2430 111) 112),Z6794,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3427⟩,⟨⟨(R u4 Z978 4),(R Z4840 u78 78),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1814,Z5814,Z1814,Z1814⟩,⟨Z2716,Z6953,Z2716,Z2716⟩,Z3719⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4034 u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1181,Z5220,Z1181,Z1181⟩,⟨Z2013,Z6202,Z2013,Z2013⟩,⟨(R u57 Z2918 57),Z7236,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z427 65),Z4498,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R Z1390 u92 92),Z5451,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u111 Z2221 111),Z6638,(R u111 Z2221 111),(R u111 Z2221 111)⟩,⟨(R u64 Z3174 64),Z7502,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨Z672,(R Z4751 u78 78),Z672,Z672⟩,⟨(R u15 Z1572 15),Z5659,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R u112 Z2506 112) u128 128),(R Z6832 u92 92),(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩,Z3530⟩,⟨⟨(R u53 Z1032 53),(R Z4872 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),Z5856,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2743 117),Z6997,(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1104,(R Z4901 u78 78),Z1104,Z1104⟩,⟨(R u117 Z1917 117),Z5978,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u117 Z2782 117),Z7080,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z270,Z4186,Z270,Z270⟩,⟨Z1235,Z5308,Z1235,Z1235⟩,⟨(R u112 Z2064 112),Z6336,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u57 Z2953 57),(R Z7400 u92 92),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z546,Z4620,Z546,Z546⟩,⟨(R Z1499 u77 77),Z5501,(R Z1499 u77 77),(R Z1499 u77 77)⟩,⟨(R u106 Z2282 106),Z6738,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u64 (R u32 Z3282 32) 64),Z7650,(R u64 (R u32 Z3282 32) 64),(R u64 (R u32 Z3282 32) 64)⟩⟩,⟨⟨Z882,(R Z4781 u78 78),Z882,Z882⟩,⟨(R u32 Z1618 32),Z5705,(R u32 Z1618 32),(R u32 Z1618 32)⟩,⟨Z2613,Z6886,Z2613,Z2613⟩,Z3586⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3880,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1127,Z5114,Z1127,Z1127⟩,⟨Z1957,Z6050,Z1957,Z1957⟩,⟨(R u53 Z2821 53),Z7137,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u4 Z335 4),Z4266,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1305,Z5354,Z1305,Z1305⟩,⟨(R u121 Z2121 121),Z6442,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z3037 121),(R Z7434 u92 92),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4681,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1518,Z5534,Z1518,Z1518⟩,⟨(R u112 (R u106 Z2375 106) 112),Z6780,(R u112 (R u106 Z2375 106) 112),(R u112 (R u106 Z2375 106) 112)⟩,⟨Z3376,(R Z7703 u92 92),Z3376,Z3376⟩⟩,⟨⟨Z940,(R Z4812 u78 78),Z940,Z940⟩,⟨(R Z1734 u42 42),Z5752,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2680,Z6934,Z2680,Z2680⟩,Z3677⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4002 u78 78),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1163,Z5191,Z1163,Z1163⟩,⟨Z1977,Z6134,Z1977,Z1977⟩,⟨Z2892,Z7197,Z2892,Z2892⟩⟩,⟨⟨(R u68 Z373 68),Z4358,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1358,Z5419,Z1358,Z1358⟩,⟨(R (R u106 Z2187 106) u122 122),Z6538,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R (R Z3103 u92 92) u128 128),Z7464,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨(R u13 Z660 13),Z4706,(R u13 Z660 13),(R u13 Z660 13)⟩,⟨(R u32 (R u15 Z1559 15) 32),Z5576,(R u32 (R u15 Z1559 15) 32),(R u32 (R u15 Z1559 15) 32)⟩,⟨(R u111 Z2441 111),Z6802,(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3463⟩,⟨⟨(R u4 Z986 4),(R Z4846 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1818,Z5827,Z1818,Z1818⟩,⟨(R u53 Z2723 53),(R Z6971 u92 92),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3725⟩⟩,⟨⟨⟨Z175,(R Z4039 u78 78),Z175,Z175⟩,⟨(R u32 Z1191 32),Z5233,(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨(R u111 Z2020 111),Z6218,(R u111 Z2020 111),(R u111 Z2020 111)⟩,⟨(R u57 Z2929 57),(R Z7242 u92 92),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z461,Z4510,Z461,Z461⟩,⟨(R u32 Z1395 32),Z5456,(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u111 Z2228 111),Z6658,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨(R (R Z3207 u122 122) u128 128),(R Z7515 u92 92),(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩,⟨⟨(R u15 (R u13 Z708 13) 15),(R Z4756 u78 78),(R u15 (R u13 Z708 13) 15),(R u15 (R u13 Z708 13) 15)⟩,⟨Z1594,Z5675,Z1594,Z1594⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6842,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3538⟩,⟨⟨(R u117 Z1053 117),(R Z4879 u78 78),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1860 68),Z5860,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2748 117),Z7004,(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3854,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1113,Z5072,Z1113,Z1113⟩,⟨Z1929,Z5994,Z1929,Z1929⟩,⟨(R u117 Z2786 117),(R Z7096 u92 92),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z279 u78 78),Z4206,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u57 Z1250 57),Z5312,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u112 Z2070 112),(R Z6358 u92 92),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u57 Z3003 57),Z7407,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4632,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u32 Z1503 32),Z5506,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2295,Z6744,Z2295,Z2295⟩,⟨Z3337,Z7663,Z3337,Z3337⟩⟩,⟨⟨Z899,(R Z4785 u78 78),Z899,Z899⟩,⟨(R u64 (R u32 Z1622 32) 64),Z5721,(R u64 (R u32 Z1622 32) 64),(R u64 (R u32 Z1622 32) 64)⟩,⟨Z2639,Z6897,Z2639,Z2639⟩,Z3594⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3884,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1135,Z5162,Z1135,Z1135⟩,⟨Z1963,Z6070,Z1963,Z1963⟩,⟨(R u117 Z2835 117),Z7159,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨(R u4 Z345 4),Z4290,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1320,Z5382,Z1320,Z1320⟩,⟨(R u121 Z2128 121),Z6466,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z3041 121),Z7444,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u13 Z609 13),Z4690,(R u13 Z609 13),(R u13 Z609 13)⟩,⟨Z1544,Z5540,Z1544,Z1544⟩,⟨(R u106 Z2380 106),Z6784,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3385,Z7733,Z3385,Z3385⟩⟩,⟨⟨Z964,(R Z4818 u78 78),Z964,Z964⟩,⟨(R u106 Z1755 106),Z5795,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2703,Z6938,Z2703,Z2703⟩,Z3686⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4020 u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1172,Z5208,Z1172,Z1172⟩,⟨(R Z2002 u47 47),Z6150,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2901,Z7218,Z2901,Z2901⟩⟩,⟨⟨Z384,Z4386,Z384,Z384⟩,⟨Z1367,Z5425,Z1367,Z1367⟩,⟨Z2198,Z6582,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7474,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z664,Z4718,Z664,Z664⟩,⟨(R u32 (R u15 Z1563 15) 32),Z5581,(R u32 (R u15 Z1563 15) 32),(R u32 (R u15 Z1563 15) 32)⟩,⟨(R u112 (R u111 Z2484 111) 112),Z6814,(R u112 (R u111 Z2484 111) 112),(R u112 (R u111 Z2484 111) 112)⟩,Z3493⟩,⟨⟨(R u68 Z999 68),(R Z4853 u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1831 4),Z5831,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2735 53),Z6978,(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3732⟩⟩,⟨⟨⟨(R u65 Z207 65),(R Z4046 u78 78),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1209,Z5265,Z1209,Z1209⟩,⟨Z2026,Z6302,Z2026,Z2026⟩,⟨(R u121 Z2938 121),Z7251,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4540,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u32 Z1407 32),Z5473,(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨(R (R Z2263 u42 42) u48 48),Z6694,(R (R Z2263 u42 42) u48 48),(R (R Z2263 u42 42) u48 48)⟩,⟨(R u111 Z3256 111),(R Z7580 u92 92),(R u111 Z3256 111),(R u111 Z3256 111)⟩⟩,⟨⟨(R u15 (R u13 Z717 13) 15),(R Z4766 u78 78),(R u15 (R u13 Z717 13) 15),(R u15 (R u13 Z717 13) 15)⟩,⟨(R (R Z1602 u79 79) u96 96),Z5679,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨Z2576,Z6851,Z2576,Z2576⟩,Z3543⟩,⟨⟨(R u117 Z1065 117),(R Z4889 u78 78),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,Z5865,Z1871,Z1871⟩,⟨(R u117 Z2752 117),Z7040,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3868,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1118,Z5087,Z1118,Z1118⟩,⟨Z1939,Z6010,Z1939,Z1939⟩,⟨Z2806,Z7114,Z2806,Z2806⟩⟩,⟨⟨Z304,Z4234,Z304,Z304⟩,⟨(R u121 Z1274 121),Z5319,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u112 Z2076 112),Z6394,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u57 Z3013 57),Z7415,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u4 Z563 4),Z4643,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1510,Z5523,Z1510,Z1510⟩,⟨(R Z2346 u77 77),(R Z6753 u92 92),(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3352,Z7683,Z3352,Z3352⟩⟩,⟨⟨Z911,(R Z4797 u78 78),Z911,Z911⟩,⟨(R u64 (R u32 Z1626 32) 64),Z5729,(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2665,Z6907,Z2665,Z2665⟩,Z3619⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3982 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1151,Z5169,Z1151,Z1151⟩,⟨Z1969,Z6082,Z1969,Z1969⟩,⟨(R u117 Z2847 117),Z7189,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z352 4),Z4306,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R (R Z1337 u92 92) u122 122),Z5405,(R (R Z1337 u92 92) u122 122),(R (R Z1337 u92 92) u122 122)⟩,⟨(R u106 Z2171 106),(R Z6494 u92 92),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u64 Z3071 64),Z7451,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 (R u13 Z615 13) 15),Z4696,(R u15 (R u13 Z615 13) 15),(R u15 (R u13 Z615 13) 15)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5556,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u112 Z2388 112),Z6788,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3417,Z7789,Z3417,Z3417⟩⟩,⟨⟨Z969,(R Z4823 u78 78),Z969,Z969⟩,⟨Z1782,Z5809,Z1782,Z1782⟩,⟨Z2710,Z6942,Z2710,Z2710⟩,Z3692⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4030 u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1177,Z5214,Z1177,Z1177⟩,⟨(R u111 Z2008 111),Z6182,(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨Z2908,Z7229,Z2908,Z2908⟩⟩,⟨⟨(R u13 (R u1 Z398 1) 13),Z4414,(R u13 (R u1 Z398 1) 13),(R u13 (R u1 Z398 1) 13)⟩,⟨Z1385,Z5430,Z1385,Z1385⟩,⟨(R Z2215 u47 47),Z6610,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7484,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z668,Z4726,Z668,Z668⟩,⟨Z1568,Z5585,Z1568,Z1568⟩,⟨(R u112 Z2491 112),Z6824,(R u112 Z2491 112),(R u112 Z2491 112)⟩,Z3503⟩,⟨⟨(R u68 Z1012 68),(R Z4857 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1837 4),Z5835,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u117 Z2739 117),(R Z6988 u92 92),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3738⟩⟩,⟨⟨⟨(R Z225 u77 77),Z4130,(R Z225 u77 77),(R Z225 u77 77)⟩,⟨Z1218,Z5283,Z1218,Z1218⟩,⟨(R Z2051 u48 48),Z6312,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u121 Z2942 121),Z7260,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z512 15),Z4550,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1469,Z5483,Z1469,Z1469⟩,⟨(R Z2267 u48 48),Z6719,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u64 Z3266 64),Z7597,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),(R Z4770 u78 78),(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u32 Z1607 32),Z5686,(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2585,Z6865,Z2585,Z2585⟩,Z3568⟩,⟨⟨Z1076,(R Z4893 u78 78),Z1076,Z1076⟩,⟨(R u117 Z1900 117),Z5869,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2758 53),Z7068,(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3792⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25559 ok25559)
