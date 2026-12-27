import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s38959 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 9445872513900345000124) (lf 8560117990604973473806) (lf 155653)) (node (lf 104464276209814) (lf 94566926254124) (lf 104464276209814) (lf 104464276209814)) (node (lf 138551150198956) (lf 7600842271570151194654) (lf 138551150198956) (lf 138551150198956)) (node (lf 6510207007) (lf 1022431474018287628) (lf 6510207007) (lf 6510207007))) (node (node (lf 1646727) (lf 3178789) (lf 1153018271965249562) (lf 1646727)) (node (lf 7046766631) (lf 117656670355520) (lf 7046766631) (lf 7046766631)) (node (lf 127007486173379) (lf 1144008871808335916) (lf 127007486173379) (lf 127007486173379)) (node (lf 66527500738633) (lf 1130506870898262042) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 3288473613) (lf 3244369) (lf 3288473613) (lf 3288473613)) (node (lf 26941189316623) (lf 139646433230853) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 1135032458745249844) (lf 121509793800333) (lf 121509793800333)) (node (lf 1958119) (lf 1044959920468590648) (lf 1958119) (lf 1958119))) (node (node (lf 14563877013) (lf 8926003207) (lf 14563877013) (lf 14563877013)) (node (lf 12819161239) (lf 126450682724380) (lf 12819161239) (lf 12819161239)) (node (lf 1098999269854691524) (lf 9298276018015710412876) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 7852564533) (lf 6051171644292049518604) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1138823) (lf 3195139) (lf 8117261028144852451348) (lf 1138823)) (node (lf 10625612833327407104016) (lf 95666437881902) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 12819325103) (lf 963857187447767070) (lf 12819325103) (lf 12819325103)) (node (lf 794713) (lf 1022425976594284558) (lf 794713) (lf 794713))) (node (node (lf 5033287691) (lf 3359023) (lf 1153025969217847332) (lf 5033287691)) (node (lf 15637815465) (lf 139646903238720) (lf 15637815465) (lf 15637815465)) (node (lf 5973352521) (lf 9372062976718496792620) (lf 5973352521) (lf 5973352521)) (node (lf 16712016041) (lf 1022420480512458788) (lf 16712016041) (lf 16712016041))) (node (node (lf 3422740499) (lf 3318163) (lf 3422740499) (lf 3422740499)) (node (lf 7010555477762724118670) (lf 1135033558995271782) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300615) (lf 1026922976333479994) (lf 114912858300615) (lf 114912858300615)) (node (lf 17248919785) (lf 990895278759051324) (lf 17248919785) (lf 17248919785))) (node (node (lf 837756402512576650) (lf 9060220956) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511308769138242289688) (lf 117653516058652) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 1108004270019068102) (lf 1026938369496268886) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 16712130775) (lf 8117261023746805940236) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1155205) (lf 3244301) (lf 1153022669609173012) (lf 1155205)) (node (lf 29140078370853) (lf 113258757996596) (lf 29140078370853) (lf 29140078370853)) (node (lf 4362575929) (lf 963857187716382750) (lf 4362575929) (lf 4362575929)) (node (lf 57731139018789) (lf 1022424877485293588) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017453136398098436) (lf 3326265) (lf 1153025970023153712) (lf 81000834017453136398098436)) (node (lf 6862972516324592599178) (lf 1135020364855738446) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6107537483) (lf 1116988373153349678) (lf 6107537483) (lf 6107537483)) (node (lf 2056431) (lf 1022421580158320678) (lf 2056431) (lf 2056431))) (node (node (lf 10182836929063844724740) (lf 3506539) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 11879686313) (lf 86867861291036) (lf 11879686313) (lf 11879686313)) (node (lf 101553310987325458780586000) (lf 1144027563506122816) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 958547) (lf 1022425980218163268) (lf 958547) (lf 958547))) (node (node (lf 6241361941) (lf 138547391594524) (lf 6241361941) (lf 6241361941)) (node (lf 103916399648923) (lf 113255738097692) (lf 103916399648923) (lf 103916399648923)) (node (lf 136903762043033) (lf 1117018059967332442) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 8117396131735627300876) (lf 136905775456473) (lf 136905775456473)))) (node (node (node (lf 335879) (lf 3162391) (lf 1153011674626949142) (lf 335879)) (node (lf 56628003266595) (lf 918836587491065914) (lf 56628003266595) (lf 56628003266595)) (node (lf 11953940559313576148996) (lf 9371981904228622581790) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 108203214782563847118798918) (lf 1022420479572934678) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 96217938927759) (lf 3178821) (lf 8117423179721670639676) (lf 96217938927759)) (node (lf 103915728511141) (lf 8926265434) (lf 103915728511141) (lf 103915728511141)) (node (lf 51132727140365) (lf 139646432968756) (lf 51132727140365) (lf 51132727140365)) (node (lf 1941733) (lf 1022438073504071728) (lf 1941733) (lf 1941733))) (node (node (lf 7895918115861830975622) (lf 3375485) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 93091568025198314593337380) (lf 95661001654300) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430134419) (lf 1117019159478976576) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 1130522267685158992) (lf 2023651) (lf 2023651))) (node (node (lf 4228112399) (lf 86867861291015) (lf 4228112399) (lf 4228112399)) (node (lf 33539064438813) (lf 136347495694364) (lf 33539064438813) (lf 33539064438813)) (node (lf 68725987057741) (lf 9372081021903331885156) (lf 68725987057741) (lf 68725987057741)) (node (lf 1007707) (lf 6936642382528994508814) (lf 1007707) (lf 1007707))))) (node (node (node (node (lf 286727) (lf 14093884496544902529086) (lf 1153025967741452302) (lf 286727)) (node (lf 4362330141) (lf 1135001673023848492) (lf 4362330141) (lf 4362330141)) (node (lf 1564735) (lf 9371729702649489375262) (lf 1564735) (lf 1564735)) (node (lf 6107619359) (lf 140752723214348) (lf 6107619359) (lf 6107619359))) (node (node (lf 1646725) (lf 3326245) (lf 1153040262198132762) (lf 1646725)) (node (lf 3825606697) (lf 6442975239) (lf 3825606697) (lf 3825606697)) (node (lf 8486430125394151096454) (lf 963864884297777196) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282196222757367775272) (lf 1022431474957811738) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 5436219409) (lf 3178841) (lf 5436219409) (lf 5436219409)) (node (lf 91277957943850287122169870) (lf 1035953267547095140) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 1144052852273938484) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 17114718439) (lf 1022421581634715708) (lf 17114718439) (lf 17114718439))) (node (node (lf 50029859676187) (lf 86870344319004) (lf 50029859676187) (lf 50029859676187)) (node (lf 1107989974287270054) (lf 102258876825628) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1098999269451923604) (lf 9298122896727891165262) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 16980549861) (lf 6051198665889813790732) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1204363) (lf 3416479) (lf 6936714443421567451156) (lf 1204363)) (node (lf 10625756967207314849808) (lf 1116988374025961518) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 140200551866543) (lf 1035914782559436830) (lf 140200551866543) (lf 140200551866543)) (node (lf 6510288977) (lf 1044959917650018318) (lf 6510288977) (lf 6510288977))) (node (node (lf 13624254603) (lf 3244337) (lf 8560081975002093977638) (lf 13624254603)) (node (lf 3154485291) (lf 112159112298572) (lf 3154485291) (lf 3154485291)) (node (lf 14027399367) (lf 837765192497971246) (lf 14027399367) (lf 14027399367)) (node (lf 892971) (lf 1022425978070679588) (lf 892971) (lf 892971))) (node (node (lf 12013707411) (lf 3424613) (lf 12013707411) (lf 12013707411)) (node (lf 8781505959783715618958) (lf 1144050653720461432) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 131405666967695) (lf 1135009369001033786) (lf 131405666967695) (lf 131405666967695)) (node (lf 17248886993) (lf 1044959920737026108) (lf 17248886993) (lf 17248886993))) (node (node (lf 102264984453258) (lf 9060433948) (lf 102264984453258) (lf 102264984453258)) (node (lf 136351858360472) (lf 126450682822684) (lf 136351858360472) (lf 136351858360472)) (node (lf 1108004270018969750) (lf 1035945568885276758) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 2089207) (lf 6936714439023520940044) (lf 2089207) (lf 2089207)))) (node (node (node (lf 1105927) (lf 3162383) (lf 7231979442191768993812) (lf 1105927)) (node (lf 88255274378863047984037892) (lf 125353251864628) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 86867861782558) (lf 1597507) (lf 1597507)) (node (lf 107598678076771388835266596) (lf 1022435872601735188) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 774698310208405636) (lf 3473723) (lf 1153030368069730352) (lf 774698310208405636)) (node (lf 33538393350157) (lf 117656804606038) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 9371972905825460846638) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 1022435873809694758) (lf 1859755) (lf 1859755))) (node (node (lf 83572884127876) (lf 3391859) (lf 83572884127876) (lf 83572884127876)) (node (lf 3557187603) (lf 1144001175226662940) (lf 3557187603) (lf 3557187603)) (node (lf 14027448525) (lf 6443188288) (lf 14027448525) (lf 14027448525)) (node (lf 974931) (lf 1022438074846249028) (lf 974931) (lf 974931))) (node (node (lf 33537050976269) (lf 774706006252159006) (lf 33537050976269) (lf 33537050976269)) (node (lf 9224227824150620029082) (lf 1144027563506122780) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 6241869851) (lf 1144052852273938522) (lf 6241869851) (lf 6241869851)) (node (lf 136905641238713) (lf 8117414146134136815628) (lf 136905641238713) (lf 136905641238713)))) (node (node (node (lf 598021) (lf 3293463) (lf 1153018271696814102) (lf 598021)) (node (lf 10847144907794660253702) (lf 102263641866298) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 15369609413) (lf 94562295382060) (lf 15369609413) (lf 15369609413)) (node (lf 135805189808295) (lf 1130517865746268182) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 113811198828687) (lf 3293509) (lf 1153030368875036732) (lf 113811198828687)) (node (lf 130304007577741) (lf 139647037456474) (lf 130304007577741) (lf 130304007577741)) (node (lf 100344827939107644646129676) (lf 1144027563506122804) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16980484325) (lf 140752723509296) (lf 16980484325) (lf 16980484325))) (node (node (lf 3825410071) (lf 3473789) (lf 3825410071) (lf 3825410071)) (node (lf 12819308723) (lf 95663954444316) (lf 12819308723) (lf 12819308723)) (node (lf 14832787653) (lf 927853679867445324) (lf 14832787653) (lf 14832787653)) (node (lf 2056403) (lf 140752723771472) (lf 2056403) (lf 2056403))) (node (node (lf 2080595991) (lf 1116979577932939294) (lf 2080595991) (lf 2080595991)) (node (lf 35738221977629) (lf 1117018059967332380) (lf 35738221977629) (lf 35738221977629)) (node (lf 105181121531399715726917660) (lf 1022398488668962828) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 2056379) (lf 6936651389728249266190) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 548875) (lf 1153061709118554302) (lf 1153042460416114702) (lf 548875)) (node (lf 6510092319) (lf 837765197128482862) (lf 6510092319) (lf 6510092319)) (node (lf 35738356146207) (lf 1134993975837884446) (lf 35738356146207) (lf 35738356146207)) (node (lf 8523538511) (lf 1022401787338113038) (lf 8523538511) (lf 8523538511))) (node (node (lf 1384601) (lf 3260711) (lf 6789194542823244169252) (lf 1384601)) (node (lf 11342766245) (lf 126452763508800) (lf 11342766245) (lf 11342766245)) (node (lf 1646665) (lf 1144008871808548908) (lf 1646665) (lf 1646665)) (node (lf 15638257865) (lf 1022438072027676698) (lf 15638257865) (lf 15638257865))) (node (node (lf 11879456909) (lf 3342681) (lf 11879456909) (lf 11879456909)) (node (lf 105015240155303) (lf 1135032459349426276) (lf 105015240155303) (lf 105015240155303)) (node (lf 1695823) (lf 1035930175722225722) (lf 1695823) (lf 1695823)) (node (lf 17114718383) (lf 891816086956720188) (lf 17114718383) (lf 17114718383))) (node (node (lf 50031738740763) (lf 95666571690012) (lf 50031738740763) (lf 50031738740763)) (node (lf 1107989973884518550) (lf 102261024309276) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 5973401623) (lf 1144027563506221134) (lf 5973401623) (lf 5973401623)) (node (lf 8523817079) (lf 7010429357724455305228) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1597587) (lf 3178761) (lf 6936768486617095995412) (lf 1597587)) (node (lf 2886000675) (lf 1144009971790233646) (lf 2886000675) (lf 2886000675)) (node (lf 17114325151) (lf 918821191845249054) (lf 17114325151) (lf 17114325151)) (node (lf 811075) (lf 1022401787740766228) (lf 811075) (lf 811075))) (node (node (lf 11476885643) (lf 3424565) (lf 1153024869840420902) (lf 11476885643)) (node (lf 11611234467) (lf 1135019265209892940) (lf 11611234467) (lf 11611234467)) (node (lf 14564270277) (lf 1135002771931004974) (lf 14564270277) (lf 14564270277)) (node (lf 614443) (lf 1044959919126413348) (lf 614443) (lf 614443))) (node (node (lf 14161207443) (lf 3457383) (lf 14161207443) (lf 14161207443)) (node (lf 91880723694654925561987088) (lf 1144052852877934716) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 936862535504150670) (lf 9371972912422530613306) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1153052362330144976) (lf 140754334220348) (lf 1153052362330144976) (lf 1153052362330144976))) (node (node (lf 6241361947) (lf 125353251864604) (lf 6241361947) (lf 6241361947)) (node (lf 94905178124558541550665770) (lf 112156226453532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 12691792317210438467608) (lf 9371972927815693402198) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 2039929) (lf 6936768482219049484300) (lf 2039929) (lf 2039929)))) (node (node (node (lf 581639) (lf 3293455) (lf 1153029266679037972) (lf 581639)) (node (lf 125905692598437) (lf 136348368306228) (lf 125905692598437) (lf 125905692598437)) (node (lf 13624713411) (lf 1026907583170740254) (lf 13624713411) (lf 13624713411)) (node (lf 9003074085041039229124) (lf 140752723279892) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 918828891648401540) (lf 3244349) (lf 1153049059767681072) (lf 918828891648401540)) (node (lf 90673421238059478307651620) (lf 1026938371845161046) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 927853687049044106) (lf 102258876825652) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 9224444023323630321834) (lf 140754334040102) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 10256777027746147745798) (lf 3252619) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1466531) (lf 918828887084204060) (lf 1466531) (lf 1466531)) (node (lf 14027432081) (lf 126450683084864) (lf 14027432081) (lf 14027432081)) (node (lf 679987) (lf 1022431477910601798) (lf 679987) (lf 679987))) (node (node (lf 1302559) (lf 86870478815262) (lf 1302559) (lf 1302559)) (node (lf 1548349) (lf 1135024762163740700) (lf 1548349) (lf 1548349)) (node (lf 104576584816600607743361050) (lf 1117019159478976608) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 136904835801273) (lf 8560145011103226118156) (lf 136904835801273) (lf 136904835801273)))) (node (node (node (lf 335897) (lf 3244315) (lf 1153024868766679062) (lf 335897)) (node (lf 11745419427) (lf 1035930177937129530) (lf 11745419427) (lf 11745419427)) (node (lf 56630687948871) (lf 837764092986343468) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 140752723296278) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7600842271574581174406) (lf 3227975) (lf 1153042463503122492) (lf 7600842271574581174406)) (node (lf 6936768500368374268044) (lf 125353386082400) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 121509793849541) (lf 6443188276) (lf 121509793849541) (lf 121509793849541)) (node (lf 16980484269) (lf 1022420481854636088) (lf 16980484269) (lf 16980484269))) (node (node (lf 5972893717) (lf 3383707) (lf 5972893717) (lf 5972893717)) (node (lf 12819308695) (lf 1144009971319816220) (lf 12819308695) (lf 12819308695)) (node (lf 16443482329) (lf 1135019264605634636) (lf 16443482329) (lf 16443482329)) (node (lf 1728691) (lf 140752723837016) (lf 1728691) (lf 1728691))) (node (node (lf 2080563215) (lf 94566925893676) (lf 2080563215) (lf 2080563215)) (node (lf 68723839311901) (lf 1135033558256893980) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510305367) (lf 1022408384273760268) (lf 6510305367) (lf 6510305367)) (node (lf 14020088513050675216444) (lf 6936669404126758780942) (lf 14020088513050675216444) (lf 14020088513050675216444))))) (node (node (node (node (lf 1138821) (lf 17249067257) (lf 1153003977911222292) (lf 1138821)) (node (lf 6509797393) (lf 927837189676056622) (lf 6509797393) (lf 6509797393)) (node (lf 69823216705583) (lf 7896044219945569435678) (lf 69823216705583) (lf 69823216705583)) (node (lf 12913288357932064948254) (lf 1022418280012775438) (lf 12913288357932064948254) (lf 12913288357932064948254))) (node (node (lf 1138699) (lf 3375405) (lf 8560081973902582349860) (lf 1138699)) (node (lf 11879653541) (lf 136347495432199) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 1144008871808598060) (lf 7047028807) (lf 7047028807)) (node (lf 15638241449) (lf 1022408385884373028) (lf 15638241449) (lf 15638241449))) (node (node (lf 1543675923) (lf 3490139) (lf 1543675923) (lf 1543675923)) (node (lf 96218744414351) (lf 1144039658134208519) (lf 96218744414351) (lf 96218744414351)) (node (lf 7449747535) (lf 9371873833230728282170) (lf 7449747535) (lf 7449747535)) (node (lf 16040927409) (lf 1022431477239513148) (lf 16040927409) (lf 16040927409))) (node (node (lf 85232590957989897477251090) (lf 102263507337244) (lf 85232590957989897477251090) (lf 85232590957989897477251090)) (node (lf 66524279119913) (lf 1135009369000722460) (lf 66524279119913) (lf 66524279119913)) (node (lf 119311441649815) (lf 9371972923417646891086) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800663) (lf 6789077436038792790028) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 106501) (lf 3293449) (lf 7010591491709087449108) (lf 106501)) (node (lf 12013838499) (lf 8926003252) (lf 12013838499) (lf 12013838499)) (node (lf 35738356228145) (lf 927828391100006430) (lf 35738356228145) (lf 35738356228145)) (node (lf 1859779) (lf 1022418280415428628) (lf 1859779) (lf 1859779))) (node (node (lf 42334217805837) (lf 3211577) (lf 1153022671488221232) (lf 42334217805837)) (node (lf 12550791339) (lf 113258758094926) (lf 12550791339) (lf 12550791339)) (node (lf 15638143177) (lf 963865984212058158) (lf 15638143177) (lf 15638143177)) (node (lf 2056429) (lf 1022418281623388198) (lf 2056429) (lf 2056429))) (node (node (lf 1220629) (lf 3342697) (lf 1220629) (lf 1220629)) (node (lf 11215908654132547092496) (lf 86865713807388) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1071970524325265550) (lf 1144026463994478656) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1153052362061512880) (lf 1022438074443595838) (lf 1153052362061512880) (lf 1153052362061512880))) (node (node (lf 51129237069837) (lf 126450682527751) (lf 51129237069837) (lf 51129237069837)) (node (lf 94905178124557991190806554) (lf 1117004865827602460) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 14564384969) (lf 136347495694426) (lf 14564384969) (lf 14564384969)) (node (lf 13872496543863466033208) (lf 1153018271025725452) (lf 13872496543863466033208) (lf 13872496543863466033208)))) (node (node (node (lf 1630343) (lf 3227925) (lf 6936669408524805292054) (lf 1630343)) (node (lf 1026915284114751620) (lf 139646903238708) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1613893) (lf 1144001175227203614) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 1022408384944848918) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 81605370651179753903570950) (lf 3375425) (lf 8560172056890246201400) (lf 81605370651179753903570950)) (node (lf 103915728511147) (lf 1117010364392734806) (lf 103915728511147) (lf 103915728511147)) (node (lf 42336231399437) (lf 1144016568389681204) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 1022424879364341808) (lf 7315693613) (lf 7315693613))) (node (node (lf 10671546515) (lf 3449251) (lf 10671546515) (lf 10671546515)) (node (lf 33538930286629) (lf 1026915279751708700) (lf 33538930286629) (lf 33538930286629)) (node (lf 1761491) (lf 1035953265466703936) (lf 1761491) (lf 1761491)) (node (lf 2007267) (lf 1044959921408114758) (lf 2007267) (lf 2007267))) (node (node (lf 253979) (lf 86870344810526) (lf 253979) (lf 253979)) (node (lf 68723839311931) (lf 138546787336220) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332555816989) (lf 1144050653250650208) (lf 53332555816989) (lf 53332555816989)) (node (lf 9187586568371679461560) (lf 1153040261258608652) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 1106053) (lf 3211553) (lf 6936714446720102334490) (lf 1106053)) (node (lf 1384489) (lf 1144016568860000314) (lf 1384489) (lf 1384489)) (node (lf 98531217821735768226848774) (lf 9371783753541599313964) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273498697) (lf 1022413882771505178) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 139279) (lf 3457357) (lf 1153049060707205182) (lf 139279)) (node (lf 8707709974640019669132) (lf 136348368306272) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912724033677) (lf 136347495694388) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927727) (lf 1022431476971077688) (lf 7449927727) (lf 7449927727))) (node (node (lf 10268893333) (lf 3506559) (lf 10268893333) (lf 10268893333)) (node (lf 16577405079) (lf 113254932578332) (lf 16577405079) (lf 16577405079)) (node (lf 16443449493) (lf 1135019264605683788) (lf 16443449493) (lf 16443449493)) (node (lf 8121131109) (lf 140754334482524) (lf 8121131109) (lf 8121131109))) (node (node (lf 105014032031887) (lf 94567060209708) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570745373) (lf 1144052852273938460) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510272591) (lf 1022420478901846028) (lf 6510272591) (lf 6510272591)) (node (lf 141304224719037) (lf 1153012773601722382) (lf 141304224719037) (lf 141304224719037)))))) (node (node (node (node (node (lf 548869) (lf 9335178535360133824700) (lf 1153022669206519822) (lf 548869)) (node (lf 104464276209806) (lf 1026915281966759980) (lf 104464276209806) (lf 104464276209806)) (node (lf 16912982202) (lf 7895990176750040891422) (lf 16912982202) (lf 16912982202)) (node (lf 8523620383) (lf 1022435872064864268) (lf 8523620383) (lf 8523620383))) (node (node (lf 1187973) (lf 3195173) (lf 8117414153830718210074) (lf 1187973)) (node (lf 3288670245) (lf 8926216256) (lf 3288670245) (lf 3288670245)) (node (lf 127008023044291) (lf 918828888426643500) (lf 127008023044291) (lf 127008023044291)) (node (lf 66527500738601) (lf 1022421579353014298) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 5435957261) (lf 3260753) (lf 5435957261) (lf 5435957261)) (node (lf 34637770743823) (lf 139646903238752) (lf 34637770743823) (lf 34637770743823)) (node (lf 130306960629901) (lf 1144039658134208564) (lf 130306960629901) (lf 130306960629901)) (node (lf 2089199) (lf 140752723574840) (lf 2089199) (lf 2089199))) (node (node (lf 14564139161) (lf 8926265351) (lf 14564139161) (lf 14564139161)) (node (lf 16577454231) (lf 136347495333916) (lf 16577454231) (lf 16577454231)) (node (lf 990910679371776148) (lf 9372062994310682837068) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 16980582645) (lf 7674485122781442850828) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1204359) (lf 3227907) (lf 1153006176934510612) (lf 1204359)) (node (lf 10625756948515482959888) (lf 1026916381478387758) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 12819325087) (lf 86867458916382) (lf 12819325087) (lf 12819325087)) (node (lf 794705) (lf 1022431474152505358) (lf 794705) (lf 794705))) (node (node (lf 9597722763) (lf 3408175) (lf 1153029267752779812) (lf 9597722763)) (node (lf 15637881001) (lf 139646432968711) (lf 15637881001) (lf 15637881001)) (node (lf 7047094345) (lf 9372080991117006307372) (lf 7047094345) (lf 7047094345)) (node (lf 9150634525732254580904) (lf 1130506871569350692) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5570224147) (lf 3514795) (lf 5570224147) (lf 5570224147)) (node (lf 8781505959783715651750) (lf 1144040758115811430) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 114912858300559) (lf 1026922976333529146) (lf 114912858300559) (lf 114912858300559)) (node (lf 15906709713) (lf 1022438074309378108) (lf 15906709713) (lf 15906709713))) (node (node (lf 86871821664394) (lf 112159112134684) (lf 86871821664394) (lf 86871821664394)) (node (lf 94300641436780481642561560) (lf 6040322076) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 972895731106496662) (lf 1135024762163773526) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 2040055) (lf 1153006176397639692) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1220741) (lf 3260685) (lf 7010609506107596963860) (lf 1220741)) (node (lf 55528894308389) (lf 8926216244) (lf 55528894308389) (lf 55528894308389)) (node (lf 4362575921) (lf 963857188119035934) (lf 4362575921) (lf 4362575921)) (node (lf 107598678076773038304280644) (lf 1022425976996937748) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 112709673787531) (lf 3359035) (lf 7969876242132420296752) (lf 112709673787531)) (node (lf 1417261) (lf 1144027563976278094) (lf 1417261) (lf 1417261)) (node (lf 5167996939) (lf 1135002771931267118) (lf 5167996939) (lf 5167996939)) (node (lf 1958091) (lf 1022424878693253158) (lf 1958091) (lf 1958091))) (node (node (lf 10182836931262867980292) (lf 3539307) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11879686289) (lf 1035914782559158300) (lf 11879686289) (lf 11879686289)) (node (lf 12396644407632502292496) (lf 117653784674368) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 958515) (lf 1022431477776384068) (lf 958515) (lf 958515))) (node (node (lf 4093878285) (lf 139646903238684) (lf 4093878285) (lf 4093878285)) (node (lf 103916399583387) (lf 113256140750876) (lf 103916399583387) (lf 103916399583387)) (node (lf 16711885001) (lf 1144039658134208602) (lf 16711885001) (lf 16711885001)) (node (lf 136905775325369) (lf 8560117989505461846028) (lf 136905775325369) (lf 136905775325369)))) (node (node (node (lf 598023) (lf 3211543) (lf 1153012774138593302) (lf 598023)) (node (lf 10846892702916925472774) (lf 927843786745823290) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 13758931139) (lf 9372062969021915398174) (lf 13758931139) (lf 13758931139)) (node (lf 108203214782563847118798886) (lf 1022424877619511318) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 113810124972175) (lf 3195205) (lf 8560145037491505184828) (lf 113810124972175)) (node (lf 97318390243469) (lf 126452763508826) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458639373) (lf 112156629106740) (lf 51132458639373) (lf 51132458639373)) (node (lf 2072813) (lf 1130524464560963632) (lf 2072813) (lf 2072813))) (node (node (lf 1253401) (lf 3391869) (lf 1253401) (lf 1253401)) (node (lf 93091568025198314593337364) (lf 837765192095219740) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14832836819) (lf 1144040757645852736) (lf 14832836819) (lf 14832836819)) (node (lf 2023635) (lf 1022438075651555408) (lf 2023635) (lf 2023635))) (node (node (lf 253967) (lf 86870479077406) (lf 253967) (lf 253967)) (node (lf 68723570860077) (lf 138546787385372) (lf 68723570860077) (lf 68723570860077)) (node (lf 53332555702301) (lf 9372063008604333998182) (lf 53332555702301) (lf 53332555702301)) (node (lf 1007675) (lf 8117234003248553295886) (lf 1007675) (lf 1007675))))) (node (node (node (node (lf 548871) (lf 1153061709118619886) (lf 1153029266276384782) (lf 548871)) (node (lf 6509813789) (lf 1144008872278605868) (lf 6509813789) (lf 6509813789)) (node (lf 35738356244527) (lf 86865713987614) (lf 35738356244527) (lf 35738356244527)) (node (lf 8523571279) (lf 140754333827084) (lf 8523571279) (lf 8523571279))) (node (node (lf 1253521) (lf 3162407) (lf 1153042461221421082) (lf 1253521)) (node (lf 7046832169) (lf 9060483136) (lf 7046832169) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 963864884700430380) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 13282196222757233557544) (lf 1130517866014703642) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 9731956877) (lf 3211609) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122137102) (lf 1035953267681312868) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132620) (lf 102260621705274) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16040911055) (lf 1130507972691607612) (lf 16040911055) (lf 16040911055))) (node (node (lf 32437539397643) (lf 86870478536732) (lf 32437539397643) (lf 32437539397643)) (node (lf 1107989974287270038) (lf 927843783054671900) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1098999269854576788) (lf 9371909873022863589454) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 2072821) (lf 6493920523659648335884) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1335435) (lf 3514795) (lf 7010501419716539875348) (lf 1335435)) (node (lf 10625756967207180632080) (lf 1116988373152940039) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 140200551866527) (lf 1116979577060065310) (lf 140200551866527) (lf 140200551866527)) (node (lf 1859683) (lf 140752723230734) (lf 1859683) (lf 1859683))) (node (node (lf 10403045515) (lf 3260721) (lf 1153018272770555942) (lf 10403045515)) (node (lf 3959791659) (lf 112156629106695) (lf 3959791659) (lf 3959791659)) (node (lf 14564270279) (lf 837765194645454894) (lf 14564270279) (lf 14564270279)) (node (lf 909411) (lf 1022431475628900388) (lf 909411) (lf 909411))) (node (node (lf 14161191059) (lf 3457381) (lf 14161191059) (lf 14161191059)) (node (lf 8781505959233624260750) (lf 1144050653250650119) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 113813078204559) (lf 1144016568389992506) (lf 113813078204559) (lf 113813078204559)) (node (lf 17248886961) (lf 1130531062436134972) (lf 17248886961) (lf 17248886961))) (node (node (lf 1946378261) (lf 8926265372) (lf 1946378261) (lf 1946378261)) (node (lf 1531963) (lf 136347495432220) (lf 1531963) (lf 1531963)) (node (lf 1108003719927611542) (lf 1117010363385905238) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 16577781975) (lf 7010501415318493364236) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 122887) (lf 3211535) (lf 8117423157731438084116) (lf 122887)) (node (lf 88255274414891845003001860) (lf 125351036878855) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4765294659) (lf 1026907583170691102) (lf 4765294659) (lf 4765294659)) (node (lf 130307766132901) (lf 1022438071625023508) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 918813498284261508) (lf 3506491) (lf 1153035865627951152) (lf 918813498284261508)) (node (lf 33538124849165) (lf 117656670437462) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 9371981913024715604014) (lf 13758980235) (lf 13758980235)) (node (lf 2056395) (lf 1022438072832983078) (lf 2056395) (lf 2056395))) (node (node (lf 1237015) (lf 3424627) (lf 1237015) (lf 1237015)) (node (lf 3959840803) (lf 94561490010140) (lf 3959840803) (lf 3959840803)) (node (lf 14027448521) (lf 136347495645248) (lf 14027448521) (lf 14027448521)) (node (lf 974899) (lf 1044959921273897028) (lf 974899) (lf 974899))) (node (node (lf 51129237020685) (lf 783713205506916382) (lf 51129237020685) (lf 51129237020685)) (node (lf 9224227824150619963546) (lf 117653784674332) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398278171) (lf 1035953265466703968) (lf 51133398278171) (lf 51133398278171)) (node (lf 141303956185305) (lf 1153024868095590412) (lf 141303956185305) (lf 141303956185305)))) (node (node (node (lf 204817) (lf 3326231) (lf 7010591492808599076886) (lf 204817)) (node (lf 10847144907794593103878) (lf 1026922978548154426) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 8412634141899923931268) (lf 94564442865708) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870068535266394310) (lf 1022435872735952918) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 6420178585566483398790) (lf 3342661) (lf 1153035866433257532) (lf 6420178585566483398790)) (node (lf 103915460010125) (lf 125351037239301) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912724082885) (lf 117653784674356) (lf 114912724082885) (lf 114912724082885)) (node (lf 15906676941) (lf 140749300523056) (lf 15906676941) (lf 15906676941))) (node (node (lf 5972893719) (lf 3506557) (lf 5972893719) (lf 5972893719)) (node (lf 12416606375) (lf 1026916379263352860) (lf 12416606375) (lf 12416606375)) (node (lf 14832787605) (lf 963882476886474828) (lf 14832787605) (lf 14832787605)) (node (lf 2056371) (lf 140754334384208) (lf 2056371) (lf 2056371))) (node (node (lf 2080595983) (lf 1144001175697211422) (lf 2080595983) (lf 2080595983)) (node (lf 68723839311925) (lf 1135032458745249820) (lf 68723839311925) (lf 68723839311925)) (node (lf 12839492374438441746460) (lf 1022399588180606988) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 2072701) (lf 7010438366023221690382) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 286739) (lf 1148555360443678910) (lf 1153049057485979662) (lf 286739)) (node (lf 4362313753) (lf 95666437619758) (lf 4362313753) (lf 4362313753)) (node (lf 69823350956079) (lf 1144001175226843166) (lf 69823350956079) (lf 69823350956079)) (node (lf 5839118367) (lf 1022407284896333838) (lf 5839118367) (lf 5839118367))) (node (node (lf 1646745) (lf 3309863) (lf 6936768495413189017636) (lf 1646745)) (node (lf 11879653543) (lf 126452897726528) (lf 11879653543) (lf 11879653543)) (node (lf 4899528773) (lf 1026915279752134700) (lf 4899528773) (lf 4899528773)) (node (lf 15638257833) (lf 1130524463084568602) (lf 15638257833) (lf 15638257833))) (node (node (lf 14026940557) (lf 3359067) (lf 14026940557) (lf 14026940557)) (node (lf 97318524477583) (lf 1135032459483644004) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436465227) (lf 1135009369000771642) (lf 5436465227) (lf 5436465227)) (node (lf 16040714415) (lf 1022425979681292348) (lf 16040714415) (lf 16040714415))) (node (node (lf 50031738707979) (lf 8925904924) (lf 50031738707979) (lf 50031738707979)) (node (lf 1515577) (lf 1026922976333217820) (lf 1515577) (lf 1515577)) (node (lf 48934106488855) (lf 1117005965339394126) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147495) (lf 7231790286609372577804) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597603) (lf 3211529) (lf 7010555462912068419604) (lf 1597603)) (node (lf 3422871587) (lf 1144009971924451374) (lf 3422871587) (lf 3422871587)) (node (lf 140200551768223) (lf 9371864810638310735902) (lf 140200551768223) (lf 140200551768223)) (node (lf 811043) (lf 1022407285298987028) (lf 811043) (lf 811043))) (node (node (lf 13624369291) (lf 3473717) (lf 1153029267886997542) (lf 13624369291)) (node (lf 12550774955) (lf 1144026464464650316) (lf 12550774955) (lf 12550774955)) (node (lf 15638012101) (lf 1144009971319963694) (lf 15638012101) (lf 15638012101)) (node (lf 109412288176133264657432618) (lf 140752723410980) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013756563) (lf 3211625) (lf 12013756563) (lf 12013756563)) (node (lf 11215841098488869093392) (lf 783713199668314140) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 8781587041621250719886) (lf 9372062984415078187066) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1153052362330144944) (lf 1022424880303865918) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 15944730714125) (lf 125351036682247) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 112156629106716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12691900403601495359512) (lf 9372062999808240975958) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 66527500640313) (lf 7010555458514021908492) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 1171591) (lf 3326223) (lf 1153035863748902932) (lf 1171591)) (node (lf 774711505958748292) (lf 136347495333895) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 13624729795) (lf 1035914782559698974) (lf 13624729795) (lf 13624729795)) (node (lf 9003074085041039229092) (lf 140754333892628) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1171471) (lf 3277117) (lf 1153024871048380472) (lf 1171471)) (node (lf 90673421238059478307651596) (lf 1035945570965700694) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1679437) (lf 102261024309300) (lf 1679437) (lf 1679437)) (node (lf 1941613) (lf 1022418282294476848) (lf 1941613) (lf 1941613))) (node (node (lf 10256777031044749778950) (lf 3375481) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 1466515) (lf 927836086473162780) (lf 1466515) (lf 1466515)) (node (lf 941365585509941392) (lf 136347495694400) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 111830139851395718072385586) (lf 1130517868967493702) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 2080595991) (lf 927828393583034398) (lf 2080595991) (lf 2080595991)) (node (lf 35738222026805) (lf 1144031961552699420) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810525) (lf 1135033558256894048) (lf 1810525) (lf 1810525)) (node (lf 9445854497302812360920) (lf 1153025967607234572) (lf 9445854497302812360920) (lf 9445854497302812360920)))) (node (node (node (lf 598041) (lf 3277083) (lf 8117423158830949711894) (lf 598041)) (node (lf 15503515811) (lf 1116994971095728186) (lf 15503515811) (lf 15503515811)) (node (lf 98530627489893313900199942) (lf 837764095133827116) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 140754333909014) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 7600842271574514024582) (lf 3260743) (lf 1153049060572987452) (lf 7600842271574514024582)) (node (lf 8707709976289488486564) (lf 126450683084805) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 112713566560397) (lf 139646433181748) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 1022421581366280248) (lf 15906480301) (lf 15906480301))) (node (node (lf 466969) (lf 3408255) (lf 466969) (lf 466969)) (node (lf 16577454265) (lf 102258474123292) (lf 16577454265) (lf 16577454265)) (node (lf 14832836757) (lf 1026932871938179148) (lf 14832836757) (lf 14832836757)) (node (lf 9224480056518695862450) (lf 140754334449752) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 4228112399) (lf 94561490010119) (lf 4228112399) (lf 4228112399)) (node (lf 33538661785629) (lf 1144040757645852700) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510305359) (lf 1022413881831981068) (lf 6510305359) (lf 6510305359)) (node (lf 14020088513050138345532) (lf 6789140487533087719438) (lf 14020088513050138345532) (lf 14020088513050138345532))))) (node (node (node (node (lf 1204357) (lf 17249050873) (lf 6493947549655459119124) (lf 1204357)) (node (lf 6510092317) (lf 963865986695086126) (lf 6510092317) (lf 6510092317)) (node (lf 69823216705567) (lf 837756398552432670) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321745) (lf 846754801915494414) (lf 6510321745) (lf 6510321745))) (node (node (lf 1006739467) (lf 3440941) (lf 1153018272636338212) (lf 1006739467)) (node (lf 12416524453) (lf 138547391594560) (lf 12416524453) (lf 12416524453)) (node (lf 5436416069) (lf 9298185928430976794668) (lf 5436416069) (lf 5436416069)) (node (lf 136904835899593) (lf 1022413883442593828) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 1812111379) (lf 3539291) (lf 1812111379) (lf 1812111379)) (node (lf 105015105904783) (lf 1144039658738401380) (lf 105015105904783) (lf 105015105904783)) (node (lf 5436465167) (lf 963872580879171642) (lf 5436465167) (lf 5436465167)) (node (lf 17248936145) (lf 1130517868296405052) (lf 17248936145) (lf 17248936145))) (node (node (lf 85232590957989897477251082) (lf 102263641554972) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 66524816023577) (lf 1144016568389681180) (lf 66524816023577) (lf 66524816023577)) (node (lf 135804250415255) (lf 9372062995410194464846) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 6493947545257412608012) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 172037) (lf 3326217) (lf 7231952420594004721684) (lf 172037)) (node (lf 8338730055520019054755) (lf 9060220980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4362592313) (lf 8486430102297896402974) (lf 4362592313) (lf 4362592313)) (node (lf 1859747) (lf 846758100450377748) (lf 1859747) (lf 1859747))) (node (node (lf 80999653353768227677749252) (lf 3227961) (lf 7231970450385677025328) (lf 80999653353768227677749252)) (node (lf 11745452171) (lf 113258623926350) (lf 11745452171) (lf 11745452171)) (node (lf 1663051) (lf 95663954804782) (lf 1663051) (lf 1663051)) (node (lf 1941707) (lf 846767996055027750) (lf 1941707) (lf 1941707))) (node (node (lf 29139004465171) (lf 3359083) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879702701) (lf 927828389891653660) (lf 11879702701) (lf 11879702701)) (node (lf 1712209) (lf 963883575726948416) (lf 1712209) (lf 1712209)) (node (lf 1153051262549885104) (lf 1044959920871243838) (lf 1153051262549885104) (lf 1153051262549885104))) (node (node (lf 51131384569883) (lf 126452897726492) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559979) (lf 1135019264605519900) (lf 105016045559979) (lf 105016045559979)) (node (lf 16711885015) (lf 138546787385434) (lf 16711885015) (lf 16711885015)) (node (lf 13872496542763149099064) (lf 7231952416195958210572) (lf 13872496542763149099064) (lf 13872496542763149099064)))) (node (node (node (lf 57349) (lf 3277077) (lf 7010456384819777716246) (lf 57349)) (node (lf 1026915284316102788) (lf 139647037456436) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 55530505183301) (lf 8486529181489698734110) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 1022413882503069718) (lf 1892455) (lf 1892455))) (node (node (lf 81605370723237347941498886) (lf 3408193) (lf 1153042463234687032) (lf 81605370723237347941498886)) (node (lf 97318390292621) (lf 1135024762902249558) (lf 97318390292621) (lf 97318390292621)) (node (lf 51132458688525) (lf 6442975284) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389501005) (lf 1022425978875985968) (lf 8389501005) (lf 8389501005))) (node (node (lf 118208171532435) (lf 3473785) (lf 118208171532435) (lf 118208171532435)) (node (lf 33538930286613) (lf 1035922479140667420) (lf 33538930286613) (lf 33538930286613)) (node (lf 1728707) (lf 1117018059967332416) (lf 1728707) (lf 1728707)) (node (lf 2007251) (lf 140752723689542) (lf 2007251) (lf 2007251))) (node (node (lf 2080563215) (lf 86870479028254) (lf 2080563215) (lf 2080563215)) (node (lf 33539064504365) (lf 139646433181724) (lf 33539064504365) (lf 33539064504365)) (node (lf 68725718605901) (lf 1144052852273938528) (lf 68725718605901) (lf 68725718605901)) (node (lf 2056315) (lf 1153042460281896972) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1187975) (lf 3244321) (lf 1153011674895384602) (lf 1187975)) (node (lf 2751782949) (lf 1144016568994218042) (lf 2751782949) (lf 2751782949)) (node (lf 98531217821735768159698950) (lf 94564442964012) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 57731273498665) (lf 1022418280818081818) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 3288473615) (lf 3490125) (lf 1153030369411907652) (lf 3288473615)) (node (lf 8707709976289488437388) (lf 136348502524000) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960662733) (lf 138546787385396) (lf 130306960662733) (lf 130306960662733)) (node (lf 8523735119) (lf 1022435875017654328) (lf 8523735119) (lf 8523735119))) (node (node (lf 12416393367) (lf 3539327) (lf 12416393367) (lf 12416393367)) (node (lf 12819259559) (lf 6040223772) (lf 12819259559) (lf 12819259559)) (node (lf 14832672917) (lf 1144026463994642508) (lf 14832672917) (lf 14832672917)) (node (lf 8121131061) (lf 140753059471464) (lf 8121131061) (lf 8121131061))) (node (node (lf 105014031999119) (lf 918828890909671468) (lf 105014031999119) (lf 105014031999119)) (node (lf 95509714830349899516968988) (lf 774706003769131038) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 8523620439) (lf 1022421578413490188) (lf 8523620439) (lf 8523620439)) (node (lf 141304224522429) (lf 7674638246268285353998) (lf 141304224522429) (lf 141304224522429)))))) (node (node (node (node (node (lf 90119) (lf 2089087) (lf 1153024868229808142) (lf 90119)) (node (lf 104464276177038) (lf 1035922481221517356) (lf 104464276177038) (lf 104464276177038)) (node (lf 138551150198956) (lf 783713203023888414) (lf 138551150198956) (lf 138551150198956)) (node (lf 6107619407) (lf 1022438071088152588) (lf 6107619407) (lf 6107619407))) (node (node (lf 1253509) (lf 3260709) (lf 1153024869035114522) (lf 1253509)) (node (lf 3825541157) (lf 9060433984) (lf 3825541157) (lf 3825541157)) (node (lf 127008023109831) (lf 9371864818334892130348) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282128667113555558440) (lf 1022424877887946778) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 401425) (lf 3293521) (lf 401425) (lf 401425)) (node (lf 34637770711055) (lf 139646433230855) (lf 34637770711055) (lf 34637770711055)) (node (lf 8707854109071898132676) (lf 1144040757645852724) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1958095) (lf 140754334187576) (lf 1958095) (lf 1958095))) (node (node (lf 1269787) (lf 125353386082309) (lf 1269787) (lf 1269787)) (node (lf 16577257623) (lf 138546787024924) (lf 16577257623) (lf 16577257623)) (node (lf 1098999269854691476) (lf 963883575995449422) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 16712114405) (lf 8117206980551277395980) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1335431) (lf 3260675) (lf 6493992585651732906004) (lf 1335431)) (node (lf 10625756967207314882584) (lf 1035923580733145134) (lf 10625756967207314882584) (lf 10625756967207314882584)) (node (lf 17114325179) (lf 86867861569566) (lf 17114325179) (lf 17114325179)) (node (lf 6510321753) (lf 1022435872199081998) (lf 6510321753) (lf 6510321753))) (node (node (lf 10403029131) (lf 3457327) (lf 1153035864822644772) (lf 10403029131)) (node (lf 8560118009301034123428) (lf 139647037456448) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 7047159881) (lf 95663954493486) (lf 7047159881) (lf 7047159881)) (node (lf 909421) (lf 1022421580024102948) (lf 909421) (lf 909421))) (node (node (lf 10134659219) (lf 3375461) (lf 10134659219) (lf 10134659219)) (node (lf 8781442908838841073806) (lf 1144040758250029158) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 131405666967751) (lf 1035930175722487866) (lf 131405666967751) (lf 131405666967751)) (node (lf 17248919729) (lf 1130524465366270012) (lf 17248919729) (lf 17248919729))) (node (node (lf 102265185853586) (lf 117656670355484) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711622825) (lf 6442975260) (lf 16711622825) (lf 16711622825)) (node (lf 1108004270019068054) (lf 1144031961552732246) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 17114783975) (lf 6493992581253686394892) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 1351813) (lf 3293453) (lf 8117414150532183326740) (lf 1351813)) (node (lf 55528894341157) (lf 8926265396) (lf 55528894341157) (lf 55528894341157)) (node (lf 4362543153) (lf 9298122870339612098590) (lf 4362543153) (lf 4362543153)) (node (lf 107598678076773038304280612) (lf 1022431474555158548) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112711552835723) (lf 3391803) (lf 8117450194722365145136) (lf 112711552835723)) (node (lf 33538393350181) (lf 1144027564110495822) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107553867) (lf 1144009971320225838) (lf 6107553867) (lf 6107553867)) (node (lf 1958059) (lf 1022425978204897318) (lf 1958059) (lf 1958059))) (node (node (lf 10182836931263069331460) (lf 3285391) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 797232803100295312) (lf 1116979577059786780) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12396644407632502259728) (lf 117654187327552) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1007735) (lf 1130517868833275972) (lf 1007735) (lf 1007735))) (node (node (lf 6241361933) (lf 139646432673799) (lf 6241361933) (lf 6241361933)) (node (lf 105015911211163) (lf 1035941170838618140) (lf 105015911211163) (lf 105015911211163)) (node (lf 16711884953) (lf 1144040757645852762) (lf 16711884953) (lf 16711884953)) (node (lf 141303956283625) (lf 1153022669072302092) (lf 141303956283625) (lf 141303956283625)))) (node (node (node (lf 139269) (lf 3227927) (lf 6789194535126662774806) (lf 139269)) (node (lf 88859811084653856798556166) (lf 963872583764852794) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 125907840311491) (lf 9371729710346070769708) (lf 125907840311491) (lf 125907840311491)) (node (lf 128108608413863) (lf 1022425977131155478) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 96217938911371) (lf 3227973) (lf 1153025970828460092) (lf 96217938911371)) (node (lf 103915728511117) (lf 138547525812314) (lf 103915728511117) (lf 103915728511117)) (node (lf 100344827939109294114947140) (lf 1144026463994478644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1941709) (lf 1044959919931719728) (lf 1941709) (lf 1941709))) (node (node (lf 1677910037) (lf 3416479) (lf 1677910037) (lf 1677910037)) (node (lf 93091568025196665124454420) (lf 95661806960668) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14564352197) (lf 1144050653250650176) (lf 14564352197) (lf 14564352197)) (node (lf 2023603) (lf 1130524466708447312) (lf 2023603) (lf 2023603))) (node (node (lf 516127) (lf 1026907585385365534) (lf 516127) (lf 516127)) (node (lf 68723570860061) (lf 139646433230876) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725987057693) (lf 138001326563388) (lf 68725987057693) (lf 68725987057693)) (node (lf 2072827) (lf 1153002877996924942) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 155659) (lf 9445881521099734106302) (lf 1153030365788028942) (lf 155659)) (node (lf 6509813785) (lf 1144008872412823596) (lf 6509813785) (lf 6509813785)) (node (lf 35738356244511) (lf 86867861471262) (lf 35738356244511) (lf 35738356244511)) (node (lf 6107553823) (lf 1022398488803180558) (lf 6107553823) (lf 6107553823))) (node (node (lf 1384593) (lf 3211559) (lf 1153049058291286042) (lf 1384593)) (node (lf 7046897705) (lf 125353251864640) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489772093574) (lf 9371909854331165917228) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 15638257893) (lf 1022435873004388378) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879456911) (lf 3227993) (lf 11879456911) (lf 11879456911)) (node (lf 91277957943849737030778894) (lf 1117018060839911524) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 102261024358458) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16040911023) (lf 882808887701962812) (lf 16040911023) (lf 16040911023))) (node (node (lf 50029725442059) (lf 94566925828124) (lf 50029725442059) (lf 50029725442059)) (node (lf 1107986675349635222) (lf 963872580610506780) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1761367) (lf 113256140849230) (lf 1761367) (lf 1761367)) (node (lf 2007269) (lf 6789068428839538032652) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1597579) (lf 3547567) (lf 1153011674492731412) (lf 1597579)) (node (lf 1335331) (lf 1135002772535476270) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 1134993975837982750) (lf 12819226783) (lf 12819226783)) (node (lf 827491) (lf 140754333843470) (lf 827491) (lf 827491))) (node (node (lf 11476787339) (lf 3309873) (lf 8560118003799113007142) (lf 11476787339)) (node (lf 3959808043) (lf 1026932874152804428) (lf 3959808043) (lf 3959808043)) (node (lf 15638012103) (lf 9297996778346138517550) (lf 15638012103) (lf 15638012103)) (node (lf 909355) (lf 1022435873675477028) (lf 909355) (lf 909355))) (node (node (lf 10403111059) (lf 3359079) (lf 10403111059) (lf 10403111059)) (node (lf 1450033) (lf 1144050653854679160) (lf 1450033) (lf 1450033)) (node (lf 131405532684431) (lf 9150611983537613340730) (lf 131405532684431) (lf 131405532684431)) (node (lf 15638077617) (lf 140750105632828) (lf 15638077617) (lf 15638077617))) (node (node (lf 1946378253) (lf 6442680327) (lf 1946378253) (lf 1946378253)) (node (lf 34638710399003) (lf 138546787123228) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777753) (lf 1135024762163822678) (lf 1777753) (lf 1777753)) (node (lf 2023655) (lf 1153011673955860492) (lf 2023655) (lf 2023655)))) (node (node (node (lf 188423) (lf 3244303) (lf 8560145015501272629268) (lf 188423)) (node (lf 88255274414894044227608580) (lf 126452763508788) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 5570650179) (lf 1134993975838195742) (lf 5570650179) (lf 5570650179)) (node (lf 134705812644005) (lf 1130524462681915412) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 7527046280383705464964) (lf 3522875) (lf 1153040263674527792) (lf 7527046280383705464964)) (node (lf 59926403915789) (lf 117656804655190) (lf 59926403915789) (lf 59926403915789)) (node (lf 13893198019) (lf 9372062977818008420398) (lf 13893198019) (lf 13893198019)) (node (lf 2056363) (lf 1044959919260631078) (lf 2056363) (lf 2056363))) (node (node (lf 10256524826167014998022) (lf 3473779) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 3959840787) (lf 837764092583575580) (lf 3959840787) (lf 3959840787)) (node (lf 14027448465) (lf 139646433181760) (lf 14027448465) (lf 14027448465)) (node (lf 811091) (lf 140752723673156) (lf 811091) (lf 811091))) (node (node (lf 51131384569877) (lf 86870344499230) (lf 51131384569877) (lf 51131384569877)) (node (lf 9224218816401005428890) (lf 117654187327516) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 6107586635) (lf 1117018059967332448) (lf 6107586635) (lf 6107586635)) (node (lf 141303956185273) (lf 7231979437793722482700) (lf 141303956185273) (lf 141303956185273)))) (node (node (node (lf 335889) (lf 3162395) (lf 1153022669743390742) (lf 335889)) (node (lf 11745435815) (lf 1026922978682372154) (lf 11745435815) (lf 11745435815)) (node (lf 1630279) (lf 1135001672419278892) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 1022438071759241238) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7600770206283894702214) (lf 3162439) (lf 8117540273311982485564) (lf 7600770206283894702214)) (node (lf 130304812884133) (lf 125353251864672) (lf 130304812884133) (lf 130304812884133)) (node (lf 121510062301387) (lf 117654187327540) (lf 121510062301387) (lf 121510062301387)) (node (lf 15906676909) (lf 140754334122032) (lf 15906676909) (lf 15906676909))) (node (node (lf 204821) (lf 3539325) (lf 204821) (lf 204821)) (node (lf 12416606359) (lf 1116988373152940060) (lf 12416606359) (lf 12416606359)) (node (lf 14161584277) (lf 112156629221452) (lf 14161584277) (lf 14161584277)) (node (lf 1859795) (lf 1022438076188426328) (lf 1859795) (lf 1859795))) (node (node (lf 4228112411) (lf 1144001175831429150) (lf 4228112411) (lf 4228112411)) (node (lf 35738221912093) (lf 1144039658134208540) (lf 35738221912093) (lf 35738221912093)) (node (lf 16980353229) (lf 1022401787203895308) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 8117243010447808053262) (lf 14020088513050675347548) (lf 14020088513050675347548))))) (node (node (node (node (lf 548883) (lf 141304359002361) (lf 6789077440436839301140) (lf 548883)) (node (lf 6509797401) (lf 95666571837486) (lf 6509797401) (lf 6509797401)) (node (lf 69823350956063) (lf 837756396404949022) (lf 69823350956063) (lf 69823350956063)) (node (lf 8523538463) (lf 1022408384407977998) (lf 8523538463) (lf 8523538463))) (node (node (lf 1646761) (lf 3326247) (lf 7010555471708161441828) (lf 1646761)) (node (lf 12416524455) (lf 136347495432197) (lf 12416524455) (lf 12416524455)) (node (lf 5436416071) (lf 1116987273641721900) (lf 5436416071) (lf 5436416071)) (node (lf 16712016101) (lf 1044959918455324698) (lf 16712016101) (lf 16712016101))) (node (node (lf 14027202705) (lf 3440987) (lf 14027202705) (lf 14027202705)) (node (lf 105015240155279) (lf 1144039658134208517) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436465223) (lf 1144016568389730362) (lf 5436465223) (lf 5436465223)) (node (lf 17248936169) (lf 1130512370738184252) (lf 17248936169) (lf 17248936169))) (node (node (lf 85231410240267290920763402) (lf 3489890311) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 35737953542185) (lf 1035930175722176540) (lf 35737953542185) (lf 35737953542185)) (node (lf 5839052823) (lf 1135020364117311566) (lf 5839052823) (lf 5839052823)) (node (lf 8121147479) (lf 8117234002149041668108) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 7158066364012550996100) (lf 3227913) (lf 8117360107336654782484) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 102263507337268) (lf 11208532131) (lf 11208532131)) (node (lf 1144019321196232862) (lf 7896134291938117009438) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 1876195) (lf 1022408384810631188) (lf 1876195) (lf 1876195))) (node (node (lf 7453250302387237781643) (lf 3522869) (lf 8117396151526836600880) (lf 7453250302387237781643)) (node (lf 11611234443) (lf 963883579015348302) (lf 11611234443) (lf 11611234443)) (node (lf 14564335817) (lf 9371864819434403758126) (lf 14564335817) (lf 14564335817)) (node (lf 1958125) (lf 140754334023716) (lf 1958125) (lf 1958125))) (node (node (lf 14161240211) (lf 3228009) (lf 14161240211) (lf 14161240211)) (node (lf 11215908654132681342992) (lf 86864908501020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1071971074416656526) (lf 9372080998813587701818) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1071986469257216176) (lf 1022431477373730878) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 33537051025429) (lf 125353386082332) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550600218) (lf 1026932871938015260) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103972048137830297584074776) (lf 9372081014206750490710) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 13872496543863466164312) (lf 7231916387398939181068) (lf 13872496543863466164312) (lf 13872496543863466164312)))) (node (node (node (lf 1237127) (lf 3178773) (lf 1153042460818767892) (lf 1237127)) (node (lf 8412490009117514285188) (lf 138547391594548) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 14161600707) (lf 1116979577060327454) (lf 14161600707) (lf 14161600707)) (node (lf 8707908163813707907236) (lf 1022401787874983958) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 43433863667727) (lf 3309887) (lf 8117423177522647384120) (lf 43433863667727)) (node (lf 90673421238057828838834188) (lf 1035945571099918422) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 44535388921925) (lf 1026922976333217844) (lf 44535388921925) (lf 44535388921925)) (node (lf 8389501029) (lf 846773493613166640) (lf 8389501029) (lf 8389501029))) (node (node (lf 10256777031044682629126) (lf 3408249) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12550824099) (lf 94564040146972) (lf 12550824099) (lf 12550824099)) (node (lf 1728595) (lf 138546787385408) (lf 1728595) (lf 1728595)) (node (lf 2023669) (lf 1022435875957178438) (lf 2023669) (lf 2023669))) (node (node (lf 2080595983) (lf 927828393717252126) (lf 2080595983) (lf 2080595983)) (node (lf 35738222026797) (lf 6443188252) (lf 35738222026797) (lf 35738222026797)) (node (lf 53332555817037) (lf 1144040757645852768) (lf 53332555817037) (lf 53332555817037)) (node (lf 9445854497302812360888) (lf 1153029266142167052) (lf 9445854497302812360888) (lf 9445854497302812360888)))) (node (node (node (lf 598057) (lf 3522845) (lf 1153025968278323222) (lf 598057)) (node (lf 15503581351) (lf 1135009369605242938) (lf 15503581351) (lf 15503581351)) (node (lf 98531217785703672605851654) (lf 8412553061706957799468) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 1022407285701640218) (lf 1908841) (lf 1908841))) (node (node (lf 1187857) (lf 3293511) (lf 1153029269497610302) (lf 1187857)) (node (lf 8707655931444491223180) (lf 126452763508832) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 125351037239348) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735143) (lf 1022424879901212728) (lf 8523735143) (lf 8523735143))) (node (node (lf 729113) (lf 3441023) (lf 729113) (lf 729113)) (node (lf 12416508055) (lf 4295393308) (lf 12416508055) (lf 12416508055)) (node (lf 16443449541) (lf 1035940071327137868) (lf 16443449541) (lf 16443449541)) (node (lf 2007157) (lf 1044959922884509788) (lf 2007157) (lf 2007157))) (node (node (lf 87421577519247) (lf 837764097616855084) (lf 87421577519247) (lf 87421577519247)) (node (lf 68723570810925) (lf 1135043453861691420) (lf 68723570810925) (lf 68723570810925)) (node (lf 8523620443) (lf 1022418279878557708) (lf 8523620443) (lf 8523620443)) (node (lf 114852565098911132447113276) (lf 6936714440123032567822) (lf 114852565098911132447113276) (lf 114852565098911132447113276))))) (node (node (node (node (lf 1335429) (lf 141304291885304) (lf 6789095454835348815892) (lf 1335429)) (node (lf 6510092313) (lf 963865986829303854) (lf 6510092313) (lf 6510092313)) (node (lf 69823216607263) (lf 918821190502973470) (lf 69823216607263) (lf 69823216607263)) (node (lf 794717) (lf 1022420479036063758) (lf 794717) (lf 794717))) (node (node (lf 1812045835) (lf 3457325) (lf 8560118002699601379364) (lf 1812045835)) (node (lf 15637749925) (lf 138547525812288) (lf 15637749925) (lf 15637749925)) (node (lf 5973286981) (lf 9371972904725949218860) (lf 5973286981) (lf 5973286981)) (node (lf 136904835899561) (lf 1022418281489170468) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5570207763) (lf 3342685) (lf 5570207763) (lf 5570207763)) (node (lf 131403384938639) (lf 1117019160351539302) (lf 131403384938639) (lf 131403384938639)) (node (lf 5302181903) (lf 963872581281824826) (lf 5302181903) (lf 5302181903)) (node (lf 17248936113) (lf 972880880249536572) (lf 17248936113) (lf 17248936113))) (node (node (lf 102815008776339) (lf 8926003228) (lf 102815008776339) (lf 102815008776339)) (node (lf 11511056563710483300376) (lf 112155286831132) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 118211661586583) (lf 9372081009808703979598) (lf 118211661586583) (lf 118211661586583)) (node (lf 17114800375) (lf 6789095450437302304780) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 303109) (lf 3178765) (lf 8117396136133673811988) (lf 303109)) (node (lf 1351717) (lf 112159112134708) (lf 1351717) (lf 1351717)) (node (lf 4362592305) (lf 9298086841542593069086) (lf 4362592305) (lf 4362592305)) (node (lf 1876069) (lf 1022420479438716948) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3277113) (lf 1153024870511509552) (lf 81000833945388945089052676)) (node (lf 12550758563) (lf 113258758144078) (lf 12550758563) (lf 12550758563)) (node (lf 5302231115) (lf 1026916379263762478) (lf 5302231115) (lf 5302231115)) (node (lf 1941675) (lf 1022420480646676518) (lf 1941675) (lf 1941675))) (node (node (lf 83417800140907063963435012) (lf 3391851) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702697) (lf 963857187447488540) (lf 11879702697) (lf 11879702697)) (node (lf 53331750412365) (lf 113255738097728) (lf 53331750412365) (lf 53331750412365)) (node (lf 974965) (lf 140752723623998) (lf 974965) (lf 974965))) (node (node (lf 1946329101) (lf 136348368306204) (lf 1946329101) (lf 1946329101)) (node (lf 105016045559963) (lf 1144026463994478620) (lf 105016045559963) (lf 105016045559963)) (node (lf 14564384921) (lf 139646433230938) (lf 14564384921) (lf 14564384921)) (node (lf 141303956300009) (lf 7674674273965792755724) (lf 141303956300009) (lf 141303956300009)))) (node (node (node (lf 139271) (lf 3293461) (lf 8117261029244364079126) (lf 139271)) (node (lf 1368103) (lf 102263507386426) (lf 1368103) (lf 1368103)) (node (lf 11953832472922519257092) (lf 9371972897029367824414) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 65427989127207) (lf 1022418280549646358) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 81605370723245044590043142) (lf 3522881) (lf 7231979464182001549372) (lf 81605370723245044590043142)) (node (lf 103915460059301) (lf 1144031962022789206) (lf 103915460059301) (lf 103915460059301)) (node (lf 51132727140421) (lf 125351036977204) (lf 51132727140421) (lf 51132727140421)) (node (lf 8389500973) (lf 1022431476434206768) (lf 8389500973) (lf 8389500973))) (node (node (lf 14429642899) (lf 3187075) (lf 14429642899) (lf 14429642899)) (node (lf 31339638464533) (lf 1135001672419213340) (lf 31339638464533) (lf 31339638464533)) (node (lf 1728659) (lf 1135032458745249856) (lf 1728659) (lf 1728659)) (node (lf 2007219) (lf 140754334302278) (lf 2007219) (lf 2007219))) (node (node (lf 4228112407) (lf 86867861291013) (lf 4228112407) (lf 4228112407)) (node (lf 33539064504349) (lf 125351037239324) (lf 33539064504349) (lf 33539064504349)) (node (lf 51133398229021) (lf 9371981942711529554020) (lf 51133398229021) (lf 51133398229021)) (node (lf 1024123) (lf 1153049057351761932) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1253511) (lf 3277089) (lf 7010555466210603302938) (lf 1253511)) (node (lf 3288670247) (lf 112159112134720) (lf 3288670247) (lf 3288670247)) (node (lf 118211393167559) (lf 1026915279751872556) (lf 118211393167559) (lf 118211393167559)) (node (lf 66527500755017) (lf 846761398985261082) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 5435957263) (lf 3490127) (lf 1153040265822011472) (lf 5435957263)) (node (lf 1433647) (lf 138547391594592) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 139646433230900) (lf 121510062301325) (lf 121510062301325)) (node (lf 8523735087) (lf 1022438074040942648) (lf 8523735087) (lf 8523735087))) (node (node (lf 14563877015) (lf 95666437472263) (lf 14563877015) (lf 14563877015)) (node (lf 12819259543) (lf 6442876956) (lf 12819259543) (lf 12819259543)) (node (lf 16443482261) (lf 9371972922318135263308) (lf 16443482261) (lf 16443482261)) (node (lf 8389566565) (lf 140754334580840) (lf 8389566565) (lf 8389566565))) (node (node (lf 855771350710796430) (lf 963864887183458348) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100906021037) (lf 9371720695450234617886) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510272543) (lf 1022424876948422668) (lf 6510272543) (lf 6510272543)) (node (lf 9445872513900345131228) (lf 1153018271159943182) (lf 9445872513900345131228) (lf 9445872513900345131228)))))) (node (node (node (node (node (lf 155655) (lf 8523735103) (lf 8117423154432903200782) (lf 155655)) (node (lf 855771350710796430) (lf 1116987274514333740) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16912982188) (lf 8486285987109820284958) (lf 16912982188) (lf 16912982188)) (node (lf 8523571287) (lf 1044959917515800588) (lf 8523571287) (lf 8523571287))) (node (node (lf 1384581) (lf 3309861) (lf 1153025968546758682) (lf 1384581)) (node (lf 7046766629) (lf 8926265408) (lf 7046766629) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 9371873825534146887724) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 108807751456828358694338600) (lf 1022425977399590938) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 663569) (lf 3342673) (lf 663569) (lf 663569)) (node (lf 91277957943850287122169894) (lf 139647037456480) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 1144050653250650164) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958063) (lf 855787289937690684) (lf 1958063) (lf 1958063))) (node (node (lf 32437673631771) (lf 126452897726469) (lf 32437673631771) (lf 32437673631771)) (node (lf 855785096216887446) (lf 139646432870428) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 1098997070428668052) (lf 963883576398102606) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 2040053) (lf 5682263784414951669772) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1597575) (lf 3326211) (lf 6789140490831622602772) (lf 1597575)) (node (lf 10625756967207314882576) (lf 1035923580867362862) (lf 10625756967207314882576) (lf 10625756967207314882576)) (node (lf 105015911243935) (lf 1026907583170478110) (lf 105015911243935) (lf 105015911243935)) (node (lf 6510321745) (lf 1022438071222370318) (lf 6510321745) (lf 6510321745))) (node (node (lf 11476770955) (lf 3211569) (lf 6789194543922755797030) (lf 11476770955)) (node (lf 1400875) (lf 112159112249420) (lf 1400875) (lf 1400875)) (node (lf 13490512069) (lf 1144009971319865390) (lf 13490512069) (lf 13490512069)) (node (lf 893003) (lf 1022424878559035428) (lf 893003) (lf 893003))) (node (node (lf 10403094675) (lf 3391845) (lf 10403094675) (lf 10403094675)) (node (lf 8781505959783715651726) (lf 1135043454465704056) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 114912858267791) (lf 1116994970223116346) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906513073) (lf 1044938474623098940) (lf 15906513073) (lf 15906513073))) (node (node (lf 102265185853578) (lf 8926216220) (lf 102265185853578) (lf 102265185853578)) (node (lf 16711622809) (lf 125351036977180) (lf 16711622809) (lf 16711622809)) (node (lf 9076770979996205891734) (lf 1026938369496318038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 17114783959) (lf 6789140486433576091660) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 1613957) (lf 3326221) (lf 1153024868632461332) (lf 1613957)) (node (lf 88253503491431971867082756) (lf 9060483124) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 11806208975238779568176) (lf 9371909846634584522782) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 107598678058756990325784612) (lf 1130517865612050452) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 112711552868493) (lf 3440955) (lf 1153029268558086192) (lf 112711552868493)) (node (lf 26941055082509) (lf 117656670388310) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 8486529190285791756334) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 1022431475763118118) (lf 1859787) (lf 1859787))) (node (node (lf 10268876947) (lf 3482023) (lf 10268876947) (lf 10268876947)) (node (lf 3959857203) (lf 1134993975837704220) (lf 3959857203) (lf 3959857203)) (node (lf 12396644407632368042000) (lf 1144031961552699456) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 974947) (lf 1022435875822960708) (lf 974947) (lf 974947))) (node (node (lf 6241624093) (lf 139647037456412) (lf 6241624093) (lf 6241624093)) (node (lf 9224227824150620029098) (lf 1135020364117164060) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1117012018962432152) (lf 1135043453861691482) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 136905641238745) (lf 7010609501709550452748) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 335877) (lf 3277079) (lf 7010555464011580047382) (lf 335877)) (node (lf 10847144904496058220550) (lf 102263507648570) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758963909) (lf 837764092583641132) (lf 13758963909) (lf 13758963909)) (node (lf 131407143297191) (lf 1022431474689376278) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 113810124955787) (lf 3260741) (lf 1153029269363392572) (lf 113810124955787)) (node (lf 130304812916909) (lf 139646903238746) (lf 130304812916909) (lf 130304812916909)) (node (lf 100344827939109294114947084) (lf 1035941170838618164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1941677) (lf 140749300326448) (lf 1941677) (lf 1941677))) (node (node (lf 204823) (lf 3441021) (lf 204823) (lf 204823)) (node (lf 93091568025198314593222676) (lf 95663551791132) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 14564352149) (lf 1144052852273938496) (lf 14564352149) (lf 14564352149)) (node (lf 2056419) (lf 1044959922079203408) (lf 2056419) (lf 2056419))) (node (node (lf 17044242358287) (lf 1035914784640122910) (lf 17044242358287) (lf 17044242358287)) (node (lf 35738221977645) (lf 1035953265466703900) (lf 35738221977645) (lf 35738221977645)) (node (lf 68725718491165) (lf 1022395190134030348) (lf 68725718491165) (lf 68725718491165)) (node (lf 2089211) (lf 5682272792713718054926) (lf 2089211) (lf 2089211))))) (node (node (node (node (lf 286731) (lf 1153061709118619838) (lf 1153040261392826382) (lf 286731)) (node (lf 4362330129) (lf 95666437521454) (lf 4362330129) (lf 4362330129)) (node (lf 69823350956091) (lf 1026907583170379806) (lf 69823350956091) (lf 69823350956091)) (node (lf 8523571231) (lf 1022399588314824718) (lf 8523571231) (lf 8523571231))) (node (node (lf 1646737) (lf 3227943) (lf 1153012775078117412) (lf 1646737)) (node (lf 89464347826477860678582308) (lf 125353386082368) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 8486466157489704943750) (lf 94564443177004) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016103) (lf 1130522264061280282) (lf 16712016103) (lf 16712016103))) (node (node (lf 14026940559) (lf 3277145) (lf 14026940559) (lf 14026940559)) (node (lf 97318524510351) (lf 1117018059967332359) (lf 97318524510351) (lf 97318524510351)) (node (lf 8707854109071898083468) (lf 1026922976333267002) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718415) (lf 1022424880169648188) (lf 17114718415) (lf 17114718415))) (node (node (lf 50031738724379) (lf 95666437472284) (lf 50031738724379) (lf 50031738724379)) (node (lf 1107989974287171734) (lf 102260621656092) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 5973401671) (lf 1135020364117262414) (lf 5973401671) (lf 5973401671)) (node (lf 2023543) (lf 6936642381429482881036) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335443) (lf 3383707) (lf 6789194534027151147028) (lf 1335443)) (node (lf 2617548835) (lf 1135002772669693998) (lf 2617548835) (lf 2617548835)) (node (lf 17114325167) (lf 1144001175226941470) (lf 17114325167) (lf 17114325167)) (node (lf 843875) (lf 1022399588717477908) (lf 843875) (lf 843875))) (node (node (lf 13624270987) (lf 3375413) (lf 1153022670817132582) (lf 13624270987)) (node (lf 11745468587) (lf 1035940073407561804) (lf 11745468587) (lf 11745468587)) (node (lf 14027399365) (lf 95663954591790) (lf 14027399365) (lf 14027399365)) (node (lf 811051) (lf 1022438072698765348) (lf 811051) (lf 811051))) (node (node (lf 12013723795) (lf 3424615) (lf 12013723795) (lf 12013723795)) (node (lf 35737416622125) (lf 1144052852743716988) (lf 35737416622125) (lf 35737416622125)) (node (lf 1071971074416656582) (lf 9298185936127558189114) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 17248690353) (lf 140752723607612) (lf 17248690353) (lf 17248690353))) (node (node (lf 4093878299) (lf 9060483100) (lf 4093878299) (lf 4093878299)) (node (lf 34638576050203) (lf 139646432968732) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526963769431) (lf 1144031961552781398) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023639) (lf 6789194529629104635916) (lf 2023639) (lf 2023639)))) (node (node (node (lf 319495) (lf 3260687) (lf 1153025968144105492) (lf 319495)) (node (lf 95119098552483) (lf 126452897726516) (lf 95119098552483) (lf 95119098552483)) (node (lf 13356277955) (lf 1144001175227154462) (lf 13356277955) (lf 13356277955)) (node (lf 128108474179749) (lf 1044959918052671508) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 918828891447050372) (lf 3195197) (lf 1153042462697816112) (lf 918828891447050372)) (node (lf 90671650296583557193433100) (lf 1026938371710943318) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893197963) (lf 9372080992216517935150) (lf 13893197963) (lf 13893197963)) (node (lf 1663147) (lf 140752723427366) (lf 1663147) (lf 1663147))) (node (node (lf 84023517438318590189256710) (lf 3539315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1532083) (lf 94562295316508) (lf 1532083) (lf 1532083)) (node (lf 14027432137) (lf 125351037239360) (lf 14027432137) (lf 14027432137)) (node (lf 811059) (lf 140754334285892) (lf 811059) (lf 811059))) (node (node (lf 85837127663780156267462668) (lf 86870344597534) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 9224227823600260169882) (lf 1117010363385823260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 50033349713947) (lf 1144039658134208608) (lf 50033349713947) (lf 50033349713947)) (node (lf 141303956054201) (lf 8117423153333391573004) (lf 141303956054201) (lf 141303956054201)))) (node (node (node (lf 598033) (lf 3195163) (lf 7010609507207108591638) (lf 598033)) (node (lf 15503532199) (lf 1035930177802911802) (lf 15503532199) (lf 15503532199)) (node (lf 56630687899719) (lf 1144008871808237612) (lf 56630687899719) (lf 56630687899719)) (node (lf 8781695141208057757862) (lf 1044959918186889238) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7600842263877932630150) (lf 3211591) (lf 1153040264479834172) (lf 7600842263877932630150)) (node (lf 130304812884109) (lf 125351037239303) (lf 130304812884109) (lf 130304812884109)) (node (lf 114912724082829) (lf 1144031961552699444) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484301) (lf 846777891659677752) (lf 16980484301) (lf 16980484301))) (node (node (lf 3825410069) (lf 3359103) (lf 3825410069) (lf 3825410069)) (node (lf 12819308711) (lf 1135002771930857500) (lf 12819308711) (lf 12819308711)) (node (lf 14832836805) (lf 1117004865827717196) (lf 14832836805) (lf 14832836805)) (node (lf 1859763) (lf 1044959922616074328) (lf 1859763) (lf 1859763))) (node (node (lf 34636696838159) (lf 783720902088310828) (lf 34636696838159) (lf 34636696838159)) (node (lf 68723839311917) (lf 1117019159478976540) (lf 68723839311917) (lf 68723839311917)) (node (lf 16913244364) (lf 1022407284762116108) (lf 16913244364) (lf 16913244364)) (node (lf 14020088513050675347516) (lf 1153003977508569102) (lf 14020088513050675347516) (lf 14020088513050675347516))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249067261) (lf 7010438369321756573716) (lf 77978150488493595035746308)) (node (lf 4362313745) (lf 918829990421299246) (lf 4362313745) (lf 4362313745)) (node (lf 34638576082975) (lf 7600896314765679738910) (lf 34638576082975) (lf 34638576082975)) (node (lf 8523472927) (lf 1022413881966198798) (lf 8523472927) (lf 8523472927))) (node (node (lf 7379454317793767374980) (lf 3506473) (lf 7231916400593078714404) (lf 7379454317793767374980)) (node (lf 15637749927) (lf 136348368306240) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 1135001672419639340) (lf 5973286983) (lf 5973286983)) (node (lf 15638241481) (lf 140752723329050) (lf 15638241481) (lf 15638241481))) (node (node (lf 1204243) (lf 3473755) (lf 1204243) (lf 1204243)) (node (lf 131403519221903) (lf 1144039658604183652) (lf 131403519221903) (lf 131403519221903)) (node (lf 44535523106831) (lf 9371864826031473524794) (lf 44535523106831) (lf 44535523106831)) (node (lf 16040927441) (lf 936852083230507068) (lf 16040927441) (lf 16040927441))) (node (node (lf 85232590831888008332066826) (lf 9060122652) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 66524816023605) (lf 1116994970222805020) (lf 66524816023605) (lf 66524816023605)) (node (lf 119311441748119) (lf 1144027563506270286) (lf 119311441748119) (lf 119311441748119)) (node (lf 8523800679) (lf 1153002877862707212) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 1089541) (lf 3260681) (lf 1153018271562596372) (lf 1089541)) (node (lf 11476967587) (lf 102263641554996) (lf 11476967587) (lf 11476967587)) (node (lf 4362592317) (lf 927828390697353246) (lf 4362592317) (lf 4362592317)) (node (lf 1892579) (lf 1022413882368851988) (lf 1892579) (lf 1892579))) (node (node (lf 1155085) (lf 3178809) (lf 8560118009296671146032) (lf 1155085)) (node (lf 11745452195) (lf 113258623877198) (lf 11745452195) (lf 11745452195)) (node (lf 15638077641) (lf 7896134300734210031662) (lf 15638077641) (lf 15638077641)) (node (lf 1941731) (lf 1022413883576811558) (lf 1941731) (lf 1941731))) (node (node (lf 7748434236364146507923) (lf 3309929) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11215908654132681310224) (lf 837756396002066460) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1071971074416623758) (lf 112156629106752) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1153052362329948336) (lf 1022435875420307518) (lf 1153052362329948336) (lf 1153052362329948336))) (node (node (lf 51129237069845) (lf 126452763508764) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178115550791936065562) (lf 1035940071326973980) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691900407449987383320) (lf 125351037239386) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 13872496543863466164280) (lf 8117360102938608271372) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 1368199) (lf 3195157) (lf 1153049057888632852) (lf 1368199)) (node (lf 1026913085091496068) (lf 138547525812276) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 8338874188302428700867) (lf 1134993975838244894) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 9003056068993060733092) (lf 1022407285433204758) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 81604190059559036492267526) (lf 3350935) (lf 1153025970560024632) (lf 81604190059559036492267526)) (node (lf 90673421238059478307602444) (lf 1117010364258517078) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 51132458688581) (lf 1135009369000722484) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315693645) (lf 1022420481317765168) (lf 7315693645) (lf 7315693645))) (node (node (lf 10671562903) (lf 3424633) (lf 10671562903) (lf 10671562903)) (node (lf 12550824083) (lf 94564442800156) (lf 12550824083) (lf 12550824083)) (node (lf 6107619411) (lf 139646433230912) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 1022438074980466758) (lf 2056437) (lf 2056437))) (node (node (lf 4228112411) (lf 963857190736281630) (lf 4228112411) (lf 4228112411)) (node (lf 35738222026781) (lf 136347495645212) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057755) (lf 1135043453861691488) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445854497302812229816) (lf 1153035863212032012) (lf 9445854497302812229816) (lf 9445854497302812229816)))) (node (node (node (lf 79791760605869320014184452) (lf 3178785) (lf 1153029266813255702) (lf 79791760605869320014184452)) (node (lf 8486285992611741450374) (lf 1135009369739460666) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 98531217821732469624815622) (lf 9297996777246626889772) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 1022408385213284378) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1140973581) (lf 3342663) (lf 1153042463637340222) (lf 1140973581)) (node (lf 8707709976289488486540) (lf 126450683084807) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301381) (lf 126450683084852) (lf 121510062301381) (lf 121510062301381)) (node (lf 7449927759) (lf 1022425979412856888) (lf 7449927759) (lf 7449927759))) (node (node (lf 5973155865) (lf 3473791) (lf 5973155865) (lf 5973155865)) (node (lf 16577405095) (lf 112155286732828) (lf 16577405095) (lf 16577405095)) (node (lf 14564237461) (lf 1117004865827766348) (lf 14564237461) (lf 14564237461)) (node (lf 8389599349) (lf 140752723869788) (lf 8389599349) (lf 8389599349))) (node (node (lf 105014032031895) (lf 94566925991980) (lf 105014032031895) (lf 105014032031895)) (node (lf 68723570810909) (lf 1144050653250650140) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510305311) (lf 846753702403866636) (lf 6510305311) (lf 6510305311)) (node (lf 141304224719069) (lf 1153011674090078222) (lf 141304224719069) (lf 141304224719069))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 6936669407425293664276) (lf 1597573)) (node (lf 6510092305) (lf 95666437832750) (lf 6510092305) (lf 6510092305)) (node (lf 11732417495893935505438) (lf 927828389891932190) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 6510288977) (lf 1022424877082640398) (lf 6510288977) (lf 6510288977))) (node (node (lf 1812062219) (lf 3506477) (lf 1153024869706203172) (lf 1812062219)) (node (lf 12416589993) (lf 139646432968709) (lf 12416589993) (lf 12416589993)) (node (lf 7047028805) (lf 9371981911925203976236) (lf 7047028805) (lf 7047028805)) (node (lf 16712016073) (lf 846766896543399972) (lf 16712016073) (lf 16712016073))) (node (node (lf 1812127763) (lf 3162463) (lf 1812127763) (lf 1812127763)) (node (lf 131404458745999) (lf 1135033558861054054) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364581849158054887438) (lf 102261024571450) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 16040730801) (lf 1022435875286089788) (lf 16040730801) (lf 16040730801))) (node (node (lf 102815008776331) (lf 4295196679) (lf 102815008776331) (lf 102815008776331)) (node (lf 11511308765289616048152) (lf 113254932676636) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 135804116066455) (lf 117654187360342) (lf 135804116066455) (lf 135804116066455)) (node (lf 16712130791) (lf 6936669403027247153164) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 565253) (lf 3195149) (lf 8560117993903508357140) (lf 565253)) (node (lf 55528894275619) (lf 113258623778868) (lf 55528894275619) (lf 55528894275619)) (node (lf 35738222010417) (lf 9371873817837565493278) (lf 35738222010417) (lf 35738222010417)) (node (lf 59930430971941) (lf 1022421578950361108) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 81000834017446539126980612) (lf 3309881) (lf 8117423173124600873008) (lf 81000834017446539126980612)) (node (lf 12550758539) (lf 1117005966212005966) (lf 12550758539) (lf 12550758539)) (node (lf 5167996995) (lf 1035923578652721198) (lf 5167996995) (lf 5167996995)) (node (lf 1958115) (lf 1130506871703568422) (lf 1958115) (lf 1958115))) (node (node (lf 10182728842672787832836) (lf 3457387) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 11879702673) (lf 86867458637852) (lf 11879702673) (lf 11879702673)) (node (lf 12396644407632502292552) (lf 113256140750912) (lf 12396644407632502292552) (lf 12396644407632502292552)) (node (lf 958563) (lf 140754334236734) (lf 958563) (lf 958563))) (node (node (lf 4093878293) (lf 136347495137287) (lf 4093878293) (lf 4093878293)) (node (lf 103916399648939) (lf 963883575726948380) (lf 103916399648939) (lf 103916399648939)) (node (lf 136903762043081) (lf 1035953265466703962) (lf 136903762043081) (lf 136903762043081)) (node (lf 141303956299993) (lf 7969822179145682452492) (lf 141303956299993) (lf 141303956299993)))) (node (node (node (lf 204807) (lf 3326229) (lf 1153006177068728342) (lf 204807)) (node (lf 56628003282983) (lf 102263641604154) (lf 56628003282983) (lf 56628003282983)) (node (lf 97926681079912863791333380) (lf 9298194927933650157598) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 57731273252903) (lf 846759199962005526) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 96216999387275) (lf 3547567) (lf 7969849227131725791292) (lf 96216999387275)) (node (lf 103915460059277) (lf 1144031962157006934) (lf 103915460059277) (lf 103915460059277)) (node (lf 44535388872717) (lf 138546787123252) (lf 44535388872717) (lf 44535388872717)) (node (lf 7315497005) (lf 1022435874480783408) (lf 7315497005) (lf 7315497005))) (node (node (lf 14429708439) (lf 3219847) (lf 14429708439) (lf 14429708439)) (node (lf 33538661720085) (lf 1144008871808172060) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134467) (lf 1144039658134208576) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 1022435876628267088) (lf 2056439) (lf 2056439))) (node (node (lf 253975) (lf 86870344859678) (lf 253975) (lf 253975)) (node (lf 68723570860085) (lf 126450683084828) (lf 68723570860085) (lf 68723570860085)) (node (lf 68725718605853) (lf 9372063007504822370404) (lf 68725718605853) (lf 68725718605853)) (node (lf 1040507) (lf 5534689832924518449166) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1384583) (lf 3326241) (lf 8117360110635189665818) (lf 1384583)) (node (lf 3825541159) (lf 113258623778880) (lf 3825541159) (lf 3825541159)) (node (lf 118211393151171) (lf 1135001672419377196) (lf 118211393151171) (lf 118211393151171)) (node (lf 66527500754985) (lf 1022420479841370138) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 139277) (lf 3178833) (lf 1153042464845299792) (lf 139277)) (node (lf 34637904994343) (lf 138547525812320) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306155323533) (lf 1117018059967332404) (lf 130306155323533) (lf 130306155323533)) (node (lf 7449731119) (lf 1130524465097834552) (lf 7449731119) (lf 7449731119))) (node (node (lf 12416393365) (lf 8925904903) (lf 12416393365) (lf 12416393365)) (node (lf 12013854871) (lf 125351036878876) (lf 12013854871) (lf 12013854871)) (node (lf 16443285653) (lf 9371981929517390020684) (lf 16443285653) (lf 16443285653)) (node (lf 8389566517) (lf 5460875833932270125068) (lf 8389566517) (lf 8389566517))) (node (node (lf 87421510402190) (lf 94566926204972) (lf 87421510402190) (lf 87421510402190)) (node (lf 12685099180) (lf 783713200876404766) (lf 12685099180) (lf 12685099180)) (node (lf 8523620431) (lf 1022425976460066828) (lf 8523620431) (lf 8523620431)) (node (lf 9445872513900345131196) (lf 7231952417295469838350) (lf 9445872513900345131196) (lf 9445872513900345131196)))))))
set_option maxRecDepth 524288 in
private def p38959 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b045388dbb15ca17fc2fd8d8f1b4614d42e0810d012d29c62e6872d0d4231d436586c10bea29c42e08a858c0e36b2538caff012e043430585351b2929b60af838c94bf10241c449f980aa015c1c645cd946e31d43b3875f0d821d5c39987310faa489414f81150b9a297c04b915700b219b44fc8b208b9b173452fc045008e3df475a86411e9d28561f183df13e117363be86d5022a1d5c3af87d5053e0cb4912862d012e455c2e686c10ece1d7c33680590efa1b543ab87d507261f9c3ed87e913f229c459283d9081e111c8dc87ee93f33df4768865f1eb9173636087670ebe455c336829f012e01643f48a5f1526173419d89f907c6100464d45cd8fce2a943cb86f5150a1fa452f87db142a10641568a3b07be0d1c1d888c9118e251c4ac893f12961acc2e68752946f31d43b3875f0d821fa43ab921519aa29b434a87330e6219443ea829f022a011c04b915700b219b46808a3714be2a4c64d83df147528de3f48f3107d60f6451b4d018d821d9c3af866d00b21fa45908a77153a326c1e98a5699373cac75f865f1e2929b663a86c11a0229b414f86a10e6531d63af86c10eae1a7c3988b13896a1f4a536ccd5242a29b464d8d5d0fd23cc4589834318e9326e5368cd5242a1b3436087e90e6e35747988b1302260bdc63acd0f07c631f2589ca8d151e025a536d21514da3cc42218eec94db335490a87e916263cc41f783d918ea29b4535920c9627335490a87e91a5e2c4458980970686326c913c3d51e61340690a8f311e0a11047988d010fd2343a680cd5d07ca2e9a66ec9b5012d335690a87e9244a3cc434a8cd51a5e34041e98d5c99ab1a5466e83eb07b23352912c75f0eae1f4c0c187d499bb33741ef8d0ea447188c7b55221809a218c0a74da18bea368290fc5c50fad48765768af1012d486e4418832a43316dc41bc077106e243a90bd1670b0d48563f48402a41f483c41a5213894205d431485b70a8e4846486920f92a22402906c343012d482e029832aa4132c5c58d8096a40f043c04b510ba216111a902c183012d069e2dd85a4834b069c01481a4a407182c6c4520186761c1c193458b87220e24096817b02c1160e2c1875b0b1547fe22a844f0b0147f61ab8355233546863f38711234147ee3f387a50e12203247ec92311f947e625a91f783060a7c8fac115012d45163f1818f0bba45128f9c8df119947c64a38930a3031acc8c088c8a3df0cbc18451ed890a19aa8f5c96f118620263ef88090e960ec28f4d13912c1443e3f1840d0322443c1d986b12285443e206910ea3cf043407651e588e219828f1c29f075147862a48532a3bf12cc04b486d92ba21b28eec87d23b720dc03b51d990f622ee4a888ba917f248445f482f905e22628ebc6e50e6147563838736a3a724fc35951d18e06202a8e7c7a7101520a64148962a39b0d3c8c451cb905e25843f751c985721b428e3c0e90a6947162348504a3870acc8bf51c18ab216928dfc75d0ee216128dec971122546ee242910490231c0c40851b992c6259446d51b78e0a456a88dc7e9223546562119194a36b1e2c2c2517f8fd20d3c8bf51b38fd20d3c21183c88abb156c2ae8034a3631fa42158812a35f1fa421291008b531ebc0af83908b4716a43b185a2a35b1c1436851ab899e133401a51a98fbe1fb48d3d187234b1f7c3cb86f51011468e31b870b090a1eac3395191898e46428d0c4291019467e217880ca33b18dc31d8276927720bc49d86b292331acc4b08971127520ae4158918a337132c2648034a33300c40d1492f925e25d28cbc6390c7600d28cac7e9069e0f3a8c9c96911f3251c47c51918de6456a8c7c7df1011463631a87890dd2194a827d04f037a3f4a8c5c0e90572109c19351898f5e057c1c55187a2f225ba8c2c7710b5524be4ac892ea3070ab41835181928e24fa8bfc423078d45f60c183a8a2f7244c8bcc97112c145de4a388a4a2eb03cc0788029011605828b9c3a100ee22f441bc945106d45c62278488a2df0114148823504ad032602082e5019145b60b6811b027a08948b5c8570337257c43c4199833600340cc412b81fe0882094c12b02521dca8b4c7af02c144163d69104a2cf010c0bf8096a2cb18dc33386d0a2c708d41295161846a09528afc6350c7211aa8aec4a7095214128adc7e905661b428acc70b098e1b428abc057052a025a8aac12702fe05228a9c059095a025a8a8c1350345453e1759146a29b049c0a4514ba28e032c37982f2a2930ef40d0514780820322441c95f1105337634a8cdc91db25744765145876e450e3a885d0a2830444065513f896e025a89ec8fb0d6620ac4a0513b8e2614e289cc9711185081e0af8206a26f14f425e84e6a26b11fc01a51198c5a1e0436c9118a26715640af85a4a26318d4328512f90ca254442648dd8f5e1dca416c82d11b944b625887d2a2570d3c3b951298fe61aa41d851278c6a11a432c51258efe1b741fa87eea2471fa41a783c6a22f0ecc3a19116a24325cc88fc965118944761a383b0a2370d3c15c83c6a23309143245117876a1aa43f748ff9092257447f51158fbe1bf41548809127b1acc4b989651279444e2d7879522231dec1cb87b8a21f1f840c883b4a21b0cbc37e8413088e2024885c8d9221325c44b751078f16200a882c6370e1a09d4339510388a6123a880c7a91025) (ReplayFast.packedGroup 6 0x4602859c6410cb61e8c03c801f008e02243c387d30b76122c859865f21f548c61229230a483010c0208e3f037a37ea26ac6d70f0218b43f182ad068e0ec446188c912e2251c492893f0c861acc26c84d51c0148fe1a38360a05725ec8d24faba05606f47d5523d86c248ee4958947116548e6200909ea46f0d3c2109235880e0f1a919c041008a0cec15782f4a4631e0431686d9065e0aa41f38645245f0b44916c92912b2226a705c32f1c1548ae20182f8914325c44505225848a3a82907c27b1d993c5678a8076a3730c3c18a83cea28301dc78a80c09f03020c04383449ee703e4020804501fe3e027b5c70310193d7602080450e663d3e36282f49ce71c043364e53a2722362705c2a9060d2a9e5538a9a946f18d451b4ab1869e0e22553c7db15f928de3c286950ca11f6e10d89c08b9b1b342e687db008a010451b8e0b0082011c36585091ca62ac251bce730fb6010402385cd0d1e28dc36586d50efa3d3c2848041008e1f9c5538e5315652a9e02080470fd2394c5578a61154e2aa420785d723513d3e3ed8041008a17343668e0a9ce71f6c02080450b9a1b347398e0b8e5a0bd43968e0a9e7f16ec2d04e0b8fce382c50589ff93fe17d45004e0b808201147054eb5928e24aa705ceed1d6a0b1c7054f05954e17d45544e738fb6010402386cb0a1201040238a7d1ca73dac7a784df1c15198637a866098eb240c4a2887c906b254441a8076945f241c11188d710fd28762a28849a41e01da3edd14118ea173435086c10fb61cdc51b8a2f143a1a3c31e8f6b1ee61f4442480970b8205f40c08e53244a3d7424a803b1ce6013478281731ed6041c360873723720b0c19d8f3f045a48ac75a828506ba486e03b921b048d48ae3b5875f22de0e32913c92912b2259a8dcc7e92371489678287e9091600cc79f833b23731004798844123c93cfe3b5875f04ee0e32424cf0502e63dac08383430222043419f8e0b1c5a026c0258f3f01b221244ae887724461fa4114822307e210147984f3f8fce1fa40e881e1086a3cfa7b9cf6b020e1ec47b984a102ea18a42a28901121b254448685b6a2831d5c3af8c750b9a1a8436087db0e6e287434787b10a223dac08392270fae3dcc0ba862922821234912810d237145067b58f73094214443b4875f0b1a16d448689511202151c8a092250b4e0434914c17b012d4506269848922e200b47a784df2282382a913cf6b244e170404b810d0a3638b2913cf6b0a22123428a8f5ca4070c4413b4d95921221864ae8860943b1b04365805300b214cc6ca87d1143a4894901494992ca25243a952259ed63d7428b8e2ca4071da402a80590ebe169c55a8f730b263d7250ec0551ce51f6e2e68c750fb628728f2cd2f18e20f7c6344d2f87c60fd46684a1d8ebe1d5c69787d70e5a1a8450e91b9874e025a768c22314e329c44324a1d9ee63bb43b4875f0d9a1b0402a805300ae01647398e2d1da20c947ae85a70602164c50e4f799ef204fc485885792be215a3edcc75146e17345178d2f0e5a1a3c33a87b100f603d4089854d0aa21f6a7bec3df18e53de624e85b68fb73bb470587db0bde3de2795c07701763c5657f88328fb73dcc0ba877d0daa18b43ed87690eae174c31281c50b0211648b886431eba24a424b89590b6e259c48687ef12a2110c6cec87b045534be6ce854d0b7634ba75fc17322e53a8e19b80d7115a24844284d9d8fa21a842e280971b2b015c02a875f0ed60e326c7c119029d34be3f38d2f1b1336242f885f30bea362a6c4cd891b2e18146d74d898c0e182c6c34d2f8fce34bc6de8d5d9b1a18446cf4d2f8fce3404687cda50bf23642680c5fb0bfe361256dcd5714af35243038d44945f17343508c750ed61d7c3608a2f0e6e2b6c4fc875f0eae1f5c52b854d19ab171404b4a578ebe1d5c3eb85bb14ad32c645d88a8950b376c41fca851b75066e0cd883e88df11bc8b94cad891614e256dc6c1145e1cdc2e686a118ea1b3456d840919aa0e9c04b810f064e1f9c3f48cb11a6a32b42098d129963340420c840f19613406667840b1acd3356204876b0ebe2b9602a805707212b6e2e686a118ea2b941d38ada98db0fa41f68c6c95cb1b0451787370a9a17343e88f3f06e21da43af85a514ad2b6e3e887e70ed21d7c04b915300aa2b9459885a70c0e2b6a64dc781129725644a58752964325444864ac190ee2a764ae88489527088c53bc90d14e3254443d4a578fce295c6e48d9d0c0a36d252bca572406368a517c5cd146e31d43af875714e21f5c1d38a2e94af17ec3088d94945f1a843af87570fae335439687690d961b04517833f012e454c02a85a7152528be350868f0ebe1d5c3eb8cd50e5a19d431687db0ed21d7c36586c10fd2326c04b915300aa014c53b8b21145e2a7452b85a70a661bd43cb8413055a0f4c1a38adb15820ec48f291f11191326e31e87e90686100412d8c9b1a2631dc66b824507ce3a8a64dc7e90802340463f8cdf07b6326a680c7e90802489c63683d31e61335631e87e70fd234d459883a7012e0d0c6b38ca307aa100412d8d09193709147514a718b9a1cb435087e714e2376c3f38dc90d961b042f985f11b3a36d429785350b8204348a94aff92be20fa549ca930c0e182c56d8d89012e043429a4a9395ca368c04b8611021a14d46c74a718b9a1cb43508c750d96)) (q (ReplayFast.packedGroup 6 0x27d44fb89ef140a1c0c1ec82ad068e102c37c86d1076212ec8c0489b8106021c1a286d50c5a1dfc1a784d7122626041fa82451432284c54886fd05521e5c53f8409246a1b1439986750c8a2494494897112b224b444d866305fe0b4253fc0452142108c8464a19808a426c197843d234e28924c0c77f13ee27bc50283eb0826469a49fc68f12571c0439949138106021c1a28045154228c4505832f048a426a26bc4251ed50c0e55385cd0f62135c18189131256491c509841914b924ae36a862d0efe1f7402080471256284c52e86fd07be0ab41a383b1118623244b88947124a258449f924b0c9124ae16186d50c5a1dfc3ee8043008200dc022804707d64934851902d1f5a1fbc0b680ff037a25a44b1894712ca24ac46d86450cea127c7ae832d088e0e543448935126e25444908841107202ec00280769227173455384d706061e8c4c08f6b154228c453c83eb0816244a4c0c5cd154e135c18186d50c5a1dfc3ee8083006e006403c87b1081228644c08a131542297421883df055a0d1c07583b11ee6230c4b88925115e1924322836106ca127c0b7828d22e5286620485cd154e135c18187a30106010c020801b003201e402283eb122610c407581a3080641e48148ff524a6490a489c6d50c5a1dfc3ee8a3114f20ab41a383b1118625c449288af0c8a0d8433a839324ad0c0e36a862d0f461dfc3ee804100f200740228087069e0acc17c83d10f920f3c0c2830314fe284c4ce8a19083a273c54185df0fea25a44b38961128e25644b8892b1162244c32286070cea2a042d4918904ee0e4c380866b22ca0d8425d914294ff010c0208045214240b47d68413037a263a181c34f079e3dac36a862d0fba020c00c8079003a01140438aa11462270c50c841113d62b9c2ef87f512d2251c495893f0c8a19d453f82770e0219ac8b287310a4212ec0778ac31fee1bfc18186b294ff0e440fa8ff7060a423a50cc043008201147d547c98106006403c8423077a03ac0218041008a40b47fb8fad248a41ea26bcaa70daa18b43d1877f0fba010402385cd1fba3dac50c8aa114261bf43e48a5d07be0ab41a384190762230c4648971128e258449f87f50d66174c25d850d14fa136c26b8fcc8f931b543d187dd008201e400e8045010e0d3c15983cf078e0bd40c283d1133a29fc34787190e5a09dc8ad9255071212ec3fa87c912c21dcc4b88555122617445414a7f869e284c03c801d010e3f4420e89cf1506181c54085a904ee1c0433584850c1629fa50cc7a31ed61b543bf87dd07d646a450c90490d1e2c8c5128a6f08261bf487ac2ad21bb1fbc8bc91eaa0930fac3ee80472092491c87a50499eba0cb47b58047146229e4205924f05b243748714a198f463dac021804114321a3c5918a25136e104c8274a198566011c82490f508262894380866b1ce645943988521143e182c50c50f5a1f2190487a504985660d3c1e78f6b0106006403c801f01122c8c518904913861c0433591651fa21cc4290841101de121c4f591cb82be08128d4c3eb0f463dac36a877f239649345188a792352102c7ae867521f549368d392478826103c50851a987d61b5431687dd008e28c453c840b235243ec16c90dd8c8243728e5c08700f2007432d82770daa1e8c3ee8041008a0d3c15983cf07120bd40c291b7138641243e487190ee6456c2aa84bb15ce177c3fa917b0ba146de1a7808700f2007432d8277234e104c20a89cb0b52413650d8607143d41260c2834f0daa1f7451889c31fa210444f585a915ba2b9c2ab85df0fea25844b889130ba2181425d91b715853f4602180412092190482681bd1fa141260218041008e41240de8fcc9fbb2a9c36a877f0fba10247ee868f248e289454883eb249a472c537524d8d1e108c4f38209136d491e7ee867508122a9c36a862d0efe1f740208047248e284c37c893114ba0f7c1568347249a0ec2498c6750daa18b43ee80830082006403c80450566109421182f505f22a8407589cf0e321cb41e88797133a49543fa8969128e24c4330846d0c2e14dc53f52558082011c2e985e70a1e29f2923cfdd0cea102455386d50f461dfc2e683eb234e491c8e890faa4a706ac0de8f9ea1f71b54316877f0fba01040238a7921f628c41568347076212ec4618971124a258432187f50ba6135c2868ab2a48f109482bc423248d3f763d18aa71fba496492a86411eba0cb420486d500860fac3bf87dd24a6415a92ac7a324aa49665488e7306de495e3c387d4a3970ab41a383b12396230a92acf5d065a102436a8043008e0fac3bf87dd20a2494e3f7835d24a325b44168446a49f29e45918a31055a0d1c1d887010cd639cc8b288c90e62148412e89471586229437f8306a48b06cc921c1d513113f762048aa70daa18b43bf87dd0082011c9228fdd2486297450983df055a0d1c1d886f9249b230c4648971128e24944b0893f0c86492e3fa86b30ba6135c25d92498a1a29f2921caa707d6100c87951a78fba469c3f751a98082011c87d84bb0da21c1438f8ac30a12490a7eec4090daa020c020801900f20114159842508460be407583bd1fba2a84846c9cf0c062a1a7eec77f008601049238fdd20ae404c8d4908d037a075430e8b40a48f27ac10489c2a48b021c03c801d0cb609dc8595243897a2aca87dca7914620ab41a383b10df2) (q (ReplayFast.packedGroup 6 0x3b602980ec819b010406640d180820342329c6350ca5195e31a86568ce318dc338466f8c6e19ba336c6370cd919ae31b866a84a70114129425b808a096a12bc04504ad0966022825888d7011c23543c78fd20f1a1e4c7e907910f2e3f483ca879b1fa41e651258fba449232ac6350ca9196631a865890071f9440147ff8fca1ffa3fec7e50ff94476029911ca1471f748514025808a009251bc6e1146d46de3739232a33b015c8ce515f808e457a40fc81f002d02be07580ad015e1b428d4c48b0c7211543b951a18ee604dc05a51818abe158401a40b58d9202d27bcc171007e3de205ac6c7016a465a8bcd0d3088a42f288ec10f0a4644728a1c453091144b63ac87610fa5447605780eca1f70ae42108326a1f3014c02b8324943318dc13a8a18a1eb1e1434a87d2a1bb1b6412282d0a1670d3c21185a8a1471f843ef8dc8a11b1e8438286370d1e47b283dc63b0d92095c17a50798f0e487a82bc34312dd2a061d38a808ca31e148968650a09742040d68fb8a0931e843c385bb0fad32b601684cf195940ae2ac8586a0533f3c0de904a9feb133c07380b49fbb06ac0de8fa09fa305f40bd87d69f9b1e1c2b487729ed71c14263853495030e9404b4a258f461a841d287d4804b01fc0128256940b008401181a2939b27346168d5504162eb24e6c9cd041208445f149cd98ae086c5a349718e0a152439b496f8e0a153439b49638f460e9c0ab838a919b233446f902a92630ab4489c4190dfa23163ee90dc918705bc8b9482f905e230a459c62d124a22bc32283610cea0e4c3ea489d8efa1b543f7c7dd0fdd0b0631b8a1881ab0acc17a407981aa01e451c41e78f3a3daa03cc0d5008e28dc5248aa700f248cc16088b30fba1b543be87ef12c225c44b78aa7113a01e491982c11166035451a8401081e43943d181e6913b01e406a85cd113922ce1f783d913e92296929901e913b1c1c52c879d233d0b063d18aa70b9a01e406a889d14b20ae445287dd008e28dc524877d0daa1fbc4b0897112de48cc0f3834f2469079e20491a5149a18dc0f340d580f248cc5538047146e01141608a8d13ee0fd412280d5247122763ce91a0858301e49198aa707d60b0406a84011e5d0c2e20a91a685832a9c03c92330b9a035420083eb24661c1c0238a370f46467c160830b162e29ac3e4c40f21c90c2e1f580450616427c8728245081e27d226bc8b30623251c44e42c187d61dfc9198047146e10240f382c107d61dfc02286d50616469c84f824514090c2e022891314150b0658b8fcd1405079e383868f0cda0c4449f40d580f20ae491985cd246d01e65538047146e173406a807903ce28e43b0830b1fba29620f3c07901aa2a9c0238a370b9a079c3bf87610fba2a345098a5d0daa0f7c16087f512c225c44618fab081210647b58aa085831db43ac8043008e174c2c441e7954e1dfc03c80d50ec218dc0238a370b9a0fac0f38a23144a1b549268a311ed610c44e582111441079e55383eb00f203543b08637008e28dc02285cd03ce3dac1608b2314f2102c7528f33162e190487d42c188263cf20f3c0d50d9201140208079154e0fac0f3840105ea0cb43bf87dd008e28dc02184091ca23acc1ae844711b625944b188c50fde3eac36a8a6a83cf1afc3b686c90eb2020c0218041008a011c04382f905820d1439987d10b0d01e60f38a3903ce03542e687c90ede1d8426b8aa1142601e4043919d133a490420e89cf0b52226e540860715051f260f38423139e0064041807901d62a9c0238a37151a1df406a86371522021c8ce87610d921d6402080450b9a226c49882f90faa1f241b890b31cde076c71441e781aa1d843648637154e17340f389cc914b010402288a4939b011c51b8041008a135c5248a0f149a296436a877d0826469c452c3d107de0be44f842c18086011471e8ea106ba3bc20f3caa707d61dfc06a87610c6e011c51b85cd09ae0b040f384090826288c51286d5236d079e0228eb3008639441ae8f0307d63cbc3bf86370106006403c8f3d08460ef41b880eb1d2e39c471581e713ca3f444f342c180f2021c8ce87610d7e1b1c364876f0c6e007c0448a311386415c1c883cf248210444f585a903ea2b742458ae70a72181456140d5954e011c51b85cd05823fd406a8a390617491c3ee8a49141e28d436a877d0dfa0f6487a40d594723fd43ee8047146e020c0208079003e011404380890f460d3c5248a0f0daa1df420986fd2052293434787010cda24fc335873104ba0cb41a282b322b60be429083d1090e28fc3f7896912c6251c4b288a511b60c2c22380d5072627342119188a0533fd45078413008e28dc524877d0daa469c1f889929feb1e8c52c8a391fbb3dac21889cd042229127e8c6d5234d1fc63ee87f09f570ab488e4a198d1e1e7c739498185b21b42160c7a3154e1f740238a370b9a0b045468a2307d6260458b84131f5628645354fcd8dba469c5844fab8dfa011c51b82ad068e0ec446488cd128e237c452897b234a2c243478e73127e29fe12e832d060d286602180411362413c211820913c926067b58431060727941088aec85831e8c553877f0106010c0208045010e173436a8303068a24fc44d8401058226041fa824514323ea4496d029037a2672160c6d50c5a011416083f51227091484f42c1803a006416087dd1416) (ReplayFast.packedGroup 6 0xdbc7395303823e0532980c17f0751430e04f80d88a87128424d90c28a7f14fc0378542a5ff1eb433952fd8dfa0ab446252fb89423d9a97cc08b07514bde4438832a5eb086c5f652f39bb219dc6e752f1a3021692497c797234a24bc33052ef8ee21692976c5ed10390c261568308a253129c89452eb845e091a974c2e304a94b9e727835f1d614b961ea83e116e931c663883d307b60f745a74c71a5ca2d341f48c70a5cb0fcc1f38b889b4336c46d08da6a3cb0c54086834492af47944ab83d907d6319a971c3ef16e94b861fb83eb169d4b7e02380410a114b761fc86dd0fe54b6e3f4834f11b94b663ae83cca5870d3c9615187a30e1fc296bc70b04e619ca96ac85710c54b4e05281a2a5a3042c06852cf91620d8a966c28723b54b2e3bb87f0a5930d3c21283c8a58f210c42d52c5868e0f4c1d952c388424b0615c83cea57f130427452bd8de20ff43ff52bb84ea0e4295cc6db0fe54ade0968160a56b1ea4212880ca5671bc43ff52b18e161eac242866aa55f09143c08644a55b0f7c4a249518f521c444a852ab8f061f5a954c35104ed4a9e15782f6a54b0abc19352a3855e1b42950c24506c14a7e1e08772a53b46ac36852798e1649e294cc77f0dba4a6294dc0a3006949a63bf9268a5330fd43fa529787ee1dfc3f848d191a2216409e51dda3ba088294ac83510994a4e047846aa52316142c1878d08d532c66588338a51f061c1d9528d877a0692176c2ed0da14a2e42b8830a5130f5415583b4a50f24a446352858962171a941c6d50efa1fb2940c0ad01e549fe15e927d857e157293dc0a7228d49e6242852ea4ef1e94384880aa4eb1b741f787eea4e7461c3f752718472094a937c10f064d49b62278486a4d715642c040df8576037c1935169825a45a2934c3f70fe9499e22e88eb00ed499637487890ff91a6e25584ad0fa5194634d8650a4c70ae419552138dd2484a930c0ab01d5497e3c1916309721f5a92ec7870b861f5a92dc82912a949660c185c6a4af1de433b87b6a4ab20cc4498262a49f00c4926c17f0291492e15c83c6a48b0d1c1d95243815603ca91cc129029148de41988ad066d48d6471845ca4672084425521f90c2209a909c7892261471637591c4a40702ac07652018f3a202a8f6c711239d474e2f086db0fd946e6375878d08d244c28cfd1e9076945d638791cea2db1bbc2f687fca2c71e0c3ea5151906622b419c514b8daa1fd28a4c5af0f694516387880aa283043407845318d8614c2894c44f0915445e33b87b491671e044594ea381f63a8a886c039228141ee3ee9128815f014c0574fdd8c6a41ea656c02119593eae26091448b172b942c54d8f835645b2697c04522c52596020914a92bf1f7488b495d8fbe4432328c6350ca12566083921292af0fbc69749518fce467a4a7c1c11fb925363f491b8928f06fc92949458fc63eaa4a1c04d1b1d198631786609283015c901493980aa45d249ac0a52291249e0529150876b1f8c1da46438c5a190a09ec03b0279092601e8248849700f41254247807a091a22fc03f08bd117601f845c88c300fc23040bf807202fa05dc039017502f601c80bc818300e40604151809a05420a7c04d029d0556026815482a701340a9414d809a05320a0c03b0281035e02580d681b7012c06d40d98096036206ec04b01b90996027826484cf013c1334263809e098a135c04f04d5051601d8144849b00f41264269809e09a20a1c03b028504fe01d813e88eb014423a447780a211da239c05108e511ee028847a88f3014423c46638c5e198a491c965124d20964a2882491cf25144734891928a2242442c9451109210e4a2884291572514455484f928a213a481c945120523ce4a288f29047254441148f192a224d2472c95111c9223e4a8888e90cb2544432485992a2216246fc95111e122d646f88b490eb237c43a48fb924623ea49bc94723a524a64ac895691632564458491d92b224a246bc8d7123923ae46b88ea9243235c49c491191ae2442483c8d7120d23de46b88f6923f248449b48d592422352456c9211159224e4908892910f2484443482192be2082471c95f11c5233e4af88ce90df257c437481f92ba207a44bc95d123d222e4ae888a8ea7253c3a9483b929a1d4a359c9430d6520e64a086b2851f225c1474077907601da419c83900ed20c64198076904f20c403b4017904e005a412c825002d208e41180169043208400b43b18fc60ec21dcc7e307710ece3f183b2876f1f8c1db47ed8fba1fb23fac7dd0fe91fce3ee87f28ba31f842e846458c5a1912323c62d0c8d19263168648a28701648a150578dce415a0f3c7e703cd479e02991e69ce718dc7394f6b8a923daa4b8c6e512e117363f285cca3d70abc90048118fce20428e8c7e723a1473e3f391cea2d301548b440c982220322883c7e5220d45c602c9170a3171c4c8c55161852245828aac04322a94536021914ca29f02948a7427780ae09da245c0590915123e02c848e89130164244448780b2121a246c0590919440e02c9102901f1f9c407480d8fce2032405c7e71015204e3f38812a2031f9c8804255808a09521e7c7e9079d20063f28800819f010406740cb8082032a11dc63b0475115e31c84568293010c0a440ef80a603ba079c05301e519ce31b867282c301540b040f180a603c2075c05301d5)))) (q (q (ReplayFast.packedGroup 6 0x3fe63b687590b093fde74a8f75038207147278e071fcb049c716c0a5232d2c3e3fd8e970ff633f41a38d570f860f4458792c5087a10ec7748f0305ca455468dce09037a3942587c5d30c6a373c67e87810ec21d6446388b1161e0d8c1c987d70ae63942587c8cb1056232447c86351b9e1db43ac8139037a45b46de8d7b0dae130427485d108b2155c2c385bb1b5d294e1048c589457082462a48c1831e36e23e1c3fd1a4e354c5f08cf90c6e37443b087c3106e37648d289731b72447c0c792c4906f205c8e847c38812102c2078cc11bb21c4488046698f12200a2cfc70f2201167630385f51a3904be68d85fb1a3d018602680611fdd018e41b85b080c30144027900d1ff2167433286670cd22c3c03087d30f861f52030ce2b1c5a013c7fc8051201a16743348b0f0cca04bc030900f06fe09bc9a691310cae1bb46974061825e18f40278ff906ea400c028900d0b3a1994809865b00be018c03087b30d0e24844608381074240248fd859e825f013c7fc8375200638ac7168051201a16743348b0f025e1994809916f1fee28ac80787b314a64f6c1ae81491fc928ae0278ff922de3fdc7158e2d00a240342ce8669161e1994809837f0ee64d342b38a2a961f0144806804f1ff2167433290130cd238b4715875d0f1a0dd48b790031fee4f8c807934d0af228ae8058a2b1fc916760278ff900a2403402a8e2d1c560e141bf837520062c3c2cc859d2092403c3c6916f24ba3fdc9f19012961f400c0278ff900a24034894900b161e1e1c3c6916f1fee497480993e30c82403c525857927c1497614b93e4961f014480691292006013c7fc8e2d2352025425584ad24ba403c58793e9a2de34bc9f3c6ed22612c3e809900b1fee195c58753e5895a1a8a9f1c78d0f0e2c3c3d9900b14a615fc9f0c35d1fc94f7e0928148961f1ecc3208b0e9657239c4874a2b86ba1904525459f809e3fe4028900d0cca09d480987b31656104c515459d8b3a167c3b953dd90f608a29edc17902f63f941ae9002a2db1e2c8b653d98222451a1e3c355057a0f1a9ebc659053a44c29eac18122991c9e08881150a111c7e393871f0da14e869e993a116e14f4e38191aea7a3205c8e753a1a7422da29e7c5bb0fa54ed6160893f279a0a4c9da53cd8e021a3c39853cb8b0e14042c253c98dc61cee3c587fe8e731cec35a8738a56b205c95a53c78e064ad29e2d25b0f69367641a8d9ca2571e8c89546ef8dde4f0e2f69106a7831e1c9dfc55925b5456631b9158a2571fa489553bda3e625ec8c751278f1a449a9ddc8170ffd4e7e36c8397048a4e7a9dcc84101754ede57f88a6a76b04541a253b3a31e1ab41d8523f872e48fa9d8c7a923a1473e38191cea75f0e5c1a3894912aa1eda9d1d3a316d14e9e259846aa7474e8c9d38b6ea7474e8c5b68b6527422dc440a81e708624eb61088b32a757205c3fe4e539ca6111a9d4c2ab07614e9e3bf8b60a74b11a451b53a38ef62d829d0c5f516cd49f63b8938324fa0f32984d30912e94e7e322939b0f6d4e762ac85c6a737248c4aa5399a212463a9cbc77f07be1fba9cac6a100f2025a3e3c7c70f821dca9c9c30504c54e4607c844103aa08829c7c35d048d1f0e3e887c306ea19b2097c131025e1dca9c6c0a30216451c065932301d64e2e263871326b54e263868322a70f05f42cc81608a1f1ad436185088a0f143c35d8506a70b140c27a86d0945f041c5178540a7070d5415e83cca70304f49bfc39d26fb22fc42e53578926112c09f935708b90c7618e935a84cb197c132537b820e21ec48082230a8207442889322908703fc01c816d028a216c42191db000a02f29bcc8611116053413181d105fa03aa9bbc0ff0072013408c883126eb215c9b853738d7a1b3c2854723837a030238bc7230e2e1b429b8c1bd027d4dbe08d81ab027d4dae3e884b90d464dac32c536d91c6215c03a8071027e051400a824308c14dae3e886e10d4514de47b886a8a6314c429b53698e12204a199c833115a0cca9b3c45d11d6211a9b2c0910b8d4d8e3d48431101d4d8604585c6a6bf05340098262a6bb1ad4361850aa6b71bcc951535989ee16129abc8eb10bd4d5624c8834a30b1ebc0af91850b514d4e3d6870d04ea19b29a8c4ef09fe1b421c7c285007a01340b491da870f0e3c3b28386a69f08bc035806d112622fc4438267073e19dc125534d8aca15d43b9534b8a4e03ba099c133014a0f040d4483ba3e220ea9a4c86502a14d1e0998772a68b046409f42398472095a9a1c07300de01d4123888710ba21149a0c13d267f003405d533b80e601bc007801326754cf61bc836d0ee54cee05d92c7027d4ce62ac93378f5e169299ac0a501954cce05881a2a6631a34244532f8136036405e8aff10954cb66ab8d390bc2359a995c13d25aa053a994c3530069036e04d80da90e3047c0cb814f10ca21c2993c89304d14c960cb886d10794c8e051810b01d9202688491391011236e46d88d9223e442440453218ede1d841c6531f8fc64c7449b88c912ee202298ec7470e9e4c6e8c79319a2420ec289ad18125e216840ad9134a62f0a6412b531585360952989c7a307114c462ed85df17654c3e0ed81672186047c4268865029d4c36117824b04ce18f432d86a2a3bf011c8ef530b99be31fc1ed8d12a61324a43db53078bf6181c6db530586e6) (ReplayFast.packedGroup 6 0x188c7b4411d8b96055c3fd85bf07fa1bc408e4be98106023408981151fb926de589899b89722fba4cbc91f1065047610d811c8cbb044c39b421f86020cca08ec3d1023a1a7c3508be919ba0cb4172834306761cb410f863b0c6e09dc3b08759250a265c4cd89b71376358432e49978ec21d644c989971ac218fa942c7610eb2263c4c8844d1ac32a047e8869b0fad266e1a38675055a102c37c83b109aa44e446c899b2642352e1c9844693371d84363875900aa3f448ef80970a12268a10fc63b0c6e09dc3b087591336266410f809699bb18d431d86a104ae1a7c35f86c90e6e0bd402084fd0226032c0108cdc97d31a8434f86bf0c6a26c44da8be90e6e3f740898cdd9502404a5f4c635136a18dc4d887610c761d641a1833b012e09dc10fcfd1074e4c8208ec3d10ec21afc364862b0c6a18dc3ac82c30faa1f4c398873307262a540c18573096a0cb417283430676113431f865d0df22fa42058945119245dc184821f023a26c466e421f9e76381c7278371043e08741088e6f0232053404d886315fe02ea5f4c99b13324f9208ec40b023919764db89bb012d18fe4c98997012d11364c78991012d04763c083470cf619e43f182ad0df2251446488c722ee22c4183830906c60d8402782610cba00ec0b6863f043e252c49b8831023a113405088208b97055c3fd85bf0c6a1bc42e58bab1a962fa26adc6f909a9352e31a863716da2e5c35184b9096e2fbe7b886291ed12e5e1a082a320252db635f86350c721cc43998f7b05c23acc3208f4d168b13dc54cc4af08d5172e0ab87fb0b7e086c2e54a9586820a8c39945cb8ec21afc2e58d65101a10c41058c2a8b9717d46a541578b7e0ff41e887590de20b0c3fe881b102e172c0ab8341152a17646a583d10436172a54ac2790c6a18dc770821b042a086419c8d6115322a546ad88a922a222ec33c83a11eea0a8c77e45cb8c5618d431b8bf717062e5c5d58be917de1f7c20783470f021e5c8d2897512e6252c88f8945258a2db45eb81910b962d142168f3882af1db43ac815707524c040c1858482af1db43ac821b041630ac9f7815702b2057c0a48585250a16224fcc7610ede27e27f2c0431fc94fbe3b0876f0c6e18ec1c5838d085a09da9f6ceb11c9e0d7478042a584da0a92587c5d91a991f0e7ba81b10382361c74a8e4f00fa45322dfc7c3161e206c2df53eba7d638140de8e4aa7d707040e28de8a7c307049f053e39e02111477253e19c724f6e0d881c1088a4f6a9eece9d0c823bd29edce37229a39e2920cefd088a3b82807d00f1c0a06f40d68e4b27aa3a42807c1c5036207046f693d51bd13fde31a86371a4633d45ee8dcb234a25cc88f92c5031e36da6c3cf7503623fda4b1c90f0b6d16fe4b185bf27c2361c17285bf12c61bc43b0900f22c6497c54592410ec21afc3b787590d421cdc08980971fa20e2a807ca8b05ca490435f87330e6e1a7c8075313906a4f726c3c6f10d7e4c4c5898d86a3f71d8435f86c70eda16848fd53138b7e258c3b0876f0de24f6c5729312a7b7490404683431fb94c4e9ed89630b7e4904364876f0c6e18ec37893e327ca4fac13b9312a7d71d848b185bf0ede0a5c98953e58306025c92ec29f24b94f8e92087610eb22a043eb53e1881e3cf29edc5bf0de20cec35f86c90c6a0bd48b78322a4832a1c4d5840f24814d360ae838ca4bb0a6c17a4a698226154a34dc7610ede18dc31d8091030609dc1c645bf8ec21afc3638aa914d2497c1b885bf0d362c4c8fdc52f1a3d361e34f873096271d843ac84b716251a6e3b087590d3516fe3b0876d0b7e1692656c61118712bd630b8d8695531d8435f86c70eda015402980590b5614e45668611157929a63ac86f10ffa20141fe87610d7e1b2431a86370c762aa421a8af50fae29a412b833b0e6e46dc17a84fd0226154c0658097014617046564af58c6a18ec1b783a504ae0cec35f86c905ea0c94020810b15012aa631a863b15522bd48fcc29b04ad2bd657a8aa90de21afc36482f50e6e0104807c11315012bd6554840912c60ff41e887610d7e1b1c3b686370c720cb41b8842d15ea04540868535091216ac68f500b82da0a049bb4d5d8f0219041b04d1f900a36246ae4af58c6e2a0400c801b15ea291451086f5128a23248bb830901a62bb60d481fe955310244b187590de21ff41e887610d8e1b2431a86370c76458c33a8a6904ae403c0208af515da29148db82f50dea288439684d525be2aa2534c76122c60a84809904914ad258e3ac86f10ffa0ff43b08d0d14ce29a48058c1b12c6347c8b1925f201e0a84809cf03088a3ba2807c7590ec21f5c35f8637201e3f7439b84fd0226154c04b80cb0b82039c656500f8ec218dc31d875912820d0c04b8fd12641347e5348a670ec21afc3ac8d1f0fa61cc48fc87329a3f1d843b687d106e216942ce8d1e92c70ff4378900b183629a45338d0d0ede3cf42098cab12c6403c35f86c923d60cec07083230e6e1ccc25b9156a01f1d843b7838b02b2465c07291eaa01b0cec399500b9a1a08245c84b0f8f860ff43b086bf161e2e446868d2b102a203421882091835400e0c48d1e961f1f0c3b086bf161e400c5f24b0f8f862c3c0c78187201620546de500b8ec21afc6de880d08623122587c7c30ec21afc5879003902a202a587c7c30eb21bc4587881b0ff9)) (q (ReplayFast.packedGroup 6 0x23241db4d51811a4be2691c093012a0ea266ec1c11cd932f60b3816d1cd626847244b9d8b9239b25cbc14f1b2a16c2578d14d00fa3f92497c1ad125d26860bc93de925f03fc04e81d3101b02ec0cdc19b044516fe43b88610299135631d916f04ae02449ef932084c318d431b823f85461a8c04983a8823b16fc08e87b107fa0f4436486f109aa203449789a104c22bcc17a823f053e1fec1d4809303062bc2579c6350c7647e2130c80d023a16fc4d08af7042e084c497863715e61fec51d90130ae60b841308cf7072e37d40de8e3884c318d431b863b058619dc33e867f19ea2bbc575883106820cec1cb888304ee32f474e824904c23ae257bc6350c6e2f7c33b8bdc95e7403c52381c51c061ecc6fa4a479dfa1ecc7b649a1925e203426a85bf023a1bc44d08af31e020e5c7bd8a47148a2df43fd8d8695e71ec414f93010752024c0c18ff90ff62bc66b093fc93431b2431a863b05ea47e49f1492f901a13542df811d07fa1bc402082eb05ca24bc4d08f7b0ff61f0c40b8cdc93430f4435f823f0ff61cca11fc7b10c6a1d643fe823f0cee348c40b92f3081e3fda11fc3930c6a18dc6928af315ee372c67b8bdf0ef21a043418213042e20cc40b88931baa103c4d08eaf1e7208fc1b782671d9526861a381c103620d8c96288afa27222ba497c6bf0c6e404c9f187fb248224bc33b8cf717be0e5c5ce873527ba024c9fd492f8c6a33d45ee8af1072e07040d88e391fca39ea406c4d50b7e047431a8637174a2a1c5458d4f1aa219dc9f98d8689ab16fc08e87b107fa0f443b086bf0d8e18d431b86f10cea2e5c49786a3012612dc25983a91d461fec39b82e50676142426a880d081226846a78cdb1aa2343469b8d5b195d26863b086bf101a47ec5d98209086230c226ac4d523f6268467151fb9ed23d3426f8e0889ab18d431b8d4f19b635446868d571a6e32bc37a841909a93a8e3b687590b0124be5cb87590de23a8c3fe8817125d3a8e37882a1012a04743d886bf0ff64fdc39b492f85420a5c1518091172e047431b86750b7e0ff43b0876f0eb21bc43fe872919ba2e746a88d5707121024497846d23f52e769208b9d27b606c48a68e7a99bb18d431b8bdf17ba2df45f28ba517221e4c3bc840f072e4c248d24b97a7e204743d886370c6a1b1c36487590de212e4351807f010e023404882a3052e0a842e382f5172e1ff43948cdd0aee05242828029019533763b687590b124d348af4b9da7c249025cbc6f10d924fc431b8635023a1ec425c86a305420bd4151808d0b7e0ff43fd85730bda2e5c0658d49174a336c68680a5031e2db673d8e7506ba38c22dfc11d0f620ff435f86c90c5618d431b87590de216fc29d8be919ba12d45b6872927e21a8c14b82a10ffa2e5c17a82790ba615cc05b84fd0196026405280a3064a3a8c5d38ba917122e745d18b650fc61b5c26086f9055a44f42734ea39ca2082c0d58e791cee384402783011d4550162938488a42f2e0433b8b7e96db33745b685bf242e12d48af84f9201e011c3ac86f10ffa1b2439788171fba0bd414d9405174617d45d754058c3a4902a01d16f2641485e3ac86f116da1ff42df8cdd096a04743d8876d0b1206040a4914d0b8e0494397858d0ec21db431b86390b56122429385110c3a485a5b6ccdd0de204743d886bf0ff615cc39982e1068245f435f86350e660b947818e511d662db4704835d037a2dfaa00c10522a14fe6028804d1cc949762229150a42f3b847488e6d1c4e04149874cdd8b7e047466e8095096e12bc9fe4cdd8de216fc08e87b10d7e1db43ac93f727f2485c3d9940119ba16043fd8a951505337636486f122be17b427c925d19b9500690b87b30f621db43ac93fd22be17b42c2930119b94ff63d8876d0eb216042c387fb26022a0a9fcc11d0f6216fc9fb876d0c6a18ec3ac93f904ae4ff43978d6115064ffe9808586a7fb1afc3b686c90eb21bc439982f50ff616049fdc4f922bd4fe608e87b10b7e4fdc35f86f106821ccc3fd861d1ed94fde3788be90eda1b2431a86370eb21ca49f886a3054235848b6809105ea161c9fac0cb0052052290bd21727e71fec7bd53ef82f62a3a90bc6251ee933763128efc951f1d843b685a495073dec51dcf710f663c0a4d0c3971e0516fe08e87b10de216fc4d086bf0c6a18dc3988737068212e435149a18ff626824dbc0e30a69268631185cb8c3a3d8a2dfcbef0ff6055e0ab86290c4e3db20abcf630c4a3d7a08ec5bf02ae1fec2e58a8f136e04741fe89a10082010c541899c9343055c3fd8d61151e172c66e811d0ec21d6490b87d714761a844d0534d818a465c3b0876f269926864d08cd49477055c3ac87fb0b961d84378811d19ba2a3c6b092170fae15cc72893f327de28ec83c8096a7e7172c3508a8ea7e318d431d829d04ad4fbe0de81ab27de1afc31a863b0d421cdc12b82e51d660d746fa53ef8c6a18ec350872d04ae3f7427e80cb014a39ec1ae8e74a42f1db43ac87d1242e008c03e81490b0d485e15187d10eda1d6490b4a8f8de2172c0ab87fb0ec21afc3ac87d5152a2a3a541ca5d003600640d48a83031e38c40de8dec951f172c08e8cdd02ae1fec3b087590c6a18ec12b87d30b861d843ac87d50c6a35847598f4d1ef619045478a8d15014a161a187369ac345b48af4cdd8b7e055c3fd86f117d2) (q (ReplayFast.packedGroup 6 0x8848ec83a0a92b060c8ab438386fa0e0c3b941e79032079aa49c4ab090d524643c822aa91f0464a1c548d8146042c065548b83ea4adaa44c44b290f16542394373824a07ec0b0436986e60da43b954858ace15e499e49ed93da27ac04b548385460ea2a40c4b50b8d25960528964a8ff01449aa547d8036008c04b547b8032008404b5479892a14542a0534195fe4d029bed37d02894d9e00a800d09c64d9c05e547789c602f2a3ac45108d551ce00680bc825305243c38128a4cf01442259266a8e30a8c351546f83be0552a36c70b0cd94dbe0b6936ea8d704d40d440a7814e02a43685469807608ac43c887b10ae20d4003813ea8cf193c23554658a36078c06c5463860a035a697c2911a5d518628b80d8849b00ec126545f8896197c23a545d83f24982942c6e7250920063c58800a56f05f495b545b8216451aa2cc5590b5514a629185290da1515e249844b08e6117447188eea8ab1c3c409545387a6102c4a2452b8eee1fba18bc52b0a5a1b42187c30f062e1b42a28c593029d513e08d835d027902fe16380bea89b00cc240827685af09fc1ce42cf859e1aa416b4a77844629dc2d8464d8c9a45baa25c04f0932197c41994499126099a966c03d02d6013425292cca88f059c08f81d31da20532a22c27b045e092aa21c5590b761e1c2c35441a5aa04faa1fc8f323b6000c2395313820a4c4aa1ec6e50a1950ee056830f01dd50e60e09437844645ac09f513f822a44faa1ac03f093a476aa19c09f01ad251e4a38f87035e3e3a9fdd3fb038606bc6f654319de610ec784542b85e60be408880caa84f1b2431a863b2822032c0468111284d50a62c98e6ea84b10f421b8ed6a843508476b84451de11c8e07f8722a84738043148e02a84311042218ed29de7110421b8ef2a83718847b754178156465a987c0f9261d4bae74686291d11483e9fb8e2ca2bf457c74e8ef106be38e211fc0f91c4504763788759023a1ffc40d823e9b831db43ac84590b0d030626f81030181339e32f8ce69a5b0d6c0b7813c99ff05945d5c1190299292ea0b8f4b09363d9a469d41b241e3ac2467c35f25d50fee0ba816d1c9109368ed885b027d08fe08e82c30fd608fca108a4b2852093467f942302e650942208bab1dca3a5414481051a5a39bc6e083fb11a6233c455887906624e4411082fd1c5207449e1c10b242f028c0754dc186b626847274d2d82e6047c0e985bf8b7e088267fc6f10d9204741799415023a18d431d86f104ae023404893c2849b50a43b786c9023a292c1e686390c6a1bc43ac8803049a504ca10823f05c6485ca0a943319fe15cc7948e7f1d423c3c78f86410f6634b40c78dc0a42f1dbc08e823f0eb250a417186c914960f3431c86350de2200c12694132842485c1a09430a42f18d47788f0127ba485c5d583d3172550a6378811d28231b2417c931705ed4fee73f81ad1bf1292e08e86c90de2292c9fd82f905320bda9fdc6f1023a292c04687592822200a525c6350de20474364863b2852292c088943494971bc408e875910065044378811d28712346022804105f10936a10823f0de21d6408e88030d9218d431d87eb010202240478095092250aca14824d286a0b0c17180a51fca465c08b93fb149623447808e9d06be485a468c16d0882457c46883faa7f73ca4778915f242d0936a1482c3286e3ca4778828d02e650e417180a5266a3f9475091970a0213f49fd915f025a3c3c78c8e610c82041c026824ca8731b2431a863b286950dea1486c90c6a18ec0df8a4b286b095c17c4a4b8c6a0b0c17193351fca38cc28084fd27f6393c71c8e451c820a141ac864102e6041c525824ca8531b24a14542b812a1bc408e86c90c6a18eca13811d28565054049808f284208fc3788759100633fc73f81ad1bf24f0e0a480292786032a67fd433282a18d40e181af1bda3a54171857b1cea3a142b983590c823a343d98cfea8673bc40d78e7aa857047404a9421047e1bc43ac87ff285650c4780872f2812188c77c5431823a508437887590ffe50c43979409175611043118f18a86318d431d8f290882095c758835916e950be07f942d813a02eaa15c6c9023a025437894298c6a18eca13c25705e550967948ed7088a2eaaa11cef11da63c042218baaa8431bc43ac811d0ffe1b24395941fa7e20bcaa0ec1af17494c5e31a863b262d504e2f6846aa2bf457c71e83591c65457e1ad835d1d4108fe31a8637047e457aa07cf190c523c7aa06c4fd0195457ea0786f10eb204743ff88030d7e1db4a098735053e457c1d4817f2819485e31a8637242e2e0a8afc5011a46457aa0dc28705023a62126d2f70499506601f803d1d4d505e251849f1e85486e117921aa8271b24a095415a82a06fc0d78e30a82b38f40d58e7e975718d431b8bab174e19dc5d454138e5e2bcc17954118bda4cd2a07c6f1023a1b2457982f8a81b060c2c3540b81fe041c700540995ee2f82a03c835106221049a0c85726814ff65db867717694fee01d803f1c814be697c8df9037a38f297cc1bf25f14fde010807b01954fce7b386291edd4f863b693df8eb2161a9edc04f269b012c70a5309814603ba97cc1c31bd14bce9798ee504fa3b32979c28b05023ada8fdc6230c423d7a8fcce490c5239127fcc867029d3fde0d58e849e7306ac744480d81fe02744064d5b926e) (ReplayFast.packedGroup 6 0x568e3cd894aab431f8c48a891b129647cc35783b8ab3f20d49bd559d8d761b3c17c559b808a010417855998e2210bc8805597898e142aacad58f23c5564e3d58e72ab2302e436f82d2ab1f02440458344ab1b0444066558ba08a06f47e45589853e0d12228c45109a1561e14a83a89fd3077c0f18fe898230fa460852c1884a0f3c36291ae885310a4960558597da082462e558389821742ac0c0a70195551e1599546aaff0ff48e1557d8222034283fc6b50d86141280dd07f0382406a88dc421223546660169198aaf701dc4838540a05340a40e081c51f21406e0d8901aaaf319d411e8652a0ff40d40d5907eaaef01642418034aaeb044ca6f557382fa05829c4c27527114aee3d692baaae30bdca4692a4aadf01540298204aadb056401a556b8646479c1955123a2461b1488055698d4e17429ebc65927ae094aab3c33b2315471e38991c6aacb0ae421383ce9f57131c3728f6b28b6142a359c4c10d6624dc8f989171f55558e05280ceaac31b9c39b4a7f8e021cd453f8e72aabf05ec0b0555d84ea1eb49a983890cea0e4c3db555b824a0582aacc6d50efa1912aabc2730475555637382b305e5554eaa29382aaa30ab437c8d5b8fc6356aaa7c3d3048a4ea4457923eaa9b0f9c19782a921b954de38382af06761b9c191916f05e51ab64b086ad2a6d552e15786e70da155262568486aa8f0d3c1e65545805600bc0d155438fbe1bf41568419126e232448b83b90ea21742aa0c0b907e63ea2939d273231d54ee9cb91e925594a3e1a383dd251d4ea61a383db27514c3613d930ca77b0f5c9de546982da51a29cac69f272924f63ef893c9657127459554e783c2539a9bac16d26e950de0b69436a91f059ca4752678926499aa25c281289550fe028943ea87305b4a1c4843837a210a9c0c16f27014e7e3c0939ea66312a499851a980b246a2a8dc3d32a7552fe252951aa947047ca5154a58c3a52922cec167297d04be2ce812e901b06b440654278d6e509a9bbc16726ed4e460b99390a6d70a8c9b5531d895e154a355c6ab26393f7635b8fdc9b1f00ec6c75515894a5452a86c16f2a19009e2578026a89f05bca2754c781fa531a05fc101017d518607e9460a8cb03f4a32545f893e517aa28c16b28a1233e13d88ce997b05d465e492f82ce24ba907c041241d2a563738a94a8630e4ca18537182da4dc2997c0f7265d09961408264a71f0a149c752e587b64b92988c5d726214b861fa92e0a4af1e4c92b457f853a15faa91c4ad2a4552de14e94b686e705e41b954678966519a5f4c6b717d1504635b94108d3705f434d542f835a50ba96bc7ad25ad036e07b80daa5d30a64974494382ca250a330c7970cc12506149894096c74e845b1545b8146516aa1dc10d287501860258060a613042c984459f8862167a9b4c7a526d149b6253926c8b9b1ae42e65171894e45c28b0c04522c154fe38980e9065524f6317893d234954f62129122a47f1dec91f553b8816394ca2952a786764a9aa9cd1f312da1fc2a79c79d29e554de89c83b0aa6b10940f352b58e064ad29dec40f031e4ef41da55338d4a1aa498d5205853e4812a98c4a10212209aa97c11301a154b63c68656a9eb0f4ca7a54b591c624ca2bfc4b3296915b62b6857f0ee554ae0fa92028ce31eac338552985021904a93c22f049154963c28652aa47199424455218e0a1cd4a8fc6bb0a6954763898532aa370a34a8cc1771069545e3738734aa2b05dc3d985b6aa270444a6f5511821a498247fc0f70136146c311946511fe1502a87c6c50d9e14e299fc13f05864cfa99dd33b268554361ae8144aa17044c27e9334aa131724a80550783aa50caa82c6b50d8a0bca013c047022613e404b802708d5540e455887caa0318745ea54d58226535289fc2a1227d02ce05980b10da1530e08994c28187030c01a54ff90f2088aa7ec1150aa553ee0878552a9f31c1426394f78dca1b42a7ac34728a622bc1b144e58db613042ed84e496572cac22e54f390324742a78c3eb072e227492d9256a9df1b942638f6b061e043405754ed897a1392a75c6390c6e1db43b085a129d312a42444d8b9b16311c61f8605189d362ea748d8b0c1a3692a74c6130c123642a73c0f910f62134114841301b94d8654e886101b200340a64329811e4d82190c3290d8a0c823a2c7470e8a1acaa72ccc5220a3752334c6e90cd1538e4b48eb50c9153861ee83b2a9bf02948a354dd8e021cd2a6dc19710da21525d5c1191755521e24d844b0a2a521aa6cc165268916d68ed890f0b69535e3708652a9ab13e40665327a64e23d2a36c2c304b14d1e243946d091504d609a9346a9a7026ca6951278dd6449aa69c0f7017953461178262a99f4d4406554cd807e126c8ed54cb896a025a0cdc19b017953262558096a98f027ca3054c58952149c24354c389f2032aa60d1db10fa088aa06c113281952fe0d581d304450bee2a8846a85e30bc435e82faa97b012c12654bb8b1a0542a5cc53708ed52de3278256a96b193c3514b2b965616c2a41c183290552ce256848aa96312e42e354af84a64f9c12b54ad8a02032aa55c4f90aa552a608184df0179529e04e80bca94b05b40ef948ea8ab1e9ca2a54a382ce074c768814ea9430a8c04b5441917e21a25d5c16528822eaaa4fc09b293b03dc06c549b8d2a52663708732a92f))))) (q (q (q (ReplayFast.packedGroup 6 0x2164411805f02795b1e215961ea437013c90d51498f2a4522b62c4ad09114a9e37392a6a9fb1cc4a7e8732ad871b3c28256c1a18e190484d56bf9baa2fcc10d8d629b2318046c856bd8e161214b2781f50a71198633b8660ad4f1c04739968904ba5a9ab1cc6fd2c715aee16a810105a1582e14295588eeb1dd43ae960aad7302e47ed51d9a3b20e72b5bc799179d5ad61f28be0a5af1214b27927925ae05748d555c1855a5702b59c5f70c1236aab58c32f059d4c36449888726195abe2078d52ad5b057cb2756aba5621ca493c56a988fe16aab53c32d2305265e37291c88ca31e14381879d0ca11a264cb8688ad4b14bca4dc4ab091547de22c8580a1eb48dc144828b0f6d19463708695293643d4328873123ee1f52b51c397088d528625b94a0ad430e5c3bd87b6ad3f205c9b1569d8f461f62b4dc13906cd349638195e08ca71e343294d118bae4a0a5cacd11172a3492b4cd1092c395a5e9ae856f0a1d069e2ac81a6ad2b00ac01781a8a39703a421691ca972b086c5ca521b84f6486a9afc865111e4d7ab49c09b01ad5a461729512ad1f013c8ed568d8f061ff2b45c4b1008e014c08692049ef306f47bc543383b603e42ce8ac128654afe26086df0172139c24d92bea1af10f486b501b819e0344ab1957d0052022c0a4901aad131b94b43c81d0e655a1626385490a095a0e014808b02915a0638e80a6a3fb1b94ab2876f23fa47228ebc5490e0a475ab3fd559244e4a0a95fc5dd257d59f678a942eacf72e5c0008062acf30f5c1ea8b5eacef0464126562987be0f6467055d18db258a28e4c7e923911bae1f695d088cb1bac2325391835e4e42407c7a7101d579637295e4a5471f9495155d38d92574aaabc3512aad4abe36c92aea47b1b649578245247959d63728732ace71a348dc539b8db219dc957939b24ad59c60b6824cacdf12d42a9491588b2484a357c9151236252c8f986af076d1c4637487108cab1a3432a566d81d244ea89ec4bd227959ae29e94eca65704649955669855a0ec2b27c7ab2c9d599e69e85f51a7d599691387ecacc70ceca8b566187a60d82b2fc4a5066559761eb83d31709596e227846aa7cf1e349f3500d8dce1c1c80653b7a76e0cc294ec70525392e5e0b58b96a9c3063ca705659846a52dab2bc62d0dae1f8c37e82ad126d4b3e96788c6acab24a43a956438fca590aac6d2d12b1a133c29a5571855e55c2b29c2af0e0e0cec1915651831e560e2ee9582ac9f12142d5564d8d761b0c399564b85660d12b24c3e51749591ea999272ac8b0ab48f456438e264a8ab20c18f189158fe38295eca3d30ec48f487f4a59f22c41b04227a59e259a112c22500d6089ab1ec4b70aa558ee05981a8a45b48b486e523b848a4abc91d8364ac7310748c75637868e1e4498dc4190dfa0ab498d5635a2722492ae0c4c52b8158ce0748204ac6329c40a9562f8dc244c2b16c6e705e94ece8849139276558ae37382f6ac5319dc957491387c60aac36e8912ac4f181c621519fa33e1fc2b12c2ad076d54e61ef9538ac47105ca9d55518c5e5542994c3512651294e5298be4ac4354bcabe8736a7571b8c9d555ff872e1e44aff561f8e06204a880c7032201556e0bc955aac3b104cb06561b8dea24f2b0cc6e31005081e2168206869b03a4190434b869a0d2c40f8881048d585e30a8d9eaa6f10b4a9b561587e20f5c6945613855e1b9c19d9570abd357a466955e7abce33ec1f48be2ac231c14b07c5490e691aae3ef86aaac1b1bf48c7560b885a5572b04c7ad1ce532b657a861519592bd657a8c42ac0f0d3c21091c915ca465a9ccd39912c158161f887f0ac0757a4b00c3f1172157fe1f3895cabfb1fec81a4753918e57f2355c6ab0ea6252c8f995fd92ea4eca355c6af0d5557ee2098caaabe757ccafd86170c1e3632afdcdbd0c1a365aafcc205040202ac0775539aa722512afbc1e3200957d6afa8cfb07ce325aafac3eb07de31aa8c3c6fd08260fc48c3918eabe73164624860b1871472638391c8aa971c1caa5455f8b4a168c2af8488abe34c240ff55ef881e102c66255eda9de25c2af5d055037a3f6aaf4c3d307ae2df2af3c3f107d62df2ae5d5cb079d3eae2a48faaab2f1b942a49596abcb1524af1c4c70a1157862189100ab4f02ccad355df865e546a951c6f1023a4a8a89ed13d29d948864108165244110ce3d38432abbb1e2437486588e23011c022865888671c442198812ab4b1b7493a832f055256944b455db82ba158409b55d98f5a0e229c4c42d2711575e34693529aff19dc6bf48b5916a25b2aeac7690eda53e2ae9c761069e108c8ca819f15ca06748cb55d185520cbcac855cf814e033a7e7c0b91f920ef47e745b5894a16d2ae6d1952366572e15984068797101c1e550b5a17e42d2ae4cbfd04122d7aae3cf1529a557162518834ab870ae421383ca8cd71e7c33555c18dfe24daadfc05700b219ca448c2631122219a85fc43b217d56f656082228337027407f81ad033556ee08d813ca5830d3c9605123884a448aadcc2b32a79147e069851eab4718bcad155b7831e56d295dc42d257556d620582ad076956ce1eb82ab2b2210f494455b181723f22ad7c62f0dee24da232c03308ca4f5aad6c5d10d620ed291fc3d3247d56ae0d68946ab5302940d455a7826a06a2ad2c31105a5394e1ea8e532751) (ReplayFast.packedGroup 6 0x35326e1c5f11b8556461ff914d25854b3e31a86371ef63acc7818e5106ba341a21ac76f0ec20e241de80ab15f24b3c21a556d8ec21dbc18a8313071155a631a863b05c2552614c8254aa3f091475944d7868e1e04155824521ba135c1b054e19d5e19047a454c989621612a0bcdfd1d0a03fc0b6967ca77f05b407f883523b6210442d80bb273300349b853898cf245ca98cc1e103ae38a474a92db825a505a96cce291e760c1476652cf8d7e1b241368324a56b084410d8b48a3df18d48f752ad896e1ac2683cd071a0619dc68252a397ee2fb433b8bf2a51f1af43628732a51303fc0b681bd044143ee38390faa46706c40e28fa2a40f07040e28f96a3df15643c692daa3c312d490351cd884647343d7815f2166060c8e050b3a166108c8e6829523c20ea28f4c86702a543fe31190fea3c341f4ae993c0a14b432c85282c71fad0f26ae583c88d6b1ad4a8f5117880e446a816c0430082011481681bd1f5927064e083f314a9421e1fa83f90c7d41f621190b3239a0a5404283a90086011ca214953ad32254a113c2270fe93f4e1ec87f291bb4ca446e4fcf8d3e1a8404b4fb38e0a016402984c723c137663c991169baf471c4b5966c88a71c3413a8453254519ae347866a9ba30504009824a9b9b0aa48f74db987de1b74209960d065e0aa44bb8973062220a416981c50fe536ae3c1912a9b27015402c85aa9aef48cc06c4d538f5e0d443b94d278196034437380a699f3110c21e90e499830164a6448038de2200a64ac34729c120bea29882f2a99315637e8744927b1bd415586df12792f8637883fd05664b644014afb8dba0fe43fa4af9871207dc1c64979837a3f1a4b5c4a9091524663d4883691830d1c3bf91e887970f2c6dc451f8f1658621e5c51f1bb20f2c6e888c11b56183c3058c551b261564b5643cb99f2354c28f8dd90796349c2078be1031e233496248fd899e039c29c48c18a3e181c6ec451f8a3e230462a48c58f164eaa28fc51f2d3e375a460c51f1bae205cb59466d8c5a1b5448c889c8a3f19b462a8d250a3d19b61e58d271aa60f64336882b03225b2c88791f312da1fc43f987412ad11ac631b86350d45147e67c83cb1a4e147c35486a51bb2354c1ec840f2c8e1b546e686db1aee1fac1a3877f0d560ec43c78797119237448bb95d70d1a5a9c660451f8796349cb5a8dd90796349cb57851e8ce73ad4957451f9bb2147c37d8d930dea374437e8cc1237619ca28fcdd90fd60f2c6938745054e1ac415682ab19823254373833b118225846ec9109231e1e646d591a51ba21c1c33688fd103a1cdc29d910504ea46ec23683250a3e364a460c3cb1a4e4e5c67c4839881e1d1646287450e864c623a2d18f0e7a2312336ccf91aa60f2c6938be10e8a375c33689791196514c66082af067620e440b8dd9081e4a3c8d28c552712374241cc8cb1aa62f846dc83cb1a4e514c660834729c2103c4a88dd88e8b2f8467c896b252e177c6dc466d992a19b464a88cb0796349c1ea89790e8a330420596692b6a1d2cb0e8dd926c631540c38be08e8b232c1e58d2712a23764207928911822f82336c8cb0796349c1ea897912d60aac3f1866d19821d146ec88171bae49d436e889d0e7e1d0c6e683b12bae2be46e88d931b721bdc26288388e8b0f2c693840f0e8a46948c78dd10df644146c984850ce736ac3038db88cdb0f2c69383d512f2232c4b5840b2cd21d0c3a592752c3a375c40b8dd888a719cc33684532a912be61e58d27081a167c62a4a2b868e4ab41ef877f259d119614e825487970f2c51592c287975b4421196cf192a354c660832f2da228ac95a8be1079635448ca9589057e41f48a381ad1f650f2e1e58dd719f22f8466093991bb21bf47e796cf192a354c19782a92da228ac95a8afb15f20d3c8ca9189057e0af46d587992c3a25dc18891772a9a56441838dcd1aee09743c484652ada0e1a1e5ccc127325b3c64a8d53065e4ad43f5881d21824ad451590872d9e2f841e581ad057e4f647e9539994564b027e7d6cf192a354c1f68be0945736e46a98fcf1bb22f849cc842b14554e667e791011bb13f3e57d8af90c1e181c62a8dab033a067c8cb8fcf25bb1e2c9df4fcf8c1e31545f086071b56182c6c996cf192a375c1fc85df25ba3eac5f092b52d9e32546bb95631f9d4b766eb92b52d9e17bc26385592d7a374437a879727322f8496e8c94a56b4ad46ec8db92d56181c6d556abada633046a992b51bb2105462a8db92396182c6c952b5ad565b3c95a8406ad575aacb69cd530826376489196cf080e354c20992b51bb15b3e5f096cf1bae0ff41598d5322fe28aab67d6cf2da331546a9820917c149a62f386db24d15b3e5f08cf907ee1dfc3f582b30fd2108c8ca8d53030a36e48808dd9103a181c3058dab1b265b3c8e58cc0ad9f36e42ef87f112c246f43f5918708261d24ab48dd71b722f842ef860b1b26469c87b8dd10bde1bcc8ac56b3a39e5acab66c0a500695b2e2ef8be0ad57446c6604745ad561e646d587971ba246ec6c986fb0e1a4d4c31b880505561d2c6a9881d0d1a103c3f286e32d96373436891f30db212ec3a256ab8d9e1e5c6e887991b565aac6c9860b1b715b2e15583b107aa354ab23c7510e921d041ec9533881e1ab6a9996470d5a1fbab64c20101560812687cd891a1d208e0c2958280bf)) (q (ReplayFast.packedGroup 6 0x1b1c31b863b0d120a4c13b833b067e55b404b951d14b24b7c5818a0b15860914559853d1d551a269ee867514961a2252fc6370c7216642454a3b8ec219d411387590736170c3ec4689851a50640b987b9009e28ec7558ea9020e197c3444a3b8c8208bc7a18f41020e512a3dcce990c823b0a37cc6351abe18d497a439b8cea0d8411386351476377c33a839b103a2a0a1cdc6351476377c31b8675044e357cb6c8ddd0cfe19f4b6987610ede16b40be87b90df2482419f8343193a0fbc8ce8a5f07351be635f86b7096a2074398439b8c6e18d46ee8cc90df2357c196877716322c5464e83450dba49d415480f518ba25a41cd8397062245dc41982d11c16221ca2247b9865a18dc31a8ddd0f261ddc58c8b150ec21dbc1a0833d0526327466483890dba0fbc93a95a505521be4204896912ce0c448bb892901fe0b4470587b9222251141cd92f69477089cb6986350c6e1b546818b291bc62cb469983d10a5625a41888a3b06820cf458d8ccb2a9a341a51dc6371652378c33a82271646340cb6989f92db2318c35f86b7103a1cc49678a3b022a05e4a654d338c6a18dc683839707d63bc2631c6370c6a55a45968ecf103a3cba594c6770796089c68196d92da618dc40e8b2d165208446314b298cea1adc35f87310cee18dc59186350c72574c0af8d331b660f6479795691d6619047a684af08d644a42a48f5b08e2366a591cb230cee2ca2698cd7f1b0534661638dfc9a0719d41b0c6b70d7e5a1a113c6750d7e1adc1b08733044e2072650c3f524492c6e6508677193d089e58d86750d6e1afc1b087330e6a5b4c3648af30f9e089c6708c33113a44941e882f3190130ce5528aa105f6355c6708af30daa0e4c36486b712d223e46098c8117d20bd454080b70a96153c6a0932d226e34e2609c96711621df43b6875907ea091461942278cea1adc35f83610e661f3c57996d316361cd43b687591a06304c68b82270086161a68bc04705f5340e3be86c90d6e49d444e83d107d60bcc6374227844e304e583821b138d089e4b09139044e19d435b86bf06c21ccc3e7873515022fa4089876d0d921dbc3ac858722aa101c1e693fb284a2e1c5cd93a916bd089e33a86b70d7e0d8439987cf16361cd4b6984af164a089c9414b258eda1d64529c5d30b01089e35f86b70cea0d8439a854f0a9612bc39987cf2da62c6c1c9822714a62c941088c3f12ce22c44b488f90efa1b543b68759042259ac609864107d630ceb4d8586964b0844619422792d223e435f86b70cea0d8439a854f0a9612bc39987cf15e61d64b698b1b0efa1b5429d83930eda574c5928d191a0633941138d169a331db43ac8ce91a32089e2c383eb068e04e41134d038daa1b2435b966b226e190405b82f512ae10047504b2592ce22c44b488f90daa33f46958d971af60fac1a38d5d29d92c6e33a86b70d7e0d8439987352da618d458b8b1b164a1f3c6af8d0305f718d431c84af05f62a02681c6351a061dfc1f58b1707261db43ac85870b0204e42e987f112ce22c41b183472dbd2c9633a86b70d7e5a1c1b0c3612da634c47388637165a2c9433a86b70d7e1cc49ac8f3d1e5d4d6608a829f0eda18d431c87592ad24c0475986411e9a011c257846b240a4d6279ec6350c6e3b3e1f892a29ce319d435b86bf1a621cc41b0829f0c6a18dc31d8b15163237746ef867d0cfe4fbc7ad865f1d9e0dbc1ba827706263cf47388e2b03de4c04728811902ca053443380f923b54fbe31a8b1b162e045414f87610ede1d9c31b87590952482490293ef235134c61b0881c98bb18d458b832d067e0d0c6648c9d24ea0fbc4b6882d088e102c2088d312ba63172596cd630cee3592592cb250cee2cb21b0c32d07265b4c3b686b70eb2173c1b08047008601e4928c7cf0b0d173e3b0876f0c6a2a9452d8b1b15ca0fac2048367a4a222721b0caf30cea1ec419683932da618d4b6d87cf0e5e0d8419d83671abe340c664951b2dbd0d9e14f96d30f6219d457996db0f9e1cbc1b0833b233a0e4c1b385cf1ef3574c95a8a528b9f0cec19685cf19fa34aca8d8cc48b9f3de466c83eb0b9d3de61ec85cf8806503a1b3c6d519c232cc2e78d152c520d9c9cb45cf9aae574c617820b175d0d9e31b8d6312c244e44b389690df21df436a87dd0ede18ac1a39623055a25141db8c2f126e10242d48d472b46173c6a64361865a0e4cb7086d50efa0d9c6708c8107ea0d8489243678efa0d9c93a889d07d631ba1b3cf7919fa31bc1f783669ef31df436a83eb06c232641b3c407281d0d864b388b112d20c4475a82451d5a3aac32482cf06c20d9c31483491ef15b8631a8d5f1b9e340c1f59585281e574c20056df9a62574cac256dd975e4ad45f256db8d7e1adc3988b13022a2a02b6cc7610ede18dc31d838b12824c82b6bc15903f602d2b6ac6c90d6e0bd419d834123395b4e6ed8d6704362fe2b68ceb1058e381ab67cb5f048a2fb26f0cde1048a328a6e2cdd50bae3712b65c0e70a695b160df81c71c9e15cc7ba5665acca190ab5ecf511e82137c6ff56b59bd6399c26f8e62a3ef174c8fb56b3868e0f7c1b056afad4e3382b55c42d1e755a9e1228eb0ad333acc77482c71c1159f67598f0306ba3942b36c2972339586631b86392d894bd697a8dce88df3b940288f010c6e4f8c0b981051ac611bc6a355cb8be2) (q (ReplayFast.packedGroup 6 0xd8451983a502fe01043b686350c721d6434f87d1194e1604013846b08de04446328fcf22a6014c52d8fb307d62b1478c8f130a2e3872653c17f249a00a4a3e940d022211ba519ca3305464c02519c6bf0d6e4c0414f968686c3230419e86bf0c6a18e41b08ca7181228cc665846b19920a7cb444ccb8d7e1adc257873505ca119cabe4cc9867a0d846538c0914660f44460804107261d8435f876d0ede18d431c875908d64f2cb448183065a0444902920906ce10245724c098c6a18dc1518c08994f0d84460833d0eda18d431c8759074a0e9c013846f18ca28cc25987d118df4f2c235446f8d7e1adc39a87cd0e6d0d86460833d0d7e1db435b875908de28cc1b08c6524a21cca1b0c46f1466230419e836118cb044417296912b124b0c2024a33844e3ca41f583f1170d11be19e846f125f1f449f0446f867a0a8c23748c1925e2304519446f8eda18d431b875908de1a8a631cdf91e1e137c78c4c0989661a8a519c33d044e1b2435b8af304c248ac2008a3318c52306497833d044e18d435b8af3074a0e9c4608c090586100463183ef1e523a8434f8b152412091452d4c09925e0cf435b86c915e6089c460922b067a089c35b8a0d0802328c58a8a3392ae3ca2460c3930d921adc60488c105ea100465189571465230631a833f068610046328c9d194631bc63c840b055a1b544ab88c1145637e40e296ce98130b0c2008c6307de28ce79487cd1e5d24be19e82271a0e302419e892f0106574c5798a3306865722519c6c90d6e0bd4ae4492f9a0e0cf41c982270c6a18dc49782c32b1228cc665832f194e3322665c6350c6e18ec7728df3054659b423286a3095a12cc25c803901fe3adc74d8491096e3b6c76c8edf009e09ec76e844b02ea20c426f9234994f1b646678ccb199a0fbc6814a33867a0b0cac482270c6a2bcc1d38de1146228cc6648ca71f9e5a9a6f0c33d074e0e941138635065e3784772869f2411378619e82270d6e48c41978a5b162a3b92604c2c30d921dbc31a8407079a455497c8bed274248c45c3492f925e270c10d8b02925f574cae4833d1a0e30241b895d3044e1b2435b8af328220bd41de829f256a24bc130869f074e3f3c4f68209138d24be7038e6f125e3a52604d5d3067a089c3b086c90ede1adc57283cf24c22bcc17a96d5053e0e440bd809723c61a7c79d92d926323022683c33d0d921adc6838de12ba6572419d8af305e937868db8a0a9a0f0b0c88b4d038a56496c92b4b15874e1f349ca433d867a340c58a86c90d6e341c6e2c2f5080d341e19e8d03162a01046838f79080536ce73c84451cf5366e3c994f09b0739546bfc1db1c2134ce14b82769a0f2a8419e8d03162a27e411386c90d6e338420184072ba60bd46178d07134234cc5b6812d1c5934ce5d781891a99341e3b0876f0c6e18ec1c59321077a108413b82971cde074c74a491d923a259c8924b158c6a50846af8b151acd340e19e82272db2340c6834ca199421104780872b1e05341e4d0915f19c22e1c68483f11941340e19e87610ede101c17296d50712100c21196dd1a0630bc95a8c589a0708241058d5699ab12e43584ca19e521cac7974c638c6a359c6518d091a6a0f546f08ea098c30f546b34bfd811e02343584a839dc23abc1638e048df33b4c74e82c71be91a6e14282891d350cf619e931727e20d82237c4b90b0d0cf63b08759067a4fc43ec433d867a27e435f86b708de1cd4b6c817d0b862a0a237c04513f21d8435f86350d6e18ec3ac869f0d4211943e592850e6e025c21acfd12db10cf619e839b8ec21d643ec87290fad0cf611384b50f621d843b787670c6e1d649f88f010faa1cbc9f18ee5153e0a242dd846f23523d62152c289020a0ce2113c22707361be419e82a50ec219d43ac87d9096a1f54397876f0c6a18dc31d825704b245bc13c82c3071a297c21a8d6315462a7c33c869b02e650045fe44358ec21dbc1c68389008a27e431b942118c60bac21a8dd504225b5c6304c638d3611145fecedb0cbe3ada34dceb90cbe3bda21ac7610ede0e344fc863b0c7210d40968034854b19d411387610eb20e6c3ea833d0e5e1a6c15287d9096a27e45fe91b717d233525fed6d30df21d843ac8675044e0e6c3ea833d0e5e318a58ac6c90d6e0bcc5fe469b8ec219d4113875907361f6419e84b50faa1cbc37c87b113f25b4c3b787670c6e1a6c58a804318c62fa404b8573134209e42dd8577235250649ee8b2329c24fe40b98445020a4e246e24c63880e2ff6a108ce1165332846404b158ec21d6433a822707361f5419e872f0df21f643d88637162a15bca0c93dd051a05cc5918445020a358c551938896473a6c3208ed8962b1d8433a82270eb20e6c3ea833d0e5e2c8c6708b1528412c8e113915f162b1d8433a82270eb20e6c3ec833d096a1f5439786c90c6a1adc31c840705ea1a2451dc4f908d51a263b687590b110cf6b6986f90efa0e6c3b087590cea089c3ec87b113f21afc36386350d6e18e439a96d902fa28ec52f8a830d12011c2bb846b0ade142c05b8111012e0d0419e8293162a2c8c5948c8118de457c20082112ba62ff262ecf570c4e3d42594c77d048a338465383ef2b492c8e6ab8c992bea56946624b158c6e3aac7548eaf1d32197c3138dd4950718d431d80450532483412a46898d7e1adc33a873513f2) (ReplayFast.packedGroup 6 0x1cc4589811528f651f41a2892f09ae581c4cdc21b1385135e1d3802710361adc35f8731162618d43ac8a25022a48244cd8393065a1ffc1e88a0d2db629e426b8a58941b296c26b8a7a925f009c40d8b03160e5b6a19ec07b0fa2089c3968675074e1d6401386b710361ffc08e8635125e2fbc19e492f804e01ec40d869f1ac224ba19ed5910679266e013881b023a282c50696db0e5a1f445f78c98844f009c03d881b0d6e1afc39986750e6e18d408e87590ffe089c041810f07fe574c87d92b5067b32646e78cfd24623312113c07b004e206c35b86bf0e661a7c3ac8a2520260e9ca3e924d004e206c35b86bf0e661a7c6b0876d20261f449ef407b844e266c58a8027044e266c03d833d023a2d7c5f28a6d0e523b94197843d256a5aac5b84a6d804e04744e18be50d7e1adc39a8a6d02ae1feca0796791736574c95a4a6d8ec21dbc31a8637097251c43588091052e4ad453685c693370cf44cd872f0e563d9c013807b044e04745af8be513864ad431395d31eea2e6c3fd83d51e51266e03d833d17ca3dec396899b14a52c6625c8a528b9f06f40d68e3086c318dc64f8c85191a321c23896bc80f70cf411380270b9e2c5403d8ee50436110c5818b0706c101ee113807b0b9e2c54013811d0c6a18ec2328b1928421fec920821b0362071464c8db329be37cc22286f89633089c03d85cf162a1ca4013811d0c6a18ec23286370eb230249b5821b023a1db43ac8c990b0217b41f687fb01a2318c6bd4b158d7e1adc399873720262c3e15192ac8b9f0cf42e788c18e5e1cb47bd45cf867a089c013811d0d7e1adc4608a530e62086c5818b070b9d294e15086b09183089c19e8027023a1afc35b88c10e6212e45f78c9922da55f46bd80b91c1123060448081004e0474395821b0b9f361c64c87fb07da3ca21d2c6350c76552219ec637074a173c11386350679173e1e586771ba90e961d2822680f7089c013811d0d7e18d435b86370c7618e4047808d01ea0954351807b0b9e1cd408985510a9a11aca0c88c11632377464e8ddf1b9e366433e867f04220874ac291db10ce17e46d8815302be37ac72d82c71cad230631a8639011e11ac31d811d011a095431b8b1b1a622c8c4608def01724a8a460c6411a31173e04786370c6a0234351863b004e047412a86bf0d8e1adc08881150e620e9458d85cf0e4e34c446094e10ff628cc3208dfd05963c3a519ceab1bde137c75348c18f6a190426e8eaa8f6b37f42708f428b9f1b1c31a86b70c72504c285846a874b18d431b8dcf067b086c95142fb872e546a03dc08f0c6e18d404686a30c76009c08e82551d6201ec04182270d7e1adc17d8111022a381c398833d19320b2c79487fb1b0e2f9219ec08f0c6e18d404686a31ece18ec08e825504364fcc3138f750ff615cc79492e7170d0bee04786370c6a02343518227004e047435f86b70e6a3b9417d8c9904362d7a113c027023a18d431d8d650c6e357c5968227067a119464083a51aae173c67082450cbb3aac3148eac8b9f009c08e86351aca18dc6af8b2d1ac61e4c3bc8c810b5a1ed44ad8eb5255e33821d2c027023a18d431d8d650c6e357c5968227067a119464087292a3e338219ec6371ac61e4c31a8d5f0ef2009c08e8c810db21afc35b8ee50e66355c19e85ad0f6a256c75a8645058a3ca43fd8f75161e2eba19ecd571ede16bc6a38a8f175e057c1058c2e85f718d431d808d02260954b684227844e18dc31a8d5f165a009c08e8c810d6e1d6419e82fb004e2a845528baf2d8a0d866c387fb1e510cf611386370c6a357c596833d0e5e4fcc6ab433d844e18dc31a8d5f165a009c08e8c810d6e1d6417dc7ff2ad25aba113c6350c6e0a8435192ad0e5612e45f78d56804f1db431a86370eb20cf41d282a306c2173c1e880271ace18d46af86d515422a941d2833d044e1afc35b83a71f9e1f443e68ce10fda1cdc17d8be91866197464047ed865a0d0c19f8c811966091495782a9245d173e0138aa11ace2a9431a8d5f074a0cf42e78af3074e3f3c67087ed06862ca23f6c027067a173c67083a50f9a1f445508aa515e6359c31a8d5f07261afc36486b70e6e0bcc17d8c811826197659292988b9f009c6b386351abe1df436a86371ac60cf41d282a307261db43ac8d650d46302425c925712aa20a452987ec874b009c19e8baf1542089c1d28e4f0d7e1adc5798ce125ce1f0c79481bd0356381c74a8c652a161cd21d2c3a5067a009c11391551d2a010cae98c2f1342074c73743a58806009c11386c90ede3ca41d28af1079a359cb148d14874b089c19e8af31d623ca401386c90d6e381c17c82cb1901009e013881d074a089c7bd43a5804e098419e43618d46302425c93fe804f0d8459888c1067a1afc35b80270f9a2c54088865c804f0d8419e8d09074e0e9457988c1044e1afc3b686350d6e1d642e792e71e52319439a8733004e49422e7c361067a34241d383a51662230411386bf0d6e3f942e7924d18ca00a439a8a33022651f2519c08f0a9e032a2e7c6c90ede3ca41e683d31a690d86460833d044e1b243b7836114662bc466485cf194e11bc6328f29079a0fac1ec8cd8994f12bc25a8b251eea5034014924c8b9f0e940bf86bf0eda18d435b8759194e173c39a8733004e1f3c2c045cf80820e4c19681110b9e2a02664c33d1182)))) (q (q (ReplayFast.packedGroup 6 0x4e47538ef502de3b6445d89f32aea37f24f9c03b058e02ec9a089f3001e4d0c41848bb8eda1b2435b875905ea542c2c443318c6a18ec98b8ed904b245bc1618be91d860cc417e830124c2387a455c0dd11763bd20f7c0dd1dea21ec43e88ab03de3a9c551c0dd1dea4c5c76c828902de00ec31a86370c7618e49f8825922de095c7a582c31d860254a3f83311e820c0424485271c3d22ee45d816f073907be43d88bb02a305bc142835d0739037609c87590eda16245518ed9020a32740b681ef01ba054436486b72a1637f45a2934115e63a9c17a835f1e1e101c3fd8f4c996b0a2ca3f4cb38226043c6fe8e1f168a328e04d80ba993b07bc06e81bd038237f4a858f4898c30c54a2e4aa385fe0372199ced905ff1cbc7a641ef9d0a05440a1c85726dd03760a88883027200ec3b6876f0c7618e40f780dd1d86013c13481431db209f40b682ff1e660ccc17e83011c3e014c6308c9d0082042c0518035154603aa64ecc6101ba3b0c0a18ed904fa013c0f7803b1bfa2d14a0b4c6182863b6406e8ec30076013c0a8888304d209f40b681ef05fe3ccc19983011c3e014c17e88570c7618e4a2e80ab0106042c01a8dfd022e4dc2199c1ef106a22a442686c70d6e0cdc199844305862d147a68f0f1bfa516c70f95071d0a558c1de85050ff6101217fc27d009e0bfc21e9236968b18d431d82c3058e4c54753414398c2387c0a18dfd0136054444180dd1d8609a402781ef1e862bfc01d816d168a06f475394d304f620d443d884d1946078464e8f329947036429e8222993b328c1b88e628287318470f829f02a2220c06e8ec304d2013c0f7803b0c6a18ec97481111d4e09ec0a182e52d220d1474282fd013e05b40ea8835109a035a0a1c63b0c6a4ba475380dd1d86054444188571e1e0d7c46782c327b20294742811b036a050a643c11b028531860a8885700a62bcc753816d18c201040519197022e304c787835f037e04f2630c0dd1d860544441826915e607bc0b6885715fe37f40de933f1d4e09ec086829f068a0bf464342699e8618d431d810901fa040c76c8e1f1bfa304c9748c611e1e3a9c16188ce81bb07bc7a18295233a037408480fd1db20c4c70f41ef892209a206ec0dd06ea398c0b2836f1e66327401d91db10ce32ca06ec295233a0bf41b78f3306ea398c31a863b196a219c4278ccb1db20c4c70f81ef2d2603746fe85110a2e4ba47a08ea72c320a1c7a54ccb8c6a0a0c8b78ea682a3218c0a88cb586ea0dbc7318f331967077467f4a4b85461f4495642698c6a18dc7a184a114963d1c3e8947082a33b0c446887902a20dc465a8f4b050209a432f8f41199632cc1314ccb9e661d8435f8813004e3d340bd86c90ede0bf418282ff083a104c20c8e1f1db20a7c086872f19960f3c0fa926099973d0c60a8a5d03ea33047fb91fb02da3326083822284d33ccc134826705fe08bc65bced9262e3a9a65acf330ec21afc7a68ec30d8e1db436486350c6e1f3439494710e563d0c25684b91db20c8c7a0852f0b423d1c17f858f0a2a32da659c22f15e63a9a0a8c8631cc6059408c8151194f163431b86390b2216547a3949b1e81328e0ed8e1f021a0c54a2e81d31d09327e027828110613276027804d1d860dd47314c87809e3a9ca0c822f24a9321633b8f4a8fdb12443f684991903297c7a04c798e563d32529c49114a6292a632c2eb28b5318605193d898670e4c12e814b2641304e05180c8968b55a41d28f0f0586070c05d4b31813618dc31c9465293a3d0c288851d29d23d02596c27f04c52ca607c81051c2d2c9677994311de12c8e54692af13ed2c6e14b92ac962f074c0ea8e0e886b10d402b86bf0d92109c90584358ede10d2552c0430c7618e4055812700692a8e0fd8136953f21dc1104a7b9cb239bc32f8e6494f3270c7a84a6d8a2245c252dca5b094a128c7af4a5ba5f63dba512c499092e3dba506c6350c722d124e1cf670cbe3b1a497c6d50efa538c94147ed893e12947a344d79e8219047544435844e55921b0c6411d590cf67bd8f4d0c823aca113c19d033e465a03dc07b19462d7c1f28c7880f701ec69a83f9173501ee1f18c60804f009c3b086bf0d6e01ec40d8227154a2a8419e87332db6458a19ec027023a089c6408aa1154a18d431d807b0eb2206c51282550d7e1adc34f833d0e6e0d8454081132d310d8635f86b7004e01ec40d833d0e6e1a7c6b0811d044e320454f8aa315422a9431a8d5f0c761d6451282550f621d843eb836102fa33847e7824501ea15447538e9d1a72116c34d8ebe86c3089c01387610cea047464086351abe1dbc1c59321081259b42108d1519c20cfe957963527510cf603d869f0cea18d41138d5f004e047464086d915422a943ac881b0d6e1ffc1e8876119c21fb47e78a810869089e31d8635004e047403d87591036289412a86b70ec21afc3638227067a27e4b6c925f0faa1f5c0be8a5f1ac21cb426b8fcf0e4e0444086833f0a66009c40d876124be35843ac87d714be18ec31a811d144a095431b83611bba36646be96bd08e241246d843618ec21d643ea86750c6e0d844978d0519ca33a4b5e8471209233ba1b0d04906c124be9188245146632d226bc6c70c6a1adc0208b171416296496f824514662aca19ec227004e047403d87591036289435b87610d7e1b1c3b383a7067a) (q (ReplayFast.packedGroup 6 0xbfe27e952e83d72f642f08bb081bb178c2f28d70802703747a482ff1d0a17240098dfd03725402009c0dd1e920bfc74285c90d8e1db40098e4100861d8435b86370c7618e40f580530146516ca468035023a14140928e63194e0e7c2d584a928090e7e6cf8bcb0bca368a0f5c2ff1d0a037435f86c71c3e07ac28885350a7212a4134858d073e4c3c731439f8eda1d6452f858083d7387c06e876d0eb207ac2c0839f0a3614747a18f41096a297a1cfc0dd1e920bfc74285c90c3a36320f5c2ff1d0a387c0f580dd1e9217243b687610c6e18e47318ca7073e3124620861b0b4a16ac7a184b509110e7e0ff82ff8d8e1db40098e410ec21afc09381ef05fe37f47f280a500aa01645028d930352398c29c91b1194e362456442ff802639040f780b705fe1b1c35b80dd0a1a387c7a486bf1e8614d43da861b0a3635a217fc0131c8207bc70f80f701ba3d2417f81151db2078c30e81c51662212c54e8aff10ee32cc11181731de90bfe0098e4105fe12d436386b701ba02dc28681ef1c3e03dc04d8f490d7e154c288853914be398c0f880d9153a21dc198c61d038a059c11142ff81ba3a8a10fc11309fa034408e85ee81bb004c720857301ba18847a341ef80a62a9206ec1ef1e8e03740098e4100861d843b6821f0b1a16946c994eb0b4205e4092852708fa465c70f82ff0bda0cc42a6947a86630474a978dfd01ee00e402580131c8205e4021827902ea078c0318b310fda2a747a58877054644fc394901304510bfe0f7876d0ec2037410f85a129d6149c7b585ee843f3d1c2e9863504d23d042c78bcd1b4e087c6d685ef09fa0bfc6458331047a24ba198c6351b4e1b543be86371b521b2435b82f905ea0f443fa89691d6a190c33a867707961cbc89642ff8c6a369c36a877d15f625a475a8649048a33b210fcbcd023a17b4a97821f1bf909a631b863912d5087e64580b91ad507be00985731c8103760098e41091e037474281d903de398c0b3839f10d6244419841ef81ba3a140ec848f002639040218055024a465c0f780a31bfa06b417f8f43020e05d4549826883df004c7208125008601548cb8099091e07bc7a186bf0d8e387c29a851b28ca2f0c426857304262c841348f4681bb123c7a180131c82010c09385731e8e05d410f826912122a7443080dd00aa4b6c8cb8e1f0132519206ecf4702ea03740a98e62891f3d0c0098e410c3e0bfa1cfc11f194e053a0f7c0131c8207bc0ba82fe83df3d0c0f78e8503b2041c0098e41045221ec590833184d20bfe2b98f4684d33d0c0098e41094216c4653821f024a398a10fc0131c82010c35f86c70c6e18e42c68ca70b1e398c7a080552ab6123cb65919683df041c0098e410ae63d1c0ba84a101ba08a443d8b21002639044d08e63194e16c206ec0131c82010c0ef81e31cc6387c02a92da8027037477a816f03de004c10f8ed904d237f417f8ff7088a04140e08f492a163d0c31183311e6607948ec8228866307bc00981bf1e1e3fdc1de81a5043e3b6408280dd1dea11140f780131fee05bc0e881f70452398c43b8119194e2184a37426983de06f4009421f83de004c10f81bd1bf9087e0f780131fee06fcb488f0e83df037477a8289050a32da009c1ef1e86037477a816f0026398c08c82691bfa0bfc09e821f02125b6476c42ff81ba3bd431a863b06ba0d6c7538f0f05d60962134c0131cc604640f78f4301ba3bd40b786350206087c09e835d28063a9a10fc119009a3d0c06e8ef502de00ec31b863910aa216c43091db092212547a094bb0915004e0f78f4301ba3bd40b7803b0c6e015417f8269117a216c08383311c3e012c4188883043e3a9c1ae944f027a3a1408b8013048e092c4558dfd058e3b645c0839f18f23212455c63b0c720104b66421f83de3d0c08382ff0662387c06e93171db2012c77a816f007618d431d916f04b23b0c161821e866307bc7a1810704d2216c17f805501ba3bd40b7803b0c6a18ec1988ed911563a9c02292db1d0a046c09e835b22de4fc412c8f0f1d863d2c16182eb193e37f457f88a8915709a442d83311db207bc7a1810705fe015406e8ef502de00ec1ae944f027a3a14003801325b620c402088831bfa0b1c123433181ba3bd498b8ea7289e3a140fa956d2a2109a60f78f43110a0cc408480fd04d23b6470f8ec306670a4c189919c866307bc7a182ff01ba3bd40b7803b0d7e1adc8ed8051009e012c7a08ec31c3e0cc404a84ad233a0c4c39a4331807607bc7a182ff01ba3bd40b791db00a23d0448186370c72122452f85111e8e187c2a242ff8922128424a8c811e8d07be0f78e850236037477a833106660bfc76c8445270122a604e810101750cce0f78e8501ba3bd4198816f027200ec3b0876d0ede1d9c31a86370c7618e43ac835d06b63a9c7878045262e095c9f8802504b245bc1758ed9012a3d2c1618ec31bfa0404027942d108220d4a3f87ed1e8250148d041ef81ba3bd40b7813903de041407f80f91db237f470f931700825a4402992db22be398c65381df265507be06e8ef503de111419941ef81ba3bd419886350c7607bc1ae835b1d4e3c3c022802504b245bc17582c31d8637f445480bb0132465c0968c331cc522a64208845115a2a8a198c28d05123d2c3968ed883df037477a816f03de08840e888ab108222a419882ff01ba) (ReplayFast.packedGroup 6 0x142c23584b309223dd46cc854688cf05d40a380130c6a18e435b80c30d8e142c23584a70966124404a808118de055c02386370b1a119c6c38f751eb2347c6cc955b176e07442388a2e88cf1adc363850b0ec21d64233828d050e25ac4c387d91dfa071427086491771261e57988d31d52164c1ba8e5692d737bc5798df488cf25ac31a863b08ce095c6b8496b93424fe2233c175020e055c8ed8831121e2bfc2db87b108ce25ac9808a4692d7055c57b446783de163c7ab8dff1c4207146be4147802618d431c86b701861b1c285846b094e12cc24881571ebe38047b38f5102ea00e407f8051028e163c0314147851a0a1c77c8af31d55030e00980470eda1d6451d80c301ea041c082823f1dba014c051919712d6161402980470146465c0a3846692d725ac150814723bd030e3b68759018616124c2c1d51a7125664ac8e910356392a4acc1b1038238c23f6cf63038239120b1c0490c6a058c33b867f130a01da0b1c0490c6a18dc58589870d0601da061c1630026030c3f647c38f8606c40d78f22891f015424747ed88ce05223e1ce91038e39fa233c0291476011c35f86c90c6a1adc31d87350f86032497493d908ce50aa3e1c02900461afc35b873527b204441a0809682c7004c51d80c314b6055c023876d0c6a18ec31c87590126024403e816308d616140a384d3134249345788257006a028c3e187ed1d2a35a471447ed94b61fb46b48e231c4a38643d989588fdb3a347448d0712b11f0e00980470f86291c55e81b11d1a39d43f68e54957b3db475787ed1cd9291e68381b1148d030e0098a3b02ae011c3b086c90ede18d431d86390cea12cc4b5846b0272030c048807d028e05fc3588fe5006a41e4062872b1036101c1e694211a1a31ec5d28cdb1aaa353c1f283470dba1e0491d40c38c6a18e400984b308d6134c4b58a3b02ae18dc55e8175018601648b891291fca14442c68c811ec63a147444c818942150490885b081872af40ba86350c72004c259846b09a625ac51d815701863d447ab84a1125e01fc13c82a3052e0a741508fe51dee3b147548edb1d0e013c01e844503623672061cabd0c6a18e400984b308d6134c4b58a3b02ae1d843b680c3190224bc74488ab1fca169c73385931599320624b805102ea01fc13c82a3053a0a847f28e791cea36cc01e931300c607442c685932ab63952061cabd092e01440ba86350c72004c259846b09a625ac51d8157018606c47b193f11d5e00f4497827905460a848ed8063248221f42c68c8104520744aad492f8d621ec44ac40c3830a125c02881750c6a18e400984b308d6134c51d80470c763a6475386b10f6224bc02a81250186477a753c27905460a741508ef91d563a9c76e4e99892e01440ba86350c72004c259846b09a618dc2a389591202241c3d88b2110fe1a8c2bf85b1044609e42c6859303a220d4aad803d1cad2af631a8639002612cc235896b1476055c55e8fe51d323a32753c445007a367274ccf6d1d0b06c4738c5c917a9398e0ea94c6957b3d7c02980591f6638947aa8517157924be4ac8e891ea224bc7334d179a2e3022152c4450549396e3948f709c8335c47038e031c0a37bc0ba86251c81037e07c863700262a3c8948a251bc64fe451d8d7101be381c7018e051bd637fc6f786250b263906143806281bf004c51d8d7101f218d431c84af08d6134c02386bf0c76026ca698841107a20d454e827911a6359402b82fd006a025c06b811501be076c34d836f1cb938b60e98d049bbf18dc00984af151e44a451293f90c6a18e423584d30eda1d642c28a3b008e18ec5798d711bbe014c08781ef006a459c04c8279053e378470fc10501fe37ca6f0cde31bc220c457f80bd1bfb380c3128e04944b28947aa84a51eb1378e0ba81671cd537868ed883110fa2bfc11180bd1bd6074c6f64ddf9ae24fe47148e251c4e384c6f38e0f1c4212940ba8625050e03fc6eec59300c536c6028804f1d8936667b384e11c0d36366408f569afb1384a694d7982ea05cc77d4d71807a00e46f74d698096004c31b81d51ac6088c17e887710fa2a74861851122e235948ed803d1d56531c7544d6584f246744694d6383aa56f4a83423f820e08fa6b0c8790c6e18ec418822b11a62c944a094209abf38347218e451a73145c5174d35807600f47194d318d7e1b1c29793089a3f3dbca148f589a3339bc24c8e649a0f3a3474a87b31cf5341608f8b969a071f346044d01a62e1cd2674c50129193396293917099b31afc35b8730999f05949954ccd8a2217fcaf94ccb8c6e32de2a4917099671afc35b8734994f0594b3b485191262142438c5c90b2a21c264ec7291c11321624b951899033db42c98e6c98f30f8c3fa4c6f8eda18d431c8759299211aa619c853120e15125f4c6d50efa469a5ddc0d30d7e1b1c31b853522e12ec62c98b96968b1ecc1e54a3b8c6a18e42578a3a96633d5c2ca8e6c95f710640134aa59a02347a551c77d0daa5992549ca930b1e16447324a939eaa165473549f38c6a18e40528501252652b2455c055025a22aa4b5c76d0c6a18e43ac84b318dd258e2558a5e925f164ca5148bd8b62242443081529177014c94d47eda59a258a3dac1812901123e092919688fb4c44247847c8c9318d431b93fc8c37189c0e28bb2891f17642ee8d7888fb4c445f185d51775))) (q (ReplayFast.packedGroup 6 0x4c05f8a0d0af6119c10a81470ec21d643ec8d7914b6050c02583b9071a18a47008ce91c45050e05f80130af6283430d8f5f1c92380c08389f3046220c40a192ea8c3702fc009857b141a1ecc1e5862923f2380428089f3291a3ce4975823f0b67046c12644678d7e1adc6808d348773004c05f8215028e1d843ac87d900962d141c6ce0319d23892118c0bf002620c403b8857122254547248e0326de27cc7464215842a0a2c14682871da64c5c74e42159e020a241428ee5262e3ac20a3c0db01fe00e43b087590fb235e400980bf141a296c31b863b042a3dbc78082190af6051c727946908764f8c1cb8f3b028a250442d968f1d99086600981bd0af6393a10ac0bf0026085410c81bd0af638e210cc0db0ec21d643ec9408842b036c3b087590fb2004c05f8215168a15ec724421581b61d843ac87d9037a50220a3c9bf2431036e00980bf141a47ea061c0130af602fe3b687590186161406d81471bfa07140d68e9122aa02fc06d8147042a0864105876d0eb2004c2c28637007207140d68f6d1eea3bf474884a50f660a340f78e270096026ca5f8077109a2444a4e85b30a2245c44d08d8c828f036c3b687590b0a08c401c80ff038a06b47b68e9102ea07bc8aa8e271dfa012c05f8f75094a1ecc1469218817f036c0e2876d0eb2004c0a384af0b0a06b474881ef1c4e026c8aa8efd01fe18d431c846b09a61cb41dc93f11dc24904765869b1d5e0c0416393b7017d08c606d876d0eb2051c2c280c31c0a06c46f69155193a37d470187610eb2381c3ec8b4481bf0e6c35840db8c361db43ac8013028e12bc2c286350c7211ac06180470ec21dbc31b863b0462036c06f855108ce2c2c07f838d0c8e25041499167012e05e41c546479dca2af4770438d8026011c0a384af0462191c06f861b02ea030c31b8467161600e44d98ce5132226e41c68f149367030c0a38013095e186c118804701be119c58580390c8e05d45128db1136620d442089b881bf08c40a38055004601f44fc8ddf15e6037a4dcc2310c3605d431a86390026051c257846b09a6030c023863708ce2c2c4dc80bd22520264547815d232d191e31a863b0c8d26e601c80bd29a6003c7148e15289638824d9c2310c3605d431a86390026051c257846b09a61db43ac85850186011c31d8053021e119c58580ff1366191e13c825711a5119e3b087591371036e118861b02ea18d431c8013028e12bc23584d30eda1d642c280c3008e1d8431b810508ce036c029810f19ca28943238db113662c2c4dcca810fb126ce0f78039106a209c42080bd01320034007809d091e39dc9bc8e548c8f08c431b8013028e036c6728a250eda1d64257858503de119c082861b02ea18d431c846b09a6030c0238a2f1616191c02889b3137226fc33b8f588c8f00e431a910d106a0b0c163884122c2529c73a40db8026051c257823108ce041430d81750c6a18e423584d30186011c06d8991145e2c2c1c686469617381c7028abd8c4a5022517c7610eb21f641d38156932318d431c84af08d618dc028804b196e38821c6c4a5071a38a2323c0390c6a20d4886884105860b1ca6991611c25119e145828305123ac45798f00871b18d431c8013095e11ac2698637144a45c4288846681b7041419682310c3605d431a86390026051c257846b09a6030c97993db071a00e406d8ecd1c2a1294ae340db8186051c31a8639002612bc235861b04620e3401c93db065a4bcc082817509a6036c7148e27094a327c312910d104e367457f832f111602f4007826281b700e431b94d30602210441e8835153a289453680da871b1b2435f832d064a38146f38df10c4a0c045b442318c3605d43b687590026051c2c280c30ec21afc364876f0e5a387c1dc8647064a08c46f88de71c0a37cc180862513224e846b18d171bda0e341c481f7034908c600984af0e5a05d431a863908d6134c1188ee11c2e1894a698aff10f2261e0f182228c8f0ee43b687590b0a1d843b7863700a6339468b838d071216841b943b980ae261a118c1750c6a18e400984af08d6134c1188ecb1c2a1894a6989af15fe345c43c8eb90467111411542318d921afc00984af0e5a0c9433a86350c7211ac269827d145e534c1808841107a2dac5b193a3111e2a7413196932a0e08bc118823303c20ee4b1a8646945f004c3b0876f1c4e18944d78d1713420e3230dca2f0c35291e15191de945f396c0a349879636345c1cd461b8eda1d640098147095e161431a863908d6134c0618e0301fe28bc57f861b00723dbc4c38a251d9232f464f4a2f817a534c04e8e2503de3a324c3c1470186380c30d8a251ede3d5402880ff007218d431c8013095e11ac269876d0eb216144c38e2503de0ccc7468edf013a0a2c4d08de0930f03fc01c86370c76534c420883d153a261c13b82fd2d2607840ed8f37070239aa4c3c279052a35e4a3f461b8c6a18e400984af08d6134c31b917119ca1444712846783c64cba0abc6bf0d9218dc31d829504ee455c1b7811524dd051e06186c70d6e142c0a381571eda380c270861a82af051c00986350c721adc06186c70a1611ac25384b3092202540ab817508ce16c44878903130e240c0838547145e00e42708f5700a2476c14682871dfa2bcc7574a2f8c6a18ec6ff805104ae39024c3c107002618d431c86b70d8e) (q (ReplayFast.packedGroup 6 0x290212ac16d0026000c2b7857718de134c08c94d9286e216c42f885703b6221446b88791c4e384c70a8e1d119e17ac1f7822a846308fc00980030ade3d8c7118e6703b6523a0b0c6c70d7e016429980570092015411f816d0026000c2b7863718ba05847558f191c46399c1af81db2656293c2388a4082c3004c001856f0c4e12547578e6d1d9609ec65341438286188c06d816d0c7618d49748013000615dc8af80c3028a217445f8a3b1df23aac0b082850739050e009800301b6030c0b6863b0c6a4ba42bb915f028a217445f8a3b028601b40838ef902c20e720a1c0130006036c061816d0c7618d4974857722be051442b887910b228ec31b822b164a25040b081430cea32820b0cef908823c620a1c8790456050c00980030aee34d42b78c6f09a6128c64f8d6126f64d320a1cf0108823ca206dc013000615dc31d863525d234d40888a3b018615bc25880471c96391471e8627020e036c02a817d14be481404b8e431c7209e4028849502e611046ce40db8026000c2bb8e2f2db2059c00980030aee28ec722856f1c96189c08880c318de134c25880472d164814706805903b6390c24a8d5e8187004c001856f0aee4fac05f96910186392c0e38e3c8187004c001856f038206fc79140bf8026000c2b7857712b1000e00986350c7202fc5068003096611ac2bd84d30a02050c15080c301b624bc72481bd1c05050e00980bf141a18d431c8003096611ac280857b282619d42e981431c92380c0de91fb17ba2a8c5f14143802602fc5068003096618d431c846b0a0215ec26994130d921adc06192f901b624bc14e8dc481b738040de8e44818702fc00186750ba6030c5518013017e283431a91fb17b9030e00980bf141a18d431c80030966504c8fd8be2800718d431b863b000609e40618f6f01b60a2c1408edf1d924ba412a82768187030c0018143002602fc5068a5b0c6a18e40b082870462140423584a707f60dbc1ba8af31c663aac7528e571d5218a408c81dd17610fee31a863b25e64ba446942318006050c11880c300060584143814304f20a2c233806d06ea0fea233caf31d350fee31b863b04ee0bf41b7833304aa38cc6f78ea51cae384c0ee9693225e33fa12ac6350c760954ab492a684632bcc469421986ea234cab48ebd086e0dc476041618186000c0a18013017e28349f98e4f15e6058210ac10d18c10586036801311a63594758836f05fa0a0c1ba8f3b1dca39bc0ee833319fe38a44339433109e3a54b4989f31c0d051e0d694a281b73dbc1438eac8007004c05f857b000639241fd8143028e058c00980bf141a3d7c0838a5b07723a3406d89f31c05036e0018013017e283452d83fb1c923d7c0838143028e058c1dc8e8d00763dbc7aa947f10f6036c02381bd26ee088c735805525b60dc471281e11e6d051e06d8013017e28340018f5f020e050c1c98a5b0c6a18dc31c9171094e1444235857b09a614041fd8e490a82380c10c81bd120226b441a4003802602fc5068231000618a40a18013017e283452d821502c605d431a8639028e00ec418807715fe215c47b816108d6023c23383b925d6191c99a8e008c8f3d449b89377002a399c23b837514f1058600980bf141a18a426985010c8e38020a3c003002602fc506857b23f1024e4188aff0719000e0a18013017e283452d821502c6051c0ba83930006134c2bd896b0126086403181610b1e390a0b0c16302ea0e4c10c921900c62bdc0de858f1bfd024e05f8013141a296c0a182150c7218d400184d30af625ac4c8846b0126023c0b1817513e652340658029013226cc01d83b9106a018c7438e11109a16342c994611caa07440b049b39c8638c470685171866398a4c8c16302ea004c50684671c8a00ec031496b8026283411f948d2815000e00980bf141a08c405f8013141a296c0a18147042a000c0b18175072625ac4c8821900ee241c506857b0a8e39124c8c013141a15ec2808e451c86145ca468e0c92d702fc0098a0d14b6050c10a816302ea00ec03b890700c6151c2334647837a186e9cc80bc871b06b4a534219807a00e44b541639b620dd49fc400382ea004c50680470c6a08641c684670a8224044838859164216dc0b180030af6390c01d936f00ee3a1c02593f925b63882001c8df28fe000c23a867715d5119e0098a0d0b1e3d421dcc1ab0b650e360098a0d046303d411f940b014652b210cc1750b6224244768219020e041411f8f511dba11e419989c2843316c44878c81287e3d4210ac013017e283431a86370c7245c425391290a2211ac2c6857b09a6140406d940b02ea16c464089111c02391401c81bd135a01da0a3c175002602fc50686350c6e18e47b393f3020e051c8b884a722521444235858d09a632020a3c175002602fc50693f3028e381c10c8f67020e296c7ac8051007220d443d822303a220c442b81430af6018c727858d1a3e4dc40bd811702c1051e7ac8051002602fc5068f67020e4fcc0ba8a5b0af6393c01d82308287004c05f8a0d14b618d431c8d79042a051c0a18f6f1ece381c9f981070af61404727846b0076129c7ac80510463018c4188d1f10ae22ac9b78e948287004c05f8215028e35e45068a5b0c6a18e42bd81431df63be46fa8e390c52041c280803b08d6129c77b805100c620c42c988571cba4dbc4558e7a8287) (ReplayFast.packedGroup 6 0x390c061850b1c8a189c24a8547120201c405f88ab1c5e059c06d84451c7239446818e4f051651fc5798d3481b7004c00185770d6e15bc63786c71c86030c2858071017e22ac7178167014a134c0248e37020a391424a8e4b0c4e151c483887f120a22b411481d103b6383408580eb28b60bf4161833480e3004c001856f0aee31bc26980491c6e041472180c31c8a125472586270a8e241c43f8905115a1adc363850b01b60894115807102ce0cdc71782fd115638c40ea8d311c19036e00980030aee390c06180491c6e1adc35f84451c72394468187348187004c00185770186393c00980030aee1ca472840c38026000c2bb8a3b1bd200e42b793eb00a2012471b810518de134c25880470d7e1b2431b828b0932036c71c818302ae030c71a810f0cbe0c9470694d30602210441e8cbf106a2a74106969281b712640248013000615dc71b828b147637a401c856f27d601440828e4b02e6111430e8d9c8187012400980030aee38dc51d8de90ade4fac25880470d921adc31b818322ae38d432f80c31c1a014c8f093e5053638cc1638b5a8187004c00185770962060c02391571c6a197c6f4856f27d6012471b8c6f09a61afc364863701a6534c18083251082289c447809704ca0a6c1178e328093004c001856f0aee31bc25880470d8e1adc06d850b022a1cb40b08e4f0432390c024828d050238e4a4a8e348093058400980030aee012471c817301b637a407f80390d6e15bc63786c70a161cb47278143022a030c2698051093251fc6ce88410876534c1c68e3f1c1a3184718404981b6004c001857702c237a407f803909621adc2b78c6f0d8e142c3968e4f022a030c26980472d164814706805500920164a698e2f1c8621040b3935482c3050c00980030d6e15bc2bb8c6f0d8e036c285872d0c6e058407f80f91c0e379c67283332d1637fc6f893171bea197c6f7835d19ed05860b68013000612c435b856f0aee31bc36380db0a161cb408a80c3008e05844208859028a536498b83fb27da39bc02a920487f7004c0018161108208640b693170ade15dc637803b0d6e1b1c06d850b0e5e3d6c759828728fd086600980030d6e15bc2bb8c6f0d8e036c665850a82c31adc00980030ade15dc63786c701b6142c31b84b307f6058465b8dfe82c312cc1fd821902da0584009800309621adc2b7857718de1b1c06d850b0e5a030c26980470462534c05e8099000a003412694a50bd6015452f9197025a3a1a2f5c6371a32339470744b382c2004c00186b70ade15dc63786c701b6142c39680c309a6011c703823129a63a54714805325b611c6a528e6e87f701440b6803b0d6e004c001856f0aee31bc36380db0a16045406184d30962011c24c8219194e20c41268857001a02f46f5931700aa37bc902950d1be9086635b8013000615bc2bb8c6f0d8e036c28581150962011c1468287050208646fa94951be1086600980030d6e15bc2bb8c6f0d8e036c285872d0186134ca69872305860e9446983331c25058600980030d6e15bc2bb8c6f0d8e036c285872d0186134c7258e051eea11c40b680ff1eae014424c816129a602f43918e27001a0b0c199824d074a234a0b0c013000615bc35b857718de1b1c06d850b0e5a3dd42388f570932381407f8e4b02da00ec0a180c310822bfc42c947f10f2327ca6c828d045639b410c8efc8287036c00980030ade15dc63784d30286187470280ff08e23d5c1fd81611d2111c600980030ade036c70286b70aee31bc363850b0186134c258863722e2339452f85111c4e39b40f8932e87f7004c001856f01b6187470280ff0d6e15dc63786c70a161cb47ba814302da00ec06184d309320fec71394d310822bfc42c947f193e53641468ecb1cda0dd477e43fb8026000c2b786b70aee31bc36380db0a161cb430e8f751c0a050c023805306664b6c765900b1cd908c607f8161a6de4b1c1c641438d6e004c001856f0aee31bc36380db0a161cbc72840db81b6188c0098a3b01b6000c2b785ca81b7036cb4881110c7618d497480131476000c2bb84b1008e1db43b78143020e08fc7228eab1d12014c05183332d164dbc8cb8ec71df2217409b835d02fa025c150934f1ecd050e06d9691002628ec06180030ade15dc63784d30286391471881611c1a07541188853153a241c43b822300e615045dd85171c8508c60ea8013000615dc31b8e63218629b472141618c7618d49748013000615dc0a18e331476391406d96911a6a030c2b78c6f09a612c4023876d0ede014c05183332d16465c71a8e39026e013c13d817314be390c24a959e8287044400980c30006011c0a1805301465a2c8cb8117286e0744ab680ea8287036cb4881110c7618d497480131476030c00184b1008e050c90281610462095472a863b0c6a4ba400980030aee044402384b1240a036cb488b6d14763a2435f86c70c6e05f452f80970a660a841498e771d0e3a5428b8ce684ab046c0ea9436846305b40098003096238647088e231c26383c1428a5f1c42014424a83b882c3052c0b0414382da015402c82310286058608c9437162e35fa0a1c013000615bc2bb8c6f09a639947078e55092a261206dc1110c7618d497480131476030c00184b1008e1afc36380db02865a2c902823f00aa015c02c853302c208c412a8e651c1e395c730851706be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3c6403583351102221442d83371cce04f6455848f282a39141af813c866f01ac03680f526f10cd6117806d04920b0c9ec420d845e01b4a24404980d601bc0244071802603e4038872f1c55064e293824680e301c43ac950b000611640298fe50eda1622061c00308b2135c32f87b880e3014c02080a3232e004c199872d0c7618d4974805d01ea1dbc038819323ce03bc17e894d041a091c0ac8117000618dc72a8e571cb2399453d822f089609945ca80c31119091e31b863929d1083646080128327004c39681930e5e3dea0c9c63b002618d497480a300e2144429380f5041a07640c9420d8666000c3b086bf0d921dbc31b8e771cea3954743945f045e086432f88f510260f3c7418b951126009c20c8264832718ec009863525d21cb405180710a22149c3b0833300da03d400184590d7e083410c88130326009c07582fd048e1ee426b945f0cbe4c9a123c635189617d4628421983f60c54075420d800618d431b8e5714f650343208b9d1b7d064e05180530082465c0ac82008187000c01f86350c6e08bc3208821032636fa038c1df0026028c0298041232e032431d863525d2045ca068071066601ac03780f50006030c07785110a4e0834762844b0b2a0126024814e841b045c035814d00de01b4434886310ce2184443886f11e621dc10681b104323aa4789861d0b9208bc112819907aa0f4c1234219a912000a106c00329123a1a06dc44b08e5030e31d80130c6a4ba405180530082465c199806d05fa036c43480c3112639dca688e7481b7045c035814c8187004c18a82fd01460324199863b0c6a4ba4036886911aa224c06d80c31d4a534476040db9d7a534475040c3886e0eb420f407180260ccc035806d01ea3abc7658e91045e074c03880ef05fa02fe448814c80e3052c035806f000614442938b311eae053c225804990ce23cc2394013820a041c5948e1f1dba028c009940d1dc1004e0828e1f1652014c00985d3000611643b687590b123f94a848e78802707040d88e371fca39e2001c0130092000c70f8a3b0185000e038816d0076012400980030ade15dc63784b1008e1b1c35b820d017e142c9f580db10c6086419a8f75066e08849208f770306055c3e785c71d96163464f8943093239b452f8f56866f086400980030ade15dc63784d300e202fc70282311d22011c0ef8e6d00aa4b6c0f18e26866b086400980030ade15dc63780bf0d6e1b1c28587291eed08ce145828d050e119c76940bf802628ec05f80030ade058410cc61d017d083605f80710026000c2b7857710f2036c9f581c1147605863118f6281b7004c001807110ae4dbc05f856f0aee31bc269814329b2036c51d81611156399c3138e6c82c302fc00980030ade3a243138e9081b702fc00980030ade187470240bf80e205b401d80490026000c2b7857718de134c05f8a3b1c3e4fac06d821902c221e443d81431be632d46ff41618026000c2bb856f017e28ec9f580491c3e01c40b68c6f09a608ac1068857028653646f981611bd610f41b88dfa841b01c40b68013000602fc51d80491c3e086406d8675007612c402386350c6e08340c1815725e6058c41884991eb61f3c1e586810cfa372a10cc0bf0026000c2b78577199631ba106c07102da004c00185770ade02fc51d93eb0092387c11181d10456036c01d8c6f09a618dc0b0820d046216ec6d99129256e4fe410c828d088a20c424c8eda843301c40248ed31dee3974145849926ed083600980bf14760584001804901b6387c038816d007615bc2bb8c6f0c6e0f2c2a49171041a3b4c77b828b00a21264418420d80e2012400980030ade15dc63784d3051a11141cb8edb0932210a0b0c0491be611146fa40db8026000c2bb856f017e28ec9f580491c3e01c40b680db02c2083443c822b0e52404a106c013000615dc2b793eb0092387c038816d18de134c42b8143028a37d41ae93f11bdd058606d8013000615dc2b780bf14764fac0248e1f00e205b463784d31c0e4f8c0a1949081b7004c00185770ade02fc51d93eb0092387c038816d18de134c25887610eda060c5258e071dca036c236814310f208ac21e8f7b1e761f3c1b885ab0b8d050e57f88570c3502fe35f86b7009202fc39a40db80e2004c001856f09623dd47ac8a5f08e102fe0018013017e1f4460440bf818601c40b6803b0092004c001856f096215dc35f86350d6e18dc39b87cb0afe1a8c03f8279052e02fc8b88db101b6216441a8143092a1fb477c950d1d55050e0388013000615bc7ab8ea91dee0704a8640db818601c40b680490026000c2b7857718de134c43d890101b6151c24a8edb1eae3bdc22281c10455036e061807102da012400980030ade15dc3f68edd04663be2061c049020e041476e40bf80e205b40248013000615bc2bb8c6f09a6144405f887b120214fc3f68ef91dba1114082822a817f1b1c35f852f10b21adc00980030ade15dc63786c70a1601c40b684b1008e1afc31b912914be163429a80a3232e045c09f8cdd00e205b49a440718092004c001856f0aee31bc26984b10c6e392c71b810500e245c48948a5f0a2216ec717861d03be059c05f8c091c7215242228e45045231d429f40bf8026000c31b80710ade15dc8b8804918de1afc35b960e80e3012400980030aee38dc082856f1c9631bc26986c70d6e) (ReplayFast.packedGroup 6 0x186c52e888114e5186e042861b152e26f4859820913d123063be877f112122ee2b38a1f0bea2882456c5670086011c3c887991452510c50d489b8ace226c20c840f1425226e2b3889b1422284c20a89cb239a413244dc413083a29744e791cd113522961568c5487f70fec78248918a7e292232ac6e10ca922068848567248e469437e961d0f32220415683d9101122065378a65211a298c2ff8a668c3741f430d87972c3a58e44e7461ba0fa22044f3908d0c36182c4ec48818c1e185c571908d156d195602280470ca921fe37286e713f521be0238a3705822c2242ec6e500f1214e1f4899890871b8c20f48258082011402390971f6a431416587fb2175201e94c922722310eb61d68043008256aa3f6c047146e2c423dcc04d194d1e7e3cf868f0fa51c8e3918acb0bea2b1a391c5fb0c0e2b82388c3f713191a2620395408cfb44943f783e31469196620793a88c8f0914b3f461ba0fa274a2c5c2b925860d3c8dd82750f5a54fc2c545eb848a3eb21fdc041008e57941fd457f810a010c02380890b064e742c44567810e02140418089003d14fe02280470f1a11c226bc62d193512ce122954088e31b8432c4207840e273c4ef8207043626221d6c04300822292103c207150e081c105899c864f0f64b2e4207842208244d541c99f1e06b480f405f94d60d7c53a401fa8f651f402f80970392135c074801f040e5664167cadd15ce17c4581401f80be025c0e484d709661f7c0748713085a007c02280472b3214fc13a848b1bae14c4a8786bb0d9612ec36384c70a760c9c782832d236e1cb4397952d0a161b5c1d68471048a159c2bf85bf055604bc8ca917f0782061420382050f161ff41c287730ba615542f582cf017226ac2fd89a48bd7226444f91bd11f6174427380b9134d16fe316893b113243722bfc3d107ce0f6c88d8a5c8acf201c850453f81d210b400f953f06421b3c6eb91c70e5a4d4a1d6c3ad13f9142e9838ace8967072426b80e900be025ca3d947d040f12cc10344d780be025c1fd805f012e56645618b030be62b9a1fdc3fb15c217fc55b44b3a0fa06a2238ca5908cf29142fa8a42883f206cb4643fb8bea182c55d43ad94160e462fd8a0086e74abc1ed922c86bf1e2438841c980be025cacc81c915ce27643018ae08393017c04b81c92b3227ac2fb8b028393183c2fa89de80bf566402980590392017c562913b066e2ba421689ed0bee2c1a02fc0592b32072402b805f13da10b48c28adf0c0a2ba219bc05700a61b3c361832a8393072419b835f156a181c55c435f8c22182c564433780b2015c02a87af0b561dc41c8842d066e183c30b8ab8866f275430589da8393016402b805300aa1c4ca87832b085a07243d794588393072430a860f159107264eb860713b5017e3068ae880bb043c293855280b7129cb2d400980b6002c0048007000a01741af81c900be4ee219ac19d06ae559216bc0fd299909a60e981670b7d091e3f29214847f159c2bc877284330b6c93d420f80061164344413d808218ec31c88ba80e3000c22c8ea280d7164471640179b82000a009c06f000603fc07c801300d6502c6f3872d0666381c6f881931bfe112c32f80171bd601c46f6811f03a604f423b853702a904f60c985951bfd01c600181931bfe112c0f78de903be1654a5c8942802f03fc035801328161cb470380f91bce0ccc6f881931bfe197c038805325b6005a038c0030c6a18dc022813d1611005e03580ff002603e46f383331be2502c3968e07032637fc32f805300061d843b686c90ede18d431b8ded002e010c0bc80711bf20f345ca83ad1bf607ec1b985a123c2076414c8c5b027b19046f74071802e010c247806b01fe004c07c8de7066637c4a05872d1c0e064c6ff865f000618d431b95691bde190403881fb18b6083c6ac40719bda1d8435f86c90ede18d431b8dfb079e075c5ca8c5b01ca204c57d8cc6802f03fc0358ded002603e46f383331be2502c3968e07032637fc32f805301ea000c31a863700e255a46f78641002e2c2410c91971bf6075c0ac8c5a802f01ac07f801301f2379c1998df11bde08bc001940b0e5a381c6f4811b0356064c6ff865f08960174037803f013204f46fd81d7002e209447b887328be11dc3028196827b000c3968e071bde19046f4863503f60dc46fa81d906ba303a038cded1bd206ac1998df10e5a381c364876f1bf20f34038813d1bf607ec1b8931722be076459a413d8c6e0eb40eb8b95166e197c07382471bfd01c61998df10e5a381c0298637043237ec1d681d713322e5459b91970cbe056c1348dfe80d7004c083806b01ea000c22c86350c6e18ec3ac804125d201c411f8c131d56014c05183331e32465c7638117066a19047b38337083e3a241fd848f043204f47228f3510ba0d7c21b81d7117e363c16b8ef926d647ea20fc63b0c6a4ba47558fe51c8a233c161951287f7041c0388013000618ec31a92e91d560cd43208f67047e0ccc02980410146465c07a87610eda1dbc09b8391054201043b0876d0c6e18e418a8d312966454c0c085a4866f041c038863b002618d49748eab047e0ccc763822f00a601040519197022e304c035806d01ea2204442885b027a4de4733413d9e32010409e4335820e18ec009863525d201c4755823f06663b1c11780530082028c8cb81171826)) (q (ReplayFast.packedGroup 6 0x4f1c3738957080206841d6899d133226c4417898c859f011c021944300be0b3a103c6e3040e1cec40b82fa840f081c9d882fa87231ff437883fe840f081c20f435f8856079a103c2fb102a4d8c10343098f024a8217dc05f059b2c0c4cd8aa081431f84359405f8722028454d82cd0142017c04280430082011404382fb07a20b14164825f1f1228e41d4835b1f4d0bee1af80a1151a017c17d881b1472091420f804500823ea4021892c85f7028451c835f01422a3402f8245205a2672166c0a100be0b341e882fb06be097c23382c30ace02140218045010e3e0454683a9048a42441ad902485f70e4416689c100bd0b360508391059a2a6a169c34726350b36050844d00be0aa437e87df0dc60d7c1618567008201140238f8114722a3436c82450b7e424c84d8fa5212e12ec3fd84d9249102861c882fb14aa0bec1af8a4905f6017c0428083010e022405083ed0c7d028622684130dfa017c16687912c3a25dc8bb8dcd0c5a1b6488a80a10dc60aa4197830706221ec417d82c30ace3e0404280830086021c04482d305a203e41849031037a18fa184c043008a011c04380890612111c86396c109b2434405e930d1089111e25d8041008e1fec28689a309b613644124309837a0714afe9036859b0bec5288391089a0bec209805f0dfa0cbc184961d12ee45dc52a8dcd0586159c7c0804300820114023825f10360f4484d9037218e3ee4773895d059a03dc04d816f037a445426c80bd108221640a2430985f60e4452a879705f6017c16185670dc60c2440d93b514990c2652882fb80be0b0c2b38f81089a0cbc20982a90dfa0e443ef804507ce57fc17d879706121f941af86e3088e2c3458e86d9105e091431b87010b7e29cc849909509760eec36844478dc60d7c16185671f02011440d93b5213609145844309964e2c7c3f682c12a9a097444c88a11c150bee226805f2bfe0f9c16185671f020e444ae961d12ee0c44aa682fb0fda2c9a17dc35f161a206c25e89b080bf11341c8805f08b60bec371830913fe566c468832d056629cc51a8a5d0f22104c1cb961d12f620b442984468613113422d830913e2281c1a3879126360f744c64309889a116c1848a39152e0d1c3c8931b07ba2672184c391089a017c22d82fb0dc6566c02080452b3a0d7c0238309149229443c8961d12ee12fc3978509147a595c2608a42897f017c226839108b64f2417d4309865a113420c805f08b61bf41a3951b07a6514c1cb931b11921e3c3cc879722ee2b5c58e83092306097473991a30e561cb455f851b21d50bee5048b272b361b9c19688d115360acc52a82fb14e9116e02f839104be2824acd86e700f2234454d872b0e5e116c1598a7488b7097c1c88a55089a0ab420c86fd07220d1c1e99453263623243c7879722ee29fc58f425f8dc61e0c22d405f8722017c57e8a9b07221f6a02fc50b04be017c20fc7fb0ff215fa02fc3fd07a2113402f832d083e29cc52e8a350f220e5c209910b2c19107e196844d0dfa006c00c8419054e0d1c4a2931b11921e443cc9177137a2a5c56b83090412034c4f4815f15d90a9e51c89930436291202fc087010a0ea4371844d0dfa010402282f51eba0a9c33a805f083e28e44c98a510f224ef4521441f889a01041a3931b0e7a1e444de8a97083e12f60218445205a0d7481b441fa9ea0d2e0de8fc480bf11341c88a7314ba017c51a87910ef20e5c4a987b684bf142c1fe825f14ba266410d8a6684bf02243f286e30a16107c40d861b06be0f440208045097a0bd494786750bda010c023866b04be1e643cb944315a5097e22684190dfa0ab498f8809124a00dcb06931b12ee1d0c1a391f1147a25fc5248a4d098612fc322866304be0d2a25ec44d055a106404487e50dc6107c40d861b023a0d7c1e886fd0082011c16c84bd0e0a5794368866b09764c7a25ec32d089a0ab420c881b0dc6107c1af87e50dfa17b4335931f09761b4438c867d26360d1c51e84bd147d19f622684190dfa0ab446d878f0f2e458c6a58a908cd70074043856704ee1134335834726361e5c43786d7155d19ae51e86d71491186e380868f127e0b0433593cd05b2459429084ed29f9142e4fb898d0436280222dc81b0ffd11362b380850106021c044844d1426086c51043fb883222921c8c53f0c360fec2b38391141e27bc51182450ace27bc50787eb00820114344898e8723186c460845b0a16280c4f88711113a2584884867d072227f233ec043008e510c83e8a0713921e44b1c450b8c36230422d8043008e19f4448912512c2442428587910f322c34a218ace8a1758e44f2907d0a1519f60428083010e022484382a90dfa0fec3ef80850106021c044889d0cda25a475a867d0172136488c863e8cfb22744b4831107f60aa437e87df0cda130436d82d5048a290a22dc3fb0db6116c39189f50cfa29aa391ca15126119f631686fd0db61f7c154867d122625a451a8eb5062224dc1fa82452232136416a445b87f61b6c3ef8567006e25f450789ef1446284445683f5224a091431682ab068e25a44b3894b1d6a0c4445889292c8e446495782d12d765acc1b2845b051a05bc87a91728c370fec36d889b1176230430d92fd2a760f6451c461b8dce186c1e888d1056629741f58a348c37230445d86fd11360fec36d87ef24e625843c887232212) (q (ReplayFast.packedGroup 6 0x121495882730db21da442c84cf24f214e405687168db34ac48d1829704e612143d6870b2b7e23242d0964f02ba05f442288d50a71098e36c885104c5115e2ae845691bb02940d0474387b2103c8c78973223e20a43f8874320f5236e006800101fa4a5406c48a9820209f478a88a882af11f406e8dba803300640ab448f8032123a46ac01923c110d600c8434844f006411348d180323f3a467c0191981232e00c88dc9193006496b465180321942460c01923f922ee00c929c9167006499448af8032574a456c0192aed229600c92049143006489f489b8032361a448c01927c9220600c927e90ff006493e486f803244d242ec01925e1216600c918090a700647ee40b5803202d2427c0191501211600c91aa905b00648cd455d80321572412c019232d202600c9156806b006401a40978032025a3f9c7e903491fb60b58ddc8fbf0ef420147dd8efa452a3b5c0190ed60d5c1aa82b325391f6e00c84b523e91eee0b4814c8f4b1e9cb6340438942010a0a1c0ff028509a608f826880370d1c00d433181fe0cc23c0c0511909114e3d684528cdb1f74336474b807a486a25bc7e12b8109560d5825485af012c16b40df896e037a39ec77f2d651c8e36e8c7881bb176406e4721900a333238cc63b1aa51c4e2ee92be8bb7046c2ed4447821e111a06dc49301b51c460d58c868b1710842c540098596002236cc0f92a0d1ace07b96928d4f0d4caed46898e0a53ba341c77f2a711a0622290be8cfb00fc933466ba8ca188c56089868c3f193433291a885c70b8ca8944bd83e2059408c8595097a3fe2021c61f0085198e0f281e32011195621d90d2897f12fc1fc83f107ee31a2322c3e5233d18fe414911f068e4e5c35483b08c371e64a994533a3ae25c42a486e5098e1c1431c8637000652cc22c85332bca1c9c90b833b28b5170600c91d712e20a842a48705098e3dac29795ed021a12b48a987590eda1d8435885c11fa216922f1d1d712e20a842a486e50e0a131cacb850502221164001919123920d122edc1b51a5916fe04f80f903b2215442b8a9d10da21e486181970be6261a2d9c17503621894111457f80324ca42d445678d2624aa076d11d01e203b42a980ad0e0e53da29fc511199a57cc2f98c4e8a170064a5044db8b2a528a26cc437035e0892049c0390125130e0e9814e84ab03e412a401d803a2fd46e385dd1b01007600e85e70bb62f5a25fd2e125c62d2a25ec84f11e60364008847288cf112c249846088b7126c01f810702e620c2226d4c3281a160a223c52701d9107e10483970289100609681f712690ede2ac87a11e7d0eb61c392a907150e360748713084e498a1b9d37326ba141c17a864f2a2d0d26308861718810cfe07f838c86070c0c6ed85e317f10c0e2f085e717c90bee3d08787279d0b561ed82ab068e09143c086d912d2259c4b08eb5062222c489c911905a25aec16a96b306ca0edc24f8289036605bc2d942cf8f020f6c1558373247a10e419f42cda08e06f47e54031805a00c40d442a7888a435a121c10f2695081e37982b5018a0bd20f3c1bf1a5903568b5822a811305ac0a74087919647cc415896d0ba21a9c3f9408588421c1c15c8322810746f489c910e80bf006404b920505421f52023c019022a44fc90287d4808b1b8434a9524808705c42c881f10b6236544a140418032015491440378366513a00ecbb90bbe35ba00dc77f07be591200cc2a700be0b3400d81e70032007429f8a8c803b007433a8087011218f4351803714ba4f1c3958721008227dc48e8b228083010402280d4806f1e9401b401da7a629743d4801d151a00de36a8567142654ec38184091025007602280472a5900660228047006e54b400d8087010a0ea40f38019008600742b3827714522c3436a808314e6102ca9d40838f52109455840438ace28a41f587030caa2c3444e89612272514c8d78a72806f006c2b38087010a0ea40f3801914520fac02080450cea14fc5869231113a281c4b086e72272514c53982b3278e1cac17a401987d61dfc0438089072e081c31e86d5113a25a44b38eb5116224a400c86750d461edc95795590c861eec3a58795048612741b192770e561ca40b88037010606f40214083808200dc7d78fbd020a18a44c18062808703fc9df8005000e02ec963937080330e5c10383eb113a259c49488b112d23ad43bf85670106010c0208037003201140238d2501d60b3c84e8fc321b240fc80092af0f76090c0de804b093a4efa167c3970086010401b80470d061a04167911920763eec7ff816d037a03fc025809b1e550b3e3408683072e010c02080450c8235748138fa71fe63dcc1a4816d037a52f2103c045008e081ca9687032bc20c0a103c0850106021c04482070a7e4872103c7032bc2081c32a821113c9081e04380890a7e1a8a0f3c207154d01e61a39453115e598200dc20700be159c0238a3700362cbc5168b11153620640f380790dce2824417842514e9006e0238a37040e159c00d82cf05f620640f380790dca21fc5568a17105e109453042fb808e010ca21805f00822accaf28d0f16050b3e103805f154229f440c885c80371b6c3c38047146e081c02f85670f46006c5188a23142620640f383eb00f24f1c20486e7142227bc1a393a9048a44e4459401b808e28dc103801b00320b3c40c936300f2) (ReplayFast.packedGroup 6 0xb9e1738980944f289c5169091050e42da537c94f204206b47ca4a6d87ee0fa41ee8d1294d73e740de901c94cf02549b245cf8b9e37a40d58dec94cb07140d88f9e94c70a844ae4a6183863e8250dc2171435297e0c18d230b8d286e104821b143529768a683c90805296e104821b13c50be635b86c905f129668d7840294ab04d41de963a94a3049c0d44a4fab720692176c2ed038606fc0e38f9485db562c0e081c51f1d0b7616e82ec949b060491c474b86ba1d2a525c0a528d528be0de81c11f09286e21e90b51436523c51743adab3210c41d6445788ae00d2524c7cb296128d68b5936e849b05bc1264a2f946a28ba522c35d13f50ee60b683b8948705cca4b4a41a62e0a6417092710ee51ba637493d6947f00ec01f80391f2528a6a5782391451289e5168a2685e3000c1788df31dae3b944a98e9a947b02ac29a4a3b8d7a5b0a1d6c7a9075928e669793e722dd13360f18fe6891714c4266848a942704145094a35888a10f481c4a1782da285a518c1672c620882517d033087640ba198c1df066128b614582830512275484e4a2793aa289a514c63b0ee5275613c93e913a9289e142828d2131289626e8d728527015c14980969447527c8618f9a94433bb4774877292bb014c4ae487183d221c250fc0ff020e03e47c14a1ba0ca10ec8334a1782e6059c80a4a1580a6042c04b4a1381f2041c7fd40d582da03540a249fd895e27f2272d19309c9284631390ca941f3ff481b8255210127f608989fc941b0cb450643a385120e8a506c44322f1282e38695be874705bc9be83a2941305b41104a078c7a016a4a6c2c71299280e9368487140311542c447ed809a1fb24ffc0d9153a2a7a4fed47b29a9001657f80050175116e42b845a93f705bc9bf814493d7175c2f28bda92f31b94b4246b98fce1f944bc816d0c42188c4f58f610bde15bc2698f450d723a2c0d5811b26de4d5c42a8f5310c227dc4cc8e690b322f2c2fa8bd293ef17ec473c5f117b51ae631189eb0c423d843f2856f0bde1b2c35c850912f2488c3f481a5014a07440d4812d1cd22eac0df8f1b01922792005c16d26de0ee442d800b11ce11724bcc6210c4627ac7b085731c8d25ae4bc896a93eb171c2c689f3928627c696a94d893df12ac2cc89ed82fa171a4f5c6230c3a3d924f4c86119fd279ea6691e893cb1f9c36086b90fca20744efc7cb0e69276e2fb8d9093b31adc363850893af040c4138835153a2104a4f853d017927564ea89d7051609f485649d793aa429c14090b693ab09fc14682892151274e857827d2171273e14695c4928f164ca28853708f10e760b28cff28820e720e4c1c90386251a1eacc7116e62d2c1ea8b748393494c0e4400f8602003a4e5c1ad03563e5a4e4c9c91396303410d8b34939708441048b7c9393302c66d820b16e912f624a85150979270e7fe8517219127065d089bf8be22e8a4dec5f5179526e62318034936f28649da4651903219424d9c12725a5235602988d4846f08dc12949b1894234124d5c16f06ba37424d3c03b280d269628093349347044c25794aa933b05d453b499b825a557a4ccc11928dd186e1a383d30efe186a4c9c6b70ff92646402898512f725ec647498f979a26363038bd4931332e43038cba930b26142fa85fb1911261664885f11919257608680968323061c5a096411835061e0c390031721061e0c3819117a9252e4a5895d18b236bc3048dbc9307015402b838692ff015c14b809692fb188c829497b8c0e322a4bcc9770bea17ec675497799e2181c676496b99fa33cc2f88cee92bb2564b0b8c4892b3183cb1349358c0e182c5df4839926a06fc41c495385962536320892c834f1e840d340a187c202824a5c94b0c0617f42fb8da49297252c62785f1188d252e2fd85f5188124fe311862121f924ee65686030bfe17ec61a45c19b121702390c7210bea180c61b4937a8f651f40d445c1954a343c6de40a185561b7c05045338b8214ccb1f493592f2410a498c6752d4124b64968c7c925f0ab420c83b487630d1c1e983b0925b324c10d8b5892571dcc2c0892588b2000a48ed111250e4b12167c347059d20e60e18f908b1725847e944218e1a0ae421082752586162cab580ab06550fbe1f782ab1071244e24e846089af0d1c26b49058bf617d46d148f58d1a58ba479c5fb0c0e36ea0acc27502b110fe207918f22424b121acc2c5087e0d6463448c9814e533a428c43b045229c43dd47518c4a05d4595463f87be18fa2c2c1390b091c2e146960a817f1bb4a92400f84fa4d7c42680d7001a003c05f448181ee56f435941598e164bfc24080e9085a0cac15d82b7116600d40ac92ba80bb12a402e43b38ea20eca3a0d4f307951c3e0c785df0c8909ce2ac86d8815b17dc2f982732b321c3c38495e1235e02b46008c1f182e246461e85d70e82063c59d40ad8e12578431b87a90bee17c40568851106e3112428c5f70be2566438495e10c6e02b460191af183230842eb8741031e2cf2387c2732b321ea42f985f710a21c3c8a2859f235e301c6148b95102e317c2eb8741031e2d0a428cd25187509ce13985f52d7d09ce13985f50be6350410d8bc88e830f64ada91f3010e25b43a087f084e717d42f88272899f5b2445944858a9a26da137c26f0d265822139c027015a351c10d8bd2815b1eb438595bf2346)))) (q (q (ReplayFast.packedGroup 6 0x342a644c2d519120f646494c8985aa3224649c62121d932261f28baf07ca0e7e2fa8ba285ab17942eb839f17b50b3e16a82ce873f175c2fd839e990f324c6de461b990e04bc6428c8915b6428c542861b193636bc67e8557068e1dfc3f8896712c2568c89c8dd528a628646624c9b881e43844b5894b0d0610b44c44c938bbe2f9230dc61b19e132361ec8c8c992331845d24c8d87ae2f8a644c81d190a43c4643c96b15b62a14097861b0bbe263a30dcd9f0c3636f2097c12f1a55321664296032c923432642cd2919f60f4c6aa4c7d821e59ba63cc6e7235931de35d86c30e6d31d610381ea98df516c067952f015214d2633c5ef0e12516c7b547098bde15bcaf243adabc2057c38483ac98c335242ef8d5498bf33f46958cc5072e1dec03c4c5d995e336c6ab96371a192bae9a88736854b0a940828aea8a1f031c2a8850e947735ec2ee8dbc943735ec05c8c988d9f286c814450d8dca1b3c15f8a3b0a1a15448a34c5b8006138c26e8e0098ab057c2168386989f1e4420783472caa4442076c10f01d9312e6068c2518ae31446cd8c529303060c8f146818d02260485a4323855e40343838322988f12e425a8734988b31140ee81db200d311683981e11fd9310625c84b50e7130fe001849f09263d6220bc4170d05143e372850e987b1afc35b87330fa2404a61dc05300b214c21dfc35506ae0efc45d4c33a1b610ec87b493d898224f260cc405099f0d041a180968717133c1c54c17840a0ef40ff40e18e0e03849524c1592e21f2c609c6e52c211f7624286bb12dd143e2878736896f1f7436a84b712d1303e02a81fe981311644034c078daa24b2601c2891d7d19ce4b482d50ce50d2e1a590409523014c5484c0188fe00d25ffc6cb2b4d2fd626580ee9777187487f40b580aa056c0fd80b497635a645a74b9f86ba426a1ced0b920d20e7481b4b9d8896124c23b474ba03241b483b906120c6126c3a54a8d951a11141a54ab9957240da5cac623044513360ec81df09992db67ea81bd20a12dae43b887910c22bfca39814e8987047c2614b318e422cc259dcb3b1792180c5e14b59825a4b4a5a4c86113312d165a28bc30c1a2f525a2c5f70c022f02390c721130f2f943078bd48e4317dc3018bda8a7f14fcaf98721187d1dae3b7876a92b303e44c3466b820e19aa0a3c0ff028d13662fa8958890b1c1424244c382ce130a1a4c60b0691075e0eb84d88d3b1f44a41427b84f6549a05fc69d017d1bb60b5967a808f12d402343738dda0dca049c0ff012507b686081ed21012cf680881d521152b8e5718e4c96632cfc5a485f516812cbe0ef81e31fd92cae0d881ad1c09276eaf9872113b52abe0538aae96530814ab7812d00692c9e8b6948c955b355c69f860b1a91264e3ac8992864725fc19142a7854e2ab48604b25a2de0bd2513c7e507fa289a55bc6c70d7e14d2513cab7035127564ea8a2696471fa494f4b1f8fd20f041138772963b00040aa4b17962e17cc2ff8d4c96232c4458e8bc90bea2f0258ec5f30bfe2f6a58dcbaf173e17fc5d24b17acce3502588cbe51786182c5ea4b0d820a11141448a429617189c6644b09814a537c1fe81a8955f2abc8a34b03920a372257ec6cf047621124c2c991130a326249ac059006a157422785888c232bf449a8bc10c222f2a57ecbd317b618145e44afb9b424c1c6e18dce95ef18e431b86c70d7e5a92576cd7b1ada181c6b54aebaa0608a2574c8b32bb12b9e0b6813e95c707040d58e9295c32ebc4fbcba30c0e2e824c7c98f137b2f944fb8bd2931f263c4fb89bc95032b845718a81035e4082571c1bf15c32b84540904495c32a040d5908295bf2b7c0d781c71d252b7e79281b11d010946a8982ec817f094405f48c38076230a56ec1d903be4172561c1d915852b5e9198fdb035a422a4abc957261529460528a5095a7078c0ef8fee957f070455f4acfa66a07fa565c0ff01792a9690395ea8207040408190ca9397272c552902287230e443c5840287230e442014ac9850a09fc8474ac783f2490a562c1c3037e3e5a561c1df20bd29ae53581ad03563e3255fc1c7208d2af68af8b74957741a45d59036957306f47dc4ab7823a04d255acfd7037a414a553caa720aa06c48114ab397fe3054616868318152ac60d581bf21092abe37982df0da1197e32f90d0955b10ec85c4a6f962e360a4a7c94f14de06c40e28f86954f06ac0e0908a836706cc0da8fca954b06f47d1465fa156197c8644a7594ea0f52506cc7107da319a007c0fb001d0c5618a9140888328348bc84412171017e088805e954715e4526407d810201f42e34aa18eca04da06ec0dd14dd2a7e35b8a9bad1a055c7bb495185ca55f249cc95112712a5eb6090d09523043402f4a8d888a41021dcc3b9206d2a1e81b81ab2101055e06e8156950307040e381b1203d29fe0a481290052451c5164a7da35e069251ed545140a068c4228a3c94f329e47c581c32061003e0b4800e94f306f40df8fb094cb07dc95b40cd814a0332530ca6114ca3f240d6908294c306bc0e38a6094ef46bc2024a7587ae0fc41f68c7694e729cc0e281c11f15050e0a194fe945f28bc7f14a739f6e06f481a4a718d6e1b1c2824a2d8d6e1b1c286447d897e2d741f38b8483d720b44dc845682af11f40f58bd481bb03740ab85e70bbe35b24c0c43d21a9) (q (ReplayFast.packedGroup 6 0x178c3718025065215cc2f687fb266a31042e3817d0e1258cc3e3c667209d1c26b3791d52bf1199e3338cee8bc7009453380c7103a0ef456d87c12d22170438485e3154a055c9808c328f83310492c82a6818f0094063881d08064f5455f47bf8f6a15dc0c08c770a09031e01283290ae61efc0638c7329be101416640c78f7e00942b985d3030a0f2c2f784030b123cbc79882cd09ea552c06347bf804a20721c3d44d070d122e3c585730ff6122c0e440c795b604bc664840b150a04bc6648777018d1e0e6468ba48ccf199caf795fa8d77411c0d590848d431e643cb8da88c8b253c3fd81c88bcf179c67145eb87fa200a2e6c3031436558c7e44589ac2a35541f28d0c8a1f1b24ad3424f9b3e177c6d640dd9f9607148784025a9e60092063c2ad0c8900964c780dd004a17142e1881b04be210c371916d12a2158c2b78573146e093c2e785c115da2bec3828589130a02e406387c10e6204542e6850f012d173614c85eb12d5031e3c187e51522031a2c4c341099e143e4ae8c0e849f037442185631036170c2e28783004a17041278761004e2aa40238af6849f1c1412f824f0dc6206c3f2850f0eca1f043988115052616246d589368b1301fc14c83ff033a0f0c57e86d08a1f097c3c18b2307fd122e3f285ed0ac60344a46811d018d0d0eb4881110dde4cd206ec343004a17142e185c101ba122c56b81110a1e234426791d72af9143e7d993f6891717bc2878c6681bb1c142e185c50f7e1cbc57b8c3b099e319c7d5958d14c2037460c87e915450d0e24580250b8a170c2e085890e12565c0ab8adb150a0fc457690f1049e5ae44c2424f86820d0c12784ce8b13544c08893350a1f3ecc267448b804a1cbc2e285c30b8230ec2678c9f2a26101c63395970d75080e101837103fd006e205801a82672a3455c40258b8a1e1c01281330fca206c42186e30ac62b6c2e08c3d0e0a1f7439988d100a6031a099c98f026617340128adb0b8230f438287dd182a17bc6938ad68267263c01287bf0f9e2b6c2e08c150bde055c920813315463b8c2228efe8267055c2f7870501ba5234637848b0dce15345719580818f080c1c181fe804b263c3c385c30b8a009440d825f108645b42b1856f146e031c09986a10b821f74468824f926e0ef4ab741338dc6097c40d87330d7e36ac1ff40c78dc6210c12f881b0fca4af408e81332d2a031c3e086a12b4e095c7a740c78e7259349478c7905ea31acb374025804a143c64f8589018e093c35d4589880e143e01286e70f8e143c3ef87d1251e162417b47df88822b6a2c4c0a50f0e1ce49478cb509f21f7c9ea85888fbf45fca35450f8dce171428787df0e724a3ca8582f68fbf1f44468844115151f1e9ea80250f8e083c12785cd13ca1f440ab87df0d012796b26928f18f217023e3c5ef049f25c42e041338b9a542c09987392ac21afc3e340258b8a29240128c9f080e093c2b98cbd0d77055cab186bb1f91093e06382ed28b6558c7b585c0818f319c2e040258f7e171452487870b8633e468089e50fd206740cf8025149a009c5548226804b1b9c15982f72aaa1e1c5258c13274a031c5018025012e093c0f54a4b996a523424585c093cb4f54176820f014a292c0d48589026a530c4f24d018b8a292465e85ee99f31efc2e28a490f9e1e1c20183bd2ade2c7c2b1868102ae32f660985c08d031a0456d4abf957e32f4878450f8ade143c2f74355a10a2ac40d890470ae643c211dc2bd06aa08ea1c5d56f071531de63b8a4915312ffe0ab90ce8d772bb405c89848ccf34346ab8419195d14d629884ab15ee00c49a3949b0cce14d435d8bfe99e71b2c29a4cef998a355c2058d2a88af211422b4ceb9b7a063c6954a01a93644a450041d583aa4cba2edc03b2516176a674c27f051242aa66ec78722560d3c66e49d9800611644ec4ce78aba46d266ec881079d24ae3ac876f0eda24aa669c29b04a524ee3ac87610fb11a5e34c8697012d122e245893b2a412a6635d86c30e69122e38285352a421a3c24546c58b0612bc94841718a921c14a4c8a9882d705ac0b890168d7b1af43628734999b046ca6d95ba886f33e485e84372181332e62b85df189133264c48cc4927712b42984613927636bc62c86131b2d325e56090c298e7325c1fc83e518e5325e64b83e11a51321e6438dda998f1e546d74c6b811a095a181c3031af50f6e63583db07ea3df2635ccfb19a60f8c63543db992e0f6c6944cc192f2291c6094cbf9a5e08dca9f475f8eae1d7c3ec41c78386071c7ed4cbd957e06fc82a4cb78f8a1ef43b94cb582264cd2656c275070d27fe07c89fe994f446c9d04c9dad024f624f4c9e910ed301e36e8c0685ab01c416a4c9ba84e0294a0844d78fc6135a634cc7125ca31a216ac51f05a9323664696009927579c6aa8ba518ff0fdc66d43ef8dba0fba53ac36f2d390fce25f8bad18fe0fcc66f495794ea255a581c8d10fa515462a8854f012d2416158803485ab0b5464d8b03120a327464985c115da1c144c285c118de56c44c74ca1903a43c264ec905193a327eafa8d5518f60fe45d24c9d85aa324e8e1894a920b326c6498905131e0fdc4b54c9b82ae2c0e16a8b0319133eac2e04b038fd20acc30dd4f90b810b5630d82d5120b24146da85f116050b5630d82d51926322464d83eb04362dca64dcd150bea) (ReplayFast.packedGroup 6 0x10b405c818f0c0e0ca46a28c8b2bae103caa78da6817335246b68c8f081e02e478495cf1f8d0d160b582d9079604cc3c587e5004a04741a2830313120e1e216954b2ca647ac19b827101ca03a42ae84510b010d160b580e1068625aa070c6e30e0e10b419d91eb2ae2038407487fb2ac258f4806434382660b4c4c44329868e181c6b58c8b1b52130436f82ab0c5e1bd46ad43238fc61aba0acc7ad220a4d4c5058159095a47fc24342d982d60b641e8825e85b305ac3c5816b004a206c3cf825f0dc61e8c3eb87d307fe0e9c34f82d906462c1c46884cf12de1702191c6a113120c0e169896a85b310b419d80e106450b3e3b0892a82d704bc2c4816b1b5a0b3c2168ddb0f320b646aa8403103a1f2216cccfb143235546e986f5068610fa167cddb0b12330c20c87992c1a25cc88f834482d70b3c204816b085a3314156838707ca0b644b0913919d60ed216cc89d1b9e4e9418192b91af50b3e0b58cfd059e0f2c0b58daf05b237543cd83e50776373c370878d0652259c45889291aae48fcabc96a086530ca41e543bb9b36355a194cc8725950b3e0b580251aae1e1c1f28cfd08061dfc19482cf008a1a549d2823d2d3a0c0c1c99605116a1cf2167ccfd160a373ca9b889d059e3262194ccc50cce1a0ca9d83030daa4e946e742d9804a05ac16c83cb0eee04cc32d8b0707ca0eec66294e502b21154aeb935324da1d743b88dcf0cea141436a832912a90eee0b58cfd068e36bc1f28ceb1b7a321cb128557010d0b6650c8cc50cce33f4643868282d70eec0b586a10812122c21686a108120f941df82d9068e115c36d86d519c64e9467a43bb82d6009420484bb079604cc1dd44bb8f0e0b043478a7488ab1ddcaeb82752aba594c4aa88290a4505ae1f2816b09760f2c09984550916103c56d448b87961ddc24544558eee00943d695d726a6441413a8a0b0d22594c0ac926d090e1154291896712521412291c89d0fde1b744964505a6a619d43ba87b70b0e0e4c4d08cac897705ac50c86a105b2122c2078a5689170f943568457068e1aa43878cf085b31dfc16c8cf719b64e9437a85e70e85115e3569273068e1bd467b416b82d61a841f28667077e0d1c6528cdb19e21bf415693bc877f4c6c356877f194905ae01281d102d60f2c09983bb083226221ddc3cb0eee0f94356834712ed05ae160868f0806199c1f290df21c6129478587b10f5a18dc3c387d9074e0dd4094816b20de410c2db8d9519fd0e1e1e587770e1e36f21a2c92f0687063c6dd43298efa248c414864323ee1fd216cc77f0efa33d2063c403039100966928025179a26345f24025804a0ca406382d906861b8c39d848b220d0d0e16c80c7004a0e1a16cc0c7004a0ca403e8a6707760d0c3f286e30b820b641fe8345086a0efcab242d9804a031c1dd834307fe17043f283d1079604cc2d6833b023a0b6433394f908ae262437e8c5d231e25d4494911112d5115e0998daf1a5636f46bd8cfd19d6155cb28877b068e5682054c6e30fca254406482e50bda45b4054872f193a2494282434386860ca403e8a6712a20b9420288c106890eee063802508ae1fa429186e307fa12ec2e08705188e171c0be81810b9e191439b8201077614a40ff44bb8dc60ca403e84ba8a47115c0128adb103a108c3e04457818e009420186e308ae17043828c470b8e060432289ca88af100c37187e5065201f422b84bb81a2451c93d85ed005600a43df820f1176170222bc4030fca0ca408e82df0c36349c38285c0878b13f42f74387903a324c1aa4343903a272c2b98ad6844f1ddc9e292ca82671e4466340c7804a0ca45338133018e089c8bf82b92c95089e063819f033a009403e813314ce089c1a186e3220e15bc2b98a790b821c148c58c470b8e05f40c18387078a0bdc56d8985065e33221c3c3c7006a0e1c22b4343903a2b6c62092590881089e01283292386537a063c133018e1e2c371873b0b820d0c397872b044e07e425d43438266031c37180250b821c143c587e5030a0f2c2d68c470b8e060c1138409025e2b6ca1087df2b4d089e01280c70dc604cc883857306521bbc99a85c10e0a00c4b4a88390fba199a099c025065201f453385e30fca1b8c0998227033a0ff41e18343068a11c62e088bb04e20e321a1c5e302664f540128a5f0652067458483bd078601f411386e3068617043828c470b8e05f43678ada86871b8c3f283290bda1fec62085c702fa1c2438287370da2148c60b41338bc61b8c3c58133068607e423887fd0e5e1cac2e084bb806214c429a87ad293511c61a185e3004a04cc3c5832914ce0f2c2b785ed15b61704382842d0dc61f941e881850b5a0d14170811d08e2295417387ad097604bc5768afb199225ac36b8c4f068e55446ea43438bc604cc3e386e30f161ff438e872f0686170401896950dc61f9401287dd15ee199cb1d812720511f1e2f181330ae61fec3e3833b07fd1f760748b292c6627bc47e47c786861f1a099c5e30dc600943c587e5030a0f2c2d687dd081204cc2e08705188e171c0c0820f14aa04bc56d87df8f1e24744b54133804a0ca42f185730bda1fec99a8c410b8e060c0998ada8fbb178c37187e5004a0ca43ee87df0f7e083c2e087052b2e131c55747df8bc61b8c01287dd06524cd42e08705188e171c0c090290cce03a48f583fe8fbb))) (q (ReplayFast.packedGroup 6 0x724203840323720acc592405788e2023c02b8391066a17b440e87a10ab216ec3c385a70fb20a5424583bb288605fc2a8448b98261b9427b94dd22e111c627e8470811f0cd40af808e818f1914063408f8dca023c383848b0e6912ee3d085bb28861e1c8aa87d8811f023c245c54f09ee0cd4ac98c1308261e842ac85bb28861e1c2d387d9249e1222209c39125d9023e19a959318260e4424583352b26023c37287350a0212ec3fb91cd0d7e1b0420944bb866a0e44094408f8dca1cd4609833503fe4c2404796970b45122e1dd917108ff15642f6856f103a1e842d04471866a0e4437287350a0217b4094c6bf0d8220743d094430f0e16ec094817f0fb1029e00b85870eae029a22bc7af239a569a1ddc6e5153214221abc3bb2bd2336a177c2df05de1b4209bc56106ae04da22ac03510b25aa2228cc3b180214c2213c5a300b2217218bc47f01ce0c5c1588426887f1d543ad85a4886b47341a14433809a1bb2218c7f9144e0ffa215c04d10ee21ec4308b1d1069108eab7815f0f5e108a209d5a90f5e04d2047d171082614240479142884f21644378aa10069108eb64815a876b1ebc1da4413abc62fd428443ed82be0cd21f2c15f034d056eb4a885d02b606a21e3cb1715590efe8e68402875b057c1d6820087770fa41ee8d0c848331c412043b582be4bbc8c443b387e612fc63643ad82be10b4af843878c5226c21a1ca6d070e0d0a1d3c9a10ae616921cacfe103563fc2120c241141a33421c8c3350b3e10c40af84332bf210c49b4859f02be1e9c047808d0abe0eb43e7917c8433044410c9384871b1c1cb09438787ae0fc466b4335804a086c19a43638722200219ac33506c634ec01285f31a850d8e01285f9066a00942f88d3c866b167c19a4345880e42f219ac335004a0d142fa8d42868b00942fd8334868733441f28cde866f2e7c85c42d985b2359a19ac0252b96351a197c6ef2ac5033e067968301a10ca6194903d037a3f02194c1c1038a3e32191c94f077a40a2181c70528b63dac63742d987ee0fc467042bd87e24b2a147c32f05520b42138cd6707d234220cfc3e92d45028626080a107c2067a127caa527aa2b5a120c3d718d107ae0c784c10bba550c0cfc73f033d073e7e581ad210902e63828d27291a33ca043d647081e021c4af917b0171067e3a687470e9e0c8c2e8419d8f2258320b5c3d72b6d05668ae848c82671dec9d7412f8856440205cc3b32b590096692802480d715542c28362804b263c05c806b2afe01ac0b5802480d704cc03580251b5e02e4ae68dbd0c0a365c2638027160e1fa40ce819f0dca53e47b58549057a516c4dc850880d7009405c81330566009c3f4861a804b04cc05c815903d6326450d8daf004a33f40e791b3026628ec01280b91b5e05640f58c99143633f40e786e3048204bc9618cfd1aae0f2c1cb8d7b1b7a13046d785571476326436f8a1b198a1bac44c889f237a23ecac1871309ce170429d870518de1cdcac791e31f7e29ac03589a11f3104be0998025017236bc0ac81eb1932286c67e81cf025d090640d87fb258633f46ab83cb072e286c64c8cc5065e406c7db95951f81073e6ab83ed1af61b7c3718027160a2c040c2819f1b7a28ec2ab84c12b06245c48d882b11f20c4443a871309ce13a437581cf0a7611646628217042604e4213870723921e2c2c185870ee2156c92584d10ff614441c6918b0e62287412e832d0cea0e54120828e83d702e4abf8159826602e40ac85ef1bb632641fc8d7b080e17346ab8c991bb633f420392692b8625a466283110dd505660998daf017235ec6de85571bb60acc67e926912c246f41819582826702e409981592afe05ae2f68c8882b304cc37180b902b205ac213843523920cdc19a82b90fd211c20b5ca570dc625ac4c88aed199257fc37583cb1132206c88489b70d4258720acc0b92afe04ce05c816b080e07ac0ac81330ba632220acc435066a109c4cb83c7066e20b2099c1eb02d602e454286e512f61fa413882bd0b82056409941eb82d6101c01285ef05a905ae64980b902d60b646308a85049e1e643f485df19e20ca465d843503d50ca63bf86fd0826587493989750daa24a46db93a5237224c41e542d982d61b9c05c82b30fd20b64138883e860706148ca42d98dce0acc3f48435066a109c383833b2a96594c87c882d046a0bd45759351270a207454c87cd0d0109c62e0896b15b633248ac877f0d42461a0b5c0b90566324c0ab82d9107e05ac138896085b3559c2e04271a37a25ac56d8aed19921dfc8c387490f3246544118d9e82d74ae494b8ce2826733b46d686e51ed6516c09995e51812369a099c4690265056637288f30b82181c4b58f6b0a92131ca2d850908b211a44038db682671e349eb412f88460d3c4578cdd0f462b92070d0ef0b2241c205cc12f02d6009416c83cb017236bc6758dbd0aae355c07086ef07fe36bc6de8557004e04cc3f2815903d74e2c2e0415999fa355c3338c5f192a08f4463912709ae373a070c3d71b7a009c3c587e51af6560c48b891b062247ccad995b5193233140708386817302e41eb83dd19b502e60b582d9079604cc3c587e5004a02e437785ed07fe04741818989085a552c0ac938b2ca60cdc265910304e2339c0f589a1024e080205cc2d907960d141ff896b02d61b8c3f283430e0e) (q (ReplayFast.packedGroup 6 0x3b4a209c853080d0fb60ba8e8d035e3c7a1e3c04f009a39621dfc6e327750eb619e969912590ea600184590d8e1adc1cec5090bdd0e46040807f0d610e2e72881ab037a3a5cb488e0886d32cac74881c51bd90d2e0b381731cb90d0662c8c1b081e309219bcc2b184216bc61240cf8dde033a0e3cce913a503760e380dc866b403c167432f88fe28ba194c02b004200a415a88ba862f1b9c381958102264a12173c71d05cd06a635d8ab103510b5e27e8a68840f00ac12b8206839f023404893f48387070c0e7424fa2ba12220ddc0172709029e014924d014d06d666585d90bca313202bc1a705f60edc256804080630c5c02b82d7049e0cd401882d700ae06ec0da431785ae15cc19a8057239a1ebc0af803105ae06d40dd87e50f1615644e5821907fe047451383692d9106ee0af85bb1aa245b4a468ace836b0cd416b85bb00ae0cd48e68403036a2afc0dd81b5866a00c48e6834308060b5c0c183a90536015c3d78d51130215cc0da85710d76537c99a89652a0a140c366850e85af0cd4166c7af226504f619a813d014a057c3d791cd05ad04f6166833502be1ebc1d686a703fe168c2d2813d00a6516ca4687690de60c5a16bd695084d0b3619a89a1267106d6201821880630cbc19a815f0f5e0b5c19491cd036a1f9402b858d0ab21e2ca2c83630b4a00c42b7838b03f20b34378811d2566289cad38773014a149455a8a1f16da126c51f82c30696086450b81d103f20dec030833705c22ae4674925c866f2b244f3874a865f0cd40af87af05ae0ca48e681b50fca15643c594590b4a00c4255838b09120b343788412865315649ea85a485af0cd402b87af02be06d40ff8b2700ae0cd456b812913950b360da8057054a0cbc10c42a5877a0ffa101c03b007e41420e1c1af03863e8a0dac3ed036906de08394cc836b0cd402b9049036e0cd40da83bf066a015c2c681d10432044421a8219157e411c35d907112864cd44d2950b10ce134c873820321d6240c24d81070a8d06de19a8057239e0a948e68057036d0a9619a8559054906ee19a8057239e47340dbc403068632840e281b11f962944842415b836e056c0dd81cd204506de8429047036e43c20dac057066a41240da42a58ae64cda0dac335077e015c2208335239e156415283b321a642f40b98289036a0b3410c89a127aa4cda166c303078d06d602b83b3066a163435d81cf210a2684a2d81b120e2401465084c305fe15ec0da8866854b0cd421a82c300ae110419a91cf03a2434c85e8173054a18743118621194243ac87783550ae60a56a858219958a0b32101c97d037e188c87541b5a1d60b5c87341a9835e408a0add055211606d487840e3a06e070486740b98e0a1ad439b40b1873a0cdc81b408fa11206b47ec4057866a015c047815f018e1c9438e80b900ae023c19a83910161031e3e7898081731ebc21f85a50ed21db422b40b1853e057c392872b040608048f280b123c6348c0bf87af260a45f402985a30b4a157c3b4876d062d02c640d8294811f02c402b87250e3a0e4419a80b902be1ebc8e696d9018e023c1238403016610c2063c335239a1ebc0af80b100ae0444a8980a5068206a4b4a8561084e16ac2de88ce81730cd40af8335034e02c402b87250e3a0e4419a881d0fca1fdc10c40b18162015c19a815f0f5e5b6405c8a61129e091c07140b9866a057c0ff87af00ae0eb405c945b291a2a0416d89792baa15dc2d240b180ae1c94395871d07220cd419491cd018e057cb6c80b10fca056a058c11101610ca619a87af025109be69b8cdb18f612cc6a74219adb2115a0adc81d0b761e1cb4e40b18432560202bc335239a057c19480572ade0804b648031084615fc3e781832b0d015e1948335239a1ebc0af8057072211c4b4a81f902b6023c12383ff080610c4373881b0ff204740108029016235446918413117622442af415ba39a00c43d7815f2b520294011856102b616ac3e7917d0956354413784891ed64cd2238c335239a1ebc0af805708e229844a7824707fe100c08e80e288e30cd40af81ff00a60ca402b80b9075a52340858a8102fe3302194c335239a1ebc0af8057072212ec12383ff08061b9c08e87f90172038c4a78a730652115c3828445078d038e55191c08173473420183ff023a091c3d782df08e202e405284308173057c1d681ff29f2038c05c408f8a3e023a265c6651a6512ee02b851f066a057c1c8829488e31b8c3f28470811f023c176448b856658aa23fc1c503823dfa238c71b074f044c46442779342069a047c9a10529015e02b808f0bde1fec3fb86e30fca0cd48e687af02be00c42ac9459074e364c2d282770956104c244870525f2115a209c6370e02115a1ddc4df190109de05295631936232a047c08f00ae0cd43d785ef0ab20e9c322408f866a057c02b948d03fd015e19a815f00ae1ca413b89d9011e1c543728391066a0a543f287f708ad023e02b87290e2a09dc4ec808f13420eea047c6e507220cd432281c9011e101c20184f122b50eee1c883350bda0a560d3881c84ef17b42808391066a207404787a1025315641d3408fa886207202bc3350722023c02b8129082609dc27b84ba84ef0eec245847e82531b9427e85010d7a1cd43838701025214043fd921322de25940468277239a5a5202bc471011e1b9402b89a10c8a) (ReplayFast.packedGroup 6 0x304040956912a21f2c3978157000618d47b18eaf1eea381432084df176903060538a9e803300a42dd8081003220644c74019865a00a406084b5014e18dc31c85bb29360204001803f08b21d8431a86b70eb25a3419987d50306006426892f302ae134c06f80131eb6499c10e833d174d0cce01485bb0fa20ccc26986370c72526c9f884231eb6000c01f801324ce05cc7814333814e1adcb468157065b029c31b8639005216eca4d87b1000600fc7ab8ee100260144249832d0f9e49046018efc865b029c7bb40c18d6e1afc0608734843f029c10740c1814e000c22c8a7100521adc3e58a9a814f00a42b987610eb20304053821f0e5a1cbc3ea421f843e00a440c85bb0102263a10fc7610eb203043ea93f10182087a053c0c10ec21d6405387d50ff60cb400184590d8e1adc20382e5073905360b6814c865b1adc35f80a70e6905360b98e38814f00a425c87cb014e053419696910ec21d642e28a9106650cb601480c10f96087c053c6bf0d6e029a0a6c081018200a43e5832d0c6e18e42dd949b029a000c7b48eb31ca23a5c781828508b6513a199c0031ed238ac704849b09be23fa196c0c100521f2c10fd01302c702043d887610eda1dbc3ac8a211ca23c0cb3e83a2818300a404087610c6a18dc31c87590f9e060c3e884d102c6030425a80190b76234ca4d8c3f043e542c3e884d10f9e0b3e36486b705ea000c22c86350759087e0238055137626d40098a7b01861ee4727416380521f3c3e880c10b7612d431b8639293630fc0b184d10306006446980810026394474b811b2ce1037e3e884d10f9e020400184590c6a0cf45ee40c180521f443e78cd880531d9c014893b0182005c18580df043e0b3a185c0912299087e00b80c100521d643b087d71036000c22c86c70d6e2bc41ce40c18ece0b3c00b80c1005224ec06f829713424c82060c02912761d643b087d70e5603020a6c431066636c20a4c9a12db103060608149281e1b243b783cd01020f5401480c112761b2435b941e82930304014942101022e92060c02907361d643b080290fae24ec39580c08193047c0e9814c81831d643b080290fae1fec20383ed002600a449d93f108461b2435b82f523f61d643b080290fae1fec00b80291af202044d6863517ba2f8c3be86d50c6e2f7c4d083d1000600fc3b78d9d29820744537830b08064f0c21480268053005c0bf914d0ece0b3c014801715e618d410f80c905f203043e6872f05e212ec364876f079a097c4ab40c1802e05fc0148b1300322bcc3b087590fa61cb4040821f0192030435b87ff05f21b243b784708193087c06487fb0e5e12ca064c9a1151e05fc0a480230ec21d643e9850b0a9a1212060c003007e3c7c73f84571bf23a8476b8ebd093a0b1c02788a88053005c8aa8767059e00a400b8af30102000c31a80c90f9a0cb4a1180c1281e0be49f989530cb903061f68af302fe000c01f876f0c6e18ec4d087fb14ba101c25980131bc6250416188d3078e0302196c0c910360204014801701920cb4364876f079a0f6a196c17f07261dbc31a83d10ff629745ee8be309662e94204832d06cd0326040802917de0324364876f079a1adc3ac87ff07b72bcc17c800308b21b1c35b850917660f6c63140c997de000c22c86c70d6e00a4284801715e6020431a8b7d17662f74519824516ae04742094029886a1f3400b86c90ede00a41e680c9019f047406740c980260fb45798081000618d4064940f27e619743208beb17260f645d340c981021ec431a863717c62f744d68bdf0f06000c01f8f1f08ae3ca433d92188053005c9268029019110d600b8bef0ec21d6421a817f010226bc58144d1800611643b0876d0ece18d43ac829b145112ee00186351bf23a844a68f2889671b2435b8af31b8903064188aff000650b40608e88891318ec669448581021afc900861088ff0be4364876f229a11bc238c3cd12ad11be17c800308b21b1c35b85090c6a318c7508bb516ee09145a8445782ea3c7a21ac6bf0d6e044439b442388461a6c1418e9c886301440258e2087db000c24d849d1ebd0da635f86b70e6d020604085bb29e607be018894a81cf000c22c81270ae629c490740a7a62e1cda040c0170102029c0f780e712760e6c00184590ec21b1c3b686b723f6142455b96190b420094aad8a93188635ac0ef96b481cf005c8aa80a78102005c1b493fb014e1fec018827708064b044a540a7802e1afc900803104ee252a040c0170ec21afc363876d0ece029c0f78fe51156020402c8d93152614e41678acd05ae47ea053c0170ec21d6405387d712761ca43b0876d23f604f401285a10b4a586424780e7156d04f63b0876d027a123caad80a30b422adcb0c413da3f61d8435f86c70eda18dc31c85a5296614bc5499323099a310a053c071043e10c40538af30f6247ec09e86c90ede0f34001803f0c6a06447468e751d2a004c1f682870c8231445778db70c1216d2218c071002e05fc3b687610d8e18dc31c87cd054610d48fd8431004a168402b84ad090a1222218c017134210c2053c0710eda000c22c86bf0d6e029ca0680c9819211ba218c76d0ec2169435f86c70c6e18e43e694b3240214bc5498af5004d104e3b087590fa60a8c926802302fe1adc20984070e5a10c49ca443589fa044c9fb850a88631afc94244238d36))))) (q (q (q (ReplayFast.packedGroup 6 0x1cbc7bb405f800a000c00b820f0302003c7ba849f002600fc31a863b1dc208cc02f8af31dfa49040b980b505223b2c027946d22a102d631a863b04ad029e08981cf012d017e002800308b2538402f4081800a005c10780050302003c0b080051ec63dd400186bf0d6e06ec39a802909be381407389510f8500a600c83cb0c6a18dc6b986771ae9003e00280130032000c01f84590c6a18dc58c82cb097201f4770947112fe09e414e8efd24823b2c0b9804f001e454491b808115060bf401489792611003e00280030926126c7ab8f630326258c5978e27001e39b2040c0051d96013c7708003007e454491b82c315064b44014407d80323352038c64900322ee202cc4dd0a8d009e08c81db286d005e0388005800a002600c839100b201543b0876d0c6a18dc6c9807d15262b645668ad115aa19dca0d4005801200140a48009043e0012004c0270012047431a863b0102029c17f80b50ff6096400b40b5804e058a053c027196502062b98004804f00142b980050012009c35b875901021ffc39489d9023a47ec31d863508ca0064130942104de2e92040c009003218d43fd8005162a009c3b08837023a18ec2328bb1000a1d8409481ee804f047435f86b705fe033c3fd8736802f1b2435b82f70c6a0bc425d80df088624b463d8003283618841b04009802e1b2435b802705ee00240b180190c6a18ec40e82590d921adc17b863505e212ec8918956804f0064002800902c6005c31a84b3103a135435f80170d6e1b2417a8a768013005c004863b0c6a005c36486b7004e0bdc2328019000a1afc39b8b15255a2ec41858080804f4fc400b86c90d6e371200bc0050ae60f1435f86b70e6a47ec0028fe50ec204f4094802480131ca41d44005800a005c00480a725f202d408e83a50182457c00c86350c6e2dfc5c08b831696009c33b826881831adc3ac825f0ffd02d60028017014e02d439783a8816b002406040a7800a029c00b84070ff61afc3b0880b0eda1d641ff838b016a2c7c59840b58d921dbc1e78b111662263c7fa80b5026e2092053c0052ad2029c00b800308b218d4004814d0e5e0e2c19e967d16fd053608e83a8814f001412a811d0752005e00286350c764ba400b80090032000c22c8637035e544c17f945b282a294c053915f16fe2e045c189950cee0532053d4150d921dbc1e68019053e45f41ea80a6835f001431a863b25d2005c00480190d7e1adc08e83c50e62207412f915f018734944e44017800a1afc35b82e505fe002439887fb080d002600c8b19002d0016001803f0d9218d435b80c3059206bc17b92f90026087417884bb01be110c4968009093e08cc3208def1c660ce40b688a7000a5002004c0df1d62393c70392e7050600240b6933b134d06be06186bf0d6e0b1410e811d035d0b1616480c30d7e1b2435b82f305fe1cd20ddc0192811030e16486350d921adc31d81bb05ee4be423280c3058906ee00c86350c6e06ec14e86a30972005a0ddc2c905961d8436486b705e625941819415037620dc58841bb8d921dbc1658965079a1adc17980d128b6174c00c800308b21afc31587670c6a18dc3ac81bb09724dac358915f052e2d2c5c28b7f16f62dcc5bc832507c612dc5b042cb80322ff2164c01905921fec40e86bf14b10b2635f86b706d20b2439986b70eb200643b0876d0d921dbc58792ad053a0bcc7598a211e5e0d6478142c982c60da400c92ad053a2c54164811d05fe346c5d842c986d20064956829d01222c3c201967d002e27248e694b0829b3ca47808eb11c9e3a54009814d050a176a10fc17f043d09a675882cb1c0d030698b80c084bf031c00b4255822a005c25a88a4843f00648f1421d8c6a18ec12c41af878a1cd2053d40f014d030e00c8260814f38f473f82551c39020679781af1d2d017e36486350d6e0bd4541892c80533b8476583011c4d006605389f90031009e0018ea10c823ca200cc0191342009c05396d88033017c013872f043a000c22c86c7004e1adc39384d3014e4c5c00c915f0052017c3e580810c6a18dc31c94430b861714a4d829316fe2e0446980c30026053433e8f58843b006412f80290b8617140538027262e00648af8081099e55f410e405f814e27e401485c5004e4c5c3b08759014e1f5439680290972006435b87ff0102133c02f847f22be08765c284bf08dd030617c80030c6a3cbc7bd8e0912a63aca053c02700521f3c3e881830ec21d640018459262e020431a8cd9008e0cf44da402780320874a10800308b2009c0538a2d09a600a404086370c721d6410f87cb13aa030457889a10b76004c1a5867d29363a1c1348e64858b508455e421f80320874a108027000611640538a71145a044c01486b701021d8436487670eb21f549f882f3157a060453f421d80521afc35b87cf0fa21cca060c20f014f009c10e84fd00321b2435b82f7005203043e5863b0c6a096417884bb014e508440d83f2814f006436486b7004e087427e82f700521f3c3e880a6843b00a435f86b713be0da2013c0190052020410e87cf284216ec40c89f7004d087654f80c1818215cc01440c18182058e35b86bf0e65037e16282c91bdd030601487d120264fc40b140a789120b3a00cc029000611643b086c70ece1adc0538019043e06040608a2d0e4e0b9453f40c1814e210c01480a70032) (ReplayFast.packedGroup 6 0xe9e67f903680c70e941d38441251a0e9485c817301c6433c1d181f903ee3ff483480f900c621dc9b1886126c2054c288858d0c210e9e07190cf0c3a2e921d2c0e307460a9c59c83a5206e0e9c0af936315c10e9e07183a3175641a21d2c0e3054e433c9ea90cd0c4a2e92071d0cf01c606c40e290811f7200c44d943a38746077c83443a383a2078c0ec81e51ffa420486089a1073a04b41b880ab206e42e40d083bd217a11041ad8b74873b3bb44d08255157101666ce885b00b248621cdceed02ea05cc0b3816d219a42e483490372ab60e561bc836d0af2165c10742ff84aa3ff2150ceed022613e41784297a786447414f92d08483503417f82d70dce000a031c61d12b1006626982a10032431c271806280330a842698297072a09042bb801921990a5e0e28063a91a3ee200cc62505420a8c85c8173053a426c01e82972156013c13c948d1f72071407f801900c6281c864424189a60a8415190b902e60a7484d803d052e42ac117804f04f2174c0719037072a54349c78857058621e49688fb901fe20c430e8223045607441204395852e0a84855804f054642e414e909b04f20244046807f0d2e221442d8889122205cc01e805b2192543481b8577072a433403786250b1e16c2120c2a305420a9c776808d012a018c31e805b28ea11ac864802d092a03ac865831b0481018e15082a3217205cc14e909b052e42ac117804f04f20244124824b05860d7496890371f7245340319080872b15dc866862500310e4626981b1030a0a8415190b902e60a7484d803d052e42ac0278279011a034c07c8395073603441c8439b85420a8c85c81730586187440681cf1f710e567fe9081013e40dc507835d0baa33321c8cfb909c6431c2bb90cd0c4a16cc00c887721922a74227805b14461444998406381fe09e405b80390aee4334312801921920e4485284a109c2024a00cc49700325304031906903a21634aad43918d2633921b9c9db0a7d0b8689391b90dde45b42f682eb05c21ca41b9432787220c9c5d6439187b20f7c5ba438b8832102c5d7407d89c2066a025c09b009603fc01c807d29810e0e94396a086130fd4184406b881e01aa1b4c68d1ce634bca6b406b816a16b41a383d30ea622c43bd839700d61aaa1a6ccbf1a5e0a641a643678f421e1c2ac820e86c32d9c1b08b710bea2da21b0c36106ce205c5b7436796ce2da45b193a30bae2d941ec87f112c2020c6928b3286c32da49b193ad16c90d665f285d517b50d2e36e87ee826f04dc5e9879517ed0d2615a8904867b077c83a413d83ca04f219cc1350345064e6c581931b160d24303860f18690c5e38183172c410a5614a81a886670ef41e18332866b0a2465883a08667096415341938692064a194c9a113950bee087920280af0bec82482a300ad000e0018328865b000c1d3431780060c5a173c00305cd0bbe00182ee863b000c65b430f800631e217cc00315450bde0018aae85bb000c16e42f580062932076c00301d90bce001933c847f000c11f42f18006349a16cc00329090b3e00188ca8597000c96e42c9800622ea162c003239102ce00180b2853f000caa54291800615b2137c00329f109a6001868884c3000c294425f80060c3a09ac00302690966001871e84ab000c9c6425180060c72127c00326b5090600187168467000c9a840af800602ba10fc0031f99087600186d0841f000c3b941efa39a00920eac0032781063e5af9299170d05c61ec81708143063c05041bb8e0e598a0d7c1c9291a0e520d6c6e10e69064e6c28615186d05c6041858a82c7063c0434161800605fc91c415988fa0fca0a6c3f105b105260ec81df20b104f60ec81df20b504de3c896b68253000c1c14125800644aa08ec11d182230b208ec3f707e2302a02bc0572091021e1ec808681cf440c0ac40df82e21ce2067c2b30a19017e0b3805e818306b40ea40b587a6313a053c24107a90206373876a80fb012c4eb4071800e236a02fc1dd10a101660b6841e805312b430f4019892e1fb200bc49108b9004e1288a80801f260c5744009892e251a002c2851355000e0048005000611640148a71145a044c00b84b5001e006402f805903021ed47f2809704f218742c68013000611640028a2d09a61d84363876d0d6e18dc31c81bb12f206c41278e870b56515c33e848f024a14740b980a3249a386202fc00f0c3a00140018459005228b400780591fca017c002889b1ce23a5202fc019000a000c22c8029002e29c40078b190e52264c58a8c9080b300141074029801e0164014805f0c3a00143b38335037500a602c800f00fa316c01480710c4e0714700407d8cea1afc35b8157023a55f439a4059801e016403e80051136000c02f8e0709c618745d9405f80be54ba03ec00500b2003c394899302ad016600b800f000a000c02c889b1ece13743138bb280b301f414e82790c6a006431b84b928e2001458c808100b2189c2e540598d921adc17a8c5b0026000c01f8aab1766320c0e286f91c0205cc24d884900b1020616580d100bf04740ab400f802e001400c8003007e1164009820f0302003c7ba849f00be134c5388a2d096a1ed40898fe50b1a025c7488279010239b40268167243e130a040c58d000a000c4b1848f1eae028ca2b851d1c4d017e0028017041e060404084b5016a029c02f40b5800a)) (q (ReplayFast.packedGroup 6 0x5a200cc0711f7203fc01c8093007a05cc8408049219209e4046809503a2433c00c8ffd039e432c2a985110182430c426947f0722434200cc0711f72024c840809d209600f40b990c9003221c4834401980e23ee407f80390126412c01e817321024324028839304f207440fd82a70c3a47740cd8499003101c6049804900e203320e7c2d71582531a066d0cf011a03440ab8be106c501c601e81730092432413c809503a23bb4120948d21963ff40668495138601c2066c0492192014401e8279012a3bb4120948d2196284c01881cf092a093481b4093874e024c02490c9011a4cd4066422f892e05a624990cd01cf15bc86340cd819a3ee206fcab91755033607f803920d200f413c81d10b2a03340fc8ffd0a3a527c42688650f0226641a240cd807a41a41c981d1054e00c451840938092432401e839304f202340e881f503ee3ff4153817301f2147404993351f7200e404d949f13fe213455c87810ae64332049c03d072607dc1d24049a19200f41c9827903a2134c04990cf009205cc07180cd210207d40fb8ffd054e03e428e861d265e34fc06f8fb90a6213e486340cd81c600f40b990cf09a60e4c13c80cd0c3a07440cd82231f7221f448180df218e0654a3c90ca81bf014401f84932981033686780f91ffa07ec30e85c9054e3522024c093219e134c864803d03a23bb4834816901c60e9c840811f0c3a1654438819b09b600447dc81070092432c288831a8127024c7dc84d3219200f413c817301fe033486584f70cfa431a066c0ff007243240288495019a188cabd40cd8a2a4322049c4d3219200f427e85012196431c0b9810704f219f201ec2790122023404a81d12172202414d82a32156426c868822f0126037c06690cb01ce432415084d3007a14048638a970896117c47488e1112623b4132945f05fa144498489c2807b197c8658107213600f4855804f219e038c50894c102ea05b486690370aee15e454b907f0cae19bc6e542a1a196041c15180df0536426c01e808d012a024440490ab009e09e415090cf01c62844a60817502da433481b85770af2431c54b865714490a8613c808d266a4204150817502da0d161f690cc8543041c01e804f104e2a7473183c481cf42e406690cb020e0a8c04980df0536426c01e808d012a024440490ab009e09e40e880e723b620c443e888305ae0a8499a9081068a15ec1dc4345a1a2426c863952905860342150c1d12172033486580e70536426c01e82790546024c06f808d012a024440490ab009e041c8ed887d05ae434415085012d810b5e86780e316150a8685c82a30126037c14d909b007a023404a8091101242ac02780cd2196041c13c80e71062220c0e894450062477413d83e722da0b0c1a240e7811a01fc04a816702ea41a4866884f13dd033685c82a30126037c14d909b007a023404a8091101242ac0278279032a431c54b80cd14d20b5c26984ff2cea433c2b3870726123ff407c82a129d2039c224858d08be1d4447190cd106216640b3906885434344864865f08961a14a5a845e819b42e4049819503a2144414d82a3152e431c06f909b007a023404a8091101242ac02790d104f225c43828a95019a0f6c96890811ffa430c42688df11e220d4a2f868b02ce05d486487b120d227bc866419593461c1415040dfa1a2128c24f84992196431c86489a3089e037a049d0b90126052e55c91552095024e85c8fb901fe0a6c84d803d011a025404888092156013c15190d104f2074420990cd0126127c8638577206e052c840811b0ade433c30e9438829715bc1d3409383a209e485c82a321a2023404a8091101242ac027829b213600f47dc80ff08264334049814b0812476c41894c123ba216c4398aff0c3a433c0ca908103ee15cc0f6d0690f7240da0cacfb9013a50bc2b9903702361c4472981948297059c1b8906881273ee407f829b213600f4046809501222024855822f009e0a8c868827903a243041f98ffd029641a40fa90812096027420990cd083e024c0b690370aee431c1fa883d10da15cc867936703d9107e251849f0932432c86390c90a4e113c2cc949281270fcc7fe80ff2156013c41380932982222c269862304ce432c02e865e882705d425286212981052e0e882a30536426c7dc80ff21a2059c0a590cd259a219c1fbc59102a5052e0b3814b1f7203fc15190d1011a0254048880921560a6c13c83f715722aea1fbd09b007a013c2bb90c7093e476c433930322aa42021facfb9013a03fca3b8573219d0fce07f90ab0136518c426888f27250fb62b9903683db42040f685c9032d0f7e07c8c9712b10e6643d839912190f6e07f80f91f724b447fe43c7878e21321eac8cf21910f4e2bd90c6863f12f418f9478878f2c842d8431f9ffa134ca4640198032434218dc20103fe4c2418d831f04650f16a468ffc8373040c0dc809d09c24c9405e43c3874e42021d6c3a316810ea608380f9219623547fe432186e20dd4a45832121810e9e03180e307460e9c86083a920d20eb41e1837529160c868558ffd06420c141b043c38d3a16641ba865f0ce20db42d48b42875b018c1d4906922aa038c86783a3219a18941d691bf06ea16a45a043ad804a266a1d4c06322aa0ea21d3c06322aa40dc071837120d227c41d1806306e241a48aa83a6875340dc07183a31755) (q (ReplayFast.packedGroup 6 0x33fc434886310c222fc42b887702a2079c944909b217a31947dc403da06e005c834805b1ffa07e48408a870c3a433c01e805d09a613f47dc833f0092210201ec05b1ffa043c00b90690016074477690c90b2a250c667886910c60d6c1ae889315fe42f484d803d1a5e096c1298237215633a4015822d04ce2cb432f82fd0c960984077405f802e41a402d8ffd0016074403890cb11aa06040c1903719fe005c8349037023242e402d8ffd021e218c430885710ee079c85e805f00da03fc7dc807326de4202039c01700b63ff40e881f9229e0a9c058405f802e41a408c805b1ffa017c2ce90c103f24202038c01720d2059c02d8ffd001607440838073206e046403e81f92182017c85c818300e2250c4338861120621dc1118ab902160c7c1ea407d802e41a4039810721022a1ca23407380e642042b983a680e7060400b906902ce07440398fb90336137c2bb90c680e7005c834805b1ffa002c0858a15119e12c486490c70b2a521c29b84c2802f016c7fe800b012240dc0bc80950752235486586230ae6433c039810b142a233c24884b12192431c28a844b09ba150448088e5002d01ce02d8ffd03ea42040fd8091206e02540bc800b11aa432c3118573219e17241d490c103a23ee4825807d09c206e4039833f002a210441e884715fe15dc472886d120e235c43c90c7033215042f481d708be0ebc28c85130cd90256866862102be0092048c05b1ffa04e4048810701fe432c7dc80a3089a002c0be83a88123024402d8ffd03ea42040d5816d03f6002c0e88a0904460a9c310862302f6433446a90ca8123016c7fe81f5146a420202dc1d101f2016c840803101220e9c2b990370176025483481f7086e28245d288770c462a74865950b1f72527c28885f91636203c5d040bb8176163402d908101220e9c2b9903702da00c407c80d303a202f483482051286218c4308aff10ee088c31182a521960b0ca858ca31f7102f60af80bb812200c402d9081004a025483481f706420a9c9b18ba10bf62eba04ac05b21020e9c0488573206e00c4049c1d1175502468668175006218844ac887b1642024c2508090812700c486681750c42256443d8b2110f22bfc43b8a9d00b642041d385d301f207447758ee72196542c7dc809b017a02ec240949f0dbe0aa437f913d093a02462d880718b1a0092031c62102ea146c25085b112122c8444b94e70c3101860b381d10c521284012858d1179016e02d818501a607fa02dc03100c2016c0319509219d018e776857d0ad604a2030c05b030a034c4d081fc80b7061481b8a8702da046c2df936f206d01260e88865005900f616182eb285e3ee2016c1672605006601883608017002c840802d074e016c01e8393054e012481b803b219a05dc00c827903a21884544806103ea3ff407c822910f621f441a94bf286a128486890c72196113c27b8699274d018601690cd0c42016c01e8393054e41a42c883b51a89016e0249037007a00b48668177001642040e881f703f241a41d38ffd0b22188407c80431332432c430950b10ee2ae4111404980160c2c840402d8016420401e8393012202540e880630ae640dc0169069009200c44fa40498b76002c840802d20d200f41c980630ae640dc0e880250c46432ca8580de805b002c8408019007a0e4c13c81d103ea07dc4f78ffd054e1ec407c80311485002e024802d001613f4867861d009200b400584f9218e00fc27e80e300b63ff407c8061007a05cc00c827903a20094a60858d093a528c866859920d1002e02d8ffd01f2018401e8173009200b40c28279219601c486584d304f2284431490cf219a1404863849b0ae6002c81b4071804a163403880e3150e14040258573121e43342a185b080e3027c335405b807a05cc024802d00320e4c13c808d03a23bb4a2d86f300b6432c0498071261214b417b8623217a1104a0e4093820e13d427990cf01c6431c313803f093626b4a60407181d2006401e8393012a3bb412782510e1a3154246405b814613bc14f8242809713f428090cb036e431a024c02d09a6061401e839303a23ee404e8049209605cc19f819b108220f457f886510da21e409582a703f641a408f81550be2065a024cffd1f7200b426981850032025482580c10a221b942b3848d239e2c42016c185003200f4046809503a23bb403880611ffa05cc016855300fe14447dc904b293e0f7c425861d0c42433c8668573009100b607c8173030a09e404680952196016c025802d0a22430c4268a9d106a21dc01d803f05ae0f4c81b404b9f72412c025402da19605cc04f80d1019600b4243858d012641a42cc90cd127e0f1ca32409381f205cc08f81550856219c9c8838f217a0bac84d407f94d21494178405b8936128486390cd00b615bc9328bfe80e3006402e90cb007a0244046807f03a2188ca468185209605cc02e8fb9020600e4865819b044626b426f887b139e431c868869700b5012681b811b26e900de0288279045e476a00cc1d1012a023413c803d21920124049908100e23ee48258019019a3ff407f803900a205a4868829d213608bc07f803902e653048ed862110b6433401b83ec82d300f40b98051072609e40e884990826477486682a70ae607ec0f640cd81fe00e40b98169019a432a0b4c4950095033602885530a22430c42688350f02) (ReplayFast.packedGroup 6 0x3ae0e68fe880fb01f4b2140e98062263a073c15f257502e611e923e810f021c05c40e3a6a60d8206fc1671da2054a06ccb31019b4f4c59c80cd01a756641b040d180d6093a066cb37167e00dc2058919168e175c3418b34804300841a440cb804231d2060c021099d02f60108a46817700843ed40478042011a05cc021059d02d601086508163008416440a3804222ca050c0211141025e0108880812b008443f40918042477a043c02110b10216010884e80fb0084422406b804220b202ac0210ab900d6010803480a7008404b4023852a2afa010c06b0046008402980310345014e035803100aa014c266807d00d50206012803680fb296c4e840738f2e1ab2038c45909ca474a035c06b138e26bc2fa89a880d734944c58a0500a6015426640638df60fba030c6dd07f60d8202fc79d102a4aaa02dc38328a5012e326820e808717dc5d1403d8412000e0018bd5179a182400f4003807a2cc40019175007a2d1401b403d80064d8c1f283cb17ca2e942ac815f05961ebc2d28b9116fa16b405a40038006205c58840038fca1e2c01e8025102e2f9402580570eca016c1b08b91055a106402186ef176615644d78bd509825ab45ef893d2c362d5c369815f06a60d44001845480b700f4012805b23962f0a02dcbd5102e182c5f240578ab21ebc107404b83de00f2021c03d004a47345d28b9116fa1fe43fd93ab10362f941e5879100d500f640b8721006d00e640b93c7034a00dc1ab88c5007226840a487fb158500e601b88c50bda0d5c0d2803903c606ba01cc8c50f521fec8e84037806e31643d48c49168200e41e58c25006e316438188371026315c0da83f12596258489c803718b21c0c5a0842f235e30140b58c1a807300dca798c58806f2d044f18037007200f462b81b5189230940b1860b0c0e306c61c8c430fd202041b3403d900a206c62484d92be6415c02b4039806e0b0c4028b4113c227741e587910072306c612834107ae30341a380b505a61d4c9d98213042e22c449488d9247e5a840cf82872cbd00e601c8805009500e662883cb0f222d04612803d180a58744b98829008600e462b40438daa0fc4295403da23610841fe8c4a806f2fec01b8c1b007a0f2c0218c5700b6314402f8c0516820fe43bb834b12d23ad42108c532ba2303202fcbfb16821e446dc8c2480b7201401b8c1b009747bc4a54043806e306c01cc2cb007100f601b8c1b100a009a01ccc430c0e312201bcb41006e315c1d581b5032231240438c24806f0eac01b83ff0ddd00de5fd8c310dbe2d041f088051892177405081eb0df61bd46028c3918a646ec4a5402783aa252a00fc0251681005e0d894a2802b1c14534400b802e420400585d3074d002e8678015219a15cc81b801f2196010c7dc80ff007a002c1cd83a30ade431c26f86230285007e00a90cd002e42040258573206e12d40218fb901fe00e401e800b07360e8c77680271ffa014c055810f01d6111c88e829f2192007c83481190b2a05544338861006e21dc04b82210306110419983fe803f002c00b9081004e3ff40558015219a043c07584b5025a05f400f826d010a0682013c04b00863ee400b9081002a433400583a3004e41a495b812d270e1634864851d293e213446f80db01cd009e0218fb901360054866804b0ae640dc07f803d0746009ca6c89f310aa2a742fc80d88097005c1e14049830245a41be823e8087005c84083a7007a005c84083a30016542c8658623168100f600b9081002a433400583a31dda038c2b98ab92a1609548658ffd0a36188c05c8c38802f002c776803d01fe03e400b403d80160e8c01e80e3168200f430e90ce807b00548668573030a0054866800b07360e8c7769037150e00ec08d936f286e215442d886d0c3a433c2df86231ffa432c029810f096a03b429390c9007a3ee404e81970be200dc4f9809702fa41a201ec4fd052d005e17f8fb8802b0e8c0058621002a16342c890692ab640dc00b8a87157206fc4cd90bd08020a9c6124017801618841d640158c4216b4005839b0746310c00a90c90b46125c00b899d0b62041c07f80f91212432c7dc8ffd11da065499190c70a22036a00ac6210746002c2368b41074618840058c430b5a0e6c7758ee701c6005c834803d034e0f2c2b5857b0b4a431c3c787a70f56127462c8c530b622e5c48580150242048c47184610cc21de441d403d81c6002c7769037150e2ae412a950b1ffa010c865401781c60e8c005839d13423ff481b8a87157206fc096950b11ba42f486583bd00c64302005ceed03a2016c7fe801720d201340b3800b219a00f47dc803901fe012c8658049210202ac1d386210b22017c02e824309f613b427b8707218e087424e8319133a16c40a5890f038e476a02fc00b219a005c31085a30049012602d8ffd0096432c01e8fb900922bfc00590cd002e41a419f84d300ba43242c98621028d012e00590cd002e0184834403d807a002c86680170b2241a201ec05b1ffa523401e886b1222002c866801720d2059c0e8804b21020e1c865819509fa431c867849d0c4a16c2025c03d10d62444433800b219a005c8348167009a0e9c025862100ea16c2024c863007b002c866801720d2059c0e883f68017017c00586232195002e02f801720d2016c7fe800b03a223540c08183206e42e408c803d054e)))) (q (q (ReplayFast.packedGroup 6 0x10f46fb8e1b03c24a22017c6330c5e001475d8267111a220c00e8f0d001e05ec0258f1d0c5a3a7c13d82c3005e12842528f171e4e02841518ed513fa0b1c6fb402f8c6618bc0028ebb04ce18b4007802b112a24844498e3b00760074786817b009e048c41980f5017a1a14793402b803a3c34007837906da3794148401d801e0dc4783817b000a3aec0258f1d0c6618c4317862d093a04c4140827d1e4e3b5423088e911c2224c476826b060a386c53184ad022d003e0028ebb00963c74319862f1dde09fc133888d11c6003c00e8f0c801f3bbc0028ebb04fe18cc3178267111a215c0258f1d112a24840148f27134238ec44181331d3e04dc32794b7006600bc015804f024618b409c8be7027e003c08d8e7d03ee068a09cd4b70c9e00bc015803b0c6618c43168031027620840d18e7d270606340c58d20826f52dc017802b024605040a2811b0062068c73e41338c6618b41ae824a826318cc31780051d76099c44688e300963c7400ec6310c5a244a002c9a107023c1c1ba8eef070a0dfc0258f1d1c76007445c8933000a3c340148f272cb23a7c21d8150805318bc31687b3051a1294343400580960dd41bf8385003a23bc71d8eef1e3a3794318862f0c5a116424e846111d223ac443885f000a3a7c8b78a390f1a40ac01481179e22163c23b401d9c763bbc78e8de50c6218b442b888311c6001474f916f0f1a083c00e89131e1900763c68eef1e3a11a42b4864f1e4219a479387d90f660072063c1071729012e4d08e3b1bca18cc31780c70aea15bc2b282f302523c847778f070382012c21d89fb06ba3a7c08b8267026e3aecb2c8f26822f0704445887703ca187411240c7934238ec6f286330c5e18b4786813102660dd417981391d7615c479081c1018e099c446885711c62b9c2338117270e3c42099cf0d0262268471d86330c5e18b4777804b02661d543ae878d0ae23c840e081491d760e24133888d10ae238c9b784671cfa3c442cc8a6482930e048b78f071d3e10ec52241339e1a04c40258de50c6618bc0948f07087604cc0be81230c6218b4446888b11c622dc233846107423c4424f87b10b3252c4793404b9bca09fc14682851d763c9c74f837f070a012a098c17d024618c431681310b2e158cab98f2103a200c409c8eef029209e403a828908c23b5447180bb10f22c2c78b41498b2e04c4ab981390062158c2ad87630ee21d6c4d08e3b007605f409186310c5a052423088e311d6217c9b78ae71cfa001c0fa883101f2386a0a4c6330936127c2498f171e4e3c440508a01298a3b543328e1b1d762be418082631cf904e601881d1134238ec31986310c5e18b41b883751e0e3aec0638267111a223c42b88e3109a4dbc57384611cfa003403781f528c6386a063c27d1daa031c79641379bca18cc31785750aca0bcc777828d0267099c75d837f070a083a091cde502da05d40b981671c763c7477782d91cbd03be1338eba81cb00dc61185d71859034e20a8411081a33149618d2a8173355c20e841b195e4b0c686403d8f4e587c21280b9003e000c01c803d05fa00dc0c381a5190a05240f189a11fe24f0c0e440b9803e000c01c84250805020e63f8d54807b566401e801f006e000c3a08caf19760fc42ef82bd12c2020c9e98122807b007c01b9599198600f4657401f8062000e00f81d11662034c00f898700064f4c5c8400396fa03941568ba50006007c20883b1118e22c4b118ba500061b5436d8bdd176602d41e580b9224d03964c3801f803e00dc8e680ef06c20394067801e81df03bc1e5801f07ca00da077c0e517ca2e4420c8003033a25cc31f8b7c81cb349401b40e3806e086c06c40d18be22f02067cb3123962c42051c70d04ea4414073832b09060394051400380062f8a066c0d9239a263a065c59b0f465202054c1cb29b1021e05b8bd3010e53cc5e7408781522f445c68ba107b202dc5e98bcd1796175c965896107b2175c0418087019902a605b8bd3174202a45df859f01b208445e640b7900a263a054d69f01b218345e540878b3e2f2c2f98bbe804302dc5c3881b17ee2ebc5f286ef010e0ffc5cd80210e021c1c5f992a306c21e4c02d408797da2fdc16583fd17a604dc5af9113273e256c33a92a30622038a010cb8710362fdc5d78be50fca1dec1cb80b717da18b43c586ef0bda17ac5cd87e3068e00840438bd3222625544a4855717b5021e37287af0ab2083c38c835301a201ac1b0821d05ce0b74a7a82b5019604e449a4021903617b43c585eb17361f8c05b8bed0c5a2ebc3f286e50e921e3c09b81330ab2021c107871906a601ac10e943d08c60082043c81b170e02a409b80870ddd02a640d8bf7175e1f94372878b0dde17b405485eb05de03bc39a8b9b098e19d402d836108a6021e06287e50ff20bbc16f82eb0992555c04340b785c217b405b86c30e36471205bc5ed0cd20ffc0678b5f07a21e245c3881b17ee2ebc23486e92bba484c47a8235047a19d4394872b17e6141c3c980b728b65a84192895b27420c44b5840cf8bda11a4067416386760abcb16413397ee2fcc9518793026505360a6827082ab5aec461836482a710e416840e3aa9a038a0a5c5f50c1e00da074c0e91295051e34a81ac8287084406c412b8be200da091c3611956086c6544121864607cc197410387ba4912077c2df0465) (q (ReplayFast.packedGroup 6 0x1241b88215208e008c2209468809f16648748495092643ac87385770ade008c023c04b21e100fe3d8817d1e62011c094800b21ca0794586403b9e6205cc0b690d3072a411a019c0330076009401d80331342188c2fc85ff21d6008c9b18bd2807700cc4d085110076188c30090eb0046036201dc0370c2624e4afb40338a22057c01990ef0c4200dcafb81e503b2185c8729085062a2b1c1b891ed0882355a019c15f0a223cc42cc90e90a2a14748759005096a03b2017c61d0c4243c42b990ee805b09040d94015a1a60a1400a402b8076434c0ba802b23b60164a60402ba1a605d413f90b10702439432a822b0732035200ac015213d00a61b890e4803b4b4479882db05d2098419d9308802f4014a46945b0de613bc16d826104be4c2200ad0d304fe0a34858965921e5003e23483032bc900260c78bf8800b00a43188633000a397c00b8e3b023200b4026800f1e3a00cc04488631042026400e8f0d0056379431780150a220024788844f0a4e148470d802f013e37dc73e84f929aa542c362830f0562015200ac6310c66001472f80171c760464016804d1042215c00e8f0d005612bc4d18df70152026c7908e1b09ee53ea007c0171c7600ac007803f002a386c00e8f0d18fa13dc790804b8c3a000a01fc03f1e22001472f80171c7618c431785110b2a11ec47b886b133100563188633000a397c00b8e3b023200b402680151bee026c4108863005233fa01fc0151bee001472f80171c760464016801d1e1a01343198631089e00bca49858d007e386c04d81f1244100fe025801d1e1a113c00a8df7005600bca49858d0ade3c840028e5f021e4c74269803f03a207a417d8e7c809700546fb802b003a3c340178de501ea040407b931d1daa386c275943b04b100fe00b8e3b0396001472f812316d60cc2017c0051cbe005c71d8119005a00ac02685110a4e386c07b809b03e200ba00ac01d1e1a00ac2578de509f2044c00a82f0802f007478685771e3a00cc00e8f0d000a397c2bd8f21002e37dc014862501fe071406f4017803a3c342bd8f21006600ac0028e5f09f232d473e8625002e01bc7164033800a164472f402d803a3c340028e5f0076019c03480651c7600a42bb8f1d0af63c843128591086500ae00e8f0d00563c74016803b007d00b678b8107000a397c0168df70052188c0198e3b023206f4a1b402d800a397c0ef8f17005a0074786804b02162694790802b1e3a15dc71d81c1000a397c09189e91615012e0198e3b009e012c790404f80563c7400e856f1e19012e0028e5f0232386c0ed8f17020e189ca1c403380563c7400e85771e1900b678b80051cbe39f408f81d3005a386c04f8032805b001472f8e7d1e2e041c0168099013a37dc085804f0096189ca23404b803a012c786404f803a013c786402d800a397c0e9811f009a18cc318882110c600b2027c1b1009752b4790403f8aee38ea019c0fd003a3c340028e5f009a048c3198631104200bc43185110a2e053c788858d24d900be31986311aed00ae0028e5f03be3c5c314801f006d00a600281df1cbd007600e86310c5a00a4793849f08c100a600e86310c5a118424d8f170e523cb200ec03f000a397c47488e111262a7400e849100ea127424d849f09263c7478b8f271e2200a476a802f1c7600ac08781131c3637dc0ed86b3293e0bf418085111d76548c01984ca805f21840028e5f009a18cc3188119009e207c0e881db0132111c70d402b8c6618bc0c0897f01dd00a600e849f1e4e126c78b849d1e3a23ac42f80051cbe048c05081811c76003c9a2401d91c22184474888711d600fc0028e5f0056007407a804b005d00760368e3b007e23ac0148f1d000a397c02681231bca01dc00e8ed5051209f414582831dde3aec7938e9f0c9a0ddc17a401d800a397c026812311d600fc03b827900523c740368e3b0302238447680bb1e2e007470d810d119e521c788402f805a39f200ec0291e3a01b471d818111ca210447088ed007e00bc788801d022237dc04d94a90ae60714790402f8c6218bc017406d807e23ac01588e110c2013e0028cff1cbd00be28b84748057001472f804d0246074c0ed81dd1cfa386c78382151daa041403b828904fa3bbc1b78eba805323ac42f80051cbe37940148e3b02322b9c9b8800f1bee00c478b82550c52386c0ed8036805318bc0028e5f11c223b40278f11007e23ac0158e7d10c22a74474891f110e0134091802f011605fc77780291e4e012c03b828504fe0a2474f8ebb1daa08d433284cb12820bf41898f071c3607743dd800d01ad013e2c98b9c809718cc316806d020a03fc76a8df729be0b8c16182491d3d00be470802b229a39f2015c861000a397c09180c8803b23ac47480051cbe0134091862f0956233c13c807702123b5414982991d76083474f400f837a06ac0e08df71cfa542c79040058246012c78e80051d76003c0bd83711e0e0074786802b1c7600bc13c828104fa3c9c76a8091014204340888f171c3637dc31481bd03c20c14240402f805638ec01d801d1e1a003c0028ebb009e012c78e81230c6618bc1338893005e0a6c05e8ed500823c5c2508107106501062578115008102f6007802f053618cc31780051d76099c4458877005638ec01d801d1e1a0dc4783804f00963c7409195311e2e12bc0208113021e) (ReplayFast.packedGroup 6 0xafc01a4037969e103c5a6402d880600b2012c08307d20fc467d401d93422a9a00bc0e30019004e00e80e7220a0adc15d835311590036006814b1845003661787e7001a004c616878b0dc6205c1df916d004a0364408928d1396005c3ce816100bd005e0098c2d102e036400686e322da00943c583bf10224a3404793d1066d004e0098c1f184617cc01b40138fd601246109455081203949e9842f1565003601b8c23001a052c617400d801a1e2c3718817118a0efc8b6857301b200944e5928d10210036006804d184100360098c27001a30b4611804f016a30ac3bb86e10f1a14ec61191750a921ca460e80712261004e61685ad184634444b389290be617c4a798c1f184230ac1398017185100366168c23002619d40068c270efa34444b38929009630848a480408097308c616800d184e34444b389290b5a16ec6158017185217cc1398c1e801b004c33a80e5185a16b405a868d185630a43c9800d044d004e38187e70096013461085590b7a1e9c0288c270f1a1b8489886530e6a15bc2bb8a410182004c06c4051985a013461085bb185616b46118d1112ce24a400b8c292562013e2f98c1e80830104615404d8be2308a025c5b9184201260958c22808300dc61185bb0be23082006c00d01b100fe01889f28077078c0ef8fde80671b94284400f806200ba004c0091f5601240048fab1782003c5ed85ff0005003e3818ba3001e000a004c0091746000c0198bdb00731c0c007d5e10285002600485ed080e448c00740098bda101c01c84bf005e003c01985d316be00245d789690622000440e93a517da553465340398bda00e2007c5ed001e00e60198bf900722f1c2cf89cc801f1f8401985ed0ba6003c01d80410096271403d8b5f17ee2f2436e82ab259613144b495af17e659cc01f8bec8097000c2fb8d2501b1012601c8b52808300ec0078033000617b402080478be62f22020c5f316a60f8c020403b801e2e2c01cc5f30005003e0078003006600e45cd400f8ba600cc01d804700060f8c2fb80d90b3e2fdc96588e712d22f4c75a85590db2003c9518bed255e00ba023cb5f0b3e03640018211169d00ee01985d3001e301c01d8b5f169a167c06c8171169d00ee01985ed00762e6c4ab8041880a2064000403b8ba6000c019800f00761df439185f701b2167c4e2803f8ce600ba01dcbed0073167c2fb80d8806700cc00188050bea2e3c30180cc8067000c2f680330bea2f62019c0390066000c4028b5517820f8c030860301b2472c4c740398c162d540318ba2806717d4001402f80062dec06185f5170d00b619380008057167c06c401f803e00e2014c0f10e0a02ba008c629002100963f3831680470c8c176401d885a028a00bc7791bb10036018811c8017170c2e28052800f091c56f4001801643bc310800b000e03840068017001643bc00390710002411c0b285b11692242200bc00b21de0004250802321d50036006800b000e0382005c00b00620004823800720e2024c005c00b21d6001c83881df0c4600da00ac2110005002e0059085096a3cc400a82411f960004823823109a64f242f74015801643c425a804b210a00048238f31005a056a005c0010046011c001950b1f96001c8388001208e04640b2800b001a077c87485f10bf204fc42a8a9d293e40142938bc0801b001c83881df000227cc823400b800e41c40ef8001208e16544f94001805e000400193d506a9000600380e121de41c40ef8167006e00942d1843f000215ec873849d117900068778003000e41c40ef8167009a43c406e81b1210a029493594c3094e43ac08384a10b6224244878a9d10c20224000800d23b6519413c8015200a05fc50a4007800e002c00b80252ab5005e00580071e62005c0d4803b2bee020200bc0030017001c79886230c3a188487590f121de12d40be89ed0f0e158c2b9802301960bcc01f90d2800f005c87781750b1a188400390e7093a16c448789030066002c02790ea8017007400590e91e6212a4089807f003a005c00384fd1342160a00ec01721de18840ba858d000e439c24e85b112122a7400590e900663f2c07f83bb21d60074293810f178654ac0e1401d80664014afb949e800f005c87786210b1a00cc00384d3002243ac27c84f701ba000a008c175020e3202003c01721de05d4310858d006600748758107094232042d8890b1642004442b887b291a128408381750c423f2c27090f10af6411c10c9371018e001c0f280290055007600590e900ba004600b90ef0c420122005c01721de05d4310858d006611b424b85b11212242c4768aff01b611cc873801100a243ac00e800b076e0f2a00ec4d309f213dc7e580dd1595002e02890eb0b1a005c8778497006605d431085b1121223b4239844901b6439c23c890f001650fc08280ff01f242f47e5801d2009002e13c867f002a0104879800b28ce0a0c84f40518b1a00cc00b90ef092e05d431085b1121e240c027c1070a89005e00b90eb0c463cc4001835500760126afb815f006d00ee0fa89a104aa086200bcf310076012408280ff01f242f400b8fca8093013c2cc90e900a2165c2cd858d00663cc4024861d21e215cc2b78571208e008c8738203041e036c47788ed11c6209c233827926da18f411c909e8093013c0af817d1e6200dcafb81e503b22354872908504f2))) (q (ReplayFast.packedGroup 6 0x206400b82b30fd200641de8025005a1cbc17282e70e3a014c010826f147a01c40968c44805b003440c86e70fd200b438d80b3129616ec3d0803e8043005c010819304ee0482016c00d10320154373800d0fd202cca8b87c50f7a0ce2012c3bd07821b9c00682b30fd2010412a803d0d8600940149511011a051c02e962c804b0cec0b19653028e45ba00cc7e90032095495380388033003440c86e7003204b48cc9553006a0dca00cc0171fd2003440c8017004a180c03c808a801b00649e9800d06e500760758b2e801b00349e98019129500369e98069003200b400b834f05661fa402183cd15860e040ae804f00060074194804b05d60954062800d04761142027c043069e4f4c03480190fd2013c00b82b30fd21b9c137804100e2012c59e404f977624fc2b8805680874f4c0348019005a005c0218ad313422d640274025804a000a027c02d27a601a400c8017077a01fc10c808b0093180c0014043877a1fa412a8058807b0acc3f4830f053e01f2016d3d3069e0acc1e78019002e01a40244019825e47340744013a2360062007c13d0402005a006c4fd00950016002800980da003c002800d0011003e0048005002e177c0078013007a18246768d1d082e566465c401380120014027400f800a005c307800f0012001400b820b1a55003e0028017001e17dc67e400f800a005c00485df031217dc007810323e625b494b400f834a004c00b40098016001400b8043000500160288009006200b4692800500fd002602d800e800b1e840044001800a0002030c7e904de09a429980970112304a02ed54504ad016e03a8060800b01dc0024059842a122a029c04b06e613c4af240498cc602ac0d1812d03ca0cf2000c047000100e6a88848a806f0fac1f8802e805b021c00589bf000500ae02f800b806e002c0338003006e17cc02d400b801600ac01b81d100d9002e0058069005900de001800b01220f6401c805100fd002e3d18009812200b440c80030016029c0048361005e0e2c4a291f312da006c02f805900ca20bc024805300ba1e141b4401b8efe023a004c02d0016029c00188190f62024450c801b005e0d1c3bf8009008a08f403d808116be2d6c01b8072810344944b4896712c20c44458913901064ea203dc003169e2ebc5d482ab0dba180c37a874501b210241a68b1a80131dfc0488347014e301c291896912ce258475a8311116244e4004807b133e2d3c5d38ba90556191c18482450e1619e40aa407b814e02440408b5f125a2d6c01b8be88013258489c8967116225a418885e1001201ec040c65901022fb203dc99f0ce62e9a00dca1900be0164032805d009200ba005c02d0016206402c80030bea019a005c09100f60144048802d1032002c001801b0126263a00dc02f175e27ac5f682110daa036400d80848127180c1f280d8810b54dc1b0400b858600b440c87b10122011411e802f068e1dfc00582c1143209741b082ad071659a4515953b0c7e231c35288a311620c1c186836501f605bc2228334801700b4028802f017e1a5451b86e710320244049870501320abc0dd92a70a961534196808500161d7a04cc02f005a20640488361071654ec341863f0db625cc04c91a5274a2eda04cc9eb0005024e0018093175e026404d836113d61a0a04dc1bb13464a9a04cc40908160262049c0930812106404cc36103764a9c27c838c81271dfc1a386ad0f2e17fc5e2402d805a02460018091002a2e22048c0911a4a2e6a048c5f5171d018e8e68062811f474c892800880fb01f492183ce81172ebc02c83eb005d022618e806881070aac36e83eb02a61cf2040c24507d60aac9d4873d0872437203fc069000101f615c928080430084001406180f601841f58b88800b00140ac402d800a00b2012c005004901ee002832680f300140a64077800a0eca03ac005068501c6002815680df00141e4406d800a2732034c0051039019e0028bd880cb00145ae4063800a2f42030c0051731017e0028bac80bb00145f8405b800a2f1a02cc00517f1014e0028bea80a30014201402183a20082025c0050bdd011e0028406800f1fcc003401f800616344c7804b0bfa00aa004c00916a1001648c80e9000a069c0af801e800b007c9e8800f000a00c40018bf70bea2f5a01fd545034604b421340218c022cea009c0d30171001648c801f006200143c8802101d2004c4ba8929222216b416640138f2258740094021803e00c4001839f000b007c0188baf000a19d4018800317b617c45e980ad006247345cd879300b6004e0678360800b007c0188baf00062f6c0108bbd0be22f4c2ac878b072e1dec3f291cd00ae1c645cd8353000a004c01f836100fa011a01fc01f00622fcc3c98baf072e1ec43bd807900b608f48c692a2802700c45e991cd1736057c5d781d126a60d8420594f52c1200fc1bd836b20d5001600f8031175e000c5ed85f117a647345cd83590fc20e5c5af83e70dbe0ffc15595df000a0d8400991cb17e62f249cd86f70a7a2fb448a913c804300848b6401f80a2007c001805300190156382837280a7052c00a8d56803f007c028c015002e082c0218016809f082c00b401f803e000a024c40f119a196200ac049002a038a026c56b05a90036024800d04163522025c5f901a1012610480e280831fa488e810f058a00a201ac7e90162) (q (ReplayFast.packedGroup 4 0x14964800c802300c409381a5266654f4006c78703aa0134092400b8062005c005800d16b200b401d83bd0039003609082ec80170024018801728b607940114009801600c400480270009002e018800d0016293a006c00b2a8e0012004c00d00620022005c0110062001c00483bd004a00c400540118062001c00c8008801f15cc56f400b8cc6005a001c003001e005c005821100bd003e005802b0016007c031400b801e02dc008800b239a005c024800e80232e8c00291cd0296003e0028003001e2704008800f1746000c3d285f7002d00465d7800f802a002c00891cd001d0046005812f008e00bc5af86dd006e002c001807f003625a4188801117da011411e828f002500464b4831100165534009400f801600341af89bc800300140068000800f0014003800f00220d3c014806e80231dc4008806e805310940948787001a01a40004011884a15644a540078fce0dcc00887e7002e1c842a4800680231f9c36586c10fd2003c35c800303223a2c4a583730b1a144429785991d1e004426980078096001a007c005002e00cc9608035274a1b943c384cd001e1fa41a781252586018404a8029062a03cc023808d040d00ce0258032806b01a4561403380e22b72016c1e503be078c7f540218f0e04d4107821f00d6249c0194019801a) (ReplayFast.packedGroup 2 0x6000400280312a6a002402580070a920dca003c0010f460044004804b000e00143f480312a8a0082004c009000a002c003c031000d00060188001000d002600480470062001c0068001800200c4034870314f9003601887a3001a0be43f9800e80230d3c002400d8022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38959 : (runProg 6 (evenMask 217) (s38959,get4 s38959 0) p38959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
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
  have Z188 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z608 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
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
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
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
  have Z718 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z721 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1979 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2414 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2416 := (m.upC 46 0 [44, 38, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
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
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [2] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [6, 27, 33] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  intro h16 h47 h64 h78 h90 h91 h96 h106 h109 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u47 := posOk (f:=f) (i:=47) ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mpr h47)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u27 := (R u91 Z1341 91)
  have u42 := (R u106 Z2136 106)
  have u111 := (R u47 Z2401 47)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s38959 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3207,Z6990,(R u1 Z5 1)⟩,⟨(R (R Z754 u80 80) u111 111),(R Z4162 u112 112),(R (R Z754 u80 80) u111 111),(R (R Z754 u80 80) u111 111)⟩,⟨(R (R Z1548 u90 90) u96 96),Z4926,(R (R Z1548 u90 90) u96 96),(R (R Z1548 u90 90) u96 96)⟩,⟨(R u47 Z2410 47),Z6006,(R u47 Z2410 47),(R u47 Z2410 47)⟩⟩,⟨⟨(R u68 Z163 68),Z3488,(R Z7342 u64 64),(R u68 Z163 68)⟩,⟨(R u4 Z980 4),(R Z4434 u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1803,(R Z5126 u96 96),Z1803,Z1803⟩,⟨Z2680,Z6256,Z2680,Z2680⟩⟩,⟨⟨(R u4 Z346 4),Z3691,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1135,(R Z4669 u112 112),Z1135,Z1135⟩,⟨Z1968,(R Z5406 u90 90),Z1968,Z1968⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6526,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u68 Z587 68),(R Z3923 u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1384 91),(R (R Z4794 u78 78) u90 90),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2183 106),Z5705,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨(R u57 Z2955 57),Z6717,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3319,Z7064,(R u65 Z24 65)⟩,⟨(R u16 Z779 16),(R Z4226 u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u91 Z1590 91),(R Z4982 u96 96),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u47 (R u16 Z2461 16) 47),Z6074,(R u47 (R u16 Z2461 16) 47),(R u47 (R u16 Z2461 16) 47)⟩⟩,⟨⟨(R u1 Z188 1),Z3536,(R Z7538 u64 64),(R u1 Z188 1)⟩,⟨(R u68 Z1015 68),(R Z4466 u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1836 4),Z5191,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u120 Z2710 120),Z6362,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u1 Z401 1),Z3756,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1176,Z4704,Z1176,Z1176⟩,⟨Z2004,(R Z5560 u109 109),Z2004,Z2004⟩,⟨(R u120 Z2896 120),Z6553,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z646 u78 78),(R (R Z4000 u78 78) u96 96),(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1419 u27 27),(R (R Z4829 u78 78) u96 96),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R Z2236 u111 111),(R Z5790 u109 109),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R u121 Z3028 121),Z6775,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3375,(R Z7127 u64 64),(R u68 (R u65 Z62 65) 68)⟩,⟨Z875,(R Z4272 u90 90),Z875,Z875⟩,⟨(R u16 Z1618 16),(R Z5021 u109 109),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2576,Z6138,Z2576,Z2576⟩⟩,⟨⟨Z254,Z3587,(R Z7659 u64 64),Z254⟩,⟨Z1070,Z4548,Z1070,Z1070⟩,⟨(R u53 Z1879 53),(R Z5295 u112 112),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2743 117),Z6414,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R Z464 u42 42),Z3808,(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u120 Z1221 120),(R (R Z4744 u78 78) u112 112),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2052,(R Z5607 u96 96),Z2052,Z2052⟩,⟨(R u57 Z2917 57),Z6602,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u16 Z665 16),(R Z4042 u78 78),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨Z1479,(R (R Z4851 u78 78) u109 109),Z1479,Z1479⟩,⟨Z2278,(R Z5825 u109 109),Z2278,Z2278⟩,⟨Z3086,Z6835,Z3086,Z3086⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3422,(R Z7214 u64 64),(R u4 Z146 4)⟩,⟨Z930,Z4374,Z930,Z930⟩,⟨(R Z1736 u42 42),Z5050,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2634,Z6194,Z2634,Z2634⟩⟩,⟨⟨Z315,Z3632,Z7737,Z315⟩,⟨Z1113,(R (R Z4622 u109 109) u112 112),Z1113,Z1113⟩,⟨Z1939,(R (R Z5351 u90 90) u96 96),Z1939,Z1939⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6478,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z541,Z3873,Z541,Z541⟩,⟨Z1310,(R (R Z4768 u78 78) u90 90),Z1310,Z1310⟩,⟨(R u121 Z2125 121),(R Z5644 u96 96),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2936 121),Z6656,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4095 u112 112),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1508,(R (R Z4886 u78 78) u112 112),Z1508,Z1508⟩,⟨Z2362,Z5862,Z2362,Z2362⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6891,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z3233 u64 64),(R Z7008 u64 64),(R u1 Z10 1)⟩,⟨(R u16 Z761 16),Z4182,(R u16 Z761 16),(R u16 Z761 16)⟩,⟨Z1553,Z4936,Z1553,Z1553⟩,⟨(R u47 Z2414 47),(R Z6026 u64 64),(R u47 Z2414 47),(R u47 Z2414 47)⟩⟩,⟨⟨(R u68 Z167 68),Z3496,(R Z7391 u64 64),(R u68 Z167 68)⟩,⟨(R u4 Z987 4),(R (R Z4443 u96 96) u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1814,(R Z5157 u109 109),Z1814,Z1814⟩,⟨(R Z2691 u56 56),Z6270,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u4 Z353 4),Z3725,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1153,Z4674,Z1153,Z1153⟩,⟨Z1973,(R Z5417 u90 90),Z1973,Z1973⟩,⟨(R u117 Z2843 117),Z6534,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z603,(R Z3974 u78 78),Z603,Z603⟩,⟨(R u91 Z1389 91),(R (R Z4813 u78 78) u96 96),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2187 106),Z5723,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨(R u121 Z2977 121),Z6734,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3331,Z7085,(R u65 Z28 65)⟩,⟨(R u16 Z783 16),Z4242,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1594,(R Z4986 u96 96),Z1594,Z1594⟩,⟨(R u16 Z2472 16),Z6094,(R u16 Z2472 16),(R u16 Z2472 16)⟩⟩,⟨⟨(R u65 Z208 65),Z3547,Z7576,(R u65 Z208 65)⟩,⟨(R u53 Z1027 53),(R Z4486 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1851 68),(R Z5222 u96 96),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u53 Z2725 53),Z6374,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z421 65),Z3778,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1180,Z4726,Z1180,Z1180⟩,⟨Z2013,(R Z5570 u112 112),Z2013,Z2013⟩,⟨(R u120 Z2902 120),Z6562,(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),(R (R Z4020 u78 78) u109 109),(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨(R (R Z1446 u90 90) u96 96),(R (R Z4833 u78 78) u96 96),(R (R Z1446 u90 90) u96 96),(R (R Z1446 u90 90) u96 96)⟩,⟨(R Z2240 u111 111),(R Z5797 u112 112),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6796,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨Z88,Z3382,Z7137,Z88⟩,⟨Z887,(R Z4290 u90 90),Z887,Z887⟩,⟨Z1659,(R (R Z5029 u109 109) u112 112),Z1659,Z1659⟩,⟨Z2585,Z6150,Z2585,Z2585⟩⟩,⟨⟨(R Z275 u78 78),Z3594,(R Z7672 u64 64),(R Z275 u78 78)⟩,⟨Z1090,(R Z4592 u109 109),Z1090,Z1090⟩,⟨(R u117 Z1903 117),Z5302,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),Z6430,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),Z3835,(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,⟨(R u57 Z1245 57),(R Z4750 u78 78),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u120 Z2059 120),(R (R (R Z5625 u96 96) u109 109) u112 112),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z2921 57),Z6614,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨Z669,Z4050,Z669,Z669⟩,⟨Z1496,(R Z4858 u78 78),Z1496,Z1496⟩,⟨(R u47 Z2299 47),(R Z5837 u109 109),(R u47 Z2299 47),(R u47 Z2299 47)⟩,⟨Z3093,Z6844,Z3093,Z3093⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3428,(R Z7237 u64 64),(R u4 Z151 4)⟩,⟨(R Z942 u27 27),(R Z4396 u112 112),(R Z942 u27 27),(R Z942 u27 27)⟩,⟨(R u106 Z1755 106),(R (R Z5075 u90 90) u96 96),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2659,Z6212,Z2659,Z2659⟩⟩,⟨⟨Z327,Z3639,(R Z7753 u64 64),Z327⟩,⟨Z1118,(R Z4648 u109 109),Z1118,Z1118⟩,⟨Z1949,(R Z5372 u90 90),Z1949,Z1949⟩,⟨(R u117 Z2784 117),(R Z6490 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z554 4),Z3877,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1368 91),(R (R Z4777 u78 78) u112 112),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2167 106),(R Z5656 u112 112),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u121 Z2940 121),(R Z6670 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u47 Z718 47),Z4110,(R u47 Z718 47),(R u47 Z718 47)⟩,⟨Z1512,(R Z4891 u78 78),Z1512,Z1512⟩,⟨Z2372,Z5958,Z2372,Z2372⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6907,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z3261 u111 111),(R Z7033 u64 64),(R u1 Z14 1)⟩,⟨(R u16 Z768 16),Z4198,(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1561,(R Z4950 u90 90),Z1561,Z1561⟩,⟨(R u47 Z2418 47),Z6038,(R u47 Z2418 47),(R u47 Z2418 47)⟩⟩,⟨⟨(R u68 Z171 68),Z3503,Z7501,(R u68 Z171 68)⟩,⟨(R u68 Z999 68),(R Z4450 u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1818,(R Z5171 u109 109),Z1818,Z1818⟩,⟨(R u120 Z2698 120),Z6278,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z372 68),Z3732,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1160,Z4686,Z1160,Z1160⟩,⟨Z1977,(R Z5516 u96 96),Z1977,Z1977⟩,⟨(R u117 Z2847 117),Z6541,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z615,(R Z3984 u78 78),Z615,Z615⟩,⟨(R u91 Z1393 91),(R (R Z4819 u78 78) u112 112),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u47 Z2196 47),(R Z5731 u109 109),(R u47 Z2196 47),(R u47 Z2196 47)⟩,⟨(R u57 Z3000 57),Z6739,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3351,Z7108,(R u65 Z32 65)⟩,⟨(R u1 Z823 1),Z4250,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u91 Z1598 91),(R Z4995 u112 112),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6106,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3566,(R Z7596 u64 64),(R u65 Z218 65)⟩,⟨(R u117 Z1056 117),Z4506,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1859 68),(R Z5245 u96 96),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u53 Z2735 53),Z6394,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z428 65),Z3789,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1203,Z4732,Z1203,Z1203⟩,⟨(R Z2025 u111 111),Z5576,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u120 Z2906 120),(R Z6568 u64 64),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩,⟨⟨(R u16 Z656 16),(R Z4026 u78 78),(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1469,(R (R Z4841 u78 78) u109 109),Z1469,Z1469⟩,⟨(R Z2264 u42 42),Z5806,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨Z3052,Z6819,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3388,(R Z7151 u64 64),(R u4 (R u1 Z92 1) 4)⟩,⟨Z903,(R Z4302 u90 90),Z903,Z903⟩,⟨(R u65 Z1692 65),(R Z5036 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2607,(R Z6166 u64 64),Z2607,Z2607⟩⟩,⟨⟨(R Z280 u78 78),Z3601,(R Z7687 u64 64),(R Z280 u78 78)⟩,⟨Z1098,Z4600,Z1098,Z1098⟩,⟨(R Z1919 u109 109),(R (R Z5327 u90 90) u96 96),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2752 117),(R Z6448 u64 64),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R Z517 u27 27),Z3854,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z4756 u78 78),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u120 Z2072 120),(R (R Z5633 u96 96) u112 112),(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z2928 57),Z6630,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z705,(R Z4072 u96 96),Z705,Z705⟩,⟨Z1500,(R Z4874 u78 78),Z1500,Z1500⟩,⟨Z2320,(R Z5844 u112 112),Z2320,Z2320⟩,⟨Z3098,Z6854,Z3098,Z3098⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3445,(R Z7256 u64 64),(R u4 Z155 4)⟩,⟨(R u91 Z954 91),Z4404,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1782,(R Z5102 u96 96),Z1782,Z1782⟩,⟨Z2663,(R Z6230 u64 64),Z2663,Z2663⟩⟩,⟨⟨Z332,Z3645,(R Z7765 u64 64),Z332⟩,⟨Z1123,(R Z4652 u112 112),Z1123,Z1123⟩,⟨Z1955,(R (R (R Z5390 u90 90) u109 109) u112 112),Z1955,Z1955⟩,⟨(R u117 Z2788 117),Z6494,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u4 Z561 4),Z3881,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1373 91),(R Z4783 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2174 106),(R Z5685 u109 109),(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u121 Z2944 121),(R Z6686 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u47 Z723 47),(R Z4126 u90 90),(R u47 Z723 47),(R u47 Z723 47)⟩,⟨Z1516,(R Z4896 u78 78),Z1516,Z1516⟩,⟨(R u47 Z2402 47),Z5978,(R u47 Z2402 47),(R u47 Z2402 47)⟩,⟨(R Z3181 u64 64),Z6922,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u120 Z3295 120),(R Z7052 u64 64),(R u65 Z20 65)⟩,⟨(R u16 Z773 16),Z4210,(R u16 Z773 16),(R u16 Z773 16)⟩,⟨Z1568,Z4970,Z1568,Z1568⟩,⟨(R u47 Z2426 47),Z6058,(R u47 Z2426 47),(R u47 Z2426 47)⟩⟩,⟨⟨Z175,Z3527,Z7510,Z175⟩,⟨(R u68 Z1008 68),(R Z4459 u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),(R Z5177 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u120 Z2705 120),Z6350,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u1 Z389 1),Z3739,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1167,Z4691,Z1167,Z1167⟩,⟨(R u47 Z1985 47),Z5541,(R u47 Z1985 47),(R u47 Z1985 47)⟩,⟨(R u120 Z2892 120),Z6546,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z622,(R Z3994 u78 78),Z622,Z622⟩,⟨Z1409,(R Z4824 u78 78),Z1409,Z1409⟩,⟨Z2224,Z5742,Z2224,Z2224⟩,⟨(R u57 Z3011 57),Z6753,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3357,Z7119,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z845 65),(R (R Z4262 u90 90) u96 96),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1611,(R Z5005 u112 112),Z1611,Z1611⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6126,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z248,Z3582,(R Z7642 u64 64),Z248⟩,⟨(R u117 Z1064 117),(R Z4524 u109 109),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1864 68),(R Z5278 u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2739 117),Z6406,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z440,Z3800,Z440,Z440⟩,⟨(R Z1208 u56 56),(R (R Z4738 u78 78) u96 96),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R Z2029 u111 111),(R Z5597 u96 96),(R Z2029 u111 111),(R Z2029 u111 111)⟩,⟨(R u120 Z2910 120),Z6586,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨Z661,(R Z4031 u78 78),Z661,Z661⟩,⟨Z1473,(R Z4846 u78 78),Z1473,Z1473⟩,⟨(R u106 Z2270 106),(R (R Z5820 u109 109) u112 112),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R Z3075 u64 64),(R Z6828 u64 64),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3415,Z7178,(R u68 (R u65 Z118 65) 68)⟩,⟨(R Z915 u90 90),(R Z4310 u90 90),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1712,(R Z5041 u112 112),Z1712,Z1712⟩,⟨Z2611,Z6182,Z2611,Z2611⟩⟩,⟨⟨Z303,Z3614,Z7710,Z303⟩,⟨Z1104,Z4612,Z1104,Z1104⟩,⟨Z1931,(R Z5339 u90 90),Z1931,Z1931⟩,⟨(R u53 Z2760 53),Z6462,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u91 Z531 91),Z3861,(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1299,(R Z4762 u78 78),Z1299,Z1299⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5638 u96 96),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 Z2932 121),Z6646,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u47 (R u16 Z709 16) 47),(R Z4090 u109 109),(R u47 (R u16 Z709 16) 47),(R u47 (R u16 Z709 16) 47)⟩,⟨Z1504,(R (R Z4881 u78 78) u109 109),Z1504,Z1504⟩,⟨Z2352,(R Z5851 u112 112),Z2352,Z2352⟩,⟨Z3102,(R Z6877 u64 64),Z3102,Z3102⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3470,Z7310,(R u68 Z159 68)⟩,⟨Z970,Z4418,Z970,Z970⟩,⟨Z1790,Z5114,Z1790,Z1790⟩,⟨Z2669,Z6246,Z2669,Z2669⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),Z3675,(R Z7796 u64 64),(R u16 (R u4 Z339 4) 16)⟩,⟨Z1127,(R Z4662 u112 112),Z1127,Z1127⟩,⟨Z1963,(R (R Z5400 u90 90) u112 112),Z1963,Z1963⟩,⟨(R u53 Z2819 53),Z6510,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z574 68),Z3885,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1377 91),(R (R Z4788 u78 78) u90 90),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2178 106),(R Z5691 u112 112),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2948 57),(R Z6700 u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z745,(R Z4140 u96 96),Z745,Z745⟩,⟨Z1520,(R Z4903 u78 78),Z1520,Z1520⟩,⟨(R u47 Z2406 47),Z5990,(R u47 Z2406 47),(R u47 Z2406 47)⟩,⟨Z3197,(R Z6970 u64 64),Z3197,Z3197⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3209,(R Z6991 u64 64),(R u1 Z7 1)⟩,⟨(R (R Z755 u80 80) u111 111),Z4166,(R (R Z755 u80 80) u111 111),(R (R Z755 u80 80) u111 111)⟩,⟨(R (R (R Z1549 u78 78) u90 90) u96 96),Z4928,(R (R (R Z1549 u78 78) u90 90) u96 96),(R (R (R Z1549 u78 78) u90 90) u96 96)⟩,⟨(R u47 Z2411 47),Z6010,(R u47 Z2411 47),(R u47 Z2411 47)⟩⟩,⟨⟨(R u68 Z164 68),Z3489,Z7358,(R u68 Z164 68)⟩,⟨(R u4 Z982 4),(R (R Z4438 u96 96) u109 109),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1805,(R Z5131 u112 112),Z1805,Z1805⟩,⟨Z2681,Z6258,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z347 4),Z3692,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1143,(R Z4670 u112 112),Z1143,Z1143⟩,⟨Z1970,(R Z5407 u90 90),Z1970,Z1970⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6530 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u68 Z592 68),(R Z3947 u112 112),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1386 91),(R (R Z4796 u78 78) u90 90),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2184 106),Z5706,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨(R u121 Z2973 121),Z6725,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3321,(R Z7067 u64 64),(R u65 Z25 65)⟩,⟨(R u16 Z780 16),Z4230,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u91 Z1591 91),(R (R Z4983 u96 96) u109 109),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u47 (R u16 Z2463 16) 47),Z6078,(R u47 (R u16 Z2463 16) 47),(R u47 (R u16 Z2463 16) 47)⟩⟩,⟨⟨(R u65 Z202 65),Z3538,(R Z7545 u64 64),(R u65 Z202 65)⟩,⟨(R u68 Z1016 68),(R Z4467 u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1837 4),Z5192,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2716,Z6364,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z402 1),Z3763,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1177,Z4706,Z1177,Z1177⟩,⟨Z2007,(R Z5566 u112 112),Z2007,Z2007⟩,⟨(R u120 Z2897 120),Z6554,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4002 u78 78),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨Z1420,(R (R (R Z4830 u78 78) u96 96) u109 109),Z1420,Z1420⟩,⟨(R Z2237 u111 111),(R Z5794 u109 109),(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6778 u64 64),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3376,Z7128,(R u68 (R u65 Z63 65) 68)⟩,⟨Z879,(R (R Z4282 u90 90) u109 109),Z879,Z879⟩,⟨(R u16 Z1620 16),(R Z5022 u112 112),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2581,Z6142,Z2581,Z2581⟩⟩,⟨⟨Z258,Z3589,Z7662,Z258⟩,⟨Z1076,Z4550,Z1076,Z1076⟩,⟨(R u53 Z1881 53),(R Z5296 u112 112),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2744 117),Z6418,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z465 u42 42),Z3809,(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R u120 Z1224 120),(R Z4746 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2054 u56 56),(R (R Z5617 u96 96) u109 109),(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2918 57),Z6606,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u16 Z666 16),(R Z4046 u78 78),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨Z1481,(R (R Z4852 u78 78) u112 112),Z1481,Z1481⟩,⟨(R u106 Z2282 106),(R Z5827 u109 109),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3088,Z6837,Z3088,Z3088⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3424,(R Z7226 u64 64),(R u4 Z147 4)⟩,⟨(R Z938 u27 27),Z4378,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R u106 Z1743 106),Z5055,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2635,Z6202,Z2635,Z2635⟩⟩,⟨⟨Z316,Z3633,Z7739,Z316⟩,⟨Z1114,(R Z4630 u109 109),Z1114,Z1114⟩,⟨Z1942,(R (R Z5356 u90 90) u112 112),Z1942,Z1942⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6480,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨Z546,Z3874,Z546,Z546⟩,⟨Z1311,(R Z4770 u78 78),Z1311,Z1311⟩,⟨(R u106 Z2163 106),(R Z5646 u96 96),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u121 Z2937 121),Z6658,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u47 (R u16 Z714 16) 47),(R Z4096 u112 112),(R u47 (R u16 Z714 16) 47),(R u47 (R u16 Z714 16) 47)⟩,⟨Z1509,(R (R Z4887 u78 78) u112 112),Z1509,Z1509⟩,⟨Z2363,Z5867,Z2363,Z2363⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6897,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3258 u111 111),(R Z7015 u64 64),(R u1 Z11 1)⟩,⟨(R u16 Z762 16),Z4186,(R u16 Z762 16),(R u16 Z762 16)⟩,⟨Z1555,(R (R Z4939 u90 90) u96 96),Z1555,Z1555⟩,⟨(R u47 Z2415 47),(R Z6028 u64 64),(R u47 Z2415 47),(R u47 Z2415 47)⟩⟩,⟨⟨(R u68 Z168 68),Z3498,(R Z7394 u64 64),(R u68 Z168 68)⟩,⟨(R u4 Z989 4),(R (R Z4444 u96 96) u112 112),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1815,(R Z5158 u112 112),Z1815,Z1815⟩,⟨(R Z2692 u56 56),Z6272,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z361 68),Z3726,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1154,Z4676,Z1154,Z1154⟩,⟨Z1974,(R (R Z5513 u96 96) u109 109),Z1974,Z1974⟩,⟨(R u117 Z2844 117),Z6536,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z607,(R Z3976 u78 78),Z607,Z607⟩,⟨(R u91 Z1390 91),(R Z4815 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2188 106),Z5724,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6736,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3337,Z7086,(R u65 Z29 65)⟩,⟨(R u16 Z784 16),Z4243,(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1595,(R Z4988 u96 96),Z1595,Z1595⟩,⟨Z2507,(R Z6098 u64 64),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z212 65),Z3548,(R Z7577 u64 64),(R u65 Z212 65)⟩,⟨(R u53 Z1032 53),(R Z4487 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1853 68),(R Z5228 u112 112),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2726 53),Z6378,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z422 65),Z3780,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1181,Z4727,Z1181,Z1181⟩,⟨Z2016,(R Z5571 u112 112),Z2016,Z2016⟩,⟨(R u120 Z2903 120),Z6564,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨(R u16 Z653 16),(R (R Z4022 u78 78) u112 112),(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1447,(R (R Z4835 u78 78) u96 96),Z1447,Z1447⟩,⟨(R Z2241 u111 111),(R Z5799 u112 112),(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u121 Z3039 121),Z6797,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3384,Z7141,(R u4 (R u1 Z89 1) 4)⟩,⟨Z888,(R Z4291 u90 90),Z888,Z888⟩,⟨(R u1 Z1663 1),(R Z5030 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2599,Z6154,Z2599,Z2599⟩⟩,⟨⟨(R Z276 u78 78),Z3595,(R Z7677 u64 64),(R Z276 u78 78)⟩,⟨Z1093,(R Z4594 u112 112),Z1093,Z1093⟩,⟨(R u117 Z1907 117),Z5306,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2749 117),Z6434,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z493,Z3837,Z493,Z493⟩,⟨(R u57 Z1253 57),(R (R Z4752 u78 78) u90 90),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u120 Z2062 120),(R (R Z5629 u96 96) u109 109),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u57 Z2922 57),Z6622,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z670,Z4054,Z670,Z670⟩,⟨Z1497,(R (R Z4868 u78 78) u109 109),Z1497,Z1497⟩,⟨Z2302,(R Z5838 u112 112),Z2302,Z2302⟩,⟨Z3095,(R Z6847 u64 64),Z3095,Z3095⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3430,Z7239,(R u4 Z152 4)⟩,⟨(R Z943 u27 27),Z4398,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1761,(R (R Z5081 u90 90) u112 112),Z1761,Z1761⟩,⟨Z2660,Z6214,Z2660,Z2660⟩⟩,⟨⟨Z328,Z3641,(R Z7758 u64 64),Z328⟩,⟨Z1119,(R Z4649 u112 112),Z1119,Z1119⟩,⟨Z1951,(R (R Z5382 u90 90) u109 109),Z1951,Z1951⟩,⟨(R u117 Z2785 117),(R Z6491 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z555 4),Z3878,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1369 91),(R Z4778 u78 78),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2169 106),(R Z5673 u112 112),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u121 Z2941 121),(R Z6672 u64 64),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u47 Z720 47),Z4118,(R u47 Z720 47),(R u47 Z720 47)⟩,⟨Z1513,(R Z4892 u78 78),Z1513,Z1513⟩,⟨(R Z2374 u42 42),Z5962,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨Z3158,Z6908,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z3263 u111 111),(R Z7036 u64 64),(R u1 Z15 1)⟩,⟨(R u16 Z770 16),(R Z4202 u96 96),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1562,(R Z4951 u90 90),Z1562,Z1562⟩,⟨(R u47 Z2419 47),Z6046,(R u47 Z2419 47),(R u47 Z2419 47)⟩⟩,⟨⟨(R u68 Z172 68),Z3505,Z7502,(R u68 Z172 68)⟩,⟨(R u68 Z1002 68),(R Z4452 u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1822 4),(R Z5172 u112 112),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u120 Z2699 120),Z6280,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z373 68),Z3733,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1161,Z4688,Z1161,Z1161⟩,⟨(R u47 Z1979 47),(R Z5519 u96 96),(R u47 Z1979 47),(R u47 Z1979 47)⟩,⟨(R u117 Z2848 117),Z6542,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z619,(R (R Z3986 u78 78) u90 90),Z619,Z619⟩,⟨Z1394,(R Z4820 u78 78),Z1394,Z1394⟩,⟨Z2198,(R Z5735 u112 112),Z2198,Z2198⟩,⟨(R u57 Z3001 57),Z6740,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3352,Z7109,(R u65 Z33 65)⟩,⟨(R u1 Z825 1),Z4252,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1599,Z5001,Z1599,Z1599⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6114,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3568,(R Z7611 u64 64),(R u65 Z219 65)⟩,⟨(R u117 Z1058 117),Z4510,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1860 68),(R Z5246 u96 96),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u53 Z2736 53),(R Z6398 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z430 65),Z3794,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1205 u56 56),(R Z4734 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2026,Z5585,Z2026,Z2026⟩,⟨(R u120 Z2907 120),Z6570,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z657,(R Z4027 u78 78),Z657,Z657⟩,⟨Z1470,(R (R Z4842 u78 78) u112 112),Z1470,Z1470⟩,⟨(R Z2266 u42 42),Z5815,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3072,Z6820,Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3390,(R Z7162 u64 64),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z911 u90 90),(R Z4303 u90 90),(R Z911 u90 90),(R Z911 u90 90)⟩,⟨(R u65 Z1698 65),(R Z5037 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2608,(R Z6168 u64 64),Z2608,Z2608⟩⟩,⟨⟨Z281,Z3602,(R Z7696 u64 64),Z281⟩,⟨Z1100,Z4602,Z1100,Z1100⟩,⟨Z1924,(R (R Z5333 u90 90) u112 112),Z1924,Z1924⟩,⟨Z2753,Z6450,Z2753,Z2753⟩⟩,⟨⟨(R Z518 u27 27),Z3858,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z4757 u78 78),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2078 u112 112),(R (R Z5635 u96 96) u112 112),(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u57 Z2929 57),Z6632,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u16 Z706 16),Z4078,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1501,(R Z4875 u78 78),Z1501,Z1501⟩,⟨Z2348,(R Z5845 u112 112),Z2348,Z2348⟩,⟨Z3099,(R Z6855 u64 64),Z3099,Z3099⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3446,Z7261,(R u4 Z156 4)⟩,⟨(R u91 Z958 91),Z4410,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1787,(R Z5108 u112 112),Z1787,Z1787⟩,⟨Z2665,(R Z6232 u64 64),Z2665,Z2665⟩⟩,⟨⟨Z333,Z3647,(R Z7768 u64 64),Z333⟩,⟨Z1124,(R Z4653 u112 112),Z1124,Z1124⟩,⟨Z1957,(R (R Z5396 u90 90) u109 109),Z1957,Z1957⟩,⟨(R u117 Z2789 117),Z6498,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z3882,(R u16 (R u4 Z563 4) 16),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1374 91),(R (R Z4785 u78 78) u90 90),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2175 106),(R Z5687 u112 112),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R u121 Z2945 121),(R Z6688 u64 64),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u47 Z725 47),(R Z4127 u90 90),(R u47 Z725 47),(R u47 Z725 47)⟩,⟨Z1517,(R Z4897 u78 78),Z1517,Z1517⟩,⟨(R u47 Z2403 47),Z5982,(R u47 Z2403 47),(R u47 Z2403 47)⟩,⟨(R Z3182 u64 64),Z6948,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u120 Z3301 120),Z7056,(R u65 Z21 65)⟩,⟨(R u16 Z774 16),Z4218,(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1569,(R Z4972 u112 112),Z1569,Z1569⟩,⟨(R u47 Z2456 47),Z6061,(R u47 Z2456 47),(R u47 Z2456 47)⟩⟩,⟨⟨(R u1 Z176 1),Z3530,(R Z7511 u64 64),(R u1 Z176 1)⟩,⟨(R u68 Z1010 68),(R Z4462 u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1831 4),Z5181,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2706,Z6354,Z2706,Z2706⟩⟩,⟨⟨(R u1 Z392 1),Z3741,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1169,Z4692,Z1169,Z1169⟩,⟨(R u47 Z1986 47),(R Z5551 u109 109),(R u47 Z1986 47),(R u47 Z1986 47)⟩,⟨(R u120 Z2893 120),Z6548,(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z623,(R Z3996 u78 78),Z623,Z623⟩,⟨Z1413,(R Z4825 u78 78),Z1413,Z1413⟩,⟨Z2225,Z5751,Z2225,Z2225⟩,⟨(R u57 Z3013 57),Z6767,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3359,Z7120,(R u4 (R u1 Z37 1) 4)⟩,⟨Z859,(R (R Z4264 u90 90) u96 96),Z859,Z859⟩,⟨(R u16 Z1612 16),Z5007,(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6129,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z249,Z3583,Z7644,Z249⟩,⟨(R u117 Z1065 117),(R Z4526 u112 112),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1871,(R (R Z5285 u109 109) u112 112),Z1871,Z1871⟩,⟨(R u117 Z2740 117),Z6409,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z446,Z3801,Z446,Z446⟩,⟨(R u120 Z1212 120),(R Z4740 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2030,(R Z5599 u96 96),Z2030,Z2030⟩,⟨(R u120 Z2911 120),Z6594,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨Z662,(R Z4032 u78 78),Z662,Z662⟩,⟨Z1475,(R Z4847 u78 78),Z1475,Z1475⟩,⟨(R u106 Z2271 106),(R (R Z5821 u109 109) u112 112),(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R Z3078 u64 64),Z6831,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3417,Z7179,(R u4 Z143 4)⟩,⟨(R Z916 u90 90),(R Z4312 u90 90),(R Z916 u90 90),(R Z916 u90 90)⟩,⟨Z1724,Z5042,Z1724,Z1724⟩,⟨Z2613,Z6186,Z2613,Z2613⟩⟩,⟨⟨Z304,Z3615,(R Z7729 u64 64),Z304⟩,⟨Z1105,Z4616,Z1105,Z1105⟩,⟨Z1933,(R (R (R Z5345 u90 90) u96 96) u112 112),Z1933,Z1933⟩,⟨(R u53 Z2761 53),Z6466,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z532,Z3862,Z532,Z532⟩,⟨Z1300,(R Z4763 u78 78),Z1300,Z1300⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5640 u96 96),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z2933 121),(R Z6650 u64 64),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4092 u109 109),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1505,(R (R Z4882 u78 78) u109 109),Z1505,Z1505⟩,⟨Z2356,(R Z5852 u112 112),Z2356,Z2356⟩,⟨Z3105,(R Z6880 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3471,(R Z7319 u64 64),(R u68 Z160 68)⟩,⟨(R u4 Z973 4),Z4420,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1791,(R (R Z5120 u96 96) u112 112),Z1791,Z1791⟩,⟨Z2670,Z6250,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z340 4),Z3677,(R Z7802 u64 64),(R u4 Z340 4)⟩,⟨Z1128,(R Z4664 u112 112),Z1128,Z1128⟩,⟨Z1964,(R (R Z5401 u90 90) u112 112),Z1964,Z1964⟩,⟨(R u53 Z2820 53),Z6514,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3886,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1378 91),(R (R (R Z4791 u78 78) u90 90) u109 109),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u106 Z2180 106),(R Z5692 u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R u57 Z2950 57),(R Z6710 u64 64),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z748,Z4142,Z748,Z748⟩,⟨Z1526,(R Z4914 u112 112),Z1526,Z1526⟩,⟨(R u47 Z2407 47),Z5994,(R u47 Z2407 47),(R u47 Z2407 47)⟩,⟨Z3200,Z6976,Z3200,Z3200⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3211,(R Z7000 u64 64),(R u1 Z8 1)⟩,⟨(R (R Z756 u80 80) u111 111),Z4170,(R (R Z756 u80 80) u111 111),(R (R Z756 u80 80) u111 111)⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z4930 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u47 Z2412 47),Z6014,(R u47 Z2412 47),(R u47 Z2412 47)⟩⟩,⟨⟨(R u68 Z165 68),Z3493,(R Z7361 u64 64),(R u68 Z165 68)⟩,⟨(R u4 Z984 4),(R (R Z4440 u96 96) u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1808,Z5137,Z1808,Z1808⟩,⟨(R Z2689 u56 56),Z6262,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),Z3694,(R u16 (R u4 Z351 4) 16),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1146,(R Z4671 u112 112),Z1146,Z1146⟩,⟨Z1971,(R Z5411 u90 90),Z1971,Z1971⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6532 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z599,Z3950,Z599,Z599⟩,⟨(R u91 Z1387 91),(R (R Z4797 u78 78) u90 90),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2185 106),(R Z5717 u109 109),(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R u121 Z2974 121),Z6727,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3323,Z7083,(R u65 Z26 65)⟩,⟨(R u16 Z781 16),Z4234,(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u91 Z1592 91),(R (R Z4984 u96 96) u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u16 Z2467 16),Z6082,(R u16 Z2467 16),(R u16 Z2467 16)⟩⟩,⟨⟨(R u65 Z206 65),Z3540,(R Z7556 u64 64),(R u65 Z206 65)⟩,⟨Z1018,(R Z4468 u96 96),Z1018,Z1018⟩,⟨(R u4 Z1838 4),(R (R Z5201 u90 90) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2721 53),Z6366,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u65 Z415 65),Z3775,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1178,Z4708,Z1178,Z1178⟩,⟨Z2009,(R Z5567 u112 112),Z2009,Z2009⟩,⟨(R u120 Z2900 120),Z6556,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4014 u78 78),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u91 Z1429 91),(R (R (R Z4831 u78 78) u96 96) u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2238 u111 111),(R Z5795 u109 109),(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u121 Z3036 121),Z6794,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3378,Z7133,(R u68 (R u65 Z64 65) 68)⟩,⟨Z882,(R (R Z4286 u90 90) u112 112),Z882,Z882⟩,⟨(R u16 Z1623 16),Z5027,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2582,Z6146,Z2582,Z2582⟩⟩,⟨⟨Z264,Z3591,Z7663,Z264⟩,⟨Z1087,Z4552,Z1087,Z1087⟩,⟨(R u53 Z1885 53),(R Z5297 u112 112),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2745 117),Z6422,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R Z466 u42 42),Z3823,(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R Z1229 u96 96),(R Z4748 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2055 u56 56),(R (R Z5618 u96 96) u112 112),(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2919 57),Z6608,(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u16 Z667 16),(R Z4047 u78 78),(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1487,(R Z4854 u78 78),Z1487,Z1487⟩,⟨(R u106 Z2284 106),(R Z5831 u109 109),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3089,(R Z6838 u64 64),Z3089,Z3089⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3425,Z7227,(R u4 Z148 4)⟩,⟨Z940,Z4386,Z940,Z940⟩,⟨Z1744,Z5072,Z1744,Z1744⟩,⟨Z2649,Z6206,Z2649,Z2649⟩⟩,⟨⟨Z321,Z3635,(R Z7740 u64 64),Z321⟩,⟨Z1116,(R Z4644 u109 109),Z1116,Z1116⟩,⟨Z1945,(R Z5362 u90 90),Z1945,Z1945⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6486,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z548 4),Z3875,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1313,(R (R Z4771 u78 78) u96 96),Z1313,Z1313⟩,⟨(R u106 Z2164 106),(R Z5651 u96 96),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u121 Z2938 121),Z6660,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u47 (R u16 Z715 16) 47),Z4098,(R u47 (R u16 Z715 16) 47),(R u47 (R u16 Z715 16) 47)⟩,⟨Z1510,(R (R Z4888 u78 78) u112 112),Z1510,Z1510⟩,⟨Z2364,Z5914,Z2364,Z2364⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6900 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3259,(R Z7021 u64 64),(R u1 Z12 1)⟩,⟨(R u16 Z765 16),Z4188,(R u16 Z765 16),(R u16 Z765 16)⟩,⟨Z1556,(R (R Z4945 u90 90) u112 112),Z1556,Z1556⟩,⟨(R u47 Z2416 47),Z6030,(R u47 Z2416 47),(R u47 Z2416 47)⟩⟩,⟨⟨(R u68 Z169 68),Z3500,(R Z7397 u64 64),(R u68 Z169 68)⟩,⟨(R u4 Z990 4),(R Z4446 u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1816,Z5164,Z1816,Z1816⟩,⟨(R u120 Z2693 120),Z6274,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z366 68),Z3727,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1155,Z4682,Z1155,Z1155⟩,⟨Z1975,(R (R Z5514 u96 96) u112 112),Z1975,Z1975⟩,⟨(R u117 Z2845 117),Z6537,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z608,(R Z3978 u78 78),Z608,Z608⟩,⟨(R u91 Z1391 91),(R Z4817 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2189,(R (R Z5725 u109 109) u112 112),Z2189,Z2189⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6737,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3339,(R Z7094 u64 64),(R u65 Z30 65)⟩,⟨Z811,Z4246,Z811,Z811⟩,⟨(R u91 Z1596 91),(R Z4989 u96 96),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6100 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z213 65),Z3550,Z7586,(R u65 Z213 65)⟩,⟨(R u53 Z1038 53),Z4490,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1854 68),Z5233,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2729 53),Z6382,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z424 65),Z3784,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1182,Z4728,Z1182,Z1182⟩,⟨Z2022,Z5574,Z2022,Z2022⟩,⟨(R u120 Z2904 120),(R Z6565 u64 64),(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u16 Z654 16),(R (R Z4023 u78 78) u112 112),(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1450,(R (R Z4836 u78 78) u96 96),Z1450,Z1450⟩,⟨Z2242,(R Z5800 u112 112),Z2242,Z2242⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6805 u64 64),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3385,Z7143,(R u4 (R u1 Z90 1) 4)⟩,⟨Z890,(R Z4294 u90 90),Z890,Z890⟩,⟨(R u1 Z1677 1),(R Z5034 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2601,Z6156,Z2601,Z2601⟩⟩,⟨⟨Z277,Z3596,(R Z7681 u64 64),Z277⟩,⟨Z1095,(R Z4596 u112 112),Z1095,Z1095⟩,⟨(R u117 Z1909 117),Z5311,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2750 117),Z6442,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z514 u27 27),Z3839,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u57 Z1254 57),(R Z4754 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u120 Z2066 120),(R (R Z5631 u96 96) u109 109),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z2926 57),(R Z6626 u64 64),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z671,(R Z4058 u90 90),Z671,Z671⟩,⟨Z1498,(R (R Z4869 u78 78) u112 112),Z1498,Z1498⟩,⟨(R u47 Z2306 47),(R Z5840 u112 112),(R u47 Z2306 47),(R u47 Z2306 47)⟩,⟨Z3096,Z6848,Z3096,Z3096⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3441,(R Z7247 u64 64),(R u4 Z153 4)⟩,⟨(R u91 Z948 91),Z4400,(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1765,(R Z5086 u90 90),Z1765,Z1765⟩,⟨Z2661,Z6218,Z2661,Z2661⟩⟩,⟨⟨Z329,Z3642,Z7759,Z329⟩,⟨Z1120,(R Z4650 u112 112),Z1120,Z1120⟩,⟨Z1952,(R (R Z5383 u90 90) u112 112),Z1952,Z1952⟩,⟨(R u117 Z2786 117),(R Z6492 u64 64),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),Z3879,(R u16 (R u4 Z557 4) 16),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u91 Z1370 91),(R Z4781 u78 78),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2171 106),(R (R Z5680 u109 109) u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u121 Z2942 121),Z6674,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u47 Z721 47),Z4120,(R u47 Z721 47),(R u47 Z721 47)⟩,⟨Z1514,(R Z4893 u78 78),Z1514,Z1514⟩,⟨(R u106 Z2391 106),Z5966,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨(R Z3179 u64 64),Z6913,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3291,Z7042,(R u1 Z16 1)⟩,⟨(R u16 Z771 16),(R Z4204 u96 96),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨Z1563,(R Z4966 u96 96),Z1563,Z1563⟩,⟨(R u47 Z2420 47),Z6050,(R u47 Z2420 47),(R u47 Z2420 47)⟩⟩,⟨⟨(R u68 Z173 68),Z3506,Z7503,(R u68 Z173 68)⟩,⟨(R u68 Z1004 68),(R Z4457 u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1825 4),(R Z5175 u112 112),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u120 Z2703 120),Z6286,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z379 68),Z3737,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1163,Z4689,Z1163,Z1163⟩,⟨(R u47 Z1982 47),(R Z5520 u96 96),(R u47 Z1982 47),(R u47 Z1982 47)⟩,⟨(R u120 Z2890 120),Z6544,(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z620,(R (R Z3987 u78 78) u90 90),Z620,Z620⟩,⟨Z1405,(R Z4821 u78 78),Z1405,Z1405⟩,⟨(R u47 Z2207 47),(R Z5736 u112 112),(R u47 Z2207 47),(R u47 Z2207 47)⟩,⟨(R u57 Z3002 57),Z6744,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3353,Z7114,(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z4258 u90 90),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1603 u96 96),Z5003,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6118,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z225,Z3570,Z7639,Z225⟩,⟨(R u117 Z1059 117),Z4520,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1862 68),Z5257,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2737 117),(R Z6400 u64 64),(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z431 65),Z3795,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1206 u56 56),(R (R Z4735 u78 78) u90 90),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R Z2027 u111 111),Z5586,(R Z2027 u111 111),(R Z2027 u111 111)⟩,⟨(R u120 Z2908 120),Z6578,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩,⟨⟨Z658,(R Z4028 u78 78),Z658,Z658⟩,⟨Z1471,(R Z4843 u78 78),Z1471,Z1471⟩,⟨Z2267,Z5816,Z2267,Z2267⟩,⟨(R Z3073 u64 64),Z6821,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3412,(R Z7169 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨Z913,(R Z4306 u90 90),Z913,Z913⟩,⟨(R u65 Z1700 65),(R Z5039 u112 112),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2609,Z6170,Z2609,Z2609⟩⟩,⟨⟨Z301,Z3611,Z7701,Z301⟩,⟨Z1101,Z4604,Z1101,Z1101⟩,⟨Z1925,(R Z5334 u90 90),Z1925,Z1925⟩,⟨(R u53 Z2758 53),Z6453,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z519 u27 27),Z3859,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u121 Z1279 121),(R (R Z4760 u78 78) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2083,(R (R Z5636 u96 96) u112 112),Z2083,Z2083⟩,⟨(R u121 Z2930 121),Z6634,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u16 Z707 16),Z4080,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1502,(R (R (R Z4876 u78 78) u109 109) u112 112),Z1502,Z1502⟩,⟨Z2350,(R Z5846 u112 112),Z2350,Z2350⟩,⟨Z3100,(R Z6862 u64 64),Z3100,Z3100⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3458,(R Z7264 u64 64),(R u4 Z157 4)⟩,⟨(R u91 Z961 91),Z4414,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1788,Z5109,Z1788,Z1788⟩,⟨Z2666,Z6238,Z2666,Z2666⟩⟩,⟨⟨Z334,Z3649,(R Z7775 u64 64),Z334⟩,⟨Z1125,(R Z4654 u112 112),Z1125,Z1125⟩,⟨Z1959,(R (R Z5397 u90 90) u112 112),Z1959,Z1959⟩,⟨(R u53 Z2817 53),Z6502,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z3883,(R u16 (R u4 Z564 4) 16),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u91 Z1375 91),(R (R (R Z4786 u78 78) u90 90) u96 96),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2176 106),(R Z5688 u112 112),(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2946,Z6694,Z2946,Z2946⟩⟩,⟨⟨Z742,Z4134,Z742,Z742⟩,⟨Z1518,(R Z4901 u78 78),Z1518,Z1518⟩,⟨(R u47 Z2404 47),Z5986,(R u47 Z2404 47),(R u47 Z2404 47)⟩,⟨Z3183,Z6949,Z3183,Z3183⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z3313 u96 96) u112 112),Z7057,(R u65 Z22 65)⟩,⟨(R u16 Z777 16),Z4220,(R u16 Z777 16),(R u16 Z777 16)⟩,⟨Z1573,(R Z4979 u96 96),Z1573,Z1573⟩,⟨(R u47 (R u16 Z2458 16) 47),Z6062,(R u47 (R u16 Z2458 16) 47),(R u47 (R u16 Z2458 16) 47)⟩⟩,⟨⟨(R u1 Z180 1),Z3531,Z7520,(R u1 Z180 1)⟩,⟨(R u68 Z1012 68),(R Z4464 u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1833 4),Z5182,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2707,Z6358,Z2707,Z2707⟩⟩,⟨⟨(R u1 Z396 1),Z3749,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1174,Z4698,Z1174,Z1174⟩,⟨(R u47 Z1995 47),(R Z5552 u112 112),(R u47 Z1995 47),(R u47 Z1995 47)⟩,⟨(R u120 Z2894 120),Z6549,(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z637,(R (R Z3998 u78 78) u96 96),Z637,Z637⟩,⟨(R Z1415 u27 27),(R (R Z4826 u78 78) u96 96),(R Z1415 u27 27),(R Z1415 u27 27)⟩,⟨Z2230,Z5752,Z2230,Z2230⟩,⟨(R u121 Z3026 121),Z6768,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3372,Z7124,(R u4 (R u1 Z38 1) 4)⟩,⟨Z864,(R Z4266 u90 90),Z864,Z864⟩,⟨(R u16 Z1614 16),Z5010,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2560,Z6130,Z2560,Z2560⟩⟩,⟨⟨Z250,Z3585,(R Z7651 u64 64),Z250⟩,⟨(R u117 Z1067 117),(R Z4528 u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1874 53),(R Z5292 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2741 117),Z6410,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z461,Z3803,Z461,Z461⟩,⟨(R u120 Z1215 120),(R Z4742 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2032,(R (R Z5600 u96 96) u109 109),Z2032,Z2032⟩,⟨(R u57 Z2914 57),(R Z6598 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u16 Z663 16),(R Z4038 u78 78),(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1476,(R Z4848 u78 78),Z1476,Z1476⟩,⟨(R u106 Z2272 106),(R (R Z5822 u109 109) u112 112),(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3083,Z6833,Z3083,Z3083⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3418,Z7184,(R u4 Z144 4)⟩,⟨Z917,(R Z4370 u96 96),Z917,Z917⟩,⟨(R Z1734 u42 42),Z5046,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2622,Z6190,Z2622,Z2622⟩⟩,⟨⟨Z306,Z3619,Z7733,Z306⟩,⟨Z1107,Z4618,Z1107,Z1107⟩,⟨Z1935,(R (R Z5346 u90 90) u96 96),Z1935,Z1935⟩,⟨(R u53 Z2762 53),Z6470,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u91 Z535 91),Z3866,(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1302,(R Z4766 u78 78),Z1302,Z1302⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5641 u96 96),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 Z2934 121),(R Z6652 u64 64),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u16 Z711 16),(R Z4093 u112 112),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1506,(R (R Z4883 u78 78) u112 112),Z1506,Z1506⟩,⟨Z2357,Z5856,Z2357,Z2357⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6883 u64 64),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3472,Z7334,(R u68 Z161 68)⟩,⟨(R u4 Z976 4),(R Z4422 u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1796,(R Z5121 u96 96),Z1796,Z1796⟩,⟨Z2674,Z6253,Z2674,Z2674⟩⟩,⟨⟨(R u4 Z341 4),Z3686,(R Z7836 u64 64),(R u4 Z341 4)⟩,⟨Z1129,(R Z4666 u112 112),Z1129,Z1129⟩,⟨Z1965,(R (R Z5402 u90 90) u112 112),Z1965,Z1965⟩,⟨(R u53 Z2821 53),Z6518,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3907,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1379 91),(R (R (R Z4792 u78 78) u90 90) u112 112),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2181 106),Z5697,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R u57 Z2951 57),(R Z6712 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z752 u80 80),Z4154,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1535,Z4920,Z1535,Z1535⟩,⟨(R u47 Z2408 47),Z5998,(R u47 Z2408 47),(R u47 Z2408 47)⟩,⟨Z3205,(R Z6981 u64 64),Z3205,Z3205⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u47 Z3231 47),Z7005,(R u1 Z9 1)⟩,⟨(R Z757 u111 111),Z4178,(R Z757 u111 111),(R Z757 u111 111)⟩,⟨(R (R (R Z1552 u78 78) u90 90) u96 96),Z4932,(R (R (R Z1552 u78 78) u90 90) u96 96),(R (R (R Z1552 u78 78) u90 90) u96 96)⟩,⟨(R u47 Z2413 47),Z6022,(R u47 Z2413 47),(R u47 Z2413 47)⟩⟩,⟨⟨(R u68 Z166 68),Z3495,(R Z7369 u64 64),(R u68 Z166 68)⟩,⟨(R u4 Z986 4),(R (R Z4442 u96 96) u112 112),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1813,Z5147,Z1813,Z1813⟩,⟨Z2690,Z6266,Z2690,Z2690⟩⟩,⟨⟨(R u16 (R u4 Z352 4) 16),Z3696,(R u16 (R u4 Z352 4) 16),(R u16 (R u4 Z352 4) 16)⟩,⟨Z1151,(R Z4672 u112 112),Z1151,Z1151⟩,⟨Z1972,(R Z5416 u90 90),Z1972,Z1972⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6533,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z602,Z3954,Z602,Z602⟩,⟨(R u91 Z1388 91),(R (R Z4798 u78 78) u90 90),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2186 106),(R Z5718 u112 112),(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6732,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3327,Z7084,(R u65 Z27 65)⟩,⟨(R u16 Z782 16),Z4236,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1593,(R Z4985 u96 96),Z1593,Z1593⟩,⟨(R u16 Z2469 16),Z6086,(R u16 Z2469 16),(R u16 Z2469 16)⟩⟩,⟨⟨(R u65 Z207 65),Z3546,Z7567,(R u65 Z207 65)⟩,⟨Z1023,(R Z4482 u109 109),Z1023,Z1023⟩,⟨(R u68 Z1848 68),(R Z5207 u90 90),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2724 53),Z6370,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z418 65),Z3776,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1179,Z4722,Z1179,Z1179⟩,⟨Z2010,(R Z5569 u112 112),Z2010,Z2010⟩,⟨(R u120 Z2901 120),Z6561,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),(R (R Z4018 u78 78) u109 109),(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u91 Z1430 91),(R (R Z4832 u78 78) u96 96),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2239,(R Z5796 u112 112),Z2239,Z2239⟩,⟨(R u121 Z3037 121),Z6795,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3380,(R Z7136 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z885,(R (R Z4288 u90 90) u112 112),Z885,Z885⟩,⟨(R Z1628 u64 64),Z5028,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2584,Z6148,Z2584,Z2584⟩⟩,⟨⟨Z270,Z3593,(R Z7666 u64 64),Z270⟩,⟨Z1088,(R Z4590 u109 109),Z1088,Z1088⟩,⟨(R u117 Z1900 117),Z5298,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),Z6426,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u106 Z470 106),Z3830,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1242 57),(R Z4749 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2056 u56 56),(R Z5624 u96 96),(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z2920 57),Z6610,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u16 Z668 16),(R Z4048 u78 78),(R u16 Z668 16),(R u16 Z668 16)⟩,⟨Z1495,(R Z4857 u78 78),Z1495,Z1495⟩,⟨(R Z2293 u112 112),(R Z5835 u109 109),(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3092,Z6839,Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3427,Z7229,(R u4 Z150 4)⟩,⟨(R Z941 u27 27),(R Z4394 u112 112),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z1749 106),(R Z5074 u90 90),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2658,Z6210,Z2658,Z2658⟩⟩,⟨⟨Z322,Z3637,(R Z7747 u64 64),Z322⟩,⟨Z1117,(R Z4646 u109 109),Z1117,Z1117⟩,⟨Z1948,(R Z5368 u90 90),Z1948,Z1948⟩,⟨(R u120 (R u117 Z2783 117) 120),(R Z6489 u64 64),(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z3876,(R u16 (R u4 Z551 4) 16),(R u16 (R u4 Z551 4) 16)⟩,⟨Z1314,(R (R Z4776 u78 78) u109 109),Z1314,Z1314⟩,⟨(R u106 Z2166 106),(R Z5652 u96 96),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u121 Z2939 121),Z6666,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z716,Z4102,Z716,Z716⟩,⟨Z1511,(R Z4889 u78 78),Z1511,Z1511⟩,⟨Z2368,Z5954,Z2368,Z2368⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6901,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z3260 u111 111),(R Z7030 u64 64),(R u1 Z13 1)⟩,⟨(R u16 Z766 16),(R Z4190 u90 90),(R u16 Z766 16),(R u16 Z766 16)⟩,⟨Z1557,(R Z4946 u90 90),Z1557,Z1557⟩,⟨(R u47 Z2417 47),Z6034,(R u47 Z2417 47),(R u47 Z2417 47)⟩⟩,⟨⟨(R u68 Z170 68),Z3501,(R Z7500 u64 64),(R u68 Z170 68)⟩,⟨Z992,(R Z4448 u96 96),Z992,Z992⟩,⟨Z1817,(R (R Z5165 u109 109) u112 112),Z1817,Z1817⟩,⟨(R u120 Z2697 120),Z6276,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z367 68),Z3729,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1158,Z4683,Z1158,Z1158⟩,⟨Z1976,(R Z5515 u96 96),Z1976,Z1976⟩,⟨(R u117 Z2846 117),Z6538,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z609,(R Z3982 u78 78),Z609,Z609⟩,⟨(R u91 Z1392 91),(R (R Z4818 u78 78) u109 109),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u47 Z2194 47),(R Z5730 u109 109),(R u47 Z2194 47),(R u47 Z2194 47)⟩,⟨Z2999,Z6738,Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3341,Z7107,(R u65 Z31 65)⟩,⟨(R u1 Z814 1),Z4248,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u91 Z1597 91),(R Z4990 u96 96),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6102,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3563,(R Z7587 u64 64),(R u65 Z214 65)⟩,⟨(R u117 Z1053 117),Z4494,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1857 68),(R (R Z5240 u96 96) u112 112),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u53 Z2732 53),Z6386,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z427 65),Z3787,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1184,Z4730,Z1184,Z1184⟩,⟨(R Z2024 u111 111),Z5575,(R Z2024 u111 111),(R Z2024 u111 111)⟩,⟨(R u120 Z2905 120),(R Z6566 u64 64),(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩,⟨⟨(R u16 Z655 16),(R (R Z4024 u78 78) u112 112),(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1461,(R (R Z4837 u78 78) u96 96),Z1461,Z1461⟩,⟨Z2248,(R Z5801 u112 112),Z2248,Z2248⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6818,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3386,(R Z7144 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨Z891,(R Z4296 u90 90),Z891,Z891⟩,⟨(R u65 Z1689 65),(R Z5035 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2602,Z6162,Z2602,Z2602⟩⟩,⟨⟨(R Z279 u78 78),Z3599,(R Z7684 u64 64),(R Z279 u78 78)⟩,⟨Z1097,Z4598,Z1097,Z1097⟩,⟨(R u117 Z1913 117),Z5312,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2751 117),(R Z6446 u64 64),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z515,Z3841,Z515,Z515⟩,⟨(R u121 (R u91 Z1274 91) 121),(R (R Z4755 u78 78) u96 96),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u120 Z2068 120),(R (R Z5632 u96 96) u112 112),(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u57 Z2927 57),(R Z6628 u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z677,(R Z4070 u96 96),Z677,Z677⟩,⟨Z1499,(R Z4873 u78 78),Z1499,Z1499⟩,⟨Z2313,(R Z5842 u112 112),Z2313,Z2313⟩,⟨Z3097,Z6852,Z3097,Z3097⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3443,Z7248,(R u4 Z154 4)⟩,⟨(R u91 Z952 91),Z4402,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1773,(R Z5087 u90 90),Z1773,Z1773⟩,⟨Z2662,Z6226,Z2662,Z2662⟩⟩,⟨⟨Z330,Z3644,(R Z7762 u64 64),Z330⟩,⟨Z1122,(R Z4651 u112 112),Z1122,Z1122⟩,⟨Z1954,(R Z5389 u90 90),Z1954,Z1954⟩,⟨(R u117 Z2787 117),Z6493,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u4 Z560 4),Z3880,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1372 91),(R Z4782 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2173 106),(R Z5684 u109 109),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u121 Z2943 121),Z6682,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z722,Z4122,Z722,Z722⟩,⟨Z1515,(R Z4895 u78 78),Z1515,Z1515⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z5974,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨(R Z3180 u64 64),(R Z6916 u64 64),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u120 Z3292 120),Z7044,(R u1 Z18 1)⟩,⟨(R u16 Z772 16),Z4206,(R u16 Z772 16),(R u16 Z772 16)⟩,⟨Z1567,Z4968,Z1567,Z1567⟩,⟨(R u47 Z2421 47),Z6054,(R u47 Z2421 47),(R u47 Z2421 47)⟩⟩,⟨⟨(R u68 Z174 68),Z3514,Z7504,(R u68 Z174 68)⟩,⟨(R u68 Z1006 68),(R Z4458 u96 96),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),(R Z5176 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u120 Z2704 120),(R Z6290 u64 64),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨Z387,Z3738,Z387,Z387⟩,⟨Z1165,Z4690,Z1165,Z1165⟩,⟨Z1984,Z5531,Z1984,Z1984⟩,⟨(R u120 Z2891 120),Z6545,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z621,(R (R Z3988 u78 78) u90 90),Z621,Z621⟩,⟨Z1407,(R Z4823 u78 78),Z1407,Z1407⟩,⟨Z2219,(R Z5737 u112 112),Z2219,Z2219⟩,⟨(R u57 Z3010 57),(R Z6747 u64 64),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨Z35,Z3355,(R Z7117 u64 64),Z35⟩,⟨(R u65 Z843 65),(R Z4260 u90 90),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u16 Z1609 16),(R Z5004 u109 109),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6122,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z228,Z3581,Z7641,Z228⟩,⟨(R u117 Z1062 117),(R Z4522 u109 109),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1863 68),Z5259,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2738 117),Z6402,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z436,Z3799,Z436,Z436⟩,⟨(R Z1207 u56 56),(R Z4737 u78 78),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R Z2028 u111 111),(R (R Z5591 u96 96) u112 112),(R Z2028 u111 111),(R Z2028 u111 111)⟩,⟨(R u120 Z2909 120),Z6582,(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩,⟨⟨Z659,(R Z4030 u78 78),Z659,Z659⟩,⟨Z1472,(R Z4844 u78 78),Z1472,Z1472⟩,⟨(R Z2268 u42 42),(R (R Z5817 u109 109) u112 112),(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R Z3074 u64 64),Z6825,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3413,(R Z7172 u64 64),(R u68 (R u65 Z117 65) 68)⟩,⟨(R Z914 u90 90),(R Z4308 u90 90),(R Z914 u90 90),(R Z914 u90 90)⟩,⟨Z1706,(R Z5040 u112 112),Z1706,Z1706⟩,⟨Z2610,Z6178,Z2610,Z2610⟩⟩,⟨⟨Z302,Z3613,(R Z7704 u64 64),Z302⟩,⟨Z1102,Z4610,Z1102,Z1102⟩,⟨Z1929,(R Z5338 u90 90),Z1929,Z1929⟩,⟨(R u53 Z2759 53),Z6454,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u91 Z525 91),Z3860,(R u91 Z525 91),(R u91 Z525 91)⟩,⟨(R u121 Z1280 121),(R (R Z4761 u78 78) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u57 Z2095 57),(R (R Z5637 u96 96) u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2931 121),Z6638,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u16 Z708 16),Z4088,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1503,(R (R Z4880 u78 78) u109 109),Z1503,Z1503⟩,⟨Z2351,(R Z5850 u112 112),Z2351,Z2351⟩,⟨Z3101,(R Z6873 u64 64),Z3101,Z3101⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3469,(R Z7271 u64 64),(R u4 Z158 4)⟩,⟨Z966,Z4416,Z966,Z966⟩,⟨Z1789,Z5113,Z1789,Z1789⟩,⟨Z2668,Z6242,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z335 4),Z3651,(R Z7793 u64 64),(R u4 Z335 4)⟩,⟨Z1126,(R Z4655 u112 112),Z1126,Z1126⟩,⟨Z1961,(R (R Z5398 u90 90) u112 112),Z1961,Z1961⟩,⟨(R u53 Z2818 53),Z6506,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u4 Z566 4),Z3884,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1376 91),(R (R Z4787 u78 78) u90 90),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨(R u106 Z2177 106),(R Z5690 u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R u57 Z2947 57),(R Z6698 u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z743,(R Z4138 u96 96),Z743,Z743⟩,⟨Z1519,(R Z4902 u78 78),Z1519,Z1519⟩,⟨(R u47 Z2405 47),Z5989,(R u47 Z2405 47),(R u47 Z2405 47)⟩,⟨Z3196,(R Z6958 u64 64),Z3196,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,Z7058,(R u65 Z23 65)⟩,⟨(R u16 Z778 16),(R Z4222 u109 109),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1574 u27 27),(R Z4980 u96 96),(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R u47 Z2459 47),Z6070,(R u47 Z2459 47),(R u47 Z2459 47)⟩⟩,⟨⟨(R u1 Z186 1),Z3533,(R Z7530 u64 64),(R u1 Z186 1)⟩,⟨(R u68 Z1013 68),(R Z4465 u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1834 4),Z5186,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u120 Z2709 120),Z6361,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u1 Z398 1),Z3750,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1175,Z4702,Z1175,Z1175⟩,⟨Z2000,(R (R Z5559 u109 109) u112 112),Z2000,Z2000⟩,⟨(R u120 Z2895 120),Z6550,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z639,(R (R Z3999 u78 78) u96 96),Z639,Z639⟩,⟨(R Z1418 u27 27),(R (R Z4827 u78 78) u96 96),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2235,(R (R Z5789 u109 109) u112 112),Z2235,Z2235⟩,⟨(R u121 Z3027 121),Z6769,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3373,Z7126,(R u4 (R u1 Z39 1) 4)⟩,⟨Z873,(R Z4270 u90 90),Z873,Z873⟩,⟨Z1617,Z5011,Z1617,Z1617⟩,⟨Z2573,Z6134,Z2573,Z2573⟩⟩,⟨⟨Z251,Z3586,Z7656,Z251⟩,⟨(R u117 Z1069 117),Z4542,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1877 53),(R Z5293 u112 112),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2742 117),Z6412,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z462 u42 42),Z3806,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u120 Z1218 120),(R (R Z4743 u78 78) u109 109),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R Z2051 u56 56),(R (R Z5601 u96 96) u112 112),(R Z2051 u56 56),(R Z2051 u56 56)⟩,⟨(R u57 Z2916 57),(R Z6600 u64 64),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u16 Z664 16),(R Z4039 u78 78),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1478,(R Z4850 u78 78),Z1478,Z1478⟩,⟨Z2276,(R Z5823 u109 109),Z2276,Z2276⟩,⟨Z3084,Z6834,Z3084,Z3084⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3420,(R Z7187 u64 64),(R u4 Z145 4)⟩,⟨Z924,(R Z4372 u96 96),Z924,Z924⟩,⟨Z1735,Z5049,Z1735,Z1735⟩,⟨Z2623,Z6193,Z2623,Z2623⟩⟩,⟨⟨Z310,Z3620,Z7736,Z310⟩,⟨Z1110,Z4620,Z1110,Z1110⟩,⟨Z1937,(R (R Z5350 u90 90) u96 96),Z1937,Z1937⟩,⟨(R u53 Z2763 53),Z6474,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u91 Z538 91),Z3868,(R u91 Z538 91),(R u91 Z538 91)⟩,⟨Z1305,(R Z4767 u78 78),Z1305,Z1305⟩,⟨(R u121 Z2123 121),(R Z5642 u96 96),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2935 121),Z6654,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u47 (R u16 Z712 16) 47),(R Z4094 u112 112),(R u47 (R u16 Z712 16) 47),(R u47 (R u16 Z712 16) 47)⟩,⟨Z1507,(R (R Z4884 u78 78) u112 112),Z1507,Z1507⟩,⟨Z2358,Z5861,Z2358,Z2358⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6884,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3475,Z7339,(R u68 Z162 68)⟩,⟨(R u4 Z978 4),(R Z4426 u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1802,(R Z5125 u96 96),Z1802,Z1802⟩,⟨Z2675,Z6254,Z2675,Z2675⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),Z3689,(R Z7839 u64 64),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1134,(R Z4668 u112 112),Z1134,Z1134⟩,⟨Z1966,(R Z5405 u90 90),Z1966,Z1966⟩,⟨(R u53 Z2822 53),Z6520,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z586 68),(R Z3911 u90 90),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1381 91),(R (R Z4793 u78 78) u90 90),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2182 106),Z5701,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2953 57),Z6713,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R Z753 u80 80) u111 111),(R Z4158 u109 109),(R (R Z753 u80 80) u111 111),(R (R Z753 u80 80) u111 111)⟩,⟨(R (R (R Z1547 u78 78) u90 90) u96 96),(R Z4924 u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96),(R (R (R Z1547 u78 78) u90 90) u96 96)⟩,⟨(R u47 Z2409 47),Z6002,(R u47 Z2409 47),(R u47 Z2409 47)⟩,⟨Z3206,Z6984,Z3206,Z3206⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38959 ok38959)
