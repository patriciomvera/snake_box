import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s18183 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080966172666970166) (lf 155653) (lf 155653)) (node (lf 131953274978448) (lf 8191201127926667378710) (lf 131953274978448) (lf 131953274978448)) (lf 1958091) (lf 3473789)) (node (node (lf 81605370723237347941498886) (lf 9371972912422530613306) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 139650796044446) (lf 8560118003799113007142) (lf 139650796044446) (lf 139650796044446)) (lf 974947) (lf 102263641784378)) (node (node (lf 12550627467) (lf 9298240003512342544486) (lf 12550627467) (lf 12550627467)) (node (lf 52232238784527) (lf 999907975236354118) (lf 52232238784527) (lf 52232238784527)) (lf 17249050865) (lf 1135032459483644004)) (node (node (lf 3825541157) (lf 7674737325460087685134) (lf 3825541157) (lf 3825541157)) (lf 14966988961) (lf 3408193) (lf 10603937878))) (node (node (node (lf 319495) (lf 125351037157430) (lf 319495) (lf 319495)) (node (lf 1515577) (lf 6789194537325686030362) (lf 1515577) (lf 1515577)) (lf 16175177933) (lf 95668115922990)) (node (node (lf 3288604689) (lf 1080976068271882316) (lf 3288604689) (lf 3288604689)) (node (lf 1876169) (lf 855780692398161968) (lf 1876169) (lf 1876169)) (lf 7986667575) (lf 112159246467148)) (node (node (lf 122606352326807) (lf 1044912086343385100) (lf 122606352326807) (lf 122606352326807)) (lf 1712209) (lf 3162383) (lf 1144050653854679160)) (node (node (lf 385067) (lf 792716001010696212) (lf 385067) (lf 385067)) (lf 15638241445) (lf 3227993) (lf 1135039058096914544))) (node (node (node (lf 1187975) (lf 1144046255204073526) (lf 1187975) (lf 1187975)) (node (lf 103916399583387) (lf 7010555469509138186272) (lf 103916399583387) (lf 103916399583387)) (lf 17114734831) (lf 138549069406332)) (node (node (lf 1812127763) (lf 9298239990318203011150) (lf 1812127763) (lf 1812127763)) (node (lf 7047159881) (lf 8560289146082511536176) (lf 7047159881) (lf 7047159881)) (lf 2072701) (lf 1035941173053407310)) (node (node (lf 8191210140627843072142) (lf 675618010907705358) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 52232775720983) (lf 3244315) (lf 112160789856310)) (node (node (lf 11068532859376584917004) (lf 891809487940616212) (lf 11068532859376584917004) (lf 11068532859376584917004)) (lf 66527500755045) (lf 3539301) (lf 8412553062806469427246))) (node (node (node (lf 1812062219) (lf 8855364999165921312826) (lf 1812062219) (lf 1812062219)) (node (lf 4228341815) (lf 87967104958496) (lf 4228341815) (lf 4228341815)) (lf 141303419363537) (lf 112155286749189)) (node (node (lf 3825410071) (lf 1117018059967332442) (lf 3825410071) (lf 3825410071)) (node (lf 59929625501773) (lf 140750105575484) (lf 59929625501773) (lf 59929625501773)) (lf 141304358887647) (lf 125351037190149)) (node (node (lf 125355601207458) (lf 6789122473134578204686) (lf 125355601207458) (lf 125355601207458)) (lf 12765696389844702937114) (lf 3506477) (lf 1144016570537721914)) (node (node (lf 7010555477762724118670) (lf 999913472794427412) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 9150666052579047833768) (lf 3359091) (lf 1116988373153300526)))) (node (node (node (node (lf 548875) (lf 112155958018102) (lf 548875) (lf 548875)) (node (lf 12685090981) (lf 7674737329858134196246) (lf 12685090981) (lf 12685090981)) (lf 1941613) (lf 3383707)) (node (node (lf 6420178585566483398790) (lf 9371981919621785370682) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 4228358177) (lf 1153025969352065062) (lf 4228358177) (lf 4228358177)) (lf 8389599349) (lf 1080966172666970117)) (node (node (lf 12684845197) (lf 9298276037806919712880) (lf 12684845197) (lf 12684845197)) (node (lf 122609573945547) (lf 8560289158177139441734) (lf 122609573945547) (lf 122609573945547)) (lf 3514795) (lf 1080990363466727526)) (node (node (lf 7046897705) (lf 8560181040999756775438) (lf 7046897705) (lf 7046897705)) (lf 14899871904) (lf 3260743) (lf 139648580960342))) (node (node (node (lf 1368199) (lf 138546787303478) (lf 1368199) (lf 1368199)) (node (lf 8120639529) (lf 792718202986954778) (lf 8120639529) (lf 8120639529)) (lf 1957999) (lf 112160790339660)) (node (node (lf 10805715087) (lf 9150666036628746534988) (lf 10805715087) (lf 10805715087)) (node (lf 56630687948871) (lf 8191246178216592326704) (lf 56630687948871) (lf 56630687948871)) (lf 13872496543863466164280) (lf 1080976068271767557)) (node (node (lf 87421577519247) (lf 720652912099065868) (lf 87421577519247) (lf 87421577519247)) (lf 12396716465226540187664) (lf 3178773) (lf 837765198806204462)) (node (node (lf 3959808043) (lf 792718200033984532) (lf 3959808043) (lf 3959808043)) (lf 57731273252903) (lf 3391835) (lf 1144052854421438588))) (node (node (node (lf 1253521) (lf 7600977394952135344186) (lf 1253521) (lf 1253521)) (node (lf 855787295844155546) (lf 792721501521838112) (lf 855787295844155546) (lf 855787295844155546)) (lf 16040911055) (lf 918829990555516974)) (node (node (lf 151734215417860) (lf 136347495645270) (lf 151734215417860) (lf 151734215417860)) (node (lf 1712329) (lf 1153025970560024632) (lf 1712329) (lf 1712329)) (lf 14020088513050138345532) (lf 1135020364855738446)) (node (node (lf 1319065) (lf 78071231315982) (lf 1319065) (lf 1319065)) (lf 12618104422856315822102) (lf 3244321) (lf 125354929586230)) (node (node (lf 1433647) (lf 999895880608120852) (lf 1433647) (lf 1433647)) (lf 66528037642341) (lf 3457383) (lf 9297996778346138517550))) (node (node (node (lf 13624254603) (lf 1035930175722405946) (lf 13624254603) (lf 13624254603)) (node (lf 8523341879) (lf 792723700545093668) (lf 8523341879) (lf 8523341879)) (lf 141303419314353) (lf 6040240133)) (node (node (lf 3825475609) (lf 1135039055815114842) (lf 3825475609) (lf 3825475609)) (node (lf 12249124504285601153036) (lf 8560181067388035842110) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 140754603065534) (lf 136347495645189)) (node (node (lf 88859811084653856798556166) (lf 7674593210272011567118) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1826911) (lf 3408183) (lf 1026932875830526028)) (node (node (lf 8781505959233624260750) (lf 127550328897556) (lf 8781505959233624260750) (lf 8781505959233624260750)) (lf 1007725) (lf 3252619) (lf 9150611976940543574062)))) (node (node (node (node (lf 1335435) (lf 1135019264605519926) (lf 1335435) (lf 1335435)) (node (lf 1540260) (lf 8191291199919214952470) (lf 1540260) (lf 1540260)) (lf 925805) (lf 3506559)) (node (node (lf 1187857) (lf 9298276008120105762874) (lf 1187857) (lf 1187857)) (node (lf 4094042145) (lf 1153049059096592422) (lf 4094042145) (lf 4094042145)) (lf 8121147495) (lf 1135009369000722439)) (node (node (lf 103364831690892) (lf 999895880944042032) (lf 103364831690892) (lf 103364831690892)) (node (lf 122609439694991) (lf 999913472794525776) (lf 122609439694991) (lf 122609439694991)) (lf 3211529) (lf 1135033558995271782)) (node (node (lf 15637749927) (lf 1153035863346249742) (lf 15637749927) (lf 15637749927)) (lf 827491) (lf 3457359) (lf 138549069316186))) (node (node (node (lf 598023) (lf 138546787336246) (lf 598023) (lf 598023)) (node (lf 136351858360472) (lf 8560181047596826542106) (lf 136351858360472) (lf 136351858360472)) (lf 7584210991) (lf 10603937797)) (node (node (lf 11879456909) (lf 1117005965339312206) (lf 11879456909) (lf 11879456909)) (node (lf 126457260597382) (lf 936845485690978352) (lf 126457260597382) (lf 126457260597382)) (lf 141303956185273) (lf 1135019264605519877)) (node (node (lf 122606218076303) (lf 792710506137124876) (lf 122606218076303) (lf 122606218076303)) (lf 16174948559) (lf 3326229) (lf 95668115554350)) (node (node (lf 12550758539) (lf 936836688792256532) (lf 12550758539) (lf 12550758539)) (lf 128108608413863) (lf 3195229) (lf 1026916379263418414))) (node (node (node (lf 1646745) (lf 8486421110491804434490) (lf 1646745) (lf 1646745)) (node (lf 8389107771) (lf 7305739403486046912544) (lf 8389107771) (lf 8389107771)) (lf 16040714415) (lf 1026916381612605486)) (node (node (lf 10256777027746147745798) (lf 1117019159478976598) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 5302231115) (lf 1153025970828460092) (lf 5302231115) (lf 5302231115)) (lf 140754468831420) (lf 126452897726550)) (node (node (lf 11208532131) (lf 6493929531958414721038) (lf 11208532131) (lf 11208532131)) (lf 1549287205854838808) (lf 3227941) (lf 139648580960310)) (node (node (lf 91277957943850287122169894) (lf 103359999082516) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 136905372803303) (lf 3457387) (lf 9298086850338686091310))) (node (node (node (lf 13624369291) (lf 1035930175722438714) (lf 13624369291) (lf 13624369291)) (node (lf 69823216705583) (lf 1153035864822644772) (lf 69823216705583) (lf 69823216705583)) (lf 9445818464107210014896) (lf 126452897726518)) (node (node (lf 12416393367) (lf 1144052852273938522) (lf 12416393367) (lf 12416393367)) (node (lf 14027432077) (lf 999903577189875774) (lf 14027432077) (lf 14027432077)) (lf 141304359002361) (lf 139647037456474)) (node (node (lf 8486285992611741450374) (lf 792711605648752654) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 69825364418639) (lf 3359035) (lf 1144026466142371916)) (node (node (lf 7583703087) (lf 8191102048734865047574) (lf 7583703087) (lf 7583703087)) (lf 909387) (lf 3449251) (lf 9298239972726016966702)))) (node (node (node (node (lf 303109) (lf 1026933971449659446) (lf 303109) (lf 303109)) (node (lf 93696104730989123407855654) (lf 8560289131788860375062) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (lf 1024109) (lf 112159246352389)) (node (node (lf 5435957263) (lf 1080976068271849548) (lf 5435957263) (lf 5435957263)) (node (lf 1441185969646010400) (lf 8560118009296671146032) (lf 1441185969646010400) (lf 1441185969646010400)) (lf 8523800663) (lf 927853682484691020)) (node (node (lf 88521357615247) (lf 792710503452540940) (lf 88521357615247) (lf 88521357615247)) (node (lf 8781587041621250719886) (lf 17180622936) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 3195149) (lf 1135039056553410672)) (node (node (lf 12416589993) (lf 8560289127390813863950) (lf 12416589993) (lf 12416589993)) (lf 107598678076773038304280612) (lf 3342673) (lf 1135032461027147876))) (node (node (node (lf 598033) (lf 1135032458745249846) (lf 598033) (lf 598033)) (node (lf 94905178124558541550665770) (lf 6493992592248802672672) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 8523735119) (lf 131951999639664)) (node (node (lf 14027202705) (lf 1117005965339344974) (lf 14027202705) (lf 14027202705)) (node (lf 5973286983) (lf 140749300236336) (lf 5973286983) (lf 5973286983)) (lf 1024123) (lf 113258758062158)) (node (node (lf 122608365592719) (lf 1153024868095590412) (lf 122608365592719) (lf 122608365592719)) (lf 16174948553) (lf 3277079) (lf 1116988375703683118)) (node (node (lf 4094042125) (lf 792723697592205332) (lf 4094042125) (lf 4094042125)) (lf 127558852591782) (lf 3375461) (lf 7527109347266800336942))) (node (node (node (lf 1006739467) (lf 9371864826031473524794) (lf 1006739467) (lf 1006739467)) (node (lf 16980091067) (lf 855771896305139744) (lf 16980091067) (lf 16980091067)) (lf 13577312605488510992432) (lf 1135002771930857477)) (node (node (lf 10604437638) (lf 1135043453861691478) (lf 10604437638) (lf 10604437638)) (node (lf 13758980235) (lf 1153030368875036732) (lf 13758980235) (lf 13758980235)) (lf 14093884496544902529086) (lf 138546787303429)) (node (node (lf 10773348921001831055364) (lf 1153003977508569102) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 12765696389844770185290) (lf 3375405) (lf 1035930179480633402)) (node (node (lf 105015240155303) (lf 108857557303316) (lf 105015240155303) (lf 105015240155303)) (lf 136905372803273) (lf 3441009) (lf 1116988373153267758))) (node (node (node (lf 13758505101) (lf 1144016568389943354) (lf 13758505101) (lf 13758505101)) (node (lf 140200551866527) (lf 7674638259462424887334) (lf 140200551866527) (lf 140200551866527)) (lf 9445818463007429755056) (lf 138547525812278)) (node (node (lf 1270046982567772170) (lf 9372026978707803340900) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 1695823) (lf 936857580318883910) (lf 1695823) (lf 1695823)) (lf 17249067257) (lf 1080989263955099748)) (node (node (lf 2751782949) (lf 7674674275065304383502) (lf 2751782949) (lf 2751782949)) (lf 17114587295) (lf 3506491) (lf 1080977170870698062)) (node (node (lf 97318457376912) (lf 1153018271696814102) (lf 97318457376912) (lf 97318457376912)) (lf 109412288176133264657432618) (lf 3375485) (lf 918836583665713206))))) (node (node (node (node (node (lf 286725) (lf 1116994970222805046) (lf 286725) (lf 286725)) (node (lf 3959873587) (lf 1153024868766679062) (lf 3959873587) (lf 3959873587)) (lf 1958059) (lf 3506557)) (node (node (lf 9961593105863866925062) (lf 8855473085556978401338) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 139650795946142) (lf 1153024869840420902) (lf 139650795946142) (lf 139650795946142)) (lf 974899) (lf 102260621656069)) (node (node (lf 102265185853578) (lf 9372026979807314968678) (lf 102265185853578) (lf 102265185853578)) (node (lf 52232104501263) (lf 1044943972181147718) (lf 52232104501263) (lf 52232104501263)) (lf 17249018097) (lf 1144039658134208517)) (node (node (lf 7046766629) (lf 891790797451083790) (lf 7046766629) (lf 7046766629)) (lf 17248805025) (lf 3473729) (lf 131951999451222))) (node (node (node (lf 581639) (lf 126450683002934) (lf 581639) (lf 581639)) (node (lf 3825655849) (lf 7010555466210603302938) (lf 3825655849) (lf 3825655849)) (lf 16980484325) (lf 10604306486)) (node (node (lf 5436088337) (lf 1117004865827717196) (lf 5436088337) (lf 5436088337)) (node (lf 1876173) (lf 1153025970023153712) (lf 1876173) (lf 1876173)) (lf 2039929) (lf 1026932871938015237)) (node (node (lf 105014166282383) (lf 6493929530858903093260) (lf 105014166282383) (lf 105014166282383)) (lf 62127843434573) (lf 3211535) (lf 1144052852273938437)) (node (node (lf 352291) (lf 846759197344448532) (lf 352291) (lf 352291)) (lf 15906676901) (lf 3277145) (lf 1144046257351671920))) (node (node (node (lf 1253511) (lf 1135043453861691446) (lf 1253511) (lf 1253511)) (node (lf 105015911211163) (lf 7305703374689027883040) (lf 105015911211163) (lf 105015911211163)) (lf 16175194319) (lf 139648581034110)) (node (node (lf 3422773267) (lf 9372026966613175435342) (lf 3422773267) (lf 3422773267)) (node (lf 1646791) (lf 1153043562209460272) (lf 1646791) (lf 1646791)) (lf 14020088513050675347548) (lf 1080977169327194190)) (node (node (lf 1318945) (lf 720654007852498958) (lf 1318945) (lf 1318945)) (lf 48934106488855) (lf 3277083) (lf 113260301500470)) (node (node (lf 11068532865974057385996) (lf 936845484885409812) (lf 11068532865974057385996) (lf 11068532865974057385996)) (lf 66528037642343) (lf 3359079) (lf 8486340039101441851438))) (node (node (node (lf 9597722763) (lf 9150512904345811009594) (lf 9597722763) (lf 9597722763)) (node (lf 4228341807) (lf 1044923081460219936) (lf 4228341807) (lf 4228341807)) (lf 132507191877809) (lf 112159246352438)) (node (node (lf 5972893719) (lf 1144039658134208602) (lf 5972893719) (lf 5972893719)) (node (lf 51132727140365) (lf 1153043563014766652) (lf 51132727140365) (lf 51132727140365)) (lf 141304358887615) (lf 126450683035653)) (node (node (lf 1368103) (lf 7674566188674247294990) (lf 1368103) (lf 1368103)) (lf 68725718605901) (lf 3522861) (lf 927853684028194892)) (node (node (lf 8781442908838841073806) (lf 1044949469739221012) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 9150666052578913616040) (lf 3391859) (lf 1135002771931217966)))) (node (node (node (node (lf 548883) (lf 112156226453558) (lf 548883) (lf 548883)) (node (lf 12617973924) (lf 8191246163922941165590) (lf 12617973924) (lf 12617973924)) (lf 7584194661) (lf 3408255)) (node (node (lf 7600770206283894702214) (lf 9150666026733141884986) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4228325409) (lf 1153030367398641702) (lf 4228325409) (lf 4228325409)) (lf 8121131109) (lf 1080966174210916410)) (node (node (lf 12684894349) (lf 9372063014101892137072) (lf 12684894349) (lf 12684894349)) (node (lf 122609573945543) (lf 1153043563685855302) (lf 122609573945543) (lf 122609573945543)) (lf 3547567) (lf 1117019159478976517)) (node (node (lf 11342766245) (lf 1153030365788028942) (lf 11342766245) (lf 11342766245)) (lf 17181687968) (lf 3342663) (lf 125354929586266))) (node (node (node (lf 1630343) (lf 125351037190198) (lf 1630343) (lf 1630343)) (node (lf 8120639513) (lf 8560081968405024210970) (lf 8120639513) (lf 8120639513)) (lf 7584211047) (lf 113260301500421)) (node (node (lf 11879456911) (lf 9372026965513663807564) (lf 11879456911) (lf 11879456911)) (node (lf 98530627489893313900199942) (lf 8560181059691454447664) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 13872496543863466033208) (lf 1080976069815566412)) (node (node (lf 105014032031895) (lf 1153011673955860492) (lf 105014032031895) (lf 105014032031895)) (lf 12396716465226405969936) (lf 3195157) (lf 918829992099020846)) (node (node (lf 11745452195) (lf 738678302235164692) (lf 11745452195) (lf 11745452195)) (lf 108203214782563847118798918) (lf 3473755) (lf 837765192095285294))) (node (node (node (lf 1384593) (lf 918836584336949306) (lf 1384593) (lf 1384593)) (node (lf 103366643761306) (lf 8191147090228696973344) (lf 103366643761306) (lf 103366643761306)) (lf 16040911023) (lf 927837189810274350)) (node (node (lf 1237015) (lf 138546787336278) (lf 1237015) (lf 1237015)) (node (lf 1908937) (lf 8560181064089500958776) (lf 1908937) (lf 1908937)) (lf 141304224653501) (lf 1144027564110495822)) (node (node (lf 1319057) (lf 999877188910219278) (lf 1319057) (lf 1319057)) (lf 12618104422856248573974) (lf 3277089) (lf 131951999451190)) (node (node (lf 26941189316623) (lf 1044931877552914452) (lf 26941189316623) (lf 26941189316623)) (lf 66528037642281) (lf 3539303) (lf 9371783754641110941742))) (node (node (node (lf 10403045515) (lf 1080966172667199546) (lf 10403045515) (lf 10403045515)) (node (lf 8523341871) (lf 1153018272636338212) (lf 8523341871) (lf 8523341871)) (lf 132506789224625) (lf 9060433974)) (node (node (lf 5972959257) (lf 1144046255204073562) (lf 5972959257) (lf 5972959257)) (node (lf 114912724082829) (lf 1153030369009254462) (lf 114912724082829) (lf 114912724082829)) (lf 140754602934462) (lf 136348502523994)) (node (node (lf 88859811120685952419553286) (lf 1153012773601722382) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 52232909938767) (lf 3424567) (lf 1080976071359070284)) (node (node (lf 1450033) (lf 6493947550754970746902) (lf 1450033) (lf 1450033)) (lf 893003) (lf 3375481) (lf 9298185929530488422446)))) (node (node (node (node (lf 10872766598) (lf 1144026463994478646) (lf 10872766598) (lf 10872766598)) (node (lf 34638441930775) (lf 1153035863883120662) (lf 34638441930775) (lf 34638441930775)) (lf 8389501029) (lf 3539327)) (node (node (lf 1140973581) (lf 9372062984415078187066) (lf 1140973581) (lf 1140973581)) (node (lf 3825606689) (lf 7305739412282139934768) (lf 3825606689) (lf 3825606689)) (lf 8121147479) (lf 1135009369739460666)) (node (node (lf 12617728140) (lf 140750776721478) (lf 12617728140) (lf 12617728140)) (node (lf 122609439662223) (lf 8560289163674697580624) (lf 122609439662223) (lf 122609439662223)) (lf 3227913) (lf 1144040757645852677)) (node (node (lf 11879653541) (lf 999877188910776334) (lf 11879653541) (lf 11879653541)) (lf 843875) (lf 3178833) (lf 139648580960346))) (node (node (node (lf 335877) (lf 139646433181750) (lf 335877) (lf 335877)) (node (lf 1531963) (lf 1153035864151556122) (lf 1531963) (lf 1531963)) (lf 8523735143) (lf 10604306522)) (node (node (lf 14026940557) (lf 1135020364117229646) (lf 14026940557) (lf 14026940557)) (node (lf 126457663250566) (lf 8191291214212866113584) (lf 126457663250566) (lf 126457663250566)) (lf 17181909224) (lf 1135019265344110668)) (node (node (lf 122608365592731) (lf 8191147079233580695564) (lf 122608365592731) (lf 122608365592731)) (lf 14027432137) (lf 3162391) (lf 1026916383156109358)) (node (node (lf 4093992997) (lf 87966836064276) (lf 4093992997) (lf 4093992997)) (lf 130857454854342) (lf 3342685) (lf 1080959575597170734))) (node (node (node (lf 1646761) (lf 8855355991966666555450) (lf 1646761) (lf 1646761)) (node (lf 8389107771) (lf 7674674284960909033504) (lf 8389107771) (lf 8389107771)) (lf 1974385) (lf 1035923580867362862)) (node (node (lf 84023517546404981246148614) (lf 1117024657037197398) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6107537483) (lf 891816086218522684) (lf 6107537483) (lf 6107537483)) (lf 16980476092) (lf 131948912230405)) (node (node (lf 11476967587) (lf 7305586271203111387150) (lf 11476967587) (lf 11476967587)) (lf 12691900403601495359512) (lf 3260709) (lf 918836589168787514)) (node (node (lf 91277957943850287122169870) (lf 140750105313300) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (lf 136905372803301) (lf 3285391) (lf 9371873826633658515502))) (node (node (node (lf 1155085) (lf 1080966172667232314) (lf 1155085) (lf 1155085)) (node (lf 69823216672815) (lf 1153049058962374692) (lf 69823216672815) (lf 69823216672815)) (lf 8892402629997261095088) (lf 131950455947318)) (node (node (lf 12416458905) (lf 9298194966416557129828) (lf 12416458905) (lf 12416458905)) (node (lf 130306155323533) (lf 140750239793214) (lf 130306155323533) (lf 130306155323533)) (lf 141304359002353) (lf 1035953265466703877)) (node (node (lf 1035920284480454790) (lf 792711605917188110) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1576329145188302926) (lf 3391803) (lf 113260301566030)) (node (node (lf 401449) (lf 7674638250666331865110) (lf 401449) (lf 401449)) (lf 909355) (lf 3473785) (lf 9372026949020989390894)))) (node (node (node (node (lf 1105927) (lf 1080977167783411766) (lf 1105927) (lf 1105927)) (node (lf 93696104730989123407855638) (lf 6493974574551758274586) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 893005) (lf 9060433925)) (node (node (lf 2214731789) (lf 1117004865827684428) (lf 2214731789) (lf 2214731789)) (node (lf 1441185969645944864) (lf 1153022671488221232) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 8523800631) (lf 112155958018053)) (node (node (lf 105014166282395) (lf 936825693675880460) (lf 105014166282395) (lf 105014166282395)) (node (lf 8781650092566125297806) (lf 140752387293276) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 3244301) (lf 1144046255808168048)) (node (node (lf 15637815465) (lf 1153043559927758862) (lf 15637815465) (lf 15637815465)) (lf 13134568226422340206628) (lf 3424599) (lf 1080990365010231398))) (node (node (node (lf 335897) (lf 1144039658134208566) (lf 335897) (lf 335897)) (node (lf 94905178124558541550665754) (lf 8560027928508030550048) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8523735087) (lf 136350046150776)) (node (node (lf 7674638256168252850316) (lf 1135020364117262414) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 7047028807) (lf 999895880608481328) (lf 7047028807) (lf 7047028807)) (lf 1040507) (lf 113258758094926)) (node (node (lf 7010483411371519295630) (lf 855760901188861964) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 16174948497) (lf 3326231) (lf 1135002774213197870)) (node (node (lf 4093943821) (lf 792724797103849492) (lf 4093943821) (lf 4093943821)) (lf 130857387475110) (lf 3391845) (lf 7600896323561772761134))) (node (node (node (lf 1812045835) (lf 927843783591706682) (lf 1812045835) (lf 1812045835)) (node (lf 16980091067) (lf 8560181050895361425440) (lf 16980091067) (lf 16980091067)) (lf 13577312605488510795824) (lf 1135002772669693998)) (node (node (lf 1253401) (lf 1144050653250650198) (lf 1253401) (lf 1253401)) (node (lf 113263389532298) (lf 1153035866433257532) (lf 113263389532298) (lf 113263389532298)) (lf 14093884496544902398014) (lf 138547525812310)) (node (node (lf 11342749859) (lf 6493947546356924235790) (lf 11342749859) (lf 11342749859)) (lf 12765696389844770185242) (lf 3391789) (lf 1080966175754420282)) (node (node (lf 105015240155279) (lf 999907975236206612) (lf 105015240155279) (lf 105015240155279)) (lf 136905372803241) (lf 3457393) (lf 1135002771931185198))) (node (node (node (lf 112159850864778) (lf 8486529196882861523002) (lf 112159850864778) (lf 112159850864778)) (node (lf 140200551768223) (lf 792724800056721446) (lf 140200551768223) (lf 140200551768223)) (lf 974965) (lf 139647037456438)) (node (node (lf 1270064574753816586) (lf 9298276031209849946212) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 44535523139599) (lf 8191291226307494019142) (lf 44535523139599) (lf 44535523139599)) (lf 17249067249) (lf 1117018059967332357)) (node (node (lf 3288670247) (lf 1153022669206519822) (lf 3288670247) (lf 3288670247)) (lf 140202699514015) (lf 3522875) (lf 1117005967889727566)) (node (node (lf 131953275027624) (lf 828744800714293270) (lf 131953275027624) (lf 131953275027624)) (lf 1958125) (lf 3391869) (lf 927843783054671926))))) (node (node (node (node (node (lf 548869) (lf 1135009369000722486) (lf 548869) (lf 548869)) (node (lf 3691405347) (lf 855766398747000854) (lf 3691405347) (lf 3691405347)) (lf 1663147) (lf 3539325)) (node (node (lf 113810124972175) (lf 9150620990736868098106) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228358201) (lf 7305766428382346068006) (lf 4228358201) (lf 4228358201)) (lf 811059) (lf 102260621656071)) (node (node (lf 10805797005) (lf 9298276032309361573990) (lf 10805797005) (lf 10805797005)) (node (lf 100949364644900102929465414) (lf 999907975236386886) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1157564759124410608) (lf 1144039658738401380)) (node (node (lf 3825606697) (lf 891790797719519246) (lf 3825606697) (lf 3825606697)) (lf 17248690337) (lf 3522881) (lf 136350046027862))) (node (node (node (lf 1171591) (lf 131948912230454) (lf 1171591) (lf 1171591)) (node (lf 3825655833) (lf 7674638252865355120666) (lf 3825655833) (lf 3825655833)) (lf 16980484301) (lf 102265185689658)) (node (node (lf 5436219409) (lf 1135019264605634636) (lf 5436219409) (lf 5436219409)) (node (lf 15302492360) (lf 7674737344151785357360) (lf 15302492360) (lf 15302492360)) (lf 66527500640313) (lf 1035940071326973957)) (node (node (lf 122606352326799) (lf 6493947545257412608012) (lf 122606352326799) (lf 122606352326799)) (lf 62127843418185) (lf 3244303) (lf 1144052852273938439)) (node (node (lf 483371) (lf 82469277843476) (lf 483371) (lf 483371)) (lf 129757943210148) (lf 3342681) (lf 1135043456143425656))) (node (node (node (lf 1384583) (lf 1144050653250650166) (lf 1384583) (lf 1384583)) (node (lf 104466222637226) (lf 7674638256163890004000) (lf 104466222637226) (lf 104466222637226)) (lf 16175194287) (lf 95666571755566)) (node (node (lf 1243006692703223812) (lf 9298276019115222040654) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 14027399367) (lf 1153049059767681072) (lf 14027399367) (lf 14027399367)) (lf 14020088513050675347516) (lf 1117005966346223694)) (node (node (lf 158331889188880) (lf 738668406630416398) (lf 158331889188880) (lf 158331889188880)) (lf 52232641372183) (lf 3178785) (lf 10603905078)) (node (node (lf 11068532865973654683660) (lf 96762929217556) (lf 11068532865973654683660) (lf 11068532865973654683660)) (lf 66527500755017) (lf 3408231) (lf 8855274920576303972398))) (node (node (node (lf 10403029131) (lf 9298086856935755857978) (lf 10403029131) (lf 10403029131)) (node (lf 8523341883) (lf 1153012775078117412) (lf 8523341883) (lf 8523341883)) (lf 141303419347153) (lf 113258757996598)) (node (node (lf 2214797333) (lf 1080990361923141722) (lf 2214797333) (lf 2214797333)) (node (lf 12249124504285802504266) (lf 1153049060572987452) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 141304358756543) (lf 126452897726554)) (node (node (lf 56628540203047) (lf 720654011610693646) (lf 56628540203047) (lf 56628540203047)) (lf 191323345494106) (lf 3457327) (lf 112160789938252)) (node (node (lf 8781505959783715651726) (lf 6174736404) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 909421) (lf 3424627) (lf 1144009971320176686)))) (node (node (node (node (lf 1138823) (lf 1026932871938015286) (lf 1138823) (lf 1138823)) (node (lf 1540280) (lf 8560181045397803286550) (lf 1540280) (lf 1540280)) (lf 8389533805) (lf 3441023)) (node (node (lf 7600842263877932630150) (lf 9298239979323086733370) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 4094107697) (lf 1153035864956862502) (lf 4094107697) (lf 4094107697)) (lf 8389566565) (lf 1116994971229945914)) (node (node (lf 10738679948) (lf 9372081028500401651824) (lf 10738679948) (lf 10738679948)) (node (lf 114912858267791) (lf 1153049061244076102) (lf 114912858267791) (lf 114912858267791)) (lf 3383707) (lf 1117019160485757030)) (node (node (lf 11879653543) (lf 936826793993306126) (lf 11879653543) (lf 11879653543)) (lf 140752388227232) (lf 3457357) (lf 131951999451226))) (node (node (node (lf 204807) (lf 131948912263222) (lf 204807) (lf 204807)) (node (lf 16711622825) (lf 1153018271965249562) (lf 16711622825) (lf 16711622825)) (lf 8523751535) (lf 113260301967438)) (node (node (lf 14026940559) (lf 9372062994310682837068) (lf 14026940559) (lf 14026940559)) (node (lf 98531217821735768226848774) (lf 1153030368069730352) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 13872496543862660726840) (lf 1117004865827602437)) (node (node (lf 122606218076311) (lf 7305703363693911605260) (lf 122606218076311) (lf 122606218076311)) (lf 14027448525) (lf 3227925) (lf 927837191353778222)) (node (node (lf 12550791339) (lf 792721498568917012) (lf 12550791339) (lf 12550791339)) (lf 108203214782563847118798886) (lf 3490139) (lf 918829986595913774))) (node (node (node (lf 1646737) (lf 918836584605384762) (lf 1646737) (lf 1646737)) (node (lf 1548349) (lf 8560081971703559094304) (lf 1548349) (lf 1548349)) (lf 17114718415) (lf 95666572017710)) (node (node (lf 47832447000599) (lf 1080989262411497558) (lf 47832447000599) (lf 47832447000599)) (node (lf 15638077641) (lf 1153030368606601272) (lf 15638077641) (lf 15638077641)) (lf 17181941996) (lf 6040502277)) (node (node (lf 1335331) (lf 1044913185855012878) (lf 1335331) (lf 1335331)) (lf 66526426882121) (lf 3178789) (lf 136350046027830)) (node (node (lf 25841409253391) (lf 140749299908628) (lf 25841409253391) (lf 25841409253391)) (lf 132506789404901) (lf 3359083) (lf 918829987267182638))) (node (node (node (lf 13624270987) (lf 1116994970223034426) (lf 13624270987) (lf 13624270987)) (node (lf 34638576148527) (lf 1153024869706203172) (lf 34638576148527) (lf 34638576148527)) (lf 141303419117745) (lf 125351036895237)) (node (node (lf 5973155865) (lf 1135043453861691482) (lf 5973155865) (lf 5973155865)) (node (lf 13758980237) (lf 1153035866567475262) (lf 13758980237) (lf 13758980237)) (lf 1153061708313116862) (lf 138546787336197)) (node (node (lf 127005338427555) (lf 7010555459613533536270) (lf 127005338427555) (lf 127005338427555)) (lf 69825364451415) (lf 3473719) (lf 1117004868378099788)) (node (node (lf 401455) (lf 6493974572352735019030) (lf 401455) (lf 401455)) (lf 892971) (lf 3408249) (lf 9371972905825460846638)))) (node (node (node (node (lf 106501) (lf 113255469662262) (lf 106501) (lf 106501)) (node (lf 31339772698647) (lf 140747555405846) (lf 31339772698647) (lf 31339772698647)) (lf 893029) (lf 10604306437)) (node (node (lf 2214731791) (lf 9372080998813587701818) (lf 2214731791) (lf 2214731791)) (node (lf 11806195463340117327904) (lf 828759094365454384) (lf 11806195463340117327904) (lf 11806195463340117327904)) (lf 8121147447) (lf 1144016568994218042)) (node (node (lf 12617777292) (lf 6493893502061884063756) (lf 12617777292) (lf 12617777292)) (node (lf 8781650092566125297862) (lf 1153043564356943952) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 3260681) (lf 1144040758250029158)) (node (node (lf 12416524453) (lf 140747018534926) (lf 12416524453) (lf 12416524453)) (lf 1876069) (lf 3244369) (lf 1080989265498603620))) (node (node (node (lf 598021) (lf 1080989262411497526) (lf 598021) (lf 598021)) (node (lf 34638710399003) (lf 1153049058291286042) (lf 34638710399003) (lf 34638710399003)) (lf 7449927759) (lf 125354929872996)) (node (node (lf 11879587985) (lf 1035941170838716494) (lf 11879587985) (lf 11879587985)) (node (lf 1646665) (lf 8560226095687728234544) (lf 1646665) (lf 1646665)) (lf 17181909176) (lf 1144026463994478597)) (node (node (lf 122606218043535) (lf 8560081960708442816524) (lf 122606218043535) (lf 122606218043535)) (lf 16174948557) (lf 3211543) (lf 1035923582410866734)) (node (node (lf 4094042149) (lf 87967104499732) (lf 4094042149) (lf 4094042149)) (lf 130857454854310) (lf 3277151) (lf 1135002771930923054))) (node (node (node (lf 900812294652559494) (lf 9150503897146556252218) (lf 900812294652559494) (lf 900812294652559494)) (node (lf 1024061) (lf 1153022670414479392) (lf 1024061) (lf 1024061)) (lf 62129454063665) (lf 1080959577141149742)) (node (node (lf 86871620378758) (lf 1135039055815114838) (lf 86871620378758) (lf 86871620378758)) (node (lf 6107553867) (lf 8191246184813662093372) (lf 6107553867) (lf 6107553867)) (lf 2089087) (lf 131950455947350)) (node (node (lf 93469629776035) (lf 7674521152677973508110) (lf 93469629776035) (lf 93469629776035)) (lf 1549304248486395928) (lf 3162407) (lf 102265185288250)) (node (node (lf 105015240155307) (lf 936853181466918932) (lf 105015240155307) (lf 105015240155307)) (lf 132506789388489) (lf 3375473) (lf 1026916379263680558))) (node (node (node (lf 9887797105876965343236) (lf 1116994970223067194) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 105015911243935) (lf 6789194543922755797030) (lf 105015911243935) (lf 105015911243935)) (lf 9445818464107209818288) (lf 138546787041285)) (node (node (lf 101165808427158) (lf 9150666049822886068324) (lf 101165808427158) (lf 101165808427158)) (node (lf 15906480269) (lf 1153049060707205182) (lf 15906480269) (lf 15906480269)) (lf 17249067261) (lf 1035953267681312868)) (node (node (lf 1035923583082487942) (lf 8560081961807954444302) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 17114587343) (lf 3440955) (lf 113260301598798)) (node (node (lf 401425) (lf 792716003695263766) (lf 401425) (lf 401425)) (lf 811051) (lf 3187075) (lf 9298276001523035996206)))) (node (node (node (node (lf 122887) (lf 1117005965339246646) (lf 122887) (lf 122887)) (node (lf 93696104730989123407757334) (lf 6493992588950267789338) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16175177957) (lf 131950455947269)) (node (node (lf 3288473613) (lf 1135019264605601868) (lf 3288473613) (lf 3288473613)) (node (lf 1441184869865881632) (lf 7010609521500759752752) (lf 1441184869865881632) (lf 1441184869865881632)) (lf 7986798679) (lf 112159246434380)) (node (node (lf 122606352326811) (lf 76971719688204) (lf 122606352326811) (lf 122606352326811)) (node (lf 8781650092566125265038) (lf 140753058463836) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 3260685) (lf 1135043453861691397)) (node (node (lf 15637881001) (lf 1153049057485979662) (lf 15637881001) (lf 15637881001)) (lf 13134604257418382426148) (lf 3178841) (lf 1135033560538775654))) (node (node (node (lf 598057) (lf 1117024657037197366) (lf 598057) (lf 598057)) (node (lf 94905178124558541550600218) (lf 8560036935707285307424) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 7449731119) (lf 138549069316101)) (node (node (lf 1543675923) (lf 9150611994532729618510) (lf 1543675923) (lf 1543675923)) (node (lf 5973352521) (lf 1044931877553274928) (lf 5973352521) (lf 5973352521)) (lf 1007707) (lf 1026933971449659397)) (node (node (lf 8191075032088930599054) (lf 8191246158425383026700) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 8855378520966094717072) (lf 3162395) (lf 1144009973467955246)) (node (node (lf 11068316686594471133196) (lf 828759092217905172) (lf 11068316686594471133196) (lf 11068316686594471133196)) (lf 1908841) (lf 3424613) (lf 837765193974366254))) (node (node (node (lf 2885787659) (lf 927843783860142138) (lf 2885787659) (lf 2885787659)) (node (lf 2072765) (lf 936836689329520672) (lf 2072765) (lf 2072765)) (lf 13577312605488242360368) (lf 1144009971924451374)) (node (node (lf 1677910037) (lf 1144052852273938518) (lf 1677910037) (lf 1677910037)) (node (lf 1679437) (lf 999902477678215228) (lf 1679437) (lf 1679437)) (lf 14093884496544365527102) (lf 139646433148933)) (node (node (lf 15369281699) (lf 6125039686479826386958) (lf 15369281699) (lf 15369281699)) (lf 104576584825608357357895706) (lf 3440941) (lf 1116994972773449786)) (node (node (lf 131404458762415) (lf 1044943972181000212) (lf 131404458762415) (lf 131404458762415)) (lf 8855486620552901755048) (lf 3482023) (lf 1026916379263713326))) (node (node (node (lf 9961448974183116652550) (lf 8855464078357723643962) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 105015844126878) (lf 8560081975002093977638) (lf 105015844126878) (lf 105015844126878)) (lf 958563) (lf 918836587625283642)) (node (node (lf 10671579275) (lf 9372063007504822370404) (lf 10671579275) (lf 10671579275)) (node (lf 52232238784583) (lf 8560226107782356140102) (lf 52232238784583) (lf 52232238784583)) (lf 141304224751857) (lf 1117018060974129252)) (node (node (lf 3825541159) (lf 1153024868229808142) (lf 3825541159) (lf 3825541159)) (lf 139652943691934) (lf 3350935) (lf 1135020366399242318)) (node (node (lf 131953275027600) (lf 7305757412386998288406) (lf 131953275027600) (lf 131953275027600)) (lf 1941707) (lf 3416479) (lf 102260621656118))))) (node (node (node (node (node (lf 155655) (lf 1144016568389681206) (lf 155655) (lf 155655)) (node (lf 3959840803) (lf 1153025968278323222) (lf 3959840803) (lf 3959840803)) (lf 130857723052202) (lf 3359103)) (node (node (lf 113811198828687) (lf 9298194943326812946490) (lf 113811198828687) (lf 113811198828687)) (node (lf 4228358193) (lf 7674701309857208188966) (lf 4228358193) (lf 4228358193)) (lf 13651140118578578866226) (lf 102263641817146)) (node (node (lf 12684894363) (lf 9372081023002843512934) (lf 12684894363) (lf 12684894363)) (node (lf 100949364644899552838074382) (lf 140750776664134) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 3416479) (lf 1080990361923141637)) (node (node (lf 7046832169) (lf 8191246159524894654478) (lf 7046832169) (lf 7046832169)) (lf 17181688016) (lf 3547567) (lf 138549069316182))) (node (node (node (lf 1237127) (lf 136347495612470) (lf 1237127) (lf 1237127)) (node (lf 8120639543) (lf 792718202718519322) (lf 8120639543) (lf 8120639543)) (lf 1135039063399366860) (lf 112160789856261)) (node (node (lf 9731956877) (lf 1144026463994593356) (lf 9731956877) (lf 9731956877)) (node (lf 56630151028807) (lf 891809489417191472) (lf 56630151028807) (lf 56630151028807)) (lf 13872496543863466164312) (lf 1035940073541779532)) (node (node (lf 122608365609119) (lf 6493974566855176880140) (lf 122608365609119) (lf 122608365609119)) (lf 12396576851988690042896) (lf 3260687) (lf 1144052852877934716)) (node (node (lf 352267) (lf 1044917583901540372) (lf 352267) (lf 352267)) (lf 1892455) (lf 3359067) (lf 1144050655398183032))) (node (node (node (lf 1646727) (lf 1144052852273938486) (lf 1646727) (lf 1646727)) (node (lf 104466222637210) (lf 792721501253402656) (lf 104466222637210) (lf 104466222637210)) (lf 17114718439) (lf 837765197262700590)) (node (node (lf 151734014066692) (lf 131948912263254) (lf 151734014066692) (lf 151734014066692)) (node (lf 15638012103) (lf 1153024871048380472) (lf 15638012103) (lf 15638012103)) (lf 14020088513050675216444) (lf 1135020364117164037)) (node (node (lf 1319071) (lf 792711602964168718) (lf 1319071) (lf 1319071)) (lf 12618104422856315822150) (lf 3211553) (lf 10603937846)) (node (node (lf 11068532865974057336844) (lf 96763197653012) (lf 11068532865974057336844) (lf 11068532865974057336844)) (lf 66527500754985) (lf 3424615) (lf 9150422825756193669166))) (node (node (node (lf 11476770955) (lf 102260621885498) (lf 11476770955) (lf 11476770955)) (node (lf 4228309039) (lf 7674638258362913259556) (lf 4228309039) (lf 4228309039)) (lf 132507057660081) (lf 9060401206)) (node (node (lf 5972893717) (lf 1117024657037197402) (lf 5972893717) (lf 5972893717)) (node (lf 12249124497688531386380) (lf 891817185998585918) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 140754603065566) (lf 131950455947354)) (node (node (lf 88858040197222780681601030) (lf 7010510423617259749390) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 191323345494092) (lf 3522863) (lf 112160789971020)) (node (node (lf 8781505959783715618958) (lf 127550328864788) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 893027) (lf 3539315) (lf 8855464071760653877294)))) (node (node (node (node (lf 1335431) (lf 1080976068271767606) (lf 1335431) (lf 1335431)) (node (lf 1507492) (lf 1153030366324899862) (lf 1507492) (lf 1507492)) (lf 7584194637) (lf 3473791)) (node (node (lf 7600842271574581174406) (lf 9372026955618059157562) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 4094107681) (lf 1153043561538371622) (lf 4094107681) (lf 4094107681)) (lf 8523817079) (lf 1135009369000722437)) (node (node (lf 12617777306) (lf 9372081032898448162936) (lf 12617777306) (lf 12617777306)) (node (lf 122609573945487) (lf 999913472794493008) (lf 122609573945487) (lf 122609573945487)) (lf 3178761) (lf 1135033558256893957)) (node (node (lf 12416524455) (lf 8560226076996030562318) (lf 12416524455) (lf 12416524455)) (lf 17181573280) (lf 3490125) (lf 136350046027866))) (node (node (node (lf 335879) (lf 136347495645238) (lf 335879) (lf 335879)) (node (lf 16711622809) (lf 1153024869035114522) (lf 16711622809) (lf 16711622809)) (lf 7584211023) (lf 10604306518)) (node (node (lf 10805715085) (lf 1080977167783477326) (lf 10805715085) (lf 10805715085)) (node (lf 113263121064070) (lf 936845485422542896) (lf 113263121064070) (lf 113263121064070)) (lf 13872496542763149099064) (lf 1117004866834595916)) (node (node (lf 105014032031887) (lf 7674638245168773726220) (lf 105014032031887) (lf 105014032031887)) (lf 132505178595533) (lf 3277077) (lf 95668115521582)) (node (node (lf 12550758563) (lf 891800691847462932) (lf 12550758563) (lf 12550758563)) (lf 108203214782563297027211302) (lf 3539291) (lf 95663551856686))) (node (node (node (lf 1384601) (lf 8412634134196832010298) (lf 1384601) (lf 1384601)) (node (lf 499771) (lf 1153018272367902752) (lf 499771) (lf 499771)) (lf 17114718383) (lf 95666572050478)) (node (node (lf 10256632912558071889926) (lf 1117018059967332438) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 1663051) (lf 1153035866164822072) (lf 1663051) (lf 1663051)) (lf 17181941948) (lf 9060434006)) (node (node (lf 2617548835) (lf 140747017977870) (lf 2617548835) (lf 2617548835)) (lf 66526426882073) (lf 3195173) (lf 138549069316150)) (node (node (lf 34637770711055) (lf 891816085010481172) (lf 34637770711055) (lf 34637770711055)) (lf 136904835916005) (lf 3391851) (lf 8486430111093989425198))) (node (node (node (lf 11476885643) (lf 1135009369000951866) (lf 11476885643) (lf 11476885643)) (node (lf 69823216705591) (lf 1153030367264423972) (lf 69823216705591) (lf 69823216705591)) (lf 9445818464107210014928) (lf 125353386082358)) (node (node (lf 10805780631) (lf 1144050653250650202) (lf 10805780631) (lf 10805780631)) (node (lf 15906513101) (lf 140750239760446) (lf 15906513101) (lf 15906513101)) (lf 140203706269886) (lf 138547525812314)) (node (node (lf 783718705347707014) (lf 7674638246268285353998) (lf 783718705347707014) (lf 783718705347707014)) (lf 69825364451407) (lf 3522871) (lf 1135019266887614540)) (node (node (lf 7583703087) (lf 720658409657204758) (lf 7583703087) (lf 7583703087)) (lf 909411) (lf 3424633) (lf 9150666020136072118318)))) (node (node (node (node (lf 172037) (lf 113255738097718) (lf 172037) (lf 172037)) (node (lf 34638307581975) (lf 140747555438614) (lf 34638307581975) (lf 34638307581975)) (lf 8389501005) (lf 9060139013)) (node (node (lf 3288473615) (lf 1035940071327055948) (lf 3288473615) (lf 3288473615)) (node (lf 1441185969646010416) (lf 828759094633889840) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 8523800679) (lf 927853678659469317)) (node (node (lf 88521357615255) (lf 720652908340871180) (lf 88521357615255) (lf 88521357615255)) (node (lf 8191291231262545068174) (lf 1153049061915164752) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 3326217) (lf 1135039055815114757)) (node (node (lf 15637749925) (lf 999877188910809102) (lf 15637749925) (lf 15637749925)) (lf 13134604257418583777378) (lf 3260753) (lf 1117018062517633124))) (node (node (node (lf 204817) (lf 1117018059967332406) (lf 204817) (lf 204817)) (node (lf 34638576115739) (lf 6125057710773940551712) (lf 34638576115739) (lf 34638576115739)) (lf 7449927727) (lf 126454441500774)) (node (node (lf 14027071633) (lf 1080977167783510094) (lf 14027071633) (lf 14027071633)) (node (lf 5436416071) (lf 1153035865627951152) (lf 5436416071) (lf 5436416071)) (lf 16712007864) (lf 1144026464598868044)) (node (node (lf 122608365592727) (lf 1153018271025725452) (lf 122608365592727) (lf 122608365592727)) (lf 14027432081) (lf 3227927) (lf 1080959578684653614)) (node (node (lf 3288637453) (lf 1044923081459761172) (lf 3288637453) (lf 3288637453)) (lf 1071984270166769830) (lf 3514795) (lf 1144009971319881774))) (node (node (node (lf 1138699) (lf 9298077849736501100602) (lf 1138699) (lf 1138699)) (node (lf 1548475) (lf 1153024869437767712) (lf 1548475) (lf 1548475)) (lf 13577312605488510992464) (lf 1116988374160179246)) (node (node (lf 10201784454) (lf 1144046255204073558) (lf 10201784454) (lf 10201784454)) (node (lf 13893214411) (lf 8560181066288524214332) (lf 13893214411) (lf 13893214411)) (lf 14093884496544902529118) (lf 136348502523990)) (node (node (lf 1351717) (lf 8191029986742780477454) (lf 1351717) (lf 1351717)) (lf 52233044189211) (lf 3326247) (lf 102265185321018)) (node (node (lf 97318524510351) (lf 104459779162132) (lf 97318524510351) (lf 97318524510351)) (lf 132506789388457) (lf 3408241) (lf 1080959575597432878))) (node (node (node (lf 13758472331) (lf 1135009369000984634) (lf 13758472331) (lf 13758472331)) (node (lf 140200551866543) (lf 6936768496512700645414) (lf 140200551866543) (lf 140200551866543)) (lf 9445818464106941382832) (lf 138546787041287)) (node (node (lf 1269787) (lf 9298240002412830916708) (lf 1269787) (lf 1269787)) (node (lf 1062963875027697804) (lf 936857580050448454) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 141304358969585) (lf 1080989262411497477)) (node (node (lf 1384489) (lf 1153018271159943182) (lf 1384489) (lf 1384489)) (lf 14966972575) (lf 3473723) (lf 1026933975342153806)) (node (node (lf 925745) (lf 792716003963699222) (lf 925745) (lf 925745)) (lf 614443) (lf 3219847) (lf 9372080992216517935150)))) (node (node (node (node (lf 188423) (lf 1135020364117164086) (lf 188423) (lf 188423)) (node (lf 93696104730988573316399126) (lf 6494001596149522546714) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (lf 16980517101) (lf 138547525812229)) (node (node (lf 5435957261) (lf 1144026463994560588) (lf 5435957261) (lf 5435957261)) (node (lf 1679561) (lf 1153024870511509552) (lf 1679561) (lf 1679561)) (lf 7986798647) (lf 112156226453509)) (node (node (lf 88521357582479) (lf 999876089398591500) (lf 88521357582479) (lf 88521357582479)) (node (lf 8781650092016033906830) (lf 1153049062854688862) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 3326221) (lf 1135043454599921784)) (node (node (lf 1400875) (lf 720658405899026452) (lf 1400875) (lf 1400875)) (lf 15906709733) (lf 3211609) (lf 1117024659587399792))) (node (node (node (lf 79791760605869320014184452) (lf 1135039055815114806) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 94905178115550791936065562) (lf 6789194540624220913696) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 16175194343) (lf 138549069316103)) (node (node (lf 1812111379) (lf 9150666037728258162766) (lf 1812111379) (lf 1812111379)) (node (lf 7047094345) (lf 140749300269104) (lf 7047094345) (lf 7047094345)) (lf 1007675) (lf 1026933973798649934)) (node (node (lf 8191210140627843104910) (lf 8560181039900245147660) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 52232775721031) (lf 3195163) (lf 102265185058870)) (node (node (lf 11068532865974057386020) (lf 855780690384781332) (lf 11068532865974057386020) (lf 11068532865974057386020)) (lf 62129454243941) (lf 3457381) (lf 837765194242801710))) (node (node (node (lf 5033271307) (lf 8486430117691059191866) (lf 5033271307) (lf 5033271307)) (node (lf 1564735) (lf 8560226086891635212320) (lf 1564735) (lf 1564735)) (lf 13577312604388730732592) (lf 102263641554998)) (node (node (lf 2214797335) (lf 1080989262411497562) (lf 2214797335) (lf 2214797335)) (node (lf 44535388921869) (lf 140750105542716) (lf 44535388921869) (lf 44535388921869)) (lf 115457101795695841518534718) (lf 139647037456470)) (node (node (lf 15369314469) (lf 6493974567954688507918) (lf 15369314469) (lf 15369314469)) (lf 12765696388745191309338) (lf 3457325) (lf 1135009371282964538)) (node (node (lf 131403519221903) (lf 114355115524116) (lf 131403519221903) (lf 131403519221903)) (lf 9150634525732254580904) (lf 3539313) (lf 1080959575597465646))) (node (node (node (lf 9961593089371192508422) (lf 9150611983537613340730) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 139650796044462) (lf 1153018272770555942) (lf 139650796044462) (lf 139650796044462)) (lf 958515) (lf 927843786880041018)) (node (node (lf 12550660251) (lf 9372081021903331885156) (lf 12550660251) (lf 12550660251)) (node (lf 44535523106831) (lf 1153035867104346182) (lf 44535523106831) (lf 44535523106831)) (lf 17249050873) (lf 1135032458745249797)) (node (node (lf 7046766631) (lf 855762000700489742) (lf 7046766631) (lf 7046766631)) (lf 17248805073) (lf 3375425) (lf 1144027565653999694)) (node (node (lf 1080961229026295952) (lf 846759199223808022) (lf 1080961229026295952) (lf 1080961229026295952)) (lf 1941675) (lf 3441021) (lf 1035930175722176566))))))
set_option maxRecDepth 524288 in
private def p18183 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xf9a11dc4b9047517be25d8b288bd312745d445e786de2cc22f0c39317f517761c98bd086b712ec1ad45d389722c8a2e1c4bb170116ee0588200847b12fc11e439787220e5a1d5c3930755056600c815880eb005403a40d3803e034a068c01f01a1033e00f80ce80fb007403e4081803a020203fc01d00fd020e00e808282d300840b441678042059a064c017019105ae010816a818f005c06340c5802e0312155c02305550ab601182ac89b712ec26d43ad87260eb22adc5fd0ab516de2fe85ba8a2f182428b45978c12170a2a9c5d30aa514762e9851c8a4f174c29345898ba6165a2c3c5d30b1114de2f485368a5b17a4296456f8b0e15ba2b1c5870ac5163e2db858e87f317741fc45db8bba176a2dec5f10bdd16ce2f885bc8afb15f42d945a58afa16922ccc57d0b31162e2be858a8b6317dc2d8453f8bee14fa2aac5f50aa9121e2f384868a2f1784243403f8a2e00fa288c511007d143e287803e8b53182c2fe85a906c12e1e25d8b86847312fc11c423f897e08fa261c4b90985132625c84c889bf12ec26f435d897a0d721b0c4bd06c10d6625e835886bf12f41af439987220e621cdc39107350e761c8839c80db00940364b73865e2fda51ec42117e924ae21c8b728567062c51e4171805205c20b9c02902e50ac601582b0855f00ac15941b980560aba0bac02902e90236012808c81af009c06b40d9804e0362047c025011d022601280888117009404540d5804e03520dac1b9036a24aa601c1f703da1fc2600ca57158e0a4c54f4bff822a043c5fec06500f52fee21983ac80db01b40454bf987a612ca5fbc44305ae0c6a5fac443065e11d25f9cb250b712fc61c98437093e05941d64571897215c25f7c48d0826131625c84c497db0ef40f584708abf17742af4beb88860cc418e4be9964e0a625f3c53d01f12f960d48bac898f12e42634b5988860cc423a435b86da0d6a2b8c4c516b215c22c8c5dd0b212f8e1b684d697c318142c2829696fb12e45be84c497bf06941278bac97a707b45e94bdd880611d25edc5650aed2cfe59f848697b311042744bd7967a15fa5eac443066211ba5e9c1a103a116fe2ee85be97a310cc1d545138bd2144c01f4bcf891a104c1c8820f041a055c1268399098a2f362de85f10bfd148629085f50a8a05125e1cbc3096916762ce85338bea14ca5e1c0f31785178e2fe85e3090d145628a803e96a7167c295c5f70a5514665a9851897970cec02a4bc984c2211a349c69304de19e22b5c5f10ad517962f885e5090d16862f485a0919717d429048bb8b4217a42a448b3917622cc46548bb86da0dc445d4bc784ca09a44024bc58bee14625e1c0b500a92f0605b80548a2b145406285d30a5d2efe1aa8b57807e2d5c2d14bbd8b4217a42ca4bbb803a005402c809300fa056429285518bd215425dccb27052d22ce1b788b2976f038407683488af708f42bd83609657113c595457b8af6161c2d74bb5888e13a25d9c4bf04de2e022cdc5f10b352ec62c3857a8adb15b42e4c5dd0b912d7625f826f16b9181e0f681d28ae3181c2b884d9897613642418238975f2cf42fc4bad897e09845ae43af87260eba5d5c4970866135a5d4c2a907552e9e1978318974b07b414d4ba3859601525d0c25b173f1094269453d8bea14f25cecb57007d2e6e210846e8ba310b426b43f98ba20fe25ccc44109cd17ee25c849909b5141e28385fa972f0c8c22d4b6b897a0b4c5b54b95835a101a5c9c44f09dd2e46043831a971f13042824b8d86420e225c5c1ad04ee09122d3c6090b4d137625d84dc9713096c2674b87887213725c2c44109d92e0e2fd85fd0b012e0624d84da83fb066c0fc41fb83fa012c0fd4b7f887612ec24d827309b12df62b38b7b8976125c21984d8965709dc27445cd9656135a2d6c3f90bf218242e645098a1216b2286c41706c60dbc25d8b79098617e428685a716612de61b782d5087212ec23d84d716760d625bbc5fd0b512cee59d85a896eb07dc22c45c78b8e18325b9c49906e2135a5b8c6010b1b17742c64b6f8bf617f42eb4b6d964a17525b5c60b0a0e16a41b1835896d310b45b3c4bb09b12d960fb845a96c7108c1d2456796b2181a285c50b0acd2d8614682188b8f17c42e34b5f835207422e7c5cf07f10ebe15483ae8b570fe42d585dd0ba12d76101823889af12ec26b4b5b8b4e2d6630485f88acb17742b24b578ba614520b7c029031a07640b74b558a562d4e2fb854694c70bc44e14a5f94be298c15f8a5c94bf0b0415e8a5e96a30ec41638b4e947b05440b04a3b80560b5c1574a37946e28f40bc8a3a946f05fc0c18a36969f00a41584a39830e060c51c4b4d8052063c02a4b4b80560b1c02a4b49820e08422a7c5f70a9d2d1e0c5802902a205ca199c33300a92d160a38b4386f20e2a5a0c5f90a1a15c42f0823907ea121a1f3c3e707da121c11c8b3f8bca17c42ba4b3d8c1215c259dc5070c152ce60ab81eb037d2cde0f581c2966312ec16a83588b0b142c2c24b2f89762cba2b9c4bb166214342fc823b0ae6141c3058b2f89b6137423d83e5098908ee11d847f165d2cd63058b338bfa15ca598c4bb0ae2181c11d848309b52cbe11e83ed09892cb616583e096570fe430585cf8bfa173a594c1ed087609ac14b84d9164f15fc592c6090c0d2c8e20c825509912c86024804f0401) (ReplayFast.packedGroup 6 0x2c8a68ec50103cd001e00e8006995b029c6564c9f858606e25aec26f193e2d7268dc1a504de08e268cc5671951345e11384a886bb0dbc1ae4d159676137a689c3e507da317a688c489095132f60c982008b6b178c2b4821881a70b2c2da400b80c6319c22880888003008c1a1800b197a000429c80d29a1f02b41878131179d33a61fe831a81db03b46744d0d8806101418f4d0b85e20a92684c07100de101a679c0b319e50e8e17c8c5485df0bbc1d182a49a0f01a403d4d0588860b5c210840685cb105c169836305c92f060778bc09a07113c13d84e897af093c5eb4b6f96de116a680c1f108b133fe3c4877f06d61e4a0f3c41f099907860f3840303c133f621184d2848b091467dc3ff09a52c3e0548bce9603122423c499393262c3c17f8b0099f310fc1d94c49817a3122638c0dd18e133de5e28cde99eb10741d24cf385e201ea156c08b01120be40e482ac99e30b8c677c059012601d2676c14f02cd146628c807499d70b8c291496b85ba337a09ac13512d533a6252835499cf0b14186c30d03713396189812518cd31a65ce854b02890d4e63483528b6b0e841ef437381320c041ab807f0b6a0dca671c12101a9338604f82e319bf016c03a4cd781ca335a658c19d00a9312606e8c491961045e08b80d499bb0164049807e99b70164049852499b313dc5ec4cd7817a32ea321c64300a9335622684ec99a70d1465f4cd1801a0152667cc4f037211241da406980ce01a42034ccd87420a9228ac0170a29332e00b80e7057a1452605c12f18153326057805497ab113427744d9891213120efc265034a13620ebc41d17a9071e0eb81df080d04b609680d481a30d0c06841bd837a0fb40e34c6f859631ba45dc14511760d42663c01901c6007c1608c42998b039c0628b5306a10c46188806c998705e40a7815899830c4c5e74cbf81ba311a65ec587173a00141554cbb828a2d540624cb9858632de18981b8996b018403e4cb381ba32c605e80ce995f029c0318088995b018c0464b578a7203422cec0d10b3a0d425a7c0931739146628c814492f7037c068496b861e319a287c2c905490ec62aa850e83cb10b42478b66800f007c003895880632d5c1a8402d87f60ffc0f24007804225ac011898b000e035c0788b4f12f626541d884a51339001e003802d0062253c634cc690b3d00c6016803106aa26525a7c051169d305e2458c1688cf02a4605446388ce118c2034cab81ee0d82619c2690b86089c619860c9953126c5b34c8b991617aa653c43f07a211ba652c3610a12184449544798ace135a23bc47907f611da651c421066a11ba2f4c3930bd1328607780d497c712645f14c9f9762184c5b34c9d877e10ac5ba4c9b96ce0fcc11c45d98b7a176264cc1f7037d2dd62088b74992f0f3421f846e992b0dd42734c9384ca069462f4c91855224ac1b8860f0b220c125ebc22704c22f7c5eb8296991f07dc14b41b1990e06c41254c0d82ae3032646cc8d0c1d16de2db85d6982f0f241cb45f3982e17ca2efc5630bbd32362ed845899172c9426b4c4587b6015251dc2b1037228ec6224c8987760f72643c1af049532161d481689907004403d458b814615240a242ad875205a415685578b16155a640c39f05de0a9263fc3ff080a0bda639c2cb084231ca18ec41d07bd0c5e18b831c98fb111c2774c7b833207fa63cc51b00e931de227827b09d931d61fd840105ed31b60738c6c8a4b037405e80c50a4a01fa639c39f0549316e0538c5a8a4b14b42924c71817a0312623c0bd188d31be1d083e2988331040624c6d817e03122dac5270b690c2e18581b898d314ac062454d8aaa1532291c0590a45311e0628c4701a1148e03f8c690a4531ae06080fb01a214dc2a04c69978a01d2633c063014e022a26ccb25167a1362632c5810afe2ccc59284d898c712fc63083f90aee183c26c4c618902121462fcb6718bb2cd411c403f841a08440ca816080172e7401f85390b16034c00582aa98b7018c03d4c5987ca2d9a62bcbcd072d120e2418238948b025c04a8a4498ab018403f4c53814602644af4c51892e2dec2e385dc83a706a40e94c4f85860ac2626c49716f630142de860c83b7076c05581f898971064264408f8152023a624c0c5188f14ac29a4c458892101a621c1831739310628e852e8b472e742d14c3f891e136a2d1c5a306a530f620b84c89877094411d4c3984ae308e6118246986f095c122424784ae091a61ac22709552fc60b281d08adb127c0b28bf10ada0862619c5bd095530c65ad860882eb063c0ba4c2f877a0e92616c1ed052d30ae07982309853093c0d2823c984f11442034c258b7a15d2611c24b035a0a0a610c5090c22136a60fc1af036306c400944e7888e139a60ec60b0a0e306e20c825509893066592835907e2135a60bc5bf072d159e2b384c4982b112c1d94c1382960e3a608cb7706b1303e2cb85ea981b08841054c0b80d60222604c0f101a9301e0ce83dc980b122c1e084a897f7095c1254bf783ca079c0d5817297eb06b41224bd184b609f25e7c06b01152ea619682d706292e0621184cc96631224261c41706c618245ad84c2965310942684b23884a1332304c36305a60d622fec44d06ea139a2fbc2d506b117d622684e6868f166c1a345f18156023a18bc401062d15ee25c8bce87d312fc2bd43e787d2)) (q (ReplayFast.packedGroup 6 0x89c10283e711ad121e2438bb304ba36ea5d9c087176536ee0438d5911f233f4486448789160e4410184bf092a121c5d88bde975b122461a85ed07db2ccc2838bad07da13126c8c41d1b21367624c8dcc855b05fc1564bed97ae2fb46124bb39ab224325cbc2031b7a2f925aec33508e922ce12e84ce8fc706a411c45e5881e2e5a043c8b30fc6378c5d9826f092a2d9c2148dc103ca2d741018d1d19fa134c1ff82270bca0db43eb878317be2f5c043857503d636ec0f145e584de378c0f284950406237c245824f0bc922ce3f1826f092a378c5b384391766079468e88b706da093c6e847e39b3a376c6f18bb306d222cc19887e31ace37623f1cde317660da4137849516ce10a46e081e517be15d42b587e30f21376e1378de303ca376c4744de5858200c21fac56b07e922ce6ce88b31bc7182c5998bde9bc3107c28084d09b3b09446ce4ddf88860c626c8c43f1b21377623983bd072d1676071859c843f008400f821e9bb72ecc1b688d49bb337645d94dd786620ddc1c64dd381ee04f264dcdcf06de326a5aecdd7049a09bc101849507ea15ac6ce8c5f04ba069468d8b5d176210a421686131766374c6ec87909ba70da413787e306da125410187db1ba623523f1c49504061f8c4748dd3844e2f5c0438331043207ac18d81631ba537661b687869baf09346ce825d1a362ec430988b391662eca26fcbb10c2615e4284836d09be37561f883609ba710140f14d9d892a12246ce4dd19ab206945ae8439115d373e21c836f09bd373621c837109bd3676101826f1b39372e1fe840108e1372619a84769b8f10fc1db4dbb82c636ea16cc07705b20bda6e2c44508dd36ce21f8db29a3310b468c4dc3804e009409d4dc184e636626dfc1a516b936f60b285751b7715ac10c4db981e2035a6d9c41d1b65092612d8248843b059410e43ab87860eaa6dbc48f0ba136d659d8be298bf09c421d81a918bd36ce1e68470991f0b546474347868e18326d8c419160115ce13285729b5f2b7c57284a5158d36b60ef85589b57107c27984cc9b5310e46cb4da78836369a5f8c1a103da2fc26d3c43905a2318a6d2c4191a51362e5c18d8a9b4707b45eb4da184d636626cfc443065e11ca2f2c4bb0bc936766898d289b3710445b24c2186da30841ad4d9988762d9a64dcb3b0bed0fd62ba83f48bcb0fbc24385e517620fd63068c9a87df0fd41f74b95888a2e526cbc41904aa159a0c6c18d03f136562278b949b2701e40fc4d91879a11ca6c7c421065e355a6c6c2571715362e12a8c2c9b1309ec1bd8bd49b0f111c1d94d7b84f235ea6c2c44f04f613ba61ac4951869358620c8c1b03da06846b086009b070e4c21a82d507f1360620e847316732ce41d24c2d84ce30b26bfc445050535f629685949af703fc1234d798142061c6344b41844e0cdc14b83bd03d611ca1f3c2510972098410184a107ce2d042624485967a121254bc32d071111461bb8450890b0fd42428238875b0eb454b4d77857e31a26bac83304ce1f926b9c2bf0a2535c60d08c9888a30cb42284d6f975e306a647c43d07f12a86014802b077529260f68736875b2924550421d88560f0c24883ac840b306c5c18c8e82d3086c10e820500420ec40b4451980b6026c28c4d6d96aa05126b5c3c3092212a2647c255191d2cfe25f820317be128459f4a498516292211ec263035208f2612cbdf184a0cda6b4c393086a0fe26b3c147071135961af83f70479357e2178d5e9ac7109466645df8bbe06f26b0c55f0385357e19184569abb111c1da4905889a24126adc37517a9241616b89049ab307dc5eb416d835605b40aa42df85be116a6abc2d705ed35563af82630e75354e127875e9aa3013c02481f89a9f06640fc4b97885e2e5a69ac22702ca34d26a6c04b009208c2482c32d063523de48488f70782240217ac3c912090bb617682f5080d352e20583c9182e16dc22c445185ae11426a4c1990461351e67d824a9a8b0f3c1da4d4384ea2fd22ccc599064d35062cb85d49a7f25d41818aaa9a7b07dc0f687f29a77009c01281409a7302e41004d3786d6235a124c0ff049134d6248842b07860eb460784a89a6710440e145d996ea176419b4b91851626b2228c451172134c61348ca898232f8c1b68c110c1534be1de82210951345e24d8b25167a2d9c1f98bac8733104c246839898b3123c24485810afe141c5928c59098934062188d00866f125468b4333866e0cca696c5bf182d34ae0ce83e2991b10b420581e507923232694c251098a17e459e826509362eb41f985669a4f0b1c0dc4d258ac618122b3c56716cd2f2e19c8bca988b0f646224d19881a3462000c2b9000122ee07588ba86a7039c1a94c33891e30ca65dc0e519752d7624d8b5c9a03103468041df849e077a1b9c06106e52c062478b0099d702646754c9181be0512630c43919210fbe1f78c609a37080c68d4ca9885a32a2076c2c101d92f060138bc09a470b0c66740d181c60342291c0930a4532160bf8c84980b12446024d2189f212ca65ec0b11979034e0cb80d299030b3464042ef85920bba666c25d09a5091612c824498df065c6374cc18596333260bc40b182d325e0988cc08bd310d42f4430b883a325a162c2c50615291604c8a4498a7029462945e1892e17822eec4970bb916ee0cc85ba8017029c0054d1f89fe) (ReplayFast.packedGroup 6 0xa5a6f8c40d099110160148025080a10040f44def8c5e0dc43164ded85860a925a7c015003a2d3a2cec3410b3937ae05f8cba9bd30aec5ce4cf799ee14426f3c19d1745376e15e8327177a0d426ecc3430061319e1bc84e51ab6319a2f9c48b0be53756031806b02251676060859c8a2703742894c6b86ae0d146354dd1868616726e6c2150ccd045e07781169b830bfc2914dbd83c609f23d5c2690f553586012802903d133a6130876098bb123410d465d8cf61c540b2865c96a72d4c1aa4ba7833234e25b0c2bd06552d7e1278894967309546b04b1587fe100c2384b11816a353a582c41909b1266e1fd8ce8932f094426449919622265c17f8b0492170cb418b490993220c0c57f48f5962a2c2c17f899a91cf110c015802505ae2e9a469c439167122fe2238aa09153110c1fe830908dd222e1e883b289bb106426e448183421064135843b09760d8c16985d30c0217e41fc8b2509023662303c1a10c0d20f636180128fdf15c42b7c489044e2212285c43d040609842508165075e17142e58b330a1615bc5f28b6116bd1e7e078812c8ae31e7c6d9888b0ae220f4130890b0fde242427a88b28fdf36cc44582511b66222c41e8203034a08e45d886050fdd074621b81d08fdf239c6258bef06c623d415188a88ae336cc44588d31212069412984190ae21fbc6de88a908a222fc21c8c5c9b7b36cc445826511ce234c48483631b66222c12985d30bf2345c41e457191a6242420c8db3111609c612981a504e210ec2b844df8932137a469c8d301ee051c6d1c25d021d234e6d9888b04ca239c6de8bb10c26368c1b688d29b7b09946144dbb84b233f26d9c14701fe36a612b810e9b47170c41e4b9796f6171c2f0449d88fe13121d7c49d075d127e24f8b9696872cd46ce4485897e131430085f9090a2d0a2d6c391082616b45f74d8b873a16cc2ff8bee9a5312346944d6f834a094c62ec2650ae315c46b7847f18b935be5b3847b0ae1349e20684c497b711fc11f46118a1218442d78bb116c50ed61dd8d27076907461368be502ca2f6c0e84d3d832e0582696c211041a06546154d15964a169c1b68dd517c50ebe21a83ae985f132c617845886bb0b541ae4c87990e00fa658c1a5049e08e263dc0ff17f5309e0ae887b85660eec43d83b497b313ec5ec4b9b88822e6a5d6c251175930961e085e8961f0de46c2487782322c3a40bc817010e2172418c877010e20c260cc2691b512dfe5928b7e97cf06041cc481f90ca021c40f43b18b4e30620fec32f1b1e28f405881fc82d70ec40b54b9384d2170a5b1c265090513760d085ce8907137426d83f309052d0e0d48c8e95470cd41c748fb89f60de45cc488986ee0c5a443c42d09b922166c58c1a9107094411e8baf09b121ee163819707c521c65f3852890d3089c62c829890bf10e41b784d686b70db468a835a8bcb0b542f2485184f21ffe1bc84ea8fa710bc21887d28f87114c282475987860efc47d4315889a0c52392cd090205176605a82008ba301ac08144f1891a306a102c2cd196107be3ac81ef06f20ddc44485d110bd07be1028d1d110621a443881ef111210b45f1860f0abe176c4438851081e0b4c60884f109fe22140fb8b751a5a116c1de887b05c633f45b1824d0e4913c60a3838a83df07bc42f82051a3a220c27a8c7709e22e043e187ff110a21ec21883c9091617620f7c2051a3a220c43485d1111213d463b88710f860dac0fd81ef1585174643482051a3a220c217892b0c1e176c44385d110a1221e1028d1d11062dd41028d1f110a347455188828beb13fc5c045e58872304227ec41f09fa1332278c4f10be917460fb85e4840b221c0a385d111120de45a184fb09f2220c4428c25040a2e4c3e142058ba2222427c888509f608144414c2584f608143e14b438ba22d0c4444bed86d6130a2e8c8710ba22fb442f45d190d212642e8887b091a0db40a3841308720b5449584790c1609345bb836101ee043a5f6c8690932174443d848d06da2fb4428841308a21f0c21d825508f12fb643885d110f612344348bb386da130a2e8c86909322ecc42f837710e20db4151885116d60d8c2e88b1b1106140c598888497670a8c428850d10e12d762818bf89673123c26b42058ffe099c1024aa387920a8c43d42058912089c102407d80b201f22f9cc05078217ca54ec489183511ce210833508e5241e1b080f717f523fe04f8cca91bb095c106432f865e110c5cd48d7835a309a392c157037917de1b585f68bc710746d983cd167116d607b810c8a2b10845ae40cb890e032a289c0bd0a29032e11382610466032c13f80870946093c2898d1d010e368c3fb45138a2607ec69e825d1539144e3fb8505121a2b240f88d4d18f62a8a065c0cb090f122410d43ed84a20fb210dcd6f17bd033616983f88197089c1308487088a021c10184950196122c68e88dd11fe093c5eb81f517be07ac0f98575167a15ac2de857f0436086414c80cd02c61074392872311ba05142a48513069a12b41de83c508e6241c1988c9f1b8d032e1138261090e11140438203092a347439385b511fe10745eb8c2517da2f7c0f583bd0aea0a8c23983a50ad60ce41c2833b02be086c02a8bff0196082407a45b58722089c1308087040612fc24a85e30b6a17b40b18337180a0ef41da8906890f121c244808704c2))) (q (q (ReplayFast.packedGroup 6 0x26b2313c3030c4d06de47a830105fa262a0dace07036a06da330c2271771127612981a50832127411c420581e602dc102412b82560432138c41904e1189e04980088b470b040c484a50b45186e1d082b286a70d0c05e83528c330cb430ac377071117d62258d448bc32edc14c834981be03ac1a445c18936125c24c88228b730af41aa45b78b6e246c04e89c28b6f027c052891886330b5c2248318832300a40c88054885f10c4217842b0f9d0c7e1fe83fb004a00ac18f45b3945a28cc22a8a348b2f0ffc1fd8d608b1f126c10c425984b2351a2b1c5031bee0cec622822f09691586169836085bf10b40d281f704ca093c0ef81c118c6175416f455d84d2126c12882030aaf2d5c68985f9132d14860cb819d041d13f67098474890b088410743bf95421c321d7c05b01f10e7620785db05be0fe21cdc09f19bd0e661348be917250ba60c48be680fb024c290807c855f064c10541c1834a10b40fb8dad1a65063613182510909033625e80cc82cf01dc009403598862dfc2ac400587a611ba001c1c107360ebc3528003000a0ba400c8035077a059c1ec83db055e125c1ce885f0c1e06342df83990d450e7628182e9031a186434b833106760e3c0a48054855f0ba40c686b511f6189a0c6c50306762a8c0a481470c2a01520b3c003000a059a01ac003000a00d40b3c4fd0ded00d63528003000a00642818167066a29446518035065e111463a8079055e0634155ca7314de0ea4532416785d21a8c209839d0b722c9469086b50d3610cc5f140358a060cd45288ca318ea064c2228d92800b0ba41518b5d0d51000e001855904aa0052001c6a508a600140018d2100660b2c6034003964a10ac0018be30b6e1c0a001c6dd164a34c400183bf0cd9001659282e9000a348415186b51a621982002c59705d20ef40018005006a0a8c34d40359c1217a4151869680072c942158d31000500ce27c84b4800b0a8c35a40038b2e2c940028003006a00cc24b885f17c636842f085dd0556155c0b34015802a00640fb81bc875f0ebc0e0433b8676304a1d7cc4f075e1b8427ec413091a0e742d985ff18350ebe366861b002a006400b82a30d3e105c12a83af0d0606940e28559167a2f7c33443af983e237412b8c7b181227444e7834313450e6e0e086e904aa0ba435686e305461bea174c41906c60ba42c686010ba5070635281c10736333420f84230ae216dc37d439b9c0213f41d7841b09fe005400c85f50aba1bdc267839b0b82158c0e281a504b61a221cdc01907360ef4259455d802a00640fb81bd0aba15642b085b30b1e1b1c3858b250d7a38243818d310cd90ebe27f8d1f002a00643548e0103ee06f45c0855d0d4616cc36341c18e3a1a9400a8019075e382439186ed0db20db4358871703ee10445d5860f0c16157c5bb81bd0382093c0cf83f7120e1a3a358c6750a06075c37f86b10c1e1c1c1de8df68b6f1b1c2db8c9c8d8f102c37946b19c121c8c31ec26916f50ebe35286c70c7a0ebc36c86750d621bfc1df8df70e2d1ac6154843505463484358872305a20dc4139870f0cb2183c2c685910e160c1438b83210a0610746e2470f84d23672385c01505a2103c19182e68e0f00642df8415073518f61de83af875e19d22e3c5e90b8e24aa1d7c6a50c7a0ebc39184f91522340c25a868f0cb20884101826d0ad90ebe35286c704d2314415486d883af0f4c0eb427384e60eba174c01505a60d8c17446f380320efc1cd46a58d4a1c3c5b88cfd09a6133c379841f0e0e13d46ff87130e1610b40fb8d4a96e31a9412e870e8dc7104c5f78bcd07391a9600a82551b221a9420b8b710dc53646371825508320a8c379839d0b6617fc6c8439d803212341ce4d9197de1324379836305461a925b8c36305a613245b882e89aff054c17682a497f30dc467f44f781c63762121c1071bba02d405b80a9023635fc27b82830502090c10881e3056636445a344f78236377405a80b7009a35fc27b847508422fe41524ddd820e37dc6ee8c451c2f08bc1064ddd87a6003c69e8b48875f05941d741b7927206dc5364d7f888235fa038c07105b50ebe1d785c71b3905c6227844702e1376e071834305fe376a5edc41917b5137625c84dc8b5b12e42d6435b89320d6a694c4131a5133a61348ce8876b10041da449f84da127a676c17919d91f4e04a8cb488cf10b43e9407d812601f208cc11908cd345e2108ddc855b0aec1564c8f897a323a64cc41119312d5e1348d168003038c000400981ba02f41a2800916ad354e12a8d529c2b295c1458ac697e736dc5f98c169c270fec1fe83189c23108c6664e0f81d603a42554a1194160bfc5084e0d85960a8c1ef400b865a2ea418b800b18e92f6e0d2825317b61312705c0eb028933de00a8cf68b0f02546f540098a4e161c03f80090555034605e80d09b930dc43c04d7185920cf2621c4111ae12bd600c8c4294a715e45d885090c0a0d7c1f584c894a3140c6e4496194a6258417f8a50952313e4428499d933a2bd40e78a909c1313e42fe4e07953e24dc0dd8a6a83a306a40e84e0589d20fec2664e0382ca0eba700c24d1bff13fc267488b887e222a291c3030a452ee613481f7177234c26fec42d08b137ee2168b7487a30f446fb4513803e144a6fcc42d16ea2db46984df78a0612ca6fac2d306c630426f9c269044e) (ReplayFast.packedGroup 6 0x6086837901fa0e2416480d70282138c118820f0df62d1c1588185000205cc0a786c70192291c4af8927149a14bc1608b4e82e727244a3830313810006000895f124e26b466d89ec800300040a7c0e501922d541d64001937627144de89191342270410a809b000103d60848083071213941bc837501aa327c63384470896117c22c80c108ba031c6248529042614cc1188a9301a22a52041c2c90d61013612b81fb1a720804055844f161e0e2402680b109ca0dd408681b90e4a040c6c383ff002205cc0f44049936e26ac4d9899f135e060c27b402d88a600d411e825d0a0a095c0fb80510092036c590802d021a03d410480f107ba0a941ca83a507f6156c081805700d6053c1c484ef006235c413e80c905f20724294852b1196151c04183ad12bd053e1bf817509ca053c064852f0a5612c42a383ac829f26ec4dc89bf1232251c391814f02f22eea2adcb0f06f20e242778d7118160be401880c90a5214ac4658547075a257c66e89268063272c4dc89c9138a24644d089ad0032060c16083410136007c01843dd821a114c282803503ee10bc081806b07b9148e206845b0bae2ccc2838bef1a4e12245ed887e8963297c4af8927146e2d3a1eec2dd09620e2419681b907b912c61bf81751a46119c06485290a5614cc2a3812b028a028c04a896e88cf27144e185b71342251c6ed89c0885f0b740868b0f06f203f41c4832d037202341eec129019214a429585330a8e04ac1d6c1450136025448a412b948e27b40688a428253272448c89470a46270207ac453006a08f4016810d1642036c021805104ba141412b81f7041e03d409482a502ba004c07e80d88253093416e82a30566058469183b90022040c5878379025604a41c4890b064210bc03b80c90a6215f41d68367081a116c2eb8b330a0e2fbc26c883717be21fa03bc9bd172226fa016c4531642014412e850504ae093401a81f700e604241ee8221041203c403b8c5b054a111c1d283fb081200b41c484ef0642097c14b85830abe176c22d83f31a6500b61bf84e506f20dd401681b90896117c22c80c108ce11764e286b51ba2270203bc4531642010c028850503ee0bc403b838900261394270837906ea319c17681b90356112c22f845908ba119e624826104ce1ca222ec2dd14c627144a389c118a6376a22cc9a113da161c4a8444b943626a451289eb18a6335a223ca4d139625d42c38a2a87bb1a7c07a838906f2036211ec115021e0844032823d07420e7e1cf804d053e2ffa1d0c00f008200fc1518bfe873f0154009807902ba0a9211ec10f022a0194108820d0d5a01443708388806b0e7c0fb8453006a12c40ce822f047a176406b84a31572273436e80e70a6216940a5835516960ae4556423d873e00d411780d70962128c0fb8453074207ec1cf8035033a114c0fb84b1045e0b2c387825704790e8655c8a4f139a03ac36e871d0a6200942d28de70b7202b455b423d87160e3c5d386b1047a1c7201ac2cb0a42083c1d08d3d001e0ccc01a40219442289c50f89a9144a27ac492802102fa02f447f43338292052c02a4035841e0e8469e81530022003c165852108a60f741598cc111ba111c0fd803500aa0ccc03c80bb071208f6098810c806b03d40248453073e23741078cc107420acc165852107ba34f40088153088e07ec0198157041a097412683bd03ee09fc06c86190372119c0468c89047a0434039844b006a116422e826308bf26fc520858712d9117612687f71b7e1ed222cca2314360a2c510444b881a177c22c423d849a03dc0848c75064211742eb85d51666141c2ad844b006a08f43fb8b570f6900d644a87c9006a2012225c40d0e062f6c62187c0888f112c1dd82ed193e04342288102873f1f3c0ce8c2b073e1f3c376845304ae111c0ce838f059632041f182a30e150e7e22987cf073e111e0ce8b2c873f1bb412e84530a0a111c12b824d0f9e067411083bd03ee1bcc165810d07c60e7c3928379071231f4190825f052e160c2ed845d88be0f9422e46ed88a61bb23e7c45318de083a391c9bb039e251a38ec977149e273404a86a28e2f2ab44e689f919a62b0a389c977149e27342c38a2c8e1f0b2c08a82110742301c01f844b1afd1ac605986b08e170e2c1c78d4d1ae20ddc22487251a0e0432383c04304611c0e5f7848d18ad0a360f5828c8dff112c550428d98020a441468a548df722fc61380128def039436346f3833a0b2c5968d2b088e0a8c1cf8d4d1a0d025e04b89628ddb31bc10846e987c222fc02a46e380560b0c02a45d193ce038c15e8351064e0d0c17c8c9f13b90ece0ca8210810b00ac1618c9f00aa02ec0358085020505d60ba8b4c826304c42e84175831e0124117850506ea13841bc84e503722f3c1d98bf702e91b861048043045e004c34d850502ba13846bf46cd80521b3236ec0c918e2039c50a46d98a4e02044a48cc7128913de00f84f68d9b004c0a882108d8f039c06e89ee8d7b037c07589a48d6b0b0415d89d88d63334467946ad822a043c0328cf28d53008c6f446a381ca35b4064469f84ba083c05984b705e20bbc2828d71089a341a34dcd6319fa0a9234bc2150ce11a2640b88b88313018407d401d804200744ae4185830a06240c3817b150106260c28a7502fe2a620c2c17d0312061453e466d831235ca334c0df01ba)) (q (ReplayFast.packedGroup 6 0x1ac294852f0a6215542d2803700762ad45528c8514f100ee2c4832705c6014c55e817f14f500de01b809f06aa2aba017c9191262248c1a9892c8043041c031804d009e01ac297851d0042082402d8cdf00ae014c171802f00762af457a8a68804301ac297851d041e0acc0c280210a26019c66f402d828e328401a81f702ee01940838063009a01ac297851d0092063c0ca8d23009e016c66f802d00cf014c4f9405b943a28ac4f58cc7144d014e01682e313ed0126035852f0a3a014c107818b02be348c01082a5009e25aa018c001001202a40858c5b00620a7c0244057956a299c4f98cc7155d013e04f804f144900b600b80dd0a260c94016404f80b600dc04f8ab113e62a946358ab280972adc6708abe803b000400480a908a602b4100401180222c5c15d8afe80230afc15b8b0c8013000422980110bb2002400e82c91781007605b8149070a0e0437181f70e2d0026229800100221764025803503ee013c089820d022e03cc00e806700ee01ac29785310a3a1694037814b0dc600241c18056801333bc0048ab513e62abc5598aa50582189a03bc067138a270c4e3894701ea0af41718cf1058606e428f82f90b3101be4b8896f12ea254415e80e70a260f2c2dc401d923224d44978931003a01ac15f80e707962d4a033c093013e25ba004ccf106460c944fb8aa700122aea027c453000200442ec804b006a07dc0838149028e052c3718ca101ea01ac297851d00c6019c4ad896f12e60b8c02740678a5214cc049806713e62abc0688aa480c724dc1c1806280d731c406480e713e9019e02c852f0a3a01d429488cb19e20c8c62a8a288023000400880ad00a600d40fb8147070a0e04650806b041e062c033404d938a26a44d089cb009a2722035c053031e019e667871680c7249449a89311266248c026c2c10b39004603281770096000401a81f708a6097412b8107015a051c650801d00c600442d989cd017e031c297851d00ad00460bb80ad003a014c1c1850509aa004402680bf018e14bc28e804f05ba0a940af83a5041e0fec1ff818f1b7a13ba031c22d096d007600e891880af25dc55b8cf1157d013e677839b12dd007648a8935125e248c04c801c809b256c51589eb144a2494049801c809700c400080af0216052402482a1053e320c01f404980aa3344007807b054600fa018c00102160192016cab50d522a9200ec2bf0a25006613d8140802326a44e389c3128e0dcc4e44003948a314c4b74001806a07dc2298001096e08b4117801d0412095c06b84b3094634840018019021a004406b802d010a03d40a780bb14722932016c0d706fe00b40a78a4713da292c1a08cbe805b268433480308033020c0848019004a029c62d829f00a90066223802d0502112c22c845f003e19a400c8ce9189100664e289c313720b04629801903062efa016c38906ee04ec2258c9f04fe11640e480c108ba031c294852b119614cc2a3812b19221f4c06d40038412095c0fd8d39040202ac2dd81c907120104048810d00060df408182f900ae00b43518a5f0d8e0324294853111961694040835512c900b601689171362250c67589b4805b1af40a285450a9600b446586d900fe2502001c10d071203f41bb8013193e05b400180490d46297c36380c90a5e14c428e85a506aa29844b2892919e22972024c04b14be0122025c6bd028a151c2a48bc50b4200b435a835513be279448e8cf1129100b62a585890a9216844f189a7124227a417185d080030004056806503ee012c1c7838b005a0434687871c805b0424016404b8002019412b825d009600d40fb84530a0a018c086804d00d6040c587812f1ab60232026c45303ee00d4000806504ba1414031810d015a095c1268177009e019c06a810300de04a41c48077031e01342718dbc809b07dc01a8001015a114c032825d0a0a018c027806701aa093412b810d020605dc094838900ee08240c78d23009a012c0298d5b029e0cf436383dc809b01344e54077864203dc2298505015a083c0af82ef1a1210a4271844f0a4601dc0a78d55148104a61bf8375193e02ec07ac9c71386246417184668177053c52f895f13da29142894067821a02b4027804b008a014c1bc80fd0712004c0ad820f031e035c69181551a1a0cf416e842f0dee04a2031c06718ce018c679838880cf019408480ad04ae013c02584470176035407a838919e60bc434f80671ae2063c5ea844d1b7903d61bf8375193e112c22c86690182117406385290a5614cc2a3812b028a161c06dc0a312dd02ee1bc80d7027902b60c98199041d01961d9820c803b04540878211074201941cf4001803a00040fb845307160e3c356808304ae043469c81310e39007600081f708a600745908a4f139a24dc04d86a2809b26ec4dc89c5123226844d689c10d6a05e400c809b09ed00760fb8453003a0424590802d871e33cc0318712803b036c0fb84530d5a083410880f1197a293c4e68ab70dba14b42c54001806a07dc229823d04ba095c282802d009a03d40868001002300940988389015a0b2402a400183ee00d4229823d04ba1414016804d01ea043412b800101aa040c0088389017613843928cd105420a7c21340118022114c282837f059233440488231041e0bbc392817109c601dc0a78017003a291c4f68a4d147e292c36383410b45) (q (ReplayFast.packedGroup 6 0x20243e68897044e093c24f424986f209e45488c7d1136225c11b8d03170a20243e68425113108de12482371af6212a124c2490586212a124c2790492096c67d42c3846e13cc44c8d59101108de44e8487101107f627c87fe82f318142c286010abe06fc6068296824711d43d140f589322f8c1b68346809b32640ab8c2e80430fec21184cb10f60842005c00b06ee0084591873b00160ddc01081fd01ea0a8c11b400b809a00841a98147195e002a07ac04d004211341ba808d09da0d4c0918cae809b008407a81fd1646013400087f081eb0cb41ba8c95073d01361968c7f004207f402682a302f2095407a417980021fca07ac0010f8a1f7c3f387d717de2fec2fc80f71a2900860108d1d09f6140c15180f50fd61f743f687d50fd20db454e85f9164a2e4c3d840f580420b5c17b8073082a05e412a8bef014a18041de855f01ea07ac0e1819f1a0905e601088e705ae0bdc68e8443084201343e48d0500d206bc009402180420b0c0bc873a858701341518d1f09ea2e843e287cb0f7e1ef41b687c117e61f1a010c2a3004238240bc82378e621cdc12a84190e661cf4397848d046d0086260832d05ae14141ba808d062a13042828c4f06ea31f401080010e6d00861ba81230711002e151832d05ae002c18d899b0586100c0104179865a05e211bc42d09320db423c404d865a01340bcc3771acd01360bc873b046e0cb40268b2300e613d439e81c10e6d08de0bc8d1d0e7505e624e873105460b5c0bc873705ee239c6578b7306d21cf425f82530e661cbc1c8848d17de12642fc8517164a34542b18237085505e624e81790e79127615182d71c12023465782f70e6e094c39c8489056618042df8c170e6512460718c4683c70ffc0f144758f060db43c6443799fe124467f809706da1dca063c0c708e90d1620e820908dd053e132814e8563094415842f585ea0d1421b4491812e1dd2233c421194d04c609888ee8857117c26d43ad901e021c42943ab91d620b4043887281570eb424883aa80db17c4055806c875710ac1d5445f891e12643c2417f86da05fa10bc217062d08ee128823a88bb09442b941c1849e07020c9c0eb0325039607280c888b30dc41b686ba8417065c105445783ee2922225c84504c2224a223c41d084231cc2878476863b11dc18e847487ff0ffc5ee43118fee0c443e4432986a22ef4194406380c60bf4180898486e709941b9443795ba0d0c50043d784d60f5c5938d98885f12ec21d81a10b99001620e8004868b0cfc1a289fe884f109c1b7836d115d109e45b8371118d10961e1822704ce34d423f856c883f089c133829687fb09ac13487ae80630a8c01843f984ce10dc5f843f583da06840df42f7866a108417b43dd888a14521ebc26b17490f561b08b3b170d0f2e0d081c28767089c3fc43ad981e35aa1d0cbc717910e7e63a8c4f175100c601888f687331224253437384d61eaa1a9c32d07190c9624483e684770994529823b16b63592188c7b5010e1fd2186c81f1189035e2bb80d685eb2b54569834113f90bc644d808710110bbe6a0845685bf0b542d585f685772b7c501834115c50ad610183f50b1d0ace20c84c48563089c24f42ad85aa16a2146c1ad03f109f670a8ad0847b0ff4200846e842f22a46ef4213818e07e2104c3d707aa01520eec41f09a1075e2c48b60836f12346c5419381d2037c4fd418f9632285c1a18b0683170b54652405f8b82135a02ec05f00ba0fe20c2c48b0307123c64584a8828305043d2417f885a36d41b04179881a10b46b74175883235ba0b9c5fb0c1605c659985070939035611780d48167118423280b31a0d05b6246847882b70b542d48dce82ab2cdc68b414f84d21ff2096c461025905361fe840108e905063af80870e9d04ee1138398826320cc0658878825f15c444780cb108104b6232840682572c2c58f83a9151d04a621c8b00823323b441888f08207243c44a80cb108d03f6012802b062d03d62108d9e81b72cf406bc2630fc50356116805481a32de426385f90b4e179a036c06d038d031e0ea81dd080d02ee17c8bf88153011438340a7897a360a052c4130e05027620782de812f0dbc6e4408d86ea2412045c50303ad022604a8144810b026c67b4081941628641d489f080ff2da45b68dfc80c7018c57c4077836e242447a406f813202944bb406b813a027c55b405780ae2a2a033c40d16de349a031c3031319016e181852480af085450740538c6e0594311402d885610c439a4003800600b2027c217042a2b22004c28d0011013616b842505ed012e256847b095d0126674873f04ca1d4201dccd1020500de22781e2806b34fc56040318eb20bd447940038142000a016c02d000500be051809512f100b60528096804328ec6f6401d825a28b2004ca4f153e0a3c54d4001803a0004004802503ee0b241868385028e0e041998ca1015a1c5a00ec001001202a4012803503ee114c00e8021116605240a38387006232841888937005e0154150829f084e00b408c887711ae04c2016c9cd00d614bc28e802d126d00be0fb8035139a01ac297851d00ca041c016c04b0b65008600e8001001202a4012803503ee05240a38383194200c401680550dc60ad415080211baa083401f808901161b340a681c905f208c4251802f006e27144d089cb137627041a182ac806f) (ReplayFast.packedGroup 6 0x646000870881030094015831700c604740218041008a13ec02384f90dd202040dd8389028e18e41e1863a8103010c020804500c613ec02384f90dd200940158317023a02040c88303060206d40df802b06822bda0c8c0430082011403184fb008e13e4374802500560c5c08e808103220bf40ea834113050756012802b062e018c08e80430082011427d804709f21ba40c882fd131206fe36a83c30dad06460158029004a06d44b483a9130102060158029004a009c040819106060bf44aa4191805600940138a090602254a08ec4fb00021b0a031c0630712051c31740638322087412e81d500560094013836b037e018c1b1838913260d0c08e825505e909760ea825d0e4d09fe445871084bb0dbc16a8025004e1b6c495860b0c822ddc0a38dd306c108760c8821d0ddd08ae1548710843b075437886cf06e218cc0128027028e04f407b80ff08ba1a1a0eac02500560c5c1c481c1828e18b20ddc02b004a2c244cc82ff162506d6015802515fa0c0c4c74197808e097434d419189fe140427a802500560c5c0218041008a011c1c48147032237bc32141918c5e18e4012802b062e18b4020802b004a009c022804700c6264c0df834315f60c8c08e8cfd07c62c2422a8201155104760158afb004a261c071810b023a24f405e823480df114c0208045039207c4037406380c626420c4c3cd1ab904fe09f8137826e03c20bfc3c1180a08842bd413f89f6051c6eb40f19b120004078813f111a20fc704857118062f5a09fc0f1000204fc3e288011c121fba09fc001027e38242b881470832122444180f7021a01cc59c413f80021ecc70484870ae103c613c837b01fe051c09f810d01e2316a082ca59020a24ea0bac43902e904861548aea81e30dd454b40ed8aee183c24140df84c21d6a042c42d04ca02145ba40b785a605fa057c94f0056262c0138959197e0d0c4ca406f83fe0072035c53b0a66169406f403987fa35d200ec01d1572039c4e6401d9572273403589f9007203c40378a4f0716070465d80bf003901be01c80af15862afc03589f9022e28b463680bf06ae14a429e8c09023e01ba057c06b13f204846048039819201ac4fc852b0a8e00e4527838b0382051201cca9b007224dc29885a501da2b14297855300d627e407780af016e0b345e08191032e29fc5358cc3072a342a05bc06b13f203bc671838680df06244bb40398a621694076852b0a8e15f4297855300de02dc01c809b01260d4452789770702339c561833f155902de56282cd157e01cc03589f9028a293c0778381016e2f040da81911586065c5168a7f06ae29ac1b28cc3037602920dac2cd1782065c08381b480df14bc28e8abf00d627e455b838f070e0b8c077839b003901ae0ea89cd00d628b406e80c1043a2adc062852911962ae41c382bd198a0d0c5568cb9193e25dc03783a280d7273455f821d156e01ac4bb80dd017a08aa035c21d156e041443b893705f201ac4e680dd017a09fc55682b7157e0b8c1938d7d018909fe10e887706260e1a115c22b046b3104678422b820a24da10ec38115862ae41a08491139907561c5838f15720b1455689cd068612420e0c0a30136025455b8937026a25da072cb9d0a5e03920dfca1112ad04e621883c305de087209bc4f5168902c600085708067140c0198147154500ce0198df707b20f6c19a8503071e0e1c19988e706f900ce5ec8503088214540198df707b602c40fc81d505d900ce6fb83d907b60ef4281833508ce10845518d5705ee050c0a681eb026e23ec5ec80331786097c110824302260934316862f0c6e17a42e58585052904de2818335070e10846ab8aa3028e0df2092c0a31aed04764ed891f13c237044a540f9889e13a206fc54506a200e40a2407d80fa2834090813714b60a24574407d80fa14d429c853f0a4e037c52d828915d22c34099813909ca28c44c480c100c21f4c07c81c9046609fa06fc07d0a6a14fc093811d024a2ba45188989046a030403080f880fb070456581bf127e01f452d8127023a04945748a31131208d414380c101260ebc55585430a4e32d40e48b1080fb06fc49f828901be2ba409c89890456072403e422b81be0a245748133146203040df893f0272262414783af0a7e151c04441bf837e296c144828515d204cc09c8a31045626220dfc127023a04945748a31131201840df8b02850b0a245748133027228c44c480950fa6232c2a28e0b160508ae0e08acb03920a3c1158a5b05222aac1428b0d0162066457e846d03fd0a1603080c1050a03e2147c233046a2ba458684e504fd0a1604c85410a8614fc29b85270a8e32d462a8301161208ac6488a5a8457049c5748267196627720e0c28f050a296c0938ae8837f042c56b89dd046a31b405f887083530cc41ba838c831b383c1158298813b10641598d25037d021604e808481af09440d4818d08fa11fc64780d6809b157c2ed804c81d30004074825b1bc2096407f876a81d30c6c0008d1d05e208dc24c88a106da136c3058b3317be203a042c42d0822093c0d281c103ee30a464c829708b60a6c0c082bf01d2021218dcd1d062b000442942f184d2099413587f904b61d046a187ac846f1d9434e8237113e36cc42582f10002158c44c42c3828e36a2124cb8317dd08de11b889b09f22d1211bc24910960de411b8d0309ce))))) (q (q (q (ReplayFast.packedGroup 6 0x8c405440ab804a02bc021802b008a1b5c35c82310cce02a611380ce80af004400180fd00ae02a41ba80e90e4102a6001801100ae0094015821711ce0f4c04086b70de21c1424684c281030dd407e405781fa079c1ba87268023000c040801101fa079c05588e70886015c12f80c080af1bac3578b6b17560efa008c00303ce004200dc00303cd00460408003004a02bc12f8029004e03245c3860f0c1a182c2de80d3015203d4008801b05fe284c54682150cf1006e0158029004e015c33c4011891e141c2df84390976000c01280af04be00ac014802702c200441de839901c20bfc15e89131516015c0be866f0c2e104c00d40e1805600a40138aff14262a341a18dcc802310e425d802b0052009c0088dc70d4a1bd41c8841305d2006c50986971519006e01280af005600a400d802701320bfc17d8a0f1516015c2e780e1039a05aa0b0c4890976000c01280af005600a40228047074e0f7c0c1819115fe0bec159802b0052003c022841902c235a40d982aa83230bfc1d48a8c8307314417f8b1681eb000c04080a901ea1c7a069c0810006034c095c71f025602a60158025015202ba095c2270cf1034e001830b0102034c38684890256089c338412b883a10e401280af008200ac0c180cf077a11dc23784451a9d034e0408003004a02bc01580d301ea02a605480ce81eb0204110817511ba1a32069c41d04be02040018025015e010402284890256034c0e480f503f20ef400e81cb172d04ae21c8183077a03d2069c00304be10741858395004a02bc01380f5077a31445cb82ff1426085409580d314e104ae661854d19d903d6020804508ee08f410940cf959e0bfc56640c984be1b1436480c1850e30fa040c25f000600ac01480251116030418b807716162a3c04086c10752183c09585bf07a61afc0f386c9091a104c1cb40c1806600ac0018025008e030410b83d30549030626a800306fa051c1c7408197562e1c360407d8c7618a4598863280c7259c54282ff150d00be0148025088a07a2001c063010201f40c880c1019e000c2b885010e3d000e06080630056009400183771c26333432040038182033c0178003044e19e42808672805f1b2428086c280070204031836900fa2eac30685bd0322183c2e483a7070600940228047005e17742f4804b054e03d407583510b3e14ac06488bb000602544a6846907c103d6021802b004a01141188960805f0204031807d0182033c07a81910706010c02283c7078a08c4015801b004a009c4b08193005e31a207ac61f0a021872067c0c100c6020403e819106d22eac30785db019e0f0c6fd40cf8e3e384464e86fc8183018c040807d0322130426a87c300c6020403e83691756030406786b906d21b5436788e716d61a72067c0c100c6020403e8433019e37d435d83770c65033e031807d09aa033c1be863911ce18a2067c0c100c6020403e819106d22eac3058507005600944448a9d0d890306040806306d201f45d5860b16ee18342cd860f0b2210cc24b81d50a1a0b540dd85c7055231841b0834b01ea0c1c15f80c101c6026419585950b2614dc46580cf04e632d20ddc07d00c602040c886d700c602040dd807c83ab064437581bb86d20a1c5d5419186d22eac30584ff0a06000438c850716ee0da437386090d560a8c27886f881570ddc320407d8102018c03e80ab09f206fa055c063015606440dac1970e4d064627a83790c8102ae040806300fa0e0c0c884e506ea0de431d8045074e011c1f08639091200ac1e1862f0c5a0aa40558a5b05162ba20c8c4c10102018c282807d8a0213ec28187270e4203a436f86f10d961c842448bed06fa1adc15182a90e420e9c0158045008e0f7c3828c250782104c2e2807d0a0e1362074c369036902060318369010203a428084fb0a06064436587210e4e06d647381b48323140c280802b00520874360870d0e22239c24486e50da22ecc35340e98102018c1b480e909f213fc0c881bb0d820ddc31b41bb805600a437f83bb077211241de86c30d92192c1358d0116da221a0c8c02b00521b2c38a8449077503a6040806306d200ac0148025008a011c0c888bf01d21b2c390831908921bc435b83b719122cc433d87271b76032c34a40e980c600ac01481bb01d21b1438f8571089210b40ea83b681d3003400780e9107a09761bb863881d300ac01280e90632358c36440e986d236dc30785db01d21b246fd83c91c221afa074c369005600a422483b7077a097407486b284bb36dc30785db081e07dc6fe41bb917e2e3a0c8c02b004a1b041ba8e13199a2e3c388408180c606ec040825d0e1a140c0c8425d8e2a0da4469860b0a0e0a2412e85010e120f2470886f485130da4469860f0bb60a2438885011ac6333438486a70812357a144c36911a60a1e30582858a0e2a7212eca9d0e2106ee01580290376087621f83ba830b1c9c33c87010872089c0c241bb80c60da40dd821d117e011402385051c220f8a10ec02b00520ee20eac571008a011c1de83e31b761a340ef85d51bf506ee45f802b005213fc28186ff07760ee421483bd079e06ec0dfc0010e3506ee0dd81bf0caa37e432241bf84d62e1c30785db1a0219cc37c849b091a365a0ddc7190e0219e4134865b0816126c0f8807e836b1adc59886f0810322fc1bc863680c7018c45f84fb0102) (ReplayFast.packedGroup 6 0xcc431c401981ee00140018d3b01fe097c00c86870d0212641ad8c9b085a19fc198868a803303dc69d825f0062006c5d886050af2142400280030056009400c8beb066a00b437786a1082e265a016c35d0059006600d8bb10c0a001400c86ef0dce09446f8401989be006200dcbb10c2600141c584ff0a0200d400d86d503ca1b5a01ac6eb03ca1b9a018cd3b04be30a2016c23b0d91006e24c8c20803308ec36d40058006010c0208025004e0114023800500320dfc1c2802d0d6e006c3218d3b027a1bc412f80f701fe0b4c1af86950b5e14245d88603187606d2016c01900060cd40df401b80321adc37883630369006600d80050006009401384f509f20dfc1c2802d003201ba016c041008a001400d84fb03fe000c1bf84f909ea22fc1908047005a03c408e833d0062015c322403180621a2c0f7865f084a1a32018c03103e21c643848673056215c2018c045008e0f840158025006a00c412880370e1207443394037881a035c01b402d8c72189401686410c761884128848903e2019a02bc65b0c8e195c192864c806f1b94335864f02721baa00dc005008a13e4021823111b900160208029008a001445f803700ae018c00d81ff04ae01f438c87090ce619540b2825503da29da03ec041008a07fc03e401b84ee006a031c03700ae0104022820100c601f438c4063917e000438486730d1610640d28bdf0aee2ec42b2860507f22a7432a85711a06382431680a70dcd015e47d8003066a0cc401b80631656015a031c03700c601be320863b0c4618bc192862480c7000c19a8b5d0a1e000a02bc8bf0c8218b431b86330c4218a431784b9086a0e4c0d0841b06c60b7a01bcdab008201141008057005600a4012837519aa343409f84cf006e2f4202bcdab000601040238b230679014e18f833c802300ac0148010800b000c0df83350d6e001436f802f06c61bc2002c72703ce0012027c6e505521aea017c02b004e063a008c3cd1b8d0016027871a8007000c0028011005e013e0208045040201f2017c02f0d86097407e402f8e3619cc015802500ee02bc13480570c72049c1c74011800600140408011168a18b2008c011005e22fc02780010e121a2c31c827b0caa142c339404f968a18ba008c053002203e431040118102004445f802b00c6013c31781210c6d013e0408664805f004445f802f009e006c42880810c42018e316806302ca18da027c02f117e09dc03787090caa0594006800f0156013a037c27700de09e4310402f8ce600bc13b806f0c8900be0548672802300bc00882670ce50046008825f0153006c064807d83ee0072017c25f0022006c4288620803710142cb8d94802322fc0158025008a011c008801b098201f425183e1005e195432983c3015e2c3458b82ff0c4203c4325402f808a22fc023807d09460f8401280a9005e02bc0e780aa8153098c345407d8022097c03e862103fa195a03ec26304be13ac1bc8624809f20f407e837b0c7100be45f804f07861b040178636809f097c0148025133900be1bd80fc8037004400d864700de1a2a00dc0110036098c32d401b84be3812008c25f008200a4012804504020782002c0030056009400280110036013c05482dd018233645c2802f00fa10146ef86b90d8a1994192867e80fb0da4067837b00f9033e332864b04da19fa017c04519b222fc0238441005e0c72060c02b004a03042218ddf09fa1014064c041008a07e2060c6cb04d6192c2028597019102a60278011000a02a406086cb0d321084135864b080a03265ca82650cfd0306015802511ce377c35b840504d61922054c00500062e1405488e706f618a2054c0030022014c316404f800a000c576802b15d60adc01280af0132009c503801108a62bbc1a180e30651006e00880050006079c012802b0d92377c202801b0d9200940158ddf080a196c33c80291512009c503804300560114027816504fe08c2031c02b00520094031401b8cb6099c33c401181820014001802b004a02bc02b801b080a165c5ca801119b202a426686928023000c0608010803700ac0018005004a02bc02b80ab039e030400d865a8183001400180ab004a02bc0158057039e033c31080c1089e10142cb8d9519b20324311862517ae18ea067c02b004a01dc1bc8025015e00ac02b81471b8603fc06786870d2a1434551867c819f0994130867a8183010c0208045008e190c31084050b2e2e54132862480af2bb417f8aea805f0104022828d005e07e2029c379028e0e32002c003000a00ac012836900ee0c5c0e0838c800b000c02b8053000a079c364400580a6000c0028011803604aa002c0030022014c0548441000a011c01982a48153000c0f3872680a700440218041008a011c0608643018202a402b80030882001431680530c6a123410d8622819300a401281eb0396078c310405380a609dc312405381561104002802b1116014c328848d00661924261864e818323ec05480570022000c36580c1088a09d4002867b0d2a317438240c1800602ac015888b0cb902ae01280af005600a454582ff151902a600880a90086010402280470c8600ac00180250022015c05486cb00ee049c00187210de22cc455186b68153000c02b80ab01521b14244862d04f219941f3867e8153000c012802b00ee0de431d8623004a02bc021802b008a)) (q (ReplayFast.packedGroup 6 0xde42b8809b1b0a1fc204dc22717ca2cf42bf8c2c813313e427a84fb005a00042b8888d1002089c2448885009e2c3c3ad402d805a13e4049c2571a5900b6049809909f230dc12081af11ba04546a6802d17f90266123809384f209dc27d84f509f200042b8874b0e6e15bc3d04071804e2082021c26b0876365a013c001106a347441c8749004e0de441d83771032000441a892b005e182c1428836804f20ac3a48001106a009c47d883a804f000441a802706da1d240a38001106a010c41b8b310912203419a842100e220646ab845100e62ce43d84071850e24aa021c5030715009e68e8838801b057c150801080130e3c002c025004e0024002800d0715009e01283390062024c04e824b162a010c1054009813234b463d809b004a02640048d4d066a2ffa012c025066a0e1407f80b3022100960028c2308c21194684833506620b6c013812c801b0cc41be4005801a009401384fb173201c40028463088d01c61848070813b2d240ca820c813702e4049828c8133385c015822d0419024e0cc82ae80cb095c46e806518560e22048c41502d9020613782030936155a03ec499076217e426483e507d63042037c4fb173501ae27d851480cf066c19d81f880c7126c60c403d84a22d8a01dc2330741005e24d8016805313ec0d4401784de0ad2003c0071406274c06e80bd15be00a400b8a5700ce0aec035897a802f00a40488adf000e280c01d82bb06862b6400b897d192e33940894017800e00ec15d8017005300a401dc007140632fc4e9402995be001c50189d3017a007c15d834315b200a466580628053001c50189d3017a037406285310b4a2b7c1a18ad9057600f41aa806f14ae00a45638daf02fa2d44541402982ee03cc0148ae5030e2a7c05a86e2805303cc0038a0313a602f406e803b058e2b6c65b802912fa24e411a8ae080df001c5018cd713a5019e051809515b625f418780a10136025454f893912fa316c65682eb05e6071a003c067000e0e2a033cca1022e28bc0038ae3023e25f44e980bf15be039c03080c50a5214f407d835715c1001e00380ef19c5005e04c838115b5001e6dc807d15b232e403e8ad915be019c52b806f000e005a03ecadf0572295c011806f13a6005c3cf8deb145d005e4e98adf14ae005c5638293153e03ac0728ac702fa06045418a6d02a205bc13e406f8146026c04a8adb127204d44be4067857a018e1628ada80b733d4287401b8336006a02cc34918d1015e13281a5049e369a02ac2d711ad014e24480b0809f00043e2804f0f9613ec029404f809e00043e28d1d0f9212243de84930f7e2ecc3dc800b0f76307442f4053968a1ca2027c7c7005e00043e24047859e32aa022c253034a0272021c3ff00762c52020c47f08f6093c649400380060d1201dc003040900de0018208806b000c06a403180060cca017c0030ac500b600181668057000c5e5402980063322013c003183d009600181b08037000c5d140138006004a008c00300a9003627d8257001a110428a400d80662e2c6a88d4904190016220840680070014001800d0662006c22c801b0022000c00683350662009434c802706fe00bc1b186ba804f1aec1b18b311636140c3624025800a006c495860d0b7a12640088003001a0cd4190802b0052009c35082d518c21a9c4458dc70cc600943574027800a24ac30685bd0c1e164421c849900060cc4190802b00520b442868305009e222c6e3866b0dd600961de82271a21006e0088003001a0cd419880050d7208dc28686ce8023000c0068331032e0014364801b0022126436d401b86e21b6a008c003001a0cd40cb86b306621b24168800508721354190802b0052135c3078591060a006c38f86db004e371c00883bd0309006e015888b004e1b6a006c19700021c6400680050ce61b9c2ae8d2906c61be415186aa801b0004002800d09aa1a2c1618c388033051c087400d8036003400c8501000601040238d6300a6333200cc0030082011c1c5810709a207745948052801b0064006802d01ee001436786b906de009407f862e805b000c19686db0d9e003e1b18236801b006407b8005000600b407f800d06620cb400786ef0e3202dc359400f8c660d8c00086aa801b00b407f801901ee001426a8003001a003c21b864100621aec1b18699066a000441e4031800a24ac307860b0bb62ddc01883610c6500c6002843900060c841f582d505a21a8419a8b650dcd00b600d8005093203dc001804300820114023803b028e34ec12f802d06620cb4018836d09b6182c5bb836105a61acc22e867c80630004373402d88b200b200dc0f7000a0da400d837701fe00c4012802d806a099422e86ef005a1b2201ac687031619fa018c00306fe22ca016c2ad1b39006e00d8018804f08ac36440258d02117436d401b80060dfc00284d5008601040228047007618cc5c4864106c618a4196837c8033006407b8005003618cc1bb80ff0d761a1c3678265168630a200dc00300320dfc013800300320dfc1bb813301fe001400d800504ca2bca00cc0030032050c016802502360e14013c02f0c5d00960158025004e04144eb8af1140a2b9c4bf80590126016a016c005005a03fc13482650cbd006e33f85e50d0100660028019003600b6134862280370064319801901ee18bc002800309320d6c64d842d0c5a) (ReplayFast.packedGroup 6 0x3440594033818a00b4220803308420cd403785151946076c0468067009a07641da8e0c8167047c08980b309160e4459f40d1820e047c24980c504be03c40798113044e04f420d81a517be03442bb84350abe178c07740d1840612fc5ef836b05a215dc2ba85790b2215ac28482190bee058c0c480ef1ad20aa417083048127038c12a80e30f1a02dc06887a280d701ac000877880d7045c0498763022200b4062844100d62a8c12f81eb0546050c3bb825504920a6a088c0930ec6045c017877b09121dfc24781111b421cb42228255027e11cc0f582b30c0a16146f98742827f024c3b1811704aa0ef408b82a3014a1dda088c02f0ef604443058507160a045a088c255022d024e3b98117082e00bc3bd84890c56024c016877f04aa13142ff85f90c0a15ac2de8b250b0a1d0c080c4931b420954244863d04d20cdc61a8227172637cc012818d0582061c1a080a102d1024e08b802f0ef612243ba84c306d22e6421b407b8c0a184c5974065805a110465183bd04aa0292012c25510d100660128019020203fc04988dd00ca04546a6837d007e01ea02bc09300e9006600c8c388013140c004805717ea06b41218bfa80af051c61c8057020206bc00940f990ea224c1b78862807f084422182a31b1e00fc0a982ec81bf095c64340a7975e174a007c11100a6236c06f886d04e21f6405381751162232441387850102114400740a781be21b41288110812b0dd404a4053805a1e14413813f1162037c43681a5022210641288bdf043615dc246855f119e014c2f188c9014e234206fcdb30f090316062802d01f102763a580df01c602743ad41318e8a121c3aa40c5805a2d145ec80c500021e32062c001005a2ed46ad80e30e6e1e6c3bc8783072603142e28e030e95031616a843d09b902de3c683630ed502561988386811700b404a407584ae002202acc1b04aa07b45f040158ff2000411b805510aa005442783b300ea216405b8269189a07bc429848d109a0db45c9860d0b7a0cdc1de8ded19f1005603a8859072a02dc045801510a5022e098885501160312098c0b7083201d442c8489018a126c1348255183619845be8d970c02214c0f783f30852157c1e683311b01031605b813110aa12240624131805e0c52062c84900ea018c42c407580721d4a02ac02f10a500e60168b44800b0014098802f00e9001600280750072095c00287e503da031412a841900ae067c0bc8a9d005e23ba002c257018a350c03a800502b2229c210805504aa001c281837d00c905660628255082e06b45fd810104ae08440ab801302ba06dc471405780ae30da010c0210619040e01081028233008408c415180420c4201dc021007505060108140827b00846a9413980422d7a09ac021178d04ce010863e8133008404c412d80421962095c0210ced049e0108674824700844024121804220a208fc0210f0d047601087da82370084432411780421df2089c0210e9d044601088d8820f00843d241058042224207ec02110dd03ee010869081eb008434740f380421e42078c0210ebd03be010879c81d3008442140e780421fd2072c021121d038e01087a081c300843e840dd8042225206ac02111a9034e010883e819f008446040cd80421fc2064c0211219031e010888c818b008447840c3804223a2060c021120102fe010876e817b008445240b98042204205bc02110ad02ce0108798815f00843f5406f866a1104035819b00dd02ae3a2836d0e8d028e0108bc70205027e01087a8812b07ec04a409b84ca1d4a03fc88f17be210203ac00111d501061b680aa804710ec020401f8046007c1a5405d81be1d2a00ac41103ee126c134807f085a34c430785db1b360afc30985850c1a15ac2af82551a32017400a8bb9053611fc0d381a3044a088c051821f0a222f142a78075013501760fb8411085a12ec6fc8bb91a62126c13482250c1e18342b3855f0bb615ac23e847f002a34cc6cd821f013e0e7402e866d18f102ae1378d1b166a170a054c0610ec1025622b801c809b11140634021916613fc0168501009a0084000812e80c3032c3a8402180c20134280802d09fe096c6dd84d30812000446e88f9044217cc010890280c313fc28080b0809b13fc28080b1009a096c02680010a0200b412c8b9f01fe091412c825f01ee048c61f860b16ee1dac2b0878c809b0184026850100022e7c3ad809510e60db44354095875a20041348c3f0c162ddc43982d306c203dc00c40618996333202bcc7b0505013601680cb04ca069402b842d03ee0794646860f00e2013467e405784ca093c1f781a5005a032c119848f0a02015c5b3860f199a358c20483ad019a20b202bc501005a032c3a58233028e093c1f8882507560db4308836101ee368a020c24f091e2d9c3058b330472081c61480c30c1e159463281df0bd601040c6855907de07b40e985ef07ae01841148095028a15142a388cb0a7a153c62a80fb00ae323c28c8415013705640de404d8822093402640998a0a00b627c84f509f600b404c80010ae2026c3a580df0f42027624a8227040612241288325175a0fb42b485810bda087c10c818d052e0a6419b817b01421b4c6f2409b8ae2026c2438825105a026c2b8809d0bf22a7204ec0f1103615c4244836b05aa051c2d3836101ee04340398b39161e1eca04dc83f049e))) (q (q (ReplayFast.packedGroup 6 0x1224001876104aa1cfc1408049004a089c62c8297014200a403580790eae0db459886a3186601144ea40298012005c013802f00061d8412a8371087201a2013c00900aa000400c401b84aa07b400d81570c0a16142428296802f009c0008003805a002420c801700d6000c0144027800200240178035153a17e459e8b250196095401380ab16c5009e0178061006900260008008803300bc00c40098062009c0198257001100c601380330033006402b402782260134134849b026603c40138b690c1e182c309855f0bb62ccc2c28084804f013408980f1027a00c405280ef086636fa00bc027002d000e0018016806f00dc00b403f807e005a03ac075002d0026004801680af015c00b40a587a2005a02dc05b002d00a60148016813f0bdc00b409d888e005a04dccf9002d00be017801681330cec00b409788e6005a04acaa3002d00ae015801681272d6400b408f879a005a046c503002d022e22280168107108400b407f883a005a03ec335002d01e6198801680ef11dc00b406d805e000400b405d86d22e32029c36f02b500d602980b080630504026402584d2009200bc0351b6601dc01a806d028e00c400b805d111e2184435837706da09541c4807d065a0d8c00a405d806a01b40a3807906ee01dc1c4832d0642005c12a807f00ba22ac300858d05c901fe01a814700f20ddc03b8389065a005c03f823706c61574412407f84ca01dc00b836d02e501e60368031002e01dc461808d115e09940b9406d807200d6018806b00da1e0c03b82550f46005c1b6807d016e0a8c3ca8bef011e17e2018c095012600c401687a300ba17e459e8db300fd00c6049808b006236cc01a405d802e01dc6258bef013100d639b8d8d0f4500c60458093006215c404e8035111e340c02740358116024c0188571013a01dc243812f1a061eca018c093012a005c16a82f900ee020c3c1875b00ba036425984b5193e0b2c1b581a507d206740c78035006203dc05b80790219020e00b82d505f200e44478841011a051c0d28261096612d41c783e9033a08bc04185b48127005c1b7843909aa025403b81750a1a025c6d987830126126415180910f29025e03b886b10a61264151809110f9022e0d0843d002e0b5403b808b0136027c12a84810b5a025a04fc08b01360be400b8039011a10f403b82d5093210641358d9708fa10ba04dc039013636cc447409986c6026204dc0770832035c00b408b839207ec03b801705aa0be43c1845706d6026c04587a28137106426a849906fa2444217409991560a8c47c4017802e15c44168077118e02641928872802f01dc12a801710e602666d9878c802f027c475809b002e20b410188c7094201dc694809918be237c30587df0bea18f4472409f80721e3204dc2611059005e3c6803902c620b447580170442083c30d84b6813305c403b4097846e0a8c466409584aa01da047cb2517261d2a046c4271a6e230a03bc0d300ee36cc071407780ee0354064808f011a031a047c36d018502361378de30b8501de0718137019e031c06a8379005a31dc27380cd0a160302037c48f0932003a029c053020d01b601685fc80d31d746d880f0809b00cc04f404581d605140eb854a803b006444980e504aa007415188ad108a2f7c5d88605187a0d8c0024037883a11140ae8037002601a4684810c806f05240a5800c803b039447e848d0032224c10d88448037106412a804507ea11fc06d85588033026412b80188007006c00e806d0292052c12a8007021601dc17b8003088a07b43954003805e1db412a804d006e01bc198847700060ef40528768806f10242098471006e1da203bc401029a372c28a8339006e0a92036c06d049a00bc0268363187a18042c6806706d20e1c19082e48037050c017804d03d6095400d807706c630f43028585053a0a6c12f80c500a62c642528b1d08d60e1c1b48b30803709540038335016a052408582f7003608f203bc255000e09540f5814300ee18142c2829b04be031412b809b0ee101de0178a9d0ed9014e3d3845f001e1e3c12a836d00ee01f41b1876d08420a8c3cb8413091a2fbc02984790c02110c6ab83f30b7e157c039815480ef0cd4198876d0a1a01aa037c05304aa01ac01384d90bf22c943c4806586de234a029c06b05aa095401380bb005e014c26c8493166217e42d38b2506c2217c07b87710546037c0544053804e02ec3d384990a1a10e43b68479054612343cb4027888200bc062802d00a6015412f804d0912095426c85ff0c0a16f42c2813106d62cc4013801508420cd45a0873e804f00bc016804d00a60154098836b1662121c3a082a300ca009a029c02f005a0134029836b00aa1d7412a874d07ce12343cb82a30eda019e1b18c3118790156016825504ae001a026c78f009a03cc02a806b0bfa1e4c20b848904aa131430285850bf22c942ff85bd0ad61e0431881010e8d0156079878f00aa1d5c243874680ab1e3c02680f30912019c3c980c51656097c3a38731044e0152033c4170872025c033406d84aa001a033c255160101360798767009a0cd4210806700d60df464f838d00ee01b41ee808e80cf0cd419782cb071e28f4197819b006101363b3833517360ef412a80a505461e2a019c0330002038a019c02f005a00cc02b80f0806700b404a823300d600cc05f8107005a) (ReplayFast.packedGroup 5 0x3dc07f8073003a00c412981a5003611fc244823f001e099426f403184aa000420c8013028e043c07b80ff022a01cc00e808d006217e45f784c50912019c43f8027006700dc1084031800202340378b251a2a217c050885a803b0004046801d006a122415986010bfe16f400d8b390065006e15986010abe10640d281c502ae0842009c00300020234018801d049a095c031801b09120acc30085ff0b7a17e42d3803300aa16340008147011a00742448043000e020c03e82d900260e241b480490002020c04581ab05da101c023810c806700042c6808d003a12240278039066e0ef400181470086001c151829f08a200cc0dc817f182a07ba021c4c300ba0b92017c02f052d00c6000803100c6095c126808d00860192033c001011a003c033836d0bf6001c30582a30a0e2fbc43f406580ca021443188030872143424d8091000e0a8c43f406582ea20740408d2906c622f41518006806300040318257049a023454e85f9164a2cf403280a100620db4051403197262d8c01840a390b6015440a40a18002010e001814700f2185200dc00100c60934046801b003a10ec240826b0832010c300860f098a11ec6d040438002001c0d0841903da157c2b283f503862f4c303807319de027c28d82cf0aa216b4661401b84ae09342448043056618142c281ed083e00e412682b304c6006a021c489091e010a031c06300060ddc000806300f2359c00140638002095c046809b09120014050885d00c61ff2050c175102d026e002887502ea22e2047c87504e21f82033c36d00cd021e43a8da5105d01ae21c84331169015e036806b007b000400c403b828e00f2005c00b01c100d612a8056805304d401d8034802f005c014401d802e0072002c0170009021600b80f880f7005c051406b802e040a034c0170231018600b844a80b7005c0a8403b802e00ea02bc0170271015600b80ca809b005c4224049802e1eda022c017112500f600b837c8073005c4034035802e0372019c017110100c63fd88d31005009e0138002805f35e414c402d8002023c64f809a8053040c08c82d50041009e6d98372802b0d8c003c001000e005400cc0170031001e000802f002e001c45680cb1025001e000800709aa0062003c0010052009c12a8007011a000c0a3820d021e04546a68bfc804f0054016803104de093468d8bb10c2632a4043802f004e228a018c23706da202a016c24d005209940b8807b0c162ec401e4029817208dc00180bd06da2e4c3058b3317be36cc00a402786da08da006c05b001a143a012c0ad0a4201da00bc039000500260a380038002005c01387550012005c013802f0eba)) (q (ReplayFast.packedGroup 4 0x434039800b06b20d9c2d88547003a039c027812d005e02ba00ec43b0c0e02241eb400b87ee0fac16a800b0385006600080f702120d84167809e802f000401e8057011a01bc007836d09b6182c5998b77002e043c07b8c2906c2014c169811b007e001a00bc001011a34b2005c1ed0015003e0008057011a003c08e801d007a03f2001c00300020064009808d00f5000e00080190116008c0098057011a00c408280f501f603f4091836d187e182c5bb8033049a000c0a3810f01ee0d84169801708a2001a019c00106da30fc30985850c162ddc30685bd0b36183c2c6808d00de37cc09d85e103d607d40f9814300660ef404b800705a6106c1b080f7021a01cc09282e68067089c025834d00b100c60008057011a01bc1278003028e00c402a812b024e04841b68c3f01da183430586130abe16f45998585185203dc0868073005e01c4658807f006e0e9423f8d2f041d00be12781a5082a122c0c681c502ae083c11084ab09520b04017403180ae003c02080e880470004009808d007a01a200ec1a504ca008a00dc36f05aa0f52009c0030002007400281470026023408a803d00e6053c12a801b091a12244708033011d006e04382b3003631642ff86830d0a1ff443385bd044e30d419b834d069e00ba00ec001028e004c046810f022a) (q (ReplayFast.packedGroup 3 0xda403c8363013604a4344400f80020524002806d00a201bc001838b071e02542e982a506d201e42fc802d07622c94035805e800b00040368003000a005403a838b012a003c1b48b31000d00560008003000a025400a4017800201f41c7803b070d0026004838e802701cc173400f808a01340308203014e32c2005c00105920b2c03b40038046004c02b8003004e00240008017049a00f40078057011a01bc1b684db0c162ddc307855f0016001c169841b06c203dc086807300b607b41e5400b8002015c046806f001e0db426d86130b0a18342cd8017049a178401e801f0c162ddc2de860f0aca157c16e82a30032) (ReplayFast.packedGroup 2 0x40028003000e02b40158008800f00040018099000a002c04e801101260094290801700190016000800500ae0524036800300ea0e2c1c78095005201a41b4832100f2001c1698021170e183c2c6841b0036004c2da4005800205240368255000a003c20c800300ea0e2c1c78095000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok18183 : (runProg 6 (evenMask 217) (s18183,get4 s18183 0) p18183).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z741 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3898 := (m.poolC true [14] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3926 := (m.poolC true [37] [1, 2] 0 1 (by decide))
  have Z3942 := (m.poolC true [44] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4089 := (m.poolC true [14, 44] [1] 0 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4321 := (m.poolC true [26, 37] [1] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4389 := (m.poolC true [28, 44] [1] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4405 := (m.poolC true [28, 55] [1] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 61] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4497 := (m.poolC true [37, 55] [1] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4501 := (m.poolC true [37, 59] [1] 0 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4605 := (m.poolC true [42, 55] [1] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 59] [1] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [22, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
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
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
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
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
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
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h22 h32 h64 h78 h86 h90 h91 h96 h106 h108 h112
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u74 := (R u106 (R u90 (R u78 Z485 78) 90) 106)
  have u14 := (R u78 Z652 78)
  have u26 := (R u90 Z1288 90)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u112 (R u106 (R u78 Z2387 78) 106) 112)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u105 := (R (R (R (R u106 (R Z2185 u74 74) 106) u108 108) u110 110) u122 122)
  have u98 := (R (R (R (R u106 (R Z2188 u74 74) 106) u108 108) u110 110) u122 122)
  have u123 := (R u121 (R u105 Z2937 105) 121)
  have u125 := (R u121 (R u105 Z2940 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u66 := (R u98 (R u68 (R u65 Z65 65) 68) 98)
  have u97 := (R u105 (R u98 (R u65 Z1694 65) 98) 105)
  have u34 := (R u98 Z1712 98)
  have u41 := (R u105 Z2083 105)
  have u107 := (R u121 (R u106 (R u105 Z2112 105) 106) 121)
  have u109 := (R u121 (R u106 (R u105 Z2115 105) 106) 121)
  have u73 := (R u121 (R u106 (R u105 Z2119 105) 106) 121)
  have good : Claims4 f s18183 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z5427 u91 91),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1234 u86 86) u96 96),Z7254,(R (R Z1234 u86 86) u96 96),(R (R Z1234 u86 86) u96 96)⟩,(R u117 Z2744 117),Z3877⟩,⟨⟨Z304,Z5576,Z304,Z304⟩,⟨(R (R Z1602 u91 91) u96 96),Z7586,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,(R u57 Z2920 57),(R Z4388 u107 107)⟩,⟨⟨(R u78 Z633 78),Z5864,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1986,(R Z7824 u108 108),Z1986,Z1986⟩,(R u112 Z3304 112),Z4688⟩,⟨⟨(R u4 Z984 4),Z7016,(R u4 Z984 4),(R u4 Z984 4)⟩,(R u112 Z2489 112),Z3615,(R (R (R Z5021 u15 15) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z5475 u91 91) u107 107),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1394,Z7332,Z1394,Z1394⟩,(R u117 Z2782 117),(R Z4056 u15 15)⟩,⟨⟨(R u4 Z351 4),(R Z5683 u109 109),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u106 (R u98 Z1752 98) 106),(R Z7656 u110 110),(R u106 (R u98 Z1752 98) 106),(R u106 (R u98 Z1752 98) 106)⟩,(R u57 Z3015 57),(R Z4484 u109 109)⟩,⟨⟨Z738,(R Z6746 u74 74),Z738,Z738⟩,Z2030,Z3382,Z4728⟩,⟨⟨(R u53 (R u22 Z1027 22) 53),(R Z7041 u74 74),(R u53 (R u22 Z1027 22) 53),(R u53 (R u22 Z1027 22) 53)⟩,(R u98 Z2602 98),Z3727,(R Z5052 u15 15)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z5505 u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1481,Z7425,Z1481,Z1481⟩,(R u117 Z2834 117),(R Z4116 u15 15)⟩,⟨⟨(R u1 Z398 1),Z5748,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u4 Z1838 4),Z7685,(R u4 Z1838 4),(R u4 Z1838 4)⟩,Z3158,Z4536⟩,⟨⟨Z756,(R Z6884 u74 74),Z756,Z756⟩,Z2196,Z3445,(R (R Z4954 u15 15) u91 91)⟩,⟨⟨(R u22 Z1099 22),(R Z7111 u74 74),(R u22 Z1099 22),(R u22 Z1099 22)⟩,Z2668,Z3783,Z5229⟩⟩,⟨⟨⟨(R u1 Z186 1),Z5538,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u32 Z1554 32),(R (R Z7479 u108 108) u110 110),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2893,(R Z4321 u91 91)⟩,⟨⟨(R u4 Z554 4),(R Z5825 u109 109),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1938,(R (R Z7765 u64 64) u110 110),Z1938,Z1938⟩,Z3245,(R Z4625 u109 109)⟩,⟨⟨(R (R Z913 u66 66) u86 86),Z6935,(R (R Z913 u66 66) u86 86),(R (R Z913 u66 66) u86 86)⟩,(R Z2321 u41 41),Z3533,(R Z4978 u15 15)⟩,⟨⟨Z1176,(R Z7160 u74 74),Z1176,Z1176⟩,Z2717,Z3833,(R Z5289 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5445 u91 91) u107 107),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u90 Z1325 90),Z7272,(R u90 Z1325 90),(R u90 Z1325 90)⟩,Z2753,Z3881⟩,⟨⟨Z328,Z5580,Z328,Z328⟩,⟨(R u32 Z1609 32),(R Z7604 u64 64),(R u32 Z1609 32),(R u32 Z1609 32)⟩,(R u57 Z2947 57),Z4405⟩,⟨⟨(R u78 Z686 78),Z5869,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z2005,Z7830,Z2005,Z2005⟩,Z3337,Z4696⟩,⟨⟨(R u4 Z990 4),Z7020,(R u4 Z990 4),(R u4 Z990 4)⟩,(R u112 (R (R Z2502 u108 108) u110 110) 112),Z3647,(R (R Z5028 u15 15) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z5479 u91 91) u107 107),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u32 Z1412 32),(R Z7339 u110 110),(R u32 Z1412 32),(R u32 Z1412 32)⟩,Z2806,(R Z4076 u15 15)⟩,⟨⟨(R u68 Z365 68),Z5702,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1782,Z7670,Z1782,Z1782⟩,(R Z3074 u64 64),Z4497⟩,⟨⟨Z742,(R Z6788 u108 108),Z742,Z742⟩,(R Z2055 u48 48),Z3412,(R Z4923 u15 15)⟩,⟨⟨(R u53 Z1038 53),(R Z7056 u74 74),(R u53 Z1038 53),(R u53 Z1038 53)⟩,Z2623,Z3735,(R Z5056 u15 15)⟩⟩,⟨⟨⟨(R u68 Z168 68),Z5521,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R Z1497 u125 125),(R Z7430 u110 110),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u117 Z2844 117),Z4208⟩,⟨⟨(R (R (R Z466 u14 14) u26 26) u42 42),(R (R Z5793 u107 107) u109 109),(R (R (R Z466 u14 14) u26 26) u42 42),(R (R (R Z466 u14 14) u26 26) u42 42)⟩,⟨(R u98 (R u68 Z1857 68) 98),(R Z7704 u64 64),(R u98 (R u68 Z1857 68) 98),(R u98 (R u68 Z1857 68) 98)⟩,(R Z3182 u64 64),Z4548⟩,⟨⟨(R u112 (R u78 Z797 78) 112),(R (R Z6896 u74 74) u108 108),(R u112 (R u78 Z797 78) 112),(R u112 (R u78 Z797 78) 112)⟩,(R Z2212 u41 41),Z3471,(R (R Z4960 u15 15) u91 91)⟩,⟨⟨Z1129,(R Z7115 u74 74),Z1129,Z1129⟩,Z2677,Z3789,Z5233⟩⟩,⟨⟨⟨(R u65 Z208 65),(R Z5554 u107 107),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u32 Z1560 32),(R Z7508 u110 110),(R u32 Z1560 32),(R u32 Z1560 32)⟩,Z2903,(R (R Z4337 u91 91) u109 109)⟩,⟨⟨(R u4 Z563 4),(R Z5833 u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1949 u34 34),Z7780,(R Z1949 u34 34),(R Z1949 u34 34)⟩,(R (R Z3259 u123 123) u125 125),(R Z4637 u109 109)⟩,⟨⟨Z940,Z6965,Z940,Z940⟩,Z2401,Z3574,(R Z4996 u15 15)⟩,⟨⟨Z1181,(R (R Z7168 u74 74) u110 110),Z1181,Z1181⟩,(R u53 Z2723 53),Z3854,Z5300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5452 u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122),Z7280,(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122),(R (R u90 (R (R Z1339 u74 74) u89 89) 90) u122 122)⟩,(R u53 (R u22 Z2757 22) 53),Z3885⟩,⟨⟨Z334,Z5584,Z334,Z334⟩,⟨(R u32 Z1620 32),(R Z7632 u64 64),(R u32 Z1620 32),(R u32 Z1620 32)⟩,(R u57 Z3001 57),Z4415⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z6481,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z2018,(R Z7837 u110 110),Z2018,Z2018⟩,Z3352,Z4704⟩,⟨⟨(R u68 Z1006 68),(R Z7026 u64 64),(R u68 Z1006 68),(R u68 Z1006 68)⟩,(R u57 (R u53 Z2512 53) 57),Z3684,(R (R Z5034 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u4 Z147 4),(R (R Z5486 u91 91) u109 109),(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R (R Z1445 u91 91) u96 96),Z7381,(R (R Z1445 u91 91) u96 96),(R (R Z1445 u91 91) u96 96)⟩,(R u53 Z2810 53),(R (R Z4089 u15 15) u109 109)⟩,⟨⟨(R u68 Z372 68),(R Z5722 u107 107),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R (R Z1815 u97 97) u107 107),(R Z7674 u110 110),(R (R Z1815 u97 97) u107 107),(R (R Z1815 u97 97) u107 107)⟩,Z3096,Z4505⟩,⟨⟨Z746,(R Z6824 u108 108),Z746,Z746⟩,(R u112 Z2064 112),Z3420,(R (R Z4929 u15 15) u109 109)⟩,⟨⟨(R u117 Z1069 117),(R Z7076 u74 74),(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2649,Z3743,(R Z5216 u91 91)⟩⟩,⟨⟨⟨(R u68 Z172 68),Z5527,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u32 Z1504 32),Z7437,(R u32 Z1504 32),(R u32 Z1504 32)⟩,(R u117 Z2848 117),Z4232⟩,⟨⟨(R Z515 u15 15),(R Z5808 u107 107),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u53 Z1874 53),(R Z7740 u64 64),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R (R Z3208 u110 110) u125 125),(R Z4604 u107 107)⟩,⟨⟨(R u65 Z840 65),Z6905,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2264 u42 42) u48 48),Z3491,(R (R Z4965 u15 15) u91 91)⟩,⟨⟨Z1151,(R (R Z7132 u74 74) u108 108),Z1151,Z1151⟩,Z2697,Z3806,Z5266⟩⟩,⟨⟨⟨(R u65 Z219 65),(R Z5561 u109 109),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1568,(R Z7556 u64 64),Z1568,Z1568⟩,Z2907,(R Z4352 u91 91)⟩,⟨⟨(R u68 Z580 68),(R Z5837 u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u98 Z1963 98),(R Z7791 u110 110),(R u98 Z1963 98),(R u98 Z1963 98)⟩,Z3291,(R Z4648 u109 109)⟩,⟨⟨Z966,(R Z6977 u108 108),Z966,Z966⟩,Z2418,Z3589,(R Z5001 u15 15)⟩,⟨⟨(R u32 Z1191 32),Z7224,(R u32 Z1191 32),(R u32 Z1191 32)⟩,(R u53 Z2728 53),Z3861,Z5308⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z5458 u91 91),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1363,Z7290,Z1363,Z1363⟩,(R u53 (R u22 Z2762 22) 53),Z3926⟩,⟨⟨(R u4 Z341 4),(R Z5676 u107 107),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R (R u32 Z1629 32) u64 64),Z7641,(R (R u32 Z1629 32) u64 64),(R (R u32 Z1629 32) u64 64)⟩,(R u57 Z3011 57),Z4472⟩,⟨⟨Z733,(R Z6736 u74 74),Z733,Z733⟩,⟨Z2026,(R (R (R Z7845 u64 64) u108 108) u110 110),Z2026,Z2026⟩,Z3373,Z4716⟩,⟨⟨(R u68 Z1013 68),Z7034,(R u68 Z1013 68),(R u68 Z1013 68)⟩,Z2582,Z3696,(R Z5045 u15 15)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z5497 u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1469,Z7399,Z1469,Z1469⟩,(R u53 Z2820 53),(R Z4108 u15 15)⟩,⟨⟨(R u68 Z379 68),(R Z5729 u109 109),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u4 Z1827 4),(R (R Z7681 u64 64) u108 108),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u57 (R u53 Z3110 53) 57),(R Z4520 u107 107)⟩,⟨⟨Z751,(R Z6847 u64 64),Z751,Z751⟩,(R u112 Z2073 112),Z3427,(R Z4934 u15 15)⟩,⟨⟨(R u22 Z1090 22),(R Z7083 u74 74),(R u22 Z1090 22),(R u22 Z1090 22)⟩,(R (R Z2663 u113 113) u123 123),Z3775,Z5223⟩⟩,⟨⟨⟨(R u1 Z176 1),Z5531,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u90 Z1533 90),(R Z7457 u110 110),(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R Z2881 u64 64),Z4245⟩,⟨⟨(R (R (R Z545 u73 73) u91 91) u107 107),(R Z5814 u107 107),(R (R (R Z545 u73 73) u91 91) u107 107),(R (R (R Z545 u73 73) u91 91) u107 107)⟩,⟨(R u117 Z1907 117),(R Z7753 u64 64),(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z3233 u64 64),(R Z4613 u107 107)⟩,⟨⟨(R Z888 u26 26),(R Z6916 u64 64),(R Z888 u26 26),(R Z888 u26 26)⟩,(R Z2316 u41 41),Z3527,(R Z4974 u15 15)⟩,⟨⟨Z1160,(R (R Z7153 u74 74) u108 108),Z1160,Z1160⟩,Z2709,Z3828,(R Z5282 u107 107)⟩⟩,⟨⟨⟨(R u78 Z269 78),(R Z5565 u109 109),(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1595,Z7572,Z1595,Z1595⟩,Z2911,(R Z4364 u91 91)⟩,⟨⟨(R (R Z620 u14 14) u15 15),Z5859,(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1977,(R Z7819 u110 110),Z1977,Z1977⟩,(R u112 Z3296 112),Z4680⟩,⟨⟨(R u4 Z973 4),Z6986,(R u4 Z973 4),(R u4 Z973 4)⟩,(R u112 Z2437 112),Z3595,(R Z5008 u15 15)⟩,⟨⟨(R (R Z1229 u86 86) u96 96),(R Z7237 u64 64),(R (R Z1229 u86 86) u96 96),(R (R Z1229 u86 86) u96 96)⟩,(R u53 Z2736 53),Z3873,(R Z5419 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z5428 u91 91),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1248 57),(R Z7256 u64 64),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u117 Z2745 117),Z3878⟩,⟨⟨(R Z307 u15 15),Z5577,(R Z307 u15 15),(R Z307 u15 15)⟩,⟨(R (R Z1604 u91 91) u96 96),(R Z7596 u64 64),(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,(R u57 Z2922 57),(R Z4389 u109 109)⟩,⟨⟨(R (R Z651 u73 73) u109 109),Z5865,(R (R Z651 u73 73) u109 109),(R (R Z651 u73 73) u109 109)⟩,⟨Z1995,(R Z7825 u108 108),Z1995,Z1995⟩,(R u112 Z3307 112),Z4689⟩,⟨⟨(R u4 Z986 4),(R Z7017 u108 108),(R u4 Z986 4),(R u4 Z986 4)⟩,(R u112 Z2490 112),Z3617,(R (R Z5025 u15 15) u107 107)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z5476 u91 91) u107 107),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u32 Z1399 32),Z7334,(R u32 Z1399 32),(R u32 Z1399 32)⟩,(R u117 Z2784 117),(R (R Z4064 u15 15) u91 91)⟩,⟨⟨(R u4 Z352 4),(R Z5684 u109 109),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u106 (R u98 Z1755 98) 106),(R Z7659 u64 64),(R u106 (R u98 Z1755 98) 106),(R u106 (R u98 Z1755 98) 106)⟩,Z3052,Z4489⟩,⟨⟨Z739,Z6752,Z739,Z739⟩,Z2033,Z3384,Z4729⟩,⟨⟨(R u53 (R u22 Z1030 22) 53),(R Z7043 u74 74),(R u53 (R u22 Z1030 22) 53),(R u53 (R u22 Z1030 22) 53)⟩,(R u98 Z2605 98),Z3729,(R Z5053 u15 15)⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z5506 u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1487,Z7427,Z1487,Z1487⟩,(R u117 Z2835 117),(R Z4120 u15 15)⟩,⟨⟨(R u1 Z404 1),Z5749,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u98 (R u68 Z1848 68) 98),(R Z7686 u64 64),(R u98 (R u68 Z1848 68) 98),(R u98 (R u68 Z1848 68) 98)⟩,(R Z3179 u64 64),Z4540⟩,⟨⟨Z758,(R Z6886 u74 74),Z758,Z758⟩,Z2198,Z3446,(R (R Z4955 u15 15) u91 91)⟩,⟨⟨(R u22 Z1100 22),(R Z7112 u74 74),(R u22 Z1100 22),(R u22 Z1100 22)⟩,Z2671,Z3784,Z5230⟩⟩,⟨⟨⟨(R u65 Z202 65),Z5539,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u32 Z1555 32),(R Z7481 u108 108),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2895,(R Z4324 u91 91)⟩,⟨⟨(R u4 Z555 4),(R Z5827 u109 109),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1939,(R Z7767 u64 64),Z1939,Z1939⟩,Z3246,(R Z4629 u109 109)⟩,⟨⟨Z917,Z6940,Z917,Z917⟩,Z2356,Z3534,(R Z4991 u15 15)⟩,⟨⟨Z1178,(R Z7161 u74 74),Z1178,Z1178⟩,Z2718,Z3835,(R Z5290 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5446 u91 91) u109 109),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),Z7275,(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,(R u53 Z2754 53),Z3882⟩,⟨⟨Z329,Z5581,Z329,Z329⟩,⟨(R u32 Z1612 32),(R Z7617 u64 64),(R u32 Z1612 32),(R u32 Z1612 32)⟩,(R u57 Z2948 57),Z4408⟩,⟨⟨(R u78 Z692 78),Z5870,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z2008,(R Z7831 u64 64),Z2008,Z2008⟩,Z3339,Z4697⟩,⟨⟨(R u68 Z999 68),(R Z7021 u64 64),(R u68 Z999 68),(R u68 Z999 68)⟩,(R u112 (R (R Z2503 u108 108) u110 110) 112),Z3651,(R (R Z5030 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z5482 u91 91) u109 109),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u32 Z1413 32),Z7341,(R u32 Z1413 32),(R u32 Z1413 32)⟩,(R u53 Z2807 53),(R Z4077 u15 15)⟩,⟨⟨(R u68 Z366 68),Z5704,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1787,Z7671,Z1787,Z1787⟩,(R Z3075 u64 64),Z4500⟩,⟨⟨Z743,(R Z6805 u64 64),Z743,Z743⟩,(R Z2056 u48 48),Z3413,(R Z4925 u15 15)⟩,⟨⟨(R u117 Z1062 117),(R Z7068 u74 74),(R u117 Z1062 117),(R u117 Z1062 117)⟩,Z2634,Z3738,(R Z5208 u91 91)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z5523 u107 107),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R (R Z1498 u89 89) u125 125),Z7431,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,(R u117 Z2845 117),Z4212⟩,⟨⟨Z493,(R (R Z5794 u107 107) u109 109),Z493,Z493⟩,⟨(R u98 (R u68 Z1860 68) 98),Z7716,(R u98 (R u68 Z1860 68) 98),(R u98 (R u68 Z1860 68) 98)⟩,Z3199,Z4552⟩,⟨⟨(R u112 (R u78 Z799 78) 112),(R Z6898 u74 74),(R u112 (R u78 Z799 78) 112),(R u112 (R u78 Z799 78) 112)⟩,(R Z2215 u41 41),Z3472,(R (R Z4962 u15 15) u91 91)⟩,⟨⟨Z1135,(R Z7116 u74 74),Z1135,Z1135⟩,Z2684,Z3792,Z5234⟩⟩,⟨⟨⟨(R u65 Z212 65),(R Z5555 u107 107),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u32 Z1562 32),(R Z7511 u64 64),(R u32 Z1562 32),(R u32 Z1562 32)⟩,Z2904,(R (R Z4340 u91 91) u109 109)⟩,⟨⟨(R u4 Z564 4),(R Z5834 u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1954,(R Z7781 u64 64),Z1954,Z1954⟩,(R (R Z3260 u123 123) u125 125),(R Z4640 u109 109)⟩,⟨⟨Z942,(R Z6970 u64 64),Z942,Z942⟩,Z2412,Z3575,(R Z4998 u15 15)⟩,⟨⟨Z1182,Z7176,Z1182,Z1182⟩,(R u53 Z2724 53),Z3858,Z5301⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R Z5453 u91 91),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97),(R (R (R (R u65 Z34 65) u66 66) u73 73) u97 97)⟩,⟨Z1347,(R Z7282 u64 64),Z1347,Z1347⟩,(R u53 Z2758 53),Z3886⟩,⟨⟨(R u4 Z335 4),Z5585,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u32 Z1623 32),Z7636,(R u32 Z1623 32),(R u32 Z1623 32)⟩,(R u57 Z3002 57),Z4416⟩,⟨⟨(R (R u78 (R Z703 u74 74) 78) u110 110),(R Z6649 u64 64),(R (R u78 (R Z703 u74 74) 78) u110 110),(R (R u78 (R Z703 u74 74) 78) u110 110)⟩,⟨Z2021,Z7840,Z2021,Z2021⟩,Z3353,Z4705⟩,⟨⟨(R u68 Z1008 68),(R Z7028 u108 108),(R u68 Z1008 68),(R u68 Z1008 68)⟩,(R u57 (R u53 Z2518 53) 57),Z3689,(R (R Z5035 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R (R Z5487 u91 91) u109 109),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1447,(R Z7387 u64 64),Z1447,Z1447⟩,(R u53 Z2817 53),(R (R Z4092 u15 15) u109 109)⟩,⟨⟨(R u68 Z373 68),(R Z5723 u107 107),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R (R Z1817 u97 97) u107 107),Z7675,(R (R Z1817 u97 97) u107 107),(R (R Z1817 u97 97) u107 107)⟩,(R (R (R Z3099 u108 108) u122 122) u123 123),Z4508⟩,⟨⟨Z747,Z6826,Z747,Z747⟩,(R u112 Z2067 112),Z3422,(R Z4931 u15 15)⟩,⟨⟨(R u22 Z1081 22),(R (R Z7077 u74 74) u108 108),(R u22 Z1081 22),(R u22 Z1081 22)⟩,(R (R Z2660 u113 113) u123 123),Z3749,(R Z5218 u91 91)⟩⟩,⟨⟨⟨(R u68 Z173 68),Z5528,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u22 Z1509 22),Z7438,(R u22 Z1509 22),(R u22 Z1509 22)⟩,Z2859,Z4236⟩,⟨⟨Z517,(R Z5811 u107 107),Z517,Z517⟩,⟨(R u53 Z1879 53),(R Z7749 u108 108),(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R (R (R Z3209 u110 110) u122 122) u125 125),(R Z4605 u107 107)⟩,⟨⟨(R u65 Z843 65),Z6910,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z2266 u42 42),Z3493,(R Z4967 u15 15)⟩,⟨⟨Z1153,(R (R Z7136 u64 64) u74 74),Z1153,Z1153⟩,Z2703,Z3823,Z5267⟩⟩,⟨⟨⟨Z228,(R Z5562 u109 109),Z228,Z228⟩,⟨Z1571,(R Z7566 u64 64),Z1571,Z1571⟩,Z2908,(R Z4356 u91 91)⟩,⟨⟨(R u68 Z589 68),Z5855,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1966,(R (R Z7793 u64 64) u110 110),Z1966,Z1966⟩,Z3292,Z4673⟩,⟨⟨(R Z967 u91 91),(R Z6978 u110 110),(R Z967 u91 91),(R Z967 u91 91)⟩,(R (R Z2425 u15 15) u48 48),Z3591,(R (R Z5003 u15 15) u107 107)⟩,⟨⟨(R u32 (R u22 Z1193 22) 32),Z7232,(R u32 (R u22 Z1193 22) 32),(R u32 (R u22 Z1193 22) 32)⟩,(R u53 Z2729 53),Z3862,Z5309⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z5460 u91 91),Z88,Z88⟩,⟨Z1364,Z7295,Z1364,Z1364⟩,(R u53 (R u22 Z2763 22) 53),(R Z3942 u109 109)⟩,⟨⟨(R u4 Z345 4),(R Z5677 u107 107),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R (R u32 Z1630 32) u64 64),(R Z7642 u64 64),(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,(R u57 Z3012 57),(R Z4477 u107 107)⟩,⟨⟨Z734,(R Z6742 u74 74),Z734,Z734⟩,⟨Z2027,(R (R Z7850 u64 64) u110 110),Z2027,Z2027⟩,Z3375,Z4720⟩,⟨⟨(R u68 Z1015 68),(R Z7035 u64 64),(R u68 Z1015 68),(R u68 Z1015 68)⟩,(R Z2583 u34 34),Z3719,(R Z5047 u15 15)⟩⟩,⟨⟨⟨(R u4 Z155 4),(R Z5498 u91 91),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1470,Z7409,Z1470,Z1470⟩,(R u53 Z2821 53),(R Z4112 u15 15)⟩,⟨⟨Z384,(R Z5730 u109 109),Z384,Z384⟩,⟨(R u4 Z1828 4),(R Z7682 u110 110),(R u4 Z1828 4),(R u4 Z1828 4)⟩,(R u57 (R u53 Z3116 53) 57),(R Z4524 u109 109)⟩,⟨⟨Z752,(R Z6852 u110 110),Z752,Z752⟩,(R u112 Z2076 112),Z3430,(R Z4935 u15 15)⟩,⟨⟨(R u22 Z1093 22),(R Z7095 u74 74),(R u22 Z1093 22),(R u22 Z1093 22)⟩,(R (R Z2665 u113 113) u123 123),Z3776,Z5224⟩⟩,⟨⟨⟨(R u1 Z180 1),(R Z5533 u107 107),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u78 Z1536 78),Z7472,(R u78 Z1536 78),(R u78 Z1536 78)⟩,(R Z2883 u64 64),Z4248⟩,⟨⟨Z546,(R Z5815 u107 107),Z546,Z546⟩,⟨(R (R Z1919 u97 97) u109 109),(R Z7758 u64 64),(R (R Z1919 u97 97) u109 109),(R (R Z1919 u97 97) u109 109)⟩,(R Z3234 u64 64),(R Z4616 u107 107)⟩,⟨⟨(R u90 Z892 90),Z6920,(R u90 Z892 90),(R u90 Z892 90)⟩,(R Z2318 u41 41),Z3528,(R Z4975 u15 15)⟩,⟨⟨Z1163,(R Z7155 u74 74),Z1163,Z1163⟩,Z2710,Z3829,(R Z5283 u107 107)⟩⟩,⟨⟨⟨(R (R Z277 u66 66) u86 86),Z5572,(R (R Z277 u66 66) u86 86),(R (R Z277 u66 66) u86 86)⟩,⟨Z1599,(R Z7574 u110 110),Z1599,Z1599⟩,(R u57 Z2914 57),(R Z4368 u91 91)⟩,⟨⟨(R (R Z621 u14 14) u15 15),Z5860,(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1981,Z7820,Z1981,Z1981⟩,(R u112 Z3298 112),Z4681⟩,⟨⟨(R u4 Z976 4),(R Z6991 u64 64),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2447,Z3596,(R Z5009 u15 15)⟩,⟨⟨(R (R Z1230 u86 86) u96 96),(R Z7243 u108 108),(R (R Z1230 u86 86) u96 96),(R (R Z1230 u86 86) u96 96)⟩,(R u117 Z2737 117),Z3874,(R Z5420 u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5429 u91 91),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u57 Z1250 57),(R Z7261 u110 110),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u117 Z2751 117),Z3879⟩,⟨⟨Z316,Z5578,Z316,Z316⟩,⟨(R u32 Z1607 32),Z7598,(R u32 Z1607 32),(R u32 Z1607 32)⟩,(R u57 Z2927 57),(R Z4391 u109 109)⟩,⟨⟨(R u78 Z680 78),Z5866,(R u78 Z680 78),(R u78 Z680 78)⟩,⟨Z1998,(R Z7827 u110 110),Z1998,Z1998⟩,(R Z3312 u96 96),Z4692⟩,⟨⟨(R u4 Z987 4),(R Z7018 u110 110),(R u4 Z987 4),(R u4 Z987 4)⟩,(R u112 Z2500 112),Z3619,(R (R Z5026 u15 15) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R Z5477 u91 91) u107 107),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u32 Z1400 32),Z7337,(R u32 Z1400 32),(R u32 Z1400 32)⟩,(R u117 Z2787 117),(R Z4068 u15 15)⟩,⟨⟨(R u4 Z353 4),(R Z5685 u109 109),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u98 (R (R Z1761 u66 66) u97 97) 98),Z7667,(R u98 (R (R Z1761 u66 66) u97 97) 98),(R u98 (R (R Z1761 u66 66) u97 97) 98)⟩,Z3072,Z4493⟩,⟨⟨Z740,Z6767,Z740,Z740⟩,Z2042,Z3385,Z4731⟩,⟨⟨(R u53 (R u22 Z1032 22) 53),(R (R Z7048 u74 74) u108 108),(R u53 (R u22 Z1032 22) 53),(R u53 (R u22 Z1032 22) 53)⟩,(R (R Z2608 u113 113) u122 122),Z3732,(R Z5054 u15 15)⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z5507 u91 91),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R (R Z1495 u89 89) u125 125),Z7428,(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,(R u117 Z2836 117),(R Z4196 u91 91)⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z5750,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u68 Z1851 68),(R Z7687 u64 64),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R Z3180 u64 64),Z4544⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z6887 u74 74),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,Z2207,Z3469,(R (R (R Z4957 u15 15) u91 91) u107 107)⟩,⟨⟨(R u22 Z1101 22),(R (R Z7113 u74 74) u108 108),(R u22 Z1101 22),(R u22 Z1101 22)⟩,Z2674,Z3786,Z5231⟩⟩,⟨⟨⟨(R u65 Z206 65),Z5540,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u32 Z1557 32),(R Z7500 u64 64),(R u32 Z1557 32),(R u32 Z1557 32)⟩,Z2899,(R Z4328 u91 91)⟩,⟨⟨(R u4 Z557 4),(R Z5828 u109 109),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R Z1945 u34 34),(R Z7768 u64 64),(R Z1945 u34 34),(R Z1945 u34 34)⟩,Z3247,(R Z4632 u109 109)⟩,⟨⟨Z935,(R Z6941 u108 108),Z935,Z935⟩,(R (R (R Z2371 u14 14) u42 42) u48 48),Z3540,(R (R Z4993 u15 15) u107 107)⟩,⟨⟨Z1179,(R (R (R Z7163 u74 74) u108 108) u110 110),Z1179,Z1179⟩,(R u53 Z2721 53),Z3837,(R Z5291 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5448 u91 91),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122),Z7276,(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122),(R (R u90 (R (R Z1337 u74 74) u89 89) 90) u122 122)⟩,(R u53 Z2755 53),Z3883⟩,⟨⟨Z330,Z5582,Z330,Z330⟩,⟨(R u32 Z1617 32),(R Z7622 u64 64),(R u32 Z1617 32),(R u32 Z1617 32)⟩,(R u57 Z2951 57),Z4412⟩,⟨⟨(R (R u78 (R Z700 u74 74) 78) u110 110),Z5871,(R (R u78 (R Z700 u74 74) 78) u110 110),(R (R u78 (R Z700 u74 74) 78) u110 110)⟩,⟨Z2010,(R Z7832 u64 64),Z2010,Z2010⟩,Z3341,Z4700⟩,⟨⟨(R u68 Z1002 68),(R Z7023 u110 110),(R u68 Z1002 68),(R u68 Z1002 68)⟩,(R u112 (R Z2504 u110 110) 112),Z3675,(R (R Z5032 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u4 Z145 4),(R (R Z5484 u91 91) u109 109),(R u4 Z145 4),(R u4 Z145 4)⟩,⟨(R u90 Z1435 90),(R Z7342 u64 64),(R u90 Z1435 90),(R u90 Z1435 90)⟩,(R u53 Z2808 53),(R Z4080 u15 15)⟩,⟨⟨(R u68 Z367 68),Z5706,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1790,(R Z7672 u64 64),Z1790,Z1790⟩,(R Z3077 u64 64),Z4501⟩,⟨⟨Z744,Z6822,Z744,Z744⟩,(R u112 Z2058 112),Z3415,(R Z4926 u15 15)⟩,⟨⟨(R u117 Z1064 117),(R Z7070 u74 74),(R u117 Z1064 117),(R u117 Z1064 117)⟩,Z2635,Z3739,(R Z5210 u91 91)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z5524 u109 109),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1500,Z7432,Z1500,Z1500⟩,(R u117 Z2846 117),(R Z4220 u107 107)⟩,⟨⟨Z503,(R Z5803 u107 107),Z503,Z503⟩,⟨(R u68 Z1863 68),(R Z7717 u64 64),(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R (R (R Z3205 u110 110) u122 122) u125 125),(R (R Z4589 u107 107) u109 109)⟩,⟨⟨Z811,(R Z6899 u74 74),Z811,Z811⟩,Z2250,Z3488,(R (R Z4963 u15 15) u91 91)⟩,⟨⟨Z1141,(R (R Z7117 u64 64) u74 74),Z1141,Z1141⟩,Z2693,Z3801,(R Z5249 u107 107)⟩⟩,⟨⟨⟨(R u65 Z214 65),(R Z5556 u107 107),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1564,(R Z7530 u64 64),Z1564,Z1564⟩,Z2905,(R Z4345 u91 91)⟩,⟨⟨(R u4 Z566 4),(R Z5835 u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u98 Z1957 98),(R Z7786 u64 64),(R u98 Z1957 98),(R u98 Z1957 98)⟩,(R Z3261 u125 125),(R Z4641 u109 109)⟩,⟨⟨Z956,Z6973,Z956,Z956⟩,Z2413,Z3577,(R Z4999 u15 15)⟩,⟨⟨(R u32 (R u22 Z1184 22) 32),Z7190,(R u32 (R u22 Z1184 22) 32),(R u32 (R u22 Z1184 22) 32)⟩,(R u53 Z2725 53),Z3859,Z5302⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z5455 u91 91) u107 107),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1349,(R (R Z7286 u64 64) u108 108),Z1349,Z1349⟩,(R u53 (R u22 Z2760 22) 53),(R Z3898 u15 15)⟩,⟨⟨(R u4 Z339 4),Z5586,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u32 Z1627 32),(R Z7638 u108 108),(R u32 Z1627 32),(R u32 Z1627 32)⟩,(R u57 Z3003 57),Z4420⟩,⟨⟨(R (R u78 (R Z704 u74 74) 78) u110 110),Z6719,(R (R u78 (R Z704 u74 74) 78) u110 110),(R (R u78 (R Z704 u74 74) 78) u110 110)⟩,⟨Z2024,(R Z7841 u64 64),Z2024,Z2024⟩,Z3355,Z4708⟩,⟨⟨(R u68 Z1010 68),(R (R Z7030 u64 64) u108 108),(R u68 Z1010 68),(R u68 Z1010 68)⟩,Z2560,Z3691,(R Z5043 u15 15)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z5495 u91 91),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1450,(R Z7397 u64 64),Z1450,Z1450⟩,(R u53 Z2818 53),(R Z4100 u15 15)⟩,⟨⟨(R u68 Z377 68),(R Z5727 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1818,Z7676,Z1818,Z1818⟩,(R (R (R Z3101 u108 108) u122 122) u123 123),Z4509⟩,⟨⟨Z749,Z6827,Z749,Z749⟩,(R u112 Z2070 112),Z3424,(R Z4932 u15 15)⟩,⟨⟨(R u22 Z1087 22),(R (R Z7078 u74 74) u110 110),(R u22 Z1087 22),(R u22 Z1087 22)⟩,(R (R Z2661 u113 113) u123 123),Z3754,(R Z5220 u91 91)⟩⟩,⟨⟨⟨(R u68 (R Z174 u66 66) 68),Z5529,(R u68 (R Z174 u66 66) 68),(R u68 (R Z174 u66 66) 68)⟩,⟨(R u32 (R u22 Z1515 22) 32),(R Z7443 u64 64),(R u32 (R u22 Z1515 22) 32),(R u32 (R u22 Z1515 22) 32)⟩,Z2878,Z4240⟩,⟨⟨(R (R Z540 u73 73) u91 91),(R Z5812 u107 107),(R (R Z540 u73 73) u91 91),(R (R Z540 u73 73) u91 91)⟩,⟨(R u53 Z1885 53),Z7751,(R u53 Z1885 53),(R u53 Z1885 53)⟩,Z3211,(R Z4608 u107 107)⟩,⟨⟨(R (R Z859 u89 89) u113 113),Z6911,(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,(R (R Z2268 u42 42) u48 48),Z3498,(R (R Z4970 u15 15) u107 107)⟩,⟨⟨Z1157,(R Z7139 u74 74),Z1157,Z1157⟩,Z2704,Z3826,(R Z5279 u107 107)⟩⟩,⟨⟨⟨(R Z250 u14 14),(R Z5563 u109 109),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1593,Z7567,Z1593,Z1593⟩,Z2909,(R Z4361 u91 91)⟩,⟨⟨(R (R Z595 u74 74) u108 108),Z5857,(R (R Z595 u74 74) u108 108),(R (R Z595 u74 74) u108 108)⟩,⟨(R u98 Z1969 98),(R Z7796 u64 64),(R u98 Z1969 98),(R u98 Z1969 98)⟩,(R u112 Z3293 112),Z4676⟩,⟨⟨(R Z968 u91 91),Z6980,(R Z968 u91 91),(R Z968 u91 91)⟩,(R u112 Z2435 112),Z3593,(R (R Z5004 u15 15) u109 109)⟩,⟨⟨(R u32 (R u22 Z1196 22) 32),(R Z7233 u108 108),(R u32 (R u22 Z1196 22) 32),(R u32 (R u22 Z1196 22) 32)⟩,(R u53 Z2732 53),Z3866,Z5310⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z5461 u91 91),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1366,Z7308,Z1366,Z1366⟩,(R u117 Z2780 117),Z3958⟩,⟨⟨(R u4 Z346 4),(R Z5678 u107 107),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R u32 Z1632 32) u64 64),Z7643,(R (R u32 Z1632 32) u64 64),(R (R u32 Z1632 32) u64 64)⟩,(R u57 Z3013 57),(R Z4480 u107 107)⟩,⟨⟨Z735,(R (R Z6743 u74 74) u108 108),Z735,Z735⟩,⟨Z2028,(R (R Z7851 u64 64) u110 110),Z2028,Z2028⟩,Z3376,Z4721⟩,⟨⟨(R u68 Z1016 68),(R Z7036 u64 64),(R u68 Z1016 68),(R u68 Z1016 68)⟩,(R Z2585 u34 34),Z3725,(R Z5049 u15 15)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R Z5503 u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1471,Z7421,Z1471,Z1471⟩,(R u53 Z2822 53),(R Z4113 u15 15)⟩,⟨⟨(R u1 Z389 1),Z5740,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u4 Z1836 4),(R Z7683 u110 110),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u57 (R u53 Z3122 53) 57),Z4529⟩,⟨⟨Z753,Z6866,Z753,Z753⟩,Z2079,Z3441,(R Z4936 u15 15)⟩,⟨⟨(R u22 Z1097 22),(R Z7107 u74 74),(R u22 Z1097 22),(R u22 Z1097 22)⟩,Z2666,Z3778,(R Z5226 u107 107)⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z5534 u109 109),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u90 (R u78 Z1545 78) 90),(R Z7474 u108 108),(R u90 (R u78 Z1545 78) 90),(R u90 (R u78 Z1545 78) 90)⟩,(R Z2884 u64 64),Z4252⟩,⟨⟨(R u4 Z548 4),(R Z5816 u107 107),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1924,(R Z7760 u108 108),Z1924,Z1924⟩,(R Z3235 u64 64),(R Z4617 u107 107)⟩,⟨⟨(R u90 Z899 90),Z6933,(R u90 Z899 90),(R u90 Z899 90)⟩,Z2319,Z3530,(R Z4976 u15 15)⟩,⟨⟨Z1164,(R Z7156 u74 74),Z1164,Z1164⟩,Z2715,Z3830,(R Z5286 u109 109)⟩⟩,⟨⟨⟨(R Z302 u15 15),Z5573,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R (R Z1600 u91 91) u96 96),Z7576,(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,(R u57 Z2916 57),Z4376⟩,⟨⟨(R u78 Z627 78),Z5861,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1982,Z7821,Z1982,Z1982⟩,Z3301,Z4684⟩,⟨⟨(R u4 Z978 4),(R Z7000 u64 64),(R u4 Z978 4),(R u4 Z978 4)⟩,(R (R Z2453 u107 107) u109 109),Z3613,(R Z5010 u15 15)⟩,⟨⟨(R (R Z1232 u86 86) u96 96),Z7250,(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,(R u117 Z2740 117),Z3875,(R (R Z5423 u91 91) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z5430 u91 91),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u57 Z1253 57),(R Z7264 u64 64),(R u57 Z1253 57),(R u57 Z1253 57)⟩,(R (R u117 (R Z2752 u113 113) 117) u125 125),Z3880⟩,⟨⟨Z327,Z5579,Z327,Z327⟩,⟨(R u32 Z1608 32),Z7599,(R u32 Z1608 32),(R u32 Z1608 32)⟩,(R u57 (R Z2929 u41 41) 57),(R Z4392 u109 109)⟩,⟨⟨(R u78 Z681 78),Z5868,(R u78 Z681 78),(R u78 Z681 78)⟩,⟨Z2003,(R (R Z7829 u64 64) u110 110),Z2003,Z2003⟩,Z3331,Z4693⟩,⟨⟨(R u4 Z989 4),Z7019,(R u4 Z989 4),(R u4 Z989 4)⟩,(R u112 (R (R Z2501 u108 108) u110 110) 112),Z3620,(R (R Z5027 u15 15) u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R Z5478 u91 91) u107 107),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u32 Z1401 32),(R Z7338 u108 108),(R u32 Z1401 32),(R u32 Z1401 32)⟩,(R Z2805 u86 86),(R Z4073 u15 15)⟩,⟨⟨(R u68 Z361 68),(R Z5686 u109 109),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1771,(R Z7669 u110 110),Z1771,Z1771⟩,(R Z3073 u64 64),Z4496⟩,⟨⟨Z741,Z6781,Z741,Z741⟩,(R Z2052 u48 48),Z3386,Z4732⟩,⟨⟨(R u53 (R u22 Z1033 22) 53),(R Z7051 u74 74),(R u53 (R u22 Z1033 22) 53),(R u53 (R u22 Z1033 22) 53)⟩,Z2613,Z3733,(R Z5055 u15 15)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z5508 u91 91),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z7429 u108 108),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,(R u117 Z2843 117),Z4200⟩,⟨⟨(R (R (R Z465 u14 14) u26 26) u42 42),(R (R Z5792 u107 107) u109 109),(R (R (R Z465 u14 14) u26 26) u42 42),(R (R (R Z465 u14 14) u26 26) u42 42)⟩,⟨(R u68 Z1854 68),(R Z7696 u64 64),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R Z3181 u64 64),Z4545⟩,⟨⟨(R u112 (R u78 Z788 78) 112),(R Z6889 u74 74),(R u112 (R u78 Z788 78) 112),(R u112 (R u78 Z788 78) 112)⟩,(R Z2210 u41 41),Z3470,(R (R (R Z4958 u15 15) u91 91) u109 109)⟩,⟨⟨(R u22 Z1102 22),(R (R Z7114 u74 74) u110 110),(R u22 Z1102 22),(R u22 Z1102 22)⟩,Z2675,Z3787,Z5232⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z5551 u107 107) u109 109),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u32 Z1558 32),Z7506,(R u32 Z1558 32),(R u32 Z1558 32)⟩,Z2901,(R (R Z4336 u91 91) u107 107)⟩,⟨⟨(R u4 Z561 4),(R Z5832 u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1947 u34 34),(R Z7778 u110 110),(R Z1947 u34 34),(R Z1947 u34 34)⟩,(R (R Z3258 u123 123) u125 125),(R Z4636 u109 109)⟩,⟨⟨Z938,Z6962,Z938,Z938⟩,(R (R (R Z2374 u14 14) u42 42) u48 48),Z3543,(R (R Z4994 u15 15) u109 109)⟩,⟨⟨Z1180,(R (R Z7165 u74 74) u108 108),Z1180,Z1180⟩,(R u53 Z2722 53),Z3841,Z5299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z5450 u91 91),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122),(R Z7277 u64 64),(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122),(R (R u90 (R (R Z1338 u74 74) u89 89) 90) u122 122)⟩,(R u53 Z2756 53),Z3884⟩,⟨⟨Z332,Z5583,Z332,Z332⟩,⟨(R u32 Z1618 32),(R Z7631 u64 64),(R u32 Z1618 32),(R u32 Z1618 32)⟩,(R u57 Z3000 57),Z4413⟩,⟨⟨(R (R u78 (R Z701 u74 74) 78) u110 110),Z5872,(R (R u78 (R Z701 u74 74) 78) u110 110),(R (R u78 (R Z701 u74 74) 78) u110 110)⟩,⟨Z2012,(R Z7834 u108 108),Z2012,Z2012⟩,Z3351,Z4701⟩,⟨⟨(R u68 Z1004 68),Z7025,(R u68 Z1004 68),(R u68 Z1004 68)⟩,(R u112 (R (R Z2506 u108 108) u110 110) 112),Z3677,(R (R Z5033 u15 15) u109 109)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z5485 u91 91) u109 109),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u90 Z1436 90),(R Z7361 u64 64),(R u90 Z1436 90),(R u90 Z1436 90)⟩,(R u53 Z2809 53),(R (R Z4088 u15 15) u107 107)⟩,⟨⟨(R u68 Z371 68),(R Z5721 u107 107),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R (R Z1813 u97 97) u107 107),(R Z7673 u108 108),(R (R Z1813 u97 97) u107 107),(R (R Z1813 u97 97) u107 107)⟩,(R Z3078 u64 64),Z4504⟩,⟨⟨Z745,Z6823,Z745,Z745⟩,Z2059,Z3417,(R (R Z4928 u15 15) u107 107)⟩,⟨⟨(R u117 Z1067 117),(R Z7075 u74 74),(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2639,Z3741,(R (R Z5214 u91 91) u109 109)⟩⟩,⟨⟨⟨(R u68 Z171 68),Z5526,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u32 (R u22 Z1502 22) 32),(R Z7433 u64 64),(R u32 (R u22 Z1502 22) 32),(R u32 (R u22 Z1502 22) 32)⟩,(R u117 Z2847 117),(R Z4224 u109 109)⟩,⟨⟨(R Z514 u15 15),(R Z5804 u107 107),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1871,(R Z7722 u64 64),Z1871,Z1871⟩,(R (R (R Z3207 u110 110) u122 122) u125 125),(R (R Z4592 u107 107) u109 109)⟩,⟨⟨(R u1 Z814 1),(R (R Z6900 u64 64) u74 74),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2252,Z3489,(R (R Z4964 u15 15) u91 91)⟩,⟨⟨Z1146,(R Z7130 u74 74),Z1146,Z1146⟩,Z2694,Z3803,Z5263⟩⟩,⟨⟨⟨(R u65 Z218 65),(R Z5557 u107 107),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1566,(R Z7551 u64 64),Z1566,Z1566⟩,Z2906,(R Z4348 u91 91)⟩,⟨⟨(R u68 Z577 68),(R Z5836 u109 109),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u98 Z1962 98),(R (R Z7790 u64 64) u108 108),(R u98 Z1962 98),(R u98 Z1962 98)⟩,(R (R Z3263 u123 123) u125 125),(R Z4644 u109 109)⟩,⟨⟨(R Z964 u91 91),Z6976,(R Z964 u91 91),(R Z964 u91 91)⟩,Z2415,Z3579,(R Z5000 u15 15)⟩,⟨⟨(R u22 Z1186 22),(R Z7197 u108 108),(R u22 Z1186 22),(R u22 Z1186 22)⟩,(R u53 Z2726 53),Z3860,Z5307⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R Z5456 u91 91) u109 109),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1358,(R (R Z7289 u64 64) u110 110),Z1358,Z1358⟩,(R u53 Z2761 53),(R Z3914 u91 91)⟩,⟨⟨(R u4 Z340 4),(R Z5675 u107 107),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z7639 u110 110),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,(R u57 Z3010 57),Z4469⟩,⟨⟨Z732,(R Z6733 u74 74),Z732,Z732⟩,⟨Z2025,(R Z7842 u64 64),Z2025,Z2025⟩,Z3359,Z4713⟩,⟨⟨(R u68 Z1012 68),(R Z7031 u110 110),(R u68 Z1012 68),(R u68 Z1012 68)⟩,(R Z2581 u34 34),Z3692,(R Z5044 u15 15)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z5496 u91 91),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1459,Z7398,Z1459,Z1459⟩,(R u53 Z2819 53),(R Z4104 u15 15)⟩,⟨⟨(R u68 Z378 68),(R Z5728 u109 109),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u4 Z1825 4),(R Z7677 u64 64),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R (R (R Z3102 u108 108) u122 122) u123 123),Z4512⟩,⟨⟨Z750,(R Z6828 u64 64),Z750,Z750⟩,(R u112 Z2071 112),Z3425,(R Z4933 u15 15)⟩,⟨⟨(R u22 Z1088 22),(R Z7080 u74 74),(R u22 Z1088 22),(R u22 Z1088 22)⟩,(R Z2662 u113 113),Z3763,(R Z5221 u91 91)⟩⟩,⟨⟨⟨Z175,Z5530,Z175,Z175⟩,⟨(R u90 (R u78 Z1532 78) 90),(R Z7452 u64 64),(R u90 (R u78 Z1532 78) 90),(R u90 (R u78 Z1532 78) 90)⟩,(R Z2880 u64 64),Z4244⟩,⟨⟨(R (R (R Z543 u73 73) u91 91) u107 107),(R Z5813 u107 107),(R (R (R Z543 u73 73) u91 91) u107 107),(R (R (R Z543 u73 73) u91 91) u107 107)⟩,⟨(R u117 Z1900 117),Z7752,(R u117 Z1900 117),(R u117 Z1900 117)⟩,(R Z3232 u64 64),(R Z4612 u107 107)⟩,⟨⟨Z864,Z6914,Z864,Z864⟩,Z2299,Z3506,(R (R Z4971 u15 15) u109 109)⟩,⟨⟨Z1158,(R (R Z7141 u74 74) u110 110),Z1158,Z1158⟩,Z2705,Z3827,(R Z5281 u107 107)⟩⟩,⟨⟨⟨(R u78 Z263 78),(R Z5564 u109 109),(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1594,Z7568,Z1594,Z1594⟩,Z2910,(R Z4363 u91 91)⟩,⟨⟨Z599,Z5858,Z599,Z599⟩,⟨(R Z1974 u110 110),(R Z7818 u108 108),(R Z1974 u110 110),(R Z1974 u110 110)⟩,Z3295,Z4677⟩,⟨⟨Z970,(R Z6981 u64 64),Z970,Z970⟩,(R u112 Z2436 112),Z3594,(R Z5006 u15 15)⟩,⟨⟨(R u32 (R u22 Z1197 22) 32),(R Z7234 u110 110),(R u32 (R u22 Z1197 22) 32),(R u32 (R u22 Z1197 22) 32)⟩,(R u53 Z2735 53),Z3868,Z5312⟩⟩⟩,⟨⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z5462 u91 91),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1367,Z7320,Z1367,Z1367⟩,(R u117 Z2781 117),Z3966⟩,⟨⟨(R u4 Z347 4),(R Z5679 u107 107),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u106 (R u98 Z1749 98) 106),(R Z7651 u64 64),(R u106 (R u98 Z1749 98) 106),(R u106 (R u98 Z1749 98) 106)⟩,(R u57 Z3014 57),(R Z4481 u109 109)⟩,⟨⟨Z736,(R Z6745 u74 74),Z736,Z736⟩,⟨Z2029,(R Z7852 u64 64),Z2029,Z2029⟩,Z3380,Z4724⟩,⟨⟨Z1023,(R Z7038 u74 74),Z1023,Z1023⟩,(R u98 Z2598 98),Z3726,(R Z5051 u15 15)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z5504 u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1472,Z7423,Z1472,Z1472⟩,(R u117 Z2833 117),(R Z4115 u15 15)⟩,⟨⟨(R u1 Z392 1),Z5747,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u4 Z1837 4),(R (R Z7684 u64 64) u110 110),(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u57 (R u53 Z3123 53) 57),Z4532⟩,⟨⟨Z755,Z6867,Z755,Z755⟩,Z2194,Z3443,(R (R Z4952 u15 15) u91 91)⟩,⟨⟨(R u22 Z1098 22),(R Z7109 u74 74),(R u22 Z1098 22),(R u22 Z1098 22)⟩,Z2667,Z3780,(R Z5227 u109 109)⟩⟩,⟨⟨⟨(R u1 Z182 1),Z5537,(R u1 Z182 1),(R u1 Z182 1)⟩,⟨Z1553,Z7477,Z1553,Z1553⟩,(R Z2885 u64 64),(R Z4316 u91 91)⟩,⟨⟨(R u4 Z551 4),(R Z5824 u109 109),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1928,(R (R Z7762 u64 64) u108 108),Z1928,Z1928⟩,Z3237,(R Z4620 u107 107)⟩,⟨⟨(R u90 Z905 90),Z6934,(R u90 Z905 90),(R u90 Z905 90)⟩,(R Z2320 u41 41),Z3531,(R Z4977 u15 15)⟩,⟨⟨Z1165,(R (R Z7158 u74 74) u108 108),Z1165,Z1165⟩,Z2716,Z3832,(R Z5288 u109 109)⟩⟩,⟨⟨⟨(R Z303 u15 15),Z5574,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z7577 u64 64),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,(R u57 Z2918 57),Z4380⟩,⟨⟨(R u78 Z628 78),Z5862,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1984,(R Z7822 u64 64),Z1984,Z1984⟩,(R u112 Z3302 112),Z4685⟩,⟨⟨(R u4 Z980 4),(R Z7005 u110 110),(R u4 Z980 4),(R u4 Z980 4)⟩,(R u112 Z2488 112),Z3614,(R Z5011 u15 15)⟩,⟨⟨(R Z1233 u96 96),(R Z7252 u108 108),(R Z1233 u96 96),(R Z1233 u96 96)⟩,(R u117 Z2741 117),Z3876,(R Z5426 u91 91)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p18183 ok18183)
