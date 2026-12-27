import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s33783 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3244337) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 1026933971449659420) (lf 11476983971) (lf 11476983971)) (node (lf 139100906021045) (lf 1022398488803180558) (lf 139100906021045) (lf 139100906021045)) (node (lf 6510321697) (lf 7010609501709550452748) (lf 6510321697) (lf 6510321697))) (node (node (lf 7379454317793767374980) (lf 3514795) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 3154485291) (lf 126455514972206) (lf 3154485291) (lf 3154485291)) (node (lf 5436416071) (lf 1130522263792844822) (lf 5436416071) (lf 5436416071)) (node (lf 1007725) (lf 7010555462912068419604) (lf 1007725) (lf 1007725))) (node (node (lf 10134659219) (lf 136348502523932) (lf 10134659219) (lf 10134659219)) (node (lf 11215841098488869093392) (lf 119859250413626) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535523156041) (lf 124805710479398) (lf 44535523156041) (lf 44535523156041)) (node (lf 137454121795762) (lf 990876586591518746) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 120409073868939) (lf 1117004866834595916) (lf 120409073868939) (lf 120409073868939)) (node (lf 105015777091763) (lf 9298086866831360507980) (lf 105015777091763) (lf 105015777091763)) (node (lf 15101272217) (lf 124809065988176) (lf 15101272217) (lf 15101272217)) (node (lf 3260675) (lf 990893079265935416) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1138823) (lf 3391803) (lf 1138823) (lf 1138823)) (node (lf 125905692598437) (lf 1144039658134208540) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819325111) (lf 1130507969604599822) (lf 12819325111) (lf 12819325111)) (node (lf 1892579) (lf 5903633721598635327502) (lf 1892579) (lf 1892579))) (node (node (lf 42333143965709) (lf 3506539) (lf 42333143965709) (lf 42333143965709)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (node (lf 1663051) (lf 1022435873004388378) (lf 1663051) (lf 1663051)) (node (lf 2056395) (lf 6125039690877872898070) (lf 2056395) (lf 2056395))) (node (node (lf 10182836931263069331460) (lf 12214919222) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 3557187619) (lf 9372080998813587701818) (lf 3557187619) (lf 3557187619)) (node (lf 14698602707) (lf 1130506872911527992) (lf 14698602707) (lf 14698602707)) (node (lf 7986667575) (lf 7010591498306157215776) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129505521677) (lf 1144037459715145824) (lf 51129505521677) (lf 51129505521677)) (node (lf 11511308765289750364184) (lf 9150593980134220103758) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 14698569931) (lf 6124985642184786214924) (lf 14698569931) (lf 14698569931)) (node (lf 3211535) (lf 8117459212916736180292) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1220741) (lf 3391821) (lf 1220741) (lf 1220741)) (node (lf 127005338443943) (lf 117659287601196) (lf 127005338443943) (lf 127005338443943)) (node (lf 8338874188302428700867) (lf 1022407285298987028) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 108203214782563847118798886) (lf 8117414147233648443406) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 9961448974183116652550) (lf 3441021) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 103915460010125) (lf 9372062981116543303732) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688581) (lf 1022425977802244128) (lf 51132458688581) (lf 51132458688581)) (node (lf 7449731119) (lf 8117423158830949711894) (lf 7449731119) (lf 7449731119))) (node (node (lf 1253401) (lf 13691314252) (lf 1253401) (lf 1253401)) (node (lf 33538930286629) (lf 138552290541646) (lf 33538930286629) (lf 33538930286629)) (node (lf 118761350267028) (lf 1022425979681292348) (lf 118761350267028) (lf 118761350267028)) (node (lf 1007707) (lf 990879885126402080) (lf 1007707) (lf 1007707))) (node (node (lf 12819112079) (lf 12080021532) (lf 12819112079) (lf 12819112079)) (node (lf 34638710399027) (lf 9298194964217533874272) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101305051) (lf 6789095450437302304780) (lf 15101305051) (lf 15101305051)) (lf 3162395))) (node (node (node (lf 79791760605869320014184452) (lf 3490135) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 3825541157) (lf 7527091332868290822190) (lf 3825541157) (lf 3825541157)) (node (lf 47834058006599) (lf 1022401787874983958) (lf 47834058006599) (lf 47834058006599)) (node (lf 13282196222757233557544) (lf 8117261028144852451348) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 3288473613) (lf 139647037456389) (lf 3288473613) (lf 3288473613)) (node (lf 97318524510375) (lf 9298077847537477845046) (lf 97318524510375) (lf 97318524510375)) (node (lf 120960038027404) (lf 1022425978070679588) (lf 120960038027404) (lf 120960038027404)) (node (lf 958563) (lf 7010555466210603302938) (lf 958563) (lf 958563))) (node (node (lf 12416393365) (lf 15301927012) (lf 12416393365) (lf 12416393365)) (node (lf 101716973625493) (lf 126458870415456) (lf 101716973625493) (lf 101716973625493)) (node (lf 14430036119) (lf 1044959920871243838) (lf 14430036119) (lf 14430036119)) (node (lf 8523800687) (lf 8117396146029278461990) (lf 8523800687) (lf 8523800687))) (node (node (lf 53328528777233) (lf 15033171996) (lf 53328528777233) (lf 53328528777233)) (node (lf 9224227824150620029082) (lf 1022407284762116108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1843407) (lf 6125057699778824273932) (lf 1843407) (lf 1843407)) (lf 3162407)))) (node (node (node (node (lf 155655) (lf 3424565) (lf 155655) (lf 155655)) (node (lf 55528894275619) (lf 1144027563506122780) (lf 55528894275619) (lf 55528894275619)) (node (lf 1135011022429913260) (lf 1022401787338113038) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6510223393) (lf 8117414146134136815628) (lf 6510223393) (lf 6510223393))) (node (node (lf 1812062219) (lf 3457381) (lf 1812062219) (lf 1812062219)) (node (lf 3154468899) (lf 8265069182209072152622) (lf 3154468899) (lf 3154468899)) (node (lf 5973286981) (lf 1022405086678351898) (lf 5973286981) (lf 5973286981)) (node (lf 909387) (lf 846758099175309332) (lf 909387) (lf 909387))) (node (node (lf 10403111059) (lf 11543814188) (lf 10403111059) (lf 10403111059)) (node (lf 1369121227708629008) (lf 136351925076026) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 12396576851988690042896) (lf 1044959919260631078) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389566565) (lf 6936714450018637217824) (lf 8389566565) (lf 8389566565))) (node (node (lf 33537319477275) (lf 1008919575289135182) (lf 33537319477275) (lf 33537319477275)) (node (lf 855785096552530086) (lf 8412724216084984234060) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 136904298930329) (lf 1022438076188426328) (lf 136904298930329) (lf 136904298930329)) (node (lf 3383707) (lf 8117450201319434911804) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1204363) (lf 3522875) (lf 1204363) (lf 1204363)) (node (lf 8412526037914533249156) (lf 6715398563727063498796) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12819292335) (lf 1130512367651176462) (lf 12819292335) (lf 12819292335)) (node (lf 57731139018789) (lf 5903651735997144842254) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 81000834017446539126980612) (lf 3359091) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90673421238059478307651620) (lf 117659824472116) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893214411) (lf 1022407286104293408) (lf 13893214411) (lf 13893214411)) (node (lf 8389501029) (lf 7969714098252183502870) (lf 8389501029) (lf 8389501029))) (node (node (lf 810731505810817156) (lf 1008906381149601846) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12282405043) (lf 123158993305676) (lf 12282405043) (lf 12282405043)) (node (lf 14698569875) (lf 1130512370469748792) (lf 14698569875) (lf 14698569875)) (node (lf 8120901689) (lf 7010609512704666730528) (lf 8120901689) (lf 8120901689))) (node (node (lf 51131384569877) (lf 1144040758250029158) (lf 51131384569877) (lf 51131384569877)) (node (lf 136901614297269) (lf 9298276019115222040654) (lf 136901614297269) (lf 136901614297269)) (node (lf 9224362949183415074970) (lf 7010429357724455305228) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3326223))) (node (node (node (lf 122887) (lf 3408207) (lf 122887) (lf 122887)) (node (lf 127005875364007) (lf 126455380754476) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953832472922519257092) (lf 1022421578950361108) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1071984270166999238) (lf 8117540248023215046670) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 11745239183) (lf 3359103) (lf 11745239183) (lf 11745239183)) (node (lf 846771849111306380) (lf 9150422830154240180278) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 44535388872717) (lf 1022435873407041568) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958063) (lf 6936696432321592819738) (lf 1958063) (lf 1958063))) (node (node (lf 5972893719) (lf 14362402902) (lf 5972893719) (lf 5972893719)) (node (lf 64324987297813) (lf 125358687682646) (lf 64324987297813) (lf 64324987297813)) (node (lf 48934106587159) (lf 1022435875286089788) (lf 48934106587159) (lf 48934106587159)) (node (lf 2056411) (lf 7010510435711887654948) (lf 2056411) (lf 2056411))) (node (node (lf 12819062935) (lf 1135006070465789980) (lf 12819062935) (lf 12819062935)) (node (lf 94905178124558541550665754) (lf 9371981942711529554020) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353243) (lf 7969687071156861091852) (lf 16980353243) (lf 16980353243)) (lf 3522845))) (node (node (node (lf 1384583) (lf 3277145) (lf 1384583) (lf 1384583)) (node (lf 7046897705) (lf 9371765740242601426990) (lf 7046897705) (lf 7046897705)) (node (lf 98531217821732469624815622) (lf 1022408384944848918) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 15638257865) (lf 6936696429023057936404) (lf 15638257865) (lf 15638257865))) (node (node (lf 5436219409) (lf 98965106622492) (lf 5436219409) (lf 5436219409)) (node (lf 97318524477583) (lf 8265123229802647207990) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523139655) (lf 1022435873675477028) (lf 44535523139655) (lf 44535523139655)) (node (lf 974931) (lf 8117396139432208695322) (lf 974931) (lf 974931))) (node (node (lf 14564139161) (lf 16644104312) (lf 14564139161) (lf 14564139161)) (node (lf 828761849185206420) (lf 126459138850916) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 66526963769431) (lf 138001863278660) (lf 66526963769431) (lf 66526963769431)) (node (lf 140204511707326) (lf 855775194034716710) (lf 140204511707326) (lf 140204511707326))) (node (node (lf 1297089471455658000) (lf 16912449564) (lf 1297089471455658000) (lf 1297089471455658000)) (node (lf 1548349) (lf 1022420478901846028) (lf 1548349) (lf 1548349)) (node (lf 1794255) (lf 7969732107153134878732) (lf 1794255) (lf 1794255)) (lf 3309863)))) (node (node (node (node (lf 548875) (lf 3473719) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 1008926169741606940) (lf 55528894341157) (lf 55528894341157)) (node (lf 138551150149804) (lf 1130493675953225742) (lf 138551150149804) (lf 138551150149804)) (node (lf 15101272225) (lf 8117423153333391573004) (lf 15101272225) (lf 15101272225))) (node (node (lf 13624254603) (lf 3424615) (lf 13624254603) (lf 13624254603)) (node (lf 12550774955) (lf 9298167915131978907694) (lf 12550774955) (lf 12550774955)) (node (lf 7047159881) (lf 1022413882771505178) (lf 7047159881) (lf 7047159881)) (node (lf 614443) (lf 7969849205141493235732) (lf 614443) (lf 614443))) (node (node (lf 14161240211) (lf 1008901983103090734) (lf 14161240211) (lf 14161240211)) (node (lf 11879702697) (lf 9371873833230728282170) (lf 11879702697) (lf 11879702697)) (node (lf 1728595) (lf 1022425978875985968) (lf 1728595) (lf 1728595)) (node (lf 8121147495) (lf 6494001599448057430048) (lf 8121147495) (lf 8121147495))) (node (node (lf 51129237069845) (lf 1135024762902249558) (lf 51129237069845) (lf 51129237069845)) (node (lf 855784546461073558) (lf 8486466157483194499150) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 12765696388745191374922) (lf 6124958620587021942796) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 3260681) (lf 8117540273311982485564) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1597587) (lf 3195205) (lf 1597587) (lf 1597587)) (node (lf 30239724216359) (lf 98967589650476) (lf 30239724216359) (lf 30239724216359)) (node (lf 1144019321196298414) (lf 1130522263255973902) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 128108474179749) (lf 6493974567954688507918) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 112711552868493) (lf 3252619) (lf 112711552868493) (lf 112711552868493)) (node (lf 97318390292645) (lf 126455917625396) (lf 97318390292645) (lf 97318390292645)) (node (lf 13893198019) (lf 1022418281220735008) (lf 13893198019) (lf 13893198019)) (node (lf 8389500973) (lf 8117315072439892623382) (lf 8389500973) (lf 8389500973))) (node (node (lf 84023517546404981246148614) (lf 12483338298) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 12550856883) (lf 138552156323916) (lf 12550856883) (lf 12550856883)) (node (lf 14832787653) (lf 1022435875017654328) (lf 14832787653) (lf 14832787653)) (node (lf 16712007896) (lf 8117414157129253093408) (lf 16712007896) (lf 16712007896))) (node (node (lf 85837127663781805736230924) (lf 1008900880973791260) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 136901614280857) (lf 9298167937122211463254) (lf 136901614280857) (lf 136901614280857)) (node (lf 53332555816989) (lf 5903633720499123699724) (lf 53332555816989) (lf 53332555816989)) (lf 3277077))) (node (node (node (lf 1171591) (lf 3211601) (lf 1171591) (lf 1171591)) (node (lf 8486322024707362447494) (lf 8265069181109560524844) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 13758931139) (lf 1130512368053829652) (lf 13758931139) (lf 13758931139)) (node (lf 1908841) (lf 5903651739295679725588) (lf 1908841) (lf 1908841))) (node (node (lf 13892968591) (lf 3473791) (lf 13892968591) (lf 13892968591)) (node (lf 26941189316623) (lf 117659958689846) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344827939109294114947084) (lf 1044959918857977888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 17114718383) (lf 8117288053041151606810) (lf 17114718383) (lf 17114718383))) (node (node (lf 3825475609) (lf 14630838362) (lf 3825475609) (lf 3825475609)) (node (lf 103916265447603) (lf 139652339056726) (lf 103916265447603) (lf 103916265447603)) (node (lf 12618104419557713788950) (lf 1130524465366270012) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8389566557) (lf 8117396144929766834212) (lf 8389566557) (lf 8389566557))) (node (node (lf 1564827) (lf 1144014369366392860) (lf 1564827) (lf 1564827)) (node (lf 105016045559987) (lf 124807858315334) (lf 105016045559987) (lf 105016045559987)) (node (lf 139103322218701) (lf 6493974566855176880140) (lf 139103322218701) (lf 139103322218701)) (lf 3277089))) (node (node (node (lf 1384581) (lf 3391835) (lf 1384581) (lf 1384581)) (node (lf 15637749927) (lf 9150422825756193669166) (lf 15637749927) (lf 15637749927)) (node (lf 127008023109831) (lf 1130506870629826582) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638241481) (lf 8117288049742616723476) (lf 15638241481) (lf 15638241481))) (node (node (lf 10805715085) (lf 1105948) (lf 10805715085) (lf 10805715085)) (node (lf 131403384938639) (lf 9150611981338590085174) (lf 131403384938639) (lf 131403384938639)) (node (lf 12322920481182758551622) (lf 1022418281623388198) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 679987) (lf 846761397710192666) (lf 679987) (lf 679987))) (node (node (lf 10404224881745549475850) (lf 16912539772) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 34638441930791) (lf 136354877866086) (lf 34638441930791) (lf 34638441930791)) (node (lf 12691900407449987383320) (lf 1044959921273897028) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 8389599329) (lf 7010609521500759752752) (lf 8389599329) (lf 8389599329))) (node (node (lf 15100813457) (lf 1008918473160097820) (lf 15100813457) (lf 15100813457)) (node (lf 33539064438813) (lf 1130512367516958732) (lf 33539064438813) (lf 33539064438813)) (node (lf 2089167) (lf 7010555458514021908492) (lf 2089167) (lf 2089167)) (lf 3506477)))) (node (node (node (node (lf 1138821) (lf 3227961) (lf 1138821) (lf 1138821)) (node (lf 99517413499043) (lf 1035951066443415580) (lf 99517413499043) (lf 99517413499043)) (node (lf 69823216705583) (lf 1022418280012775438) (lf 69823216705583) (lf 69823216705583)) (node (lf 843875) (lf 5903624714399380570126) (lf 843875) (lf 843875))) (node (node (lf 13624369291) (lf 3342697) (lf 13624369291) (lf 13624369291)) (node (lf 11745452171) (lf 9372062977818008420398) (lf 11745452171) (lf 11745452171)) (node (lf 14564270277) (lf 1022421579353014298) (lf 14564270277) (lf 14564270277)) (node (lf 1958091) (lf 5903651740395191353366) (lf 1958091) (lf 1958091))) (node (node (lf 29139004497941) (lf 927840488345157684) (lf 29139004497941) (lf 29139004497941)) (node (lf 797232803100295312) (lf 9298167921729048674362) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 1761491) (lf 1130524464560963632) (lf 1761491) (lf 1761491)) (node (lf 8523800663) (lf 6936768493214165762080) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143888187405) (lf 1026943869269082208) (lf 18143888187405) (lf 18143888187405)) (node (lf 66524279136309) (lf 8486484171881704013902) (lf 66524279136309) (lf 66524279136309)) (node (lf 12765696388194831515674) (lf 8117206980551277395980) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3195149) (lf 972881979022901310) (lf 3195149) (lf 3195149)))) (node (node (node (lf 172037) (lf 3162439) (lf 172037) (lf 172037)) (node (lf 56628540203047) (lf 9297996777246626889772) (lf 56628540203047) (lf 56628540203047)) (node (lf 13624713411) (lf 1022399588717477908) (lf 13624713411) (lf 13624713411)) (node (lf 1892455) (lf 7010501416418004992014) (lf 1892455) (lf 1892455))) (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 103915460059277) (lf 8486430114392524308532) (lf 103915460059277) (lf 103915460059277)) (node (lf 14698504331) (lf 1022421579755667488) (lf 14698504331) (lf 14698504331)) (node (lf 7449927759) (lf 8117396137233185439766) (lf 7449927759) (lf 7449927759))) (node (node (lf 12282159251) (lf 1008908580172857402) (lf 12282159251) (lf 12282159251)) (node (lf 12550824083) (lf 123159127523406) (lf 12550824083) (lf 12550824083)) (node (lf 14564237461) (lf 1044959920468590648) (lf 14564237461) (lf 14564237461)) (node (lf 136904768684216) (lf 882793493264105504) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 1319067) (lf 11677319196) (lf 1319067) (lf 1319067)) (node (lf 9150418326558640242840) (lf 9298167939321234718810) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 68725987057741) (lf 8117243009348296425484) (lf 68725987057741) (lf 68725987057741)) (lf 3227927))) (node (node (node (lf 204817) (lf 3342673) (lf 204817) (lf 204817)) (node (lf 3288670247) (lf 9372080991117006307372) (lf 3288670247) (lf 3288670247)) (node (lf 15369576645) (lf 1130522263658627092) (lf 15369576645) (lf 15369576645)) (node (lf 66527500754985) (lf 6936669407425293664276) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 2214731791) (lf 3309953) (lf 2214731791) (lf 2214731791)) (node (lf 34637770743823) (lf 126456051843126) (lf 34637770743823) (lf 34637770743823)) (node (lf 121509793849485) (lf 1130506871569350692) (lf 121509793849485) (lf 121509793849485)) (node (lf 15973810352) (lf 6789149501329412243482) (lf 15973810352) (lf 15973810352))) (node (node (lf 10805780631) (lf 15033491552) (lf 10805780631) (lf 10805780631)) (node (lf 103915996995733) (lf 136354072559706) (lf 103915996995733) (lf 103915996995733)) (node (lf 14564384919) (lf 124807321092158) (lf 14564384919) (lf 14564384919)) (node (lf 16980590812) (lf 8117423166527531106340) (lf 16980590812) (lf 16980590812))) (node (node (lf 1564815) (lf 13690830876) (lf 1564815) (lf 1564815)) (node (lf 103916399648923) (lf 1022401787203895308) (lf 103916399648923) (lf 103916399648923)) (node (lf 17114603739) (lf 7231844329804901122060) (lf 17114603739) (lf 17114603739)) (lf 3178789))) (node (node (node (lf 1646737) (lf 3539291) (lf 1646737) (lf 1646737)) (node (lf 12416589993) (lf 117659421818926) (lf 12416589993) (lf 12416589993)) (node (lf 8486466157489772093574) (lf 1130512368188047382) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 16712016041) (lf 8117306064141126238228) (lf 16712016041) (lf 16712016041))) (node (node (lf 1543675923) (lf 123154362794012) (lf 1543675923) (lf 1543675923)) (node (lf 8781505959783715651726) (lf 9372062982216054931510) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893197967) (lf 1130507971215212582) (lf 13893197967) (lf 13893197967)) (node (lf 2056371) (lf 855768596964950042) (lf 2056371) (lf 2056371))) (node (node (lf 12550627467) (lf 17046757502) (lf 12550627467) (lf 12550627467)) (node (lf 34638307581975) (lf 139654620758136) (lf 34638307581975) (lf 34638307581975)) (node (lf 136904298930391) (lf 1130522267014070342) (lf 136904298930391) (lf 136904298930391)) (node (lf 211114555015264) (lf 8117414170323392626744) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 87650737709102135901454371) (lf 1135019264605519900) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 68723570810925) (lf 1130522263121756172) (lf 68723570810925) (lf 68723570810925)) (node (lf 6510321753) (lf 7305739392490930634764) (lf 6510321753) (lf 6510321753)) (lf 3457327))))) (node (node (node (node (node (lf 286725) (lf 3260721) (lf 286725) (lf 286725)) (node (lf 12013854883) (lf 1035941170838618140) (lf 12013854883) (lf 12013854883)) (node (lf 139100906021037) (lf 1130484879860072462) (lf 139100906021037) (lf 139100906021037)) (node (lf 6510288977) (lf 7305757406889440149516) (lf 6510288977) (lf 6510288977))) (node (node (lf 1138699) (lf 3375461) (lf 1138699) (lf 1138699)) (node (lf 3020251171) (lf 136351119769646) (lf 3020251171) (lf 3020251171)) (node (lf 5973286983) (lf 1022438071759241238) (lf 5973286983) (lf 5973286983)) (node (lf 893003) (lf 8117360107336654782484) (lf 893003) (lf 893003))) (node (node (lf 10403094675) (lf 138547525812252) (lf 10403094675) (lf 10403094675)) (node (lf 11215841098488869093392) (lf 123157785346106) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53331750412365) (lf 137999850012710) (lf 53331750412365) (lf 53331750412365)) (node (lf 8389599349) (lf 8117540254620284813338) (lf 8389599349) (lf 8389599349))) (node (node (lf 981886983751221386) (lf 1135019265344110668) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 105015777091751) (lf 8265105227498765598796) (lf 105015777091751) (lf 105015777091751)) (node (lf 16711885001) (lf 138003205521488) (lf 16711885001) (lf 16711885001)) (node (lf 3416479) (lf 8117540271112959230008) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 1135033558256893980) (lf 125906229502117) (lf 125906229502117)) (node (lf 140200551866551) (lf 1022424877082640398) (lf 140200551866551) (lf 140200551866551)) (node (lf 1859779) (lf 6124994650483552600078) (lf 1859779) (lf 1859779))) (node (node (lf 42334217805837) (lf 3539307) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 9297996781644673400884) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302231115) (lf 1022438072027676698) (lf 5302231115) (lf 5302231115)) (node (lf 2056363) (lf 6789122477532624715798) (lf 2056363) (lf 2056363))) (node (node (lf 10268876947) (lf 927841587856785462) (lf 10268876947) (lf 10268876947)) (node (lf 3557187603) (lf 113263388508236) (lf 3557187603) (lf 3557187603)) (node (lf 14430134467) (lf 1130507972423172152) (lf 14430134467) (lf 14430134467)) (node (lf 2039929) (lf 828750297735561248) (lf 2039929) (lf 2039929))) (node (node (lf 51131384602653) (lf 1035953267681312868) (lf 51131384602653) (lf 51131384602653)) (node (lf 94300641405253634983526424) (lf 9298167932724164952142) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 14698569883) (lf 6493920523659648335884) (lf 14698569883) (lf 14698569883)) (node (lf 3244303) (lf 990910671452045392) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1351813) (lf 3440973) (lf 1351813) (lf 1351813)) (node (lf 100617059360931) (lf 119858310889516) (lf 100617059360931) (lf 100617059360931)) (node (lf 1613893) (lf 1022408384810631188) (lf 1613893) (lf 1613893)) (node (lf 108203214782563297027211302) (lf 8117423154432903200782) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 9961593089371192508422) (lf 3473789) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 846773498580123812) (lf 102266795671606) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 42336231399437) (lf 1130512368859136032) (lf 42336231399437) (lf 42336231399437)) (node (lf 1958119) (lf 6125039693076896153626) (lf 1958119) (lf 1958119))) (node (node (lf 1677910037) (lf 13825515598) (lf 1677910037) (lf 1677910037)) (node (lf 33538930286613) (lf 139651802185806) (lf 33538930286613) (lf 33538930286613)) (node (lf 120960373522580) (lf 1130512370738184252) (lf 120960373522580) (lf 120960373522580)) (node (lf 1007675) (lf 8117540257918819696672) (lf 1007675) (lf 1007675))) (node (node (lf 1319055) (lf 918833285130780700) (lf 1319055) (lf 1319055)) (node (lf 34638710399003) (lf 9371981940512506298464) (lf 34638710399003) (lf 34638710399003)) (node (lf 123709890977997) (lf 6936669403027247153164) (lf 123709890977997) (lf 123709890977997)) (lf 3277083))) (node (node (node (lf 1106053) (lf 3178841) (lf 1106053) (lf 1106053)) (node (lf 7046766629) (lf 8264961095818015064110) (lf 7046766629) (lf 7046766629)) (node (lf 56630151012419) (lf 1022405086409916438) (lf 56630151012419) (lf 56630151012419)) (node (lf 15638257893) (lf 6125039689778361270292) (lf 15638257893) (lf 15638257893))) (node (node (lf 5435957261) (lf 95666437472284) (lf 5435957261) (lf 5435957261)) (node (lf 105015240155307) (lf 9371873831031705026614) (lf 105015240155307) (lf 105015240155307)) (node (lf 990904631520952460) (lf 1130512369127571492) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 958547) (lf 8117360110635189665818) (lf 958547) (lf 958547))) (node (node (lf 14563877013) (lf 15436128358) (lf 14563877013) (lf 14563877013)) (node (lf 103915996881045) (lf 136354475212896) (lf 103915996881045) (lf 103915996881045)) (node (lf 972895731106496662) (lf 1022425980218163268) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 8523735103) (lf 7010609516003201613862) (lf 8523735103) (lf 8523735103))) (node (node (lf 1297054836503805968) (lf 15301640220) (lf 1297054836503805968) (lf 1297054836503805968)) (node (lf 9224227824150619963546) (lf 1022408384273760268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 2089185) (lf 6936714439023520940044) (lf 2089185) (lf 2089185)) (lf 3211559)))) (node (node (node (node (lf 548871) (lf 3473717) (lf 548871) (lf 548871)) (node (lf 29140078370853) (lf 1008923970718318620) (lf 29140078370853) (lf 29140078370853)) (node (lf 138551150198964) (lf 1022405085873045518) (lf 138551150198964) (lf 138551150198964)) (node (lf 12986944727638820388896) (lf 7231979437793722482700) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 9597722763) (lf 3539301) (lf 9597722763) (lf 9597722763)) (node (lf 3959808043) (lf 9298086850338686091310) (lf 3959808043) (lf 3959808043)) (node (lf 7047028805) (lf 1130491477735243802) (lf 7047028805) (lf 7047028805)) (node (lf 909355) (lf 7969840197942238478356) (lf 909355) (lf 909355))) (node (node (lf 12013723795) (lf 11543830572) (lf 12013723795) (lf 12013723795)) (node (lf 97318524526761) (lf 138550948364346) (lf 97318524526761) (lf 97318524526761)) (node (lf 12396644407632502292496) (lf 1022420481317765168) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 8389566517) (lf 738678305187987488) (lf 8389566517) (lf 8389566517))) (node (node (lf 51129505521691) (lf 1135020364855738446) (lf 51129505521691) (lf 51129505521691)) (node (lf 855785096552530070) (lf 8486511192379956658252) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 9150593986187843141784) (lf 1044959922616074328) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3178761) (lf 8117459208518689669180) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335435) (lf 3162431) (lf 1335435) (lf 1335435)) (node (lf 8412526040113556504708) (lf 95669054717996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 140200551833775) (lf 124804099866638) (lf 140200551833775) (lf 140200551833775)) (node (lf 107598678076773038304280644) (lf 6125012664882062114830) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 95117487743115) (lf 3391859) (lf 95117487743115) (lf 95117487743115)) (node (lf 90673421238059478307651596) (lf 119858847760436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 13758980291) (lf 1022408385615937568) (lf 13758980291) (lf 13758980291)) (node (lf 7315693645) (lf 8117288050842128351254) (lf 7315693645) (lf 7315693645))) (node (node (lf 1237015) (lf 1035927978913873974) (lf 1237015) (lf 1237015)) (node (lf 12550840499) (lf 125358016593996) (lf 12550840499) (lf 12550840499)) (node (lf 14832836819) (lf 124806918438968) (lf 14832836819) (lf 14832836819)) (node (lf 66527500640313) (lf 7305757417884556427296) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51131384569869) (lf 11543085084) (lf 51131384569869) (lf 51131384569869)) (node (lf 136901614297257) (lf 8265123247394833252438) (lf 136901614297257) (lf 136901614297257)) (node (lf 1810525) (lf 666609716033650700) (lf 1810525) (lf 1810525)) (lf 3178773))) (node (node (node (lf 188423) (lf 3440975) (lf 188423) (lf 188423)) (node (lf 6715398561535624495238) (lf 136350985551916) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 11953940559313576148996) (lf 1130507970007253012) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1071984270166999206) (lf 5903633724897170210836) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 13892722831) (lf 3383707) (lf 13892722831) (lf 13892722831)) (node (lf 846773498580074636) (lf 9297996782744185028662) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 51132727140365) (lf 1130522264463933472) (lf 51132727140365) (lf 51132727140365)) (node (lf 17114718439) (lf 7010483408616565243930) (lf 17114718439) (lf 17114718439))) (node (node (lf 2214797333) (lf 14630469637) (lf 2214797333) (lf 2214797333)) (node (lf 93091568025198314593337380) (lf 126458199326806) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 48934106488855) (lf 1130522266342981692) (lf 48934106488855) (lf 48934106488855)) (node (lf 2056379) (lf 7010555471708161441828) (lf 2056379) (lf 2056379))) (node (node (lf 1269911) (lf 837769590141796380) (lf 1269911) (lf 1269911)) (node (lf 94905178124558541550600218) (lf 9372063007504822370404) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 139103053766861) (lf 8117261023746805940236) (lf 139103053766861) (lf 139103053766861)) (lf 3178785))) (node (node (node (lf 1646727) (lf 3293529) (lf 1646727) (lf 1646727)) (node (lf 11342766245) (lf 102266258800686) (lf 11342766245) (lf 11342766245)) (node (lf 127007486189767) (lf 1022413882503069718) (lf 127007486189767) (lf 127007486189767)) (node (lf 136904835915977) (lf 7010483405318030360596) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 9731956877) (lf 100064618266652) (lf 9731956877) (lf 9731956877)) (node (lf 105015240155279) (lf 9371927874227233570870) (lf 105015240155279) (lf 105015240155279)) (node (lf 44535523106831) (lf 1022438072698765348) (lf 44535523106831) (lf 44535523106831)) (node (lf 974899) (lf 7010609509406131847194) (lf 974899) (lf 974899))) (node (node (lf 7969822190145161576596) (lf 16912449541) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 846776247694688404) (lf 136354743648356) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12691792317210438467608) (lf 1022435875822960708) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 8523849849) (lf 8117423167627042734118) (lf 8523849849) (lf 8523849849))) (node (node (lf 1297089471455625232) (lf 17046683676) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 33539064504365) (lf 1022421578413490188) (lf 33539064504365) (lf 33539064504365)) (node (lf 2089179) (lf 7010510422517748121612) (lf 2089179) (lf 2089179)) (lf 3375405)))) (node (node (node (node (lf 286739) (lf 3506487) (lf 286739) (lf 286739)) (node (lf 88253503491431971867082756) (lf 1135026961187029020) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1564735) (lf 1022408384407977998) (lf 1564735) (lf 1564735)) (node (lf 123709890961569) (lf 972854491232206860) (lf 123709890961569) (lf 123709890961569))) (node (node (lf 10403045515) (lf 3457383) (lf 10403045515) (lf 10403045515)) (node (lf 11611234443) (lf 9371954891426951331886) (lf 11611234443) (lf 11611234443)) (node (lf 13490512069) (lf 1022418280818081818) (lf 13490512069) (lf 13490512069)) (node (lf 109412288176133264657432618) (lf 8117423157731438084116) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7748434236364146507923) (lf 1144009971924451374) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11879702673) (lf 8265105217603160948794) (lf 11879702673) (lf 11879702673)) (node (lf 6107619411) (lf 124806381568048) (lf 6107619411) (lf 6107619411)) (node (lf 8121147479) (lf 6789149504627947126816) (lf 8121147479) (lf 8121147479))) (node (node (lf 33537051025421) (lf 1144031962157006934) (lf 33537051025421) (lf 33537051025421)) (node (lf 1515577) (lf 9150548944137946316878) (lf 1515577) (lf 1515577)) (node (lf 12765696388745191374874) (lf 6493893502061884063756) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 3293449) (lf 8560280145480326545468) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1597603) (lf 3227973) (lf 1597603) (lf 1597603)) (node (lf 56628003282983) (lf 9297969755648862617644) (lf 56628003282983) (lf 56628003282983)) (node (lf 4765294659) (lf 1022438071222370318) (lf 4765294659) (lf 4765294659)) (node (lf 127558718603460) (lf 720654011073822734) (lf 127558718603460) (lf 127558718603460))) (node (node (lf 774698310208405636) (lf 3424633) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915728511147) (lf 136351522422836) (lf 103915728511147) (lf 103915728511147)) (node (lf 14698537163) (lf 1130504672277626912) (lf 14698537163) (lf 14698537163)) (node (lf 7315497005) (lf 8117360108436166410262) (lf 7315497005) (lf 7315497005))) (node (node (lf 10256777044238889312262) (lf 12483354682) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 12282388643) (lf 139651667968076) (lf 12282388643) (lf 12282388643)) (node (lf 14832787605) (lf 990893079735795768) (lf 14832787605) (lf 14832787605)) (node (lf 16712007864) (lf 855771895499833376) (lf 16712007864) (lf 16712007864))) (node (node (lf 10805797015) (lf 1116987273641295900) (lf 10805797015) (lf 10805797015)) (node (lf 833265998702641304) (lf 9371954913417183887446) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 68725718605901) (lf 6124994649384040972300) (lf 68725718605901) (lf 68725718605901)) (lf 3293461))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (node (lf 8486322024707295297670) (lf 8265105209906579554348) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 125907840311491) (lf 124804502519828) (lf 125907840311491) (lf 125907840311491)) (node (lf 66527500755045) (lf 6125012668180596998164) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 7600842263877932630150) (lf 3506559) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 34637904994319) (lf 119858981978166) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939107644646129676) (lf 1022408385884373028) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 16040714415) (lf 6125057707475405668378) (lf 16040714415) (lf 16040714415))) (node (node (lf 5972959257) (lf 15033171973) (lf 5972959257) (lf 5972959257)) (node (lf 101716973740197) (lf 123159932829786) (lf 101716973740197) (lf 101716973740197)) (node (lf 12618104419007622332438) (lf 1044959920737026108) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8389566525) (lf 7010609514903689986084) (lf 8389566525) (lf 8389566525))) (node (node (lf 12819030159) (lf 12482723868) (lf 12819030159) (lf 12819030159)) (node (lf 105016045559979) (lf 1022395190134030348) (lf 105016045559979) (lf 105016045559979)) (node (lf 16980353229) (lf 6789122472035066576908) (lf 16980353229) (lf 16980353229)) (lf 3293473))) (node (node (node (lf 1646725) (lf 3440987) (lf 1646725) (lf 1646725)) (node (lf 11879653541) (lf 9371783754641110941742) (lf 11879653541) (lf 11879653541)) (node (lf 7896134315035445444742) (lf 1130507970141470742) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241449) (lf 6125057704176870785044) (lf 15638241449) (lf 15638241449))) (node (node (lf 11879456909) (lf 112159246352412) (lf 11879456909) (lf 11879456909)) (node (lf 7010555477762724118670) (lf 9371972910223507357750) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 12322920481182758551566) (lf 1022420480646676518) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 111830139851395718072385586) (lf 7969840201240773361690) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10404368996933625331722) (lf 17046683653) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 34638441930775) (lf 138553901154406) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101272279) (lf 124807857963078) (lf 15101272279) (lf 15101272279)) (node (lf 1729451534465302624) (lf 8117414165925346115632) (lf 1729451534465302624) (lf 1729451534465302624))) (node (node (lf 123156108083344) (lf 1026932871938015260) (lf 123156108083344) (lf 123156108083344)) (node (lf 68723570860077) (lf 124803965648908) (lf 68723570860077) (lf 68723570860077)) (node (lf 1144037465285902542) (lf 8117360102938608271372) (lf 1144037465285902542) (lf 1144037465285902542)) (lf 3522861)))) (node (node (node (node (lf 1204357) (lf 3277113) (lf 1204357) (lf 1204357)) (node (lf 125905692565667) (lf 1117015860944044060) (lf 125905692565667) (lf 125905692565667)) (node (lf 69823216672815) (lf 1130504671069667342) (lf 69823216672815) (lf 69823216672815)) (node (lf 811075) (lf 6124985643284297842702) (lf 811075) (lf 811075))) (node (node (lf 7453250302387237781643) (lf 3359083) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12550758563) (lf 6863008549512073887796) (lf 12550758563) (lf 12550758563)) (node (lf 15638012101) (lf 1022424877887946778) (lf 15638012101) (lf 15638012101)) (node (lf 1958059) (lf 6125012669280108625942) (lf 1958059) (lf 1958059))) (node (node (lf 83417800140907063963435012) (lf 1035926879402246196) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1466419) (lf 9371954898024021098554) (lf 1466419) (lf 1466419)) (node (lf 1794259) (lf 1044959919931719728) (lf 1794259) (lf 1794259)) (node (lf 8523800631) (lf 792721500716531744) (lf 8523800631) (lf 8523800631))) (node (node (lf 33537319477269) (lf 1026943869403299936) (lf 33537319477269) (lf 33537319477269)) (node (lf 66524279136281) (lf 9150566958536455831630) (lf 66524279136281) (lf 66524279136281)) (node (lf 14832853203) (lf 5682263784414951669772) (lf 14832853203) (lf 14832853203)) (node (lf 3244301) (lf 990896377800818750) (lf 3244301) (lf 3244301)))) (node (node (node (lf 303109) (lf 3260743) (lf 303109) (lf 303109)) (node (lf 88858040197222780681601030) (lf 9371783753541599313964) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13624729795) (lf 1022401787740766228) (lf 13624729795) (lf 13624729795)) (node (lf 65427989127207) (lf 792711605111881742) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 103915728511141) (lf 9298167918430513791028) (lf 103915728511141) (lf 103915728511141)) (node (lf 8043708269824413548682) (lf 1130507970812559392) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7449927727) (lf 7010609507207108591638) (lf 7449927727) (lf 7449927727))) (node (node (lf 14429642899) (lf 1135009369739460666) (lf 14429642899) (lf 14429642899)) (node (lf 6863008549520194945170) (lf 125358150811726) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 14832672917) (lf 1022421581634715708) (lf 14832672917) (lf 14832672917)) (node (lf 2056315) (lf 7969876233336327274528) (lf 2056315) (lf 2056315))) (node (node (lf 10805764239) (lf 927837185984806940) (lf 10805764239) (lf 10805764239)) (node (lf 1116994424628641944) (lf 9371954915616207143002) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 53332555702301) (lf 5903651734897633214476) (lf 53332555702301) (lf 53332555702301)) (lf 3277079))) (node (node (node (lf 335889) (lf 3408215) (lf 335889) (lf 335889)) (node (lf 3825541159) (lf 98967723868206) (lf 3825541159) (lf 3825541159)) (node (lf 15369609413) (lf 1022438071625023508) (lf 15369609413) (lf 15369609413)) (node (lf 66527500738601) (lf 7010456383720266088468) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 3288473615) (lf 3342721) (lf 3288473615) (lf 3288473615)) (node (lf 34637770711055) (lf 136351656640566) (lf 34637770711055) (lf 34637770711055)) (node (lf 121509793800333) (lf 1022421580024102948) (lf 121509793800333) (lf 121509793800333)) (node (lf 15973810352) (lf 7010510430214329516058) (lf 15973810352) (lf 15973810352))) (node (node (lf 12416393367) (lf 15301640197) (lf 12416393367) (lf 12416393367)) (node (lf 99517816152213) (lf 138553095848026) (lf 99517816152213) (lf 99517816152213)) (node (lf 119311441649815) (lf 138001460625470) (lf 119311441649815) (lf 119311441649815)) (node (lf 16980590780) (lf 6936804525309719674918) (lf 16980590780) (lf 16980590780))) (node (node (lf 855771900466610318) (lf 13825064988) (lf 855771900466610318) (lf 855771900466610318)) (node (lf 103916399583387) (lf 1130488178260787212) (lf 103916399583387) (lf 103916399583387)) (node (lf 1843419) (lf 720652911562194956) (lf 1843419) (lf 1843419)) (lf 3195173))) (node (node (node (lf 1384601) (lf 3318163) (lf 1384601) (lf 1384601)) (node (lf 15637815465) (lf 119858445107246) (lf 15637815465) (lf 15637815465)) (node (lf 8486466157489704943750) (lf 124804636737558) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150634525732254580904) (lf 6789149498030877360148) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1812111379) (lf 125353386082332) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715618958) (lf 112162668904506) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893165199) (lf 1022424878693253158) (lf 13893165199) (lf 13893165199)) (node (lf 1859795) (lf 7969849208440028119066) (lf 1859795) (lf 1859795))) (node (node (lf 14698111115) (lf 1008918475777507404) (lf 14698111115) (lf 14698111115)) (node (lf 93696104730989123407855654) (lf 139654889193596) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 136903762043033) (lf 1022438074980466758) (lf 136903762043033) (lf 136903762043033)) (node (lf 3162371) (lf 855785089639366712) (lf 3162371) (lf 3162371))) (node (node (lf 11208532131) (lf 1144026463994478620) (lf 11208532131) (lf 11208532131)) (node (lf 68723570810909) (lf 1022438071088152588) (lf 68723570810909) (lf 68723570810909)) (node (lf 53332555800609) (lf 828739302619283468) (lf 53332555800609) (lf 53332555800609)) (lf 3506479))))) (node (node (node (node (node (lf 548869) (lf 3309873) (lf 548869) (lf 548869)) (node (lf 8338730055520019054755) (lf 1117005965339246620) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 139100905971885) (lf 1022399588314824718) (lf 139100905971885) (lf 139100905971885)) (node (lf 53332287299617) (lf 846753701128798220) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1006739467) (lf 3391845) (lf 1006739467) (lf 1006739467)) (node (lf 3959791659) (lf 138550143057966) (lf 3959791659) (lf 3959791659)) (node (lf 7047028807) (lf 1130524462816133142) (lf 7047028807) (lf 7047028807)) (node (lf 892971) (lf 7010591491709087449108) (lf 892971) (lf 892971))) (node (node (lf 12013707411) (lf 139647037456412) (lf 12013707411) (lf 12013707411)) (node (lf 1369121227842879504) (lf 125356808634426) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 44535523155985) (lf 1022435873809694758) (lf 44535523155985) (lf 44535523155985)) (node (lf 8121131109) (lf 6125057710773940551712) (lf 8121131109) (lf 8121131109))) (node (node (lf 18143888236565) (lf 1144026464464650316) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015777091735) (lf 8265123241897275113548) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711884953) (lf 124809334456400) (lf 16711884953) (lf 16711884953)) (node (lf 3482023) (lf 7305766440476973973564) (lf 3482023) (lf 3482023)))) (node (node (node (lf 1335431) (lf 3473723) (lf 1335431) (lf 1335431)) (node (lf 6641602578041397330052) (lf 1144050653250650140) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12819325103) (lf 1130511268139532302) (lf 12819325103) (lf 12819325103)) (node (lf 1859747) (lf 7305586271203111387150) (lf 1859747) (lf 1859747))) (node (node (lf 80999653353768227677749252) (lf 3285391) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538124849165) (lf 112162266251316) (lf 33538124849165) (lf 33538124849165)) (node (lf 6107537483) (lf 1130524463084568602) (lf 6107537483) (lf 6107537483)) (node (lf 1663147) (lf 7010483406417541988374) (lf 1663147) (lf 1663147))) (node (node (lf 12147925139) (lf 963870384875814966) (lf 12147925139) (lf 12147925139)) (node (lf 3959873587) (lf 117661435084876) (lf 3959873587) (lf 3959873587)) (node (lf 14430134419) (lf 1022424879901212728) (lf 14430134419) (lf 14430134419)) (node (lf 8121032793) (lf 7969822190140798730272) (lf 8121032793) (lf 8121032793))) (node (node (lf 33537050976269) (lf 1144039658738401380) (lf 33537050976269) (lf 33537050976269)) (node (lf 11511308765289750265880) (lf 9371954909019137376334) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 14698504347) (lf 6789068428839538032652) (lf 14698504347) (lf 14698504347)) (lf 3260687))) (node (node (node (lf 1613957) (lf 3457357) (lf 1613957) (lf 1613957)) (node (lf 127005338427555) (lf 123156845821996) (lf 127005338427555) (lf 127005338427555)) (node (lf 55530505150531) (lf 1022418280415428628) (lf 55530505150531) (lf 55530505150531)) (node (lf 128108608413863) (lf 972855590743834638) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 81605370723237347941498886) (lf 3506557) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 792728653582860428) (lf 7896044233139708969014) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 51132458688525) (lf 124805307826208) (lf 51132458688525) (lf 51132458688525)) (node (lf 2089199) (lf 6493974574551758274586) (lf 2089199) (lf 2089199))) (node (node (lf 2214797335) (lf 13825531982) (lf 2214797335) (lf 2214797335)) (node (lf 31339638464533) (lf 119861129461846) (lf 31339638464533) (lf 31339638464533)) (node (lf 120960776175764) (lf 124807186874428) (lf 120960776175764) (lf 120960776175764)) (node (lf 2072827) (lf 6494001601647080685604) (lf 2072827) (lf 2072827))) (node (node (lf 1564833) (lf 1008905279020367900) (lf 1564833) (lf 1564833)) (node (lf 33539064487979) (lf 9372081019704308629600) (lf 33539064487979) (lf 33539064487979)) (node (lf 139103322218715) (lf 7010456379322219577356) (lf 139103322218715) (lf 139103322218715)) (lf 3375389))) (node (node (node (lf 1187975) (lf 3211609) (lf 1187975) (lf 1187975)) (node (lf 3825606697) (lf 9150404811357684154414) (lf 3825606697) (lf 3825606697)) (node (lf 56630687948871) (lf 1130491477466808342) (lf 56630687948871) (lf 56630687948871)) (node (lf 136904835916005) (lf 6493974571253223391252) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 3288604689) (lf 95666571690012) (lf 3288604689) (lf 3288604689)) (node (lf 97318524510351) (lf 8265105215404137693238) (lf 97318524510351) (lf 97318524510351)) (node (lf 120960037978252) (lf 124805576261668) (lf 120960037978252) (lf 120960037978252)) (node (lf 958515) (lf 6936804518712649908250) (lf 958515) (lf 958515))) (node (node (lf 12416458905) (lf 15436144742) (lf 12416458905) (lf 12416458905)) (node (lf 846777897163571364) (lf 138553498501216) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1777753) (lf 1130512371275055172) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902529086) (lf 8117414160427787976742) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 10625756950164750401552) (lf 15435874332) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 9224218816401005428890) (lf 828739303894351884) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14698602703) (lf 7231862344203410636812) (lf 14698602703) (lf 14698602703)) (lf 3227943)))) (node (node (node (node (lf 155659) (lf 3408183) (lf 155659) (lf 155659)) (node (lf 55528357437477) (lf 1135024762163740700) (lf 55528357437477) (lf 55528357437477)) (node (lf 138551150198956) (lf 1130491476929937422) (lf 138551150198956) (lf 138551150198956)) (node (lf 15101305049) (lf 855760900383555596) (lf 15101305049) (lf 15101305049))) (node (node (lf 10403029131) (lf 3359079) (lf 10403029131) (lf 10403029131)) (node (lf 11745468587) (lf 8265123225404600696878) (lf 11745468587) (lf 11745468587)) (node (lf 5973352521) (lf 1022407285701640218) (lf 5973352521) (lf 5973352521)) (node (lf 811083) (lf 8117414150532183326740) (lf 811083) (lf 811083))) (node (node (lf 14161207443) (lf 11678031918) (lf 14161207443) (lf 14161207443)) (node (lf 97318524526737) (lf 139650460008506) (lf 97318524526737) (lf 97318524526737)) (node (lf 12396644407632502259728) (lf 1130507971886301232) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 7852564533) (lf 7969732118148251156512) (lf 7852564533) (lf 7852564533))) (node (node (lf 15944730714125) (lf 1144027564110495822) (lf 15944730714125) (lf 15944730714125)) (node (lf 828762948696850582) (lf 9298167931624653324364) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1794139) (lf 1044959922884509788) (lf 1794139) (lf 1794139)) (node (lf 3211529) (lf 972880879511273532) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597579) (lf 3350935) (lf 1597579) (lf 1597579)) (node (lf 8412526040113757855876) (lf 9371729710346070769708) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 17114325175) (lf 137998239399950) (lf 17114325175) (lf 17114325175)) (node (lf 107598678076773038304280612) (lf 6936669404126758780942) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 112709673787531) (lf 3424627) (lf 112709673787531) (lf 112709673787531)) (node (lf 90673421238057828838834188) (lf 123157382692916) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 14698520779) (lf 1130494776672829472) (lf 14698520779) (lf 14698520779)) (node (lf 7315693613) (lf 6936714444521079078934) (lf 7315693613) (lf 7315693613))) (node (node (lf 10256632912558071889926) (lf 1135007170716205110) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12148170915) (lf 126457528238156) (lf 12148170915) (lf 12148170915)) (node (lf 14564352197) (lf 138001057972280) (lf 14564352197) (lf 14564352197)) (node (lf 113643491687329514818043960) (lf 846764696245076000) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 85837127663781805736280076) (lf 918828887084204060) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 136901614297241) (lf 9298140915524447191126) (lf 136901614297241) (lf 136901614297241)) (node (lf 53332555817037) (lf 7969660049559096819724) (lf 53332555817037) (lf 53332555817037)) (lf 3195157))) (node (node (node (lf 319495) (lf 3457359) (lf 319495) (lf 319495)) (node (lf 8486285992611741450374) (lf 138550008840236) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953940561512800755716) (lf 1022424877485293588) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 8781695141208057757862) (lf 6789077440436839301140) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 11745222795) (lf 3408255) (lf 11745222795) (lf 11745222795)) (node (lf 1433647) (lf 112162400469046) (lf 1433647) (lf 1433647)) (node (lf 51132458639373) (lf 1022438072430329888) (lf 51132458639373) (lf 51132458639373)) (node (lf 16040911055) (lf 720660608143589402) (lf 16040911055) (lf 16040911055))) (node (node (lf 3825410069) (lf 14630821978) (lf 3825410069) (lf 3825410069)) (node (lf 93091568025198314593337364) (lf 136353804124246) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 47834326425623) (lf 990895278759051324) (lf 47834326425623) (lf 47834326425623)) (node (lf 2072701) (lf 8117360116132747804708) (lf 2072701) (lf 2072701))) (node (node (lf 12819062927) (lf 12214255644) (lf 12819062927) (lf 12819062927)) (node (lf 94905178115550791936065562) (lf 9372063008604333998182) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 15101305037) (lf 6051252709085342334988) (lf 15101305037) (lf 15101305037)) (lf 3211553))) (node (node (node (lf 1187973) (lf 3342681) (lf 1187973) (lf 1187973)) (node (lf 11879653543) (lf 7600896323561772761134) (lf 11879653543) (lf 11879653543)) (node (lf 118211393151171) (lf 828744801452490774) (lf 118211393151171) (lf 118211393151171)) (node (lf 136904835915945) (lf 720657309608706068) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10805715087) (lf 102263641554972) (lf 10805715087) (lf 10805715087)) (node (lf 131403519221903) (lf 9298167919530025418806) (lf 131403519221903) (lf 131403519221903)) (node (lf 61028331806735) (lf 1044959919126413348) (lf 61028331806735) (lf 61028331806735)) (node (lf 811091) (lf 7231970438291049119770) (lf 811091) (lf 811091))) (node (node (lf 1269787) (lf 16912523388) (lf 1269787) (lf 1269787)) (node (lf 846777897163456660) (lf 138553766936676) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12691900403601495359512) (lf 1130522266879852612) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 8523849825) (lf 7969822198936891752496) (lf 8523849825) (lf 8523849825))) (node (node (lf 10625756950164750401552) (lf 927853678659469340) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 33539064504349) (lf 1022424876948422668) (lf 33539064504349) (lf 33539064504349)) (node (lf 1761487) (lf 8117315066942334484492) (lf 1761487) (lf 1761487)) (lf 3440941)))) (node (node (node (node (lf 548883) (lf 3178809) (lf 548883) (lf 548883)) (node (lf 88255274378863047984037892) (lf 1144034160575987740) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576148527) (lf 1130494775464869902) (lf 34638576148527) (lf 34638576148527)) (node (lf 123709823844512) (lf 990868890010124300) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 11476787339) (lf 3211625) (lf 11476787339) (lf 11476787339)) (node (lf 11745452195) (lf 9371972905825460846638) (lf 11745452195) (lf 11745452195)) (node (lf 14564270279) (lf 1022420479841370138) (lf 14564270279) (lf 14564270279)) (node (lf 1958115) (lf 972858889278717972) (lf 1958115) (lf 1958115))) (node (node (lf 1220629) (lf 12080685108) (lf 1220629) (lf 1220629)) (node (lf 11879686313) (lf 9371909862027747311674) (lf 11879686313) (lf 11879686313)) (node (lf 5839151171) (lf 1022435874480783408) (lf 5839151171) (lf 5839151171)) (node (lf 8121147447) (lf 7010510433512864399392) (lf 8121147447) (lf 8121147447))) (node (node (lf 51129237069837) (lf 1008926172358901850) (lf 51129237069837) (lf 51129237069837)) (node (lf 31339772813353) (lf 8265123242996786741326) (lf 31339772813353) (lf 31339772813353)) (node (lf 12765696388745191309338) (lf 7010402336126691033100) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 3326217) (lf 8117450202418946539582) (lf 3326217) (lf 3326217)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 56628540153895) (lf 100067101294636) (lf 56628540153895) (lf 56628540153895)) (node (lf 5570617411) (lf 1130524462279262222) (lf 5570617411) (lf 5570617411)) (node (lf 127558718603428) (lf 7969714093854136991758) (lf 127558718603428) (lf 127558718603428))) (node (node (lf 918813498284261508) (lf 3449251) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 97318390292621) (lf 138550545711156) (lf 97318390292621) (lf 97318390292621)) (node (lf 13893197963) (lf 1022420480244023328) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 828744800177422358) (lf 1957999) (lf 1957999))) (node (node (lf 12282175639) (lf 918836587625283642) (lf 12282175639) (lf 12282175639)) (node (lf 12282388627) (lf 117661569302606) (lf 12282388627) (lf 12282388627)) (node (lf 14832836805) (lf 1022438074040942648) (lf 14832836805) (lf 14832836805)) (node (lf 16711876792) (lf 7969849211738563002400) (lf 16711876792) (lf 16711876792))) (node (node (lf 10805797007) (lf 1135001672419213340) (lf 10805797007) (lf 10805797007)) (node (lf 1116994424628740264) (lf 9298194958719975735382) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 51133398229021) (lf 6789077436038792790028) (lf 51133398229021) (lf 51133398229021)) (lf 3162391))) (node (node (node (lf 1368199) (lf 3260753) (lf 1368199) (lf 1368199)) (node (lf 1384489) (lf 8486511174787770613804) (lf 1384489) (lf 1384489)) (node (lf 15369543875) (lf 137998642053140) (lf 15369543875) (lf 15369543875)) (node (lf 57731273498697) (lf 6493947549655459119124) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1187857) (lf 3539327) (lf 1187857) (lf 1187857)) (node (lf 34637770743847) (lf 123157516910646) (lf 34637770743847) (lf 34637770743847)) (node (lf 121509793849541) (lf 1022418281489170468) (lf 121509793849541) (lf 121509793849541)) (node (lf 16040927409) (lf 6936714446720102334490) (lf 16040927409) (lf 16040927409))) (node (node (lf 5973155865) (lf 15033475168) (lf 5973155865) (lf 5973155865)) (node (lf 101716973740181) (lf 125358956118106) (lf 101716973740181) (lf 101716973740181)) (node (lf 14564384979) (lf 1022424880303865918) (lf 14564384979) (lf 14564384979)) (node (lf 8389500989) (lf 7305757420083579682852) (lf 8389500989) (lf 8389500989))) (node (node (lf 1237135) (lf 1135009369000722460) (lf 1237135) (lf 1237135)) (node (lf 105016045559963) (lf 1130481581190922252) (lf 105016045559963) (lf 105016045559963)) (node (lf 1135030266232520908) (lf 6936696424625011425292) (lf 1135030266232520908) (lf 1135030266232520908)) (lf 3326241))) (node (node (node (lf 1253521) (lf 3473755) (lf 1253521) (lf 1253521)) (node (lf 12416524453) (lf 112161863598126) (lf 12416524453) (lf 12416524453)) (node (lf 8486430125394151096454) (lf 1022424877619511318) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 136904835899561) (lf 6936714443421567451156) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11879587985) (lf 113258757996572) (lf 11879587985) (lf 11879587985)) (node (lf 8781505959783715651750) (lf 9150620988537844842550) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 12322920480632667160590) (lf 1130506871703568422) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 2056419) (lf 8117414153830718210074) (lf 2056419) (lf 2056419))) (node (node (lf 12550627475) (lf 17046741118) (lf 12550627475) (lf 12550627475)) (node (lf 31339772698647) (lf 139653412798566) (lf 31339772698647) (lf 31339772698647)) (node (lf 14564384969) (lf 138001997496390) (lf 14564384969) (lf 14564384969)) (node (lf 211114689265784) (lf 8117423173124600873008) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 2617548835) (lf 1035940071326973980) (lf 2617548835) (lf 2617548835)) (node (lf 68723570860061) (lf 137998105182220) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 6936804511016068513804) (lf 1843297) (lf 1843297)) (lf 3359023)))) (node (node (node (node (lf 1335429) (lf 3309881) (lf 1335429) (lf 1335429)) (node (lf 125906229436579) (lf 1135030259721961500) (lf 125906229436579) (lf 125906229436579)) (node (lf 1432179320012849198) (lf 1022420479036063758) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 811043) (lf 7010429358823966933006) (lf 811043) (lf 811043))) (node (node (lf 1155085) (lf 3391851) (lf 1155085) (lf 1155085)) (node (lf 12550758539) (lf 100067638165556) (lf 12550758539) (lf 12550758539)) (node (lf 15638143177) (lf 1022425977399590938) (lf 15638143177) (lf 15638143177)) (node (lf 1859787) (lf 7010456384819777716246) (lf 1859787) (lf 1859787))) (node (node (lf 10182728842672787832836) (lf 837769595309211702) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 3691421747) (lf 9371972912422530613306) (lf 3691421747) (lf 3691421747)) (node (lf 1728707) (lf 846777891659677752) (lf 1728707) (lf 1728707)) (node (lf 7986798679) (lf 8117360113933724549152) (lf 7986798679) (lf 7986798679))) (node (node (lf 51129505521685) (lf 1035951068658057312) (lf 51129505521685) (lf 51129505521685)) (node (lf 66524279119913) (lf 9298140911126400680014) (lf 66524279119913) (lf 66524279119913)) (node (lf 14832853195) (lf 5903624713299868942348) (lf 14832853195) (lf 14832853195)) (node (lf 3326221) (lf 8117540274411494113342) (lf 3326221) (lf 3326221)))) (node (node (node (lf 565253) (lf 3342663) (lf 565253) (lf 565253)) (node (lf 88859811084653856798556166) (lf 112161729380396) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14161600707) (lf 1022405086275698708) (lf 14161600707) (lf 14161600707)) (node (lf 57731273252903) (lf 6936804512115580141582) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 43433863553039) (lf 3391869) (lf 43433863553039) (lf 43433863553039)) (node (lf 97318390243469) (lf 9371972909123995729972) (lf 97318390243469) (lf 97318390243469)) (node (lf 1679437) (lf 1022424878290599968) (lf 1679437) (lf 1679437)) (node (lf 8523735119) (lf 8117414151631694954518) (lf 8523735119) (lf 8523735119))) (node (node (lf 14429905047) (lf 1144016568994218042) (lf 14429905047) (lf 14429905047)) (node (lf 1482805) (lf 126457662455886) (lf 1482805) (lf 1482805)) (node (lf 120960776290500) (lf 1130507972691607612) (lf 120960776290500) (lf 120960776290500)) (node (lf 1024123) (lf 8117450185926272122912) (lf 1024123) (lf 1024123))) (node (node (lf 12819112087) (lf 1135002771930857500) (lf 12819112087) (lf 12819112087)) (node (lf 1116994424494424216) (lf 9372081016405773746266) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 68725987057693) (lf 6125012663782550487052) (lf 68725987057693) (lf 68725987057693)) (lf 3293463))) (node (node (node (lf 598041) (lf 3424599) (lf 598041) (lf 598041)) (node (lf 7046766631) (lf 8412526041208705155118) (lf 7046766631) (lf 7046766631)) (node (lf 8412634141899923931268) (lf 1130524462681915412) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 13282128667113555558440) (lf 693635711844433940) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5435957263) (lf 125353386082309) (lf 5435957263) (lf 5435957263)) (node (lf 91277957943850287122169894) (lf 138550679928886) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 120960038027460) (lf 1130507971080994852) (lf 120960038027460) (lf 120960038027460)) (node (lf 1949872) (lf 8117315074638915878938) (lf 1949872) (lf 1949872))) (node (node (lf 14563877015) (lf 15301910628) (lf 14563877015) (lf 14563877015)) (node (lf 103916265447589) (lf 139652607492186) (lf 103916265447589) (lf 103916265447589)) (node (lf 14430134471) (lf 1130522266477199422) (lf 14430134471) (lf 14430134471)) (node (lf 139104999932092) (lf 7010591501604692099110) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 1318945) (lf 14362001436) (lf 1318945) (lf 1318945)) (node (lf 105015911276715) (lf 1022405085738827788) (lf 105015911276715) (lf 105015911276715)) (node (lf 15101255887) (lf 7969714092754625363980) (lf 15101255887) (lf 15101255887)) (lf 3260709))) (node (node (node (lf 1646745) (lf 3375457) (lf 1646745) (lf 1646745)) (node (lf 15637881001) (lf 123156980039726) (lf 15637881001) (lf 15637881001)) (node (lf 1646665) (lf 137998776270870) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 7010510426915794632724) (lf 909421) (lf 909421))) (node (node (lf 1812127763) (lf 126452897726492) (lf 1812127763) (lf 1812127763)) (node (lf 8781505959233624260750) (lf 113262180548666) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 16040714383) (lf 1022425978204897318) (lf 16040714383) (lf 16040714383)) (node (lf 1859763) (lf 8117423161029972967450) (lf 1859763) (lf 1859763))) (node (node (lf 14698373275) (lf 1026932874287022156) (lf 14698373275) (lf 14698373275)) (node (lf 93696104703966975552176150) (lf 8043708269816829296716) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 15101272265) (lf 1130524466037358662) (lf 15101272265) (lf 15101272265)) (node (lf 3195139) (lf 8117423177522647384120) (lf 3195139) (lf 3195139))) (node (node (lf 11476967587) (lf 981897974504865820) (lf 11476967587) (lf 11476967587)) (node (lf 68723570745373) (lf 1130524462145044492) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321745) (lf 7969822179145682452492) (lf 6510321745) (lf 6510321745)) (lf 3178801))))) (node (node (node (node (node (lf 90119) (lf 3375413) (lf 90119) (lf 90119)) (node (lf 1351717) (lf 1135020364117164060) (lf 1351717) (lf 1351717)) (node (lf 103916332548268) (lf 1130485979371716622) (lf 103916332548268) (lf 103916332548268)) (node (lf 6510288929) (lf 7969840193544191967244) (lf 6510288929) (lf 6510288929))) (node (node (lf 1812045835) (lf 3424613) (lf 1812045835) (lf 1812045835)) (node (lf 3020251147) (lf 139649654702126) (lf 3020251147) (lf 3020251147)) (node (lf 5436416069) (lf 1044959918186889238) (lf 5436416069) (lf 5436416069)) (node (lf 909411) (lf 7010609506107596963860) (lf 909411) (lf 909411))) (node (node (lf 14161191059) (lf 810742499986800684) (lf 14161191059) (lf 14161191059)) (node (lf 1369121227842846736) (lf 126456320278586) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 101553310987325458780586000) (lf 1022438072832983078) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121131061) (lf 6493992592248802672672) (lf 8121131061) (lf 8121131061))) (node (node (lf 18143888236557) (lf 963883579015348302) (lf 18143888236557) (lf 18143888236557)) (node (lf 101717107859607) (lf 9298140910026889052236) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930377) (lf 127558583386192) (lf 136904298930377) (lf 136904298930377)) (node (lf 3514795) (lf 8117423179721670639676) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1597575) (lf 3506491) (lf 1597575) (lf 1597575)) (node (lf 8412490009117514285188) (lf 1144052852273938460) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 17114325179) (lf 1022425976594284558) (lf 17114325179) (lf 17114325179)) (node (lf 1876069) (lf 8117243010447808053262) (lf 1876069) (lf 1876069))) (node (node (lf 81000833945388945089052676) (lf 3482023) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90671650296583557193433100) (lf 113261777895476) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 6107553867) (lf 1044959918455324698) (lf 6107553867) (lf 6107553867)) (node (lf 1126030763894587562) (lf 720658409120333846) (lf 1126030763894587562) (lf 1126030763894587562))) (node (node (lf 12147957909) (lf 981884783385329718) (lf 12147957909) (lf 12147957909)) (node (lf 3691405331) (lf 119860458373196) (lf 3691405331) (lf 3691405331)) (node (lf 14698569923) (lf 1022425979412856888) (lf 14698569923) (lf 14698569923)) (node (lf 8121032761) (lf 8117396142730743578656) (lf 8121032761) (lf 8121032761))) (node (node (lf 51129237020685) (lf 1135033558995271782) (lf 51129237020685) (lf 51129237020685)) (node (lf 11511308765289616048152) (lf 9298194954321929224270) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 120410684874907) (lf 6936642381429482881036) (lf 120410684874907) (lf 120410684874907)) (lf 3293455))) (node (node (node (lf 1105927) (lf 3359055) (lf 1105927) (lf 1105927)) (node (lf 127005875298467) (lf 125355869110316) (lf 127005875298467) (lf 127005875298467)) (node (lf 55530505183301) (lf 1022420479438716948) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143297191) (lf 990869989521752078) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 9961593105863934074886) (lf 3539325) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 846773498580123788) (lf 8264979114614571089974) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 51132727140421) (lf 137999447359520) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958095) (lf 6789122479731647971354) (lf 1958095) (lf 1958095))) (node (node (lf 3825410071) (lf 14362386518) (lf 3825410071) (lf 3825410071)) (node (lf 33538661720085) (lf 123159664394326) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 138001326407740) (lf 1761367) (lf 1761367)) (node (lf 2089211) (lf 6936723459416915230756) (lf 2089211) (lf 2089211))) (node (node (lf 10403111055) (lf 1035926877187244060) (lf 10403111055) (lf 10403111055)) (node (lf 94905178124558541550665770) (lf 9298194966416557129828) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 14832853197) (lf 693631313797922828) (lf 14832853197) (lf 14832853197)) (lf 3490077))) (node (node (node (lf 1253511) (lf 3227993) (lf 1253511) (lf 1253511)) (node (lf 7046832169) (lf 9297978763947629002798) (lf 7046832169) (lf 7046832169)) (node (lf 98530627489893313900199942) (lf 1022407285433204758) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016103) (lf 6789122476433113088020) (lf 16712016103) (lf 16712016103))) (node (node (lf 5436088337) (lf 98959536390151) (lf 5436088337) (lf 5436088337)) (node (lf 105015240155303) (lf 8486466144289054965814) (lf 105015240155303) (lf 105015240155303)) (node (lf 1695823) (lf 137999715794980) (lf 1695823) (lf 1695823)) (node (lf 974947) (lf 7010591495007622332442) (lf 974947) (lf 974947))) (node (node (lf 14563942553) (lf 16644087928) (lf 14563942553) (lf 14563942553)) (node (lf 846777897163571348) (lf 139653010145376) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 53332287348809) (lf 124807723745348) (lf 53332287348809) (lf 53332287348809)) (node (lf 17114718399) (lf 7231979452087373643814) (lf 17114718399) (lf 17114718399))) (node (node (lf 1297089471455658008) (lf 16643981340) (lf 1297089471455658008) (lf 1297089471455658008)) (node (lf 9224227823600260169882) (lf 1022418279878557708) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1794263) (lf 7305649320498383061004) (lf 1794263) (lf 1794263)) (lf 3260711)))) (node (node (node (node (lf 286731) (lf 3424567) (lf 286731) (lf 286731)) (node (lf 55528894308389) (lf 1144031961552699420) (lf 55528894308389) (lf 55528894308389)) (node (lf 1135011022429913260) (lf 1022407284896333838) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101304993) (lf 7969849200743446724620) (lf 15101304993) (lf 15101304993))) (node (node (lf 11476770955) (lf 3408231) (lf 11476770955) (lf 11476770955)) (node (lf 11611234467) (lf 9298140893534214635566) (lf 11611234467) (lf 11611234467)) (node (lf 7047094345) (lf 1022408385213284378) (lf 7047094345) (lf 7047094345)) (node (lf 811051) (lf 855765298430066708) (lf 811051) (lf 811051))) (node (node (lf 12013756563) (lf 11678048302) (lf 12013756563) (lf 12013756563)) (node (lf 11879702701) (lf 7896134307331279798330) (lf 11879702701) (lf 11879702701)) (node (lf 12396644407632368042000) (lf 1022424879364341808) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 8523817079) (lf 8117306070738196004896) (lf 8523817079) (lf 8523817079))) (node (node (lf 33537051025429) (lf 1008923973335646294) (lf 33537051025429) (lf 33537051025429)) (node (lf 855785096552431766) (lf 8412679181188222074958) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 51133398278219) (lf 5903597691702104670220) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227913) (lf 990895278289190972) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1335443) (lf 3547567) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 6862999537914772619308) (lf 1368103) (lf 1368103)) (node (lf 17114325167) (lf 1022435872199081998) (lf 17114325167) (lf 17114325167)) (node (lf 107598678076771388835266596) (lf 7010456380421731205134) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 112711552835723) (lf 3506547) (lf 112711552835723) (lf 112711552835723)) (node (lf 90673421238059478307602444) (lf 125356405981236) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 13758980235) (lf 1022413883174158368) (lf 13758980235) (lf 13758980235)) (node (lf 8389501005) (lf 747680006884605974) (lf 8389501005) (lf 8389501005))) (node (node (lf 10256777027746147745798) (lf 1144014369970962486) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12148170899) (lf 136353133035596) (lf 12148170899) (lf 12148170899)) (node (lf 14564352149) (lf 972878681226281016) (lf 14564352149) (lf 14564352149)) (node (lf 136904835801273) (lf 7969840204539308245024) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85837127663780156267462668) (lf 927836086473162780) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 136901614280873) (lf 8486511197877514797142) (lf 136901614280873) (lf 136901614280873)) (node (lf 68725987057755) (lf 8117234002149041668108) (lf 68725987057755) (lf 68725987057755)) (lf 3227925))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (node (lf 8486322021408760414342) (lf 139649520484396) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13490495683) (lf 1022425976996937748) (lf 13490495683) (lf 13490495683)) (node (lf 1071983720075411622) (lf 8117243013746342936596) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 113811198697611) (lf 3441023) (lf 113811198697611) (lf 113811198697611)) (node (lf 34637904994343) (lf 113261912113206) (lf 34637904994343) (lf 34637904994343)) (node (lf 100344827939109294114947140) (lf 1130524463487221792) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040911023) (lf 7969714100451206758426) (lf 16040911023) (lf 16040911023))) (node (node (lf 5972893717) (lf 14630469639) (lf 5972893717) (lf 5972893717)) (node (lf 93091568025196665124454420) (lf 138552827412566) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12618104419557713788998) (lf 1022438074309378108) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8389566573) (lf 6936804524210208047140) (lf 8389566573) (lf 8389566573))) (node (node (lf 1269903) (lf 1008906378532012060) (lf 1269903) (lf 1269903)) (node (lf 94905178124557991190806554) (lf 124805710831654) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16980386013) (lf 6125039685380314759180) (lf 16980386013) (lf 16980386013)) (lf 3244321))) (node (node (node (lf 1253509) (lf 3359067) (lf 1253509) (lf 1253509)) (node (lf 12416524455) (lf 8264979110216524578862) (lf 12416524455) (lf 12416524455)) (node (lf 127007486173379) (lf 1022420479572934678) (lf 127007486173379) (lf 127007486173379)) (node (lf 16712016101) (lf 7969714097152671875092) (lf 16712016101) (lf 16712016101))) (node (node (lf 11879456911) (lf 1089564) (lf 11879456911) (lf 11879456911)) (node (lf 105015105872015) (lf 9371954895824997842998) (lf 105015105872015) (lf 105015105872015)) (node (lf 43435743043599) (lf 1022413883576811558) (lf 43435743043599) (lf 43435743043599)) (node (lf 811059) (lf 7305757414586021543962) (lf 811059) (lf 811059))) (node (node (lf 50031738724379) (lf 16912449543) (lf 50031738724379) (lf 50031738724379)) (node (lf 1499191) (lf 139653278580836) (lf 1499191) (lf 1499191)) (node (lf 103972048137830297584074776) (lf 1022438074846249028) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8523817057) (lf 8117396151526836600880) (lf 8523817057) (lf 8523817057))) (node (node (lf 15100813465) (lf 981896874993221660) (lf 15100813465) (lf 15100813465)) (node (lf 68723570860085) (lf 1022425976460066828) (lf 68723570860085) (lf 68723570860085)) (node (lf 2089175) (lf 6936768482219049484300) (lf 2089175) (lf 2089175)) (lf 3457325)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211577) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88255274414891845003001860) (lf 1026943867054456860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705591) (lf 1022413881966198798) (lf 69823216705591) (lf 69823216705591)) (node (lf 827491) (lf 8117540246923703418892) (lf 827491) (lf 827491))) (node (node (lf 11476885643) (lf 3309929) (lf 11476885643) (lf 11476885643)) (node (lf 12550791339) (lf 9371981913024715604014) (lf 12550791339) (lf 12550791339)) (node (lf 15638012103) (lf 1130506870898262042) (lf 15638012103) (lf 15638012103)) (node (lf 2056431) (lf 990873288056635412) (lf 2056431) (lf 2056431))) (node (node (lf 29139004465171) (lf 12080701492) (lf 29139004465171) (lf 29139004465171)) (node (lf 11879686289) (lf 9371927876426256826426) (lf 11879686289) (lf 11879686289)) (node (lf 6107586627) (lf 1022438073504071728) (lf 6107586627) (lf 6107586627)) (node (lf 8523800679) (lf 8117315077937450762272) (lf 8523800679) (lf 8523800679))) (node (node (lf 51131384569883) (lf 1144034161180262490) (lf 51131384569883) (lf 51131384569883)) (node (lf 31339772813337) (lf 8412697195586731589710) (lf 31339772813337) (lf 31339772813337)) (node (lf 104576584816600607743361050) (lf 639588118269378572) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3178765) (lf 8117459209618201296958) (lf 3178765) (lf 3178765)))) (node (node (node (lf 106501) (lf 3342661) (lf 106501) (lf 106501)) (node (lf 56628003266595) (lf 102266124582956) (lf 56628003266595) (lf 56628003266595)) (node (lf 13356277955) (lf 1044959917650018318) (lf 13356277955) (lf 13356277955)) (node (lf 125909249589412) (lf 8117288046444081840142) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 918828891447050372) (lf 3187075) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 95119232770189) (lf 139650057355316) (lf 95119232770189) (lf 95119232770189)) (node (lf 14698504387) (lf 1130506871300915232) (lf 14698504387) (lf 14698504387)) (node (lf 8523735143) (lf 7969822184643240591382) (lf 8523735143) (lf 8523735143))) (node (node (lf 14429659287) (lf 963872583899070522) (lf 14429659287) (lf 14429659287)) (node (lf 12550824099) (lf 119860592590926) (lf 12550824099) (lf 12550824099)) (node (lf 14832836757) (lf 1130524465097834552) (lf 14832836757) (lf 14832836757)) (node (lf 136904768684216) (lf 8117423164328507850784) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 12819112091) (lf 1144008871808172060) (lf 12819112091) (lf 12819112091)) (node (lf 1116994424628740248) (lf 8486511200076538052698) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 68725718605853) (lf 7010438364923710062604) (lf 68725718605853) (lf 68725718605853)) (lf 3211543))) (node (node (node (lf 1630343) (lf 3293521) (lf 1630343) (lf 1630343)) (node (lf 2751782949) (lf 9298167914032467279916) (lf 2751782949) (lf 2751782949)) (node (lf 13758963909) (lf 1022435872601735188) (lf 13758963909) (lf 13758963909)) (node (lf 57731273498665) (lf 6789095454835348815892) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1140973581) (lf 3244417) (lf 1140973581) (lf 1140973581)) (node (lf 25841409253391) (lf 125356540198966) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 1022420480512458788) (lf 112713566560397) (lf 112713566560397)) (node (lf 1949928) (lf 8117306067439661121562) (lf 1949928) (lf 1949928))) (node (node (lf 10268893333) (lf 15033171975) (lf 10268893333) (lf 10268893333)) (node (lf 103915996995749) (lf 126458467762266) (lf 103915996995749) (lf 103915996995749)) (node (lf 14564384967) (lf 1022425979815510078) (lf 14564384967) (lf 14564384967)) (node (lf 114852565098911132447113276) (lf 8117414159328276348964) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 1564823) (lf 1144016568389681180) (lf 1564823) (lf 1564823)) (node (lf 103916399648939) (lf 1022398488668962828) (lf 103916399648939) (lf 103916399648939)) (node (lf 15101288655) (lf 7010483400919983849484) (lf 15101288655) (lf 15101288655)) (lf 3522851))) (node (node (node (lf 1384593) (lf 3490139) (lf 1384593) (lf 1384593)) (node (lf 15637749925) (lf 113261375242286) (lf 15637749925) (lf 15637749925)) (node (lf 8486466154191170060422) (lf 1022425977131155478) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16712016073) (lf 7231862348601457147924) (lf 16712016073) (lf 16712016073))) (node (node (lf 1204243) (lf 117656804573212) (lf 1204243) (lf 1204243)) (node (lf 8781442908838841073806) (lf 9298194941127789690934) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 13893198023) (lf 1022421580158320678) (lf 13893198023) (lf 13893198023)) (node (lf 2056403) (lf 8560136011600552755226) (lf 2056403) (lf 2056403))) (node (node (lf 14698111123) (lf 17046683655) (lf 14698111123) (lf 14698111123)) (node (lf 30239992635415) (lf 138555109113976) (lf 30239992635415) (lf 30239992635415)) (node (lf 16711885015) (lf 1022435875957178438) (lf 16711885015) (lf 16711885015)) (node (lf 211114689232992) (lf 7010609525898806263864) (lf 211114689232992) (lf 211114689232992))) (node (node (lf 2885984291) (lf 1117004865827602460) (lf 2885984291) (lf 2885984291)) (node (lf 33538661785629) (lf 1022435872064864268) (lf 33538661785629) (lf 33538661785629)) (node (lf 53332555800657) (lf 7010591487311040937996) (lf 53332555800657) (lf 53332555800657)) (lf 3408175)))) (node (node (node (node (lf 1597573) (lf 3359035) (lf 1597573) (lf 1597573)) (node (lf 99517413531813) (lf 1135032458745249820) (lf 99517413531813) (lf 99517413531813)) (node (lf 105015911309487) (lf 1130506870092955662) (lf 105015911309487) (lf 105015911309487)) (node (lf 1876195) (lf 8117234003248553295886) (lf 1876195) (lf 1876195))) (node (node (lf 42333143932939) (lf 3457387) (lf 42333143932939) (lf 42333143932939)) (node (lf 6862972516324592599178) (lf 9297978767246163886132) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1044953874296258756) (lf 124804905173018) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1859755) (lf 8117261029244364079126) (lf 1859755) (lf 1859755))) (node (node (lf 10182836929063844724740) (lf 12214902838) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3959857203) (lf 9372062984415078187066) (lf 3959857203) (lf 3959857203)) (node (lf 1728659) (lf 1022420481854636088) (lf 1728659) (lf 1728659)) (node (lf 7986798647) (lf 6936804522011184791584) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537319477261) (lf 1135030260460388448) (lf 33537319477261) (lf 33537319477261)) (node (lf 11511025036863824265240) (lf 8412724217184495861838) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 14832853147) (lf 6051198665889813790732) (lf 14832853147) (lf 14832853147)) (node (lf 3162383) (lf 8560280146579838173246) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1155205) (lf 3375437) (lf 1155205) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 113261241024556) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14161633475) (lf 1130491477332590612) (lf 14161633475) (lf 14161633475)) (node (lf 108203214782563847118798918) (lf 7010609502809062080526) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 43433863536651) (lf 3416479) (lf 43433863536651) (lf 43433863536651)) (node (lf 103915728511117) (lf 9371981916323250487348) (lf 103915728511117) (lf 103915728511117)) (node (lf 44535388921925) (lf 1130511269347491872) (lf 44535388921925) (lf 44535388921925)) (node (lf 8523735087) (lf 855766397941694486) (lf 8523735087) (lf 8523735087))) (node (node (lf 7896026202252887867526) (lf 13691297868) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 29140480991253) (lf 136353267253326) (lf 29140480991253) (lf 29140480991253)) (node (lf 120960776290452) (lf 1022424880169648188) (lf 120960776290452) (lf 120960776290452)) (node (lf 1040507) (lf 972865486348484640) (lf 1040507) (lf 1040507))) (node (node (lf 1319063) (lf 819754091852234780) (lf 1319063) (lf 1319063)) (node (lf 1531963) (lf 9298185957018279116896) (lf 1531963) (lf 1531963)) (node (lf 68725718491165) (lf 6493947545257412608012) (lf 68725718491165) (lf 68725718491165)) (lf 3326231))) (node (node (node (lf 598057) (lf 3473751) (lf 598057) (lf 598057)) (node (lf 3288670245) (lf 100067235512366) (lf 3288670245) (lf 3288670245)) (node (lf 1630279) (lf 1044959918052671508) (lf 1630279) (lf 1630279)) (node (lf 13282196222757367775272) (lf 7969687075554907602964) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 2214731789) (lf 126452897726469) (lf 2214731789) (lf 2214731789)) (node (lf 91277957943849737030778894) (lf 139650191573046) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 112713499443340) (lf 1022424878559035428) (lf 112713499443340) (lf 112713499443340)) (node (lf 1900720) (lf 6936768489915630878746) (lf 1900720) (lf 1900720))) (node (node (lf 10805780629) (lf 15301640199) (lf 10805780629) (lf 10805780629)) (node (lf 103916265447573) (lf 125359358771296) (lf 103916265447573) (lf 103916265447573)) (node (lf 14430134423) (lf 1130524465500487742) (lf 14430134423) (lf 14430134423)) (node (lf 2089087) (lf 828753596270444582) (lf 2089087) (lf 2089087))) (node (node (lf 53328528777241) (lf 14630469660) (lf 53328528777241) (lf 53328528777241)) (node (lf 9224227824150620029098) (lf 1130491476795719692) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1843415) (lf 8117288045344570212364) (lf 1843415) (lf 1843415)) (lf 3309861))) (node (node (node (lf 1646761) (lf 3490145) (lf 1646761) (lf 1646761)) (node (lf 1400875) (lf 125356003328046) (lf 1400875) (lf 1400875)) (node (lf 4899528773) (lf 1022435872735952918) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 8117315071340380995604) (lf 893027) (lf 893027))) (node (node (lf 5570224147) (lf 136347495137287) (lf 5570224147) (lf 5570224147)) (node (lf 1450033) (lf 117660227125306) (lf 1450033) (lf 1450033)) (node (lf 1071970524325265550) (lf 1130512369261789222) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 1728691) (lf 972862187813601306) (lf 1728691) (lf 1728691))) (node (node (lf 120409073868947) (lf 1035940073541779532) (lf 120409073868947) (lf 120409073868947)) (node (lf 93696104730988573316399126) (lf 9150512914241415659596) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 16711950553) (lf 1044959921408114758) (lf 16711950553) (lf 16711950553)) (node (lf 3227907) (lf 972878680488017976) (lf 3227907) (lf 3227907))) (node (node (lf 12013838499) (lf 1008919572671741980) (lf 12013838499) (lf 12013838499)) (node (lf 103916399665325) (lf 1044959917515800588) (lf 103916399665325) (lf 103916399665325)) (node (lf 53332555735073) (lf 8117396131735627300876) (lf 53332555735073) (lf 53332555735073)) (lf 3211569))))))
set_option maxRecDepth 524288 in
private def p33783 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d1c39d874b12ba2dbc5aa8b0512be256c4b08b6901aa0c5c07a83130d6e1c5c5238cb714fe0a140a9841920a640f40f68233212d438e8718317160a0fcc52350e7a1de1cd2860c6970db93fc6860866f1fe1430639881690e653fc631a87470d2e1b7436b8b6d21e205940b490e90c2a16ac879830f075a199c3a3873b0e963fc45b78b0516d2439c860870b07de1adc38b8784a1e70eb43a3874b0862439c69e8ff107de2c12878c7350b121d1c874cb6f0eda2d7a31ad0e90e6a18d4877cb6d21d743ac3b6857f16bd1e163ab87850ec943ae3a38b6ea1d318d43a38697219e09f433b866721d21b748758b6ea1db08e487250eb85fe1cec3a5895d160a2da44b086b70e2e0c4c18b8a7f08120a2c20c83a9207a08e456b50e98e9643a2872c7470e9610c487250e98762102a873c7470e962c145b7841715ad43961288cf8901b3eec40650e392ba25864b08080a1c301547f4824d075a007480350df8ae21e46030879110d143761af840aa1a7434c3c750db891a054c30290d98ae2435e28790d590ce434e4588852a1a30c5c04050cf8d2e1b5a866c6a30d2e401c04090bf80a20bf231ac6f50d2e1d2c33790bf0db218d415d8408a19741b484c50c991a242ac85150c782d2020243bc7190a26164c43b8881104e234c1e5868b0ec9431635f871920a5430e15f840ca1832db43588a46a17f1bd4337873306ba18d285ec28507e60f2a85dc30f21731b2417c50b7879642c42cc50b5887a10dc29e50b386720cdc83350b1905220bc43c50af8e8e1b2c3b4504d8e924132825c7452095217645a885c9f9f1d0c0b785b51f9d42b64178828a157229c44950578d26415c41250518e86105c82850a988e21922853cfd711751d6e3a5875a908f232c423505b8c32416a852c69d0df616a2851c4650c7d42862dd86b301463f4a84fc18b033a396a84ec2790779426e749819b1e6d41a624d8080913721c444e889a9f5b12b428d85c70b513eae3a58fab07ca3eb419b833920d1426628985908f8322dc3e050978fa242563c880609f571d2c352829b053a3eaa849c7cf212322c440c486b90d6207643d881ca11f144c2a8507b8d921b7245ec89f0d2512ce259907a8f071e0c45e508d86621fda845c2970d4d422622d84dca10f1bfc29f5085919621ba43fc6c70dad1e1e3c3887ea0ab1d2c1989054a1071d2c198842107c1420628e851f006941fe13d8318a0fb04f41c8507b8d8e1a9a258c4b5096200d283cc6190c8541de254900ea0eb1884312824c9137164437686928f131e2444d8692a0e71d5c838c6931176232c44d506f8f0e21da836c8bf10e141a625c9068a0d702640bf9069896e00d2833c4af095600d27eacfd510e110fe04c843f022200d2832d05f119d418e3118625006921164538844a0c3187c31a504181a20a5c21282f891930a5c17c47f7827a0e2a3c2d041119113be30c8821104a1e0c3c287f7111e227c16f864309de1a4a82fc8b51121417614582dc876f0edc349505b88ca190a42fc893114e217a81ec765207a0b7282cc69310ea415e453889ea0ab10841ef50538e820a2c20c816f1fa33f443b25051864a0f1a827c28b064a0f3a826c5c90eb1412e2e78758a0931644268904790de232c41f504582d20ef2821c86f2083232c45d503f914e1fe281ec7f9114e234281dc24b0d9e093a81cc05504961b3c7f75037874a018440d8791914a1e4281ac43708e940ce021826b03f608a2818c385076540be07a81f2a05b015413682e7049502ce01f82bf016540ae3d6902991721f32083c0df03c5041608381050e01409e19583dea04b1b24059809105321a9a811c329071540860208329066a04a280fc5550e01407602081610101406e32284971ff5191e31086470d4d40660fd8226a02f015c21d84a908e5405630f862308b9404e136826b058540466608481198913de27b8fa708ee10dc26e4fa78926137227bc4f71f4d403e3a582910d4d4036366900b89521a9a804c25904be3c127fdc0551ff5401e02a826f010140160818128a00709941cf5001820605840944fff851a3ff625686a69ff7093c01984768abb15743804ff980ae125c0404ff786d60eca7fac03f01653fce45f888e8fb722e43ed4feb80aa3faa7f7c26b1fdd3fc61d8866f155d3fbe02a81fb049d3fb61738fe89fd7093c00e80809fd301541368250907322dc41c4fe78e7a3f942ca83c910de1b943c488bb0ead3f9639e881f104e1e243c388bb10ee164c2ca86e30d061d5a3e2c743094a05bc3e28789103e21bc7e7c3cd0de2165a3e2c7c5107e3f3c0d64fe38e8a1d6a7f0cfdf0eae22ec3c4881f11520f1c34786f29fbf19fc34286f3078e22b445a88229fbb3ef43b24fdb9f721a442694fd982ee05ec01a4fd79196207a7eac78311993f4e28184a309a13ee63598fb89fa33ef41e5462f8c2e1c34356862e9f9f18242684fcd86560daa7e5c61f0c653f263dc88b10f453f1e10382ff05513f163a484ad0b511d763a2875c9f87114c01a4fc184463efe30f845b0c6d3ef64668fbb917e20827dcc0a305593ede18f83c68c5f08443174fb58f3e22dc42743b7917e22721dac3b700f60ed27d9c32507993ec61988337049d3ebe46588c89f5b16a437f83e49f5716a4293852900693ea631086cf0492193a7d3c43b08f53e96251846509e1) (ReplayFast.packedGroup 6 0x7ac3e587d3116e21ec3da88d9205204b43bb8465082e2c1a608c7350102056c1d881410e961c8c87e856f08ca152c1e2840b18e1219e455804f0e46360c663848302a6181c4338081203a056c62a8c7d1807152c2b78863116e1ed4814486782a6120c06a831701e62fd45f881e50f9e22c4433857097e31d2c0cf840d1a8d2f564af90cf0cf21a5c36e8635125a248c45581ed198d1eb638486a90c4e185c39d848109d630c46068bd50c06054c01b856f10ce219445888b910a61eb428784bd0996132461a862b184a221c22e88b50a7600cc4608c03044e1d5c0cc8121068e3042495c57709ce1d243a3857f0be513b62c480808783139c31a90cf125a248c34b86dd0cce19e4328861712be1d243508d75078215942bb90f30b12020407980ef17e230a4276860d1afa13842658b25165a2c9c289885e878335d431a90cf125a248c34b86dd0e121aa433c86510c4e185c4af873b0dee1c8c39a8d790c0612344558cc301ce054c1e085470ac615bc0ad886710ca020445888b9062e03cc42987ad17e2143c01b84c9097a132c3158d651afa221c22e88b50a7600cc4608c51044e1d5c0cc8121068e338a1e0cd7912be433c33c86970dba18d449689230e6a22ac66181531aea039c246860309ce199c328872321e618542d583c1113b43f42b743c18e960f041e2889c91570594871489d9a861c2435486170e761bdc3a5875721ba230c45388890c5621c62218540878b2c1c1f783f3156229241d890d0878335e46ba87090d52185c39d86a10d721c74851888d111e224446588bf116a220c45d8871113a22ac467862d0c56110c4958757078231e40ad8081062e03cc26f8bf109920a9451e43c18e921d1c39d874b0a921bcc1e284a716ba2c041e08764878b1a4c2c883c5160124ae22186f71255248e34b86dd0e121aa433386510c2e1cec37b86a100a6014402b84ff19ea0fa4491872f0ac625144b286b912921c74851888d1196220c45d862b0eae301e221892b8b5614f2492c6b90e3e428c4478377117e22ac37949238d42014434b805709fe015402987490e8e1be439a838d1246249463e8c0718f213ac4a249258d42014434b805709fe2514492805500a224ac1ba8d0309d63052495cd2d09d6306a492c05700aa34a41ba8cfe9247159449789271256248c35b90f10af22494289846510bd33d635080510d2e015c27f805500a6199c37c8fdd071a3fc46a38d21183e33d46a18c7106ea441e27589229fe3014c37c8055071a441c1f9896512160c3c7f851078e9624ca7eec6670e961cbc883893300aa0fcc4b28fdd061e242a883c6f700a6015c2b186a100a21a5c27f8d471a96307c6a18c71220b13ac2a58986a207440c51b83ef1461440e1f983f91541262e0f2898b0f7144061678a5ea1ff22e43d650fd90ce22c487dc7cf03d543e62448570a1ef24ec3c650f58f9e07b2879c7490e8e17ca878c9290eda24ba814c0f9025d2eae5db8b9508ca2eaa496c697125a1b723ccd0290f3143be5bd8419150943b66258b7a901f22d440750e58e961032864c70d212f22d445686f2a0a722c44334cdd8f96264645b879e931722c43e7492da19e199c33c86510c6a257c3a5892d0e6a425c4c5806700ea0ec40b0815b075a312c4c8830f21ca2dcc542823915b926463a58c4b0c4e0c64116899116e5312e585841715b926463a5840918960bac30b873b0dee1a8434b8cd919ce26445a74c4b99ba312c69e83471569336638b86b719b2158a673c7170d6e13fc66cc45f0eca419431f49918e2e1adc3b288d1114e224c8518b40931719e43338735212e194430b873b0dee1a8434b8cd9062643340408ff908260bac02989a70ac613fc35b87171316264266cc6790cce1cd484b874b19b20ea4585897119ce2dcc56e841921d9336666c9052a18342ac4124cd98c4e1d2c18b822d16161d2c2048a4d156a0fac1088cd8a12f1d1c5bd485f8e3a153c42f863e925b1d1c5bd857f1259262e3b290c913152a7e428893b91721e62496cb65219e199c3a586970d421be439d86350c2e1944397892d1616433c4af867921ce1cbc37c8a9f1276105c20c8ce702ba0e2c56e4ce781020c4c5424a9f92be18d431390cf0cf22a7c11782ff0cce1d243a3873b0d421a5c20982e7049a00cc673857b0aae020407784ff16822a145b986bd05161c5c81e4ce78be611dc65fc1d909fd2a7e33c90e70e5e199c3a487470df21d2c39190c1127615dc2f9909709f6075c23b838d006610dc875814102c610c4187822706d2102454f8609196630346328cad187e32fc12d804901ba0dd401c8487206d2a7e37c8367071a351c6968c7d1a06339c62a834706ea2a7a875c081062610c2873c16721c703d404050c18df2104c20b838915b9425e37c86a10d2e13fc077808102ce05741c681d901a224ec20b841914cd24ee6ad8609197524b6029805100aa015c49d89a7071a13fc35b8717125a262c20b876511a2229c44990a30aee2642829c97101013f763a389790e2e1adc3a589330e76243c20c828b1fe20ea448b83ef063e3f741e34ff18e8e25e43a58933121e10642188921047233e231ac6970c6a258633786d68c6b257c34b90e70c6a09e433c86d892bf1a5c4adc6770dad18d67f8863521822db43a590e321d61cc43338d4b1a8e123430182ff0e92)) (q (ReplayFast.packedGroup 6 0x1aa430b870b0e7a00fc022890d0d7630b449883ef05160c7c31d83c6985b243435d84130d521cf401f80430522108c164897507d21c5c3c2c8ef0f0a1fe601f80450b5616fc272893e8fa7163c6ea818d1d91163e0c281991b850e0e2c789630f3e0e0c399458f882625b435486170e161cf401f80450b1e1084498890d07de0a2c18f83c70d7618ee40f88251196229c44188bb113e18ac3ab86930b56130425084e3127d163e3e982ff082625b435486170e161cf401f8045185a24c448683ef05160c7c1e386bb103e209441188cb114e22d445d87f9113e22b43ab82dd0d2616ac31d84a109c61bcc49f858f0b72128c4a689550bae250a616c42312ea1cc42bf8634897f1aac38686170e860a2c18f83c7103e209446588a71106227c3158693098612fc5f94c298e860a2c20a83c6983f184c8174c0d86620a441c881b307cd22261a58889114e202a601c331083e2fe620883de97eb00fc021830f051a0b125f8c2a912bf221c45a87ec925b1a6c36e492ba07e2092491c0410086236619488d88feb232c3fa48d987520da244ec21119ad224612b8d0890bf43dc030485b85ca0bac1f3484b80da01c418c48198d8a1da23e9c03f00861b643dac69b05891e7e361864a8e7715e439846338c3e18ca37bc891116a212a319c66f0c6518d63b689548a17229c444405f80be25b402080450e8e1bdc4ba876d12aa0f062bf854080bf257c86786790d2e1b7431a892d1246219c39d8cc70782189c391850b0e6a32cc2c2808101aa0c5c07980ef0fa62f7c606833d0092021406187a30f3e22c445b8819109e1ed4286805f00ba0e9a3dac3170e8e1d2c3b68b0d149e0fcc2068cb68a17199c33c87470e961cbc66586030a1602040ad83b1075a31943e9830f08621ed465d47d38e96440c2048cb68f6b1d1c3a590e1195a0de456f8a5f08322b0a285c0d501e603bc2858bdf181a213c0428777809230a239dc3c10c6a433c49689230d2e1b7430b895f0f6a24ac3bb81510e5e159433386510e921d1c39d86a10d2e1f4c3b6860116ea2d745a185ed16a21c74289889d09fe117c42f854f0d12432c42d489d8e8e1be40ec81d51ab60e2c63e837315bd1f4e33c8747113a03bc3e980810b122d9a44ec6670cf219443a3873b0d421a5c3a58c2d01b207ac3e588b70f3e236402480c71aea0b3444e85e11805236661686a10d2e013c22f84ff1672162404080f3187e2fd23e9c74b01de02042c48b39160603440ec8a7d0832356a3bbc0e70c12257c31a8617219e24b438486970dba248c1e087b51256054435486670ca21c8c0f587cf0fa21f4c45888a510f6206442a88d90a1a1ddc02f8481090e0e94315871b1106232c4468bd516c2178459e4bd58d6e18fa3dac3c112be433c33c86970dba18d449689230cce189c39a8c1f0f6a035407980ef17aa142c4278855116e22943cf87d117e22fe46188049187f02140614bf182a607aa5eac6970dba257c31a8627219e19e4333892d12460f0439a8c1f0f6a03bc079831701aa360c5fa8c2d02a62fc4024808517aa1f2c614c8b70f3e030a60fc6090c0e360a3dac081075a0ec40ad8141203a1c8c6148d8318aa31f407c8c1f01b230b461f8c511ab61ed40f34c518e8e1d2c1758430987f1d2c0cd840b1a8d1ed6025874b0f961f4c45b887b0f6a2364097812d0eee152c20b8d7509f62bf260fc15b18fa012c1d68141183e356c0f587cb116e1ed4097812d0a8e152c1bc8d751ff6340a614c0810282039c614850b8a1a142c2468481090e12f46bc8d6d086e117261ac50d185307ac42a88a50fa1307e1d683b102b605043a3874b08620bac166830f03d6102488187cb18e2307c45b804b0f3e031a3c7c8b10f1e0182612c85903ca20b43ea4c1b8a1a305686980609257199c33c86510e5e34b4304892b010203bc18987470e761a8434b874b0afe300e53e8b3916ce2d84581841919cd24ae69686090aca1d1c39d86a10d2e1d2c2bd8589125629f459c8b6716c22c0c20c8d2303b2339a495cd2d0c121d243a386a10d2e2d1c59c8b6716a62d8428986b710be034422f84fe878b221c45a88c08783139c4af90cf0d2e1b7431a892d12460f041e2889d8cce40d46b4867910ce331c23c854708ea00cc01687470e961c8c44e88ab1a0601342bb87351b06054c30384890ade218c45b87b5125643ac09b816118fa40a462a492b86de0e140998c7c91570b9c126489d998e151c39188ab185a036444e85571b0522760a9860709122272455cd5b0df203bc069808105d215ec09b8d030722360c63e83790c0e177c56a43c592be18d430b90cf125a1a5c36e8923078219e4273866708f211d40168031078a182432885570ac2177c39a87470e761bdc3a58b6716c22c0c66c84170826106456a8a7d075a0c4c8664867a1ce22ac39a43c5878a155c39a43c58a8e1d243a587230e5e22ac6658603091a1584632804b029215bc43188b70f6a04bc07e818319150f0631a90cf125a248c34b86dd0cce19e4328895f0e460f04027892b0e6a22ac433848109d60f146658c0d0c0603bc040901d03aa050461f8c0318c9304643187ad916e1ed21e2c73510ce13ac24088ab0e961c8c30480e718220c5c07980ef0f5a11941e2840d183d304639a804f0e961c8c040901d0282056c6088c811862316407c81d91aba) (ReplayFast.packedGroup 6 0x1102276c58709d931e60c281991b95300e0ae815b0e6915ee2bd856292871cc43998169076522b629887009137146c38043ab87560202449cb7308ca2d3a437c67907561cca410cdd71cd6069c79b481f83721852408c05300aa0e423fcce291b1e063470c47858b061cc209ac3ad026a0e2a321c6c712b5169e30c86bb0e3e08e43204171808201140b8454587261cca204c62118a1018e4b6873d008a18cc020805f00c62fd4204895d122a242430b86a90e12248c48f85a712620a141f983250a8a20644ba871b20a2207c41188cb116a22ec45687570de616ac3214545864a2fd448483f3050a0114319895d0e121aa439e8413078e207c41188cb116a22ec45687570b560114319895d0e12185c39e80410a8a258c38f86f30c8714442a145a792460114319895d0e121aa4364873d00de01b40388073052e0cac32183e911de1fe43ab88bb119621bc21283e70b4e18847f581cf05f9169e353816d0e021e142d3894c8a8b18842a247858d4e1c0425085110b2d10260318bf50d9225b439e80450c66010401f8043067a1c2c4ae89090d520fe41088785081224c473a8de3063e0a1440888cb103e0f340c688ee9023185c44187eb0c5a0aa432887ef85fe1b623c2c33d00c62fd402f896d12120fe4022863312ba084414b8785123e01bc03883b30fde10440218f4f07c63d4c1b981cb1d591fbe21280628f0b0a5c5fa8c028c8f229c3f745458d92199c32582e7186105c62bf854480c725b439e80450c66010402181710c421bf4031864712ba243449889630f0a2454354870912460dac1b4891f07d20e4c20a832504721c7c3ab837b101e2302323c06302e225b4022863300be1c2c39e895d121a24c435483ef0f0a1d5c45d88cb103e31f420984190c8d1e1637d8041008a16ac2a1406380c601c40b890750c4201b401f8043121a258c3c289151246190c1ff891f0632242411c8cef17c60a8c669478582e218844b1890d00c601c483a806f0082010c19e8785123e0ecc11c8cf118860d146694785808a18cc4ae817112da017c210869f0dfa0f9c0b68c810e121aa4031807120ea1cf447787f90eae22ec465907d02fa21bc4a3884d12990e0e0c68c8882e325b402286330082018c00e804300e2017c0b883830ebe1e144ae890d1262245430b86bf05161064491824b123e10c4628871b064a258c11c8f671e9218a4320888f112622fc4538821102241441bd83e907260db23c2c3830e7a0114319895d121a245435487090d7e248c321891f07d21c6c20d87848f831b1c36c46438082010c7e643838e7a01143198063003a01c41c1824b18a21f044ae890d12ea24c448f89630c2e1aa414586bb0e3e08e42f785e30be217ac4a389551286253423284a70b5e226c7f986428f83018c038801d0706092c628873d008a18cc020804312ba24344ba8963122a185c35487090d8a206435d832b06d60fa41ff83d3121223bc35382810ff2128483944ef9d8a39940c68dd08707248c48a417192da0114319806f0082018c00e804300e20cf41c1824b076631442778c7902e2243448f8963083608e40e287c0990300fc02183e907f2242414882c898f31d7c037833d00e20ecc031801d049601040218431121a24c448f8963083208e43e0417180de0cf403883b300c60074125804100862574486891f12c6106c11c81710f833d7473e83451e9105c648f890d12c608e435483bf00c601c400e824b0e1601b4020803f008631e418c890907f208447a28e731e0a37847a3876d01ca052c0cc83d503da3b4c3e5808701f61f040b84c7988361c6c35f873d007e010c14882c907d21e12277c06300e200741c1824b18a225b4022863300be31e44ba873d1032104c2f8895d121a24c448f896312861aa41f7828b18fa1aec38f823909dd31f61458fb698f3017c4ba8427103131967618dcf031a398a628c6670f3d303676c8e7b030a3c4a1c1c0450c6631941c1895d12da1aa4385873d121a24c420c83ef05160c7c1e3881f119622ec3ab87f911dd0e0e1c180450c6601b4038805f181a0c64618895d00e2018c00e824d00da0c64198833d121208446288413072206cc208908298cb017c1c18975038a206262cc2b30d4d3036031801d00e21084606824d18ab199c5fcc6c30dad0e0e0228633070625723f6cc31045e0bfc16e438392da0cf4036807100be0e0c18c8c310fda1024020803f008624241fc82111e12378c73a819911dd1fb6036807106321aa430b870b067a0cc444f897512120fe4108890d12c61afc140871718a2104c5fc869b0db219443168883110e232c45a888d0fda190416782a898a324340388063003a09340368019008610847a58f4905a238e40698c3f8d8e1b72618c667185b1b0c36c489f88462062323c81912e90e0e4b686a90c2e1c2c39e803f008a017c1c1881912ea243435f864712620fbc145831f08320f1c40f88251196229c45d889f0eae1a4c2d584a109c624fc26284c11c15191e354873d007e010c198829107ce0f7c162816d07d223bc32386d5201e1fe4250875711761c0446585110b4e21bc2cb894c8c8f0cc41ef83e907ce05b4354873d00c60074038817d129a16dc3ab88bb119621bc426894720fa093436186490c8e12842ca484d8a26164a31dc8a710990e0e1c1866712c60e0c328841312da))) (q (q (ReplayFast.packedGroup 6 0x185c84b51318dd61d92897c32906cd44b6199824ca2570ea439a512986520ea41b25127851a0b1a892c28d05f1448e14686a6a24308441a5511f8a321c0288ec57f0e61446e111836aa233129c36084f4a22f0f64380511589621a9a889c80121220e9a867c3f502de433a888c68d0b2143de38586b121ed443e0458034a21b05bc43b501b8e16406a885c31d0e1643ca7d2c6af1f49442619583e4a207088c83050f787f21d5a879c6190e3e425a878c32b07c134b63608d2ca1d70a741f150e38f2a22ea870c78f0f4543768588594a1b71a9416350d3864a0f22867cfe50791433607884dea19709bc12850bd8ca2418285dc165077542de228853ca1530cac1b350a58e020c6c1e450a3863e0f3284cc6d30d4d422614883dea0fb0cac3804c15982a142283ac2911c1541ce14d9051853a4202827c08f1fe9412610c82c2a087117c2a75041a0de164a81ec4ad211140ee28d853ca07310dc23950358e121aa443a906f0a1623143168757040e0fa41b6486190c21bca2e8c5d10eb140c63658495093a1922335c5870cd61cc2814c2710495409e1f48fe2a04b04141aa8128a0370fec3ab5019889220b40305015892a125c39850058e0a18aa800c5cd09b93fce14b82fc9fe341bc3794feb8b061cd276cc4a31db13f8613c83b29fbf0be417d8295049d3f762a7885d10e53f460b081289f9f0a5c1ef4fb79f4a16527d9c10502513ec63c68805060d3eb62e686149f4b410c3ab4f8d8f5a1e027b3c45b0a3215cc29e4f5d8afe1ce27a9c5ad094a228a7a7c45b1f95172e2e587589e97140c45b4f49a0b23c227a3c63b10e93d162e987589e13144c2d98f05894a164276cc73d05160fd48394ed3894e1642761c78d100a0c22756c6a90ead3a6614583ce9a5b0a0444c4cf5886e11da492c6191249339e39f8ce68f8b16d43e24ce38e8642da63ec73f207931e63a0904897ab1cf47f048db8c3e338a465c4a51f9d21de3a18876917f00fc81246818d023f7a45ec0e721b522e638e90a289ef015c27b48b78d723e9245ac6191a5922ce39f8cf491371d2444d489f8e8e227a458c19d18f1216e3a5885a8b1f066c2c748af8e8631f2455c04b205122a630c8bd4914f0154455484d8e7e2132452c7432179228e3a090989143056c818488d882a413a1e5c743079518ae30b862a823700e408d463f8c3218fa10ac03b0429085e01d8216842700ec1094449807a1122225c03d089502a601b80a8814b00dc05240a7806e029a098c04b026104be025812e8267012c099412d809604b208fc039023d030602480c0818b012406240c38092030a063c049018d08f6026823c847f013411f423b809a08ea090c0390241113601e844c823b00e408e48858e863eca234c04f08d1119e02784668c8318643204841917e2102440c8bf11091e56465879490ab232c4464017914a005a3f3c8a50fcd1f7645287dc9007229440147a5914a1e9241dc8a510a920ce452883a8eff22c43bf482f916220ca3f2c8b10fc91ee645887b88f5f22c43d741f9905e07e23f9c82f0fe51f2641787c890c3220443047c791021f1a44cc8a71179221e45a88b2901322d44044837916a221a416c82d106d225e416889890db20b44364859905a216243dc82d11b520f6416883c906321ec44b480590f620123f4c87b0fd11f7e43d87de8efb22e43be482b917220c23bdc8b70ef51f8645b882a8faf22dc3f046f3915e1bca3cac8a90de51a4e45186928f27228434941f98fae07e2030c79500c11e363c980608f171e3403047818f16018200bc781002d1dfe3bf80168efb1df400b4e7b88321afc39f816f05163f42414c829105e23543b243c78e860f1a1e7c743079d0f263a183c8879b1d0c1e647578e7a1d5a3b2c73f0ec916563a085948b331d042cc45918e8216422c9c7410b25165e3a085968c5b185c3164c818c46320240cc74710311e7e310879e80bf1d1402f4e75851a42ea739c26b2071398e02a903a816703cc0594e3980ae40d270cc6d32081382e3a590269bc709ac80c4de1808240026e7c271203536c6020900484970154125424d80aa0932127c055049d094e02a825288ef015c23b447b80ae11ea23ac05708e911ce02b847288f3015c23c47698e8e1da2128c05504a1089e02182269b0701547d843e78e960f9a2d4c7490b5102de01f80b6816b00fc05a42058c4a0812220c623088104a6020812881a70144069464f8c42193a09fc053027d02e601f80b88c9b1884326464b8c42192a324c6210c9108960218224845b010c1164229808608a2115c04304551176022845c87bf1d2c1ef43e18e960f821f1c74b07c50f963a583e48c6f187c31b47598e8a1d625dec73d177935f63a48fac9af31d248524d7580aa41d26b6c04520291dee3bd80169ad336c4725818d1d31359638081131ab5148e2918525006935766ae8f2d0c063cba6aec6090c0e3e326adc69f0d3a026c8314d438712075c1c64d2d8d6e1902628c62104923142694c66f0e61348635682110551340e198842120f92ef63a0873f177933fe36386210cce42a267ac6bb0e2e1d92671c6250d3e08a41624bc78c2e18645e34cd98946140c2794ccb8b0a1cd2663c317187d2ed638b871917690eae1d683aa998715dc39a4cbb8a321502659ce111d26066479b4cad82ce07ca640c4950932) (ReplayFast.packedGroup 6 0x1014624523d88ba150291cc315193309f436c4c4987d21a5430f862116e22dac5598b090e1a1d0c18f923918922de43b48c99104617bc21685eb169a2b6c5ac851321e5326620988af085e2a0a624cab30c422dc41f487170d6e31242098765119a3eec4578a83061e32fa624c69518921b7415f830f1506106465c8c99030e2faa624c9670d2a1bf430f86210512488c0f9807d00f605640af867b07161b6456d82bf082e2fac64c818d189148e691e923916f148f634a923b83a21da291cd2390b3e2d6291cc62116e21c5c5848e7b150607440e78e74a46f0dd463152278082489a91ac6fd0c4218941c5838d08520932919cced18be0d1469c523180da01bc0f9482d80c220b42264a8d9b1a33440c5819d21f6329c62f80671b610c865b18321151948be9178bfb0332316a917c19d03422f5a916c69f058a236c03b807b04ee07cc6685229a45233345fd8199030e316c9078ca2a45348a45ee818b033a2f649078bd6a45306840ca81a71912483c61e42898512059403681f2a1f736340c5922886430c8415f8cbf8d2a1b725e1c78f21f50c8634a895b06412eee0ea8390864310145dd895906412eee4aa8077062e236a190cbc306422eec4aa869f0dfa1884312922f197e48c4126922ca4631ccc5dd83210dfa09c4916c389245932fe0b4808104f232fa917c9550c421894398873504fa0eac126922d8c422d8453e8ad5083208e467b5015851232b439a4bc39776101418786950d3e187c162903305e92eee5dd8bc30d2a1a74310862303b217b423b84fe9fd71a7426f4cbf84ea0b125ddc6211786188c23a87590ebe1bec0eb8cbf0ac62eea65fc75f0eb215dc5dd4bc38f0a101403f8feb114240543ac86950d3a1bec3978563197e1d7c5ddc5c90be52ede0bd817720c52eae13a8228974b32c4654834518790c862018b028513488c8d94237861e1b620fcc289046e082419081f88647045c191834c951b100c58189e1245a05bc34a86210c4a188c3ac8ba517561da4216842f0bd617c42f78ae904a62a345db847b047233f25d5c5c917752e963108bab17862eec2f385e9176611945d24bab8c4217ac2f885ef175548b620286950df61bf431086250e8a2d9c3b481d703b210b421781d118c2094c647922d192648bc0b0806f00ce359415f86dca45f1a541d9922b04f21b62916c37515a948ae13e83b2a453329c6c6819d0342317c5ff9227820648960469062a44701dc07a80f111b5488643c90ad0791487e25385948adb0ecc1de836f0e4615b409847918f2215aa90ec3551985486e137824ea43307ec112521781e63fd28bec51322f92976385870914b9485619b829b07bd484e32790290c91484631b82771f95483e0b18db0a41b03cc26f520b81e21382904c0f51959481e3318fcaa40b07441f252038c42447a900c54109b614fa7d2cf090b663e9245cc619117146be8d78079195943d63c790f4a3ff1c04082832b1fa147f625184f0a3f702341f1500d8c4240328fcc4430c5547de1268388a3eb0cc41ef51f38cc62fe28f8c277045947be18e8794a3db126c22e51eb86be1cd28f4c63b09e1479e3a391e586521c028f1c285078d478622d8632a3bf07ec12550518dfe472482883e4a3bb12b425b845ca3b7114422051d984460b0a8ebc2cb058e08641498034a3ab0ea481151d382fa35f28e8c67900c60202086c2db0475042e09f810d02161c028e7d1c10f01473634c84de89b3136435351cb81ce309428351c9866e0a6c1f251c782360e7c40e87b28fbf1f7c41a51c585e2448a8e1c0e721e947063d6812ca37f00dc0718780a37b1a9427051bb81f6061408e43038f1a2014181479d889220b43ce51b980f6162a8dbc0750b1546d60968013047546ce0b281f2a3631a6427051af82ce162a3bbc0890eed46b60788caca3570ca41c446cf8d9e092432551a98d4a0b0a8d3c2610076012c0a390948a5b14b438051a5821e02341ec8182a347043c38051a181f204728cfc1ff045146761ad8128a337046c00680a4a3331ca45b15197811a02d28cac0850186029c8c9c93b0f4146465b38b330b722dea8c7c76b0ede2d928abc11b22ae04ba8c6c77116f5462e59f8b390ede2d0a062c0850189462637e838ca30f09cc11446cd89621b328c2c275044d460e2d985b713e141a60229068907b425403087bb107a04c400a8466a303123430280e7183545fe0688430a2fb1c4c2b4854ea2f742042a043c5878a18aa78dc0db01b23c6a8bcc16106be0ef28bbc089018545d607380dd1c6145ce2468d86906320c442b517182c20daa8b7cd771a0a18f46c5516d8f1a20c4330516b870a056c1dd4cf5892633d28b4c1f50425459e15e8226a2cb0fc44e05163a2c60fac1f689aaa2c728dc1fb89d2a2c30bac0778318a2bf0fec4d5515d808a00fc26f513d8e9644f28adc29107c5453e198914ea2b303c405c5157a1fe1eda366c6cd0d4d455607580b8a2a71afc3b248b786620e2a423c503214222dc423883ea2a3098c84a51418662108c8a09142a29f107c14b83e6a29b1294269456d982215b28a5c6171a5945262018fe2a28f038c2878a9f015145161d4912ea287108c3b451418d360f9a89fc4011fc544f6198870098fb1afc63e513b8146134a238c6cd08e2192289cc2110e1a18b289bc31d212d44d634883cea267)) (q (ReplayFast.packedGroup 6 0x12c0a4878ea62b01fc03c86c90631085612e862903ea0852989c6d309fd002e01e882f0f1e002c224531181e64bea987c69b05854c3604c80970d4d4c2e0568034a6130cb401a53078066089a805c6c72015133e35784a50b66133a406c32506fe20341e3507d8e9641f2982c6d1085e1da28dbc32d065e12c2871d01b063a438a17dc079236d0bce17d869b05e54c0e10d8204a603418c21b8701066e00d297fc3311f9d4bf61f683c8a5f702347fa52f984f641a426e52f7815e4bd6149809aa5e706e42d451a182864682978d09510d215ba977c3a32347470440a41118222468a975c08525d54bb603d807703e54bae06b80a6a5d30adc35347998f32029a973c49501014b9604492b0a5c71c942b852e1a1c245da96fc08725a91e76264879d25a945ee0148023003600bc8bd52dd805e092c19a87008c8b191412752db82d20eea96cc49708ed4b5e0788ff4a5ab038c26480a6a5a7021c053498b828a262c09752d18a3616a2967c81d0f794b3604280d701854b2e24a8472a59343fc3e681eca54f03e495352c7811603ac05a438187021c02962c2771ff14b0e00d802301014b060ff833a803300640108080a33724ec8cd52bf8872117295ec04f086640621a9c35304514aee13e867aa5730d7c7e851bb829646ea95bc35f1bc14ad604780910d4d21ae2b8886b074d4ace318845ca43309ac90c52b189d6030a940c03925014abe0758ff485db00fc078808085cb0b9417686a6a55b152c097528781f60d1408d42af84b64a1a153c2a70d0a0aba8a8c03b0292012c2489150a557051407e898b025920ce1308373073d119e28c85770a8100164199095000a119a954c0e51785025604a82e501a54a9e0ce902b83ca40ac08e52a58056034a951c0890181163e2c78d9b0312369a144c2891fc549fe93f819f03122f62950c2c3059203cc05a529f8a96321a94ec54b168d4a6e0499062a44b4974912528d8d3e4a3294cc3a917554a5e029805523114a565819293882e2b52948d26d19aa347c1a38c44a51f0364615528d8592461c1635013a026093a55cc63d15714a2e0a180f902594a2637e81c103760e42943c371073d49ae9338d71090e361a448d26b112233b2942c01304254a0e1a39168a50342543d8811ca4ff32540c38be8a4fb347c0cf8be6a4f7037c93cc0870149461e30f8625230d49de07480db185549d62e9845ca4e705bc584527182be07ca937c1c305f949b69368c4706823102936c343068a335a8b8c3b522e20eea935c26304ba334a934c03d0076337a933c48f0916359a932d2650336062461d5265988e061464a526381be039c5f94a1b9432286a8cdd0ff233549864fa865313e5497e01c803d1899497601080650169490e1b08baa9a3701340248c1299df022c069426784ce346c12c8d0884cf099c12e8ceea47f12549215239997a061464d5233810a30ba918c899104a0f32916c07700ea0ef2911c07d00fe0ef280ac12f182215aa5d2c8690ae12ba66d88067244d12fe0ab84be939f264406047998f32079225fc10102510c8630687348513412c202861f0c420c843919015097e0a2491c9223196233444e7867b093a1ca466449cf897e48e42028321202a0a249118cd11962100c37e806900e201dc03d827104f632ac9168ba5244e04a46448029020202d4631838d1afa0dd45748ac702de273a5d2c4bf080a0c8480a82892472488c668925b174a2ab2911c7230c3e18843129231244607cc03e807b02be08a433d9233155948e680a83210c3e18845b0865316bd0a2625f840505120c84391923f2472334291fc61f0c4209f433d807d077948e639186950e4a48e48228cc89757187c3128baa9433187c3108a190ca6285a62fcd350e56362225fc4bf202a0c8420286950c3e18844f0895512b22d7c5b0865321f6317c5ff8d39857e1b6262fc199030e317c65385371bc234e225fd01506421c8c201840507d21a5434e861f0c42194492e867b09361b7415f830f09be12fc3b4841316be2ab45b08b03165248fc53e44bf8c3e18845af8aad16c22c0c5b38b2914fa1adc20c84bea4bb09ec65f5257992632341a28c3aa4ab18a465e524f828a04ba923c04f009631da922c029025134e669c87250e4e34c280ac3210e46101434a861f0c424054918922303e601f403d867b0dad34e669c87291b154056190872311ca1a5430f86210dae1b7418a849d0cf5312662486050bfe3622624cd850bf63602190c40506423124926901524a2491c24e88e591ca4912923c40518921d6492690150806491c01f804111de172492a52479ada10149288c49249a495c39a92470cf223c42c28080a48f1d642028c490642493480a92511ada495c39a853724b6493c92e925f248e2e9292fc9171996020292ecc490cf2494292dc61f0c4a09dc114524783321a5430f86250cf21b7411482bf248e0d145f3524fa49e30f292cd2491979495e37d872f24ae008c03381290a81495e13e872f0df640742a052559262006c00c8183129a05bc6448c3b03322f62929c5130b25494634a86d6a49f1824629524d8d2a492e18b86dc9adb3d146b652498c12359a923c60919c9491666286031991490e31086230aae11da920c2d106054056918901491cb181c3048d8091c7238c4728080989331244f3523f8d7612fa624c7590806) (q (ReplayFast.packedGroup 6 0x501671c8562a1bb0a34364830f05e9434e86e918f0ed643741f48417281a175c869940d0ed6437438a85d716b6105c4f4816f280a504685688d5104e41bc28987650d121662a06c76b21ba0fa420b87150bb65034869d0d3281f2d6c0b789e8a81b1dac85688d528174fec5a054098d920bdaa03ce390a8143763b783e9082e0c94826904b16a63d145948759094a16ac4f0816f21ba0f229a7c5b5269d50162ee8b4e8b2f05bc2cb54038d161d929fdc6bd0ec93c7e35f93fa9beb37d478f81871dc9500614682f6a7ff1a6436c53fda58e0bda1dcc07700ea0ee2158c2b10d4d4fee35e8a8aa7f342ac2d353f790020c029face6b03463a1a9f9c157027d4fc65af91f316c14fbe1488318a7db0bfc36e53eb861e1b729f4d18f16cd4f9e14590a7878e429c3ab45298d8614a29f2c05300a2076a972c3f125c94f8e11c8823101e0dea9f0c8cf0ec9444603b80c981923f7a0f4c8c11176425c842911083cf079c02c81e8a7bb1c549ee53df90520f3a9eec2390b4e1c9c1bd53db85e609c47ef53cd85164f329afc743050a128c9af53d984e209429ebc6ad0f253486986818292bf257c69053d5880e3f8a9d1c42127454f4e84b88730b214f4635282f8a79f02ec17e53cd8d82128c3c453cb87ea27829bfc4a726fd4f262828ec2a78f1a6c16353c585160f329e1d39b010148c630c9230a6670a3499953c1816e4cdc04885a8a77f4bfc36e50718c321ae483853bd86ae1c029ddc04300820daa9dcc0d105e54c8e2149322a76f194439653b58ca21b5a9d9c28d061e4d029d8c17d26754ebe11c90788a4f35e429385a8a7234e449b34a898d7e2a227ffc7490d923ffa7eacfd51da54eb6858859895131af4544508b8d92422a9d5c6c922454dc6136831883031864253937082ff06040bf9062a753104c40c4ce382de338a9d3c42d0ed14de621688188a53198c36d45278a4e14a49bc86a6a74b12a426f50bd840e42f29d1c40323e93e367c6812ea6db4c349b653a1834a36ea9cfd353236515460958550a3df1c548f7539d8d96192200bc017025d4e6e02280430c6d4e6625684e0a72f186435c84a711311b3e33186cea72b1b6c7e3cfc720c14e4e1988421267e05e4408817520c54e4681c84fea71f4ad405b538da6121c029c5c3a90e6d0f8e1f383e3065610429c4c18d1bbd4e1e0be933ea70b0a5c21283e2a7070cac99d53818946226276cc6af0d823b629bfc6c111314df635282c4a6f708ec3f3c7e70f752a7e54f850699bb33740f24799810e037c0c38798a6d718649b5533186664cc29bcc299052a00d29bbc6ad0c55005e00b87baa6eb028c70453738c321ae444c45218a421c029b8c6b90f114dbe0468182a6db04440c145978b2e1a3484b536b8e3a425a996c32d2659470e3c791c2a65b0a3c9965369852a091410253678952138289bc715226d4d9605186b305554d8e03d807506313a067408ee1031a37c29b0ce8d1c120664798535f8d6622629aec27906314d6e0d281a71e614d6621c84baa6af0a4419583ff07c941d61ff9074a6ab129c2cc535380ee01d41dd44d789ae1a9a9a8cee91e4e061c6ff534f894a165a9a6d2b501694d2e950808d05914bfe07980b89d0709e41dd4e659dce06447424cb39d0639940ce8cb29f873f2c7e190609e33107c97f4def9bde3c629a4c42526693b7e76281931ba137be6f781871dbd32ce73281911d8920866598821033a06846d44e659caa062c7324e839e3a3a0c0c28ee2a68f09bc1265345a0b2165a9a1c099011a13829a0c2c7258e44927e1c21d1f85484631b921104494cfe198842107cd4cf61878e18a6770a5c21283e6919712943498899215a21d44655339a0de165299bc08d016d41261479048a66b0a5c70553338d920c3c36c82c30ca2081c9975331852a090c102532f8d521c24316532d84320812995d329040e18b432886daa6530a44161523185161aec3a19230a64f1aac30b821105020fdc3c487eb1f714c9632985a6a6471b24146830f05ea40cc16151f5852247d23f6c7ed08114c867d486cf263f125c2394fb7894a16cc7db531b80560a3c95051fb816e023c8fd51e3863e0fac8f1486b82aa21aa8e8c67723a14bde31087008d9b1884366400580960012673c61919cd40ae0a5902aa54f051495352bd88fe4af2977c14725dd471e0a691c6a303054c8c04c79894a31e24c5c0fd131520ce0a28832a5bb35d496e503d8b9a40f2867c5b7219d4b96192931aa50f053494352b381ba4b92958c0dd25614ab60a492aca507095c9415225807e48920fcc61703f1465606b9194a2cb0fac8b251838b5e460a8afc3f922bd4abe200875ca4f712bc97b517b824a45ea1a9c27506a5477e24d92b28c8b09c4322516984ae45a28d5c18724f545d61d491aa91731ae445c40c581ae03128b3c27322cd3c6e06e8f1a939f03a48ba48b58e2e22d2455c143115522a638b88a8914f09b4453488d8e8622323fec0db060e273c3fe503981164aba135c26b23bd0256077809499df03ac6774e73892640e20fdc1fb1ce538e62498e389bc7010c6f1531d8da6034417e531b850a105c1e35309865e4c22893c30f224d4c660b78594a18f10147f1483da1620f323efcfd50ec9113613c90c6842b122c31480b51fea12f4150844d0fbe0852002c83d000a00043dd8130a62f) (ReplayFast.packedGroup 6 0x1cf430c8d2d150e23143e390ab0c8e3b9441f8b0d013e0cac38a844b16de194c45c8b510ae614642a08115035e118e0b6933a8897110c35c86270c6e3f2c1038651054e18fc320846304b2112c183880510690df62898ed283030df43818723107e2c3404f81811dc90ede14093250b4e2dbc32893948303293c1fe86b10e7a1d34267869b0d6a1a5436386c90d862d0c5438b750502186411c81810a2e1b7c32885a7111e0edc2538b5d0a3641f228bc09d05020bfc98882ab07c61fac20987f505b906068d885170b861d5c5ae81811175133e52783fd0d621d2c4bc86d70dba194426783130f2a1a7445f85170eae230c28585cd09ca110c22d85dc8f2b1b7418986d704f6422c310861f0cf601f42e69424899f09ec3288a4f07fa1ac439e8a87063203cc28b87571186142c85584cf0b4e1a945ba920d0cc6110c2eed37716dd145e2d585b709c212b45ae44cf8ca242ac2d38b750c42403433186a716862dbc250914a86fb027c41f8b0d041f41d40e89356814301f40f9409f9dca221441f8b0d0e9a2fe42088ab707f60c74a15836f0e460ed43818715041e2ccc3578757118623044228809069a0d2c08c879516ba12940fb8b51013e028426885050bba2d0a0fbc7031f49027e38a942b107e2c34381836f0e460ed455b8bf90e9a10441078b3307f61abc3ab88c3108a2304443831d10120d341a581190f2a2d742678323101e17d44bb897316a215cc04f879104ae40541be409f8e2a50ac41f8b0d0e060dbc39183b5156e2fe43a68411041e2ccc1fd86af0eae230c42288c1110e0c74404834d069604643ca8b5d099e0c8c150873d12ee25cc3968d2f0ca2098c871887f0f163b0c28b8b431eda0c3c15f8a871bfa4dfc04f81f70ef9133e3818d1d0e5a123c24584ce9a3b122424684ce8f2b0a444bb89730b82175c5a18795057e37fc0c6817d1dd11e56251820705423dbc162825f013a134c26884872791083ea1385f507f60c7439e897712e617346998f810f2a0d341a58119040e3efc5b786a9041e438c2898b510ae63e0c246879101c603a46ff82bf1edd1e562e6873d100e20243ca88c10a26406c5a886a91ece2dba5fccab707f60c74a15836f0e460ed4381883f161a3b944428bf91ef2293c68e85cd1665347614883fb1ef2347468f873d0e9625e44ba84bd0d5e1d5c46188c110120d2c10385c126524a84164931b16ba0c3c18a802901164ad47318a87222a38f47ad82d726fe2d0a772c77116cd2fe635883fb063a221487b8f791186230442288090696081c10885cd0b822dbc5998b5d0c6e028c221914c910b16dca13483f8e460dbc1df832521a627ac41f8b7b0e060fd4a188b6717f20ed4a158ab70816221452793fd27f219442db85bf11122d74599903d16dd22164f583f51dca1b2468f944111093b961df836f08622a1c20a8f76910b27ac1fa83251ef217342e08b3316ba1abc0b787571dca230445d88091fae0d2c442820704fe4d2a5fcd0d3107e2deca188b670e0647e432893fd22062dbc3298bf916e94ff64f58a4f27f216ac2db85bf16ba2ccc6be84ad09c24c4436f53f9850a1ac41fa93fca3f3434c41f8b7b28622d9c4f583f50e064fe452786b1050a47e459985bf27fb1d5c45d93fd287d47e635883f50b9a50e441290ad0a16231c3ab85b716ba40f42568b6f23f213729fcd0d3107e2dec4f583f50e064fac543841518524fe48568b75118e188436194410eae1aa43578fc0a88316ac2db85bf16ba2ccc7fe86dd056a46f27e0cb6f1f822ccaa18d0d3231a20fe86989eb064a1d348258b671e8a50b4599904d16ba05bc41f809d0146293c863942b156e1c1ca18887310f22024856834b185222141038a8704fe0c3c1625431a1a63d1459989eb20962d9c8268b5d094a05bc2dd8594907f12940b785bb286220fc8428594a86312940b785bb0b2a21e43e490ad035a22143048685286150fe7eb8884a87b05bc2d8921ea87712942518b5d0bae2d0a8a6c5b5229950e614283f1110a4ff60b7942690bf217c8d54fc78d920a3418793fd058d14a629486631f8d50de07c9280a86b129444c5433a0c2486432541818e820602845c74b21154d6e0cc935a9ffb1d247fe53938e324fea89cc69f27250d4e356913883ff07fc1a951cf809a473a2b6c1490ad9438e38590e2a603015c9805431894a16b426848898d5a44e41088888a85f198c7a750bd9012221c1a590bd0e594fe638a8c2927c6209439393f8a7c70c949f18c28a85b0fb41f88ab716f6431c52750578516415c614542b87322adaa14c87310f2425c856868f0799509e2ed8b5ca84b1b5c97c86dca73b30a452d5043a0864e72a11d0ad079930a61928c28a2af03e48ab542185160f1aa0fc43708b944d67dd906d226950763d791a0a4df071493742378d9208daa0dc6c90db1506636384fea3fb140c8fe54178d5e1aa44f951158d8e445280ac14920295056026804b06fd503629e853f08ae503297ec16f25f944d689a8598a7031abc9c054138e861afc1458898a817502c0d581a31bad502e79b819f1c21434e869876b28262d6c3b78b65082e1c54a079415215a504446a8b4f0bba502aa0ad0d30ed6504ca0789e925ca22345268a8527d71b249f554138ed6434c3b785db16c93f567ea93faa81b049c0405341851a4d02869d0d31fc5))))) (q (q (q (ReplayFast.packedGroup 6 0x4c32a2ccd1719d60a8c5fd534f80861bf430f8625197e09cc113830f1aea4d3c1c44c0398065132a2bc69f05862adc44ec89d149d51566bd85ff1ae5434630f8625008609cc86882268ab71884311855b08ed4d3e3108625114e513494b86fd0c3e461ca1f916706ce04040e9934f1ab5514e669862919f5510694b86fd061e0c5415f8d7528820e2244ec3f9113951462e6845ca89f1944928544d8dfa1884312838b114e462292ad2551951510634f86fd058a512c1878315071a510409c81d31ab5512e34f82c5061e0c546ba54498076098487a5447863e0fbc1a554458422293aa21c2711ae93f1e31086231f8d510637e86210c4a09349a7543f8c3e189415d943b84e6089aa1cc6950d3e10a491a81bb05f150c61c481bd0719506e24c853e90bf32f45f68c9b01be052c42f529b82124a6a8c6d18d16cd3e8e2e384ad09b92b0656086090c0e3e8a560cf430c063d0255fc31328352af65608abd0ca62afaa15c69b0db14fa68c693e916c546368c68b770eda2de28c6d18f2319504614e8179267d4ff625284a716454fe607a935ca7c73c3c78e82a31bbd340e681913921194f3e3b68b5aa77719bc830508d8a3244f2681c4211a06423413785ef00de0cc49e783bd277610044b389750ed625b29ebd39b12b94f3e020804508cd4f362bb873088db15dc28c816102b6119c2b1927508da38e29e4c35f07651bde7a586f711714e5633b867901014e3651b80a313a54dfe363805700a212a427f53778cce1922962c04325894b9e02b92e6a5fb0c7c97e5371845e4f3a16ec6bb05b94d5635883fd0ead4d3e1c481c907194d2e253837d1e8e13d2997c1991c0144d62899411226a0f3c4669402a657144c9aa53298cc64182992c6511171416e38e905aa63f1d2434e84b927194c3e38b8764a3c71c7c9f150a3a3c63ef49c94bd582de428a373c6ed0dc21b9c3778bd4a61b188430f867aa407142c1a9492b87e61ac41428827118a16dc0b787570dca0f323c9c6170e860a149eb464f8c2e1aac25187928877193c325843b263d0b7620a8c29047224ac16e51f982da4f128dac26b049609bc1b2514d84ee089a8a5c33705360f9a898d2b50165438e255908a8873485484584392421429e1b5836704ea42ea82dc6b920b542662df86af2035424e04680348a431d24290506b84223ee282fc6f10dd210644148e98a07b010c0208368813f027c56f500d8d8a1b5a7f3c3f50b7a429a7edc6c324253f1e24b84749a67185c6994f838e864f327b6c2b5242d3d9e5868f5b87ea27aa772c2a5149d3b6607782e926e138f620c841b158537fe15680e1055137ee12490dc986b054c0738c349a671ab46964a6d8d7a1afc5364a7182a207b4849839e94cb299420b8a709a5f0a2c9bf4d1d87ea279a63cc5b707ea3f9a5fcc71b0ec9223e33d86de91134c3c36e48858e7e1af42518899104a234489883c690ab1c6c7ea484382da166241ac5bf1db1202e17f8c7c900f1b247fe47f5814637da3efc7df10991f962bf87348f3f1b144b04795892a11da326c5b50c991dfe1ae87388c9b1acc0518c788c8316dc1be402f805600bc0c142e184da0804170824a8c7f1ee43f291b48c6f021406045dd857648622ebc499008a0144077844c8b870afc98844d1894a1acc05184d1090e4532223c4a909b9027e04f8b7b088e41345ae4447813e2dec41f8b0d088e44fc55b4573816e4cdc14e83e4888f027c5bd8f45013e2dec223904b16cd145e01480750251111e04f8b7b107e2c3422384ce88e308e45ba444796661c1c1cc831d13d620fc58683f70146111c103834b1016211432390a11f720a9c5a1828105fe3864543444796661acc4f580a307ee0a841b78723067a0ed43838399063a111c5b7871520c218dc328866308862dd48a6884320be42f42d38a870c061b249df8dfa888f1d044f5809f16f620fc586872306de185c3138705088e0ed4a158ab7063a412c5b385b12292293c1fb821108c60d2c32886531016201c5ba884523de144c5a8879f08e2378c5a18f512142174c59945018e823d4c2898ff0899f4524527446387ee2222223c09f16f620fc89f8b0c813f027c4f5439ba6761bf4859908a83030a5c84c409f8e061cf441f8b0d0e960dbc04f832b1dca060459986af0b7e0e6c5ba8447149e0ff43ab88c3108a191c2258b6f0c2e480c5a8943b08c62d0c7d28d2d16ba4ec4543446387fa175c7d28b5c8897028c3318fcb20c2110c1038fda888f1b0c3108b330d5e0cac3a5897912ea0ffc83a93570522403c0b6934b261a081c111821916de41ac5ae920316a2144c9a788750a164cbc9958651205a193443f83b7887612ea1cdc181013e20fc586836f0c720e6c52783ff26ae0a449a5820704463fbc5b78fc70ca64cbc543888310aa4c921cdc181166616fc3578ee50bea20fc586809f06561c0c4bc897512ee25cc38a83fd01461d5c46188c1118a142c42286472156221c3e3844b16861b1c1db8a87099e2dbc329932f041a4ddc22385d716ba1294268839b1836039c23181ac87371c541cd872d02a6053c0d844cf852e028c3a5861f2116128426984d10886121c31b8fcb040e087432882a71f724454074868b050e0a0c07b850d0c7e214c219877e8897060459985bf0e061abc1fe87571186211405184a309a2141428084d30886) (ReplayFast.packedGroup 6 0x5c5434395872a0a2411a86fd0c3e18943ac89250e661cd48a6944a924b08cc04f447183a6044a21ac167183d0e5631282890c3e08ac1ca81e319b50e5600b8395084a2a1a1cac13b0512101a177c6210c4a07e6138824e8277005ca3581f9027634ea0f1cab7288a2dba09dc13b03ae31ba09dc13b046a347c11986fd0c3e1884312837519e6093c7f7827106ca354c3998abc827708d468f82330c42189419e8395027633cc127825305de3fb47f7807b183a342c94881e31b6232520f1c0890ff904ee11a8d1f072e0cf430f862506ea31bc09d81e300f6055c114926c82770cf411a8d1f0c3e18843128623020249b492d82291aa601fc31e8d41027611da0f1c1c9037a074c64a8cb5183a036495189910f96078c094926483f307e41bf8289156e293c1fb89ea86ff2adc5bd83fb13d507e600b82350dfa187c312836506ce2a1c0fc914d05122deca32912683f308cc04f82350e65070691b8caa802f08cc3108625059a094c00b8431124a33da00bc233059a1a7c37e81f907ce32fc1f286210c4a094c11a861f16de25e44ba809f08e2323c4f5837f195603d40e08c130112005c9b193950e650dfea1f81850316061c6218d0717c614ec07982bf28a64d8c9ca8d0883f325e44ba8984802f18845ba871f0d7625cc4bb861f16de189411982cd04a6323c5e7823519e20a249ab946d16f62adc46188c1118e1c2418e81f9072e42ac407837f21e641e407e854d086a005aa36c61f16de1a7437d828926ae2dec4f58ab70d52406c2d585b70b522d7293ecd1f1962066c93e922718894f26913806525f53f9e38486a91fcd45ce03e807f07753b967728d7297a32f44660515d89ce38e27adc2790d3a1bec270853f01e64072248cf5b0922123c6c04f5ba2e6362a772cd870c7a34025e8ccab0c7a33424ebc48b092235aa4dbc6210c4a486a2f2c6210c4611dc2f28474935311d46b1498d930a4cea11ac23524a126160ba817920c5027e04f8b78924b11c454348e1961a3d6c5bd45498df60f0211ac9d70bea26dc39787230c4208cc312827d049e19444c282330d2a1a7437d861f0c42014c028805711c224bc4d289a909fe158c4c6899308ca2f446b98cfd184e35dc63b848d046a03742a49317124a235c3848772930b32fc4db867713ae1cbc31082330c4a09f4127869528da2614433861528de058480e90d12792492c0798cd319e63b945f149859a021a74022803f22ba261467d84c917c551b6a368a87046651c4310862504fa093c34a869f24dd51c64db89d70cee51c4397946f0c2951c665f89b70cee09f480e8313150d51b6119946ca8df1bec30f862328a20f02238c47115bd51b6a35823915bd51ae3108b74a8d31a54a33c3130db9275e4eb8b66980703d48d949d793ae26dc39786210466189413e824f0d2a1a7c93788e496432c3420a8ade93af2d9c4db89d70e5e239434a86dd136e0ec49fc80f5051225e48e84a3b84fa219c65f49d7936e1cbc31082330c4a09f412783b302ca2d9c4eb8a5914762a1a52cc23315bd28ee310847093af34143038caa936f188430f827d046619ec03e83ba913b227452c89b707ea28ea44ec89d16420ff44eb489d87e60fc451344e98fe60ab2119d2510d2a1b7444e86770ca2187c5b782330512293c356897512f2189443782271fc60fa4a338ab709d24e541d58c02a8cf1d6437e83a92256512e29b8368a69f03cc00c8ff4a53312748c64383870648d60cc81871875463613d930ca303187c312943aa0e346cc0f9815900f648d27b3cbed0996359a5f8c4e108b9227665f92510c3e08cc310827b0cf601f424e904b16ce40bc47242338df6187c310934f24a209f4119889d0cf6512c8bc849d0a81227611983e916f6187c5b786a912ea25e4928934f289e1a541d483ad272a2adc36e84e985fe0c5c1898a4f150e08441a9828117e108ce4ba8b7b12f2187c5b79251269e08cc94c83a9075a4e5455b8cbf062e2272119c6950dba08cc5bd869f20aa3d9a119c61f0c4249449a7827d0cf6125c5ba8d41231a13a41878a87288633cc119907108ca177c5a85071a4a24d3c13e86210c3e19ec24e8d491a8a125c4b989770d2a1a745a1918109fe4a2465a44e98c3e1884928934f04fa19ec24b80790d3a4d742748b4301a24c4a274cb7b0c422dd44bb89730c3e2dbc354870924a24d3c13e867b08fa12746a28d49092e35048c68603149e18948a68cd7041a01e49ae8f19161a0a142748cb509d63074174928889d31cf40ee80e702a6460430a90f509d216ac8389354a8cb25e434f86fd244e0f947b3544b8c3e188413e944aa8c7480422e545797d234fc2648d44a897126c33d544197ba32bc1518ca8a69f510434a934f231248d413886daa69f25d494b934f0dfa515c1b4810120c627ac08a8b7b0c3e2dbc38486a90c422dd4a20944b07d2513c34f9411027a10345868b51058a02bc04e8b330b7e1d5c46188c521561f1c45c81af168605bc2f48b5ca8bb09c4126545792ea4d3ca20944b2272102aa25c6fd0c3e0d945b7945716f551069a7944d2882512a1a0cca919620d0465a544b8dfa0d9425f9291156d51069a786fd28ba0afca258389084251021c1c3831879518624e930ca8831bf4a2e934f288240f4205545da8ba1032a2fc26d1ae9517637e8411207a44e2a2dc07900ee)) (q (ReplayFast.packedGroup 6 0x9e4166841326ba0ecc83a8e3c8e4f1a543b4465f99f61ffc27d8d0f04b2359c32ac0e9060d13ee13c815b021a33ec026889500720eec6b3839509f635ac0a7848d013a1e2a27dc723247e1cbc6b18d7124d618f412e865e872b039c06e8cbd0376308a086ccfb021a0e521c2c0e703c90436086814b037e32f2086c3851aaa0dbc3f180390c3e189404e86551ae2275c152810d03ea337c0218bab04ea089c1ae90751a7e13ec61180db01ae1c9a27dc0530c42188c94d8c9b07862c1c31e8d6309f6158423d46558caa0e146aa815b00a60dbc02687e30f1a337c0fa810d821a0754611478d84fa187c3128043010211f46b3878b01c603a4393cbed22ce343a04ec61f0c4a016c12b825904ba337c6878d71287e459c04e8bec8cab056c02980790caa095c12c8cdf21a2343a32ac0d500f2013430f86210f16275c6b892bb0e5e35ac2bcc48d1acd0e561b787b7072915be13c86210c4a093c1d2c38706de0e569458c74854b013412e878a847f01340258cfb070e31d204ec1151a7e06941ca88510f9a02747f1823f197a059407a83a5175642749468cdf054a0d1c48391d0874b03d40b28d670dfa187c31083a906d64aec6789181258a12741878d631ad6510c301850d09d64a2461143959ace09e443287cd0dfa08fc65e816501ea3fdc74192c5072a1c8c3978d631ad6180c2b7854b037e31d21cac6250c3e09d4113869524ce35c49258d67258a3fe211fc1dd24b207b2001cc4d06de2af467d86fd0c420e4c0018d090472337c1b48345138d072600181c906de0dd411f8c7483931c9c0e4423f837a06ec6aa8235184507261c9822f0dfa0724399943115b5072613d81c900fa01bc0338867261907261c986950d3a07241d2805100ae4a5c6b38c2309fe441c6b141c987260e540e48cdf03ea49a412d8497093a359c6b18d6b0c0608fc06e81c3184508fe026878d25e2306c3f48465047d0e9613d80f5261a1cd48e88c1f0eb10e5613d86210c4611f4986873502ce359c2408d6325b215e481741c981ea096c1c9822f009a187c312804304e6459c6848bed02be00dc0e4903708fa404c0409189124107260718d6680071f9c0e4872715e2000c65e80f502be0e52001c1c915e21c9c32a825b009a187c31283a5102a206c3eb823b000607d484a8cdf01be459c5f64af1828205440aa8cbd1ad6184481741c98caa1f9c020825b009a1a7434f861f0c4a0dd41b88c751aaa014c080906319aa074c0e4809b197a308c64d916702a23fb4951926921c10e566b383930dfa187c3128395067a33b407180dd17da308c8b3892506c919561c9822f0c3e1884393901318ea46241ba8d0b1ae21ccc578865515e9342e1c9847d231a1cd46b38481247e358a3f3c3931a121f9c1ba8c751a16404e23e89d71ae2463439a855b1ace3fe62408d629a170e4c68487e706ea31d41b88d551a1632f47f68c4d19be0d140a6925f04b6013484a881b0e4e0e9a7f6c0d91ac3074c6114d538ca635c24ebc47d13ae121468fc55b1ac5342e1c98d0919aa1f9a684c6fd287e0d9c8c347e7989a053412d8cdf03ea0d1411d87d7102a0e7a1cac25b230e337c0fa823b0fae20543f38cbd072a3424626814d073d34268c38cdf0fce32f41ca825b03ea08ec3eb8815097e31d40a3872707450e561a2839502be31323f3cd6701ce054466f81f524d2096c026823b0fae20543c0926b19ee0e921cac33d230e337c1a28c4d03ea12fc0948c7501ee0dd40a383950fce04b2393c72719ef1c8c8c6849d0e5235aa678c47d231a49aa676cd6704b601341d1881510361f5c11d800303ea425466f926b0902010c1398ff91ac533561ba837118ea06f46aa4cd3858240e252cc08b242d1c9e3938d70924b022c059485ba87e460469f82a1033e02921cac25b06ea08ea1bfc2fd157a0be211ac6210c4a0b3416d825319f508ce5aa82111485078e5b5876f16bd04ee34a869f06fd005e42d813b002e104c1198a87046a078a1bfc05100aa0bf211ac6950d3e18847f7918705e9078e1ca813b06fe296400b82330d3e187c3108625046a0dc44928cd719e6404c0f14925827624941ca840a846b0e5409d837f124a08d42058d1e924b216c54389751319216e52c801708261a7c37e8415161a25e44ba885a8277296400b8413046a1a7c37e903d02761054586897910b726141f3413b950e005c20982330d2a1a7c310813b1fde0bd418791808277005c20982330d2a1a7c09d830f19ee0bd209dc23302760bbc55e8cf0827708d437e836906ca0e5400b84130d2a1a7c17a82fd00a22f3c09d439594b2005c209823504661a5434f86fd0c3e18941448925161a105442d903d12f2027c543873305de453417a82fd06d203bc1ca485b8c4a0a2430f822b10b6005a492c6250512187c00b913f0456216e52c82350466027c0f187330ca23354676837105de334a1cac7330e6a058c9ca413b90b6103200bc23315be08cc04f8017150e24941ca813b12f20c3ca3482350e661cd4a1f86fd23a2058c1b48410957b1884312826d049d26364c68055157907060e08cb0957b1a5434f8425217e2632492c233124a1a5434f8abd19ee0bda55ec925046634240ec8abc9a131944678498d8dfa263267bc2ef19e31a5436c4bcf808218943118093020600d255ec6950d3e0bd41778d60924b) (ReplayFast.packedGroup 6 0x94a098c6210c4a093ca1c8d74821b004c001809d1a4a05343108625021a2fb40cc81a7197a35bc07a81c919f609b4127860f20e1043604e8d25029a18843128131039233ec136810d049d04c60098003197a48e40cd85c31a7d031e02680490609004e04e8d25022a09941308d0f1a12337a001cd67013a34940a6800318ea03e40098bed020e046c3d880090fba03a40638d0f19f6513455e4107813a349430f8625067a0d141a18cdf1a7e0b041154013800631d407c804b1ace0274692814d022a00e430f862501c6002408d833d068a337c684925b0456343c93582a11d85002607c804b1ace0274692814d0072188431187ab0f621eb484a847d24d612046b184770a8e04c41b7837505de33ea001cd67013a34940a6811500721bf43108053046a08f440d87b1072a002461180490f161f6c0838cdf06d20d14943811b193603dc0098213042e071c5f682a31a1e271c00183a319ee354a0e3c6250c4600fc84941079ace0e5401c8235013a34940a68009184601243c5893b047a1ec402981150d2a187c312862300863424083833d023603dc00680fb006a326c0468bed014a0a848a686da820f027408a8d091a1e0124692814d0072187c3129033045633ec15092408013359c1ca823d0f6208d4029809d1a4a053401c861f0c4a071c687800919be010c94d8c9b01f6046c19e83432066496c1158d3f19f635c415082c1054a2fb449d8106801308f43d881c71a1e359c1ca823500a60274692814d00720d14943811b19360024009929b0f1600fc3ed8bed0546084a0e3c09d1a4a04546848cdf250e071c64d423d9ace1f7411e80e901ba031c6878305984633ec11fc26d05d235d211ec0391ace08d404e8d25029a42540268cfb00120274692861f047a40cc66f834511cd08f608a86fd0c420cf41b491c706de3fba11ac47d091a120468f8d6a821b06fca264107810e038405240c5809a08fc4db8cfa818718943118051011600d40ea8112813b02743ed811500721bec37e86250c46359c0e980c519f6013406380c31a1e09640868cbd029608d46aa823d05a2308c0288305020e00fc04584710069041e182810d018a33ec0618d0f04b201340e9803917da041c42f43058186343c0628cfb0072013404e87db018e09640868cbd0296359c0e982351aaa08f416881cd184508f60e98fb0846b0964026878f10020b3c32a410d821a030c68780c519f607146aa82cf0d2a1a7c17a81650d3a07cc3078d6f09ba26e40dec191034e326c8cb8bec821b030c68780c519f602743ed80c7127603c40768bed1846041c04280a5031a06e464d41078c3e189415082a3230a337a061c09d0fb6031467d80c703a624ec01c8107184604345f68085018632f40b28235047a4bac0528f67054235bc8c093f919be0b3412b902f037a184c31b8c751ad64c5c3d1423d831a06dc64d4235818632f407a8165020e308c0868bed010a02743ed80c519f6031c49d86950d3e0bf49fc82a1014a069c0f9860f1add030e0838c23021a2fb4042809d0fb6031467d80c7009a074c6b3893b0072052c42d819919be4bac12b878f0f9e1e8c061850303c904360838c2304f202743ed80c519f6031c02681d300721a5434f861f0c4a459c0798cdf04ae043415f85c30632326c16682fd011208d465e814b0f1e1e8c060423582ca07cc8ac84250ba21032086c6250c3e459c66f810704f2031467d809d0fb643fc08a86950d3e1bf469f836b068e4a0c1509217011a326c07d818f0236052c0a18cbd18ea4fe445082fc820f02743ed80c519f6031c87f8051046a337c0868cbd0296041c01f808b20c603dc4928d3f068e066c08d41078072031467d809d0fb6031c11a8cdf04ae074c026810d197a052c3c787cf17da0664083423580a209e404e893b0c3e18940218bab044e459c1ae833d05422fb469f81a5233649e40a18c9b253631d2086c279013a1f6c0628cfb018e074c66f8257021a45846aa8039036a06ec64d8c7501f6050c1bc91ce821b33ec66f825703ea059413c82a104260cf494483b2818f359c30f862501d203740718d0f18462fb4492916714b234fc66f82a1250503160e98d6704de35d406280e901ba343c1748c22818b03144db838718ea050c1378d75059a08fc01c878f212a20043dd856f0caa343a062c26f1aea0b3430f8625018a1ef43dd88050f4a043468782e9184618dc0638bed09ce13ac8b38d6319be3f1c1318d70821b09bc6ba82cd0c3e189412f8cdf044e0a84182409d8f6e0274062c3a5136d027608a803919f6013408680c518ea050c04e81d30f16359c0718bed0dfa187c31280e901ba039c6878c23197a09e48b3892502ca3fda0e9c47d0c3e188432f8d66818b08d46aa80c517da1c9c6b040c58f4208d46aa84fb060e343c0e9847d00e603140ad810d1d06014c67d804d0fc600e430f862522ce337c0fa8257047a4e546b8863d1ac612546b58d67029e0e543c547278f4213ec06b863683a7031413c815b00a602040de81d3007e32f46118bed1fda18da062c6210c4601e407780f31846359c5f680c509ce13ac4d44307846a355418380e50e4d0c1e67d825909f61ffc1834727837a32f227dc2351aaa33ec27d8d0f05a2358232fc48d24d635ac39792ba846b056c0868cfb0826197c11a82cf1846343c0778727002e))) (q (q (ReplayFast.packedGroup 6 0x5cc5f68f670f3105ce000869d09ba4b1a086c7cb03cd03162a5898a80270434000c0090002183c65e40018006313429b8d6b0af2000c62680c5193614dc0098003189a056461180d91ad61a540e58c7500020e5436b4001800631340ac8c23037a218c0b987ad000204ba0decd6b001217d42b5417380921884312886310d226443d69095026604bc12a836f001a093c060823119f5031600980090bea000c626860d1ace35ac24680e702e60c1c69280c502c2490c66f926908da31d408084bf06be15ac69f8547031204fc87a8387037911b60b980090bea15c42b58725072a35c2183cd6b1ace123400485f50e5215c20b9c0090bea43f2009c00300263132063c6fb00a6015c2b1408980a2443a004c6210c46031c2c6800908e2167c64d8307197a11b42f481c3037e11ec6118c751ac6022407e81730f861e949598d6688db179c0634307818e179c0018c4d08da31d425f856f060e04040ab912b027d11b62b78d6b018e00242f3846d0bca358c2a5856d141511b623e856f1ad6031c238859f193618843118d670c0a11b42f4847b093d15be23880030a6e3132238cd6f08e232f43008003189a031c37d869d0b52002402086250c4623e47ec44fb800631340d181a11a7e2fb495b92271a4a014c02a929718ea33ec1ba89208013000c6268009197a057c04e80c709f6167c64d8003189a002465e830717da064c69f853702be40bc34f91eb0b921cd492182c5082113ee0048cbd08e3031c34e86fb25e500260638003189a1a7437d80091ade16a426e81a1020648945f640099ace031c0018c4d0b3e326c0c48d3f249200241838003189a159424687350e620d7c23684bf18e911b60a980fd072a15ac608924e872b188431185470a964b646b14343a2a22e92183c46d197a0c1c9248b62860f11b465e8343002e031c0018c4d0d2a179c27d810d0b3e326c2e486d7060e0e54238456d8c0a359a27dc0410d3a1bec0b1858b00d614dc5db85a888e3062469f446d800631340af8695071340bc36e43438bd6031a115c5f113fd085e2138406837b095c67d410d8df614f2063c003189a031c6b582350455031e6b3848d0aca085c086875f037a000c62686950c4218943b486dd0c06031c4538b6319f61cd492181c519be49a465e825702a6039c030885910f6143c3b984bd0e9a460c2ea8d6e845706f40018c4d0d3a14dc1a18d6e842f043434a82170dae1a543b487230df6187c310822b1ad61ca469292bb04fa125c6b1916b18ea158c94e422b80060e2462642178e4604340018c4d045635c410b8d6b0713058c24e85ef0b1508ae3b881bd000631343928d6b046a14dc6b781d38b6227a2086c10d002e074c1c48d6f045611b4183422b871235bc0e9810d045611b67f183958e46000c626861f0c4214dc6b587291a4a4aec1af922284570e246b78003189a14dc6b58d670c06000c62683891ade14dc6b585d51ace123434e84df097a074c0868723037a187c31083951a4a4aec0358497244e358c64d816f0456308c06e83a5a5663ed4287422b800631349138041011608ac1d1c10120c50e560018c4d071235bc29b8d6b0e5204321c4c1bd0d3a16ac3ac834389ba0a92183c76f0ed628720e9c10d037a187c3108d7103a635bc1a18307143216bc50f865314450c1e30f86210b6216dc5e08653177d0a968c1830705490d0e0e9875885df187c3109260847b17fc0d089f083a7000c62685371ae204343928d6a821b000c626869505de04341a185d50a6e35ac0e986d9047a2d8c3038cbd02be40ba0e9c003189a14dc6b581d3042e2d8a0e9c003189a14dc6b58fe30a8e187c31086790cee330c236835f1fa212fc07b8c7503a615b21a1c10d05de000c62686950d3a1bec2f692511f8e0d0c5b186790cee1b7490685370ac61cd4029901c868704342f682ef1f8e000c62686fb24b206fc29b8562821b0bbc0018c4d0d2a1a7434f86fd0c42188c2f9810d187e21fc9d2937f25b2489c27f8c9b124a070c0ec8d3f07ca49646aa83c3160504360018c4d0c3e18942ea82891fc614dc6b5810d042e2d8c50b89b1047a1cd48a6835f19be08444e2410d9ad63f8c14482170d2a4efc5f68d6b00063134310862316c60434321873508ee0d7c6b184bf0a9631d2177c1bd1ade1d64182918305de0c1e2d885b517190c1634e84dc85df28742fe8d66854b460c50e85ad13f10a8e0e58d5a847b1cc411ac5370eb108ae6b185650df61a7c37e8c750ac6152c58981d907cd06f60de8d6f000631345a985371ad6085e3018d66837b06cc0de8a110b561a745dc85bf09ba2e12109ca130b7227ba0e4c5bb0b7a2e1a0dec5ab03661a740de85bb0b7a13745c341bd8b5606cc34e8a130b7213744f741b38b561d620acc051179d043652980a31705041e0af809d81e207ca009c153001314dc6b540038026000c0ac923903662fb465e810d1a1e039404e8d25020e05340e58c7501f2002408f415982b206cc5f680f10026000c34e860f1ade13740de4159821a343c0e28d5503662fb407886950d3e188431281f320e201ec0ac824f18ea33ec17a8379220106ce0098003031a066464d8cbd036e02740098003021a063464d8199197a06cc67d8d0f1a4a1a5434f86fd1aaa0bd41c482cf06e2297a0d9c6950d3e1bf43108625036e06d40d982f90716) (ReplayFast.packedGroup 6 0x187c311849b037a11746b680a50a6a161427080eb23a1029630f86230936117425e81bd0e4635b466280510d2a33244728735091a1b740778f5b23a2136c0a08bdd0ae2038c86b40098002011400481b5014a0004004860f023d06ee30f86230936514208fc1b50c42047c2fa881f038617840df8c2f1856302471c8c05091a309c07e8394823f047c30f862324a2126c22e81bb03e506d629a8539029e011434e84e1036a30046198191037230220ddc69d241506d6312862300a2022c01a86fb0dfa06ec0da811280130024000413b8c062d8a004c579008a0024052c0a524a206f439a8165147601940f940098d2a002424d86d68013187c311845d0b9a047c18340058002001400481c70002029409d853b02be0c1e34e861f0c46117427080f10d2a23c4a12413b8176011437d86fd0dea06fc0dc85e5060e04ec0338d648bcb1bec37e86f500ca03c46b2413b8d3e1bf431084e71c7206e40e283e70af21bec0df85630176011437a83071aca01ac03488fd11da04ec40888f711c623ac23284151aad0c1e2bc83068b67361c2758d7e8af3184429a869d0c3e188c24c845d235a13822b7d29111d115b604287fc88e307143b441c78c42139c71c8cc109d63312004c0050002071c0048cc10c3e188c249845d097a188467a80570df6331491f85611992318c246847109b6480466692270bee08c46444471897a1a745ee84e125d614ec3cd941d18790026000862100121a7434a80bb09fe187c00092510936011431088f508e219ec51d8ccb000223d434a906909f703d436e447181761a5434f827b04e2344467e82f705a226ea1e2c143286d0e963f487a6838f001422f80bb0d3a1a5427f89da829f1bec30f862328361172086c9ed017216cc1448a06800b000434e86fb000a0434644814f198a03741e28ccd0b52064461e8539199217dc24681c7097a08c41d28cc088db2644959423181ba188471c84e70461071e66280bb0d2a1a7430f862308ba01e424980b909fe330414481c6878b14d429d830782e649420a7cc8917ba0e0c0ca853b199904360028001021a053c29d80010176053c1e283070d3a1a5427f80450df61bf437a861f0c46183c0df8d6500d611740e28d7d08d90c1e1e285350df60c1a1e2c0450df61bf4310805719ea356c29d85610225053e052814e872b152c80a41c789d6071a0a7c69d0c3e188c5f8411f808a1bec30f862300fa01ec033807502ce0e5422e410d800218840868009801238e2086c001000a053c08f8d73193a043406e84bd09b635ec0c88c4f0a7235dc24685f70463141c3bb884e823f001434e80010d2a02ec27f814f01e2187c311811f0a6a14ec30784db02e6117405c82890baa17ac00b823117461dac3c28ba084631db43b787311751047e34e8695017613fc0a786fb0c3e188c2d482310a721264308845d037e047c0e280dd08e2151c27d8759078a2e542db8ba289f7328c62d8c8322ee3f2445542318df61a742d48695017613fc0a78231097a047c06e8481037e158c27d85f50a0e214c42787b913224acc9588ca118c2003495644fb838a11c634a846d8ed217ca1cad40d07290f162de85b117390e5637d84570a7e057c961812884631bec34e85a901e2187c311845d017202d429f807d00fe126c144802902524d5c0e38ca30df608c4183c1bf0ac5071e0e38b810b6e2df2118cd89046205bc587854b037e320a118cd8d0c3e18843128b971732194c31e8b9b1a0e4e2c12741c78b6a16fc5ce414f81e2187c311814f193e047c22e80b90936071c6a2818f032e314c29d8d84838f1a5469c411f993e03c426d8d85032e06446a28c530a72057ca278d870936047c39a81bc829f18842738e3901ba13ac64e810d09b635ec0cb81911a82313c29c8d770bee115c0a78723037a1c946bf41bd8d2a463436e414f9aee12340af84bd01e2513c6bf811f1a4e055486c411f84fa4b0c95c410d81e21a5430f862308ba02e403e849b0932043429d8d7b032e34e46a0410d81e21bec29f80f98c1e07ca009c0530212071a002c1b900260124000869d0c3e188c61e8cc501ba001424c8535247e072c22e8ccd2022330463184bd09c24d0c0d484eb028603e465a80b3195e043442985fd0a0d043601c861f0c4a1ebc3c7811f04aa097c19e82291951001605d80010d2a1a74310800509fe00262f68cf4800b3314664848d002630f40a7800901ba000437d861f0c4238e466084eb021a071c084856318c6152c5c78b9102e633445e886530cae2e4c002873706de26da0b9c6fb0c3e188c24d9462821b331431080011c7233042758013187a187c3118bdd034a069c66680a524ea11742e688e524a22e7c5d186510d521c241e28756814b126c92840138176000402286950d3a187c3118539020614ec0dc8cc9199a33140049063244e4d0c5ee845d0356132c24d8493196a334427f8cc1256e13ac65887370e562dfa004ccc5199202ec34a869d00a6015c0638c6309fe44146604003a3260292000c003189a043464d8103002600046b780090d3a184465e84dd09f648940de410d82e6308c00980011ade00242fa8611247e32f46b38d6303164acc4c8810c837b2fb40b98c23002600046b7923f1ace3d9c6b184eb232905ce00980011ade00242fa8003189a01445e78c9b03aa31d43088cbd028a)) (q (ReplayFast.packedGroup 6 0x314a0ddc001018a49440dd800503ba099e47289e0847b187c312826722ce22420e3c18725a505ce0c2812381f64a02086c75908190316086800503ba1a7427080c5024636245fb84cb0c2a08f2091c005018a039c000861f0c46043434e84e108ba124c24d847d00fa053c6248153024615ac43490530f9e05cc1c281c70342062c0d18bef17b22fa40278db106c61e820e3cbfb1af600dc0c3819f009e328c6a79095256e09a469a4173800a039c000861f0c461a74270845d093601ac02290fb03d9048e0028153018a000430f8623021a1a74270845d0926126c23e807f00fa01ac0a78c49008a188409190fb1b1a35fc3bb89f508ca472a091c69d09c2048c134826302e6071c39b8d350342132c17789f6838f1884312924311223384127854b070e319a0b9cbe124862f9a091c69d09c2151c0918c490c3e18940b980370cbe490c1148be7067a1cac4354123809e491c6bd8bef024612fc080813f03424e2c47f417382a6039c624909510d24b8a091cd7b17de068426582ee818b000430f8623021a1a74270845d0926126c23e806b029e001462480451b0a36045f98d871ae6054c01b81a101be013c06281730f22152c09182a318f505ce13482631a56490c67241238a96075463d40c5820604040628c9e821b001400080450df6043406a80e701ca195468980510116418c0b9853f00a20114045906302461f5a0b9c17304f6048c834410d8df6043429f411f823e328c0c28c5a823f062c0ce8c3a821b047c00286950d3a04340ac8013244e015c063925d09fe12f40e38343186e0c1c2d989868687015c0098799092231241a1857110b221b42878d811ae631ec32bc54b0ad515c6023861f0ae2194c32c88dd00c115c6023861f0c42268c46f865b00c10d0e02b80130f321244624834310b221b42b88d81185e35dc275850686871a5402a80470922312436d80130f32187c31291670b8622443db8061034600ec66b41c7818e015c02a861f0c4223f447d88f722de3b941838653117904361a18001023e1f9c0e3800506be04342d4c7e3031606246a7410d838e490c37d869d0b52000408f8491000a312402286950db609e407987a70cae054c3cc8d811b12014c1d1901d281a022c2498c2f09fe35dc275810d13f9195e34a80010db603cc13c9243000a195c3dc88910ee60144963845720391dce607877318251ee613c86210c4a08fc127836f070e4aac60247a7994e328464681530076098c3b98c8f047e302402490f48ee700ec02690f48747014c1d141c7823e001462487e90f4e00143b984910d2a1bf430f86250db6459c1b280b3057e022c97f84bd038e1ee43e147a78fd2047c0008005008a1a5437e861f0c4a1b6c8b3836501660afc01092ff21f612f43d381c70316361445e8d888fd3047c1a180010fcf1f5c09447e39946068c64a47d78052011434a869f0c3e189436d87d70166459c90b845725411f5e01480230d2a1b6c90b80f3062a02021a1c001023e12440028c49008a1bec30f86250c4601f403d806700ea050422e940d0a7e048c25e84bf1fa22ba4114803501160d0c3dc8ca70f87195c61b47b9892200140e38657185630bc60c872b1179071e6508c9f038e22f21a1c00503ba00040228a8d0f4e1edc0c58ca1191a0d0c63047b79b1233ac1a18c828f4f071c0c58c5e823f000424d8173023e01ec0b08ccb2619047e30f86230002126c22e84bd02e6001462486210f4e054c08f80571c7233d491384e70a8e1e946c28c9f0316262c2b08c7a8f4b123428390d50ad5047e00287a702a6187c31180010936117425e81731892047c6b98d7b091a1ebc034825504e209dc9138cfd19c23274026803b031643d208fc7a70c3e188c000849b08ba12f40b980051892077437d811f0f4a1ebc64f8013244e158c63d854b0c2a263a3d2c483009e054c034825504ee09ec9138c91191a00ec954411f8f4e120c027800502a6187c31180010936117425e817318921e940c581891b0a353c08f8ceb00761ebc12a8bc28f5f4c3439188bc8f4b05b4241804f000a054c30f86230002126c22e84bd008a18943d787b7261a1c8c3d2805302024c2c83447b784aa09dc3dc8ce48f5f120c00281530c3e188c000849b08ba12f4612850e8f4f187c3118001093611740b98005189207743d3922719421edc3d78d768f7300ec87a47b7800a36240c580010c4233d42a3898b0ac231fa3d7c00102e600140ee8c490936187c311845d0f4e489c6508d81097a1a74240850f109e215c4c88805256630bc075903920d24be41508255061234523d3cd8100a2015c9bf8c2f1aee13ac30a89888f4b22f464f8d73018b031463d47a18cbe2ffc5fb8bfb17c2054c2fd82630f211e660a9814518fd1e36027804d19f91dde6c384cb17fd1dce0a9872782a234c232fc03b006e2f8232bc049000a0004310865703ca0b343e587d1132245dc2738e390cbe425401d8ce52566338232fc2551aea224232bccdd25451956073928e8bcb30046278c530af313ac8e54395807200ec62043079b164a7c6bf41c79942329c3958c92836b03f480a40a580ce07ca004ccb9195208fc65580f7187a1bec34f86fd18c6044c1c883790b86470465a836b07be1eac3ec83472506046c1f88a9a800b00140008009014a302a08fc36324b5029692880510d3a) (q (ReplayFast.packedGroup 6 0x7066d38e69030e3962001c08501ae000c31b41bb86a60fac4af417380aa014c37f8390829f015402886a50d320bf2090c6712785047e97584eb153d0476249941e823705d419c933a80f701dc03d92451fe903ee7319125049503de3a2874b08150316297870080b30cd40894013856a413a004c01300b200140048c6301aa46cc0f98cad00fa01ec39a930c8027002400980d50002187c3128c8718f603740748c0518d6022c11f916718d208546334059800a002463180130002110c34e8c7b01ba3014963860f09b9002602c80090187000422186fb0a85002602c800901aa000422186fb0a82059c30981f281132ad43b58ab280b3002400980590d3a000422180d5011200a405a84dd02be17340f9408982be035400084430d3a1bf430f8625011204a4061916706ca0afc97f900103e50166004815f0026035400084430df6016404480c304f246cc062860f0a79031600084430d3a14dc2be84dd003202d2061d277182e037468940598012004c06a800108861a7401480b509ba183c8d940098026001406a800108861a7437d869f0dfa187c31280c50012322407e8cc501ba03a46058caf00a2022c11f8089258e40e48b389251956044c26e82a1195232d41f280c30a6e332402c8279203a085466881d9092e32e41c88cc10ac60f0c1bc854b1589016665a944d0682070454d83f5137d00260028cc50026001402c861f0c4a0022062c013000a016430f8625018a3314004c0dd01d2302c657808902b2459c0e68008818b001464480130d3e1bf466280dd01d2302c657823f207224946558289196a0f940ec8cb907220de41e18aca81870014654823f19560cf48b487d90186076465c4089807e189431180888027004c06b80e3000a33140e18c2a80272fcc06e8bd3000a070c5ee4005a4c600140738655124a014411f8d451a02004c07b81d5018903de312861f22ce33949138c5325060a8498840c581ce31ec0028655047e34044928d450d3e1bf464f83e5031207646ac839106f20f0c4e5401381ce1894002861f22ce339432a823f1a02014401f808b20c603dc492805901aa1a7c37e87d90fba1ec40098c7b2382030c1b78d5905d6073406985f107ca45fa009cd45007e004c1d1926518a60d1c08d40c380b20de48e0405d8e360c9489a405ba6f604b2000c001197d001607380e51a25000600080c50a6a14e40a7869d09c2000406285350a72001402e805b18b617fc629405b80ba04842e18001018a14d4002805b018617fc6198ca3237648fc3d5846d28a9030e002800100ba0c1c062405b800a052c02e81210b8603cc000811f018a14d424c8539008a1bec37e8051011608fc83180f7022605742ad80810f1a515412a827b00b64a0424084851b0d016e002814b023e00040628051008a022c83180f7023a1ecc40e85d70c4a187c8b380e700b633941a28d2a80bb04842e18001018a14e400280450df61bf402e80c30ca9017609085c30002047c06285350a72053c25e800501f6314c61d8173180206ec3d4899110b21f2c0f2805d0a0e08c42758c4e8377000406285390c424acc8bb915d189d05ce312861f22ce0004062853901f6310462981210b860e5408f8499000a011437d86fd00a2022c11f85d720c6310c6228113009a095c0a8855b189e12048e140fb8002047c002804501f60144045906301ee40aa07dc1210b8603cc312861f22ce000408f80c50932001402281bb089a0f140b980fb18c2189430f91670002031429c80f3008a126422681210b86495c64f86fd06d21a5434e862102ba156c04084ff04f609b46478c9d194e13ac55c40fb81f640aa0b9c005029600040628499183230246158c0f180a09842ad8c27009e12040b941bb800a052c029805706860e1400080c50a6a14e40a784bd000a31dc60284810af1048607986250c3e459c000811f018a126429c8005008a1a5434e86fd06d606ec09085d7089a1954029805709fe079c1a183c518ee30146338c6f09d60d1c48c43c5800a0e160a592c923410d0e00286550002031429a8d85254e31ea0f3c69d0d2a015c27f8055008e014c00286550296000406285390dfa0dac29a862128aa079c6728d4518f60d1c8ab891b08ca24620f3c001018a14d400285ff090233ac6418d0704ae0f12090c0050376052c00080c50a72189430f9167072a047c29a929102421ec43d9881d03ce016c1a185ff19d634d4130923f1af6013c24090948687001400080c503ce0c1e29a86011b090a8e242909480b7001402d80e70caa34ac11f839f1a020dc40ec8d5883cf000406281bb023e00140a586250c3e459c29c9291024243fc3e681e68377000406285390c4a187c8b3839501e6047c29a8499000a011462d8c530bfe039c0dd805302ba156c2268081189e311412a804f0902054487a41bb800a0004062853918a6039c29a8c5b0bfe189430f91671882047c61c81bb289a4a446228abd04c2310c1ba8a70837700140a28001018a14e4629853518b617fc079811f029e12f424c80450bae113402b8c4f0902179208fc001018a14d429c8005245e047c2e181bb18b6068c62341bb8002031429a8005033a066c6a7411f8002031429a8539023e0012062c0050002187c31180c524a2126c22e853b097a136c65f827b03760a8c3d78c5703322fda151cbf30332) (ReplayFast.packedGroup 6 0x79c1e586eb280520f63a286c30d4d19663d78700874b3d4c0b7883c847719641d2823a90d712a490680ef19ea13fa434c741286900e601b803b007a00e473c8d9f09b639da341c6830b21219e337910290cb4eec33782bb0dbd218e18b86de83df07bc0f880808ee719bc43f47518e163e921bbc51308ca1c5c39e93930ee63f54467875110ba43cc1bb85528f4b106c3d2485f8c8e0a9a395c14706e61cac967900287470a940e48bb88037006c1d1485b8036263242cc01b1309215e00d8a3a90a7006c9ca484f80364c7a425c01b25cd0e6e00d839a906f006ca06480580364452400c01b1fb1149e00d85268fff006c89c47fd80363f0a3f9c01b236d1fa600d9308889b006c22647e780364c023f1c01b21f51f7e00d8bb68fbb006c83947d980364142366c01b0d99148e00d85228faf006c46d47cd803635923e1c01b1ab510fe00d843e8757006c1d544ed803613b23dcc01b21cd1ede00d90b28f67006c7d544b1803612c23d8c01b20cd1ebe00d90808f57006c8034035803600d2040c01b01011ea600d91d68f4f1afc33447a584721dca3d0ca650836106456447918e123ab23bbc01b0df20ce419b829122291dce82d906527251cae0a3812c8d9705242a584eb0f491a4e2468c348ce305bc63c45078a0e09aa0f9c73d03e501ce18f80728cd31c643ef465f8e8234ba231c70d08c5196e1fa942c8c5f1b1c31741818e9606020ddc285037507262d881c888771a6421d44d18d7e417a25ac5b509a1107e20a91e286671b44199438586560e12067c4b5019d092620f82488cb30364951465581e246ca31bc62321c515c628c85708c6b05840b1873883d31d040f4462f89524e422f2c73d2701177638391ee814f1c1c89b4041807a4af2008c01b093a09ec873400b86c61772003c4c900161e6c0538007002201022ebc2bd2621071e26481c688db11b41fe83fb14610cce199842d052a090c5dd82fc8b8b028c3268609035905fe00d817f1af116ce81080c48afb14642bb853e8af3377c7a084c91e7915c602b80530aee158a2b5cf531e8e3d2a2adc87f187e09ec36384a926ce13740798443000241dc84583188a0f1b247f78667046e25846f144f989fa13e435344e981ca0b3c9fb82cf04b218fa262c00117d613246ac44c38652447a260c2a525a22842236d15f138110ae09e8562884711948be434f871e44b41c542ad81a21b4c2128ff2838f037c0e342a9885637ea091c3eb050a0c7c108870d0d5a230c46088bb0a16191c4048fd70c5e0aa46ff82ad288e0d3c1e6848b04ca06340a6812286770c741cc833a870b0ffc1b24299865e0daa067c299019e026a037c01b0102113413d873280c71b0c33486d6808300f426484872031006e02089750bc6018c4b3806f003501ce38583ef27cd01c635284de80df1dc44aa401b803625b2031c01b00c500fe01f86030c0e39b201fce950c1239ba00dcfe3007e006c202884b070a007e36286dc803b06640c28dbe80370e149bc8385007e007400f807300361b2c90985f10bde11ca00dc06f00e2006c1f48385273601cc33d86c50db20bfc01f890d12c624c448f82dd85160b72037c07100de006c1de8385007e007423691430662108c36591f688db100c00d939b08da259c4ae896311de245448f89090e0e194c18e839908c511b601f840310960e1436586dc803711b400d449186620e42236c385078b109c40c401b870a4de400d433b8e1a448200dc07100de0ecc39a801d00360cec3a287590a56101c1448700870b01044ba43358472416a0b8c6c50db1011607381ea808305c44b680411e8a24fa020d39b12ba0e1448486ad007e243414086170d7e1cfc0208045209625543b789670eb216ac19a8467129a251c252905911450e161c28955273625747a2893f0d56185c01f890d0d7e1cfc7f191490eb20fa449885c511de0a2c465894c870b431c48a803f121a1dbc4b38fe322920fa462a893112c6106445790ad11aa22ca1a3c41906830a2c67141f387f21abc30b8211068218bc1a390f71186191c0f98898868f130426684e90d250d061fc86af1106222c41b87890fe6230415684c521ed07ce26182ac839b1b0c9bb41718e9a1dac031896680db0c741a140438cce0734399403f868201141a3804108ce010c1e28335273625747a2846d00de01b448f8947127e25544a68f5310f22fd4856890903e623bc01f92e5042224c489f891480870d1c022804108ce11b41a0806f008601c424881710afe0f041c285cd0dfe1cd47fb83e912da251c49f894d0c663e94384895c89271c247d2446d868e0d04022846d12da1db424985070afe18cc4cc450789260d1c398866f12b9124e236896d068e0114020846712461c242498171070a17344a688ef128e24fc48a83fb1f49124e1a0846d092318d44b6446d868e0f1419a8f45008a0104233892300de01b49eb891517ea24240f9821112aa00fe01f8043128e24fc4a688ef0a26028c32686091b990f162e78170872b199c39843478682259c3b5834712d90e1602080450a3617042a14347a0960d1a124c29704924c721a3c96706821dbc4aa43358a36010402283348687185c8644341a60a25d219ac5c90a850c1e7378ddd031a3b3a175c6af1f6d08c637f8542842b1bfc2a041e7a442164a0f2ce7127123b420e6c3511fc5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24fc3b24475893610dc08e866508e90c06889830092ab036c719438792aa3fbc1b5415b82b60e1c09f49c7809238924e2c0db01c2363a151c04f054526ee084813e93630b3c1698e1a8e5703f439549af88de2a1a4c6c15d0b1520ce1b992ee902f1d2435087450baa14d486648159bba064c767435b86b61c023edc7db1ede097c7a847db84c209947a647d382a25122345c26d0495163e13083731066205440b87ad0fb64a140964471a1d600d222ac1c1033e163a1abc45500690c860c781931b3907063e981c0801f0b440074085810e021471440438d8a11c2003c487000d000e8638329139a000c4cc80430bc62712021c7591fc60d441904003a09a000c1ab89990e862634196832f06520c6c7f1804327760fa41a887330ca2273447889ab13be27944f182850d5a0f1c41290ab272e169c4ed89b90be21b1c25880d119ce27aa115c9dd1ea6277a001c3291332271c4dd898d00063f8c1f4831b1e8a41344d7868b045526be2f889ae8d170a141e3882720de277c4ec8f531395000e3ac85ab1fc60fa44cc898d06363d14826800313a2277a001c87510f242b41e394210d0a1a2c14289b1000626b24e8c37d139717bc4ee49c793320ca43af89cd138b20fc4f349bf93b216b44ef435786ae3f8a4ddc9d1107e28924dbc451006926364c689998656274a4c6c329133226324d4c7b109bd26664e68415260a26e24c6c98d082e27aa4c6c3291399262e2208034930f144c7ee837c930b216c0c049758c424792296c7b1201d07fe0ff852c92db07f411241b5891a06d24b4c69d0d2a13fa049c093012e0be2318c631260e477a4b3c59f03b5258e0b783cd216221324afce5b1d9606646e2495d9e6e3a4c0c28efc92ab080c127494d82de079a4a3cf39099a376a49fc71b0e2e1c64573493183b603442f949259dfe182476749239c2618246ee491f831a061c735491b882e0f2248cc0ef0101245648a8f250c063c8a48ac6090c0e3dfa46dc5770a3212fc7d985630bda3f1a138c05504e202021e4c16f07da4ce41e447fb8a2619320d2c7fb1bae3ca40d28e6a8ff7236c0cd87fa921b106c4dc49098e421402483c03d007600dc6f248ff91fe2c6c5778415152523fe47f8a6f08362b1a47fc419082e298a477cfe9040923b60b7921e91d3119452840c182de0302473c8e70c0e18247cc48e79e6a180c799401980324b0c0c148e38d7a1d949c988910e362b9a46fcfaf0ec92376467889091b74cbc74348d9a2ea378c46c48d5896e12e401a48cb865a089a459c3a90e650f2e14584190795213e25b884e914f1c04450c53d08860002445c0750765220e19c817507c1204e35d93ae8ff739ac0cf8da88fe3092c13782710e651fb63a093448ec3378c9038fee864f0c9c3bd46eb863e0d0a366c651045e22d235ac28f26051a1e13c82750595016e02d8365065a092a32bc1490906195a260c5ab054a2e1425e84c10b7e0e8a2abc3e523921bf419c88048aa716c498c40038c7621147e9800319b114a61a98a5a8a0f1a2434393d288df38f452f841714d50306820824480b70ca41b2400f84b218fc3d180c1001a003c02d446b86f2154a22ec41922a50dee25285b50b2109263328732848b1db43f886b50812199c2ab837b0a522a1462882450dbe2c2c81687f10d6a102433381cd0a5209244698add0e364fec5a0855b0a0e11bc2358b31277611742d68b6d1f2a3d643148f9e8aaf0dec29488d30d7e1d9438d871915ba2c2c6818b4e8a8b155c2f9437b8d9a14a4469837b0eca1c6c56e437b8dd61d8435a8409045e199c366852910262b74192854506f51bae366852911a622444138af70e361d9434583cf14451b3635a852911a62244366888b16e51b3637586bd0d6a1fec14587ed0d991bae37586b50a52234c44887fb174e1b0c333840918a208bc5458f1f0fde4172375c52911a61bac44186bf0eca1c645a748838d6a14a444587f18a52229a375c6b50a52234c4488cff16e51b3629488d31122209c35f87650dd63a640b78a228d6b14a446543cf864a05bc1e7452984921d621e4c16f079109261248c55116614a41f482490b56234c44885d3165a27944419149227e292455888d311221fc441386cd0eca1a2c35a896120d62da2441c8d311222c1c45083c88d9b1bac38d871915b22d2c2bb93cd198644ac694865107262ac45b4846325fa29248a48b068a533f8c45943c991a6209c1e486f11105092612488b311a61b3429488d50c421dbc5a68b091506423435f8bf915b523563b7889116e11b36469876f11222dc445982490a52234c3b787450c422d344b48b090a32423414b870115b60ce419b871b0d9a4fec59f45298e8a409c469876f1122209c5a68b7113ce1464310816f2149092645988d30ede16ac44887f1104e17d43af87190a264e4c3b2868b0cfa1a2435f88a310e62dc48c58a831fc6279c1f4824911aa2c22124cfe307d21cfc89f824922922acc56d8a4b063a14a41a181e291ab05bc44148b39166232e2fa875f27d122ce45988cb0eda199c9e68b4e919722cc2d588d30e32144c3b28689114621cc42e88bd839a199c22f87310aca153a459c76d114f234c4488b7291432c1c0b789e4912b100c3a586c7095221fc61f827b063201e4077920d10d613fc6b6900b07ae1572448c6b7261d222e6288a849107) (ReplayFast.packedGroup 6 0x2c0456990d316b126c66f68e7f03323c5a169ce931dfa063470842cf93622ea416782d31b212ea65d48d94936326c40c68c53059e0b4c7154c539c5e0b4476d49b1936239f41688e1c989f000426684c717e51eae34a81bd0dad1246198838b02d20ed491692230f5612422d6c5ad0b5e16e45934c4da6fa0b141498a6e8db31b249ed86d89893127436d44818902121c7d04c478002122c23f8d7e988b36143048ccc97f330f42084337866e0ce41eb880492072fe44814c4386220c4c0404c41881a30f618a8317010130ee59489e1167229f45568a4516be30e62519326986f110c3198b5e914b22941e58a451ffe29f261ac6990db930be3b68b409857473436e4c258f221aa432f88c298470ebc040456d85a615b260fcfbd08b92fe63b688f896431a1480d41f3850a1af40f941239186048c9014a1787a2076a4d7d29516cd03de07b8a17081520e677c8e0d031a3a3a350c6a109bd1dde2378b21135d11a641c846881c71bf43bb400781c6001a08fc481023d1a4e3028692902f05d45fc46138c26205a41ec6c928cd0dfe34a837e8c6309dc31846758c4220f2110c6750441112e359844a8873187c21c411f81c6047a3f3c74b0fcd0c3662e830d199d306e0c5818717f52be695a8af8983315640ed4c178e96445a5f6c74b07b221643804bcf86e60dc47584ba985a237aa5d3c9df0b5e27a257cc4ef1fe92a6635282050961251e37c86fd01891e8636993d12625149e9e885268af31e842bc8b1f082a2be22bcc7a11531132e2bc84cb128d0c360ce818519490c2e186830b01010a965d48ba7054a39c40c48e60854b0a940cb8e50974f2ea45f6819b174d2ea65d48e69054a3a325d4cbed1e62061477a4b9b973606240d18ca4973735440c58c9691ab2ea45cd8bce91634c444f641e591aa4b420d3c1e51162305c6dd81a71ca1305e0ca81911b39304e8bb92cd1b752e0689e87dd267d2c4e5898b811cd9304602a820311052c4e5898199033a3852110c22120c1303e465822c939f06444e74c0b8206060a604c40d08160b041b440e58eb2102a06bc0e501ad2ede4f489c1137201cc4e94b999732061c0c28da4953f2a7c72e8bb71d992a7e54f8bb7030e36aa54fca9f1cd9132e26584c71bb130161f883f5149913fe24c811d257e13fa600c49909c92e5634d82c5172a4b022d6c5ad16612fe60bc833700692fd603b83b297e315ac57d4bed83520a940c88ec889df0ae4353401d803a13ba4e2c53909c922c645881e5031606846cd40e581ca27124e7c1a70352370a4aac9cf12a92fae93d888297cf058c49f4bcf9bb606ac796432186422f3a5c3cb8f170e3cc2037c0f300dd28460e48a1097c301ac033858a97af07240f24ae786be1cca190c32115ce39b2077c05101dd2f4e15f92fe97871c04399835112850c865e18bce81df03bc03741e5864207925e7cf011d2e06147a04bc3833a062c72e4bc187c61032260c10b03b5084e0e48212854b06740d1818b1cb1084e152821309812e4e83e8a9a801f051c0074573865615ca5c7cb8f172638240c38ef49777065c0d58dba971f06240d18b8e9737068c0d08e04803b2e6c00e81871b452ede0c281991b8d2eae14e80d295272a4c70f49b78d3a138a465c8cb06cd220e3d889b714dd11c690a888308e1232e465836c97533d047c7819f1c292e1642792d094230a941098a1086ff1a7c1bf43a38b3e17520e4c1c9074616fc2db8b84974f063c7684ae783223b3238ac10127e51c4638987150e222b9a5d2cf930c523d5a5d0c36706da1bf4974400f86ea003a4e3c04b138d2e76196836888ab05744dd4321916239840c38dae838311540e08321274239425cdc01d1ca92e666e081991cad2e5e03f91b8972b1a6c34a93bd05890e0e1c18bdd246a2f5c0c28bd8972706840c58dc2818b03141ac8a9a923309ec48c4b9193ce27041cc89cc971f067c6e54b879bbe064c7684b839b7206647274b819bb6069c7a04b7fa4fe333465a819719112df60b492230b152c6e91f8968962736ac0d08e96961f0fb41fd8b0a95ef0d8c1624af585962b2c56442c98d3e0b22578c11107aa3482118d1dd04612bbe15a86a695971a7c1634ac982c604148ce80c4958f137405a4ac59d12061477849ed958e27b45628d9d035639c2563cac7033e066c0d18dae958f4d840ce81a11b4d2b160d4935b1bbd27b66ea935b1cd105364f6814c95731d1c08885eb1a41125624a8478953f06346ed4a9b82c63eca549c199033a3662546c7e906d12a2e25884fe8b5b16b45ad4a71867200d2537c0350f5e1102532c8931681296679182611e15271e02789c6829b053472581471ccd294e5298f7b1d7e0dd47b44a5394a63ad41b88eae94a70dcc1bc8f5e94a30dcc1bc8f6094770dcc1bc8f12943b17c46774a0b8096282a4e7c0e5139d28661b88ea092ab25544e749ed829627b250bc3d10e0125560748954905b00ec314848b1059282e02680491c4527f602589fc940f012471349ff8396158a4fec0491c4105360a6814b02863a8a48cc051123127d606a89ef00a20202419c0fd1065272e139827906d9035e4e58e3101ae37424f7c9ef13ea038c06e8d8e93eb376c06b8e3293df037c07380d91b2d27b60a881451c99273e78d89cf1c75275e139827906d1272e06f80d91b2524fe24e858a8ccb)) (q (ReplayFast.packedGroup 6 0x3ef463a4ca79e8a2f4a650c0f31786214c43f4bc3a6fe49724afd37f1879247e4af891f1bae06146d44b9588161034196821906d12e167338dd3031a3b1a565cfbd07951ed67f1874522920a248638acb005e1b7c33c936d04521ed23fdcb290ff62912565c05f234a1b74538c6950e0126865a38b6716a62c0c4d7910c932b11c44c7cb4716ce2d4c8868b02927322cc39983af178523263808679233d080e02f840925ee080c3f847a9a072070206ad1af01aa1cbc90486de8f431bfc56540d5838a0352369c325219d003e06d800e88e32c0c5b3841914f90fbe34c86d682631c3c73d410d9dd63a1c0c68e0081ab482406a88191221035665682fb01aa019403b91ad241204340dc81c3037e17ac2f4851b02621b7c61a8cbf0cce4b4444d84950a6a1104238907b069e1a1c47f861307de115c19787a88c273d8c7b88f771d76003c71f42498a361d2429b8b851f6504c62e4875c821b48240e1824905e6043440c81b9037e32b48d680770c260bec09885370a5623242e485f31c321b4c3d09125080e47546e7873291930bcc02a87cd05e6080c49c913d1cc6232249cc203081a102c19480fa849320649048249122330fc2f94527932a26844888e7b12710926124810d241206e40e181bf0e9216742cd85e9195a46b403b806505f614d42e487330f9a199c24a834f0882149c8a5835b14e1149e206840b24960cbc5ca42498a6e043640c82492412070c1798055037204342f987490a4e1a64968410da412070c70c86d3224a04324c4cb1b0be509261248819037232842f987491af20312124d1ad103206e40df8ca1049217ca494c99d131e24a44d089890f4a2442124d209195a01e403b82fb25a235f428d904d0d4a12dc2a18bc123ba0b14124822323be0d3c4a14ca1a41230fa64ed13d06622b2a64dc6fb10e2000264ac00108863faa565c7dd07cd0d6e14e809a85972b2c1ad82ca99271bf437d88a699232cc45ad8f53169d089613a82248d0f0d3c12843618d0e0b2c1b083bc9763181c5d8467384ee303a090c673024105ce0b983aa991f1d649f44c8d8cce5172605d3c70db52f163018ea69773180c7194bb18c063b3258cc6091dfd2bb60468c0a80bb2f145dc8bb116322bb40b7805c98ff37540ca8ec897671c4c5d94c7b83524fd211dc14918f507d60fa82db047531ee0aa8ea298f305440a28eb698ef392472386051c6d25b690c896d263931d620c8e9898c3146c6be93c083cb04940f24c5f98c2317c2fb85fb1e65156e2ad8dde98d7051c7544c6198be3e642ff8f34945f0ff45174c5f9f3a3e6c3028f3698bb47b436d40e381c6228637d88a095cb1c6438d8ae498b7068479449bf937e16ec2d88b268dd71d0c3754c23a2c645945184ac198b63172349c3ed154d038e3ae80e2896712cc560445796ca27841fe8a4481c7038c3498456974b2d944f083fb1559086e10d93ba914b0a54403445788ae038c5b288a518464fa47c88b6716062d1c2f48b3918be26bc20c8a7d18c231445b084651f1639cc23d84791f1218cc019807f0cee2d7c1138ba498c32d9c5818f910bd2317c20c8a7d0d92104c7ff93b298bf2ce45a38f872726075c4668ebd0f06152c3c88f8b16be39cc31948a581c6115c6118b6516ce2c0c5a388a50bd22ce43b58b6313c216fc59484ad09ba4e6428d8d7d0a7e39cc97d81d10396073403a8b611b6211948ea92931f09229622b80e316062d9c5b28b470e32308c4f085bf16523ffc6be8a7d02da106422e8fbd1149308e5b293cb1605115e22b869301c530161d88c22946f11b44f48a4d07ee2ad222bc4b308ae31741f9c3f3180a28dc1fe8b0a87e7274c4d583f313d130c642987308f6710c40ed469382fa1eca2fcc6db0cce3fba22bc457158116e65358a8507ea26e22adc6051c29141e1478034896717f430085f91e7d115e22b84b30b7a16ec59844b393b216e44f4445781c635f407185a327d205ec29f853d08ae42dc62f8de10e69074e3a484b281c7156c0e9850718d6038c7c88f31186217cc2738b4716a62ca452286930a2619344f04c3198c217ca071cc6b0a0e074c07193e9168e2d4c5b38b651652291478485130e320fe4439906f155a2174469912b117a2b545b088910826106c99a8a7c81c731ac2ad81d327d217cc148874b01c6155c844816d08262d1c5a98b670f4e19a453e86b7061e30c45b04c6b8ab62b02630c74b0522038c2ab81d12111156e62985ad0a0f074c2ad85f283a7141c0e98b0a83d341bc12241d383d2141c0e98c5d16b62d3c47093e913d2503c1f68c4b22562ad20e9c1e90a0e074a62fc125024e00d461e904898b717e43008f2e83a7074c5ad4c4b9896017456e450783d2141c3b68b0c8a0f141c62d8c5d9f22181c7984c5b87ea1db44f547538cce4e2a341c71b15a1141e2d7876d16b907a69f4850703d22d1c5a98b0316ce314c89589af221a27820f4c50718a635345de8b4716a62c0c5b38b65155a1c64289831f0e161bcc0f4906f0d061d5a283d3e907de44ac62983ef177a2d1c5a98b0316ce2d9456a89af0a261c643a983f3064a141c522876510ce233c89990e898a7314c4f043ef96ca2c0c1f78aac907f2b5441f8b028d431a848e6936c97fb3294667818717f9315e2ea853527492e0e5c18eaa98a72d4c2db8b6495272a4c71b4ba9813e) (ReplayFast.packedGroup 6 0x517c679823d03e911569a685b309b20a92126c1db254a093209cc1d502ba04e43e185b30382069c205852b23c910563628a1d03b605742c5893f093231247e582bf057a3bc47168eef1dee3bb476a84eb0c522e7a154d0310552162c0ae816902c6076c8118a1d08160702201c0b91fea136426b809109b90cde084805d17c22d8c06a856502da100c21385eb10b205d420a81cf0be211548578711168e2d4c19b8b6488ab1b145cb845505f62f8414890751cea403c90790af04a2164c29687b7242a1ad410282bb189219ec36d4593a32e1754508882113622a4c5c182db06f2298a10ec033043a1a9c7df84ba882b4de4084440383a204249bc810900ba0e3c362802f0e8e0bec5cb80d5039e0d3c73a837f25f61034857824f05fa348408189ed0a6a01c42ea434f891e2c0c53e841515a909361a7824d208a0ca41c8438f8bd6042219bc5130e0616dc2c9887320de2174462854f26aa23a452a410993c21984369810900ba0bec5f08b9710624fa43a285f3071e100c18c885b066e4cea1c7c0d500ba0424369883127d2329c2f9874507d20bec5cb8929080e0c64068838f0a5e0d6458d8700871f17cc363862f02ba24c4209838e925317cc36383e9061e11c41c781630c5d0e3e1c781a691ff295c5c68ba315762a4461c8bbe91931c3c5d94109821219867f18660914b0a5c9f7410980ba1984084875917c221642958c16821319843ac810908261b4c1f4838f8b56263a084c6610eb21b4c330805d10621d1429585f30d8e042406886c716364db2084c74505f62e5c5b18319051210146908b7d02120e3a43bc6c919dd20c63698910871f4b741c7883e8da74134330c05d27d118be49f86d68a1f2e949ab8456898330040b1858a80bb0174260930510323f8c209842707d227841a0c5eb0be22ce45a98b47160629f425385130681130602e85eb10324de42098427091f0c044f04203903210bc9bc81cd25961474101430196a62d9458186d315a9017602e89e081ef3d0478081871c29017602e8b66815741bc462879080bb03dc3ac80ab0a6e45247f1805d01aa16142c1904d0ba614ac2f986c7277e0e0c89e8c3f0dae1d2c48c87010216285a114c48f0cc220c428740f781ee02ac3a5805d04520c046be85f30d8e30fc9b3862f242e48fc95a4301845203dc055805d01aa0c040d385390c6613045088b8707d21fee5a98b4716ca2ca42498b5e8a4f2d4c3fd8b46898314bc6bc82488603318481c92ff016e23fc2f942498e962e4a114c58501ee02ac02e82291afa17cc1248c56845314d431985370a56161406a85d50bd208a40e0838320fa1042118cb650f222d7a114c73f01aa40e497f80b70dbe00ac01494110e5e453409f81db084a2a2461d832b06d103de055820f0e96017406a858501ee17cc45285d504522f5c9148a9a8453331c3638bc31942474436d40f78b0602ac107874b00ba146c07b8d7925a21a6436b866f0e022a6c11840f78a3601742f485830b0a02ac148933f041e035429b85350c6603dc8e493850382080c494806f11121b7c33c822881ef14d431980ab041e14dc2ce851b00ba35f42f485830b0a0a4499f874b01aa315407b8383211624a45fc82c511921b7a07bcbd3258e1b7434a80f7098102ae1808fe3015617cc3638c5503e6149c20387590b560fa43a2805d01aa174c2958537277e0e0c8f289a08a4f190c7f183e90b0a30fc187852718790c0605585f310ee16141808c3f26fe4d9c254887f01e64be2180c0d500ba02ac2f98877060228442068b8725fe40e405b88ff986a506436f802d0cce1e52458c2bf187d0c0605585f30d0e331c2c289590602474411b48a58b0616144af8c3e90ef315c2c28249994230fa0f9c7190e2e2eba055c74900ba03542c28d7d0a3641340558d7925a21a6425b86d70cde47b43808543128e09244cf897b24ba16fc5c340ab80ba41346be85e901aa14d429b8633015610340e080b925fe1b7c03b872f11962ce45b28b031652291455681f316bd02ae29a86330a6e167402e904d0a3635f42c185850bd21d2406a88a501560e0c9d58876914b102c0e0925d187a1b7436f88890d2a2322055d25d187a315436f849510a6110418b806501561b743f48a7090ef479421888ff123d184e20c8c1f115d0c065a98b471606431453e417784ca0c0202ec9e116ce160c2c2816d00ba1d647a285ab0b9214ac29a85f30c661b1c62a81770c251ed670c82ad00aa310a309cb53168e25645228b2916be2d8442686b30c2e1adc43a886905021b746218a7c82ef452466387b5062a006202ec17710ee115c0e581cf03a239d45d291d5041e23fc309805c90ef05dc2f9816d0aca21dc45288b09597301420848b196a62d1c5b28c53148a144c42687190d6221d4439906f108a2174462854f0f22117c5af862f0c662ca422184a52275229662b9311187d21de0bb85f30b0616140e781d102da39d443b86c712b22c0c61e8859186a403a43bc3bf16a62d1c629847110ed05de0be81770d0f2d94309c3f5160505de0be8b0302f605dc0be85e90b3e072c0e781d101aa2b2c4ac8b65081a1f7c6578fa30a72114473988b113da00d40e68ff5114a1b7c4aa807708e21cbc3438612995f291499b8b290b7e4dd2565c17d0bd2073c0e8816d1cea2ce45a38a7d08e22b2c9c94c7588ba))) (q (q (ReplayFast.packedGroup 6 0x2ef438c8afd1602144c2db84a70c823f5443a90ab14d6115c58286170d52226416a905b18aa2c1a22bc66f223908862ed845716a22d0c1fa8b5d0b6e05bc0fa8fe520de2314495879109ba244c5168a95044219bc694886309d913760b793c5149e2dbc18f8867156d115e2ed845709ba2d1434183f51cf629e226ec50d09ba29ea286c3f50b6e11bc88644dd8e320fd473d845d119a3eec6148ad288af176c22b44b9843639ec55544578afe44ac1ca8d2902e612e459a8b4514f22c945a5816f094e115a25cc4b90e320fd428684dc82e71f941d6911d0cee15fc895805f0b9a3eb464981f1038a3ecc0b9853e8a1b0fd4286841914f629747d2450d894616fc35783f50dce2214338828b14f513765938e7b14e912e61fa8719166e39ec53b44b795ba1e945b944b58cd60e542c48c4320f5123e3b58b0888d71dac59744578d5e0fd430c84572461118e3b58b3e88af1b9441a44559f4e11e2229d12b0b66451221fc46b20b510765a081f516b5105645d908511821cf428985b70b2d0e76289816f055207d210dc3ed0c25082e30b8c2481572bac5718af30b6e02ac32041e393c2011602283c5008a17c40f141f3861e39d486e93ab258e3fbc9be41e3808a4de440c842f0bd62d1c5818b5316722b5453e816f0a26129c9d6888c81cf16dc06ac5130e261194769898710ea42ac39288b8814f186c28a909680bb04940894059849a1662022c9e116ce01647a2821b01aa016489f84630e7e01140738b631fc62d1c5a98a45155a2ca41f485130e0e0dec439880900ba2b541cc80a706760c741a58619082a078a02ec95900b9039e022821b01aa016489f84630e7e1d6462a85ab03e60d3c5a38b53148a2ab45948ad50a26129435980a3063a0dec43a8873108a0d0c61b84d2808b086c06a8059227e118c1df816d008a2d8c4648fe3168e255c4a98b53148a2ab4594852707d2144c2da870701460dec43a887310f2211432388090f9212d40d781ad0232039c0f587cb0f9e1f443f0878f10760e74105850d1f720d2c7ea8281063a1072022c16d227e1d3439187591fc616ac1f480448463422c89f913d10de10fc694822d266101165a38b53148a2ab459485270ef22134051887b10f21f543e481af035a0464022421b81aa452402cc46301aa01649f4821b0462114c195845522560e5499d8a4516c22b5453e848f0502106c11c880b187d114e22b84112106114a118c21b08c64fa402c816d096e115c5a38b5318a6213483791e1118a08c225bc4571a521fea10dc46327d20354148821b0a1e4d5c99f845388a631545b2873f168e25645a98aad15aa2d841cd85130e160c7453e936b08362372229cb65168e2d4c55687511651086e9f4820f02f205d40b68ba5096e2d1c4ac8b5318a6213483788c50462086c3198453006912de5d28b6516a62ab41758b288933129c82c837c85d71c2c1754463a09a03540be8d7d01aa01642f4846306564ec49f4912b072a123e53e8b4716722b543d28b6088c703540be85e90e7e01649f4849908224e1484191c915122b94231848f11fd12661488341270e2a245728b65091f29f45568b2915aa426420d88df1175118e33793bb044a1ce222cc41b0ec911563878ae503e61d4c5b1441596c2081c994414f90b6046c212908b242a053c3d8434182fa1d2c42d811b084a4eac8a5834087234d1c1c8438f895226121a7c42106621ffc4088c9c868312e425b814f00690cde9dd866f0efd0cce2c8818b0b31035658180d516cd0c06860905a81ab035481380d51e8a03543ac830101aa0ccc2d590c7168e2d4c5228b29131e05bc2898285094a1acc3b189630dde1fb2199c33307da2ab2199c0d527aa0c0406a87590b564fac4ca4301a09a0352154c31f0e0e09363a1942883eb05bc99540e581ca1d7206ac68716064fa45b2805903ea2d9c895824d135e256418080d521d219bc3198abf0e72116460240d58d520e545b0851b0e62194406a88cd112109361ca8b6115aa29f420f83930e6907d602c839503ea2d9c2058059155a2d1c18f824d135e0c0455693eb148a428c2f48b38849b2ab469487310e6a4c8c87486510726118c52241f596ce07cc53e8613155904e606886d8821308bc82d40d58e1222043c1862b180e1d5a02cc9e102120f1402c405d8ffe2e0202cc05902123f8c1f4805d082610bc1a040d397322e1202ec81902110166084805d05f62e5c06a833700b2109c09c86c50be20f8c14b829d114a034c624898d03b504e60848059084e0cdc8a5838f0e8e017417d8be101aa0a448ad83e70dfa0ce44a386c50a5a17549a681a680b3042402c842d08260e3c2474059871e0cdc084874700ba0bec5cb80d50d0e17c402c840d03ea162c24c824d02720aa40e08537170e1394508424d893210340fa86c50e8e093415481c10a6e2dfc2d942a9817222fc1828cb50a6e4992126c319189107d60ae81630f52076a02cc05d02121b145cb805925b604e4146830f21ba31242c58163215e093c7f78b95058504e61c7834e80b3017408486c5066e2f8406a82a9092a04e473a80cd06660c3c86e81d50f5e31242c5816902c6408c1c58059081630449a0413981aa01740848337055212541b786870d8a1d1c17d8be1172e09340ea815d0272162c49f841518920afc15e82b508aa32d460e8cd71a76) (ReplayFast.packedGroup 6 0x487c5a6906f118a1e442bf83371691039e05e832b267605e40b6934907d2109408d829710b616dc2c6874b0a261c643b5884d10ea21cc837885d118a1e4410e84a70d7a1b2427a80e716d647cc5b840e7917a2da44b2866f0c66039c845421d928a2cfc59d86c90439039e3fe935881bb02f40448425052e04542db93eb07c61044236816d1f9e037490f906f118a1e4411490f71216039c5234229884a3f3c48b8aaf01cf10e440b40dd829e2a9c1758b22815721243c190988113045405e8089015603745a88a871686190483788c50452293a06ec20f017902ae2db80ab166a037453c8a4101ce08a625385b70e821ac49aa84ed0dc621d476940e7894e1d0446188bb210a1644376862b14810376148907507fe4d5c82a841302da487c83788d30d064fea055c5b70e82144c38c876b0156129c3208fd510ea21cc837841310ba231483a80dd1506149c52540dda156104c38c855101ba297c45e843f1501037620d8527146902ae28985b70e8229dc23186bf015628fc1fe86b1050203749aa87910dc22cec8f08b2327fa3d2206ec6bf0e32230445d885d1f5e1d94209841b0aa22b3a055d07526ae104c0b685e4811304540448b5103c62adc5a180ab07f616dc320906f118a1e445b78b7923e6039c5ba40ab8b6e190483788c5203619f438583fb1f4a1e4443a90ab0c76129c3918b3318aa02ac54b84651172416c9a584f104ba037411440ab8b6e190483788c507f61e4443a90ab0b1a05cc8f080ab066a2f2216bd1e116dd022608a80bd03c6022459a8aa90d7a16dc1fd876b169a29e416b8b2518aa2d2c38b817315a2106c3b288cd0f0647843c88b4885af0fec3b58b4d21320bac45d816d1f5e15fc1a7839515a2106c47140898b6e144c38c876b0c9219047ea88750c7642ac16b808914b631543148ab085af190483788c510ea42ac31d84130a2616dc3a083fb0b7e426487b8791063a165c3258c5523c20b5a325ca8316d647cc3148b7085af2da4232905b05ae29fa2cbcb2f147a2cac2cb8acc8c932a9c38c85130e820fec3858fa508c629dc5918c55167a19240b98ace8c931afc20d831d21e64f82315c6b11a5918a623283ca8b7f2314385901b0cfe1bca293c6b109db13b49aa443f88ca10fa276c6e11a5904560f181150bb62d6a08ac1e3022a509a1abd3592115045608a80bd03c6176c59b8221168a0d5c5938c5516ae2544276817314f61e9456943578b7e128c4a886bd06561d2c2bf912b072a2b4c5ab87a514f6216c14b811b084a4d2499d86c907d205e427a88c30f222d5410ec21d06ae18ca27ac4650c7642ac27a937120b504560f19427017a078c2ed8b3704422d1408a8425084229ec56987a50a4d045608a8c5516ae05cc56987a514f64fac208814e8b2f21948fa41158d7a2aac2cb873d164e16fc35784a32132230c45d88c5108a3ebc3e393930c522b4c20d8a7b052e4fac20891fb14860f8c7e780a302da1bfc0d784d31c12183408a88708c532c9c25189510ffe50443148411242a1622314c63b27d6315453d8b5708ca4dcc16c84f48c271d0435c80ba8bcb2cd43d38a768b2f0fec2ed8aaa8b271b0c35383b70c9116263d7913c8aa344ac8ea85650aa1160614294228a4f31545ab439d87da0e7205ec0bd0a2b412c0f1450d9f524c8421e8974873b1c4c1ce44dd8bc2078a180cb7b21de503c5a78a850f4e2d6a16ac3ed07e228ca120c2410cda192a05ec1e30bc202f213fcc050e6907d638c871d16e902f60f185e30179042653d8ad316ae08e41808c28817b078c2ed80bd05aa2dec0fa8b0a8177119430c85131da64d2c24c8875017609fc855810905f907d65ad81f5169e05bc62541f596b62d3c3648b410d7a129c0fa887520de42ac9f58a4d0f262db4367889316e64ed445442d58d92176c16a850d162e2c5458885b70c8241bc46288e10f22137458e8961163d14365808aff0b6e1c64289876b15fa1904439906f10ba231458489330d92017c9f5840d07e61e4458288bd09da187c3198b0715f64e3c7398465271a380a22eca4f08ba2dba16ac50d05aa2d445a1864120de24ac9f58a4e8a1f25845b74415882a1e42286c2d5284d13b62bf86c90dba3eb44ad831103dd0b5616a85b709da2cd4476906f12564fac52044ed82de16dc1fa86c90ed6213483788c512561e449f58a4b12c2291a22ec66f046d0b562ed8b3705aa2d14110845d272623347dd88d121562b4c972857f14860e5411b932516ad117620b8ad285ab176c5a285db05aa08841d487e485ab2cdc205822107ea1b246288b5708ca1b7436b895b061e19bc8f884791eaa08cc55540bd817a2c2c05e81e30bb62dec16a8b4f0e322d040fa906f11a6117454242d5975a0b54547448f8b023eb216ac71908ba2334836841c817b078c2ed80bd05aa123c58b8b1516222c7c47084dd8b6e0df483788c50f222c748f980e7160d0f2e82d82d785b6446216ac2d505ae2d442db83f516860df483788c512561e445bc87130e060e747d28ab71f82293a16bd42705ab0fd416a85b702de1dac7f283cb15050b562ed82218ed62d6205ec1e30bb61c8c11082d514e62c5c58a8b110d8216dc253864110ea41bc31d90ab118a23843c88b1d0c6639cc0e68b070c32119445c905b223213c412e82d7017a179411442d584422bfc1108a6d0bb6)) (q (ReplayFast.packedGroup 6 0x17a409a81af07963f8c4df8b4515522c94520894918aa0fa420384a501462d2c35b81e914f2216c212811b1c320ab40c084b105fe48648a593bb02da2d242ca821110be21d20f4c4a5264e25845a441af8bd20f2c7f1914927d62d1459283e915fe29e4252816f09a20d1a09ac4dd01ce17a4363873f0e3207a47f189bf0c8631541f48301080e081c28981af0452216c2128e19055a06043da8311243212846c193bb11464cec09a887310f205b410e87c9045a2cac566806d154908b628985c4845328ac53a8f5310ea1b5c28586510cde14a453f41af9fc6101c62a87450e7e1afc1148a3d12822cb41408619045a06bc3ff913d069e25843ee816d16561a9c42686ad09424162116c6bf0e3219a43b2816d11a20d3c8558acd0b4e08e432887ef18f908a67f1840707d23d4c43a906f0c8e42ac122841b04521acc051828127da0aaa114cc550eb2242c5248a350ffe0cc4a08913d10de25842c487dd0a5608b439886cd0409081e7f185e90602101c36393bf07d231543218aab12a22c9c5218b570146081c1148a7b10b6109408d8e19055a060462184b1062248642c2914b04863fec6f38de9039606e4303854b178908a635b86190d6625443a2873f05023ee43f58faf0f122244250841b15a61ffc114913c840f081c9dd823286033f8c1f48643137e1c648a48cc727d60c0421c84b9221a243c1d5443995f624cc7a9906f048a0eae2378337875621bc665808086032c0425c8a7a83d3137407385e903d20cdc1808a370eda32445858a4d10f2503c18f8580860328dc208876d0bea28442ea8b5b1662324452680a320de3824122841323f507a626e80e70bd207a41808b0f15420fd455a4301881613742fa8a110baa353c6a886c70eda331c585934d224e0c020f4d33d05221d2c2f486c703d210843ff83310d4e04d44088cc70c86214c61e93fe83d31db45ad8c9101ba07a21e5c76d169d0b561d282d515450e961fb83ed07f628e219bc76d15690b5e0f0830281cf17a419b801709ba2adc5a88a4f16ba1b1c0738fe318aa101c16b8b330952422c44a42d79ea621d436b850b0ca219bc1a98b6e81cf144c2d88741149e2adc1fb841116f61c2c87b8fa5118222ec599908505ae494c313816d02de039c8418b0c86af3d14599433789ba0a8419b8357161a2adc5a883ed063e31545ba81f50c3217a47a28b5d16660e94280828b0e1a11745434357866e0d5a126c24d24a50dee7208ebd1ef23dcc0078f6486af13744708b7b161a2adc5a885bd063e17a45ae816f24a63f9483783cd118a2c8219bd149066e045608a8b7a866f17a4148874b002e2dec55b8b5116ba1c2c7d2900b166502ee36480ba843b087451a43358a2a06b2199ca35083628aa193c0b70a2e02e218dc31b064e06840c58dbe864f3b8c0c38df286373b1478e81951ba10bae9a88287850e06840c58dc0850f0a1c76342d99d0a06747904287832a374a141cedf0312067c6df4247a0fe1b5a114c7dd0d4d087638d87411462290451e8a47063a144c30b870d1fe20dea0d7cb3308362b320d6c1e30bc2018a0a7c6190d7621a20a5c587089904ae5558ad307322d62073cadf0e42039a08ac3fb156d039e55b806d16dd018e0f185e300c5022685a847a80c702245bd8089169e018c05e81150112039c364832b267605e40b6934907d2109483a811b052e1d2c28987191682129c35e859910ea21cc28584f510ba04ac5b9850d12e229345bb814b166218dc36b803523e619449b48b6d040e1ab4382862c829716d4253859910f21f2443a8647108a41bc439874112de25ac5268b7715ba028c359864d089606b426981af0a0a2db4222814b0c2e193c38281eb05060a1c84b83270f9504ae38c88bd16e5039e0448115017a018c5a780e70b6a4fac208814f1661039e38c8513084a0a5c42d87410b1a2d041be887327d610441f18fcf029e05e418d80e716da0d0c55a40e7887212ec84540638112045405e806316f62d3c542820f1682129c2898a4d02564e4c06e80e7069e21d4421412b894e144c3a088d1119a34cc8368b6d0b3247cc0b6834f096d018e0448b7b01122d3c0448115017a078c10e8a850a262d04253812b0822018c07380dd10ea210c84140638822144c5a084a7272623348368599066605b40ca819721062b743d28b7312e21b0c03186dd0dae4d8c13d81ef269e3752095cb410b560a4409585b516822cc456e87a516e625c436180630dba0c5461e81ef091d04ae25387190a26108499f816d103e16642b2887310ba423c2a7812b11263154248421d8e3204542898089017a08745a0837d1faa21d454280e7a15618ec2538741149a039c69991f316d908765a08a8506fa21e43e48875215618ec28587190a263f54209906f10e6129c1488f1f0b1a1d043a58971156a03743ff941123ea4cfc1f4816d02ea039c62a86c316ee403c383843b048e14b459885930ca2198c5b686ab0c9e0d0c316900505b20cfc27984c9035d039e5b9889307950376542841b15b9022608a80bd03c6022406e80e716a20cac99d817926920fa4212907510b616dc2c68b430c8241bc46287910d92087452786b126aa184c3818bcb179a481ca178356843b1b24212821d148e269435884b50c262f2210ec6c912c1039e05e832b267605b49a483e90b6e078c0738b350ed6) (q (ReplayFast.packedGroup 6 0x614743433f955a26bc5b38b3916a60934581433387da2c0a198cef31c0e06347454323958a3cb2180ca191d450bfe93f8cb4855b061c70342ab9c0a3bc40c38f2c855338fc75d800f1ec50a9e7788e89031a3812137c1931bb5093625383c884830ccc5274237992a1a82119c2330312066c72e42339d9a063c73642318aee14644ff81790fcd08b61cc8ad484533d947c382db1c81087659783991599086e90a802e814301e40504073864a01ca009c0f300261362103c18d1d1907ce2f1804483d3057c1c441e780ee222a091c15f1f6504668d9816517e9042636493b281cf16f42dd8ae0814b019405240bfa6c640ba039c5131299018e8a48759229e44f4295823080c30cd403983c501ce018459a8aa900c601cc8268fe3168a101c05f930514f10366858943c817f45247f18aff07d202ae18f821a80c30cd40558063024601841148aab022a21e48568819084e2a849bc8fe3260a2a741f4939c80c3048c19a80ab00c608a40308f45078a4c1440c8fe318aa4de420983e9017e045443c90ad25fa087458340bf82122c02030c123078a0182053c56b165d01861148123066a02ac0318f45137e1d143628fe3274e0fa4203828903e6079c2b487130e0e081c0f490af07320c74982841300c21d042898115073a21cc85e83431609018638387130ad226fc4a58b01129e2c9c53d87430946140c36088af104a208c413863b1012221c053878709e213cc1a5834d06461cb4305846101b202fc131811900c1079e5848b5916e20c7c289816f215e104c0f341f38c7208740f981090ad60e7459741f3885e07ca114c5eb02470cd42fa80e7024617ca10ecbf11601048e091806304071724072412380c60cd42fa80e7024617cc2fa85c9191d048e055833500c6039c82682031e8a1af438c89bf229208a410e81150486048c43a421d964e290c4238b56840741345ae8357022a21d442290a1099d07d63b7809e824711944228a4921422cb2055c0ab01ce2a9c19a8063260a29dc2f58b371e8a2c8c7a98879215a0f1457e8693024502ae19a807381ce01cc2fa85f280e74134031c073155201cc55a80e700c608742de807301562ac438e84650d7207d41218aaa8157039c031807301561dc45598203072908760738073154d086e0b7943d21624f12039c0e700e6018c5a7821b0ee22d3210dc073169e0fec07380630b7a02ac59a81f5168a20643cf8427085e2d2457f820b14f107d62f580aa82470a2c5ea411b88f229ba039c0e700c607d4055807302362c3c585831f0bd606045ad841d281e144c43c81e7215a104c9e283cd215e2a143428b730da2184a08dc4270bd642bc0c08b5b11262dcc38e812280e707d405580e700c61c2c1fd8771078a01cc584937915b61c8408d82098bd62d62039c5bd078a0fec38593050bd6206420980730c823e9443c906f215a231497e879115f64784582407394f62c043cf80730d522d520fac0e716820fec38580e700c616f40558771167e4de440c879f159e17ac2138b3b0e420c7459b841515f902ae0558ab501ce018c055876d156d0186030878b112e1df4104865c82471ae412141158b620df2055c0e700c617d49f480e700c604542058b0f024602ac3b68b41169e2c2c5b98bb514ca1af410d8a8503ea2cc410e85ab0c02060428d84ad25e61154795421d969e090c10e8b5a83eb3d2c37b88490ca2210411b90a1149902ae5878b4316a22dec5868b7503ea16f438584650156046c5998b5d043b171c27b8f8a82471b0c33381230eda2d3c585871904362a141208c511285048e0e6845f0cce1b0c5878b4312ee2dec586850f0b7a1e4446188bb0c7642147eb943d02462d745278237043904560738063045a04543b68b41169e2ed453286bd04662d6c0c08243894e0df44c388750c0647a2119c17d069e12dc5428297084a0d041f14115845a039c0318b43022a2d445bd8b750b7a02ac59991e116de1e4445d90850c82474c5ae40ab81563d2a116c0e704530734333840900be1e14399847304de250c21e833125ed022624a8088843b2a1c586821d063e47e210ecb43150e1b048fe8d7d1665037606e8b7a81cf17c40734207960e046c5ab41e995a62b0c1f6811a83630fc414280a30d661f1208dc5b1023506be1fa8a2e8237144c18f816f0499039e07384dd02362d443b78b4c8237137407385f527d21b1c08d81af0ede1c645598a4b0bd22d640d881bb9e8a2cba0d8c5130b620fdc7a980a30c9a21d443c86090c8e1f2436e81b105fe4d94153868f067e0d2428041af89ba039c2fa93e90d8e046c5278b79156e17a45ae83570a2616c438385690e260fdc7a980a30c9a21d443988790c12191c44387c90dba1b5c0d882ff0ca20a9c1a2872c826b458c6118aa08237039c26e85f527d2046c3b78ab3169a1c643b785f527d24524584821b27d62a0a08dc0e709ba2de455b8b51013e1c4c9d18b0d07da17a45ae85b10a2605bc154925281cf1374073811b0d8e04d43b68c3f10fe258417f8651035e101c7f18b6d16162ad40dd8a4c835f21fc33c8c550d8e30fc43584a9130a0c6209ac11b01ce13740d7876d187e315455a8b4f061e07d4542821b026a2c2a0d7c6c709521d147f1828918b230fa0c0c5bd0b622d6a09ad37f0d8e1d2c148907710b2325445885568237039c39f84dd0d8e) (ReplayFast.packedGroup 6 0x6d42bb8061036a01ec05590390bda177c2f385ef019a151c118874b1a0608b40f387311fea02e413e922b00563f8c3ac834b028208942d584db03b600e420983d1084a1fc49ae8a0b12aa09342888343007e107416a8357212a1eec4558bc51d5109362bd8fc70e0108b6030807b015610442ef85e7045908c605593d500f602ac03085df0bce103c116c2a5045a17520dac0ab019a07ec0da8169077a01dc7a280b8836b018406681b5027a0ed20dac061019a02ac03d81fb2072076c3a285191e8a326c05c8381077106be68183b480f702ac03080cd0a8e12fc7e88161064e01ec01492d7077a15dc9e688db0e96103c0d78d5d036905d60ba823108cd08d65428a870eda29f2116c519240104ae7f193e881570184095813d0bda08b411a80ab0aee1cc428c8f4508ce11d421540ab80c204ac09e8d03045a08d42f685df0bce17bc7f183e927d602aa11ac0610bda177c2f781bb27d108b60668161045a1d141448fb2845b03340b0806103f608769e6805f11b507ee03085df08b904de398827d24560d2c28c8f4508ce11d42bd412b80c2033409581370ab20ed49158730825701842f680cd076a04ac0ddd3cd0cce14642338577280904ae1da816124564f3208bd2731751044e7428df7031a3b9a072c83f16c503668c581bb013d033622f80610bde179c2ef85ed198603340e181c501b2340c7f183e9080e39d405540d988be01842f785df0bce330c06681c5037e070c0dc85ed022e039406c81b90256044c8a580a50a323d148ac87590dba30d4222835b0a8a14d44c5412b846a11140f44117a292039206cd14b25da03d49048319114a1b2499d82fd0dae1bfc3228562819b036406680611a06117c2f785df0bda179c08b80ab061e4f5208bc117066502ae055918a822f045c3b7812a822f2acc1f68b08819b033406c80610bda177c2f385ef08be03948a481fb26221d6c1ec845f00c217bc2f385df0bda03948a4809f2316072c0b687450a8e3d143ac85ab037608b45228aad12b22ca442c80a30aba407c6d28df91b6a37f408b8483202906ee3b78b5914962cbc90f90472141033622f80610bde179c2ef85ed01ca452406c918b013e0a1c7f183e9049a4f9406680d3045a1dbc0dd8ab3073608742818a9e819b45242f685e70e8a12fc28c823503b602541f386fd1f66158c7a2936305ca03341db42879e8a4bfa072c0e5067d07ee28c8db100fa3f8c3d58c168257196c58640d980c217bc2ef847b07d217b42f3918b0256340c20393eb01570364238813116ba2a1c55b80ab161904c63b78b0908322a0a095c0610bde17b42ef918b08be04c423d85e7013e04ac0e881cf03f6452416c81bb045a291456a8a7d1e8a106c3fa8b2883f70fa420381fb0eee0362095c0610bde17b42ef918b013e1af439f845f026211ec1f485e702560cfc8a4824d22960a1c0dd822d05d6034c7a2853b242230ea143c85b186a422a095c12b050d03962d580e48263117c0989149063a3d1499b42d9884a0b6218ec45f0262452481c832700c2340c2f785df08f60fa42f6809f231609340ed914b0ac20b641e58fdb037608b456a8a7d16c208e460641bb8d7a0ecc3b781bb15b6116454142d9852e42e2126c0610bde17b42ef918b1a06027c35e83b308be452420984250eca234446790ab1012203c0dd8b63148a2ab456a8a7d06760c749ee93f083772344422876f149642840dd413180c211ec1f485e708c20b6409e813103b646943fb413180c217b42ef85e70bde104c21480d9a31603645b18b0314fa2d9c0988b5281b303643b78ab316b22c242d8824c81b32d745438ab7161a036445742d988f6101c15c80610bde177c23085ed0bce0fdc0e88aed21720cfc3bb812b05b10fde23d8407057201842f685df0bce17bc230848f097e075c85c833f0eee0fda247c46103b641ec218447b9fc6117a19fd18b1752027c19f84a70ede2acc584891b15b5118e90283de88bf01842ef845e83233a1c77581911f0d0aa63bb82a888bf0184661845e88c330fc43b86dc88bf018422ec5ef27d10c1e22d85408333066418344558c12181c70981871631112e54f86030c120c1a222c74b0a321a5436185630246501a21fcd951bd636dc0078df6887b1b7436f86c327b110ee0c38e16887335a400787f8883b182430381851dfd0c9e7a28326802703cc00944158ac6047429e41b5992e31c46a581b51a8d004e009934c84c7098c41643fba1363e1a1fbce65025704ac2d8822c87c729445e78eb8879b3de47b98e411c1209942b643cba05230b4129412182423d3a1e4c6210d860e22116cb63045a2ab21d9c70f0e362b6a1d5c3b30756374a1d9c189033e37021d5c1931d8d0e963bb810c873b14642b142a99eee0aa47b843899a064db21abd0091e22095c783433386662ab2179c2f318c9044e29283390225081e70482071de907ee14681fb05890d367ba8e431efa3b040078f6a869704f409b83b286932e1c5c78bbb18fd0d1e76581911cd50c8e71b8f171d563c9c0078f1c833306646d681871cbd06660cc81851b910bce1798da1030e394a179c199030a36f2119c23306450b5616a8f3f09123ce216ac48d090e3cea0fdd12503f60bca0d7c2d5074a06ba11dc15304750ab679782ad1de50d1647782c486872b545b38b5310aa2ce21a0cf291dd6))))) (q (q (q (ReplayFast.packedGroup 6 0x36400d81cb02d3075404d40d982d203620c6c1d7178103660e580d882d30004221869d09be0e8c1c1411d80d601a4986410f803a1a5437d80950dae1eac94c84970ac6239402240d98002110c34e84e31af2033c0e48ccc819f306c65181a117b1025665f801d821e0254030810f003a06e40df80cf0bda4bb406c920901ea40bc18c815f0d924e0c20686d70a323d1465d86310ac638e4994811c81b3007406785e70bda17bc0e281b9021e018449680d9178104c6301818c81cb0b4c41c85f70319033e00e81c51032043c030801d037204c407a92ed06324e0c2068117021e018400e81b9026203d497683192706103445f902f02be039485d91af038a070c05280cf1e8a1b2436b816906d218c43b0854105fa0a543d741698dfe0cb419787e90a8210dc545413181ca00740e281c325da028405281b9021e0184098815f05da0d8c1ac907b125a1b7c61a8bc10cea026c9ec820505b104c600f801d038a06e4087813101e24564143904f0be6172c5e0413180c200740dc81bf038a323c0e180a5021e30fc2f9859b209a10345e0832b05c903969bc801d01ca300c098413d987e045a098c1c50372043c36e892d0d8e2f0408bd04d0be5039600e81c5037e408c030401d821e007404ac74521c9007607285e70bda00742f781b1021e018404a80d988021d642d584c31e8a036204ac1d927d217c404a40e5821e00740d88045207207540ec806101ca17c48578117012a3d14362937908960d7c36b86dd122a194476c8233159e2b4456686f715b102565e086c5012a1b7208bc1d901ca17c4022903903aa01845cb82fb022e3d143ac86c526f214dc36e92db153e3b6406982330459045e2068bc106564cec5d540e5808a07540ec806127d210048268f450be624c427e81310dae1b74473849d26c6246200ec1b1021e018400e81d701ca30641a1855f0bde17b42f3813d0e020d642068f45210e16ac06c40e5808a00740d8810f01ca3d1420693e922820a9c362811681cb011400e81b101ca0a9c3629379022f1c54225815d0c5d029e2d680a681cb00740d8810f00c2323c15693e9209a17cc07286c7271e112c02240e582ba24fc43f401d803a06c40ed810f1e8a0d5a00ec1b103b6043c03080e50bde10b42178767008a045c9c7801c822f0d6406287010a6612ca00eca9f0c0606645cb82fb25b60c6400e40e5821e06c40ed835700c21d642d58401209a05a426185ed01b3039406c81f5022d05a608781b103b60d5c82680610eb201142f984e70d8e4e3c0b4844b06be0d8c29d890713de087422a82d5122a27f412682e70c062ee452c92e085cf0b5448389231e763cfc78684c9067d05a608781b103b60d5c82685f30d8e4e3c27380450eb214dc5cb82fb13de2a7c36e86d70c120c6449f8d690ff20b34173814102d2304c17980d30f46096c1ba863e86af103421393e88687157c83e433f84c2305219dc4c10965029e85780a70ee22d045ad8b4f01aa2dca0d8c1b103a22062116cacf0a062b320d8c33b0b3e01849f48401005e072c0e885ab02da043c0d885ed045a3d1406c422d86520e241e486c90459036606c80e483630cec9f480610802167c2f986c726d904c60988a4f16ba2c340d88b328677074440c8c8e86671b54353433188b6483200ec01d01a61b7c54f83310c1210e4179433184d62e74814431d8652042a172c6a30f99080610083ca85b30d6432c42bb8f5e14fa0c0c18118a5043e08782bf05c9043e03083ff080a0b6418e82e50576043c0dc902f014a028460181c3038a17ac2f785f102be2e541b490af0baa0cbc23c8bea821f0c7416c874700c2043c156c3590a661c02087c2e505660aec18e82d90e8e01841ff84050bd617bc02285d5021e1b1418a937918b22a7c25784ab0c0606645f092db1519043e2f580610baa1d1c3628317021e1b5c1568368863b0b64021806107fe0b6418e87470bde011406284b2814f2d645a68b71014e2cfa18ec1a70d8a2ae2172c01f05b3018420293e8855b1a9c69084d5004645ec24e844c821f1be40878d20854f1b1489886dc850f1b1c8988c3e846708cc1b983711b663a6c0c38ea0846708cc1ba8deb1e2a061c76d4283850637ba137c3ab1be909360a381551d5108ce7528db7030e3a72118cc49131908b61c8838a844b48a464941af835e3c8210ecbb1124906be1ba8f14823300ac01080290526201201fc2331aba06bc01f8603023107ee362924b2699079e0208d40837704dc6ae84551762180c137413b8382167c4f64135826a3c0c21d8f4282270634089813b1071063677d8e0f031a3a4209dc729027506d64e78da7032a39620d7c41d007d05d611d8c7918d63c9209bc2ad102a067c0c48dc8826b04d46e481a11d9d04d60c581951bb904660c78ece819b0f347c340ab9a1a30846918cf9001e31ca03dc37909d1018603080ab1a0603341da807b1bc205d2055c1b500f6072c0668de100c217b40dd407b80c206bc2bb8061019a06bc09a874b03ce340c05585ed00f604dc208407b80c203340d781350e96079c681807b0bbe04640e041e782c2236c9e64135835e01842bb807b015601842ef85ef019a079c203813503820cc40e28c03021a0a9c301907b08e1079e03081af019a058410e41af80c203340d781b581564f540fd407b80c2177c066865500c2) (ReplayFast.packedGroup 6 0x29400340118092001c1068cbf00221cca024c7351142012439880070142215a024c60f000d008e68b8d0705a230ca003c231197e012400380ad0dfa187c31086250e66194403780511636008c1b29167192a08cc2bb88f311f223dc47e86f711e9008e0378067004604a465f9187046201bc02480ad0add01be65f82310e66001c24e804900de1bf41b3836502c64342037c0070b0a32fc8c382310e66001c24e80491fc602b461e806f018e4a444e4846d042101260008443022e0c141198117197e07f400381630aee1a54024873315ce4adc7f08d790b0603bc58d93a70be501263108623000e15dc3ca82170466045c3ac8cbf03fa2f4c0b18049287e02b4397849d04f627d411d8c4f142223cc0bf8c40847733346758d35188a1f4a10bc00108fe121c6b941fd8186045e08b8537000d045e118873304621a540fe81172476001c118849d0dfa07f41b48cbf046615dc00b82170b0a17240778988842f08ec00341fd8d2a07f208bc2310dfa0da434a81170ed208fc1448216847f1a543b484270815045e00382330aee32fc13d82310dfa0da434f8017047e0a2420383e722c22c6c08b423f893a08ee056858512062fe2119c57f000d08c6003820d8e5e4942024c049047e1e320c6c4270be5001e4728007015a2782003c0070e69047e000844328ae35145f48c1d023e3502096c12d031a095c1bc8cda831b33f49568d0482ab319c12b8c688243000401e878b21ea24ec6628c8925be2f72063c2c90d3e1bf46d8821107ca0fca003c155031a490c2fa86210c4a001c0ac8de10752486c06381cb0241031e68d89ef019e1c8c000803d041a437c063923317ed0836067823102a732a412b8caa818f033c0568723000200f43c590df1276360496a8bf6800f031c7f1818d24860554164800108861a7426f80ad0d3e1bf430f83e507e6515c6a28be919ae054c4f989ad041a001a118c0ad0e46000401e81ed21ea1f3c82990f919d2095c682421185920004221869d09be187ca2b8cd713e6270c10889ac82a732d40a98d4882ab06340b086150e6205540638fe30b9a49748e841558d2a052607986dc82431e640a4404f82aa1c9c6644049809e012461340cf8002121c2448d80818f1cd430a818d0b9e031a056c0ad0242033c9048cbe843b000422181030a6e0c1491240cfa4a202b4090800108861a5434e821d04660114118853709be033c3ac815903a22c6c3b485f30fbe311462785bd130508ce056872f198508c6056821d02c6127400084430d2a14dc182925d00de1b7210ec0ad0e5e1a5437e806106d207f668486dc815b1cd40fe8735193602b410e86f5256e08c464941f583ea3322118c1211fc608b664a83a2843b1bd457493c91926167c1078aec815b1cd464d80ad02b6086e1af8060818f1cc41af8fd100460584208924d23a102b637a8c931936086c39881610242189431188e5008a018406385e7024a175401a80ad23a1086e144832706be3f8a0fec1fd00f2019442b873083fb04848d9415582aa054c6584149999205246314169809a012c634412182d21834090416982ae1a7c37e8735031a05a495b846283eb2fdc0cf8d4882d31cd40c681610e6209f40b481570d2a1a7c37e83e506be412c2088fd10fae008c4ad8c3c836344fc03041698afe063408081b10c2a173c0b441b1a44e18542e6925c82d31cd40ab86950d3e1bf41f281690db9063600084430a9105a634a80b301e60afc010895b1595056e93f82ff17ba064c64440cf819e2f7466681951911055e2fa85df0179048637a857f1925040637d86fd0dea183c30888a680e30074030807102020cac0e581d707c10406030801d02d23f8c362874700e2014c0e5818d0bd617bc02281b102ae040438a831d23ce16cc29981f5256a1ebc8248219265a4c6c0ad812083eb0fcc56041b180a60a9400985d509b24ad411892010dfe1ebc0fe836a831b07041a485330bde479c38a407180e205a40d8801d0d8a1d1c2f78045031a004c152900d17ce12ca0d8c061003a066419586c5113e1b7498885d7062a45c41c241998d8a17ac576936f0532175c36e412181e60d941b382bd024e485c090802b22cd038667787b281b31b249d5938e814f2e6c6678c8b032e32da038c071003a029c03081690692070429991e7024e3a0c137853701b1029e00e80710692070403080a70a6641f2053c01d00e20d240e0806102d21b14299812723ce029c64c83ba814f007403883490382029c29b813700c20cf4141826f047609943948b6316b22c241d3860702de206c7648dbb10060fc40708308814f17ac0b44071803a01840e880a70b3e05a43a386c51fc60e8c0c68199020614ec69080711c15066610d89cb033241d47058fcd114a50ec352833083331d1c9b6418d803e05a600e812a814f074400e81690bd617c42f78045003a05a43ac89ed0676029a0b4c75d27d1043e29b81ba81b304dc0dd9198813b2d8c4cd865313390256a058c5b1c01007604a81bf012a03640af809d003a025403080d9037202940e181250f85036600e861f012a1bf4312806101b2195408740d98df61bf437a81b901b1043e1b482c125da089a06cc0a503861f3204ac10f003a036404a8ca70d3a1a7c0e58383003705a400d40d9821e007434f809501b20afc2e1818c81b30074087869d0d3e)) (q (ReplayFast.packedGroup 6 0x306000855c8177000480740ad80021a9a04ec0010e0101ee23289e480471734011406fa7d626aa028c90d1399008e2f180228037006c4dc40238bbe008c04e80470b8227a4037807b144d008e2ef804713d2000401180470b8202744f58531072a017c2f080ad225621bc39a911d1a521c04205919f075a126c02883f3187a2222056c9df13ba27344ed89e513a6105c1bb409d808e020c00080230a6244f42e08bbd008e16ac2f085df13d227ac1ca89df13b227744ed89cd13ca1abc35e83770f4a104c05d89b88047178c2ed80470b56008c041c9e900de27aa03dc8e1144a27ec50a81f7141d015e35f86648047017c011851908ce0104661402380f60e543198023144e2f1c4fc8a13143e288c50689d50a26129435586b70b2221d483794130f2626f49f589b4804701ec1ca8633282e178402883f311c24fac011912b1372006c5db402393b211bc02b88cd20da008c4ef407b8002017c03d851908ce47fc661407b93d218cc2f0805107d201ec236829108c61bfc39a83391fa20f0203dc3bf072a26648bd84630d361a9414d829d12b6046a02bc8e31122280a028c9df13ba276424989e2809f0a341878af7224d0136194838c8093049c0b540478bea177c0d64041800205848128700807b17d40d640239e12277200dc41913a5005e34583ca801b05142c7400984b201ea003c2e1040100162d880c08003494400280ad0002005c65640058202000600680070002110c30f86210c4a0124002806900aa015c08e8009199a2f44668899d134649541138289134e16f447e4009800a001c30f86210036002447d89010ca623f2004c00500aa001c08e80010886003402486f519262f842a380230036188430f809d007a26dc11e84bd00a6002402b81a303be00740f3403d80ca015c02a80210002188404180b50b7613345f18bef0c7a23f200dc00500a60024003811d00ae015400680010886321c6bf8145003612f44db823d0081006e002800700921bd40068c9317c2151c011811d00ca008400080b517fe006c26688f28047001c08e8057188e014c0048055008e0034000803d1906341c6bd8d8d028a0974219863d08d21e02002c00d0002110c18280048037001c0d181a1003a2fa2002c01b000a01240038023189e0134063804f17ba06ac00e8cb4809f17fc0d08bf28047003406186510d2a489c6bc8a1105124bfc36d401b815a003406180050092008c66880ad01aa09dc30f80070c42127495d8001000a331426392990092003434f86fd0dea006ca2082c5135a089400e83648047003400080510fc6361c26385ff13e1006e00b869d244e013c05c828904250016006800108860c1400680ad018600346c28163004636346668049000e000430f8621003648fc6bd80050a0613245fd821d258e033c4b48a03140a194c5004005800210cc0068d851b1a122c0028449105620bc428879b0a1213ac61981cf258e328c0e38bfa803700346c28d8d00021a5400d86db009a13245fd821d17a616a2026c00716c6187c3108b890ca62e2a011c00d199a00140038001007a110c30f86212532005c24e80d51a2e4aec138825504ee34d46838151009a045c7618fb101de51641668023088e33ba08bc00d000211fc91f8d7a81df0034683804d1a2e000401e8ec31f620a84a2c9155004503560039460819f0034003801d0b51031e177800713ed02b600688a08107001c30f8621130225fc329897c809301249288051800e1a5494c86dc809f00346bc800108860c1434a919701e6005c36d40498c2a0036003800d00d61eaa00dc0071435005e003945a801b494465f800d000e463403e902f197e001c00d8fe3231a01f494c800d1936005c472804f0092056c4f040498dfa187c312916700920d92027c06113c101267f180071d064de49f4401b997e0034003918d00fa40bc94c801d04cd005e0069227045900564f3877113c1003630685cf0c1e003400a8c9b0396006a006c015001a17d42d586950092167c64d80170dae013c65f918102b2001c37e81bd092e01e403e811f1b6201441b2404f997e46040ac80070dfa07d492881bd00fa36c41b28007037a125c03c804f00a309e474183f31e320c62027c0090002110c6a29457183a35043658c6e802f056408186950592490c02786d7000e1a5437d86210c4a06f424b85631516005a027d27d03ea0a843128623006a020c0678007009e1ca45bb885907ea2c22027c001088635145f49457228d012600a800d02b649442d580070df606f424b85630bc2176c0038621002f27744f289df13ce03544ed4015801a326c9138007015a1a7c37e83e502ad00362fa80070092326c65f8051001a07440ac81cb0d2a1da400b80070df651341bf86d70f56125c2b181ad17da03bc64a800713ee15e4262400d800e012464d8cbf00a2013ca1f80cf0bea000434a86fb00360024a268abd02d21b5c3d584970ac6031c0d681d90242054c0aa81ed0f961eb4096800d002a03f464f879d17b103be3b589e8818f001c02887c3024a117c056c5e3002e27a4037c76b13cd006e34e869f0035014613c91788093173434a801197a61b72003c0070002110c182801100a2012458d8065004202b434e857f158e23e447a88f30a06313c6c240078092001c34a84350db9012600386f50092183c64940498022) (ReplayFast.packedGroup 6 0x362070c73b0c1a174401180d9807a23c2015c26d005503362f781e2817b1d0c82b40b982c220fa05ac231035902ae4b6921904e64ee2052c1b726ad025e00e800e812b1b0c3319432812741bc7a94029828e468c1d04017a04e0fca007c061047e005c0e281b9038606fc01480b5014a003c2f58fe30bde17548d7801f180640bc0af908706cd003e97680a1017202f4007902302ca0252007c0bd20924bb4050810921e242ec3bb824b0156003c078812d0d361b0c8ec888e801f024c04b81931dc23a74717800f1db502f608490f12412300c817815f06da44bc111821922ce1ddc08940b9821243c405c8c03205e057c1b6912f044608648b383a481734bb4050810921e2412405c816507760bb419482c721b64bd4605836122361a8c95d87af12e902e6811824b0551029600b823f014902d600b823f016a059401492ed07764de409540b5802e45640148061038a06e487881c3047e3f8c1f980b902be40bc05a85d50392033205cc029002e06e411f81b5040e175405ac5eb27d1025e6f88db71b2a003c6f540939bee064c7734029802e06fc0e181b9038a08fc03080a125da0294014809101260ec404a4093802e071403081b9037e08fc0e1802925da024405280a101260d9c0af809585da24b41634093802e071440c8061037243c40df91d5047e070c01481090eee4bb4048904901f602ac05280a10dfe024c0af82ed0595024e11f801725da018404881c50372070c0df802923aa412407d881921e204241548777014a02847f1809305da3a0416785b88127059c39a4091a412300c39a4029a5da00a49048c03205e057c02dc8cb0cde1cda014d0f11fc60fcc8ac92ed23aa206402d80290eee38040868d3d1dd60d540ca8f870baa166c04e405ba5da1b2485c8fdf0cce50aa014c029005709ac02d402987e60aa200bc23f00c201c40498017266e02e403a8029014e07f4015823f1fc6024c00b9337005231840e4809507e6025c7988f8f0bde18240f9402b8126005c99b8029014e02dc04880d88053024c00b80b900ea01dc03c80b7011e00a4015802d266e4bfc04a92c7047e01c47f180610baa166c3a485e90bce17ac0f68473027e0734070824f2811005e0498095047e01c47f1806110ce005c2ea83a30b36167405a87490bd2179c2f581ed023a00b401480e10e2a04fc03e815d2479005e04992c7047e01c400b80a7017a047473a86c9061e50048d484290bf102f611f80710126005c05381fb054a025c03081ed06520ea4894852f1a861cdc10c8c8c812f024c04a92c70862029c152823f00e201840ed87150abe487404e401780c208fc038886701260254963925d1fc607440e59197033204248ea8079062e412400b8409017a0aa40878777012d043e3a485e90bce20042d185a508f2038c2208169111102f68cb807903a2025492e88e108de025c2f485e71002168c2d2847901c6110429c8c7b07f5025e0e48aed07f50256030820f0ae5024e11f80711fc6018404980972692083c04a85d5069207440e588192816475406e83fd0481025e049823f00e23f8c03080bd0baa072404b8349033e07440e58e11103247541f988e1224e11ba05ec093047e01c47f185e70bd604ec05e83f311c2449c09b83a3021d04de030834903a2072ca0591d508dd025e04b8093047e01c47f180610baa07241a489ed199e07440e5810310323cdc8ea818307e6238404c811d08dd025e11f80711fc6018419584632692083c14d80950baa07241a48ddf03a2073c0e58f371c6e475475591b51e2e0de416d8a290146298204ac23f0bce04ec0be8045021e0d22049c23f1fc6024c2ea83a30bce04ec29b81bb0089024e049823f00e23f8c03083491e6207440e781cb1422025440c91d50452179c11d80bc812708fc0388061047a0d244f681d1039e072c8ea82290126179c09b80bd0aca2b02049c81902063f8c0e4802f030635447c389af012e026440c87770d92024c17e821706260c4412786351582212c0e6422980c2475440c8fe306560f7c14b921502fa46d40e482291eca3e1c75e837914d2299c3b68a62847f0184023c157227e011a11ecfe30baa0e8c2f38137055618140224137827608f42cf8537026d08f62ed85e7008a182446a423b8b7a43b205ac7490b3601840f685e70b3e17ac2ce85e9041e047411d80e1016a01d4109809c8477176c2f380450b3e043c09d423383ae42ba118c061255e02f2116c2930a0d089e4eb8318844b183410e41178a46045a10ec5cf004504a636281fb277d013e205804f0819046639a835102510006000811881b3000406c421780020cca0fdc00103f5084e000831c80e3000403840638002018a009c0010025048e0008122842300042d9420d80020922100c001080507fe000893883fb000422941f78002201a0fac00115dd074e00081d283db00048f240c5800203120f3c00115f1071e00084ee837b000462c410b8002042a0d5c00115e1068e000936c82ff0004564416b80022ae20b4c00103fd058600084c282b7000426b4159800213e20aac0010561054e000911e825b00049a6412980021482090c0011009047e0008ffc823b00049d5411b8002402a08bc00120f9044600092b4820b0004088410180024712077c00122450356000913c819f000444d40c7800222b2061c0010209))) (q (q (ReplayFast.packedGroup 6 0x6d4103400983aa0764005903900c241d401482bf19a6070c0ab801d0e4600242f6857719de0b340068efd1abe3b041248f591eea01fc7ce835f06b2097c0238f7c801b002c6778029003a15dc81c81d9057e0ae404580eb258e003466183b106a207f403480c105e2056c0d6849e801b0cf4005903900520afc186835f0069002603081d90052002c81c907502ae00748ea81c300121d1c3a48d5f12621dda004c1d9001640e40148061016a41d40ab801d0e46070c19e82bf05720a840ac8cef059a01fc0048e9f1d563acc0c281e103be393c0bb800c8013002c81c802905724b1c0ac8cef059a076403080eb016a41d40ab801d03860afc669800906be07f465980390076097c76b8f0f030a39e201dc47d009640e4150803b028a0b5a01dc47d00960a8473881431e8203a41814009801640e401482b902b233bc0ec8061016a41d40ab801d0e46070c19e82bf19a61f6c0048ee310663dba004c00b207200a415f8cd30fb60b3415c82a10012051c395817703c23b42004c04b059a40e415092c71e4e3d440a281e1007600241818f6108fa0bc4080815b202e12047c0407f867a002c81c8029057e07641508f371d8209247ba814503c20d7c0bb8f7c80d34cb417a80690d2e027201acca51a3232143958d3680571ddc6af4029805600a4005903903b2456c0e181d51da23cdc7988eab0786028c01a82f11e2e0de45614035a0724b1c030915b0146037c0e182a5014e0494077402b80c200a4005903903b2456c963808b03ba2e6c152802b02ae028c068807f0da204ac25580df024a00d206fd04905d24cb203fc00b207207648ad80290056028c0ee82a5258e01fc2f980e30a5e3f1203fd039258e03ac093851900fe06ea051ca1d0eed01fe03f8575024100ae77e81891f0d00a60ea800b207207648ad806123aa070c0ab8070801b0d7c75c400b83b200a40e18ed1048201841a4835f1dd205441b18ed704c2372c06f833d1dfa00ac1cf881b21221f3c0f585f503aa007474f91d50016469c006856701463c0c4e28acc80570dcc0ea8e9e80170cf41c9814702661ef440e9003073e0abc771800b1dba0ba4015400b84b609841328edd1dae002c771402983b200a2023c0fd028e151c09787bf10da011c06083730cae3e5a0c3cf6b07c63b041ba8f7c808f0cf407e92ef0e46011c00e4029805238440c381c31e6d00a6030824103860d241af802904af177c661801c805309040e181d506920d7c175833d016a17d400e872301ee182475580fd06e600a2120c1c3034d021e04387972355021e02580370c3a186c04380fd0ef506769fa819d03523ca20cdc2410312066c72d425583a2317a0ddc1bb051a0b1c16180b1043e014a03dc07b13b508b6228822c837b1d1425486c7187e09540de8406848f1b1c1238c3e84ab0e3c44a404d809a39142ff8e34849f17c44f5424d907a06b203ec23b00fa088a125c52b225509264ae909f068d0906765818f1cd508f6863806081df019407741938a32330c020857c800b00140c94113800a044a116c0050459045e0028116843b001410e4225800a089211dc00504fd079600281e48463001415d4063800a018a0f7c00503dd08a600287a08447001461841fd800a3012071c00501c507d60028c4283e7001462641cd800a30f20ddc005061506de0028a988363001453741af800a220a0d6c00510a5067e002884e8243001441b40f9800a0482070c0051001036600287f2812700143f44081800a1f72035c0050fb101a6002852280cf00143dc4065800a1ec202ac0050f5d00d6002803480a70014040404d8bf617dc7194027804e28ec0d7402786023a92012c0050a7604944d4402183022e9a00cc0cf0ba90016002874d00320384029401992f2206420993790bc6001447880cd084e17ac2f785bd12662524490895107ea01ca002c971209a1d64032806700d20154035801901f24f942e988f100aa08fc7f1801d0ae20114030804d080a0fa401085ab004a104c013829f085e00140cf895101b2091449a8093126d009e4788fe3047e00742b887450042009c0d684bb0be61b1405641ad91e2015411f8fe3003a15c40228061009a0fa42d585f1000a067c49980d912a1067e478893d132e01cc4c9400591e224744978005124d03e6033806501f101560d888f080a725c43b68958809b0154029804c829f0a040a7404d875201320a5c71f102500c62358b32805b009c016803100660a7c0a541998ee22b6a0c9c7e9013905ce192871b18e905be5b58aaf07322b5a0b4c9e113d6059e3b789e682c3146420a41198aee04620a5c745024104ee24691be826f0cf4030412d84d20a8a082c10526dd04ae07790388227190c19b410fa79e2d72084c061138100160b78005048a1ba4378906f0aa61a4434493de81b3105c38d824520de154c348868910520f3a01ec16f0b62494a011c5df0bc604240b980d90cee19e462a85d100be00f42bf810d021e07bc011410f8042019447588fd11ea241447b8ff50f4a4fac4dc410d89521b1c61f811103ea485a084c5e30b9a15fc8de91b126ce3eb40b98c550ba2042402a8571007a49bc47588fd11ea24144dc87a511ed04262bf8fad01b219dc33c81ee81f70384011c0230c29038611f88f081b31b7c1f780e109c203cc06c873102961cca06cc5d10ae2) (ReplayFast.packedGroup 6 0x1d1436a902f034601b205ec0471fc6412c03980ab027901ce3a2807281731ddc36481f5222102ae03a8819008e17bc3a293790216315403b930504a23f8c82686c50356412c06680430eb200b480685d301de0cf405585370e5e053404f40ab80061cd41af844a813f000c3a685370e5e034c179877504b6055a016c0630eb2011c3a2801b1fc61d7c826904b0e8a00b42f9807399861464040406d83ea24643d9402d9fc6100462a875f00b2412c32185ed03c601cc03d8431005a11dc0364095987e21ac123406d8eb20164825874500da021c61f80bf11ce14ac065941901b20272043c64303fa06b4399407b80da190c0fa824d0f8101ce3218fe308023154209846f027207d4036c3b11995018e001904b0311011e03080028037092c0f640038036018c4ee89c10a32000c023406380c64ea4825801b1382018c209913f13c227ac0a1806d02cd018e826806313bd01b602c8745116619bc07e406380c601cc825806d13c101ce82589e120de091440c89ea80c7412c4f08063036a0914837806d9ea63d144ec4063a09a277c4f5801b138244fc02c851313a617c4217842d13b626e44e687590b563b4c43c90ad002e30a202cc01b047a431c4e040478e8a0272020c3510e6900f660186de8043057408540078ee2001c01080410bde17c401e8c29104e41bc4f38b3f169a0454104403d804200f40cc404180421dc468e4021800e00f4145874d0f3e20642f884130bde17ac010805900820fd43aa89db13c62774360804680b32b4c5aa89df064a3f9a020c5ef00b20104567807313b5016637386c10416129c56b8b49017a0c9439085130e9e1a02020c5ef0be22cd2003c76d077e1d3447082cd077e00f43bb876d12ee25cc56f877105161cf46148825104642b481f90ab118e001c5ba86bb04721c7c20f82dd0b4e052c16f880d04ca121406d814722da04b4384881b00820e9a003c09f0bea1d343618409000e25845b787910b5e464408f8b5c8083203c18f86bb051608e438f841f05ba43cc2d3814b101a0b7ca0a8265072e03fc06d854d090a3e3201ed37900821db42fa874d27d22d7402f85af00b22d444f58061007a07b41d488b322561944337852f206a43a202cc76d0e9a17d49f4805f13d601840f68555225501063b693790e9227ac030851b03d9006e02c833d010e0cf4030904d0366006c4ed85ed209601044ec89e10366006c4ed809513d6277c39f833d13ba08ac289871910ea21cc837824508263f8c03d80d11cea101c05580632776273403689e280f731544f286c700a226e40898961198e278c4d586ab029d01060d9801b13b60cf47f18c550379006e4ef84e7067a1d1400d837d1da627742888f450aee330c9e6804104fa0d2c1ce401ba09602544f589e110ea41bc28590ab048a01ec4ee801b18aa279200dc413012a27ac2bb87311a5219444f188b506a608bc4d590dd2292006a03dc6bd09ce412c4f087190486315403d4095878a02543ac85ab026e274c4ef831f0be24c144ed89b90516409c05c887510f218ec85590ad078e104c85785ef13ca18a44ee40b98be227444ed4095878a0cf4101408780c2279a02cc169078a0cf40cd8169067a0184383872320960c7c02c82a1050a0fac2f881bb01724de44ed89dd0e2615a404389e51032025420985eb078e0674411851310ba221c375904302de4eda043d04b0e4602e418f8743067a01843838087036b41344ef40878a261c4c30c88610845016619e8061209627840dd833d0e0e05a418f80610e4627743898569209a1d642f88fe313be16ac2e9937913b64ff41f48513130e276407783b51722273402c81b500f624242818be510fa08cc63680870c1506ee2f78169867a0184391904b02d106d63a090851e0a1644566868d0bb9067603089de833701844e9418d84fa4b6a0c4c01d1fc5061e21f8df0830b0d74865820482ef0cac853416582224b5a040c3510139005600a85d480d701ac04081d11c150206195874b01020272035c32b0e9601ac04e41638be6063440c415b824a14e40d8415986ce0dac13a81fd25b5050e4f581431399014602889ea80834f340a9857708ea010410a40b996c602e40668b6681731d7c8c787451fc627840f18061080202e2023c617008d055e1d3909111ad03ae0758b5c82a302742978736828b08940384029804e294c2ff8028806300c45984143882e274a097c12f03e205140974133835a1b7a025c04b140d03ee2d5875901f604cc0a1857f01ea05160b282228287050c36f86770cf207ba0a1c57f0b561852099cf5d0b5619dc33c875903de03ea097c21d0c2903ee2bf80fa82531dac4d9404d809a31da090c15306b215f2086c05f021900562e389df02420f142e989e90252173400a412b8ee2279a094c1290bde048609089ea825304a409085d30b562774095889d14120df483788c523c21e44510412b93ba144c09588bb210a3b4c4ed412b87e61e443cf89e28253093c090c5d313d21734080c76d13c103f689580b511b100862fa802081df1d1c09440eb84422d6a074c74703f5037e0cd8340818306741fd40b582c60842053c52f0419028e25591da8117178c066407f8df2084a034c28f0689014e0628af4808f1d0424c403b838e2e8201cc8cb0cde1cca01ac5830b0a014a014c3e3030d003682782008017)) (q (ReplayFast.packedGroup 6 0x14ec615400d820e057c81780610012018c0368097001e1d242f585e90bce086c1b18359024a14ec0268015014200c405a847900d207ca004c009006608fc0834009847e00cc031800d006e1c54038800903b6011c2f9810d006e003400480630e2a00cc0ed80470be61b1c008800e808f0184019806318c2083c9f58430801300cc96380091afa036201bc07100be064a006c5ef0d8a1d1c019806100e2206421781110d8a1d1c00680e9016d00360318c5509ee04bc0a480c3001a4cb40d7403380c200dc1a4835f047e00cc0428050806708fc030803706920d7c0199367008e17cc7e281410039011e661810e806f08fc01991b103d100ce11f806100a60d241af804700660074042803106b2018c0268fe9006d02160898734809b199c0a8403781aa014c030812700c6011c1a48037006600740908125027e076c018843107a60d7c1b18359019e17cc0f181b7042e1ce407b85390097182426580aa806f02f42ed85eb0bce078c2dd80aa8067014c030834906c6011c01b80bd012e4eec0628032806f08fc029806106920d7c175831b04ca03541b1806301fa078c38a804b009a05d401b404d808e03141a44037826a035c07b8139009a123409d8605006e02143c7899127c63b443cd91770a0602a207ec05300c20d241af825680a708fc029403180620182029c05300c2025c0df800f06c64eec07e857702c103f60e2881902be40bc488405382be01842ed85e7205e014c04b800f06c64eec019c1e525a240ec019869918b903560048061017a03fc96840bd847e02f2057c191025a065c0d48e5a808f011c5fe405580da042c057805480c708fc031406f8caa0342031c06308420184037801d075222dc06a81cb0451018e0378061016a018c02b406f80c201bc8a280fb847e015a037c23f00de023e02f805680df015c030912902fe44aa02bc01b00a31b1408f876880634e0c027402383ee07d4a154007811e01bc08085db0046001c4ef402382862772003c00700a2015c4d5820f13821c2c148802300de1c6428989d91e123e9443983e910ba41544e680310299015e003806f010604a2028c14b0286001c07d802300a20a842ed874b13ba277c4ec89cd1e12115c210906f13c603f446281090f2101462ed806f06de1c6c0a5802301f6015c358814300de1d7c4ee89df13b2276c2898f091faa21cc209805110ba1b24309814d917a279202bc5db0296008c037871b06de050c003875f0ee627744ef89d913c6144c784870910e641bc7d2885d11a60fa40849349117a26e402880568297279c3b5806e828701bc2ef810080df27ac03783c513d5029e362816a8117022c032821926f9022e26f822d0159020e1078061014e020c016c5f50115000e001802c80f333d423c8079158d05062978734827b018400340eb827a17d41e280ea827b26e411f8a7c8273156c70b4097847e025a02ec51f00b904de397818c81471474051410987f2042208ac1150a8504be9ec90cb0e6504b60c88e93031e3bf2095c3c5003500f6308803d0e5e0714091c8190035000e2da8002823f029c0e28070814f029c4f04007800e020c037c00713ce022c3b8808e800f274c08f89b900de2784003808e80c7018c1d48cc2823f023c03789e10eda4c144f54067825e1cbc1d7858700ce1b7a037c5e10046276404789db0d5e177c4ee80fb13a6115c4f186170e1201bc1f480170bb6277c1be88750a16197c99989b880df1abc7d2875713be230c45d85d91f0627ac4dc86bd26be01ba08ac32f065a024c21b81ae814f04ac047405d865e0172052c0a520e9014e08a807902be014c308858a80a714bc0af805f0186048c0f6813f023e14bc08a853701e214e4272857f00be027439780c501ea014c053832d002e03b407a8c350cce4bcc0fc80bd06f5047e08a80f50dbd0456308927081572ca4055876d1665044e3a380c4821f17bc00d410ba40201b207fc5a1033d00c639e910a8007000c018401980060062027c003009d03be00190c28107000c04140e78006039a075c003046903760018b9481b3000c0c040d38006315a068c0031811032e0018bc0817b000c50840b98006072205ac003081902ae0018b30813f000c56e409580062a12047c00313d1021e0018b0a80f7000c5bd407580061042036c0030ba9018e8958063043e0ca40678035198e4de42f94063a2560ea4194836900be02d202cc92d011e3db2023c047191606545ef4047831606845ed402d800603aa00dc00327d1005600a832b019d0056001874b0656054c9ab85ab002a17549c181e3069e006c0018c55005a30bc5a1402d8d8e025200dd1e10006006c0878003022a41bc462802d16f62dbc527870926a900b6001876d01ba091200dc003169e1db45a8400380061c8c03140038006412c0c4801b00da00b402381ad2019011e02c930526c500b63a28059003601b4362800d0086011c03e8fe30eb2413440c81ab18aa00b419e81710cf206b40a0930526f2094404f406da0964134023801b00e601b448840738aee01f2036c0470036413482585f300b2021c03d93628037011c7f1840118aa1d64825874500f201d4055801b00e6078c036807f017a07d4817843111ce14ac04e407f80ea01e420980b880db011c7f180730e8a1d6400d80ab00ea01e420086ff00fe07fc05e904d2096) (q (ReplayFast.packedGroup 6 0x1b436381cf066a258427f80c5001208fc0258b128003000c0dc800500060004576800d047e179c2cf800f0016038c29c8fa2801708fc00680050006000457685e7008a16942cf81d10e92018c05a811d0eee317c006823f0006073c0e5800500022bb42f3859f001617a409e874901f64adc1ac804d0112271c00780b5016206b403185a5023a1ddc04680b306c612f402281d10a7200442de8ec11c863df47ac8f751f3e3e540a380db04c50046006800302da018c04a807b010e05cc04f400f847e0034002800300022bb42f380450bd216942cf8749011a03ec09e8063232e4cdc0078077023a0d6495b8777009a095403c8251265a056a000c003000a040c005800d047e03ec09e806300021d240bd8011037207440e781cb0bce167c2d28045002602d4027835906c64adc3bb804d011201a40d881af01c2094c22781cd030e0d340d0802701cd004e00180010b4a167c006823f0bce06e400280e3001e14e427140118bd2000600180050206060c04c800d047e018c00884e10172004c0e8800f016a013c01580008027004c11f800d003603ea009c003000a040c0c180990022138495b800e8023000c0178005047e04f4012806c800b00340018063037207440028011002600543648777020a069200ac1a30005004e02f80fa802303ec02f8063001a08fc00181d1039e02d473a8777027a00441a88005037204144108019018e08da002c00d047e000c0e581cf03a206e409e80110016018c3a4817b0b46259c2d28013026e020400280c1001e32040118776802708fc2f38045000606e40e881cb039e259c259401180221cd407d4011800606e407d80130aee0114001800b00c626ec05a80dd027a004404685c301a2469415c86f90dfe0cbc04980f9033e320408e81c70eee10c467786c312ce11e412980a3069a00a4073401181f615dc00a80030b3e004200ac013016a000c03181d1039e208473a87768027000c0098015037227b200ac13d06ce1bfc001808d022a003a009c13d06ce003c07d85770df2000c2e381050023034c2f9400d814e000a005c0fb0b0a002407d813d0762000c0e58048801306e4001c23f002635f400a80610016000c00b8009058a0d7400e4009802e0054005800d00c20294008800900c6007c0378431024646b4020401d8006023c009811b001a015c021801b998617ca00bc0150016003400182c701e246b402b91b30e6900560068c0324121cd402b4013801a0184050801301ea482411d809680270024005800d00c202940318011002a01b42f5843100261ddc00181d31072028404782c5043230d405685e70d8601140e181bf08f2026c02e81b10a6a04c200ac013001a005405c80430016003403080a50022002403184310eee0b4a00ac0130016003403080a50022002403185eb0bce10c43bb804501ca482461a92d08027003407891ad23661cd404b4011801a000c364800b061e070c0e282f8801b01c4006806100160c5418b803500f900360388011001600240318c3f003e10f40309357265a00b43bb843101be092400681190aee0152008d3eb00150036022801f00164d5c031802d0eee10c467781db00be018c01088e680170024005800d0022018411f80b5078a004c00a81a68027002c00180128023002c001801100270714065401180220184005800901e603bc195933b044d0046030800b016a00443a5832b02a50046008823f008a004c03184b3026e1b7a009c23f008a01840058013016a0cac00180cb059a0044004903900c60da41358009064217f430481d70645004e030800b016a4e0c07540118016003411f8061016a0f1400a400d801602d41e2823f0035002e11f80570012002c0e082a52072000c0309109047e018c00683af0762017c00886df026604dc333803f070e0334a04807f0862037a008c013262a4d3a006c00900c20db4399866f0ce5002e11f806100124bb4005800d01e246b48d9805a801b010c001806122120044364800b047e4bb403080030012018c01c803d180646cc1ca80ed070e0bda005c23f0006018488480170012018c00d90a70e8e17ac362832f065a059400580ad00ca01b2001c009001a000c02c81c08007007403a8059001a000c00481a7044a007405a83d31032005200ec00d0d4a1a6c35180bb023a007415c82b3003e00b6004806308621ddc48f401d801a00240e082b5056e2222008c00900c610c400b83a4801b000c00486a50d36004405d813d001a0244496401180c2003400880b5052e02fc4964011801a0044601892c80234bb401c400d80ce184439a40038d4a1a6c351800900c6003400180310066020c1478293023a04f43bb802d0bd64e7c2f7803b235e0074853836d02aa0044118401d805a0072019c0310d3613ec004803300ea02d41eb8297044e24b2019c031006603d44964033806200240318061214e1bfc11f8097195a4e7c976836d060e303a018c059001205140d3400d801a015a008c32f0d361a8c045806c801b0024031802d001a00441ee8061215205dc8b99353054a056410e4011805a1a6c031843105c61b72006c06307a610c414680b48007048c0048225015e092401686a50d361a8c2ed81f103ce0b4c2708002801300241128009001a051403085370e6a00240a2853306aa017c04e400d801a041c0af902f0012) (ReplayFast.packedGroup 2 0x380610002083c000823f0256000400181790656018c03583db07aa001408b8073198615dc03b8395030a1b2418980c8800b0024000823f000605f43a5806b07b6058c08d806d066a12cc00083c5047e000c0be874b00d60f6c0b1811b266e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33783 : (runProg 6 (evenMask 217) (s33783,get4 s33783 0) p33783).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z207 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z208 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z297 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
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
  have Z371 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z377 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z734 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z737 := (m.upC 14 1 [15, 10, 30] (by decide))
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
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5968 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6008 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6012 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6032 := (m.poolC false [6, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6048 := (m.poolC false [6, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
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
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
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
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6608 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  intro h32 h64 h78 h79 h96 h104 h106 h111 h118 h120 h122 h123
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u42 := (R u106 Z2136 106)
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33783 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3547,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),(R Z4853 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1533,Z6030,Z1533,Z1533⟩,⟨(R u64 Z2470 64),Z6839,(R u64 Z2470 64),(R u64 Z2470 64)⟩⟩,⟨⟨(R u68 Z174 68),Z3763,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u53 Z1027 53),(R (R Z5242 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1825 4),Z6216,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2723 53),Z7109,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4040 u78 78),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1203 u32 32),(R (R Z5513 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2031,(R Z6426 u104 104),Z2031,Z2031⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),(R Z7384 u104 104),(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z645,Z4504,Z645,Z645⟩,⟨Z1368,Z5661,Z1368,Z1368⟩,⟨(R u106 Z2281 106),(R Z6654 u104 104),(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨Z3323,(R Z7719 u104 104),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3591,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z903,(R Z4893 u78 78),Z903,Z903⟩,⟨(R u79 Z1591 79),Z6068,(R u79 Z1591 79),(R u79 Z1591 79)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6902,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z243,Z3808,Z243,Z243⟩,⟨Z1076,(R (R Z5327 u32 32) u96 96),Z1076,Z1076⟩,⟨Z1871,Z6274,Z1871,Z1871⟩,⟨(R u117 Z2749 117),Z7189,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z466 u42 42),(R (R Z4320 u32 32) u96 96),(R Z466 u42 42),(R Z466 u42 42)⟩,⟨(R u57 Z1244 57),Z5586,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2121 121),Z6496,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z3015 57),Z7435,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z667,Z4672,Z667,Z667⟩,⟨(R Z1417 u32 32),Z5735,(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R u111 Z2332 111),Z6735,(R u111 Z2332 111),(R u111 Z2332 111)⟩,⟨Z3384,Z7799,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3672,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z950,(R (R Z5118 u32 32) u96 96),Z950,Z950⟩,⟨Z1706,Z6114,Z1706,Z1706⟩,⟨Z2635,Z6997,Z2635,Z2635⟩⟩,⟨⟨(R Z302 u15 15),Z3876,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1119,Z5416,Z1119,Z1119⟩,⟨Z1929,Z6322,Z1929,Z1929⟩,⟨(R u53 Z2822 53),Z7261,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z546,(R (R Z4424 u32 32) u96 96),Z546,Z546⟩,⟨Z1299,(R (R Z5606 u32 32) u96 96),Z1299,Z1299⟩,⟨(R (R u106 Z2186 106) u122 122),Z6542,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7475 u104 104),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u79 Z739 79),(R (R (R Z4786 u32 32) u78 78) u96 96),(R u79 Z739 79),(R u79 Z739 79)⟩,⟨Z1448,Z5845,Z1448,Z1448⟩,⟨(R u106 Z2375 106),Z6768,(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3441⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3722,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u4 Z984 4),Z5210,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1770,Z6170,Z1770,Z1770⟩,⟨(R Z2692 u56 56),Z7064,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u4 Z346 4),Z3970,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1156,Z5452,Z1156,Z1156⟩,⟨(R (R Z1974 u104 104) u118 118),Z6374,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z2916 57),Z7334,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4448 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1328,(R (R Z5633 u32 32) u96 96),Z1328,Z1328⟩,⟨(R u111 Z2233 111),Z6594,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u64 Z3216 64),Z7584,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨Z773,(R (R (R Z4831 u32 32) u78 78) u96 96),Z773,Z773⟩,⟨Z1496,Z5974,Z1496,Z1496⟩,⟨(R u111 (R u79 Z2436 79) 111),Z6793,(R u111 (R u79 Z2436 79) 111),(R u111 (R u79 Z2436 79) 111)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3566,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z873,(R Z4858 u78 78),Z873,Z873⟩,⟨(R Z1548 u96 96),Z6038,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u64 Z2474 64),Z6844,(R u64 Z2474 64),(R u64 Z2474 64)⟩⟩,⟨⟨(R u1 Z186 1),Z3780,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u53 Z1036 53),Z5261,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u4 Z1833 4),Z6234,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2728 53),(R Z7131 u104 104),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4138 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1208 u32 32) u56 56),(R (R Z5518 u32 32) u96 96),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2053 u56 56),Z6442,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z2951 57),Z7401,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z655,Z4528,Z655,Z655⟩,⟨(R Z1389 u123 123),Z5687,(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2287,Z6674,Z2287,Z2287⟩,⟨Z3341,Z7744,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3596,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z914,Z5058,Z914,Z914⟩,⟨(R u79 Z1596 79),Z6076,(R u79 Z1596 79),(R u79 Z1596 79)⟩,⟨Z2576,Z6917,Z2576,Z2576⟩⟩,⟨⟨Z251,Z3833,Z251,Z251⟩,⟨Z1098,(R (R Z5343 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u117 Z1900 117),Z6294,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2758 53),Z7197,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R Z487 u78 78),Z4344,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u121 Z1265 121),(R (R Z5591 u32 32) u96 96),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u121 Z2128 121),Z6508,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u64 Z3071 64),Z7444,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z671,Z4708,Z671,Z671⟩,⟨Z1424,Z5750,Z1424,Z1424⟩,⟨Z2346,Z6739,Z2346,Z2346⟩,Z3390⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3682,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z961,(R (R Z5122 u32 32) u96 96),Z961,Z961⟩,⟨(R Z1734 u42 42),Z6134,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2660 u123 123),Z7027,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨(R u79 Z315 79),Z3880,(R u79 Z315 79),(R u79 Z315 79)⟩,⟨(R Z1127 u118 118),Z5428,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1937,Z6330,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2836 117) 120),Z7297,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4436 u32 32) u96 96),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1308,(R (R Z5619 u32 32) u96 96),Z1308,Z1308⟩,⟨Z2193,Z6550,Z2193,Z2193⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7492,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4797 u78 78),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1470,Z5856,Z1470,Z1470⟩,⟨(R u106 Z2380 106),Z6774,(R u106 Z2380 106),(R u106 Z2380 106)⟩,Z3458⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3729,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u4 Z990 4),Z5221,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1789,Z6182,Z1789,Z1789⟩,⟨(R u120 Z2698 120),Z7072,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z353 4),(R Z3988 u78 78),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1161,Z5481,Z1161,Z1161⟩,⟨Z1978,Z6382,Z1978,Z1978⟩,⟨(R u57 Z2921 57),Z7349,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4460 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R Z1338 u122 122),(R (R Z5638 u32 32) u96 96),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2248,(R Z6608 u104 104),Z2248,Z2248⟩,⟨(R (R Z3259 u123 123) u128 128),(R Z7599 u104 104),(R (R Z3259 u123 123) u128 128),(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R (R (R Z4836 u32 32) u78 78) u96 96),(R (R Z782 u15 15) u32 32),(R (R Z782 u15 15) u32 32)⟩,⟨Z1500,Z5990,Z1500,Z1500⟩,⟨(R u111 (R u79 Z2442 79) 111),Z6801,(R u111 (R u79 Z2442 79) 111),(R u111 (R u79 Z2442 79) 111)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3577,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R Z4876 u78 78),Z882,Z882⟩,⟨(R (R Z1552 u78 78) u96 96),Z6048,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u111 Z2487 111),Z6852,(R u111 Z2487 111),(R u111 Z2487 111)⟩⟩,⟨⟨(R u65 Z208 65),Z3787,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u117 Z1058 117),Z5296,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1838 4),Z6246,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2735 53),Z7140,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z431 65),Z4228,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u120 Z1215 120),Z5541,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2083,Z6466,Z2083,Z2083⟩,⟨(R u57 Z3001 57),Z7411,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z659,Z4616,Z659,Z659⟩,⟨(R Z1393 u123 123),Z5720,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R Z2316 u47 47),Z6718,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3355,Z7759,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3633,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z922,(R (R Z5075 u32 32) u96 96),Z922,Z922⟩,⟨(R Z1601 u96 96),Z6084,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨Z2602,Z6934,Z2602,Z2602⟩⟩,⟨⟨Z270,Z3854,Z270,Z270⟩,⟨Z1103,(R (R Z5347 u32 32) u96 96),Z1103,Z1103⟩,⟨(R u117 Z1909 117),Z6306,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2762 53),Z7223,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z517,(R (R Z4370 u32 32) u96 96),Z517,Z517⟩,⟨(R u121 Z1274 121),(R (R Z5596 u32 32) u96 96),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u106 Z2167 106),Z6514,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z7449,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨Z678,(R Z4761 u78 78),Z678,Z678⟩,⟨Z1436,Z5800,Z1436,Z1436⟩,⟨Z2352,Z6749,Z2352,Z2352⟩,Z3417⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3690,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z968,Z5141,Z968,Z968⟩,⟨(R u106 Z1743 106),Z6144,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2666,Z7053,Z2666,Z2666⟩⟩,⟨⟨(R u79 Z327 79),Z3884,(R u79 Z327 79),(R u79 Z327 79)⟩,⟨Z1135,(R (R Z5434 u32 32) u96 96),Z1135,Z1135⟩,⟨Z1948,Z6342,Z1948,Z1948⟩,⟨(R u117 Z2847 117),Z7303,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4440 u32 32) u96 96),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1315,(R (R Z5624 u32 32) u96 96),Z1315,Z1315⟩,⟨(R Z2212 u47 47),Z6556,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u64 Z3170 64),Z7518,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u111 (R u79 Z747 79) 111),(R Z4812 u78 78),(R u111 (R u79 Z747 79) 111),(R u111 (R u79 Z747 79) 111)⟩,⟨Z1474,Z5927,Z1474,Z1474⟩,⟨Z2388,Z6781,Z2388,Z2388⟩,Z3472⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3735,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R u68 Z1006 68),Z5232,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1808,Z6196,Z1808,Z1808⟩,⟨(R u120 Z2704 120),Z7078,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1174,Z5496,Z1174,Z1174⟩,⟨(R Z1998 u47 47),Z6406,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u57 Z2928 57),(R Z7356 u104 104),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z620 u15 15),(R (R Z4464 u32 32) u96 96),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1346,(R (R Z5644 u32 32) u96 96),Z1346,Z1346⟩,⟨(R Z2268 u42 42),Z6622,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u64 Z3276 64),Z7643,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u79 Z793 79),(R Z4842 u78 78),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1508,Z6004,Z1508,Z1508⟩,⟨(R u111 (R u79 Z2447 79) 111),Z6820,(R u111 (R u79 Z2447 79) 111),(R u111 (R u79 Z2447 79) 111)⟩,Z3533⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3583,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z895,(R Z4884 u78 78),Z895,Z895⟩,⟨Z1568,Z6058,Z1568,Z1568⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6886,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3800,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u117 Z1065 117),Z5311,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1859 68),Z6258,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2744 117),Z7173,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z452,Z4272,Z452,Z452⟩,⟨(R Z1229 u96 96),Z5570,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6480,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u57 Z3011 57),Z7424,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z663,Z4650,Z663,Z663⟩,⟨Z1398,Z5727,Z1398,Z1398⟩,⟨(R Z2321 u47 47),Z6727,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3373,(R Z7782 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3642,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z935,Z5113,Z935,Z935⟩,⟨(R u65 Z1692 65),Z6102,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2613,Z6950,Z2613,Z2613⟩⟩,⟨⟨(R Z280 u78 78),Z3868,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1110,Z5368,Z1110,Z1110⟩,⟨(R u117 Z1917 117),Z6314,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2818 53),Z7244,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u79 Z531 79),Z4396,(R u79 Z531 79),(R u79 Z531 79)⟩,⟨(R u121 Z1280 121),(R (R Z5601 u32 32) u96 96),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u106 Z2177 106),Z6526,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R (R Z3104 u122 122) u128 128),(R Z7462 u104 104),(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u111 (R u79 Z735 79) 111),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u111 (R u79 Z735 79) 111),(R u111 (R u79 Z735 79) 111)⟩,⟨Z1444,Z5821,Z1444,Z1444⟩,⟨Z2362,Z6760,Z2362,Z2362⟩,Z3425⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3696,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u4 Z976 4),Z5192,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u106 Z1752 106),Z6152,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2675,Z7058,Z2675,Z2675⟩⟩,⟨⟨(R u4 Z339 4),Z3891,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1143,(R (R Z5438 u32 32) u96 96),Z1143,Z1143⟩,⟨Z1959,Z6364,Z1959,Z1959⟩,⟨(R (R u120 (R Z2907 u118 118) 120) u128 128),Z7321,(R (R u120 (R Z2907 u118 118) 120) u128 128),(R (R u120 (R Z2907 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4444 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1320,(R (R Z5629 u32 32) u96 96),Z1320,Z1320⟩,⟨(R u111 Z2222 111),(R Z6578 u104 104),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R (R (R Z3205 u118 118) u122 122) u128 128),Z7535,(R (R (R Z3205 u118 118) u122 122) u128 128),(R (R (R Z3205 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R u111 (R u79 Z751 79) 111),(R (R (R Z4826 u32 32) u78 78) u96 96),(R u111 (R u79 Z751 79) 111),(R u111 (R u79 Z751 79) 111)⟩,⟨Z1479,Z5966,Z1479,Z1479⟩,⟨(R u111 Z2430 111),Z6785,(R u111 Z2430 111),(R u111 Z2430 111)⟩,Z3488⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3741,(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R u68 Z1013 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1816,Z6208,Z1816,Z1816⟩,⟨(R u120 Z2710 120),Z7091,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4024 u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1179,Z5507,Z1179,Z1179⟩,⟨(R u111 Z2018 111),Z6416,(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u121 Z2941 121),(R Z7364 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u79 Z639 79),(R (R Z4468 u32 32) u96 96),(R u79 Z639 79),(R u79 Z639 79)⟩,⟨Z1358,(R (R Z5651 u32 32) u96 96),Z1358,Z1358⟩,⟨Z2274,Z6636,Z2274,Z2274⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z7693,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨Z833,(R Z4847 u78 78),Z833,Z833⟩,⟨Z1518,Z6012,Z1518,Z1518⟩,⟨(R u64 Z2466 64),Z6832,(R u64 Z2466 64),(R u64 Z2466 64)⟩,Z3540⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3548,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u65 Z851 65),(R Z4854 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1535,Z6032,Z1535,Z1535⟩,⟨(R u64 Z2471 64),Z6841,(R u64 Z2471 64),(R u64 Z2471 64)⟩⟩,⟨⟨Z175,Z3775,Z175,Z175⟩,⟨(R u53 Z1030 53),(R (R Z5244 u32 32) u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u4 Z1827 4),Z6218,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2724 53),Z7114,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4044 u78 78),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1205 u56 56),(R (R Z5514 u32 32) u96 96),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2032,(R Z6428 u104 104),Z2032,Z2032⟩,⟨(R u57 Z2947 57),Z7388,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z650 u78 78),Z4508,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1372,Z5673,Z1372,Z1372⟩,⟨(R u106 Z2282 106),(R Z6656 u104 104),(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3331,Z7723,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z908,(R Z4896 u78 78),Z908,Z908⟩,⟨Z1592,Z6070,Z1592,Z1592⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6904,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z248,Z3809,Z248,Z248⟩,⟨Z1088,Z5338,Z1088,Z1088⟩,⟨(R u53 Z1874 53),Z6278,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2750 117),Z7191,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u106 Z470 106),Z4328,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u57 Z1245 57),(R (R Z5587 u32 32) u96 96),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u121 Z2123 121),Z6500,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3052,(R Z7438 u104 104),Z3052,Z3052⟩⟩,⟨⟨Z668,Z4676,Z668,Z668⟩,⟨Z1418,Z5736,Z1418,Z1418⟩,⟨(R u111 Z2334 111),Z6736,(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3385,(R Z7833 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3674,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z954,(R (R Z5119 u32 32) u96 96),Z954,Z954⟩,⟨Z1712,Z6118,Z1712,Z1712⟩,⟨Z2639,Z7005,Z2639,Z2639⟩⟩,⟨⟨(R Z303 u15 15),Z3877,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R Z1124 u118 118),(R (R Z5418 u32 32) u96 96),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1931,Z6324,Z1931,Z1931⟩,⟨(R u120 (R u117 Z2833 117) 120),Z7294,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4426 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1300,(R (R Z5607 u32 32) u96 96),Z1300,Z1300⟩,⟨(R (R u106 Z2187 106) u122 122),Z6544,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7479,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z740 79) 111),(R Z4787 u78 78),(R u111 (R u79 Z740 79) 111),(R u111 (R u79 Z740 79) 111)⟩,⟨Z1450,Z5846,Z1450,Z1450⟩,⟨Z2376,Z6769,Z2376,Z2376⟩,Z3446⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3725,(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R u4 Z986 4),Z5215,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1777,Z6174,Z1777,Z1777⟩,⟨(R u120 Z2693 120),Z7069,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u4 Z347 4),(R Z3982 u78 78),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1157,Z5463,Z1157,Z1157⟩,⟨(R Z1975 u118 118),Z6376,(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z2917 57),Z7339,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4450 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1331,(R (R Z5635 u32 32) u96 96),Z1331,Z1331⟩,⟨(R Z2239 u123 123),Z6602,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨(R u64 Z3220 64),Z7588,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R (R (R Z4832 u32 32) u78 78) u96 96),(R (R Z779 u15 15) u32 32),(R (R Z779 u15 15) u32 32)⟩,⟨Z1497,Z5978,Z1497,Z1497⟩,⟨(R u111 (R u79 Z2437 79) 111),Z6796,(R u111 (R u79 Z2437 79) 111),(R u111 (R u79 Z2437 79) 111)⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3568,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z875,(R Z4869 u78 78),Z875,Z875⟩,⟨(R (R Z1549 u78 78) u96 96),Z6042,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2476 u47 47),Z6848,(R Z2476 u47 47),(R Z2476 u47 47)⟩⟩,⟨⟨(R u65 Z202 65),Z3783,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u53 Z1038 53),Z5266,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1834 4),Z6236,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2729 53),Z7132,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4140 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1209,(R (R Z5519 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2054 u56 56),Z6454,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u57 Z2953 57),(R Z7405 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z656,Z4548,Z656,Z656⟩,⟨(R Z1390 u123 123),Z5688,(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2293,Z6682,Z2293,Z2293⟩,⟨Z3351,Z7750,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3606,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z915,(R (R Z5060 u32 32) u96 96),Z915,Z915⟩,⟨Z1597,(R Z6078 u104 104),Z1597,Z1597⟩,⟨Z2581,Z6919,Z2581,Z2581⟩⟩,⟨⟨Z257,Z3835,Z257,Z257⟩,⟨Z1100,(R (R Z5344 u32 32) u96 96),Z1100,Z1100⟩,⟨(R u117 Z1903 117),Z6298,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2759 53),Z7198,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z493,Z4352,Z493,Z493⟩,⟨(R u121 Z1268 121),(R (R Z5592 u32 32) u96 96),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2163 106),(R Z6510 u104 104),(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3072,Z7446,Z3072,Z3072⟩⟩,⟨⟨Z672,(R (R (R Z4755 u32 32) u78 78) u96 96),Z672,Z672⟩,⟨Z1429,Z5789,Z1429,Z1429⟩,⟨Z2348,(R Z6742 u104 104),Z2348,Z2348⟩,Z3412⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3683,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z964,(R (R Z5124 u32 32) u96 96),Z964,Z964⟩,⟨(R Z1736 u42 42),Z6136,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R Z2661 u123 123),Z7038,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨(R u79 Z316 79),Z3881,(R u79 Z316 79),(R u79 Z316 79)⟩,⟨(R Z1128 u118 118),Z5429,(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1939,Z6332,Z1939,Z1939⟩,⟨(R u117 Z2843 117),Z7298,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4437 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1310,(R (R Z5620 u32 32) u96 96),Z1310,Z1310⟩,⟨Z2198,Z6552,Z2198,Z2198⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7503,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z744 79) 111),(R Z4799 u78 78),(R u111 (R u79 Z744 79) 111),(R u111 (R u79 Z744 79) 111)⟩,⟨Z1471,Z5861,Z1471,Z1471⟩,⟨Z2382,Z6775,Z2382,Z2382⟩,Z3469⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3730,(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R u68 Z999 68),(R (R Z5222 u32 32) u96 96),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1797,Z6186,Z1797,Z1797⟩,⟨Z2700,Z7073,Z2700,Z2700⟩⟩,⟨⟨(R u68 Z361 68),(R Z3992 u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1163,Z5487,Z1163,Z1163⟩,⟨Z1984,Z6386,Z1984,Z1984⟩,⟨(R u57 Z2922 57),Z7353,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨Z595,(R (R Z4461 u32 32) u96 96),Z595,Z595⟩,⟨(R Z1339 u122 122),(R (R Z5640 u32 32) u96 96),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2264 u42 42),Z6610,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u64 Z3265 64),Z7601,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R (R (R Z4837 u32 32) u78 78) u96 96),(R (R Z783 u15 15) u32 32),(R (R Z783 u15 15) u32 32)⟩,⟨Z1505,Z5994,Z1505,Z1505⟩,⟨(R u111 (R u79 Z2443 79) 111),Z6809,(R u111 (R u79 Z2443 79) 111),(R u111 (R u79 Z2443 79) 111)⟩,Z3527⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3578,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z885,(R Z4881 u78 78),Z885,Z885⟩,⟨Z1553,Z6050,Z1553,Z1553⟩,⟨Z2493,(R Z6869 u104 104),Z2493,Z2493⟩⟩,⟨⟨(R u65 Z212 65),Z3789,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u117 Z1059 117),Z5297,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1848 68),Z6250,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2736 53),Z7141,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z436,Z4252,Z436,Z436⟩,⟨(R u120 Z1218 120),Z5552,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨(R u57 Z2095 57),(R Z6470 u104 104),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z3002 57),Z7412,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z660,Z4620,Z660,Z660⟩,⟨Z1394,Z5722,Z1394,Z1394⟩,⟨(R Z2318 u47 47),Z6719,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3357,Z7764,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3635,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z924,Z5086,Z924,Z924⟩,⟨(R u1 Z1663 1),Z6086,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2607 u118 118) u122 122),(R Z6940 u104 104),(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩⟩,⟨⟨(R Z275 u78 78),Z3860,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1104,(R (R Z5349 u32 32) u96 96),Z1104,Z1104⟩,⟨(R u117 Z1911 117),Z6308,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2763 53),Z7234,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4372 u32 32) u96 96),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R u121 Z1276 121),(R (R Z5597 u32 32) u96 96),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u106 Z2169 106),Z6517,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z7455 u104 104),(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z732 79),(R Z4765 u78 78),(R u79 Z732 79),(R u79 Z732 79)⟩,⟨(R Z1441 u96 96),Z5801,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2356,Z6751,Z2356,Z2356⟩,Z3418⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3691,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z969,Z5158,Z969,Z969⟩,⟨Z1744,(R Z6146 u104 104),Z1744,Z1744⟩,⟨Z2668,Z7055,Z2668,Z2668⟩⟩,⟨⟨Z330,Z3885,Z330,Z330⟩,⟨Z1137,(R (R Z5435 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1949,Z6350,Z1949,Z1949⟩,⟨(R u117 Z2848 117),Z7307,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4441 u32 32) u96 96),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1316,(R (R Z5625 u32 32) u96 96),Z1316,Z1316⟩,⟨(R Z2215 u47 47),Z6562,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u64 Z3171 64),Z7522,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨(R u79 Z748 79),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1475,Z5954,Z1475,Z1475⟩,⟨(R u106 Z2391 106),Z6782,(R u106 Z2391 106),(R u106 Z2391 106)⟩,Z3473⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3737,(R u68 Z167 68),(R u68 Z167 68)⟩,⟨(R u68 Z1008 68),Z5234,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1813,Z6200,Z1813,Z1813⟩,⟨(R u120 Z2705 120),Z7082,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z372 68),(R Z4004 u78 78),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1176,Z5498,Z1176,Z1176⟩,⟨(R Z2001 u47 47),Z6410,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u57 Z2929 57),Z7357,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z621 u15 15),(R (R Z4465 u32 32) u96 96),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1347,(R (R Z5645 u32 32) u96 96),Z1347,Z1347⟩,⟨(R u106 Z2269 106),(R Z6630 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u64 (R Z3285 u56 56) 64),Z7648,(R u64 (R Z3285 u56 56) 64),(R u64 (R Z3285 u56 56) 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4843 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1509,(R Z6006 u104 104),Z1509,Z1509⟩,⟨(R u111 Z2448 111),Z6825,(R u111 Z2448 111),(R u111 Z2448 111)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3585,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z897,(R Z4886 u78 78),Z897,Z897⟩,⟨Z1571,Z6060,Z1571,Z1571⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6888,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z225,Z3801,Z225,Z225⟩,⟨(R u117 Z1067 117),Z5313,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1860 68),Z6262,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2745 117),Z7175,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z461,Z4296,Z461,Z461⟩,⟨Z1235,Z5571,Z1235,Z1235⟩,⟨(R u121 (R u106 Z2115 106) 121),Z6486,(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R u57 Z3012 57),(R Z7428 u104 104),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z664,Z4652,Z664,Z664⟩,⟨Z1404,Z5729,Z1404,Z1404⟩,⟨(R u111 Z2322 111),Z6732,(R u111 Z2322 111),(R u111 Z2322 111)⟩,⟨Z3375,(R Z7783 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3647,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z938,Z5114,Z938,Z938⟩,⟨(R u65 Z1698 65),Z6106,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2622,(R Z6976 u104 104),Z2622,Z2622⟩⟩,⟨⟨Z281,Z3873,Z281,Z281⟩,⟨Z1113,Z5401,Z1113,Z1113⟩,⟨Z1919,Z6316,Z1919,Z1919⟩,⟨(R u53 Z2819 53),Z7248,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u79 Z532 79),Z4416,(R u79 Z532 79),(R u79 Z532 79)⟩,⟨Z1282,(R (R Z5602 u32 32) u96 96),Z1282,Z1282⟩,⟨(R u106 Z2180 106),Z6534,(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3105,Z7463,Z3105,Z3105⟩⟩,⟨⟨(R u79 Z736 79),(R Z4773 u78 78),(R u79 Z736 79),(R u79 Z736 79)⟩,⟨(R Z1445 u96 96),Z5822,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2363,Z6764,Z2363,Z2363⟩,Z3427⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3718,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u4 Z978 4),(R (R Z5195 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z1755 106),Z6154,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2681,Z7059,Z2681,Z2681⟩⟩,⟨⟨(R u4 Z340 4),Z3892,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1146,(R (R Z5440 u32 32) u96 96),Z1146,Z1146⟩,⟨Z1968,Z6366,Z1968,Z1968⟩,⟨(R u120 (R (R Z2908 u104 104) u118 118) 120),Z7323,(R u120 (R (R Z2908 u104 104) u118 118) 120),(R u120 (R (R Z2908 u104 104) u118 118) 120)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4445 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1322,(R (R Z5630 u32 32) u96 96),Z1322,Z1322⟩,⟨Z2224,(R Z6580 u104 104),Z2224,Z2224⟩,⟨(R (R (R Z3206 u118 118) u122 122) u128 128),Z7578,(R (R (R Z3206 u118 118) u122 122) u128 128),(R (R (R Z3206 u118 118) u122 122) u128 128)⟩⟩,⟨⟨(R u79 Z752 79),(R (R (R Z4827 u32 32) u78 78) u96 96),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1481,Z5968,Z1481,Z1481⟩,⟨(R u111 (R u79 Z2431 79) 111),(R Z6787 u104 104),(R u111 (R u79 Z2431 79) 111),(R u111 (R u79 Z2431 79) 111)⟩,Z3489⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3756,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R u68 Z1015 68),(R (R Z5239 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1817,(R Z6210 u104 104),Z1817,Z1817⟩,⟨Z2716,Z7096,Z2716,Z2716⟩⟩,⟨⟨(R u1 Z392 1),(R Z4028 u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1180,(R (R Z5509 u32 32) u96 96),Z1180,Z1180⟩,⟨(R u111 Z2021 111),Z6418,(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u121 Z2942 121),Z7365,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u79 Z640 79),Z4488,(R u79 Z640 79),(R u79 Z640 79)⟩,⟨Z1363,(R (R Z5652 u32 32) u96 96),Z1363,Z1363⟩,⟨Z2278,Z6638,Z2278,Z2278⟩,⟨Z3317,(R Z7699 u104 104),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z840 65),(R Z4848 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1519,Z6014,Z1519,Z1519⟩,⟨Z2467,(R Z6833 u104 104),Z2467,Z2467⟩,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3550,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z859,(R Z4856 u78 78),Z859,Z859⟩,⟨Z1544,Z6034,Z1544,Z1544⟩,⟨Z2472,(R Z6842 u104 104),Z2472,Z2472⟩⟩,⟨⟨(R u1 Z176 1),Z3776,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u53 Z1032 53),(R (R Z5245 u32 32) u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1828 4),Z6220,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2725 53),Z7119,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4048 u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1206 u32 32) u56 56),(R (R Z5515 u32 32) u96 96),(R (R Z1206 u32 32) u56 56),(R (R Z1206 u32 32) u56 56)⟩,⟨Z2034,Z6430,Z2034,Z2034⟩,⟨(R u57 Z2948 57),Z7398,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z653,Z4510,Z653,Z653⟩,⟨Z1373,Z5680,Z1373,Z1373⟩,⟨(R u106 Z2284 106),(R Z6658 u104 104),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3335,Z7734,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3594,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z911,(R Z4902 u78 78),Z911,Z911⟩,⟨(R u79 Z1593 79),Z6072,(R u79 Z1593 79),(R u79 Z1593 79)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6910,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z249,Z3823,Z249,Z249⟩,⟨Z1093,(R (R Z5340 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u53 Z1879 53),Z6280,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2751 117),Z7193,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u106 Z476 106),Z4336,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u57 Z1248 57),(R (R Z5589 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u121 Z2125 121),Z6502,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u64 Z3069 64),Z7439,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z669,Z4692,Z669,Z669⟩,⟨(R Z1419 u32 32),Z5737,(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R u111 Z2336 111),Z6737,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3386⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3675,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z956,(R (R Z5120 u32 32) u96 96),Z956,Z956⟩,⟨Z1718,Z6126,Z1718,Z1718⟩,⟨Z2649,(R Z7022 u104 104),Z2649,Z2649⟩⟩,⟨⟨Z304,Z3878,Z304,Z304⟩,⟨(R Z1125 u118 118),Z5422,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1933,(R Z6326 u104 104),Z1933,Z1933⟩,⟨(R u120 (R u117 Z2834 117) 120),Z7295,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4428 u32 32) u96 96),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1302,(R (R Z5617 u32 32) u96 96),Z1302,Z1302⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z6546 u104 104),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7489,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u111 (R u79 Z741 79) 111),(R Z4792 u78 78),(R u111 (R u79 Z741 79) 111),(R u111 (R u79 Z741 79) 111)⟩,⟨Z1452,Z5852,Z1452,Z1452⟩,⟨Z2377,Z6770,Z2377,Z2377⟩,Z3451⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3726,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u4 Z987 4),Z5219,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1782,Z6176,Z1782,Z1782⟩,⟨Z2694,Z7070,Z2694,Z2694⟩⟩,⟨⟨(R u4 Z351 4),(R Z3984 u78 78),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1158,Z5474,Z1158,Z1158⟩,⟨(R (R Z1976 u104 104) u118 118),(R Z6378 u104 104),(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z2918 57),Z7343,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4452 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1336 u122 122),(R (R Z5636 u32 32) u96 96),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2242,Z6604,Z2242,Z2242⟩,⟨(R Z3237 u47 47),Z7593,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z780 u15 15),(R (R (R Z4833 u32 32) u78 78) u96 96),(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1498,Z5985,Z1498,Z1498⟩,⟨(R u111 Z2438 111),Z6798,(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3574,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z877,(R Z4874 u78 78),Z877,Z877⟩,⟨(R (R Z1550 u78 78) u96 96),Z6044,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u111 Z2481 111),(R Z6850 u104 104),(R u111 Z2481 111),(R u111 Z2481 111)⟩⟩,⟨⟨(R u65 Z206 65),Z3784,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u117 Z1053 117),Z5285,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1836 4),Z6238,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2731 53),Z7133,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4202 u32 32) u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1211,(R (R Z5520 u32 32) u96 96),Z1211,Z1211⟩,⟨(R Z2055 u56 56),Z6460,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u57 Z2955 57),Z7406,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z657,Z4552,Z657,Z657⟩,⟨(R Z1391 u123 123),Z5691,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨Z2295,Z6694,Z2295,Z2295⟩,⟨Z3352,(R Z7754 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3613,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z916,Z5072,Z916,Z916⟩,⟨(R u79 Z1598 79),(R Z6080 u104 104),(R u79 Z1598 79),(R u79 Z1598 79)⟩,⟨Z2582,Z6922,Z2582,Z2582⟩⟩,⟨⟨Z258,Z3837,Z258,Z258⟩,⟨Z1101,(R (R Z5345 u32 32) u96 96),Z1101,Z1101⟩,⟨(R u117 Z1905 117),Z6300,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2760 53),Z7205,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R Z514 u15 15),Z4364,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u121 Z1270 121),(R (R Z5593 u32 32) u96 96),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2164 106),(R Z6512 u104 104),(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3076,(R Z7447 u104 104),Z3076,Z3076⟩⟩,⟨⟨Z676,(R Z4756 u78 78),Z676,Z676⟩,⟨Z1430,Z5794,Z1430,Z1430⟩,⟨Z2350,Z6743,Z2350,Z2350⟩,Z3413⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3684,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z966,(R (R Z5125 u32 32) u96 96),Z966,Z966⟩,⟨(R Z1738 u42 42),Z6138,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2662,Z7042,Z2662,Z2662⟩⟩,⟨⟨(R u79 Z321 79),Z3882,(R u79 Z321 79),(R u79 Z321 79)⟩,⟨Z1129,(R (R Z5431 u32 32) u96 96),Z1129,Z1129⟩,⟨Z1942,Z6334,Z1942,Z1942⟩,⟨(R u117 Z2844 117),(R Z7301 u104 104),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4438 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1311,(R (R Z5622 u32 32) u96 96),Z1311,Z1311⟩,⟨Z2204,Z6553,Z2204,Z2204⟩,⟨Z3158,Z7508,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4800 u32 32) u78 78) u96 96),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1472,Z5867,Z1472,Z1472⟩,⟨(R u106 Z2385 106),Z6779,(R u106 Z2385 106),(R u106 Z2385 106)⟩,Z3470⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3732,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u68 Z1002 68),Z5224,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1802,Z6189,Z1802,Z1802⟩,⟨Z2701,(R Z7076 u104 104),Z2701,Z2701⟩⟩,⟨⟨(R u68 Z365 68),(R Z3996 u78 78),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1165,Z5492,Z1165,Z1165⟩,⟨Z1987,Z6394,Z1987,Z1987⟩,⟨(R u57 Z2926 57),Z7354,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z599,(R (R Z4462 u32 32) u96 96),Z599,Z599⟩,⟨(R Z1340 u122 122),(R (R Z5641 u32 32) u96 96),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2266 u42 42),Z6612,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u64 Z3267 64),Z7638,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R Z784 u32 32),(R Z4838 u78 78),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨Z1506,Z5998,Z1506,Z1506⟩,⟨(R u111 (R u79 Z2445 79) 111),Z6814,(R u111 (R u79 Z2445 79) 111),(R u111 (R u79 Z2445 79) 111)⟩,Z3530⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3581,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z887,(R Z4882 u78 78),Z887,Z887⟩,⟨Z1564,Z6052,Z1564,Z1564⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z6870 u104 104),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩⟩,⟨⟨(R u65 Z213 65),Z3794,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u117 Z1062 117),Z5302,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1853 68),Z6254,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2742 117),(R Z7158 u104 104),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z440,(R (R Z4262 u32 32) u96 96),Z440,Z440⟩,⟨(R u120 Z1221 120),Z5558,(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R u57 Z2097 57),Z6474,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u57 Z3003 57),Z7414,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z661,Z4624,Z661,Z661⟩,⟨Z1396,Z5725,Z1396,Z1396⟩,⟨(R Z2319 u47 47),Z6722,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3359,Z7772,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z926,(R (R Z5089 u32 32) u96 96),Z926,Z926⟩,⟨(R u1 Z1674 1),Z6088,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R (R Z2608 u118 118) u122 122),Z6941,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩⟩,⟨⟨(R Z276 u78 78),Z3861,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1105,(R (R Z5350 u32 32) u96 96),Z1105,Z1105⟩,⟨(R u117 Z1913 117),Z6310,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2806,(R Z7242 u104 104),Z2806,Z2806⟩⟩,⟨⟨(R u79 Z525 79),Z4376,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u121 Z1277 121),(R (R Z5599 u32 32) u96 96),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u106 Z2173 106),Z6518,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),Z7456,(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u79 Z733 79),(R Z4766 u78 78),(R u79 Z733 79),(R u79 Z733 79)⟩,⟨(R Z1442 u96 96),Z5809,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2357,Z6753,Z2357,Z2357⟩,Z3422⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3692,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,Z5173,Z970,Z970⟩,⟨(R u106 Z1746 106),(R Z6148 u104 104),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2669,Z7056,Z2669,Z2669⟩⟩,⟨⟨Z334,Z3886,Z334,Z334⟩,⟨Z1140,(R (R Z5436 u32 32) u96 96),Z1140,Z1140⟩,⟨Z1955,Z6358,Z1955,Z1955⟩,⟨(R u120 Z2892 120),Z7310,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u4 Z566 4),(R (R Z4442 u32 32) u96 96),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1317,(R (R Z5626 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u111 Z2216 111),Z6570,(R u111 Z2216 111),(R u111 Z2216 111)⟩,⟨(R u64 Z3173 64),Z7524,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u111 (R u79 Z749 79) 111),(R Z4824 u78 78),(R u111 (R u79 Z749 79) 111),(R u111 (R u79 Z749 79) 111)⟩,⟨Z1476,Z5956,Z1476,Z1476⟩,⟨(R Z2398 u78 78),Z6783,(R Z2398 u78 78),(R Z2398 u78 78)⟩,Z3475⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3738,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨(R u68 Z1010 68),(R (R Z5235 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1814,Z6202,Z1814,Z1814⟩,⟨Z2707,Z7085,Z2707,Z2707⟩⟩,⟨⟨(R u68 Z377 68),(R Z4008 u78 78),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨Z1177,Z5500,Z1177,Z1177⟩,⟨(R Z2003 u47 47),Z6412,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u121 Z2939 121),Z7358,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u79 Z637 79),(R (R Z4466 u32 32) u96 96),(R u79 Z637 79),(R u79 Z637 79)⟩,⟨Z1349,(R (R Z5646 u32 32) u96 96),Z1349,Z1349⟩,⟨(R u106 Z2270 106),(R Z6632 u104 104),(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z7656,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4844 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1510,(R Z6008 u104 104),Z1510,Z1510⟩,⟨Z2454,Z6829,Z2454,Z2454⟩,Z3536⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3586,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z899,(R Z4887 u78 78),Z899,Z899⟩,⟨(R (R Z1574 u15 15) u32 32),Z6062,(R (R Z1574 u15 15) u32 32),(R (R Z1574 u15 15) u32 32)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6892,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z228,Z3803,Z228,Z228⟩,⟨(R u117 Z1069 117),(R (R Z5314 u32 32) u96 96),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1864 68),Z6266,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2747 117),Z7179,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R Z462 u42 42),Z4316,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R u57 Z1239 57),Z5576,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6493,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u57 Z3013 57),Z7430,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z665,Z4656,Z665,Z665⟩,⟨Z1409,Z5730,Z1409,Z1409⟩,⟨(R u111 Z2323 111),Z6733,(R u111 Z2323 111),(R u111 Z2323 111)⟩,⟨Z3380,Z7787,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z940,(R (R Z5115 u32 32) u96 96),Z940,Z940⟩,⟨(R u65 Z1700 65),Z6110,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2623,Z6982,Z2623,Z2623⟩⟩,⟨⟨Z291,Z3874,Z291,Z291⟩,⟨Z1114,Z5407,Z1114,Z1114⟩,⟨Z1924,Z6318,Z1924,Z1924⟩,⟨(R u53 Z2820 53),Z7253,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u79 Z538 79),Z4420,(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1288,(R (R Z5603 u32 32) u96 96),Z1288,Z1288⟩,⟨(R (R u106 Z2183 106) u122 122),Z6536,(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7464,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u79 Z737 79),(R Z4782 u78 78),(R u79 Z737 79),(R u79 Z737 79)⟩,⟨(R Z1446 u96 96),Z5837,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2364,Z6766,Z2364,Z2364⟩,Z3428⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3719,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u4 Z980 4),Z5202,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1761,Z6156,Z1761,Z1761⟩,⟨(R Z2689 u56 56),(R Z7062 u104 104),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u4 Z341 4),Z3950,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1151,(R (R Z5441 u32 32) u96 96),Z1151,Z1151⟩,⟨(R (R Z1971 u104 104) u118 118),Z6368,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128),Z7328,(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2909 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4446 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1325,(R (R Z5631 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u111 Z2226 111),Z6584,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨(R (R Z3208 u118 118) u128 128),Z7579,(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z758,(R (R (R Z4829 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨Z1484,Z5970,Z1484,Z1484⟩,⟨(R u111 Z2432 111),Z6788,(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3493⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3758,(R u68 Z172 68),(R u68 Z172 68)⟩,⟨(R u68 Z1016 68),(R (R Z5240 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1818,(R Z6212 u104 104),Z1818,Z1818⟩,⟨(R u53 Z2721 53),Z7098,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4032 u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1181,(R (R Z5510 u32 32) u96 96),Z1181,Z1181⟩,⟨(R u111 Z2023 111),Z6422,(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u121 Z2943 121),Z7366,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u79 Z641 79),Z4492,(R u79 Z641 79),(R u79 Z641 79)⟩,⟨Z1365,Z5655,Z1365,Z1365⟩,⟨(R u106 Z2279 106),Z6640,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3319,Z7701,Z3319,Z3319⟩⟩,⟨⟨(R u65 Z843 65),(R Z4851 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1520,Z6016,Z1520,Z1520⟩,⟨(R u64 Z2468 64),Z6834,(R u64 Z2468 64),(R u64 Z2468 64)⟩,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3563,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z864,(R Z4857 u78 78),Z864,Z864⟩,⟨(R (R Z1547 u78 78) u96 96),Z6036,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u64 Z2473 64),Z6843,(R u64 Z2473 64),(R u64 Z2473 64)⟩⟩,⟨⟨(R u1 Z180 1),Z3778,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u53 Z1033 53),(R (R Z5246 u32 32) u96 96),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨(R u4 Z1831 4),Z6226,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2726 53),Z7128,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z422 65),Z4128,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1207 u32 32) u56 56),(R (R Z5516 u32 32) u96 96),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2052,Z6434,Z2052,Z2052⟩,⟨(R u57 Z2950 57),Z7399,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z654,Z4520,Z654,Z654⟩,⟨Z1375,Z5685,Z1375,Z1375⟩,⟨Z2285,(R Z6666 u104 104),Z2285,Z2285⟩,⟨Z3337,Z7737,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3595,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z913,(R Z4903 u78 78),Z913,Z913⟩,⟨(R u79 Z1595 79),Z6074,(R u79 Z1595 79),(R u79 Z1595 79)⟩,⟨Z2560,Z6913,Z2560,Z2560⟩⟩,⟨⟨Z250,Z3830,Z250,Z250⟩,⟨Z1097,(R (R Z5341 u32 32) u96 96),Z1097,Z1097⟩,⟨(R u53 Z1885 53),Z6286,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R u117 Z2752 117) u118 118),(R Z7196 u104 104),(R (R u117 Z2752 117) u118 118),(R (R u117 Z2752 117) u118 118)⟩⟩,⟨⟨(R u106 Z482 106),Z4340,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u57 Z1251 57),(R (R Z5590 u32 32) u96 96),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u121 Z2126 121),Z6506,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u64 Z3070 64),Z7440,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z670,Z4704,Z670,Z670⟩,⟨(R Z1420 u32 32),Z5745,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2339,Z6738,Z2339,Z2339⟩,Z3388⟩⟩,⟨⟨⟨Z88,Z3680,Z88,Z88⟩,⟨Z958,(R (R Z5121 u32 32) u96 96),Z958,Z958⟩,⟨Z1724,Z6130,Z1724,Z1724⟩,⟨Z2658,(R Z7023 u104 104),Z2658,Z2658⟩⟩,⟨⟨(R Z306 u15 15),Z3879,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨(R Z1126 u118 118),Z5424,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1935,(R Z6328 u104 104),Z1935,Z1935⟩,⟨(R u120 (R u117 Z2835 117) 120),Z7296,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u4 Z554 4),(R (R Z4434 u32 32) u96 96),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1305,(R (R Z5618 u32 32) u96 96),Z1305,Z1305⟩,⟨Z2189,(R Z6548 u104 104),Z2189,Z2189⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7491,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4794 u78 78),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1469,Z5855,Z1469,Z1469⟩,⟨(R u106 Z2379 106),(R Z6773 u104 104),(R u106 Z2379 106),(R u106 Z2379 106)⟩,Z3456⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3727,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u4 Z989 4),Z5220,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1787,Z6178,Z1787,Z1787⟩,⟨(R u120 Z2697 120),Z7071,(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u4 Z352 4),(R Z3987 u78 78),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1160,Z5476,Z1160,Z1160⟩,⟨Z1977,(R Z6380 u104 104),Z1977,Z1977⟩,⟨(R u57 Z2920 57),Z7344,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4458 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1337 u122 122),(R (R Z5637 u32 32) u96 96),(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2247,(R Z6606 u104 104),Z2247,Z2247⟩,⟨(R u111 Z3257 111),Z7597,(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R (R (R Z4835 u32 32) u78 78) u96 96),(R (R Z781 u15 15) u32 32),(R (R Z781 u15 15) u32 32)⟩,⟨Z1499,Z5986,Z1499,Z1499⟩,⟨(R u111 (R u79 Z2440 79) 111),Z6799,(R u111 (R u79 Z2440 79) 111),(R u111 (R u79 Z2440 79) 111)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3575,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z879,(R Z4875 u78 78),Z879,Z879⟩,⟨(R Z1551 u78 78),Z6046,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u111 Z2484 111),Z6851,(R u111 Z2484 111),(R u111 Z2484 111)⟩⟩,⟨⟨(R u65 Z207 65),Z3786,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u117 Z1056 117),Z5290,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1837 4),Z6242,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2732 53),(R Z7139 u104 104),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4204 u32 32) u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u120 Z1212 120),Z5533,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R Z2056 u56 56),Z6462,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u57 Z3000 57),Z7407,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z658,Z4596,Z658,Z658⟩,⟨(R Z1392 u123 123),Z5719,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2300,Z6716,Z2300,Z2300⟩,⟨Z3353,(R Z7755 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3620,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z917,Z5074,Z917,Z917⟩,⟨(R u79 Z1599 79),Z6082,(R u79 Z1599 79),(R u79 Z1599 79)⟩,⟨Z2585,Z6923,Z2585,Z2585⟩⟩,⟨⟨Z264,Z3840,Z264,Z264⟩,⟨Z1102,(R (R Z5346 u32 32) u96 96),Z1102,Z1102⟩,⟨(R u117 Z1907 117),Z6302,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2761 53),(R Z7221 u104 104),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R Z515 u15 15),Z4368,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u121 Z1271 121),(R (R Z5595 u32 32) u96 96),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2166 106),Z6513,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3098,Z7448,Z3098,Z3098⟩⟩,⟨⟨Z677,(R Z4757 u78 78),Z677,Z677⟩,⟨Z1435,Z5797,Z1435,Z1435⟩,⟨Z2351,Z6744,Z2351,Z2351⟩,Z3415⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3689,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z967,(R (R Z5126 u32 32) u96 96),Z967,Z967⟩,⟨(R u106 Z1740 106),Z6142,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2665 u123 123),Z7049,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨Z323,Z3883,Z323,Z323⟩,⟨Z1134,(R (R Z5432 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1945,Z6336,Z1945,Z1945⟩,⟨(R u117 Z2845 117),Z7302,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4439 u32 32) u96 96),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1313,(R (R Z5623 u32 32) u96 96),Z1313,Z1313⟩,⟨(R Z2210 u47 47),Z6554,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u64 Z3169 64),Z7512,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨(R u111 (R u79 Z746 79) 111),(R Z4806 u78 78),(R u111 (R u79 Z746 79) 111),(R u111 (R u79 Z746 79) 111)⟩,⟨Z1473,Z5903,Z1473,Z1473⟩,⟨(R u106 Z2386 106),Z6780,(R u106 Z2386 106),(R u106 Z2386 106)⟩,Z3471⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3733,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R u68 Z1004 68),Z5228,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1803,Z6194,Z1803,Z1803⟩,⟨(R u120 Z2703 120),Z7077,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u68 Z366 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1172,Z5493,Z1172,Z1172⟩,⟨Z1990,Z6402,Z1990,Z1990⟩,⟨(R u57 Z2927 57),Z7355,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z609,(R (R Z4463 u32 32) u96 96),Z609,Z609⟩,⟨Z1341,(R (R Z5642 u32 32) u96 96),Z1341,Z1341⟩,⟨Z2267,Z6614,Z2267,Z2267⟩,⟨(R u64 Z3270 64),Z7639,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u79 Z791 79),(R Z4841 u78 78),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z1507,Z6002,Z1507,Z1507⟩,⟨(R u111 (R u79 Z2446 79) 111),Z6819,(R u111 (R u79 Z2446 79) 111),(R u111 (R u79 Z2446 79) 111)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3582,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z888,(R Z4883 u78 78),Z888,Z888⟩,⟨Z1566,Z6054,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6874,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3799,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u117 Z1064 117),Z5306,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1854 68),Z6256,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2743 117),(R Z7159 u104 104),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z446,(R (R Z4264 u32 32) u96 96),Z446,Z446⟩,⟨(R u120 Z1224 120),Z5565,(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u57 Z2100 57),Z6478,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z3010 57),Z7419,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z662,Z4648,Z662,Z662⟩,⟨Z1397,Z5726,Z1397,Z1397⟩,⟨Z2320,(R Z6725 u104 104),Z2320,Z2320⟩,⟨Z3372,Z7778,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3641,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z930,(R (R Z5102 u32 32) u96 96),Z930,Z930⟩,⟨(R u65 Z1689 65),Z6094,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2611 u118 118) u122 122),Z6942,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨(R Z279 u78 78),Z3866,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1108,(R (R Z5351 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u117 Z1914 117),Z6312,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2817 53),Z7243,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u79 Z526 79),Z4388,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u121 Z1279 121),(R (R Z5600 u32 32) u96 96),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u106 Z2175 106),Z6520,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨(R (R Z3102 u122 122) u123 123),Z7457,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R u79 Z734 79),(R Z4767 u78 78),(R u79 Z734 79),(R u79 Z734 79)⟩,⟨(R Z1443 u96 96),Z5818,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2358,Z6755,Z2358,Z2358⟩,Z3424⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3694,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),Z5176,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u106 Z1749 106),Z6150,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2670,Z7057,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z335 4),Z3889,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1141,(R (R Z5437 u32 32) u96 96),Z1141,Z1141⟩,⟨Z1957,Z6362,Z1957,Z1957⟩,⟨(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128),Z7316,(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2906 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4443 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1319,(R (R Z5627 u32 32) u96 96),Z1319,Z1319⟩,⟨(R u111 Z2220 111),Z6574,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3183,Z7527,Z3183,Z3183⟩⟩,⟨⟨(R u111 (R u79 Z750 79) 111),(R Z4825 u78 78),(R u111 (R u79 Z750 79) 111),(R u111 (R u79 Z750 79) 111)⟩,⟨Z1478,Z5958,Z1478,Z1478⟩,⟨(R u111 Z2429 111),Z6784,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3486⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3739,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R u68 Z1012 68),(R (R Z5236 u32 32) u96 96),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1815,Z6206,Z1815,Z1815⟩,⟨(R u120 Z2709 120),Z7087,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨Z387,(R Z4016 u78 78),Z387,Z387⟩,⟨Z1178,Z5501,Z1178,Z1178⟩,⟨(R u111 Z2014 111),Z6414,(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R u121 Z2940 121),Z7360,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u79 Z638 79),(R (R Z4467 u32 32) u96 96),(R u79 Z638 79),(R u79 Z638 79)⟩,⟨Z1355,(R (R Z5650 u32 32) u96 96),Z1355,Z1355⟩,⟨(R u106 Z2271 106),Z6634,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u64 (R (R Z3289 u32 32) u56 56) 64),Z7688,(R u64 (R (R Z3289 u32 32) u56 56) 64),(R u64 (R (R Z3289 u32 32) u56 56) 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4846 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1517,Z6010,Z1517,Z1517⟩,⟨Z2465,Z6830,Z2465,Z2465⟩,Z3538⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3589,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z901,(R Z4892 u78 78),Z901,Z901⟩,⟨Z1590,Z6064,Z1590,Z1590⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6897,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z237,Z3806,Z237,Z237⟩,⟨Z1070,Z5325,Z1070,Z1070⟩,⟨(R Z1865 u104 104),(R Z6270 u104 104),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R u117 Z2748 117),Z7184,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z464 u42 42),(R (R Z4318 u32 32) u96 96),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u57 Z1242 57),Z5585,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6494,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u57 Z3014 57),Z7434,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z666,Z4668,Z666,Z666⟩,⟨(R Z1415 u32 32),Z5732,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨(R u111 Z2325 111),Z6734,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3382,Z7792,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3671,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z941,(R (R Z5116 u32 32) u96 96),Z941,Z941⟩,⟨(R u65 Z1703 65),Z6112,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2634,Z6992,Z2634,Z2634⟩⟩,⟨⟨Z297,Z3875,Z297,Z297⟩,⟨Z1116,Z5411,Z1116,Z1116⟩,⟨Z1925,Z6320,Z1925,Z1925⟩,⟨(R u53 Z2821 53),(R Z7259 u104 104),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z543,(R (R Z4422 u32 32) u96 96),Z543,Z543⟩,⟨Z1296,(R (R Z5605 u32 32) u96 96),Z1296,Z1296⟩,⟨(R (R u106 Z2185 106) u122 122),Z6538,(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨(R u57 (R u53 Z3116 53) 57),(R Z7474 u104 104),(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u111 (R u79 Z738 79) 111),(R Z4784 u78 78),(R u111 (R u79 Z738 79) 111),(R u111 (R u79 Z738 79) 111)⟩,⟨Z1447,Z5841,Z1447,Z1447⟩,⟨Z2368,Z6767,Z2368,Z2368⟩,Z3430⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3721,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u4 Z982 4),(R (R Z5209 u32 32) u96 96),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1765,Z6162,Z1765,Z1765⟩,⟨(R Z2691 u56 56),Z7063,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u4 Z345 4),Z3954,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1155,(R (R Z5442 u32 32) u96 96),Z1155,Z1155⟩,⟨(R (R Z1973 u104 104) u118 118),Z6370,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128),Z7333,(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128),(R (R u120 (R (R Z2911 u104 104) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4447 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1326,(R (R Z5632 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u111 Z2228 111),Z6588,(R u111 Z2228 111),(R u111 Z2228 111)⟩,⟨Z3211,(R Z7582 u104 104),Z3211,Z3211⟩⟩,⟨⟨Z771,(R (R (R Z4830 u32 32) u78 78) u96 96),Z771,Z771⟩,⟨Z1495,Z5972,Z1495,Z1495⟩,⟨(R u111 (R u79 Z2434 79) 111),Z6789,(R u111 (R u79 Z2434 79) 111),(R u111 (R u79 Z2434 79) 111)⟩,Z3495⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3762,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1023,(R (R Z5241 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u4 Z1822 4),Z6214,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),Z7103,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4039 u78 78),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1182,(R (R Z5512 u32 32) u96 96),Z1182,Z1182⟩,⟨(R Z2026 u104 104),Z6424,(R Z2026 u104 104),(R Z2026 u104 104)⟩,⟨(R u121 Z2944 121),(R Z7383 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z644,Z4496,Z644,Z644⟩,⟨Z1367,Z5660,Z1367,Z1367⟩,⟨(R u106 Z2280 106),Z6646,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3321,(R Z7718 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u65 Z845 65),(R Z4852 u78 78),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1531,Z6022,Z1531,Z1531⟩,⟨Z2469,Z6835,Z2469,Z2469⟩,Z3546⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33783 ok33783)
