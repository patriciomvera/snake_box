import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1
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
private def s27712 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3506545) (lf 155653) (lf 155653)) (node (lf 90673421238059478307651620) (lf 16643981402) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 62127843434513) (lf 15235252284) (lf 62127843434513) (lf 62127843434513)) (lf 16040911055)) (node (node (lf 1646737) (lf 16643981319) (lf 1646737) (lf 1646737)) (node (lf 9002857885867424759972) (lf 1135001672554086444) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653084887) (lf 999881590177972238) (lf 135804653084887) (lf 135804653084887)) (lf 16443547829)) (node (node (lf 1812111379) (lf 1117004866700378188) (lf 1812111379) (lf 1812111379)) (node (lf 1597507) (lf 1022418279878557708) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 6789122477532624715798) (lf 123710025179297) (lf 123710025179297)) (lf 3260681)) (node (node (lf 15100813465) (lf 13690830894) (lf 15100813465) (lf 15100813465)) (node (lf 6107553867) (lf 1022425977399590938) (lf 6107553867) (lf 6107553867)) (node (lf 9150666052579047833768) (lf 6936768495413189017636) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3195205))) (node (node (node (lf 1597573) (lf 3416479) (lf 1597573) (lf 1597573)) (node (lf 8707709976289488486540) (lf 138553901154406) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 132505178579145) (lf 124809335472216) (lf 132505178579145) (lf 132505178579145)) (lf 1085498367919587504)) (node (node (lf 11476885643) (lf 94566925942828) (lf 11476885643) (lf 11476885643)) (node (lf 1368215) (lf 1080962874132086836) (lf 1368215) (lf 1368215)) (node (lf 53332287348761) (lf 91268994875406) (lf 53332287348761) (lf 53332287348761)) (lf 66528306077785)) (node (node (lf 10268876947) (lf 1026943867054456837) (lf 10268876947) (lf 10268876947)) (node (lf 15369543875) (lf 1022408384407977998) (lf 15369543875) (lf 15369543875)) (node (lf 64328477483077) (lf 114359276273686) (lf 64328477483077) (lf 64328477483077)) (lf 3227925)) (node (node (lf 125906229502117) (lf 123157382692916) (lf 125906229502117) (lf 125906229502117)) (node (lf 114912724082829) (lf 124809335013408) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941731) (lf 103365904662576) (lf 1941731) (lf 1941731)) (lf 3440975))) (node (node (node (lf 1155205) (lf 11543085061) (lf 1155205) (lf 1155205)) (node (lf 11879686313) (lf 1008918473160097822) (lf 11879686313) (lf 11879686313)) (node (lf 14430134419) (lf 5903624713299868942348) (lf 14430134419) (lf 14430134419)) (lf 2023669)) (node (node (lf 43433863553039) (lf 117656804573230) (lf 43433863553039) (lf 43433863553039)) (node (lf 16711622837) (lf 112158642372666) (lf 16711622837) (lf 16711622837)) (node (lf 16711885001) (lf 5903651739295679725588) (lf 16711885001) (lf 16711885001)) (lf 1121530463204868280)) (node (node (lf 2214797333) (lf 136348368355448) (lf 2214797333) (lf 2214797333)) (node (lf 127008023044291) (lf 1022418280415428628) (lf 127008023044291) (lf 127008023044291)) (node (lf 131407277777095) (lf 103364428267546) (lf 131407277777095) (lf 131407277777095)) (lf 3260709)) (node (node (lf 3825541159) (lf 16912449594) (lf 3825541159) (lf 3825541159)) (node (lf 1695823) (lf 1044959919126413348) (lf 1695823) (lf 1695823)) (node (lf 8389533805) (lf 107764756545596) (lf 8389533805) (lf 8389533805)) (lf 3391835))) (node (node (node (lf 335889) (lf 14362386518) (lf 335889) (lf 335889)) (node (lf 1482805) (lf 810742496966901804) (lf 1482805) (lf 1482805)) (node (lf 990910679371776148) (lf 101164465455116) (lf 990910679371776148) (lf 990910679371776148)) (lf 2007157)) (node (node (lf 5435957261) (lf 98964973010996) (lf 5435957261) (lf 5435957261)) (node (lf 1423171021246464044) (lf 1026943867054456922) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 123710025162959) (lf 999900282278576148) (lf 123710025162959) (lf 123710025162959)) (lf 1139548161054572732)) (node (node (lf 50031738740763) (lf 11543101484) (lf 50031738740763) (lf 50031738740763)) (node (lf 7047094345) (lf 1022418280549646358) (lf 7047094345) (lf 7047094345)) (node (lf 108807751488355205487591464) (lf 96767761055776) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3473717)) (node (node (lf 15637815465) (lf 131955220676686) (lf 15637815465) (lf 15637815465)) (node (lf 122609439695047) (lf 124809335144496) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980484301) (lf 122060556402776) (lf 16980484301) (lf 16980484301)) (lf 3539301)))) (node (node (node (node (lf 286727) (lf 3506547) (lf 286727) (lf 286727)) (node (lf 97318390292621) (lf 126458870415456) (lf 97318390292621) (lf 97318390292621)) (node (lf 62127843418129) (lf 16845930564) (lf 62127843418129) (lf 62127843418129)) (lf 62129454063665)) (node (node (lf 7379454317793767374980) (lf 16912449543) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 9002857885867424645268) (lf 117653516009518) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 135804250415255) (lf 7231817309306648477710) (lf 135804250415255) (lf 135804250415255)) (lf 8121147495)) (node (node (lf 12013707411) (lf 112159112544332) (lf 12013707411) (lf 12013707411)) (node (lf 13356277955) (lf 124809334849548) (lf 13356277955) (lf 13356277955)) (node (lf 123709890896033) (lf 87970996813846) (lf 123709890896033) (lf 123709890896033)) (lf 3195149)) (node (node (lf 11208532131) (lf 15033172014) (lf 11208532131) (lf 11208532131)) (node (lf 13893198019) (lf 1044959918455324698) (lf 13893198019) (lf 13893198019)) (node (lf 1007725) (lf 999913477492047908) (lf 1007725) (lf 1007725)) (lf 3162439))) (node (node (node (lf 1204363) (lf 3539325) (lf 1204363) (lf 1204363)) (node (lf 26941189316623) (lf 16107159664) (lf 26941189316623) (lf 26941189316623)) (node (lf 132506252353681) (lf 16846094424) (lf 132506252353681) (lf 132506252353681)) (lf 1085497268139327664)) (node (node (lf 9887652990688889487364) (lf 94566926204972) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1515577) (lf 8855464075059188760628) (lf 1515577) (lf 1515577)) (node (lf 12691792317210438467608) (lf 103363622961166) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 13872496543863466164280)) (node (node (lf 10256524826167014998022) (lf 1117018059967332357) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 15369609413) (lf 1022431474152505358) (lf 15369609413) (lf 15369609413)) (node (lf 107598678076771388835266596) (lf 127553416003606) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3162391)) (node (node (lf 8412526040113556504708) (lf 136351522422836) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 114912724033677) (lf 15235022880) (lf 114912724033677) (lf 114912724033677)) (node (lf 1958115) (lf 118759067680816) (lf 1958115) (lf 1958115)) (lf 3244369))) (node (node (node (lf 1105927) (lf 1105966) (lf 1105927) (lf 1105927)) (node (lf 132503030833297) (lf 1135020364117164062) (lf 132503030833297) (lf 132503030833297)) (node (lf 14832787653) (lf 81373255860236) (lf 14832787653) (lf 14832787653)) (lf 2007219)) (node (node (lf 81605370723237347941498886) (lf 138547391594542) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 16711622809) (lf 123151745499194) (lf 16711622809) (lf 16711622809)) (node (lf 9150593986187843141784) (lf 6789122476433113088020) (lf 9150593986187843141784) (lf 9150593986187843141784)) (lf 1007707)) (node (node (lf 5972959257) (lf 12080021534) (lf 5972959257) (lf 5972959257)) (node (lf 8486466154191170060422) (lf 1022435872601735188) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9076870068535266394310) (lf 118757591285786) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3260711)) (node (node (lf 7046766629) (lf 13690945612) (lf 7046766629) (lf 7046766629)) (node (lf 61028197523471) (lf 1022418281623388198) (lf 61028197523471) (lf 61028197523471)) (node (lf 7315693645) (lf 14765490236) (lf 7315693645) (lf 7315693645)) (lf 3539291))) (node (node (node (lf 79791760605869320014184452) (lf 1089626) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 33538661720085) (lf 8855247897879028072492) (lf 33538661720085) (lf 33538661720085)) (node (lf 1098999269854576788) (lf 118756651761676) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 8389566565)) (node (node (lf 9731956877) (lf 125353386082362) (lf 9731956877) (lf 9731956877)) (node (lf 138551150149804) (lf 1035953267077333092) (lf 138551150149804) (lf 138551150149804)) (node (lf 15034212558) (lf 114359142055956) (lf 15034212558) (lf 15034212558)) (lf 1720444884832141422)) (node (node (lf 1269898) (lf 113261241024556) (lf 1269898) (lf 1269898)) (node (lf 14564270279) (lf 1022435872735952918) (lf 14564270279) (lf 14564270279)) (node (lf 132506789404873) (lf 101165807632416) (lf 132506789404873) (lf 132506789404873)) (lf 3227961)) (node (node (lf 3959791659) (lf 14362034262) (lf 3959791659) (lf 3959791659)) (node (lf 131406606491791) (lf 1022420481854636088) (lf 131406606491791) (lf 131406606491791)) (node (lf 7584211047) (lf 15571058792) (lf 7584211047) (lf 7584211047)) (lf 3506535)))) (node (node (node (node (lf 548875) (lf 3375481) (lf 548875) (lf 548875)) (node (lf 97318390243469) (lf 15033417824) (lf 97318390243469) (lf 97318390243469)) (node (lf 101553901350691461298454544) (lf 138003609075782) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (lf 132507192074449)) (node (node (lf 1812062219) (lf 1032199) (lf 1812062219) (lf 1812062219)) (node (lf 1515671) (lf 1135020364117164078) (lf 1515671) (lf 1515671)) (node (lf 122609976533143) (lf 6789122473134578204686) (lf 122609976533143) (lf 122609976533143)) (lf 7986798679)) (node (node (lf 14161207443) (lf 1135020364721520718) (lf 14161207443) (lf 14161207443)) (node (lf 8338874188302428700867) (lf 16845471756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1013430876934635680) (lf 7305658333195195957270) (lf 1013430876934635680) (lf 1013430876934635680)) (lf 3162383)) (node (node (lf 55528357437477) (lf 16643981358) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535388872717) (lf 1022408385615937568) (lf 44535388872717) (lf 44535388872717)) (node (lf 1007727) (lf 14899511332) (lf 1007727) (lf 1007727)) (lf 3293511))) (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 1450033) (lf 810742494416699422) (lf 1450033) (lf 1450033)) (node (lf 8855446076609906933904) (lf 1859806) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 958515)) (node (node (lf 112711552835723) (lf 1135001673023848492) (lf 112711552835723) (lf 112711552835723)) (node (lf 1405189058262794264) (lf 8855473082258443518004) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 15101272279) (lf 118756785979406) (lf 15101272279) (lf 15101272279)) (lf 136905641238745)) (node (node (lf 14429659287) (lf 1135032459483644004) (lf 14429659287) (lf 14429659287)) (node (lf 56630687899719) (lf 15234875406) (lf 56630687899719) (lf 56630687899719)) (node (lf 9003074085041039229124) (lf 999887088541499418) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3293463)) (node (node (lf 88859811084653856798556166) (lf 13825065018) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 121509793800333) (lf 1022418281489170468) (lf 121509793800333) (lf 121509793800333)) (node (lf 1859787) (lf 103366441533496) (lf 1859787) (lf 1859787)) (lf 3424599))) (node (node (node (lf 581639) (lf 475141) (lf 581639) (lf 581639)) (node (lf 1466419) (lf 1117019159478976542) (lf 1466419) (lf 1466419)) (node (lf 14832836757) (lf 7674566187574735667212) (lf 14832836757) (lf 14832836757)) (lf 2023603)) (node (node (lf 113259295359110) (lf 927840488210939956) (lf 113259295359110) (lf 113259295359110)) (node (lf 11585104750433446215706) (lf 1135032458745249850) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 1558312547386998810) (lf 87970862596116) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 1711436586065756268)) (node (node (lf 12416393367) (lf 737310) (lf 12416393367) (lf 12416393367)) (node (lf 4899528773) (lf 16845537300) (lf 4899528773) (lf 4899528773)) (node (lf 62129454243941) (lf 6789140497428692369440) (lf 62129454243941) (lf 62129454243941)) (lf 3457325)) (node (node (lf 11342766245) (lf 136353133035596) (lf 11342766245) (lf 11342766245)) (node (lf 12322920480632667160590) (lf 1044959919260631078) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 7315497005) (lf 14765555780) (lf 7315497005) (lf 7315497005)) (lf 3473761))) (node (node (node (lf 1384583) (lf 15301640197) (lf 1384583) (lf 1384583)) (node (lf 103915996995749) (lf 963864884029112364) (lf 103915996995749) (lf 103915996995749)) (node (lf 65426915254343) (lf 5534689832924518449166) (lf 65426915254343) (lf 65426915254343)) (lf 16980582645)) (node (node (lf 10805715085) (lf 8926511162) (lf 10805715085) (lf 10805715085)) (node (lf 1515697) (lf 1135033558391292006) (lf 1515697) (lf 1515697)) (node (lf 53332287299617) (lf 14899380244) (lf 53332287299617) (lf 53332287299617)) (lf 3195139)) (node (node (lf 18144022421519) (lf 125355869110316) (lf 18144022421519) (lf 18144022421519)) (node (lf 15638012101) (lf 1044959918186889238) (lf 15638012101) (lf 15638012101)) (node (lf 132506789388489) (lf 114359947362336) (lf 132506789388489) (lf 132506789388489)) (lf 3391803)) (node (node (lf 94569476931722) (lf 131955757547606) (lf 94569476931722) (lf 94569476931722)) (node (lf 8781650092566125297806) (lf 1044959920468590648) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8523735143) (lf 3441003)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3187075) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 103915460010125) (lf 138553766936676) (lf 103915460010125) (lf 103915460010125)) (node (lf 114912858316945) (lf 124809469624400) (lf 114912858316945) (lf 114912858316945)) (lf 132507057856689)) (node (node (lf 13624254603) (lf 138547391594526) (lf 13624254603) (lf 13624254603)) (node (lf 16577405079) (lf 1135043453861691438) (lf 16577405079) (lf 16577405079)) (node (lf 9076798001593970114710) (lf 87970459942926) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 16577781975)) (node (node (lf 1220629) (lf 1117010364258517078) (lf 1220629) (lf 1220629)) (node (lf 11953940559313576148996) (lf 1022401787338113038) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892579) (lf 101165136543766) (lf 1892579) (lf 1892579)) (lf 3293455)) (node (node (lf 125905692565667) (lf 112162266251316) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124496039062568972) (lf 1022424878290599968) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 811051) (lf 107763280150566) (lf 811051) (lf 811051)) (lf 3457357))) (node (node (node (lf 106501) (lf 8925855751) (lf 106501) (lf 106501)) (node (lf 62125695688721) (lf 98959939239966) (lf 62125695688721) (lf 62125695688721)) (node (lf 1761491) (lf 5903597691702104670220) (lf 1761491) (lf 1761491)) (lf 811091)) (node (node (lf 7527046280383705464964) (lf 8925954094) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 16711622837) (lf 1116991672091082804) (lf 16711622837) (lf 16711622837)) (node (lf 136903762043033) (lf 5682272796012252938260) (lf 136903762043033) (lf 136903762043033)) (lf 1121531563521933496)) (node (node (lf 1677910037) (lf 1117019159478976519) (lf 1677910037) (lf 1677910037)) (node (lf 98531217821732469624815622) (lf 1022405086275698708) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1892455) (lf 91269800181786) (lf 1892455) (lf 1892455)) (lf 3211553)) (node (node (lf 1035920284480454790) (lf 15301640250) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 8707800064226900869260) (lf 1022431475628900388) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1663147) (lf 118759604551736) (lf 1663147) (lf 1663147)) (lf 3227993))) (node (node (node (lf 1630343) (lf 13690830853) (lf 1630343) (lf 1630343)) (node (lf 12148170915) (lf 94566456082476) (lf 12148170915) (lf 12148170915)) (node (lf 14832672917) (lf 91268860657676) (lf 14832672917) (lf 14832672917)) (lf 1859795)) (node (node (lf 3288473615) (lf 1026919680147488820) (lf 3288473615) (lf 3288473615)) (node (lf 33539064504365) (lf 9298086866831360507980) (lf 33539064504365) (lf 33539064504365)) (node (lf 16980386013) (lf 90169885884436) (lf 16980386013) (lf 16980386013)) (lf 14020088513050675347516)) (node (node (lf 14563877013) (lf 16107044894) (lf 14563877013) (lf 14563877013)) (node (lf 5436416069) (lf 1130491477466808342) (lf 5436416069) (lf 5436416069)) (node (lf 66527500754985) (lf 90170691190816) (lf 66527500754985) (lf 66527500754985)) (lf 3211569)) (node (node (lf 11879653541) (lf 13825163342) (lf 11879653541) (lf 11879653541)) (node (lf 114912858267791) (lf 1130506872374657072) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175177901) (lf 14899789894) (lf 16175177901) (lf 16175177901)) (lf 3391845))) (node (node (node (lf 1384581) (lf 15436128358) (lf 1384581) (lf 1384581)) (node (lf 101716973625493) (lf 9298185928430976794668) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419007622332438) (lf 6493929531958414721038) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980549861)) (node (node (lf 14027071633) (lf 1026932871938015237) (lf 14027071633) (lf 14027071633)) (node (lf 12685090977) (lf 1022405085738827788) (lf 12685090977) (lf 12685090977)) (node (lf 123710025212121) (lf 7231817313704694988822) (lf 123710025212121) (lf 123710025212121)) (lf 3383707)) (node (node (lf 53328528793617) (lf 138550008840236) (lf 53328528793617) (lf 53328528793617)) (node (lf 8560262142083443769540) (lf 1130491477735243802) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 9150666052579048063176) (lf 127554087092256) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3522875)) (node (node (lf 26941055082509) (lf 15033172058) (lf 26941055082509) (lf 26941055082509)) (node (lf 53331750412365) (lf 1022425979681292348) (lf 53331750412365) (lf 53331750412365)) (lf 8523735087) (lf 3408241))))) (node (node (node (node (node (lf 548869) (lf 3359091) (lf 548869) (lf 548869)) (node (lf 90673421238059478307651596) (lf 16912449626) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 62127843418185) (lf 12617474108) (lf 62127843418185) (lf 62127843418185)) (lf 131957436235982)) (node (node (lf 1384601) (lf 16644104312) (lf 1384601) (lf 1384601)) (node (lf 9002857885867424759956) (lf 98959939239982) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122610110881943) (lf 82472901722126) (lf 122610110881943) (lf 122610110881943)) (lf 2007221)) (node (node (lf 1812127763) (lf 1135019264605519877) (lf 1812127763) (lf 1812127763)) (node (lf 4765294659) (lf 1022420478901846028) (lf 4765294659) (lf 4765294659)) (node (lf 123710025113761) (lf 7231844335302459260950) (lf 123710025113761) (lf 123710025113761)) (lf 3293449)) (node (node (lf 15100813457) (lf 13825065006) (lf 15100813457) (lf 15100813457)) (node (lf 13893214411) (lf 1022431474957811738) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052578913616040) (lf 96768029491236) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3227973))) (node (node (node (lf 1138823) (lf 3441021) (lf 1138823) (lf 1138823)) (node (lf 8707709974640019669132) (lf 15436071014) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 132506252353741) (lf 124809469689944) (lf 132506252353741) (lf 132506252353741)) (lf 8892402629997261095088)) (node (node (lf 13624369291) (lf 918828890909671468) (lf 13624369291) (lf 13624369291)) (node (lf 2023591) (lf 98964502691892) (lf 2023591) (lf 2023591)) (node (lf 66526426882121) (lf 7674638246268285353998) (lf 66526426882121) (lf 66526426882121)) (lf 66528305946681)) (node (node (lf 12147925139) (lf 1035953267547095140) (lf 12147925139) (lf 12147925139)) (node (lf 13758963909) (lf 1022413881966198798) (lf 13758963909) (lf 13758963909)) (node (lf 57731139018789) (lf 118757322850326) (lf 57731139018789) (lf 57731139018789)) (lf 3277077)) (node (node (lf 6641602578041397330052) (lf 125356405981236) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 121509793849485) (lf 124809469231136) (lf 121509793849485) (lf 121509793849485)) (node (lf 2056429) (lf 107763951239216) (lf 2056429) (lf 2056429)) (lf 3457359))) (node (node (node (lf 1220741) (lf 11543814188) (lf 1220741) (lf 1220741)) (node (lf 132503030833321) (lf 1008919572671741982) (lf 132503030833321) (lf 132503030833321)) (node (lf 14832836819) (lf 6051198665889813790732) (lf 14832836819) (lf 14832836819)) (lf 2056437)) (node (node (lf 43433863667727) (lf 125353251864622) (lf 43433863667727) (lf 43433863667727)) (node (lf 136901614280873) (lf 1026933971449659450) (lf 136901614280873) (lf 136901614280873)) (node (lf 16711884953) (lf 999883789603913748) (lf 16711884953) (lf 16711884953)) (lf 2056315)) (node (node (lf 3825410069) (lf 138547391611004) (lf 3825410069) (lf 3825410069)) (node (lf 127008023109831) (lf 1022420479438716948) (lf 127008023109831) (lf 127008023109831)) (node (lf 131407277777063) (lf 107762474844186) (lf 131407277777063) (lf 131407277777063)) (lf 3162407)) (node (node (lf 7046766631) (lf 1032250) (lf 7046766631) (lf 7046766631)) (node (lf 44535523139655) (lf 15235055652) (lf 44535523139655) (lf 44535523139655)) (node (lf 7584194637) (lf 108864268189756) (lf 7584194637) (lf 7584194637)) (lf 3440987))) (node (node (node (lf 598033) (lf 14362001415) (lf 598033) (lf 598033)) (node (lf 33538930286629) (lf 8264952087519248678956) (lf 33538930286629) (lf 33538930286629)) (node (lf 1098999269854691476) (lf 103363488743436) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 8389599349)) (node (node (lf 3288604689) (lf 112159112134714) (lf 3288604689) (lf 3288604689)) (node (lf 12685058221) (lf 1135032458745249882) (lf 12685058221) (lf 12685058221)) (node (lf 123160269340878) (lf 101165002326036) (lf 123160269340878) (lf 123160269340878)) (lf 1139548160517701820)) (node (node (lf 10403070090) (lf 98967589650476) (lf 10403070090) (lf 10403070090)) (node (lf 7047159881) (lf 1022420479572934678) (lf 7047159881) (lf 7047159881)) (node (lf 132506789404901) (lf 6936804522011184791584) (lf 132506789404901) (lf 132506789404901)) (lf 3522869)) (node (node (lf 15637881001) (lf 136353267253326) (lf 15637881001) (lf 15637881001)) (node (lf 122609439694991) (lf 1044959919931719728) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980484269) (lf 14899937368) (lf 16980484269) (lf 16980484269)) (lf 3408231)))) (node (node (node (node (lf 548871) (lf 3195253) (lf 548871) (lf 548871)) (node (lf 95119232770189) (lf 131956428636256) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192777) (lf 1022431477910601798) (lf 62128917192777) (lf 62128917192777)) (lf 13577312605488510992464)) (node (node (lf 1138699) (lf 16912539772) (lf 1138699) (lf 1138699)) (node (lf 1515699) (lf 6040272942) (lf 1515699) (lf 1515699)) (node (lf 122609976631495) (lf 7305604285601620901902) (lf 122609976631495) (lf 122609976631495)) (lf 8121147479)) (node (node (lf 14161191059) (lf 963883579015348302) (lf 14161191059) (lf 14161191059)) (node (lf 13624713411) (lf 124809469067276) (lf 13624713411) (lf 13624713411)) (node (lf 123709622460577) (lf 999889287296352278) (lf 123709622460577) (lf 123709622460577)) (lf 3244301)) (node (node (lf 11476967587) (lf 15301640238) (lf 11476967587) (lf 11476967587)) (node (lf 13893197963) (lf 15234973722) (lf 13893197963) (lf 13893197963)) (node (lf 893003) (lf 114360215797796) (lf 893003) (lf 893003)) (lf 3211591))) (node (node (node (lf 1335435) (lf 3359103) (lf 1335435) (lf 1335435)) (node (lf 11142328842871013457958) (lf 138555109113976) (lf 11142328842871013457958) (lf 11142328842871013457958)) (node (lf 8855446076609906966728) (lf 1859804) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 974965)) (node (node (lf 9887797105876965343236) (lf 1026915281966759980) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 66524279119913) (lf 9150611980239078457396) (lf 66524279119913) (lf 66524279119913)) (node (lf 12691900403601495359512) (lf 107761669537806) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 13872496543863466033208)) (node (node (lf 84023517438318590189256710) (lf 1117018060839911524) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 8412634141899923931268) (lf 1022435872199081998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 130307766132901) (lf 6493974574551758274586) (lf 130307766132901) (lf 130307766132901)) (lf 3211543)) (node (node (lf 8412526040113757855876) (lf 138550545711156) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 130306960662733) (lf 16845635616) (lf 130306960662733) (lf 130306960662733)) (node (lf 2056431) (lf 14765391920) (lf 2056431) (lf 2056431)) (lf 3260753))) (node (node (node (lf 122887) (lf 12080021509) (lf 122887) (lf 122887)) (node (lf 16174686377) (lf 1135024762163740702) (lf 16174686377) (lf 16174686377)) (node (lf 14161584277) (lf 82472767504396) (lf 14161584277) (lf 14161584277)) (lf 2056439)) (node (node (lf 79174434898054) (lf 8926511150) (lf 79174434898054) (lf 79174434898054)) (node (lf 33539064487963) (lf 131948912263226) (lf 33539064487963) (lf 33539064487963)) (node (lf 50033349713947) (lf 6936696429023057936404) (lf 50033349713947) (lf 50033349713947)) (lf 1007675)) (node (node (lf 5973155865) (lf 475166) (lf 5973155865) (lf 5973155865)) (node (lf 8486466157489772093574) (lf 124809469132820) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9076870068535266394278) (lf 14765211674) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3309863)) (node (node (lf 3825606697) (lf 123158993305676) (lf 3825606697) (lf 3825606697)) (node (lf 12322920481182758551622) (lf 1022425978204897318) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 7315693613) (lf 14899707964) (lf 7315693613) (lf 7315693613)) (lf 3318163))) (node (node (node (lf 1106053) (lf 737287) (lf 1106053) (lf 1106053)) (node (lf 93091568025198314593337380) (lf 810742499382820908) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1761367) (lf 14765096972) (lf 1761367) (lf 1761367)) (lf 8389566517)) (node (node (lf 10805715087) (lf 131950321729594) (lf 10805715087) (lf 10805715087)) (node (lf 1548473) (lf 1117018060370149476) (lf 1548473) (lf 1548473)) (node (lf 123160269340878) (lf 118757188632596) (lf 123160269340878) (lf 123160269340878)) (lf 210015244730486)) (node (node (lf 10403070090) (lf 117659287601196) (lf 10403070090) (lf 10403070090)) (node (lf 15638012103) (lf 124809334931478) (lf 15638012103) (lf 15638012103)) (node (lf 132506789404841) (lf 103364830920736) (lf 132506789404841) (lf 132506789404841)) (lf 3277113)) (node (node (lf 3959808043) (lf 123159664394326) (lf 3959808043) (lf 3959808043)) (node (lf 8781650092566125297862) (lf 1022425979412856888) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523751535) (lf 15571075176) (lf 8523751535) (lf 8523751535)) (lf 3309929)))) (node (node (node (node (lf 286739) (lf 3408249) (lf 286739) (lf 286739)) (node (lf 130304007577765) (lf 126459138850916) (lf 130304007577765) (lf 130304007577765)) (node (lf 101553901350691461164236816) (lf 1044959921408114758) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (lf 132507192074417)) (node (node (lf 9597722763) (lf 1106046) (lf 9597722763) (lf 9597722763)) (node (lf 2023609) (lf 1135024762163740718) (lf 2023609) (lf 2023609)) (node (lf 9076798002144061571270) (lf 7231844330904412749838) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 16712130791)) (node (node (lf 12013756563) (lf 117656670388310) (lf 12013756563) (lf 12013756563)) (node (lf 1613893) (lf 1022398488803180558) (lf 1613893) (lf 1613893)) (node (lf 827491) (lf 91269531746326) (lf 827491) (lf 827491)) (lf 3211535)) (node (node (lf 55528894341157) (lf 16912449582) (lf 55528894341157) (lf 55528894341157)) (node (lf 12249124497688531386436) (lf 1022413883174158368) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 909387) (lf 96768163708966) (lf 909387) (lf 909387)) (lf 3342663))) (node (node (node (lf 1597603) (lf 3473791) (lf 1597603) (lf 1597603)) (node (lf 26941189365801) (lf 94561892663326) (lf 26941189365801) (lf 26941189365801)) (node (lf 8855446076609772716176) (lf 2056414) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 974947)) (node (node (lf 112711552868493) (lf 94566926499884) (lf 112711552868493) (lf 112711552868493)) (node (lf 11511308765289616048152) (lf 9150620987438333214772) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 14564384969) (lf 14765113358) (lf 14564384969) (lf 14564384969)) (lf 136905641238713)) (node (node (lf 14429642899) (lf 125353252077668) (lf 14429642899) (lf 14429642899)) (node (lf 56630687948871) (lf 16845488142) (lf 56630687948871) (lf 56630687948871)) (node (lf 9003074085041039229092) (lf 87971265249306) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 3326231)) (node (node (lf 10847144904496058220550) (lf 14362001466) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 130306960629901) (lf 1022420480512458788) (lf 130306960629901) (lf 130306960629901)) (node (lf 1859755) (lf 108863999754296) (lf 1859755) (lf 1859755)) (lf 3490135))) (node (node (node (lf 1171591) (lf 1089594) (lf 1171591) (lf 1171591)) (node (lf 3959857203) (lf 1135033558256893982) (lf 3959857203) (lf 3959857203)) (node (lf 14564237461) (lf 87970325725196) (lf 14564237461) (lf 14564237461)) (lf 2056419)) (node (node (lf 1187857) (lf 963869285229969460) (lf 1187857) (lf 1187857)) (node (lf 94905178115550791936065562) (lf 125352782102586) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 7231862348601457147924) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 14020088513050675347516)) (node (node (lf 14563877015) (lf 15033171998) (lf 14563877015) (lf 14563877015)) (node (lf 5436416071) (lf 1022401787874983958) (lf 5436416071) (lf 5436416071)) (node (lf 66527500755045) (lf 6936714450018637217824) (lf 66527500755045) (lf 66527500755045)) (lf 3506477)) (node (node (lf 11879653543) (lf 138552156323916) (lf 11879653543) (lf 11879653543)) (node (lf 122609573945547) (lf 15235072038) (lf 122609573945547) (lf 122609573945547)) (node (lf 16175177957) (lf 14899773508) (lf 16175177957) (lf 16175177957)) (lf 3490145))) (node (node (node (lf 1646727) (lf 15301910628) (lf 1646727) (lf 1646727)) (node (lf 103915996995733) (lf 1026915279751823404) (lf 103915996995733) (lf 103915996995733)) (node (lf 48934106488855) (lf 5682263785514463297550) (lf 48934106488855) (lf 48934106488855)) (lf 16712114405)) (node (node (lf 11879456909) (lf 927853682350473292) (lf 11879456909) (lf 11879456909)) (node (lf 1515681) (lf 1135043453995942008) (lf 1515681) (lf 1515681)) (node (lf 193520556769360) (lf 127553281785876) (lf 193520556769360) (lf 193520556769360)) (lf 3326211)) (node (node (lf 17044242358287) (lf 126455380754476) (lf 17044242358287) (lf 17044242358287)) (node (lf 14564335817) (lf 15234940950) (lf 14564335817) (lf 14564335817)) (node (lf 132506789388457) (lf 118757993938976) (lf 132506789388457) (lf 132506789388457)) (lf 3440955)) (node (node (lf 1417261) (lf 136353804124246) (lf 1417261) (lf 1417261)) (node (lf 8781650092566125265038) (lf 15235219512) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7449927759) (lf 3457387)))) (node (node (node (node (lf 1138821) (lf 3219847) (lf 1138821) (lf 1138821)) (node (lf 6936768500368374268044) (lf 15301853284) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 132505178595529) (lf 1044959922079203408) (lf 132505178595529) (lf 132505178595529)) (lf 132507057660081)) (node (node (lf 10403045515) (lf 94566925844524) (lf 10403045515) (lf 10403045515)) (node (lf 1466535) (lf 138546921832494) (lf 1466535) (lf 1466535)) (node (lf 1777753) (lf 6936714440123032567822) (lf 1777753) (lf 1777753)) (lf 2023655)) (node (node (lf 1243006692703223812) (lf 123154228576346) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 11953940561512800755716) (lf 1130488178395004942) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 1859779) (lf 103364159832086) (lf 1859779) (lf 1859779)) (lf 3326223)) (node (node (lf 125906229436579) (lf 113261777895476) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124497688531337228) (lf 1022425977802244128) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 614443) (lf 114360350015526) (lf 614443) (lf 614443)) (lf 3490125))) (node (node (node (lf 172037) (lf 125353386082309) (lf 172037) (lf 172037)) (node (lf 62125695672361) (lf 1135006070465789982) (lf 62125695672361) (lf 62125695672361)) (node (lf 1728707) (lf 6493893502061884063756) (lf 1728707) (lf 1728707)) (lf 811059)) (node (node (lf 918828891447050372) (lf 112159112134702) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 2039993) (lf 1135006070600597556) (lf 2039993) (lf 2039993)) (node (lf 15101272265) (lf 5903633724897170210836) (lf 15101272265) (lf 15101272265)) (lf 1121531563521802424)) (node (node (lf 2214797335) (lf 1135033558861054054) (lf 2214797335) (lf 2214797335)) (node (lf 98531217821735768226848774) (lf 1022407285298987028) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 57731273252903) (lf 96767358402586) (lf 57731273252903) (lf 57731273252903)) (lf 3244321)) (node (node (lf 1384489) (lf 15435874362) (lf 1384489) (lf 1384489)) (node (lf 8707854109071898132620) (lf 1022435873675477028) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9224444023323630321834) (lf 122060556140600) (lf 9224444023323630321834) (lf 9224444023323630321834)) (lf 3277145))) (node (node (node (lf 139271) (lf 13691297868) (lf 139271) (lf 139271)) (node (lf 12148170899) (lf 7527082324569524437036) (lf 12148170899) (lf 12148170899)) (node (lf 16443482261) (lf 7674638245168773726220) (lf 16443482261) (lf 16443482261)) (lf 1859763)) (node (node (lf 5435957263) (lf 1080962875541815348) (lf 5435957263) (lf 5435957263)) (node (lf 68723570860085) (lf 9298185946023162839116) (lf 68723570860085) (lf 68723570860085)) (node (lf 139103322218701) (lf 91269397528596) (lf 139103322218701) (lf 139103322218701)) (lf 139104127525053)) (node (node (lf 12416458905) (lf 16643981342) (lf 12416458905) (lf 12416458905)) (node (lf 5973286981) (lf 1022407285433204758) (lf 5973286981) (lf 5973286981)) (node (lf 66528037642341) (lf 6789149504627947126816) (lf 66528037642341) (lf 66528037642341)) (lf 3309873)) (node (node (lf 12416524453) (lf 123159127523406) (lf 12416524453) (lf 12416524453)) (node (lf 131406606508239) (lf 1022425978875985968) (lf 131406606508239) (lf 131406606508239)) (node (lf 16980484325) (lf 127556637229126) (lf 16980484325) (lf 16980484325)) (lf 3424613))) (node (node (node (lf 1646725) (lf 15436144742) (lf 1646725) (lf 1646725)) (node (lf 103915996881045) (lf 1026915281496997932) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110882003) (lf 6789077437138304417806) (lf 122610110882003) (lf 122610110882003)) (lf 2072821)) (node (node (lf 14027202705) (lf 1026932874152804428) (lf 14027202705) (lf 14027202705)) (node (lf 12685025441) (lf 1022407284762116108) (lf 12685025441) (lf 12685025441)) (node (lf 123710025212113) (lf 7305604289999667413014) (lf 123710025212113) (lf 123710025212113)) (lf 3178761)) (node (node (lf 1297054836638023696) (lf 11543756844) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 1663051) (lf 1022408385213284378) (lf 1663051) (lf 1663051)) (node (lf 9150666052579048063144) (lf 6789149506826970382372) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3309885)) (node (node (lf 33538393350157) (lf 15301640282) (lf 33538393350157) (lf 33538393350157)) (node (lf 62127843434573) (lf 1022431477239513148) (lf 62127843434573) (lf 62127843434573)) (lf 7449731119) (lf 3441009))))) (node (node (node (node (node (lf 90119) (lf 3424627) (lf 90119) (lf 90119)) (node (lf 90673421238057828838834188) (lf 1032282) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 62128917192781) (lf 16845865020) (lf 62128917192781) (lf 62128917192781)) (lf 1974385)) (node (node (lf 1646745) (lf 16912449541) (lf 1646745) (lf 1646745)) (node (lf 9002839869819446395028) (lf 1080962874132037678) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804250415303) (lf 6493947546356924235790) (lf 135804250415303) (lf 135804250415303)) (lf 2023543)) (node (node (lf 10134659219) (lf 1135019265209892940) (lf 10134659219) (lf 10134659219)) (node (lf 5033746499) (lf 1022431474018287628) (lf 5033746499) (lf 5033746499)) (node (lf 123709890961617) (lf 7305631311597431685142) (lf 123709890961617) (lf 123709890961617)) (lf 3326217)) (node (node (lf 123156108083344) (lf 14362001454) (lf 123156108083344) (lf 123156108083344)) (node (lf 13758980291) (lf 1022435873004388378) (lf 13758980291) (lf 13758980291)) (node (lf 909421) (lf 103365099356196) (lf 909421) (lf 909421)) (lf 3260741))) (node (node (node (lf 1204359) (lf 3473789) (lf 1204359) (lf 1204359)) (node (lf 8707709976289488437388) (lf 136355548954736) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 132505178579089) (lf 1044959922616074328) (lf 132505178579089) (lf 132505178579089)) (lf 1085498367919390896)) (node (node (lf 7453250302387237781643) (lf 927836090164428844) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2023575) (lf 1080962874132348980) (lf 2023575) (lf 2023575)) (node (lf 66526963769417) (lf 96766553096206) (lf 66526963769417) (lf 66526963769417)) (lf 66527500640313)) (node (node (lf 12147957909) (lf 1035953267681312868) (lf 12147957909) (lf 12147957909)) (node (lf 125907840344261) (lf 1022420479036063758) (lf 125907840344261) (lf 125907840344261)) (node (lf 107598678076773038304280644) (lf 14765178902) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3293461)) (node (node (lf 8412490009117514285188) (lf 126455917625396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 121510062301381) (lf 138003608764448) (lf 121510062301381) (lf 121510062301381)) (node (lf 1941707) (lf 108863462883376) (lf 1941707) (lf 1941707)) (lf 3490127))) (node (node (node (lf 1351813) (lf 11543830572) (lf 1351813) (lf 1351813)) (node (lf 11879686289) (lf 1035941170838618142) (lf 11879686289) (lf 11879686289)) (node (lf 14564352197) (lf 7231790286609372577804) (lf 14564352197) (lf 14564352197)) (lf 2007267)) (node (node (lf 81604190059559036492267526) (lf 131950321729582) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 136901614280857) (lf 1080981565829988410) (lf 136901614280857) (lf 136901614280857)) (node (lf 136904298930377) (lf 84672327663636) (lf 136904298930377) (lf 136904298930377)) (lf 1024123)) (node (node (lf 5972893717) (lf 11543085086) (lf 5972893717) (lf 5972893717)) (node (lf 7896134315035445444742) (lf 1022425976996937748) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608413863) (lf 108861986488346) (lf 128108608413863) (lf 128108608413863)) (lf 3211559)) (node (node (lf 3288670245) (lf 113263388508236) (lf 3288670245) (lf 3288670245)) (node (lf 44535523106831) (lf 16845668388) (lf 44535523106831) (lf 44535523106831)) (node (lf 7584194605) (lf 114361826410556) (lf 7584194605) (lf 7584194605)) (lf 3473755))) (node (node (node (lf 335897) (lf 14362402902) (lf 335897) (lf 335897)) (node (lf 33538930286613) (lf 8412526040109193527340) (lf 33538930286613) (lf 33538930286613)) (node (lf 1098997070428668052) (lf 108861046964236) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 8121131109)) (node (node (lf 5436088337) (lf 117656670355514) (lf 5436088337) (lf 5436088337)) (node (lf 16980091061) (lf 8486529217773582450784) (lf 16980091061) (lf 16980091061)) (node (lf 123160269340878) (lf 103364025614356) (lf 123160269340878) (lf 123160269340878)) (lf 9335178535360133824700)) (node (node (lf 10403070090) (lf 11543199788) (lf 10403070090) (lf 10403070090)) (node (lf 13490512069) (lf 1022425977131155478) (lf 13490512069) (lf 13490512069)) (node (lf 136904835916005) (lf 7969822190140798730272) (lf 136904835916005) (lf 136904835916005)) (lf 3178809)) (node (node (lf 1400875) (lf 138552290541646) (lf 1400875) (lf 1400875)) (node (lf 131406606491847) (lf 15235153968) (lf 131406606491847) (lf 131406606491847)) (node (lf 15906480301) (lf 127557845188696) (lf 15906480301) (lf 15906480301)) (lf 3424615)))) (node (node (node (node (lf 155659) (lf 3277173) (lf 155659) (lf 155659)) (node (lf 103915460059277) (lf 136354475212896) (lf 103915460059277) (lf 103915460059277)) (node (lf 62128917192721) (lf 1022435875957178438) (lf 62128917192721) (lf 62128917192721)) (lf 13577312605488510992432)) (node (node (lf 1006739467) (lf 1032197) (lf 1006739467) (lf 1006739467)) (node (lf 12416606359) (lf 125351036928046) (lf 12416606359) (lf 12416606359)) (node (lf 122609976631447) (lf 84671925010446) (lf 122609976631447) (lf 122609976631447)) (lf 8523800679)) (node (node (lf 10403111059) (lf 1026933971449659397) (lf 10403111059) (lf 10403111059)) (node (lf 13624729795) (lf 1044959917515800588) (lf 13624729795) (lf 13624729795)) (node (lf 1013431976714764496) (lf 90170020102166) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3260685)) (node (node (lf 12013838499) (lf 15435874350) (lf 12013838499) (lf 12013838499)) (node (lf 1679437) (lf 16845586458) (lf 1679437) (lf 1679437)) (node (lf 892971) (lf 122060555976740) (lf 892971) (lf 892971)) (lf 3227975))) (node (node (node (lf 1597579) (lf 3383707) (lf 1597579) (lf 1597579)) (node (lf 11142328842871013457934) (lf 16644030584) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 8265082710607389065360) (lf 2056412) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 958563)) (node (node (lf 81000834017446539126980612) (lf 1035922481221517356) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1405154423310975000) (lf 9298185932829023305780) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 103972048137830297584074776) (lf 108861181181966) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (lf 136905775456473)) (node (node (lf 10256777027746147745798) (lf 1117018059967332359) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 1630279) (lf 138003608616974) (lf 1630279) (lf 1630279)) (node (lf 134705812644005) (lf 6789122479731647971354) (lf 134705812644005) (lf 134705812644005)) (lf 3227927)) (node (node (lf 1368103) (lf 12080627764) (lf 1368103) (lf 1368103)) (node (lf 121510062301325) (lf 1022408385884373028) (lf 121510062301325) (lf 121510062301325)) (node (lf 1958091) (lf 14899609648) (lf 1958091) (lf 1958091)) (lf 3342673))) (node (node (node (lf 188423) (lf 12080685108) (lf 188423) (lf 188423)) (node (lf 16174686353) (lf 1035953265466703902) (lf 16174686353) (lf 16174686353)) (node (lf 14832836805) (lf 84671790792716) (lf 14832836805) (lf 14832836805)) (lf 2023651)) (node (node (lf 927820697673220230) (lf 98964972453940) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11585104750433446281258) (lf 8456454202) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1558312547387064394) (lf 7969714097152671875092) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 2072827)) (node (node (lf 10268893333) (lf 13690830878) (lf 10268893333) (lf 10268893333)) (node (lf 8486466157489704943750) (lf 1044959918052671508) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870067985174806694) (lf 14899429402) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3375405)) (node (node (lf 7046832169) (lf 125358016593996) (lf 7046832169) (lf 7046832169)) (node (lf 12322785372643846045710) (lf 1022431475763118118) (lf 12322785372643846045710) (lf 12322785372643846045710)) (node (lf 8389501005) (lf 127555966140476) (lf 8389501005) (lf 8389501005)) (lf 3375457))) (node (node (node (lf 1187975) (lf 1106010) (lf 1187975) (lf 1187975)) (node (lf 93091568025196665124454420) (lf 918828887084318764) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 48934106587207) (lf 14899314700) (lf 48934106587207) (lf 48934106587207)) (lf 7852564533)) (node (node (lf 11879456911) (lf 136348368306234) (lf 11879456911) (lf 11879456911)) (node (lf 1548465) (lf 1135032458879664228) (lf 1548465) (lf 1548465)) (node (lf 14967029966) (lf 122060555845652) (lf 14967029966) (lf 14967029966)) (lf 210015244730478)) (node (node (lf 18144022454295) (lf 11543461932) (lf 18144022454295) (lf 18144022454295)) (node (lf 14027399365) (lf 124809469149206) (lf 14027399365) (lf 14027399365)) (node (lf 136904835915977) (lf 107762877497376) (lf 136904835915977) (lf 136904835915977)) (lf 3309881)) (node (node (lf 11611234467) (lf 125358687682646) (lf 11611234467) (lf 11611234467)) (node (lf 8191291231262545068174) (lf 1022431476971077688) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 7584211023) (lf 3359083)))) (node (node (node (node (lf 548883) (lf 3424633) (lf 548883) (lf 548883)) (node (lf 103915728511117) (lf 131956697071716) (lf 103915728511117) (lf 103915728511117)) (node (lf 123709085573325) (lf 16845946950) (lf 123709085573325) (lf 123709085573325)) (lf 132507191877809)) (node (node (lf 10403029131) (lf 123151745007621) (lf 10403029131) (lf 10403029131)) (node (lf 12416508055) (lf 1135033558256893998) (lf 12416508055) (lf 12416508055)) (node (lf 9076798002144061571222) (lf 7674566188674247294990) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 16712130775)) (node (node (lf 14161240211) (lf 1008923973201428566) (lf 14161240211) (lf 14161240211)) (node (lf 55530505183301) (lf 1022399588314824718) (lf 55530505183301) (lf 55530505183301)) (node (lf 843875) (lf 999895884366217238) (lf 843875) (lf 843875)) (lf 3244303)) (node (node (lf 88253503491431971867082756) (lf 1032238) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 100344827885064449117683724) (lf 1022418281220735008) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 909355) (lf 101166210285606) (lf 909355) (lf 909355)) (lf 3375437))) (node (node (node (lf 7158066364012550996100) (lf 3506559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 62125695688749) (lf 1135001672419213342) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728595) (lf 15570108515) (lf 1728595) (lf 1728595)) (lf 974931)) (node (node (lf 774698310208405636) (lf 98964972404782) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1515701) (lf 1035926878798266420) (lf 1515701) (lf 1515701)) (node (lf 16711885015) (lf 14899331086) (lf 16711885015) (lf 16711885015)) (lf 136904835801273)) (node (node (lf 963853893275631750) (lf 125353386295396) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 98530627489893313900199942) (lf 1022399588717477908) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9003056068993060733092) (lf 999889287564787738) (lf 9003056068993060733092) (lf 9003056068993060733092)) (lf 3408159)) (node (node (lf 15503532199) (lf 737338) (lf 15503532199) (lf 15503532199)) (node (lf 8707854109071898132676) (lf 1130506871569350692) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2056395) (lf 999913478834225208) (lf 2056395) (lf 2056395)) (lf 3178841))) (node (node (node (lf 1237127) (lf 475143) (lf 1237127) (lf 1237127)) (node (lf 3959840787) (lf 94561892679724) (lf 3959840787) (lf 3959840787)) (node (lf 16443449493) (lf 999889286625263628) (lf 16443449493) (lf 16443449493)) (lf 2056403)) (node (node (lf 1140973581) (lf 98964972716084) (lf 1140973581) (lf 1140973581)) (node (lf 11585104749883086422042) (lf 136347898544186) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 12765696388194831515674) (lf 990882087907393556) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 1711436586065756220)) (node (node (lf 10805780629) (lf 15301640222) (lf 10805780629) (lf 10805780629)) (node (lf 5973286983) (lf 1130488178931875862) (lf 5973286983) (lf 5973286983)) (node (lf 66528037642343) (lf 7305649331493499338784) (lf 66528037642343) (lf 66528037642343)) (lf 3522861)) (node (node (lf 12416524455) (lf 13691240524) (lf 12416524455) (lf 12416524455)) (node (lf 114912858300559) (lf 16845684774) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980517101) (lf 127556503011396) (lf 16980517101) (lf 16980517101)) (lf 3514795))) (node (node (node (lf 1187973) (lf 15301640199) (lf 1187973) (lf 1187973)) (node (lf 99517816152213) (lf 1080958476085575724) (lf 99517816152213) (lf 99517816152213)) (node (lf 12618104419557713788998) (lf 5903624714399380570126) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2040053)) (node (node (lf 14026940557) (lf 963882479369502796) (lf 14026940557) (lf 14026940557)) (node (lf 1450145) (lf 1022395190134030348) (lf 1450145) (lf 1450145)) (node (lf 193520556769312) (lf 6493947550754970746902) (lf 193520556769312) (lf 193520556769312)) (lf 3416479)) (node (node (lf 1288047087694594062) (lf 131952938975276) (lf 1288047087694594062) (lf 1288047087694594062)) (node (lf 15638077641) (lf 16845553686) (lf 15638077641) (lf 15638077641)) (node (lf 136905372803273) (lf 14765260832) (lf 136905372803273) (lf 136905372803273)) (lf 3473723)) (node (node (lf 26941055131661) (lf 138552827412566) (lf 26941055131661) (lf 26941055131661)) (node (lf 8781650092016033906830) (lf 16845832248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 7449927727) (lf 3285391)))) (node (node (node (node (lf 1204357) (lf 3375485) (lf 1204357) (lf 1204357)) (node (lf 8707709976289488486564) (lf 131956831289446) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 132506252353743) (lf 15235416144) (lf 132506252353743) (lf 132506252353743)) (lf 132506789224625)) (node (node (lf 11476787339) (lf 94567060062252) (lf 11476787339) (lf 11476787339)) (node (lf 1466519) (lf 927840484519788596) (lf 1466519) (lf 1466519)) (node (lf 53332287348809) (lf 90169483231246) (lf 53332287348809) (lf 53332287348809)) (lf 2023639)) (node (node (lf 10182836929063844724740) (lf 136348368306266) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 13758931139) (lf 1022405085873045518) (lf 13758931139) (lf 13758931139)) (node (lf 1859747) (lf 107762206408726) (lf 1859747) (lf 1859747)) (lf 3178773)) (node (node (lf 99517413531813) (lf 117659824472116) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082885) (lf 1022431475360464928) (lf 114912724082885) (lf 114912724082885)) (node (lf 109412288176133264657432618) (lf 127554489745446) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (lf 3359055))) (node (node (node (lf 303109) (lf 126452897726469) (lf 303109) (lf 303109)) (node (lf 11215841098488869093392) (lf 138546787074078) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1728659) (lf 7674485122781442850828) (lf 1728659) (lf 1728659)) (lf 679987)) (node (node (lf 918828891648401540) (lf 113258623778862) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416622761) (lf 963882476215304250) (lf 12416622761) (lf 12416622761)) (node (lf 16711950553) (lf 6789077440436839301140) (lf 16711950553) (lf 16711950553)) (lf 9187586568371679461560)) (node (node (lf 3825410071) (lf 126452763705446) (lf 3825410071) (lf 3825410071)) (node (lf 127007486189767) (lf 1022408384810631188) (lf 127007486189767) (lf 127007486189767)) (node (lf 108203214782563847118798918) (lf 999900282681229338) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3277089)) (node (node (lf 2751782949) (lf 16107044922) (lf 2751782949) (lf 2751782949)) (node (lf 8707854107422429315212) (lf 124809335046180) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941613) (lf 14899675192) (lf 1941613) (lf 1941613)) (lf 3342681))) (node (node (node (lf 335879) (lf 13825531982) (lf 335879) (lf 335879)) (node (lf 1466531) (lf 7600869300864496861228) (lf 1466531) (lf 1466531)) (node (lf 16443285653) (lf 96766418878476) (lf 16443285653) (lf 16443285653)) (lf 1728691)) (node (node (lf 2214731789) (lf 1116991672560844852) (lf 2214731789) (lf 2214731789)) (node (lf 68723570860077) (lf 9298194953222417596492) (lf 68723570860077) (lf 68723570860077)) (node (lf 16980353229) (lf 96766955749396) (lf 16980353229) (lf 16980353229)) (lf 1139548161054703836)) (node (node (lf 14563942553) (lf 16912449566) (lf 14563942553) (lf 14563942553)) (node (lf 7047028805) (lf 1022408384944848918) (lf 7047028805) (lf 7047028805)) (node (lf 66527500738601) (lf 91270202834976) (lf 66527500738601) (lf 66527500738601)) (lf 3375413)) (node (node (lf 15637749925) (lf 125358150811726) (lf 15637749925) (lf 15637749925)) (node (lf 122609573945487) (lf 1022431476434206768) (lf 122609573945487) (lf 122609573945487)) (node (lf 15906676941) (lf 14765654096) (lf 15906676941) (lf 15906676941)) (lf 3457381))) (node (node (node (lf 1253521) (lf 16107217008) (lf 1253521) (lf 1253521)) (node (lf 134702322458773) (lf 1035922480751755308) (lf 134702322458773) (lf 134702322458773)) (node (lf 119311441748119) (lf 7231799294908138962958) (lf 119311441748119) (lf 119311441748119)) (lf 16980549813)) (node (node (lf 1204243) (lf 1035940073407561804) (lf 1204243) (lf 1204243)) (node (lf 12416589985) (lf 1022408384273760268) (lf 12416589985) (lf 12416589985)) (node (lf 123710025212065) (lf 84672461881366) (lf 123710025212065) (lf 123710025212065)) (lf 3211529)) (node (node (lf 10625756950164884619280) (lf 12080021550) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5302231115) (lf 1022418280818081818) (lf 5302231115) (lf 5302231115)) (node (lf 8855486620552901755048) (lf 6936723459416915230756) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3350935)) (node (node (lf 59926672416781) (lf 15435874394) (lf 59926672416781) (lf 59926672416781)) (node (lf 62127843434569) (lf 1044959920737026108) (lf 62127843434569) (lf 62127843434569)) (lf 16175194343) (lf 3457393))))) (node (node (node (node (node (lf 155655) (lf 3473779) (lf 155655) (lf 155655)) (node (lf 97318390292645) (lf 125359358771296) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750395921) (lf 15235317828) (lf 53331750395921) (lf 53331750395921)) (lf 62129856913457)) (node (node (lf 1646761) (lf 16912523388) (lf 1646761) (lf 1646761)) (node (lf 9002857884217955877012) (lf 112155286781998) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 119311441649815) (lf 6789095451536813932558) (lf 119311441649815) (lf 119311441649815)) (lf 8523817079)) (node (node (lf 10403094675) (lf 1135019264605519879) (lf 10403094675) (lf 10403094675)) (node (lf 5570617411) (lf 1022435872064864268) (lf 5570617411) (lf 5570617411)) (node (lf 123709890961569) (lf 999887088273063958) (lf 123709890961569) (lf 123709890961569)) (lf 3178765)) (node (node (lf 2617548835) (lf 737326) (lf 2617548835) (lf 2617548835)) (node (lf 13758980235) (lf 138003608715290) (lf 13758980235) (lf 13758980235)) (node (lf 893027) (lf 107763145932836) (lf 893027) (lf 893027)) (lf 3342661))) (node (node (node (lf 1335431) (lf 3506557) (lf 1335431) (lf 1335431)) (node (lf 26941189349391) (lf 138554572243056) (lf 26941189349391) (lf 26941189349391)) (node (lf 132506252353737) (lf 15235481688) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367650955440)) (node (node (lf 1155085) (lf 963864887183458348) (lf 1155085) (lf 1155085)) (node (lf 1107986675349635222) (lf 8486529193584326639668) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 66526963769369) (lf 101164599672846) (lf 66526963769369) (lf 66526963769369)) (lf 13872496543863466164312)) (node (node (lf 810731505810817156) (lf 1080989263820882020) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 15369576645) (lf 1022425976594284558) (lf 15369576645) (lf 15369576645)) (node (lf 107598678076773038304280612) (lf 14899396630) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3326229)) (node (node (lf 8412526037914533249156) (lf 131953475846196) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 130306155323589) (lf 1044959918857977888) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941675) (lf 114361021104176) (lf 1941675) (lf 1941675)) (lf 3178833))) (node (node (node (lf 1613957) (lf 1089582) (lf 1613957) (lf 1613957)) (node (lf 16174686381) (lf 1117005965339246622) (lf 16174686381) (lf 16174686381)) (node (lf 14564352149) (lf 999880490532110348) (lf 14564352149) (lf 14564352149)) (lf 2007251)) (node (node (lf 81605370651179753903570950) (lf 136348368306222) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 16711622825) (lf 117656200593466) (lf 16711622825) (lf 16711622825)) (node (lf 136904298930329) (lf 6051252713483388846100) (lf 136904298930329) (lf 136904298930329)) (lf 1040507)) (node (node (lf 3825475609) (lf 376862) (lf 3825475609) (lf 3825475609)) (node (lf 8486430125394151096454) (lf 1022431474555158548) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143297191) (lf 114359544709146) (lf 131407143297191) (lf 131407143297191)) (lf 3227943)) (node (node (lf 3825541157) (lf 117661435084876) (lf 3825541157) (lf 3825541157)) (node (lf 43435743043599) (lf 1022413883576811558) (lf 43435743043599) (lf 43435743043599)) (node (lf 8389501029) (lf 118759872987196) (lf 8389501029) (lf 8389501029)) (lf 3490139))) (node (node (node (lf 598057) (lf 737285) (lf 598057) (lf 598057)) (node (lf 31339638464533) (lf 8486313016404165951532) (lf 31339638464533) (lf 31339638464533)) (node (lf 1098999269451923604) (lf 114358605185036) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 8121131061)) (node (node (lf 5436219409) (lf 125353251864634) (lf 5436219409) (lf 5436219409)) (node (lf 16980091053) (lf 9298194966416557129828) (lf 16980091053) (lf 16980091053)) (node (lf 15034212566) (lf 107762072190996) (lf 15034212566) (lf 15034212566)) (lf 1720444884832141422)) (node (node (lf 1269906) (lf 112161729380396) (lf 1269906) (lf 1269906)) (node (lf 14027399367) (lf 1022431474689376278) (lf 14027399367) (lf 14027399367)) (node (lf 136905372803303) (lf 999900283083882528) (lf 136905372803303) (lf 136905372803303)) (lf 3211577)) (node (node (lf 3154485291) (lf 13825458254) (lf 3154485291) (lf 3154485291)) (node (lf 122609439662223) (lf 16845766704) (lf 122609439662223) (lf 122609439662223)) (node (lf 1957999) (lf 1818844) (lf 1957999) (lf 1957999)) (lf 3457383)))) (node (node (node (node (lf 286731) (lf 3252619) (lf 286731) (lf 286731)) (node (lf 103915728511141) (lf 138553498501216) (lf 103915728511141) (lf 103915728511141)) (node (lf 101553310987325458780586000) (lf 124809469542470) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 13577312605488510795824)) (node (node (lf 1812045835) (lf 1089662) (lf 1812045835) (lf 1812045835)) (node (lf 1515687) (lf 131948912001070) (lf 1515687) (lf 1515687)) (node (lf 135804653068487) (lf 6493974567954688507918) (lf 135804653068487) (lf 135804653068487)) (lf 8523800663)) (node (node (lf 12013723795) (lf 1117005966212005966) (lf 12013723795) (lf 12013723795)) (node (lf 14161600707) (lf 15234859020) (lf 14161600707) (lf 14161600707)) (node (lf 1013431976446263456) (lf 6789149499130388987926) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3326221)) (node (node (lf 1351717) (lf 16107044910) (lf 1351717) (lf 1351717)) (node (lf 42336231399437) (lf 1022407286104293408) (lf 42336231399437) (lf 42336231399437)) (node (lf 909411) (lf 14765293604) (lf 909411) (lf 909411)) (lf 3260743))) (node (node (node (lf 1335443) (lf 3408255) (lf 1335443) (lf 1335443)) (node (lf 11142328842320922066958) (lf 16912466044) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 8855446076609906966672) (lf 1818723) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 958547)) (node (node (lf 112709673787531) (lf 1116987274514333740) (lf 112709673787531) (lf 112709673787531)) (node (lf 11511308765289616048152) (lf 1026919679543509044) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12691900407449987383320) (lf 114358739402766) (lf 12691900407449987383320) (lf 12691900407449987383320)) (lf 136905775456441)) (node (node (lf 10256777031044749778950) (lf 1135032459349426276) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 47834058006599) (lf 1044959917650018318) (lf 47834058006599) (lf 47834058006599)) (node (lf 128108474179749) (lf 7231844337501482516506) (lf 128108474179749) (lf 128108474179749)) (lf 3277079)) (node (node (lf 10846892702916925472774) (lf 13690830906) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 130306155323533) (lf 1022413883442593828) (lf 130306155323533) (lf 130306155323533)) (node (lf 1958059) (lf 127555160834096) (lf 1958059) (lf 1958059)) (lf 3408215))) (node (node (node (lf 319495) (lf 12080701492) (lf 319495) (lf 319495)) (node (lf 1080961228892078224) (lf 1117018059967332382) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 16443482329) (lf 6493974566855176880140) (lf 16443482329) (lf 16443482329)) (lf 2023635)) (node (node (lf 113259362508934) (lf 918833288956182580) (lf 113259362508934) (lf 113259362508934)) (node (lf 11585104750433446281242) (lf 1080989262411497530) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 1558312547387064346) (lf 999887088138846228) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 2072701)) (node (node (lf 10805780631) (lf 14362001438) (lf 10805780631) (lf 10805780631)) (node (lf 1646665) (lf 15234924564) (lf 1646665) (lf 1646665)) (node (lf 1908841) (lf 127553684439066) (lf 1908841) (lf 1908841)) (lf 3440941)) (node (node (lf 7046897705) (lf 131955086458956) (lf 7046897705) (lf 7046897705)) (node (lf 12322920481182758551566) (lf 1022435873809694758) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 8389500973) (lf 114362363281476) (lf 8389500973) (lf 8389500973)) (lf 3408225))) (node (node (node (lf 1253511) (lf 15033171975) (lf 1253511) (lf 1253511)) (node (lf 101716973740181) (lf 927836086473277484) (lf 101716973740181) (lf 101716973740181)) (node (lf 48934106587159) (lf 127552744914956) (lf 48934106587159) (lf 48934106587159)) (lf 13724936103172250566708)) (node (node (lf 14026940559) (lf 138547391594554) (lf 14026940559) (lf 14026940559)) (node (lf 1548449) (lf 1117019159881777254) (lf 1548449) (lf 1548449)) (node (lf 1843297) (lf 14765162516) (lf 1843297) (lf 1843297)) (lf 1720444884832141422)) (node (node (lf 18144022454287) (lf 123156845821996) (lf 18144022454287) (lf 18144022454287)) (node (lf 14564270277) (lf 138003608682518) (lf 14564270277) (lf 14564270277)) (node (lf 136905372803301) (lf 108862389141536) (lf 136905372803301) (lf 136905372803301)) (lf 3359035)) (node (node (lf 11611234443) (lf 126458199326806) (lf 11611234443) (lf 11611234443)) (node (lf 8781587041621250719886) (lf 1022435875017654328) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 7584210991) (lf 3391851)))) (node (node (node (node (lf 548899) (lf 3449251) (lf 548899) (lf 548899)) (node (lf 130304007577741) (lf 136354743648356) (lf 130304007577741) (lf 130304007577741)) (node (lf 132505178595533) (lf 1022435876628267088) (lf 132505178595533) (lf 132505178595533)) (lf 132507057856721)) (node (node (lf 11476770955) (lf 123151745007623) (lf 11476770955) (lf 11476770955)) (node (lf 16577405095) (lf 1135039055815114798) (lf 16577405095) (lf 16577405095)) (node (lf 9076770979996205891734) (lf 999887087736193038) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2040055)) (node (node (lf 7748434236364146507923) (lf 1035945570965700694) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 11953832472922519257092) (lf 1130485979371716622) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1876195) (lf 96767089967126) (lf 1876195) (lf 1876195)) (lf 3260687)) (node (node (lf 99517413499043) (lf 12080070708) (lf 99517413499043) (lf 99517413499043)) (node (lf 12249124497688531386380) (lf 1022420480244023328) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 811083) (lf 103365233573926) (lf 811083) (lf 811083)) (lf 3391821))) (node (node (node (lf 1089541) (lf 3539327) (lf 1089541) (lf 1089541)) (node (lf 62125695688745) (lf 131948911902750) (lf 62125695688745) (lf 62125695688745)) (node (lf 6107619411) (lf 15571116136) (lf 6107619411) (lf 6107619411)) (lf 974899)) (node (node (lf 918813498284261508) (lf 3892690949) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12416622761) (lf 9150666023434607001652) (lf 12416622761) (lf 12416622761)) (node (lf 14564384921) (lf 127552879132686) (lf 14564384921) (lf 14564384921)) (lf 1121531563521933528)) (node (node (lf 1253401) (lf 1117019159478976517) (lf 1253401) (lf 1253401)) (node (lf 98531217785703672605851654) (lf 1022401787740766228) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9003074083391570215076) (lf 90170288537626) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178785)) (node (node (lf 15503515811) (lf 15033172026) (lf 15503515811) (lf 15503515811)) (node (lf 8117504253868195217548) (lf 1022424878559035428) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056363) (lf 114361557975096) (lf 2056363) (lf 2056363)) (lf 3211609))) (node (node (node (lf 1368199) (lf 1105978) (lf 1368199) (lf 1368199)) (node (lf 1482931) (lf 1026915279751725100) (lf 1482931) (lf 1482931)) (node (lf 16443482309) (lf 90169349013516) (lf 16443482309) (lf 16443482309)) (lf 2056371)) (node (node (lf 2214731791) (lf 1026919680013271092) (lf 2214731791) (lf 2214731791)) (node (lf 1548349) (lf 138546921832506) (lf 1548349) (lf 1548349)) (node (lf 15101305037) (lf 8560027921910960783380) (lf 15101305037) (lf 15101305037)) (lf 1711436586065690684)) (node (node (lf 12416393365) (lf 15435874334) (lf 12416393365) (lf 12416393365)) (node (lf 7047028807) (lf 1022405086409916438) (lf 7047028807) (lf 7047028807)) (node (lf 62129454243881) (lf 999889287967440928) (lf 62129454243881) (lf 62129454243881)) (lf 3457327)) (node (node (lf 15637749927) (lf 117661569302606) (lf 15637749927) (lf 15637749927)) (node (lf 122609573945543) (lf 1022418282294476848) (lf 122609573945543) (lf 122609573945543)) (node (lf 16175177933) (lf 14765572166) (lf 16175177933) (lf 16175177933)) (lf 3375461))) (node (node (node (lf 1253509) (lf 15301927012) (lf 1253509) (lf 1253509)) (node (lf 103916265447573) (lf 94566456180780) (lf 103916265447573) (lf 103916265447573)) (node (lf 12618104419557713788950) (lf 81373390077966) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 16712114357)) (node (node (lf 11879587985) (lf 112159112249420) (lf 11879587985) (lf 11879587985)) (node (lf 12685090993) (lf 1022398488668962828) (lf 12685090993) (lf 12685090993)) (node (lf 193520556703776) (lf 6789095455934860443670) (lf 193520556703776) (lf 193520556703776)) (lf 3514795)) (node (node (lf 1318945) (lf 136350985551916) (lf 1318945) (lf 1318945)) (node (lf 15638143177) (lf 1022405086678351898) (lf 15638143177) (lf 15638143177)) (node (lf 136905372803241) (lf 14899478560) (lf 136905372803241) (lf 136905372803241)) (lf 3506491)) (node (node (lf 33538393350181) (lf 14362329174) (lf 33538393350181) (lf 33538393350181)) (node (lf 1712209) (lf 1022424880169648188) (lf 1712209) (lf 1712209)) (lf 8523735119) (lf 3375473)))) (node (node (node (node (lf 1335429) (lf 3391869) (lf 1335429) (lf 1335429)) (node (lf 8707655931444491223180) (lf 136354877866086) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 132505178595473) (lf 16846028880) (lf 132505178595473) (lf 132505178595473)) (lf 1085498367919587536)) (node (node (lf 13624270987) (lf 810742499852582956) (lf 13624270987) (lf 13624270987)) (node (lf 12013854871) (lf 1026919677798334516) (lf 12013854871) (lf 12013854871)) (node (lf 66526963769431) (lf 7305658328797149446158) (lf 66526963769431) (lf 66526963769431)) (lf 2039929)) (node (node (lf 1243022086067363844) (lf 138547391594586) (lf 1243022086067363844) (lf 1243022086067363844)) (node (lf 125907840311491) (lf 1130491476929937422) (lf 125907840311491) (lf 125907840311491)) (node (lf 1876069) (lf 108861718052886) (lf 1876069) (lf 1876069)) (lf 3195157)) (node (node (lf 125906229469349) (lf 12080332852) (lf 125906229469349) (lf 125906229469349)) (node (lf 121510062301387) (lf 1022435873407041568) (lf 121510062301387) (lf 121510062301387)) (node (lf 1958125) (lf 101166881374256) (lf 1958125) (lf 1958125)) (lf 3408207))) (node (node (node (lf 565253) (lf 1105950) (lf 565253) (lf 565253)) (node (lf 11216124826914795094032) (lf 927853678659469342) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 14430134467) (lf 78074720927756) (lf 14430134467) (lf 14430134467)) (lf 111830139851395718072385586)) (node (node (lf 1171471) (lf 117656670355502) (lf 1171471) (lf 1171471)) (node (lf 12416622745) (lf 1026932871938015290) (lf 12416622745) (lf 12416622745)) (node (lf 15101272217) (lf 82473304375316) (lf 15101272217) (lf 15101272217)) (lf 1121531562716496056)) (node (node (lf 5972893719) (lf 1135043454465704056) (lf 5972893719) (lf 5972893719)) (node (lf 118211393151171) (lf 1022413882368851988) (lf 118211393151171) (lf 118211393151171)) (node (lf 108203214782563847118798886) (lf 101165404979226) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3195173)) (node (node (lf 3288670247) (lf 16643981370) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898083468) (lf 124809469263908) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194661) (lf 127555697705016) (lf 7584194661) (lf 7584194661)) (lf 3359067))) (node (node (node (lf 204817) (lf 14362001413) (lf 204817) (lf 204817)) (node (lf 1466515) (lf 7896017206044386557996) (lf 1466515) (lf 1466515)) (node (lf 1098999269854691524) (lf 999900281741705228) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 9224480056518695862450)) (node (node (lf 3288473613) (lf 1135006071070359604) (lf 3288473613) (lf 3288473613)) (node (lf 68723570810925) (lf 9298185947122674466894) (lf 68723570810925) (lf 68723570810925)) (node (lf 138553499295948) (lf 7969822183543728963604) (lf 138553499295948) (lf 138553499295948)) (lf 1139548161054703804)) (node (node (lf 14564139161) (lf 1032222) (lf 14564139161) (lf 14564139161)) (node (lf 5973352521) (lf 1022413882503069718) (lf 5973352521) (lf 5973352521)) (node (lf 66528037642281) (lf 7674638256163890004000) (lf 66528037642281) (lf 66528037642281)) (lf 3424565)) (node (node (lf 12416589993) (lf 126457662455886) (lf 12416589993) (lf 12416589993)) (node (lf 131405666967695) (lf 1022435874480783408) (lf 131405666967695) (lf 131405666967695)) (node (lf 15906676909) (lf 14899871824) (lf 15906676909) (lf 15906676909)) (lf 3506533))) (node (node (node (lf 1384593) (lf 16644087928) (lf 1384593) (lf 1384593)) (node (lf 6936804533563976614036) (lf 1116987274044571692) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 122610110881991) (lf 7305586271203111387150) (lf 122610110881991) (lf 122610110881991)) (lf 2007269)) (node (node (lf 1543675923) (lf 1080976069681348684) (lf 1543675923) (lf 1543675923)) (node (lf 103366442483872) (lf 1022413881831981068) (lf 103366442483872) (lf 103366442483872)) (node (lf 123710025179345) (lf 6493974572352735019030) (lf 123710025179345) (lf 123710025179345)) (lf 3227913)) (node (node (lf 1297089471455625232) (lf 475182) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 6107537483) (lf 1022420479841370138) (lf 6107537483) (lf 6107537483)) (node (lf 9150634525732254580904) (lf 91270471270436) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3547567)) (node (node (lf 33538124849165) (lf 16107044954) (lf 33538124849165) (lf 33538124849165)) (node (lf 62128917192783) (lf 12617277500) (lf 62128917192783) (lf 62128917192783)) (lf 16175194319) (lf 3482023))))))
set_option maxRecDepth 524288 in
private def p27712 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xb6c46c479587ee1b0c2db8aed15c62b44497893115ce022416085f101ea107c2128aad04422b7c56d8a7903560e042e881e905b22ed43ca81f917b12b9607c80888593057c49a864b0c861ae42bb857505912b8649789311dcd29960bb82fe85932fd46028ae114ca0b6416d826514f20b245a84ae18b5623a44738efb15c20222532c6570b56190c4d182830086299449880891dce2b8631280f905fd299616e89710593010c2d582470c4a0bfc07c88770111057e49a86570c96190c0af856f180a0b2435d8bf502ba05641418b5104ca2ab454f82ff05ba091c532415f8c96190c35b815f0d7129ce16f8a72926b190c32582bb0d763bbc50c85ab126a3bf478086251de63c1432586430d761ae42b382d7097a2b9457085f10d1a1be2782c6430c961ae42ba85770d7616d42d584ef186612d4271824d011238e402983ee9e071c2440d872a9e0330b428284b5185a30cc271841709bd3bf6321864b05763bc626186ba926b192c32182bb0d76130c77786430c960aec35c85770aea3bc449a89330d7616ac77e8ee70c4a3bfe20f84b509c630ca77ec935126616ac2638ef11dce10a43124efb91d2239c7734ef98e7e1bf277bc4af0e0301a438087ba9deb1ee440787a89de7307c2da804700820ee46048b11072223ea778c933126a0222777c64b0b56190c2b7862105ee1ae2776c0ef01113bae0af80889dd3059c5c64169896a12520b3c1690052059a773c24d04960222772c1e905ba0b4226ac13d029611da234c2d11d121352230c4610c8e11a2744c7790efe1f22738c6cd1ce11ec640b87b08fdb16743058e890fd91e963ea87a49dc703ec0444ee18efe1de276fc5eb0dd93b763ff87e69db70d0c2a4482b90561dbc374c6c70dd218dc1664ed99c46207276bc43709993b56365816109a11e76416879c9da70ccc29e4ebb8fa63aea36fc5d50dbd3b4620b83ee9d9f0e0c1da4e6f86e202223f7c7c10fde39ba766c73d1d971c040344ec98e761da640787689d8f07742c0476d8f961db2762c43708ed3a862588ea08f7f17ac3df46f98df21b9a761c7f30b39207e1998dd88deb1bd440f4e7387f6183a37cc6c9105620bc37c86f5103a1f04739858b0dad3a16364837f0b9a3a12760c6f9103a1b4a75fc32907691efe36487d30f7e3aea750c43909291efe3df86e70df218ac7504ebd905a1efa75dc6c909a2133c2c98e968ddb1b1c3764eb9810202140c24eb78f9e13da75ac5f70dd91f4e362882b105e1be437a881d0f823ad237bc6f70fa53ad626884cf0b1618bc3684e818b9e3a02759c43b087a00d2758c38b071200d2757c6c70da23ab673e8eab8d8e1a342f886e89d53146430083430d321532753c1d703a214ca752c5190a3a06e2737c4cd0c7216723cac3971cde1e5431c879b8df21fb42ce47538f361f543a94ea38bb239240dc47c78dee1f1a750c81d0da13a7e2e68e9d8d8e3a6c368881d0df21efc4158e169d370e042fb86c70c5618bc373842f09990e1e41087c0870b0e1c1c28034885f10bc3e04e999cf620c274bc6350dcd3a5628d851d00693a4e34786e68f331ffc3cc4e9189b617843714e8f8c1a3a3640f88210ff13a2e6f787f69d1320b43fb4e8786fe1b1c742c82f0dea1f0441586f9103a1b4431784cc9d0717ac3734e818dae39fe40e86f910561b9a73ece6b105539ee40b87e49cf3079c11a822a9be737cc2ce4e7785ce38aa73ac247043939ce36484cd0c5e1b52113c58d0b36183c11383ce8dcf1b1c3734e7189b219ec36e4e6f899a0e5c3df882d0f2939b63df8e6b905a2072734c7ff0ead08be36381eb045e1bbc3ab87ff1065399e34b8e6585761af2731c2b100d21dac380c7f50e01398618483468a87015c2a181b8851301140e88189034d09fe13f86490511397e38f8e5d90361ce272dc0dd02f5042608581090cbd396634e81349caf010c12b825f024d395628186249ca7010c0ab80889ca314642a385ba9c9f06240d24e4d8d060a0a725c3d309fe10b2724c1d303a208721f0c3e1061a0d12723c36506ce0ed2722c601070616ea721c05703aa0222720c107024d38fe0e582ac9c7b123c245865e9c770d9c1eb84309c7301641b580889c6f35e43048d709c6b0bc46b04e33843202d2718c10704f2049a717c0b5016e179410e40b5808202d239fc81b0e7d1e2640c87888db31b143b787770df21bdc40e87c7099e1344317858b0db105d606181749c5b03cc05b4e2b8d9a176c33c86de9c530b1c713c2c9011138961ba80888b0f161c2c6863f059a201440b87729c4720b43b74e219c2213ca217c6f5105d10ae2158081085d387e1fc84f69c3b1b1c2fc81eb0dda38141684dff8a2619b42e58dfe9c371b342f1867b05ce1b7a70cc5170a61385e36385f707021b9c31a84cc9c2b0b041414e1382c20b52708cdef0f991b8636686e09c1f0684706c517065214da705c66b0b9e0b7c3694e098cea1aea703c6c70dd61bb431585850da53816417877190421dc2701c2530599380636686de9bff064c2944dfd87f213ca6fdc6c70f7e1f0437c86f5103a20bc36885850dcd1e9e38888190f4d37e636386eb105e1bd43e0837f0ba237dc31c84cc9bef1b1c2fc81e71beb1ba42ce882f1be720843f74df18d9205841684def905a20aa6f6c30d069915ee1be8333079515e62bc80870af5) (q (ReplayFast.packedGroup 6 0x21e42e3866b0e9d229e470804702be229c499475d8a261f5c3ae852704d6153c15486b8974b19a42e386d38d8a1b4a488c51912211d863b087518ffe1d425c3c043008a2d666c28ce504ce36c24a1c4bd08c124ee020804708460efa36ac6c50da9247e0f58e029223159c34986c28eaf17e4023815f03d6094c16687750ef21ffc3bf8757106e3aac49185670d86242646c81ad046208aa478c5ff083a189246cc567119717f431048c98326360a459c437099d20ae3698e6b10551e8e3ff87a2914f171c33586c511e2232c0f587dd84a60b343d0cec10edd1d3e3628ead0da514c629888a700f201ac3d08567003e06e43a788c900ea010400d806b008a0bd417788ef044a032c45882d91afa36041148c9a8e9f011c0af892f0576010c020804505ea0bbc112827f1162064c46f46ef84d617d63ee87ff0ec114c646485f5114e011c0af892f0cda1e842b3893b0a9e144c15d874f0a620bfc45882d70b96079c4a188ef0a4e1b1c12986ef0fc11d3e33685130462091c45885cb03ce149c3ed88170e9e080416c88ee91531f6c40b874e8beb23242fa88a791be226633b88988beb1e842b3893b008e057c49781931162091c298c5f512861a3429848a58b5e189244cc043008a095c46c47f383262eca3f7c1bd17a11f9e5da80688fcb17fc20e861e8f4319d42db46ff848e087a377cee105991b0e2fe854a8b6f0aec34b86b882bf145c0af45318082011411282d705c6237c10f86c703ca23bc3778253105e1dc416644258fca205c3d0415f8ce615bc2984027884a0104022815f0ace009c36185b70dfe187410f87e7082e1fbc3f9890911651fce2e38909114a3a7445447ef923e250c477893b116224440f4868d0be2172c1c087ef104220bc37747e78c3a159c28986c30fce1724453891f128623bc49d88b106fe07a42f8859d0fe61ffc3e2837f1daa226258dc4b50925229e02180470d861954321866908ca12d448488b3115222b4453837f0d1a37ec76b4909808201144844a9b8ffe1f72484cbe7178a07e458847e7921223f4471890511461a342f882dd1d011bfe212804300820114023815f0ace009c36186570caa16d42d586430c4a0ee437f824708ca1ad414287e7121223f447188a30d1a17c41648e808fcf010402387e691b30aec14248c1897a11923f3cc1f18120e4458846ff8a26247c4a188ef1276241434685f1048e17241bf88b103d237d225cc5f10a7912b640786ff00d1109625686430c9623640af85770b56109431280270fce230447485670a9e147c36186570c0a1a7c60f8bab01ca2a6c35a8bf5028e093404484b902a605645ba8b51009a00ec58d8c1506a62d6412381ab178a071c7314b7980d23be40ca4b598cd2171c28982850506063c16b85270da62cb63ed881710452c6e1a480330cae192c0dc82a69537307c321864b11d22eac072869f18520d7c0a484f108221ea43dcc80f0f7212ba256c6430c9623640af85770b56109431288c111d2159c302869f0782307c5d580e516361aec614814909e212b41a58a9b01da389a256cc1f18520d7c1e086550c9611ac25687b9101e1ea42098b2d1536125c0768b5582a20222596c38d068e39840168c09072238b45884b1b963612e404480ed15362c7e23f8c3296370f041a58a9b01da022461984c709c52c5e58f8b2d163612440b68b16963f05c40b78b5509222e1a474c93111d21aea525cba516f22c7c248817316b1242e3da872990321ca2474c15b11d123062d585b500a601641f78a4b0d6a23044858a9b983e30541e28b329217195402a80590c96125c4858c2908e63052460c05516e910960af88d9084a192c3218a9b0d7618742bb88c11c4d30460be8a9f953e1cb2460cc2917ce1954325805500a6015c02c8b7516662f5460a8497045211cc4604bd99822046c3dbc7b70e3f206c38f4425885210945ec4e5d94d60b6c53b4c1186b612ba5ecc4df18592ed653986fc96df1ee44078ae78e7605fa54dca9b08523bfa571c1471cc51c6611f80c50eb61f2c38c4a9b8d6a15dc26180891497015c02a864b0cae0a9a49ac0ff02551f9e0af85670aee153c01388d90b5624d431282bb0c96190c35d86570d861e543f38a4b01de130c0444a5382f61c2672e87088fcf144c54d8a950be21a3437788330ffe1f9c25a84c315260224769841f1521292e32586430d76195c3ca8a4b17aa2ccc1148be694972b8c2da85ab054206e4019802b005e05ac5258ae3083e022425c84e706920fd2525c6550c9613a41a38b2d16de2e1c24c8c1102e6292c529833314912b8e2638ae18852022256fc66d100b205c402863e95b7203c3dc4ad18e6e1c4640c8710955b1ee454fc80f0e7524d649a864b0c8629e615d86ba926b12f449a4a7390361c2249ac15f0c96195c35a879511b230cc27384b91dcd24c60ae88e981ee02223cac05500ae0a9a164c2dd05b6227a0afc6430c960aec35c402791b2194c32585ab0c86057c164856f0c42187c29886b90a66077c07d80470112009c0ef82c1048e068a164c8d90b560b243ca81df0aee188246cc64b0b56190c2ba861f06e61ada3cac2c902be24d43ca8ae1180a093446c47958592057c49a85b70b56189431085670f2a301446c80f504420b044748a73153d23a616d89a291b30b0446c8e2911ce0b6c46b48d991d2) (ReplayFast.packedGroup 6 0x3cee6b98d6f08e63422192c5dd064a386279cc2a9050118fe3e3863e9e37176c78d4f378136032a79ac67509821aea3f4c6f510251f8e0f1857c87a30e0421b87e30fd20e1c3d287b309a60f440b984789e671364231475b8eb61bf2798c157024d3cbe79184d08ef31de41674f2d81360342785c5dd1e153cae28b832908ca3ca608481269e4f35e46b986a51ad108fe37e875b047d3c9626b85109e4739b43694f218cee0a0a78fc12d1e3b1ca43794f1b8cf2386278cc4d7065210e4258867f08bd3afe20a83830bba135c75f4f178bba3afa78ac5e10db93c4e04d80cc9e23094c16a4f0f8b9a1b42786c5dd0cfe3c2e1948e188af70fe42bd4f098bb639c2783c6631e0b17347518f019cda1b42772c0ef019d3b5e2f08e009da7178426e86dc9d8703e40c24ec188fe1322757c6f709e53a8e21b8e8786fe133273cc1cb1cc5392e0ec81aa9c6b19c435c4e3183c215f2717c3810999384e1228241011137c62e68eae962f127c3534a4b83d60b5249ac1711aed247e07680ce9167079c3fe43ed8b5a0fb2416c30906911d76336875c8e33036438c44698d9611a2113c5fb044d20860f48df0813f014c04f481b962e292a40cc0571d4516260208e2e8b0f16242c348178d223b4a40ac5c11d0d08be2fc822e901f1b2c709457b8be615ea1cfc39f1d812036365891e9017013449a44b98a2a12e23a7c5d90e9d202636388b2900f1b2c77248038d923b5a3ffc5ef1cf11fd61b98e4a8fb3055c71847d585e638d2168c6cb05a1149628985248a7b145429e4195807a065218bc03f062d0c6601f8318815b00e405640a9807202a2055c039015504b6026812c82570134095412f809a04ba094c04d0251047601d811c818b012c06240c980960322063c04b018d06c602781b08367013c0d941af809e06ba08fc03b023d0c6e01f831a823700ec08d433780a20cda19cc05106710cd602883348677014419d46eb8d8e1baa29fc5150a7d1e5e41087968f5720843ec4703905a1c0a3c2c7f50f091d263fa87488e831fd43a0470d8fea1c3238bc7f50e2d1e3e3fa87aa8f1b1fd43c74783901e1e0a3a3c80f0e8d1cb6407872c8e43203c390477f901e1e323b1c77f0ec51d563bf87548f671f543d947fd8ffe3b0a3f5c7ff0ff91f6e40b88148ebf205c3af4787902e1f6a3bec77d0f0d1ef63be87bc8f5b1df43d647938efa1e4a3e5c7cb0fd51dee3e5877a8eb71f2c3ad474b8f961d2a3f8c81b0fe11bc640d86f08f03206c3c0474390321d0a337c80d0cdd1fc6405866e8c7f202431f4705900e18fa381c8030c7d16763f8859c80d31c1403446fd8e0601a237dc6fd00d11bce37d806880331bcc00c46f18de200623bcc7790efe20dc37342cf82c20b3c31e86c705a2166c31b85950dce1f0641788210f82134a75ac6c71d690b3636582cc85ab1b2c16a42cf8d960b3a169c6cb05a51b4636286d08daf1b1436b44d18d921342266c6c90999133e36484ce89a71b2426945278a26149a294c5130a5136062ec8d808d8714643614c93882e324a470c5d711c124ee2eb893a804f1b3401346df8d9a1b7a72cc0551cb1150e0e985429d4f145c7534e6180b23982748c6cd1d213bfe2fb8e9287c301641f04e4f83a2393a720c0431c8106e602b81b8869301641a4434d80b20d321a3c059068d0d1602c8344869701641a54ded80b237b20d2c045034902ee02080ba816f010405b43118a360c42093c043024d034602980d08a9b14642a6413580aa04d2067c053019d032e02980ca819b014c06640b9808202e205ec041017914ce28b85328a6b145c29a454b8a32152a2a4c5190a91068e02281a2835701140d541a7808a069a0d4c04503510cae023832a9c171b1470545378a2e14da372c6cd0dc91b8e36686e28dbb1b3436e4e8180a63a020afc5d302bd3a9602b8ea49be30b740b086d91be13bf60fd81f718ad027e065809d013e16ea77dccb702de353a77ccdaf1b521a946cf4ef38692146c187865e9de3197c08b8eda888310fc22080349ddf35ac6e284f11b8d3b6e2d98eda97b3051401f8bd89db716c40528e949d830f4c27d842c9d0303bc1ea8e809d5b191432686b69d03027c0664e6b8ce615bc35b4e2d8b96064c1004e278d2a17fc28c85671db5380e33a8ef09b03092443c4d7d8d2a19d46abc4b50d7534be2fc85f11529230621c84648d8319d446046bf8d7e19043604d0382a6054435d4c9b8cea112432f4c938bfe0e0c1f84bb59aae333c1338d66970f324c68181731a5d250e011802502c923862ff84170c49229e33a84c10d6d21e62ff841f0c49106e2ff85750836187a3d0c6c50f4101ae44c806a8a6307ac3ee406b8a6201ac415c041008a0b5c3a782c9119a0b7c450474f848e0892035c04702be1d3c2e7806b116a235c46681e70cd223843eec5f90edf1b14415406b8d8a011c0af806b1186239c48f876f105a2074705406b8d2e19ac2e786c5032601ac45c825303d20b343b7882d0cea1d723abc043008e250a035c193003601d403580cb0576007c02280790eae36140dc82ed11b11d5e0228c9d170e0bb46bf82291b051d3e453884d0e9e19ac362804702be226c45088ab123e171c3d0474f8cd61b14023815f00820114123821f11b207942d9874f118622e42e387dc8e9f1a5c362804702be1d3c3ab88e68e9f))) (q (q (ReplayFast.packedGroup 6 0x17ac2e184051d0620cc3f5860b0a9e1b942994521a14e18ac735898b2156263c2028e830bd6172441987990fd6182c29090b0a15739ac4c5866d12fa295c4c985d5215939ae52b8993214e18ac31786610bb61b744c38e870f8e20d4741898f02be11347358693215542c61c9837f130d42be2f585c3080a182a856ca571f5e264a840c1e90599295e85386610cc619a433585cd1322262c4be90ad105e1bd452b86d7131e174c2b7853303424202856c62b0dd5429e3308981214e20bc85789930cc619a485650afa15e25f44c085e11f5d42be853882f13021984333866d215b26444c58f0b21573aac4c650a7a14e2602854c1e912c1429e37a90a71326198476950a78cc619a452b89911316263c852c32902bd1b963328667131625f40d089610dca25fa851c69b0cbd1b960f489870cc6264c332898b0bb618c4315862f0cc21bac41783870ee20b3416b86e5099a13741bf8980a14317ac343855b20f9427e33d86e0a0fb41f4373509d882a3b3a707c5e51c1d3ce6419883115361f6c29386a9031e3ce284dc5c10dad423e8478832a13306842ef821ca12f0b0435f47ab8f561fe280bd017106142562ad852721221aa2849c55b0a49295e52b85c10da2198c4c850918f56204a52bca571e1e18ac40a8986a107153c73348158bd620543734f89844a08840cb81ef0069295e33a85c10dae1b44334866b13023e2452b83292105295e54682dd14ad3e264be8f890652262a7c4c5e51f12262a847c7eb0c1942362e086d0a11719ac16d86d2a1133a2c37350878b8219ac36850858d2e197a841c97d131642042ee8f88a10325fc16e8960a0ff0ca42334f918bbe3e4283ece8b0c1541ee2bb806b011141e6215843301de0fd283bc10f02221ac635886ad0cbd41d6088810f0cbd41ce04980e9019541c600a800d078a031c19a906f8f261c6a1dfc14d024e1a0c72c8e570cbd0ede2cf85ad07710ece1df85a5076d0e8e1d983a30b7541b608e906b855a41a63b68724a0cf0d44181811b209a0c5a832c53b0361418e06e8039009a03fc830c6fb0c2f1c7c08d46118c2e18442dd505f80ce01940308b6f96de12a282ec5050c490fce3c9873287db0fb41f9505b89e2378a387c3170efa1c3a82cc0fb0865415e03e84c8a0ab0eb4219505381ea10c2828c129002606ba827c36b069541363be8726a09718246f55049810e01fc2184e8f8b823a3a823c357095941160e3803d009a04f4765504383c60ddc35a8582a083132433a86930cbd40fe1ec80cc8227044c32f503d8c021a6c2a5503b81fe046a81cc2570cbd40de13a812684fb0774017810904fa40d629681a6a06714bc2c15031823a0034054502f85320a3432f429f853e197a816c101023540ae1eb8491068940a604a80b6a04f29cc3895025823a3fcc0955023811a0322805d00b0e29408604980e901991ba66f78e230dd1407e32d864d054d18ce319863b203b1b9c80dce05059940660ec81a69d1f3a3c3684ff19d623fc2737c0471cdd405e3ed86a888eb1a2c24f8474a02b18dc1665013820604a2808c0d901ae357a807c091018d403607280db191d402e3968128a0131a6c2a6500786be306a802c68d1d563a6425c422d83d608b2416c3651059400e3ed8830a003061c0ca4fff842206927fec5cf0dad3fee73e86d69ff303c405e4ff781d6033a7fac601036e15327f9c71f0e553fc630085ba9fdf02540b24fed813605927f5c0e901793fa62fc86e69fcf198c36a4fe58e1a1c8a7f0cecb1fc13f8e34386ea9fc31eec2554fdf8d2e3e527eec68f0dd53f6e08681349fb318d42c984cc9e430ae47904fd7906a209c37686eb0b0a3f5631586d09f271a5c7c94f9f8d0e3e7a7e9c6830cbd3efe3e487c71dc220d47df4fd18bc63f3e1738e009f9b180434c83430a913f2e1bb85829f93064c33685269f8f166c16a4fc58ee2203a7e1c9f11f8310dc7b74fbf8dda1bac2ca863705a93ef615a8fbb84ae39327dcc2db10193ede2fc86ec9e43095c7904fa58d2e3e927dac2bb0ce21aea7d9c68910093ec607b81849f5f19f41728e009f5b07ac4074fab857635f27d4c25705720a027d3c16105a53e9633a8a789f470dfc76a4fa19d6216ea7cfc6d11cfa1baa7b1c6011ec53e763408e188b2f165c2664f9b812600d27ccc5cf0da13e5e34a8f949e4717347914f958cee3e4e16086ba9bf737ec75d4f91834214ca7c7c7d30dd522ce2fd88b29f1b153c2a54f8b82c20b542cd8ed49c1f19fc7074f89834214da7c3c0c30bf608b2381c70310393b36766817a9f0b3a242684f838cc63c3a70ac6771c293e062dc82209eff01fc04181849efb02041954f7b8872118a7bcce6d09a13dde03e84329eeb1c7c37d4f738342177c29b4f718b161b427b7c6870cc63d827b6c82f0dea1b427b5c5c70cd21b427b4c09701693d9e0cb821c9ecb056c0444f6386860faa785c5651e153d866fd84cd0b16164c73f86d09ebf38143754f5d8da216143734f5b9bde13342c986e69eb3153c35b4f5789361a9a7aace7d0da53d4e33886930aca176c7158e350a660b9c17282c71ea306340d14f4f86120d12757cf0f07f23abc4134f1582da11da26dc4db1e293d3621c845e9e97209c3684f49821209bc0934f47906a3aaa7a2c38709993d0e18b8f418efa01a279fc5db0cf21b7279ec6650a49) (ReplayFast.packedGroup 6 0x474e07880b4a3a30ea421651cf81c20e4405551cd811e02aa8e5c3530669304609d816d182204aa8e4c1e30111471e09e81cf22df04a4158876d0e612aae09c916f1555471604680d5018d470e2b785d30c41470683a8134a37f05ec76482b0a37b0a74152865ea3770da41a251b98e7205fa149c09301d202da145c2930516197a823c051208d007600e8025011146de00d8023011140c65399030a0d341a408f51b5809a05b4766430b86160caa8d9c00d015546c60938675021146be02883031e8546b60f1857ea35718042a551a984ee3cc28d3c1412059025e04b80990b75465e2419196800f00ec0bf87390e761c7c256800702354696297832aa1cf074487351a3878a031a8d0c173201d418601d9060a33f00ec0a2835f20c14676181853b066d466e0468391015944562ec9114a333136484f519782a63f6a8cac0e90169464e21c8498a3230104078808887ab0f541ef85baa31f0d441818335231b0c5c3c0878a8fcb174c3f2518b88e604aa8c4c0f50742026405c51878202099c08e518583820ab2819c37120652ab60be8aad0951460e27e81848a5b14b4144518182a6120c09a517f8dfa45f63b682aca2f7013c1ab853b0dfa1d2e3a581b2a2f3051408d87b7095145de2468111026945d60e382aca2e70f9c1a25171887212d433a8464a2df3fcc08d516d8f1a3b2c0018334a2d705f472f811aa2d30d941f38f4e9c4b03ec7125167807e0d6c7655165812203128b1c47316e1392672481b8a2c3026c74a515d970a13c45c14be98b6645725a1cb4317622fa41348b40a2bf035c5944fcf8bc619147e7515d84464064110515b857243fa8acc6590c8a0c4c232515784ca050c08e4bad82722aae07f812895531fac3e24aa78a2e14645538aab0aaa2aa23f7cbad0fde2f028aac14902822d228a9c093019544ae895817a855f3b2c35282aea2a303748a7c08f0151406628b851d2031453607380d916512ade26e832a95672adc5594b43a29a2d0c1318b3aa29b09941338bb2855f1dac157514b875a02da5d6c1c903862eb25bcc18716f1451e8a386faa29303740728b049413282450650318e3e40c28a3c71f023d4516011806d016d450e10e914184f243fa89fcc1b09e2309289ec21d056a43fa89dd13b17c606fc5e8513b839a070c5e3511386d2444a89ccc1909e2308a89bcb4909e22d1a89ad107186d2cbe1148b2ea14316fc85051078a2e1464883511f8a121b72485c12b121612a2883d107223e44ce2aa855b14252ade2a88ab6a263035476550eb829a43aa897c0dd011e05b4054912d8e1205f2895c7370e5204a287fc5170a3a43fa504c5170a3228242a98a06a25300a405b4719809e08a438c4b998a462e62893c051009a2d92892c0b70052049a891c64d0cb2146428d8497092a0f5c1a35121986e309c3528bf2a23f145c28c911d943a154c50a511b8a2e14740ee81a6a2330f748105117886e133a88ac2490c491f2e3e586fca227146428d847f0691444653980a8909321344278088908f211c4248088a21f309c60e84f1175144361d2910b86da0caa884c24303c618823cac64d0cb61e5287ec04321f9441e28b8519220b285c5128551143d440e1b680f5075210ca82ac3a908bd1d6e07a9054847b1d6c11e510181ea10b287fc1db034d2db66078c2308e62db287ec107012a3a5287dc5170a3243e604280830af943de1c084d0a1eb0dd430e80fb086143ce2f590f18d0e1b9a7c8c6811f2143a602690e919051c0638084a89c7f1bf43b68e3ea1df1e343dd50ed8bbe3862875c105024d43a602782a1194139663c287ba853f396414f50e78312068a769c67b1da5439607980b488eb10dc23a50e38a6e077470c50e18bca088a849c6652125437e0758f36a1bb186c30a85baa1b7189c17e86bea1b338a404485770d7d435e0ed81aa9f2f12d47cb50d58b8e154c79c50d388ca0ec42314fd388723f4a7b0c68f086e3d82791cf231d453d567aa86e6a1a319ec36e50cf8cf61b7a314cee70c4f18a42cf8626a19b175c211861e902f145440b4e6d8da239b471750cb8d16127c3f4c6d10fd21a9a864c53d0d4e0cb424d8492a18f0d0c34c849295cf12b457350c586fa0f2a861c55b0d4d391628c8e44a18319d476950bf90621f6c35350bd9bde3aaa706c67f1c1942ee34081a121730b8c1405091a122149a3f0c7e1132542de38580a88eb3037c11e80a914e61d6285ac4dd0dc51f8633d87e0a1671f6c3fd47e18fc2263c858c5d51ce142b62b185fd0c3d1f863f084d90dc11f8626d89810b861f844c8852105ae39c42f185db12c2262c2ad897f03d20b944be82530326149c3eb90ab9c460b32382c7fd0e09429e80186e6a10b2a6c3e24f9383ba06aa3f0c4db0d9a136425e8e710dc216842de85e30bb60b5c4b0898b1f2625f40c987e11e8f117c230864f087a263679886ba8fc3262c2908313087614a423187e102321d8c1368251210914863308521131226344c586650cda26444be84bd1f2510ee327843b0d6e39ae1b8832a931b26344c985db0a4239c44c44a578aca1af24c6c5211312198c4c884bd0cd625f43308f928dcb1f1c41386d68a4326543178661214e295c4c98521132219944c585db1cd6263c37289870a663a1c2b187c71e8e2632735ca57132614844c886651316176c853862b0cc2)) (q (ReplayFast.packedGroup 6 0xdd421652e58d9607a4937c37d24dd2026404842f885e3a4a971c5eb1d254b8612388e08b2f1b2437388310b2e20ba96fc5190af230da96ec5bf046a3f24454c8a91c594a7e34d929ea5b7094c13645f583263f242fa826ca5b3094c343901d8bf207ac80e41638142058a96bc2350c194b5640287c309994b4e71187d6a5a320bc967c77121014b362b18620a5270e0494952cb953e04ba931c5d31c310c7e931831f06214b262fb86e6a58f176411047dd85ba07a42e787dca49b094c921924d211538fe0e58e3e8e07094c381908aa58b16fc3fe52c3820241b2960c0eb01994afe0e9824e9f0f07a411a8f86a57b371c6e686a51b614aee91e92670c490a1e0228043050d19f633e9038a573097492d5253829a494a95bc1611f7e133a2cbc805070e165a95ac5ff082e188a959cdef21e51b0e34d86c2a54b105c95292ae8c67166431940ad811a03540565259882e4962958c5630c454abe2eb841724e94ab620b92ab87060ee2939c0a124e54aa63f587d0a54f176c29b4fb3808e011429b47638a2a3eca36ac6d50ec620a2952d0b507dd4a8e04b80baa543126c84b529f8c02152294ec16114094a6e2ee83b8a53319cc92d529786c212b294ac6930a914a4e2fd87fca523015c02c854c8e9306bc3a4872ea4db17a4936528f831206e2946c5e90aaa1a2429f512d811e0374896528b8aaa1a243544fa987f6484233bc6771f514a2628a85f30ff94a1e019831f24b54a162df855b0c154a0e1fd860aa503424c3d5c7ab0c1549fe73487eb045618347c6c1ad1f1949f63c3859c87a30ccc1e88816a4f70114020821aa4f305845015277882a49d61c183baa4e7044c0b5527181e602e2937c5d10ff939ce2f68e72a4db1554306526b8fd6183a84ac5bf212949a604b80b6a4cf03cc05e45ad8b3e16b41da52658bde18322a5c6930a95498e02c8341006949860a9813495d31554574525f805a033292ed0e30b023862753cea70371496e29b90e3034549661c185d7192642d41dd4f459d2610dc7a2882ea4af1e6c3fb5255848e17643124f6783da3d9a0fbca9b0fd6149c0fb860ca4a7041409a52518b8e19a4293524f82c23e3a80bd01721e5423e2f585bf21e6156c847524d9eaa42ae40e859521552426484891088d3058437686eb0b2a164c31a8468a4970dac1a25249805600bc0b24f2f86fe3cba923c63d09a546d616f81e7046a382c71687558eaa20a2570c42715c13b668458ed91f71420612982d92101001e0a08006a35f04ec8da507b8aea41ea7f8c5191fe13cae33f8f2a9cb30d6c72c516b828245aa820d11320811ede0a287b6a2f70d448d7516d838645ea222c05122d910ee222843aa0db050c8364ef380b23bca91dc14b247548be1b1922ea01705cc8054c1182063042851cea5214547fe34391fea0e3036c83850638276418a1dfc105077d18ce2c786328c33078430c522986c648a2912c14324492b9602a8ae4a1730ad485c51878286461a8f8c0db23e1468e06d91a2a33b0d748ce518b827e462a8cdc0db233544be09d912ea213176488452458282046a832c1c320c948d61ee8ee4a4630dac91a51a583ba48c281ac1dd206940ce0ee9032a32b0dc48d25001837a4002849c5bf21252fa62d08be8902f17cc40b50ad8ba642b2815c36720553fd634d8ff4a04703548114fff83b23ffa808c0db20214036073900c9e1719cc785480b8272202a25cc68d097143a60e981b88fb3010c3ec50b5812646527b9c04b21d11a063408f729e9f178485a45a386ca3d3a013c5a3004d39861b28e609c9f0114727521b84b6486a192c5710649490e2c2858d203942ee12b82b5217549062b786730b6d3bae0ef8eeaa47f07640d1523d81ea02f229ac67f0a6911761b383d70695112e225845d0cbd43be87784a8a4771a941585239809a04fc2564f9d83463e740d246198c32084c127523789ae13a291ac545068d48ce07783dd1e2548c629781a6a45f073c916c14b095948ae2ec8622a453052c35284ae801700fc3c184ad00160c5a901c0f32405489e0768f368f4f1e9c207522584ce047a911c0f5075a40a2910c7230239487e2cf85af043938960f08e248143028c05085baa43b03ec0f0861d049d479607a91e4a437096401a521988fe139290bc033034948562ff83830bae16ea572c14f15c9396672c8316a42703b404f521186fa0e4a85cc2572171483e323864f0d7546861b38346a0174684081900aa41b1c4439480c7001a04a282bc08120ad482e41b86eca4131a7424b520785ba26da902c825153614a2901c095016939be2eb81e10c3a39bc1da52018b82422a8ffc6631ea947f62fe8548955703fc555503b827240ea8fdc491026906a60f981a8a357097c08b4115868a46ac1a44113822a044a8fcc08d23f138362ee8e0ca3f3035405551f7807e0d6476551f586060d4418b512da25a02aa8f9c369011147c604891a2a3df014457351ed86ce0f641a251eb87ce40823dbc11b0f6e12aa8f4c33b23cf1e4c03451e5875202da8bacecb0e7a05f28a5c0f5229541061b4815d08fe140482083488fcf023c07087e7239d089613391748437086c2d38224a3c7014483051e184c20ab28efc12d07e60ce28eec69b0afd476e0ae9190a14700bc0dc825f2145396672c84a8a3b30dac1a451d7876202da8eace5f02f5) (ReplayFast.packedGroup 6 0x399e51484ef27924f0c9e393b521f6153c9de869f1cce170428c8bef030a2e7c0a38a23112222344af85e902f24e34305860d081639e29e4c51714354f1e9de93c58c8a16da9ded3bd14514f0e51482bb277b2ba496f4e678936399c9de849b0c9a191435d93c2965b2cb429253c38a32145c2bc849b1cce30da9e0c0e31d914efe9db901e9ccf28a4322854f1cce2ba29dec2bb25bd4e369c687f884d7094c16d826aa7772f0c5f281f9161d4ee65e18bf304ce2d3a9dbc1d71d494ed628b8519010201fc2be536b8a32146c9b54ae98a322ba42ad855115dd2ba628b851915d22baa9d9c60917c94ec60828eda841f145c28e820f275f07640d2476184a619b40f481931c5a1d8413553ad86de118a9d5c00d24894ea628c85170af2193432282ff274f1aec1bb8e30a2c304348b053a58c9a145c28c86450af2075c35d93a386ee15f2597cb2f17a14e861b98430a5bb079c96e4f3386ea4df255cc439096219ec7994aaf95722abc2a98ab4a73f28b450d855314454e765118a2d0aaa28a29cdce210dcd4e6621c8496a17b42f44084eed86e63bb29cbc5c11d393c761ae8f1c8af712d435b44258af6109440b53958aea15dc04447e98cc61fa29c9cddf1bb20f1465a4ed18bfe016402983831da14e462fb90f0a71f20bc9c6c6f51ed53bee77d8d78a71717fc2d283d30c3d4a562b39294a13b179484e425d8d3a097432f52e988e6349a8f9c0b7017a176404b45b980b247ca19fc5b90b4e4ba218ec383063a0cfa9c4c1511fb54e1e1729198a70b0b740f493838bf21dba980c68f26013f1e21b93011f8e0b5441785950dcd4e061b38348a6ff42047028efe9ce708d473952c58a264b12168c1eb05a14df628c85170afd406e54d8fc88edf1dbc9be863120354df6373862b0edd4dee3158e82a6f3170436953778c621b4a9bac1dd03494dce68d817119514bd63478f54a487025401a46e385ce1b8a855d24325ea42ac3694f8d8d06011402182849d1f17bc2e086d1104a39a411a87ff1f1a3a3a9b8cca71a3205c46b44b79809e2de2923c6cb248d4dbe0b08fa70c7a133a9b6cf6b031e209454d9250a48f05841c092930eea1f1439ad2471f5905d60b0838102ea1cd41c3877109a618f45254b178d162c5a941c5ed25054dae1b583469167144c4595369831607c2864c68921914d9e6d185231b053826704860ca6cb0cb49b1c55309714d8616b8ba4a507156c941535f840a037c100517da2fa1cc29aecddf0a1635da7adcebd1eb522ce2e588b29d93051c0bf8ec90559400e34390f32006430a7fac68f13e53d8e1a192fb1ec63fd40998eb0a02b1bb4375859520294a4e0f59292a607176412382e326054d6e2bf862694a320cc7db47418e821daa204c55114a10e6e204839b01be183a1e8c69107a14d6631e82d48fd31a242e085550fd138fe34390169c13039c71f47cb897a38222b0c7cb0ac14d5e1b48348a0fb17ac83e53558626117a7c7c247258d3d2e11f81cb039a1aa2780c5cd0c6a18ac7808e869d773a147eb86eb0f8e18d474347cf8f9e1f341c38def1d0e18d437547d38fa63aec7c786ed0f8e18ac2c28f4aa6a7138492951c986ea47227a2c37f1e894d4634b86bca69f0aec34b86baa69b0e042fb8f44a697153c7e4534985ce1b7a9a3c4b51f6914ce33f853282d310e40b453458c5e1b429a1d0031d252de60de8b78a0a31cb43a39050a6830234062533f842a480a99ec6710db94cee0aa8e40a6730e0c20b83b48c7f1b2475184370c7d1f262eb87c8a66f0dfc3fe51098486442296fc51725bd19f6366867ca50f1774943523b839e48ea838c35320e14bfe27092fea563174c95852ad8bae4ab27e4c5cb1f913ed634b8fb49f5f17547d750d58cd2435279cc6651e714cd603f85828ddf172c7e481930ddd4cce2b18f0ca6070bfc31282bd260542a60f590a88f93108c31245998f861f244028ee10b320b4a84cc38710053ece2ed8fb28343091c17186810342426490f874f03de479492a533187f24842859c55b218642cc997c5ed07fe182a996c5e90c154cae2ed8faea653156c50d53278626153c78d502581fe4092992c1eb059939ce2e18e72a50b17b41ff9284a5f71a6497d4b2d965a1b42991c54f24a14c86184832a9f8f1dc41c38fc6a1db19fc876531f8e4240ea98ec5ff07dd4c6e31c8e86a6330ffc3075317880a170c30753158bd6182a989c5f724dd43161fc90c4a56317f495853118b9a171c4e64f578cfe3c34194854f1eae117a7d0c5ff1f41242e09f890aa60b1a0c22f846306464c12987c46308ce12ec1954fc79f8e134a8d2c18923494c36123930b8bb223c2984c6cb0bf207ac3fe44cb8c72132c36581e90b8a1ff2983d09321860c4c24d845ea187199486152ed8cca4bb2982c12501114c0e15f8ae08a1b12c4270850c88d3127c27942cf859e381423453019dc220dc3bb87c7086e1b9c2c984d2a5ff10e425890c6a5fb101485052fb8686126297cc5ff0bae105c30f44418bf2110297bc207042616ea220c5f715210c7e2208385063e00d297ad2431ea94bce2b18548a5e309e417f52ef8bb218823d0c7a105994b362fe92cc8dc7178c37152818ab64a02976c55b03ed077e0ef8e52a5d701f4127433f867e0c42974c04700820ef2968d2d121e544260ed921f22114b362e992cca5cf)))) (q (q (q (ReplayFast.packedGroup 6 0x63c37f89e09ceb3f3c4f2851713ba16cc2d08e7504454eb632c85170a3619149d6832aa7af154430f89e0a7ab120c27253d3a24228949d9cc372766307208bd0d3008e16a42d886590cb6146402c8e61105a3b6c1f884590922045a982c5a90b42187a72ac1c70e01007602386590a2e146c042808300de01f40ae832b260a0072191c0f1008e19342d485170b4214641b88aef11d205540c28e550fc61f2c2bc401d8cb21914191846302aa007409353d18b52145c2d085190af22c2431247f38a2e146c1b687f2a79f30641e28c0e965b19a42e38b2ca79b053c7ed4f7d8a2e146c04a83b11efa475a9e5c055021a490a9e4c4ff278f03e49e1c15d03094ef62d885a1089a14040ae83bb276303c40c248e981ee193432281e1161223a4037818505fa1f2a577c6590a2e146c322837115dd4ea60aa8ec2a04f409c05453a78fc61f2a9d2c64d0cb2015402c84969f37014c7cd538d86e6132274ac1051d294e060829180a6c30eb491e530f8cb2191422f409b80a6026a73ac18f1ce94b7628c851b2701490e28e851b0082490a112c14304494b4e28b851d26ea0b8c88d5065811a02a280cc71f234d005e832853b002e0ce2141c65b0c8a083c1419018950316a42d08a81276e1882902c5530aa2289258ad20502da05bc58a4e8d8c1a3a349bc529d8c9a145c28c8645274e1ae2902cb5702e62c7204dc0430a3a146c04d8107006944a694e895ea22b196c28b851d0c8a3e3414082831ffe4ec2886c9ad16e328bc16d89c296cb2d745b8853b16c943ee25e8eaca1d341546054e799cf22e6a803d00706c60d8460b5007a00e3092869c5170a36443282acc1b0a762f3273ccb910a762e9a73ac5c70cd248147b54e5d986e301c2918bc297332e645d34bf79e62135c8944ae983c6193428b85190c8a1f8c4748aec95c725ec4e182dd145d1c6657487191f5e26b428b8bf715c6286a5fbc7191f9e25ea571cae90e32191436f8ae30a9e2f844e14ae38b5216841768620955f2abc5714be19f924b4c8404bbd81e62ee68db80b4976f0d7c2094bb386ee2c2258cc1e31e652c260f0937c95e3145c28e93ae95772ee457d8391176d1d862d885170b42146c55b83bb06551c6638c876103c62ba42d485a105763ccc17886248ec31c6457487610b52168417b86208ec31c643b08ae90a2e2ff457890ff17822c6458490fb15752c265848e5c963316cc2d08e7496130b7c16e8aa295e30ad438c4aefa1a60caa576c5a90b42189253dcb0317ee0e445fd4a5995f22e4c0fc8b8e92832d4c58c817116ed24f60eb81b883a7074c752482986a6418238cc71905ea1c6449e8ae90b52196432d85170b42146c32282ef0c4a188414080f9277e43ac0a781850a121f249874719905207cc52c893d0f2a2ba430285a90cb616843228a7b1f1a0a1417689410c4a4efc1ba82a1020a494c74a8fab01164df40dd8aed08a2059c57790b517ca2ea45988bd3171605bc38c4aef97c22ef40fc8b0895db16a42d08ae90c4a07cc57693ba95af2f5c56b8bb095db16a432c85a10c8a4aec1d6905495af07e45804aaf838e072c5d74a7b905207cc53d4a818a3214745404829927a20a44bd8645217226b2414c829145d2a0612581b8905326544e185171f723b844148a1b26c2296253dc2e914b324f4574865b0a2e19141408a81048e29645748a81048e24f453d8645127a196c1408abb15460b746004a818b66191449e865b0502145c2d0821d14b226b453dc51714f62b5c87d938c94f7145c70582df103a2ecc711819321022b4a52cca7b150229ac52c8a770b8e3b6249ecae90a2e14745578ae90b521684310893d15d216a428b851d26ea07749be8aeb86ea495249ec93d15d219142db80450f2a19342d485170b42147432285750aee4dd488a86250112340c733493d808a1e54574864515aa24f407c815d272a16da56ac64d0c8a1aea49ecae90a2e147432285b7223618749ba893385c60bfa3b0c6450a9e16dc3b047f387520caa3b0c54f15d216a42d086210a2e1fcc57589330ec2153c56a8ae88fe71d842a78ae90a3224f457887f315de2b5673c9120955f076453ec24703491fce3b08af115da154c574865b0a2e146428e86450496091c0d28a7d05da2b5414082dd0fe62aba73cce6702a61e542d485a11dce0dcc30f49418b521684310493d927a154c4a04a7f8d4a398a53eca7f0aa629f23b0c76115e3153c2d08ae90b5218823b0c2a915da2ba428b851904622bc415a82f7048e2abc3b08a7b05be30023b0ce790aa626ec3b08a7c9cf329fc56a876185be1d82579c4d706552bc62a793c495db19142a7851715da146457885530b6e2bca733c5190a3a43a480f4b9997322e3a5a1c5b30b42087c1218ea495d319145148b430a9e16dc5744b43986e39e413093c31cce28a49df911b25ba43ac5a1538d85b22eca96ec2d70a2e28bc7e7897b14364b744ca4e79a71a26b49e1865b0c8a4e9473c8282a74b196c28b851d0c8a0b8c9ba8e7905094e3632285b725bd43ee5768193150139e69df85190a2e15e47d592529ccf399c9e193bd0c9a1f2c5084e67a7924f1c2a793bd0d3e4f0c51485c10a2e14642778e6706ee4e945f9857d1c622f4c0dd81dd1efe2f940278bc317524ea4071803d030e051c16b8e6305622e942058765104a1d0c3f5932d0365) (ReplayFast.packedGroup 6 0x168428c83bb06de1404258882d07d604da1b7c0f127850c8e28c8ab3154d06be1b28af2826f408459840c98c3e44d200ecc07003a032460385b10a2e168428d8137035e055422c836f06560eec078818506de06bc22c84530a320f0473093cf0a2e0c8c294864d0a2e14649d390fa864716842d885170a360cac1dd85a90646187a1b7c519078239841b8836f0afe1bfe98291068aff193445341af8a320f0473093cf0cb219140d7846309fa13a20d7c519078239840d793ce8a5315e4883836f98360f1460941af8a2e146c1b793bd065504de60381af0cb2434c322813708c5149609c9024826f03e42858136835f301c3f985190782398405f804702aa06bc02a810511d23b6a0d7cc0708a6145c28d836d06560e343f98519078239843268659092e06bc38591f90a4a2c2a0d7cc0708a614641e08e610cb2193424b85170a360db419587f307ee011c2d086450a522db40d7911f08461f8c87d87190bee27b44fa89f113e6171c94041af81f20f042188c0f161606bc611452988a6146473086590c9a125c292c50309c5075628193a8835f035401c8adb02aa03e402585b30b420d540d79239175e2d848a08e4316b62d740c381d5178e078c5af821f011207e4114889c83ab2d743a38b65036506be0aa80f90a2e14740dd808900ae06bc3f78a7d227506be03281bb06aa145c28c857f0d3e12ac2398b72819314641e08e610a2e146c5cd83c5173a2e8c1b690d30fe60cac57c838d23f21c2c39080c908a62e7c3a38af901aa00e40258aef174e2f1c9db8b93172208a40df81af175e061c5ca9141171d032632c86451672118c81d84ff27aa2d5a00ecc07003a03245cd81d50a2e146c1b2832b0a3220b473080bf0b5216c41f8849116ae14941d88ba08a4b0e342d885a115f20eec8fc84590e164c7c59c41d59736146473083d71745032660385170b42146428d80c906da434c07c87f3065607545ef927708461f8c4ef89dd21f6481460941d58a2e146c1b6832b0a32398420a80f9026f434c5ef40c9817e301c02385a90b62145c28c80c906e204dc02c8e61105a0fc42708f7f0afe2ba46be4137817e16a42d8851707de27742d885a9017e0fbc28b8c0701920dc4023864d0a32217409b857f15d2380c603837110ba153c8c8876116d504de0f081d717b62f2c1148982819302fc2d485b101920fbc60985a90a2e168428c89df27ae2772064c5a90b62168428c8e6107e2444c30f8ead2269007605f8c070b5216c428b8519065a1494064801d026e0fbc60d89df13ba154498289e0826f04dc17a8be4826f39d428b851b06da0cac1c691f90e0e1c44811870b0e4229cc06a8039009602fc28c851d045204dc59781b903aa07440dd8bf117822ebc9128c2508a62d3209bc0f921a60cb432c864506ae073437d81370232118c2858bde826f1fcc02381370a52015476d810515fd14a659a845306da448c28b851b06561fcc07c90d30b422f7c93b85030a5104de09b85170a360db419587f301f2434c2d08b4b166a114c5ef92770a061bfa59ac5190a3a2cf459a81b903aa04f45a04b4b91d22bfe1508b3c91d34f3407c864d0cb2114c249850303090076196837111d2035406c801d0fe62f1c57f48e98a2e146c1b8832b071a0cb4474870b23f238c400ec5170a360dc419580bf0b5216c41f78b050762007442e919103c2075c5a58bdd04522f3273ac7f3161d23a628d851706e20cac19680bf11d22d2c718d0d301f21f8c5efc01d03091f8e32685170a321914211850b0af21f8c35d4b4b8b5216c41f7898291d30dc402393b716962f3411488e917b92d2e9db83710fe62f1c5a5803915fa08a457f4bc78a2e146473a4b4b969603e49db804b178e0bcc5e481cb175e2f3c28593c2969703e439085170a360dc4195804b04522d2c211861d17be0bcc5eb4bdf83822ebc9e18bde975f0d549164b4b8a2e0dc432685190c8a15f42bc87e31c6207745eb8baf244a2cfc22986ba8193145c28c851b173a0db486987f306562be41c68039011a0354055870b0e0e1c440648b4b276e2e441148b931ceb18747184b4b8e42012c5d3835715de2e7c2298b3920762d5c1488b950286073c2564aef86ae012c32c8645093648bc2318b9522822e3c0e4923905222d5a292c32d017e16a42d883f707de14946038ba1089a0cb428b851b13ba2d2c577854f06e22adc5b5cb2d13c92d2e5cf832d0c9a19645ab849708e6275a577c51913be145c4ee864d0c8a2e9c73c855313c60a5435e45258b620cb42d480bf07ee0fbc6038525185603c43268659089a11641d88aef138a02f47e789e5169613f42498ead13b2275c38c8fc113c52d2e1fb89db260a10144f0452582ce149237fc64d0cb2124c9e6852996da275a292c5b1065a16a405f83f707de301c42e80470b423b6c294852507764eb2292cc07065a16c42d480bf07ee0fbc42e80471db614a432686590c8a196c3298ef10a4a25a407e80db0096113437f8b071846053c28b851d230613f47bf80f7034a2f7c0fc8bba8dff053c4b485170a3a1bfc8c184fd1efe03dc0d293ba8dff25a428b89dd0a3a2d2c8cf81bb032206945df4529865a193432c8453020a125c4eb8459184211cc5b545258b6216a41f7851713ba3f3c4f286690b8e14644ef85b30b4239d416b86d3104a2a6c29285290aa2)) (q (ReplayFast.packedGroup 6 0x401c0248c0d026e0e346038c2b21a6007422c9155226e1bec53980ab001a418209bc01d180e30ac8698c1701ca145c28d832b08b202148aa91370df601a483187f314e61e4c8308b6922ba003400a8fdb015611ac1fc91ca822f00746038c2b21a6000c60b80e5000e401c28b851b08b20ec48aa9137065602041b280490fe640a48ae4003980e30ac869801d035e007400184f1000e301c61590d3200e04dc02481490a2e146c08b803b0df601a4539871f0f260cdc1958081088a1fcc8ae833b20522c1219dcc0b248a418c00a8b6706720a548744337980e30ac869801d09e20e341d88b05275602aa08bc01d0006301c61590d308b244da001c007180e30ac8699007026e045c00e8003071a0cdc19d804902920aa40d48ef70d3e1bfa19dcc2b180e434c8038007026e146c28b8003071a116419b833b065602140408049022e00740a482a90b5216c47be8293016e0fbc014841100761fcc3808b8108d611cc09a8b528823052428b8b45166e2c4c1e28aa70e2a1c6c56d84ad0f5a12a4257803d121a104423886a121290cee024801d0292301c8698445168e00ec3804337980e434c00e885d05264522001cc071856434c00e81af1856301c8699007000e045c09b8003009200740a482a9066e0cec0d48b0f0df601a453987ad239a104c22c8b448827434c22c83c1168e2cdc20983c50c122c4c59f80ed1e250cee60390d308b20ec45a38b45078a0a4c58943379856301c8699007000e04dc024801d029200ec256873b02fe00720d4c03b007a00e441d8af68093260c14a9126800700740a48c0721a6011c28b81a90676111420787a90f5a1c8456d84af0092000c22c8b450076469c0348b810096449c8b08b2680071dfc8238003066e154c49084d711f11116235801d0292301c8698c0b00a211cc5b381511fb62e0c3f98459168d0cee60390d3003a06be069885d2292024c8eb41a9829212a43da8789035203940718c0b17ba0cec0e99054835312a43dd8ab1088a302a09bcc071856434c00e85170a32146c7308365105a0f04195846b071a0ec426b81a9229204da0d4cc2b180e145c28d836506560ec422c90d3003a44e4278913715aa2c1209bc14909522ac43de8b05007221bc0344117803a05246038c2b21a6145c28c851b183644fc07281171cc20d9441683c1065611ac1c68ab0822f00740a48c071856434c89f8117161a306c07290071826014401c86fb0e3e001c22c8701169a11ac3f1924502a203f409a41179826014400e8c071856434c60d80e5227e05248038459169a00ec0d44007980e30ac8699007003a145c28d88e9022e001c09b8c2518362c3489f80e508b20ec45a6832b00760d94609805103531c0437d87e30e3e4f2c8d38b88826f301c6158117000e007447490d3200e145c28d8459026e2fbc5f68b01168213c407283b100760cac1b28beb00a21c0437d84730e3e2d848d393cb16f904de6038c2b21a611640d78117000e193432286bd003a23a480381371856301c22c90d3003a1d1c60b8b49160e03947be81a90df640648ae47479856301c22c90d3003a1a943a384f1226e2c141d88f7d0526457442e87f3820241823a3cc2b180e1164869801d03522834072885d09ae0a4c58241af8c9a191435e85a90a2e168428c803b0fe62d2414186a50c4624a209bcc071856045c003864d0c8a1af486985a90a2e168428c804b026e1a9449689390c3e481209bcb07026e2caa0d4cc2b003a301c37d80690e3e1ef49148b49160e469c7be8b84822f045c0e681cf03922f5c3a38bb0822f2fc40e581c717c61d1c5e04007822e007406e8c071856434c80381a908b2001c5a641a9980e30ac86981a9022e007406e80390c9a191435e88e9200e28248f78bea8353045c00e864d0c8a1af44748c071856434c80381a9035e11645a441af803a037401c8c070a2e146c3528a0d035e116477b8051168906a608b801d01ba00e432686450d7a23a46038c2b21a6401c50481a90d4a220457341a983523032504c5170a360d9419584d71411045e00e88e9180e30ac86990070a3244e489f8937226e045c5f781cf03523034416849120c62da20d4c1cf003a037401c85170a3a014482386fb0e161c7c922811f244a00341308bbb035202a208bc01d180e30ac869913f126e44dc89c84ef01ba00e44749007008e13c45f686a5039e045c56a8c0b00a21bec034871f0f7a16a42d8903b09562d9c235805522c20fbc2724ad5803a301c28c882d0922418c5b34117803a301c61590d322720374053851922ba2b546058e6107ce045a56ac10123c524de6038459185524a649b9205125120f656a937c90772bec8a08b008ab311cc25440498092145c41e85530ab220ec034483d8092145c28c8925107a15740344ab380aa3a522fac66d0be92ac61af840f1dea12a2553c16f23e11d860b6876094fb052409d8b6893bf11cc380498380a2013c5e548e98292229e0a38bee913b06ec75287ee90bb03948af47f3807600f459d47e3984a458c60943238a322a9c19192050ab62ac23b0c10312151d1e22c8282826f0ec4149401d803a04dc5d4470784f6446a09bcc070e0e04dc3268659166203ac6188ff7030a0f9c0a7849709cd1c1e61584fd186115fe28b851b06e22bca09bc1370a53142c9e34137889a114c9d685a90b62) (ReplayFast.packedGroup 6 0x22042c285c7156e21bc46186ed105e1dc47dc88e69103010402392ad1102234474e88d4910319ac4408f6d117922060208047255a010c343868f0d1a22048b8802100f60d1448b85fd252923fe3a288ff11b6011470689270b8e2ac256fc1eb27051dbe16e876e910301040238901255a220256ac6630cd6237255bc86f11ad22f602080471fd21b9c45d85f7255a22f2558c8c51db223aa553ce83153f39f48464a099c4637bc80a493b90661fac98a4939916219e445549378bd61832496c5d5267924a68428ea2924b153c2db4911835a2442490c6691e1d241670586d305ba233247ec043008e10e4258846491ef17ac7a248f58d0e010c02384610e8e126c47a93430d4d23ce0218041006e0084022804700f201ec70684d708c20ecc49d874707ee13fc20a8583124e0d14636935d1bd633c46e98dd9028203742af917a8c831994021804708c2136447b89051f82171c36888f51d3a209421c88f31dba119497f84e10c8223f49b28492923b013478f490fa72239f47c1490d9bfa38449c848f98c6a3a0a474d2b3103922a6305889da5661fda440ced3127e0114706892b121e171c74e891c90df0114023867f0ba614da42ec51315bd20ee76a859b26dd20b62e68f2e8fdf05cc68347bb9aa209a46b147b5828e337a3d6c8e70cf223ba3d4c66321951e4604680d5204e4d023a5c5130f361d3471647499f920b6445447478086011c25884608cf319e47d9474584ae0ad47c6471b8d06095c14346ff81da4afa2bec1d706d615142be46f186ca4c82350c1f91a151626043833d037115fe01c804b226112a606d91f6882305b409d912a876b2a7c0bd433b888e115432f432b83964f0202fc05f0656270c33a89bf066f1a1c37385f912fd0cae41786f50cfe06c67b589b8830f3d844da40c184123da202fc67b1381016e4d88e9d136900665b9800306261964322801900b6017c28480c080bf006406993c300be016c0c3923d075a1a820c3c019030e034c9e141878d423f3c02d805f075a137a060c50b08bd016e02d80c1066e000a060c05b0032034c00183130cb2191423280b782ba018e283818480b7006402f805b0b4216c4001831301a6018c01480b7076a055426b818480c7055432d85170a3a1914031812701823ffc17d828080b7006402f805b00c60bf4060d14d1646036c5ee405ba282006402f80d30b6600a417c82fd0b11006602f81af01a60cac0d7841116ee040c00c81af00be00a48a58ba0803306bc5bb805f0082034c28b851d00c62c7406c809117263ffc0d48b8f03a6006402c92dd06ce0cec2544019800606bc5cd8303174e016c030803f172239e40c380190de21e4c3a2919d018206c2208c05f035e000c18985170a3214742088b9d0afe490c031805700b22c7406c8b931ffe06a45cc8e79124915fe00181af00be10445ce9223020e0cde1898645066d10460d780d301b63cdc58e432b973a036c8a98b1c80c7010428e851b1f35017e587832b0afe017c06f81af1726034c238844480bf074c7338411035215fc25492dd035e017c031806100061bfc17e8b9f172239e45cd830308e60ce48ef879100261d2a37fce67035e0bf45ab44a98c9a1964254849688232c3c06f80e1035e2e742088bdc8aff0cac06993c3035e2ea2195cb0f035e0cac2bf850b09fe2e8a2bfc0e118390cae58780e10c9a19642bf8497092a13841958c1c8aff2c3c0d7800306261964322857f0dfe1d243a3871b16ad1d265cf850918411d1e27780df035e017c03180030e8e2e4c5cd81a903a60c0c2398e7921de0ce23a3c00306261964322871b8a12117a37fcb0f01c206bc5ce86a109fa3062350c00306264c3a2bfcb0f01aa038428c851b25ba0d3459483e7183112a61b3912288e305540c24445a2b2000a209c1552305104617e8e66835f06bc06e80d715ea452491a8b0a881f1d9c15641af81ae06bc598433b9dd6399a19bc65908cd0cae28c851b234106be04980d3019506a61ba8bc6826f0c0c19a41178e9204a2001cc0700061134615406581ba469c024cfe5239900761ab8eca800f047c38f91b88007301c61590d300060dc428b801d02ee443c28d8ab70afe153c5038b2d141d000e28c851d000606ec0038c25038606e45e740078006001c024828f0a2e147489d8fff0fdd01260018049038624dc0038c071856434c00e8117179a13c40324117800606ec7524065822e019403081bb0a2e147459e913b15fa1fbc5ae90ff034a09840f99031225e1ce45bd817d02e2489c590411780ca01840dd85170a3a0a5459e8afd0fde43fc0d2826103e6045a024c9370006019403081bb000e301c61590d3003a145c28e913f169a227487f81a504c207cc0248b0d022f40c48dc4049803a30ac0038003180e434c89f889d0a2e147428d83b11ffe0cac89d836520be0a543f14003980e30ac22c8003169200748aa8007022e01246038c2b21a6305c07290070fe62e1409b8f7d160d04de001801d180e30ac86990071692001c831829116d1045e08b801d180e30ac8698003182e039400382a9200e145c28c851b1cc20d941e0832b08b2135c1c683b122aa103c0d487a910de12b208bc003180e30ac8699007003a146489c8117160e04dc416849108b22da48319136826f001c15481170352000c583801d180e30ac8698c1701ca))) (q (q (ReplayFast.packedGroup 6 0x2c41de4869a03620ca430ce570675216e69281731965214e0b08fbf1da9213621c84b50e89211e65a89351a4d210e14e865e87c70fa41f185ba850b1a0c142480182a245dc81747a58f4a2002406c257101920e62b588ca9057006c8e4480d8d3a3f4a3eec16d02550cd638b878d018e004419a47ad86060d4418c47a186b200fc07281470df51d7e01c80d50de51d5e8f2914b08c11d3e06e80e518cd1d3621c869516351d2e34e84e909251d1e040807f0b011ade00d864f0d6e483c0f18f648e8b19d4231471b81ba4732360c03b0072310233cc5bf0d16127c85946418d16127c861463586fa17b41e545e38aaa4a3494586a70c1a4c540df835f0296039c380457b8d2a19d42bd4569880a3a8c75e87cd08d114d60e581430fe514c6077903e871f0d6c18b437b827e04aa19fc6710a9e154435b869313750b262f1821b0442062c0d3422b803601545aa41f18ad2187a03dc03901ba46ba03cc03f07220d647a140778ea2209436b40758b823b62035d0810326388c3ae40459b4231740ff8d828037006c44740438bc639c2020c5d50c4900862e5874a8037010400d826b004221fa00dc8430592006c3a28043008a010403581e70b96064c03b81f0808b236c11a889e80871d144268075003601e412780210086011403d88af1b06337413382bb1b3d01ee00d804100d601d403c824f008a2322035c67910e5008603c801b00f6010433c869f0b061a1c3a282c90042010c022822b00d608c411a833f1272228444f86650ab6011c80b826304ca335a115c01b10f901ae0208679211e21ca00dc01b00830084443401b803601ac02180411f5e01dc11581f918c63124426826705d63182115c06b003601dc7d782c903ce01040228c5703fa21340f8c679059217e4439885303e2094c37480470ce21a143ae41f18592214c96c887e80ef01040228efc803701ac00d807705b2214a03bc01b05ae1c6c03b807500f201ec424401f9d0e18d46fc401b8042006c00f886f125d011e129901c803f008400d874511be01ac0228193003e0bb46c1401f808a361200dc2c90bf201ac0f387450cf2008400d88d70f5a42041298775203a39a4343868d045624ac488892280371b1c16485f900d6079c3a28041008a011c2e5801b0a6221340c9874b18ae0e3c6c3401b803e006c03581f30d8e0b242fc81e70e8a17540f886cd109a172c0208045008e064c3a58d8317860dec86e83b88a630b240f385f9119e238c71686e90e9901ae010806b219e0104022874f116113fe2ea86711c0101ae01084ff11621764298806b127d14c601088ef0d0e0b5c1648021203a094c17188de89ff0b9c7d785d505ae0b242fc889f114207ac129880d203a1dd4343868d1cd222bc48488ac867f0b9c93d42c980ee01d403c807b108d09ae3388fd08043008440e8def04d64b8c021804710c245c43604021804209ac2e085eb008a42347b5866b059220cc3f5833f1c1a21ca19fc045008e22ec47d88cf0a6a1a042a792d711450b261358287a6f64232010c02104d61704302807500820114023807b071a10cc1438405067e362c63382c9104a3e0c78789210dae2b5449581ff0d0222ba164c07500f600841358605071a10cc1438405067e011c6e780451b1617ac16485c10fd6182c2a785230a6a43cc495433f850e09ac2f582c925c6010c0239171117e2264469866b211a20747118530859310142e08045008e20cc41787eb0dea182c30789210dae153c11882d70a6a49ec461823511550a1e010826b0bd6010c0238287141a45c448a8f4512350a1e135826d8cc623a48464037880a3772010c26b0c0a010c020803700420114023807900f609b414388fd059211843ab833f1c1a0ecc2c183f7082a13fc9ae83451bd636446368cf11ba605046ec81c901ba45ea19fc043008e0b24230849b04da1d5c13585eb008a240433188f52006153c29a88fa859309b426b885a850f09b433a867f050e135c22789010c8223ea143c6750d061984136826b00860104022804708c21d1c24d828726f20b5c164890111ba0cfc70590e1115d0b2633f8675200623cc47d428784d620746f790f304d617ac749891884db09ac164826d0cc24232136c2c904d617042f5826d1e8a21a2136c8fd0086011c78786d70cc619ac16b891911a609b414342c9859220746f7826b0d8343cc43f45319f722392164c81d1bde09ac021804722e21b0421a82c925c6244a164c81d1d7a3a1a135c26b0592236c33588c511023c3c40e8e231f7223aa164c26b113228943318687118a17e44408e7f1e1d09b632e86c084d721bc3d08745118e22042e6826b0592228413688e685930b24298426d8a2617e42e686c703ce24143ee8825119a2a6c3a887fd05be064c6ff838f040909ae44085cd006e20e445a889b118622e445e82df1c16064c0f48253104a208c54d87510ebe1f6c6ff8fc904024d7c135826d062a073c0a18f4b1cc51e863a285d9110217343d088c711a220ac29848d18082011446882d70e9d234646387a10bf2176444085cd0d9e3d54343868f11a201ac48c48d18086011c8b888ec918f19a43358ab68f431e8444048bd8086011c343868f118e45c445f47a1916a19ac2ec85cd00820114123882b1172087c12981e50f4122063a288ff1102233c43788fb0b8e22ec76c88e29103) (ReplayFast.packedGroup 6 0x172e2e5851306fa21f49448ab4902f3ebc3e98998884b19b42a7826b116e3ebc3e982bb0836296c52e8a67216235f4531842514bd201631f866d0a9e1b0c5f0826b116e3ebc3e982bb083642c46be896f12d625cc402842512d1106e338841b0b6d15de26185771f5e212220fc26b1425106e40b841f0d8609ac7d7854f0baa106c31f88d717c2284e261884511dd235e261857710910ace83482b2902f175427f85ff05da1892402c99917c2259a3e9c4dd12591c6638c8143028e0bbc667471999c20bbc0a08d668d87490450d88b70c7e09ac4b881e91f5e284c4d185150be23b4c84089fb139a1dd42e883b08cdb19c42db463fa48219c42db863f04a209ac7d78f930a9e13fc49686cd1f6a0bb433686c315062a348588fab0886064c2738bbf0d611b0e27f82ed0c7e09447da88570d2e153c49686cd08861b0c38c86b08cdb215c34b826b14aa1b0c53b463f9f6a13fc42b86ad0a9e0b5c7d7826b0ce20bb431f8ad314ee2a8c2e581931da63eac3ae8acd15822b1c75e8ea28c7f22dc4dd85151f5e1a343618a83151a3b4c7d5866d15162a1c31f8a888d8722dc4dd85151f5e17541358ed31f561b0c755883315363b743e9881714e22af40f3887c8fa729bc54e8fc915850b2e16588048c53108c792450b906a1bdc70f425982c21f4a0d2c259034913160c1818111ae23bc262850b0c51235e0c1818111ae23bc21390da94eb072c5734a3785ae46624efc65f08be0c4c001453d84ae0ae4142446d8d1639ec3ed87630a7a11b4353493f8cca1e1c3ed85270d52063c154828092732844514840513a924d69358832926323146be492f810a3dda495cd210722312a493c5c3080a4cb2372c5cd0dca3a8a491cf5b1039246e129885c922f158c931491581ba104247dc0ff22ad23b601c80df1d95156609f83550ab121ce07091cc8fbf0b6c43947778bda0ffc420458f8b26163c96a470fa39e0e44387471588821bac37687c71fb119f612b8280822f06fc8288715018a00340078116888320d4375883508821bb231bc6711235165634985650ce61ae2220c8351dbe3f5c22085f90b2a18dc3bb8a37101e2a3a220c7df0cfa20d422047df91da1f7c33e88351fba2a4a3efc7df0cfa20d47558e27152a23b641a8fb68fbf19f441a8fe3122d19f62ea90d10cfa23ec41a8eab1dbe24544768a1d0d26146413586710d9a1f7c49182e50db6246c2b28f531936386248dc9251235248e49182bb11f5248e48a88fb106a3aac76f88ed143a146434989191c5619f413587df1c6a153c48dcaa114ea3f2456749199c5609ac33886cd05823e5471a844308a2197c13f825926e919f641a8edf122a23ec13588ed1d56287434985190eee24647ca84430cf924664ba9081134d23b613588351d561ddc7d788ed116f13fc2ea88b691f7245441a8edf1fc61ddc5128faf0cf64d2447d4915906a3f8c48a8917904e1bac376862b0b0a17e43688a98922b20d476f8827122a246475a86eb0dda18ac2c285f90da2245a48cc8351fb9245e54b8a911c4e2a4a48ac8350dda20d441385851a5e3f54375491385ca269a47dc977135242044df48ed9376269484089728883110437648b78d26159c46c82f71c6921660a5917e8d87106c2ff862110f223bc4628e0283a30744947456b85ce3d3a05cc097017106d60da856b0d85212e466862487d70fac1ba907887eb0dd421941339f9a3aa40eb81b706861a6c300929111da124c97d813302a6232c47983f4908313cc954860a8dab08d493243b18d924cda1ccc127005e068a188c8c90621081601c803d007e00ec66a8c430762334a03bc851040a01dc171888505ae212c33586d5073101de10282d7110a01dc42047538b823fec971407780ee07a40f388b680ef173c01c803d00ed0e6633588fa840b09ac86082d710a200e401e803f10ce2164420837f0ba207a41028753073124462b78f909213312c634847318c90e5601c803f06fa170c1fd8394920b03cc12747e58ade1f92480c6970f9523fe35a82fe91fb12f47d248fb807a00ec16d92da80ef01dc10248f584ca41b200dc01b156523ce00d8eec91df006c9ca45b9803616e2476c01b1ec518a600d862891d7006c98148e780363e8218fc01b063d239600d8ae091c7006c57248df8036486a46ec01b1dd5236e00d8e2491af006c86c48d580363e22469c01b1fe1234600d8ef0919f006c70948cd80363b9a465c01b1d610e1600d83849193006c75948c7803638e201ac01b0069022600d8088918b006c71448c3827e277a45fc5f9101107e663181f91b0922f600d83731dc522ee09e8128877f10e41df48b98b964bb2208c103082122d60288bae91631a3c7e348af807a2de2456c5bf250522ae36492928beb172c2fa487f8bfe21fa31ac3fb0c6912a602584a8907b0dd441e474983d21d22451c14f030917ce0a7918284bb147412e43d18be60f42450c10122ad04de1a88136887f03b4065431d887e0c7244fc0d52681226e34190b885031a0c14048998d0640d2447c68321a9221e3418f3883ef16fc0fb48818d1e3c5243fc383254921f636393128ddf19b4377443b8cca425203cc647087500462e18fa88017006c1bb81e1126100161c8800b0e1602ac002801100f114b6341852c90e71bd43b8825321161634166486f80360ca421e8eb3070a)) (q (ReplayFast.packedGroup 6 0x351c6b8816d1a410ace0a182b294cf31cc66081711971298e06c8c9494c305040bd4a5f809631fa52ec0d901be30e252dd0272389296607f812c918701344614a559a5205c465b4a1399e624a4694401d80a20072157c363055d276e07a84328f431c7c3d0498d8eb6440c1b98464823f050c835811e92e7175c99c45df8bbe24e63398e18925f05b45554929899211ac48dc80b1fe640ea48cc369090e24560a984c891e700fc7a148d78e522eb245bc2fd05023ffc108802b23a51f9e1ac87e68e1f0d64181870e90fb16842d883b88de7038437984ad0e221c2c8e283f90155217634182750cbd214e1089270908736540df8d9e818b05ec56880c4908341343d64805a4ce02d42ee80968fdf073c94b47c389f60eac49747918d32125a3c4c55b17c1045e11481168edf11f442140798ede01e40b68c808edf34c403c8c968e8b2f6400680150e1d1c660df81cb1a1d1c0e09f900a8d87377463583911ba11afe65283c51b4907e60e381cb1b0500161ac8004808b011477e81f88d430e5c3c883ce8cdb173c0f386c5070217ec33687fd0f8a2094717862f1f3119b631c862d1cd918fe73e8f988c6f0dfc2e542cd85ba07a42e793770599142e28593908c0f0dfc42945cb8b861fac3cc8393264e182a2bec5170bbe16ea260c1e90edd119e2e79384883f10e425984648837041c7f744078d9210141bf860f0ff20e1c98d8df287d7014c479400f801e02a2105c20b077f062c0d14145828a05240a58cc8867f14bc90b9194862b03ac8b983e724bd0c2e1df9252802f1d0c3c48016858f03d41b691d084d70524556423b8312150c02b83710a5e393c97b838506150636362870280f305bc3f7407781064baa035cc851a5605c467a401f80d60b9476980771e12136425e841b003e01e435f874505f23cc42888031221501de03582ef00d60b9434b826b1da60aec0c682c70cda01dc28989a280ef4d1c03582e504d601dc5308a6b0c6e297a03bc6710b6e153c7da849b0d2e01ac17280770ba226b420f823b154a0cfc54242c7a68e01ac17286970ce216dc7da83eb08a209ac76982bb031a0b1c03b86cd062a0b5c2738bb50e3233c40b384e708ce1d2426091a70e461c7c3868739080e15f491e83f520b2181c06993b5011e245405486c30d423452203c407080a24e40bd89bd059e27fa2becd8904ce36d2233cd3d1986099c69a43eb8d2e09ac03582e51da60aec33885b7003e06341638fb509864d1c03b86cd0dba167c2d085a523621b0c233865d054e15f427383eb0c7e4d1c03582e504d625242e5899702c2201231bc68f04d625c436386710b6e153c03582e500ee10dc4b78ea30f8a1f0c54d87eb215e18dc48d8a68847717442f58841140e174411d89a0883f174433885b70a9e3ed424d8077083e2b2456585eb10831014420441f936e19c42db854f1f6a126c9a3806b05ca01dc135841f080a18dc4948ac4883f174420f89bc906f483c232481789e2351a20dc67109b212f47a3401f9da601ac17280770ce2106c735807900620aec00f84d9097a1f2c231869321f2049a402c2d7132e26b470e897c803f01ac769841b04d60dc418586f105ca1ab49a380770ce23ed422684530dba167c27383eb0b9619b431f89ad003e258a336c06b05ca19b23e9c7491a991dce2788ce88ebb03b4044474992a61bbe4db816113f11b0e26190770269106e20d8f3e8d6335a46dc84f11b6d1ab62978f928c7f36346dd826719d9181e6238c5f04ce315211dc25304750fbe1c1860107dd0b1e03582e504d606ac7c982c71c6917d602b81d70111107e2f5884080d738ac035841f13f515d6228898c883f1ac42ba806b0ce238042de807713fe26d420f85f50d2627f219fc37f0bf2079c1d887c510663a5c266406b80d60cfc7158a1a80d70cfc35886c90aea19c470085bd0c0e094c840806b0ee61a1434a885d086e27da303c9c3067f1ac430385750d5a38ac03b9199137226dc4de84051dbe18fc19f88328c0f15d435686711c0216f4715807704a60b640f490810eea3b843a888370d86144c5f0806b1c5a0ec434986070be22872361cedf14291ac6356807704d61ac47da9199093625bc4ba84050c7d1ac6135897a8aeb1ac42ba826b12c51ac62ba899f0d5a15d44d6801f88821f1c00f897c8d5b19c476b85750cdb0c544cc463f9c423b7a2fac25300d70b6403545cb940a27a44cf896d13b24dfc4da4577a0b6377a2bac6710dc238042d08697123114de20283f913c1148e50589cb07f6276a27fc04d01fe3c7a0ffc1ff0a4625c2221c081010e093a0b4c69502d1109669d8d470c12353a11dc1e905b21a7c0c987490eba17d4377823b1c46050c16982b10ece1c7c816431584d60c544178771084a42044b3442584d629b418a88331536098413586710d2e0aec2db854f1f922afc0c6c51703190cfe24d8a9b067e3f2220fc55117c1063679f85db0ce21b3435d8e35088611343589299031a14da20dc44d1f690c564ea8edf139e01de7da866d0a9e1b0c31f831517c201dc069841e862b01dc069866d0aea15da03bc4ff05de0bb433686ad0d86147c1358faf1f2615d445b85d5125a1f4c15d841b0c7e1b2c34f807705ae19c43668805084a07a440b8d7d08860d2c4cd85cb0eea0b34128865f0b52000c540898325760c5452c8aaf15ad) (ReplayFast.packedGroup 6 0xdbc76193c301d60ebc1d0c46b10b500de6f38167096a0e8410684830c0a00dc5a084e8806f291401b43a19bce181425a820d14d211ec241848107420ebe616827287432c9c59d420d87b20dbc10684831bcd083610687ab041a0f6421c84b3096a181407a905313b60e847e68f0d02ce01e451c420d87b212cc57b860501ea414c4ed83af07060f6c616820c87b30f6424184b709323b0c3d5449987b2120c3d584b507b2120c5948499185a0c2a594c4b30c0a2cbc0778fcd08663c345438dea893329740b3849916512d1e2a48a8687b32bdc1ec84b71d850f661ec8af695ab33c44948d2687b3059c1ec84b515aa114c6e88de91aea34946d58c6b1a960d740e6807a95ab12dc2598b2116763c3456a43d98c0a0f645a2c3dd165d2d06520889e967f04347f74897912e45d252cd03b0e3a1ca452c489f9f96227c2bc4ad592aa2b545094b3b86e618144ed8af301de0f62534c5791f96412444fc1d71d51216e534838d10b62cec6358dab113e32ca212c425167b120c3d54b3b99de202c692400581c200123dac1410f692ce606e8c108dab171436a47dd82761f7259bc5c1265d1d7e025875e94b304e452c4aa182aa4ec219fc1dd067d223e2f7927e8737170c1cd46898d12223a325c055222912666598d7502de352a1efcd5d1a2605c4650420d812e08321ecca5d15410e8614980930742414c1ef83d90c96126205eced305ce02f259ac5231bb92cc6781871a954335d45508daa965f03bc9d04b2b8b6216a41f8489f8e561cbc5398717015a08d444f41179ac2326406c8116948f19d435c45359ae233a45238d468817102c6b78cd11ad235c469983530a692ca66778d75157a352a024c0e10091192e326864b041b083405a47ab9bbe412c6d645278f56149a593c67f20fd24de7418e8b126d2c8e0ec81a48357422430741a5834a06aa590cd771a9a05b46934b1d86ee49742bc4afd85820bfa3f4d3930fd129260808cfc8c931924153427f95fa09fa523c0e3157929166a58d2502da35d23f4ca49148e1fa45224b1b81be03846d34b158b82170c4e94a6d838e07046bf4a5d94ba29b2589c50508552a865508d24961b050409d8cbe961705040a38ce280f301e46a647e794ee1f9c38c8d3f1a86072c54e4b07a6e635aa582c27921ad2bbe1df85ba94ab29546bc4a8181ae037461f41179ac2326468481171ab928ee5408d70947310246f4420d8bca08342dd4a31947628c416e8a38955f2bbc6c947e79ada314c6b08d33155e1f9a468c6450cb619644684941962a250252ec0e314b92c06022894480cb31bc6798d7900ca353a537c13b028e3462304cd291a2e18246904a6394de298a13fcda71b3636dc6908caf01b209fa57fc2c105012bf66578d4702e6348256bc9d307f62792534c03710b7216c6a54037929a00dc4a9442595ae10940b68a6915261824694427388aa09ca57dccdd19e618246744aa1827631ac5508cb295f3072c7664af79bba36ac3048de8955b2e1c556816f02da31f2572c21524cd2a0e5418ae5191a05c467e4af5a6ce36ba579c37308651c66527816d0e32312c3f38d1c95df013c5278c5d1b46367c69d81c10fcd2ba60ee8f5095cb05bc0b68c8280d701ac572816f02da31e2572cc8f02e633fa570cd711a4210446a34a93952634ea56bce371ac12b562ad895a84e309c47a84ad38a8a0a9a521c3b909bd29061c18f1684ff04f408b41a59c9a069413f48df91be393251fca3f14820fec5214a5f809a297a205c051009a34121fec3fd0816290a139c33b04e62b0a568c9a1141e0b6c4db4acf930210144c44acd929a10144a94acb84362b1c56242238b4216cc1114ac98412085c2dd4ac78b4216cc1104ac582b2042481b833a8b4b16947c04a878c0a2b1253bca77150d148e30285230a6e0ffc4e24ac5a2664412561c1591e5128d62df8a34958301fc0674a358cca42448614a3394660b6c51a4abf84ca047a188c31100691eee3dd8cc71992098c6654abd94c2397c8d34ab7828641823f9c1410fe52ad60a391be95670144027804b193d2a361bb8ec6949f00ec01f8039188929365278a4c94bf014452f4a87951a32ec09e8cc8948328fc5204a4f81c62a1a526ca8701ce037c62844098812293c2aa8a4c95630da476044098ab61022557c1cb037e356a201c40b08062902144d0e721da0a22556cc8902e233e2552c5810af207749534a9d807e039454e4a97809a2a5a537c0e314dd298e5318a6e94ef050453b4aa382764b2c0bd4a6381ce298a550c08d02e2396c0628739046a444254ec35915cd2a663af871120452a5e028804f1a211eee3dd826504ce354a54acca51a7605cc68b4a939ac205b468b4a8982e22aaa533ca8914cd2a4601d9146855f073c15747b5828a1ed2547c0e101ca314a538c0e514e12a360a1814102723402545cbe717ca197a3aec0530eb92a26544816f02da31c2544ccbb02e631d2543ca8701ba039462d4a87989e03846af4a6d94da323c06a8c4e950b2a145448a86947f10141ff8a3e9513038406d8c38950f314406a8c94950b037407280d71879005e1ab8016950734cc64c81731a112a0665781711a4129de0a3813b197929c606b8cae94df40448068ca2800f05040034a6d81ba035c61d4a6b8b82198c746434786e20c243788565068d0ace0e582b294d3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10f48514aa58056294a04cc5ff216a324c04c4a3580660d221ddc4230bae0eea2b6c55b14690cf619e856d253d1a9e33186a690df38347ab819910dd2a7e3438fe8953302244668838952f391c1a548618d2e3f7c4308f2094d3153c876486f8bca21ba52dc663153d134e333825309a5294e2ee8a528a9718042a545999ed6281a269c59909a5295e335882c94a70ca433f925a8f4f036c3d3900e949b156c7e448b184a622c22ccc6cb0b31225e326889694971554535418d8cd60632339c6930ce6295a522ced315c90b0e16186249463056455848ef9b0217fc2ec8a3111de41ec9774a3fa5ca25c251ec5850dad28e67f48a339c0a292a477c0f3146223bc12192f924cd28c67689144942711446e449df80962a62465c5ab0b6a0fc2188c8cb0621276e9c5931c8eb30234114875892830354805493b80763dd445049198382072c6c948d79502035464c489f848e4bba43ec003062621f244bc6450cb619644ef489586124652218c08500fa10c240bc8171a651d660e587588aef15dc6bb46bd8c8a193435e45738ae615c4044487390d228c2324c6970a99187634b86490d7514c6298802d23d90fd607d861d07e91abe35986af0cbd214e4298211005648fa05cc615017121a651982d905be28f23abc08d14b5025604a87568f1f1e3c5db485b8ab6221a405c55b10d11fa62b29096832f0ad40cb867c8fcf283c903896e8fbb084459147c1839e411a0f0c1e1049d1efe07284108173186c12380b88edf27044d582d912f11c664de8a2705ba25d2204c52308111b762a78b468d53156c4d146238b8217144bc460988ce25aa2fac9a7144e0b6c4de458392763b7a2a6c68320710abe0a582ae8a6f110c82c453591ae1cda275cf950ca2385224cc61d05fd121e16e82df132d12163318f9e89031a1c85386a8885f17ac21784d288f70f5c27542c58ee21bd41664205858a08120c5c18b03b23e720f6c1ed006902e607a80b8889f0e043e092c888670edc4de440b8c4221e42fa4099a16a02ec91e809907e1102629b89ce8807175436e43fd8bfe01021f5cc770452336a161c5fd05864d6a1dbd0811c0a3f8a1d7cd1f1a5214ec68943ab99ee321c0b88d2c87430ddc1b9862285870ddc1b9862684ff37448c78dd682cb0094011805300aa05944a0883e84e30d448f3813684933b84905424384860924044420d8bae4ad2102c2c30111045e25984b7236d02f606b841080f317043df403785da00dc25a80658a2e14643028a8725bd00de17781670c0a01941bb8037041a1d6c25a849b089e113408b8293017a120424284890d320fb403c8aa50fd102f6302806506ee00dc1068117089a10e422784b509be02f438c9334822f00dc227860500ca083426e8609040a045c8398a82840b410c70682b504320ba208bc60500ca12d401b844f089a0edc1bb820d0eb641cc08b834307dd045e3028065096a00dc227844d076e083483983770eb61a64304843908a2045c7e58e0d04e213a4619865e822f3dcc5318a77037607740eb820504fe045c1fe8ecc841b0bac24c83ab006e113425b8439089e01941bb84b508a2181423583a1041a1a6421987190b06227c5608a83075d083653b8a4d149e0ddc302846b0e8e16042fa81bb15c22abc1068b2108fe2a5c20587e7080a1022106ca77149a0ddc1f5847b08060832219c3a109be00da1d7c3eb147e14d41d743a1875600dc226844f096a019430283b70742227c1c1929a876f15e42ee8b1c874300dc22683ab076e0e3424c806508a21a641d0854509d2464a1d0c69914ee11ac2a6847f16420e821d5c4990c0a12d40328a69006e113421c844f06ee0eac21987470d321c6426f43ab94d2113425b844f06ee11442ee83ab163a121c274807915a912662448037089e120c24c47198d9a1b6c17382e52572197a23dc47b080a0e821f5ccd1125234221d7cd171a76317466e83af1b4d0eae227844d14d20eac87183ea8d830c0c1a8833884e3077410c82708743293423d83a102f61cdc39c872914e61b0465f812b18911b064058cfd10e6312a23dca4d1a4235c423d8d46890f3aa420c85f4884b1094645817119f510960b7816d18fd0e866688c531a660e846844409952e2a4c53b87191a8a45ec6a140c7971a05b45ba4065884a12dc7618037096a10941b986050eb60194579842b01a603bc1e08fcd0d82031c0b38a871df5031e01b844d096e1144204846b018e121c50946c1889a3c6c26f406582ce00dc22780650c13120c244849998661dba032c605084a0dcc01b84b50eb611441c68f0d089a1b040328a5d08d6126427480788933126430440659f9a2a1c0b380648d8318145a28b288c131b046844425967a00dc25a860908a22bec25b84b302ce24a417784248e374714652433590160cd439740c798de376c6ea8cb7026e023483780c68d831b040268c5319a235e46b08d6d0272202c0e680df1e39126638d8499027605ec095c7370e721ca453991b302551eae09d817a893333f458684988e37312c23d8c4c8933294c38d447b82760f6608183b502550ebe59c880b080a2cc21d0c80b1e0647321b7c1030fb9083644a8896806f30ac0b38605096a083401b93c30e8e1a641d78605041a12d401b93c31efe3f2c07583d9278e10e41b78b27074224641f68b3487b31204241803702ba) (ReplayFast.packedGroup 6 0x9428b85190af244d200cc0190176026c17a81d2813702ec00c809b035e0bd42d480250a2e168428c8625050a15e40ed41af8cb62b1c5f482fd1c9902ee00c865b0a2e02ec10e822321d6088445b81ae844702ec10e86590032053c32684fd0446474c85a8029165604d4249936b04ed088e2d480250cb6145c28e822324aa22dc17e8fff0645088e2d985a1227a0a1210ec01909fa196432684950176111411081550439088626b8ff8843b009400183130b52145c28c851b24aa15e40d788cf06f241cc595834c835f16cc2d09143050902ee00c809b85f20bec14240198032026c22280bb21d608745788b5a8177143c00c809b0176111456381670a0d006605d809b09de06bc222801903a62bc4012865b03fe4f440428e4105e20a0200cca7d00322da40128003007e16a42d985a10a32147411191411c922d74110861f224223fc8838ef71849088601285a90a2e146492a857883a700942d485170b42146431282850af20aca0d7ca7d0176026c277822b035e399c277822b05e206be01285a90b66145c2d085190c4a08842bc81d28177026c22290fd16d2145c28e80bb003643ac26b809304c208747ff92670c9607cc14a8ba9184e2f0c5e981af029222ba10ed0eb056a0a1205dc4450136087473380250b521684064809b088a087405d82610a2e14747ff8a7d003216cc5b480250a3215e429481f310322d5a294c5a90b42135c95d421d8b6600942d485170b42146431282850af245049d9821d220e1c645fe4277804a09a62d485a10191074e9d9871881372da4277850f04d2111413b820f05ee229c294809b150a399c0a68fdb08d612440e98003007e309c5e18e5517e514a6134844504ee0bdc28785071ccd06f60018c1d161e06f400245078b6216cc00d80a501da4d4c06742778b661684142914104ee260a134c4d704d10a1601285a90a2e168428c86250af24f4a134c0250b52145c2d0851915ca18942bc93b3144a0bac89040258a0e1e54283806f004a0a1417c82c121fe213c09382688a0f141c14285290ca6225c14285070d7a057453c46bd91de141c35e883d01060a1453cc5091d8523be142850701f223bc1b988c491df0a140ad850701f220ac7564507985629e4142864d0c8a23bc283800b0d71141e53c82850a0e23bc0ae864d0b52168432286b90c4a4ed40c248ef850a0bf44774a438396216247fc8ff039e070c5e448ff97e207045e8428585761e5453c84c3050a193432282bb0d7229e41bb8b6083ff000c28b8c01186e2c3c0ff8bc284d330045a78269178523be35a8aed2766456c00183130a2e1e8672e8a1483b7076c2104285a78a0a1447f8a78850b0a1461542b3a2821082142ca7908a2193432282bb0f420a140d486b8843308649b042858c9a191415d86b925a60aec00f865b050a29e43d0850505660dcc2d985a1098623bc4c1c21f05d123be9b088ef16710ace32686450d7229e428b85192746077415947a18576193432286b914f20aec4c187a114f62d7c00f8003062616c42d0933f148529ee53c82bb0566260e2d485170b42146414181dd0c4a4e8a3d0c2bb14f2260c28c851b096a4d5c0e98003175230745e18b4f17162fcc0e387a1230d260e15d82b38d3e193432c865b0c8a2a2c5a78bf327720aca210c5b30b42087c00183130a2e10820e9c1d313050ee600183130b6216841dc89cb0fce29ea0edc0030626168428e81db1f3908ae5cb8b7f16c605b40018313172e29ec581912d16fd06f65e181bd17a502ee8a08003062616a432c85b30b422fdc079822b09ae087405d4b57978622bc5e94a7d94fa2d5a453cb65114e2e7a5b4c00306b20d6c60b474586b21d125b3c6fb0f021eb25b2c14b02922e525b0c8cd25392d7e25e8a7896af2e7c09f8b5696bb013c0268b5c94f319343228a78805b00b48ec4b5b856a19f25aac3632471108672e93bb12e1090e0a680550b62090c1d1842109bd0e862d485a107412d4e10a9360963316a42d08b190c412d36039807126f92c6658c862496974f0c24b4b4983f245fa5a3c5ff07ba484c3124919827a051c68443a189060e821d1c4df0bca0e8a421c91910852d1623f931c968332fc0b88c76922b116c79443a1874224521d5c3ab168232440b98d00968305bc0b68c7a967b03e471d4817902e3522011c02b004600a40f788e696770eb42154b39875a440259ac07f01064492598c5ff09d12bde34e82a69503232459447918bca106493a845925551d361a18790845700a47988af682d305a42bd874d06d608aa355c687214e1aaa164ce2b059119c634a86711aad0c8e96f93b90645235e54088d718a524760e0891c96530ca433f8464923b04f448e48a58b4e229258ec0f316392b8621c8ae088bf125c378845e963b0304934493d8a8a24f21a8c30306a2463419c4b0d8ae63c3257dc6a5238d2bde22284650c86025a577c1c5039606fc6bd4ad395a64d423dac02b016905163da814515dd2bce042812695df35940a18147199924e62b289388c0715043014ae1a1d6114424a43a388b20ee2060c0f301820e8a56acf9303ba177457747a9962e1ea4409858b2131092612493249583126c732480b901643ca558c6870cce2a9a491c67b08051be637c8437124528f633d93488df328f437c45278b7e149a217c437085d1e9e1e287a6955f)) (q (ReplayFast.packedGroup 6 0xc5a340238006008a2ddc0030c2116ce00189148b63000c56a40c1800603022d4c0031639168600188608b37000c42e45978006192205cc003017116460018ac88a9b000c2a64273800609ca2c7c0032381162e00192a28a53000c562451d80062b0a28cc003100908ee001823a8617000c1854517800620321f1c00307c5133e00192f68677000c19d44c1800647ca243c00324e5115e00188e68143000c050444b8006484a224c003089511160019214812f000c04b43d580060f52089c0030225101e00190dc8773000c7e942bf800641d214fc003053d0af6001907684fb000c13e409f8006027a084c00302110a2e0018e3c82c7000c0b14283800616ea13bc0030cbd09262148427049109a62e09314849323144804215857a0afc472420389ae092422c844908ae23f420382030a1d083e13b8215099e0a0c0b089ae84071384101820f0a32111492a82470b56179c2fe86ed0516141c41782d70dea3f9a107c215041e280c28b8a2a841f0854267828304d2273a101ca2f041e080c1dc440791fa143c24381ff080e274c50189f5086e3a1c3e388350981101e243840706f1146e92789be86f30de428e851a842b08544ac4283818a0a0a28ec1ff06f20a144178e828a3717ac10f437993fe28947e18a26850b1bd41c383791f060a5213bc4ef04860a1403c82768487289c50182431455133e13b89fe890f27dc51789d5140a3c1c516428b80060a2c17f42258e820892124c50f04923e9424384e1099e28bc28cca031456257428bc9e50d0e0ace4e092790565133e267844524aa179c2fe85070d0e121437393110b9a20bc34089af0fbe2662283c9d11402256c4f189bf1322287c2e68515248d111621084850889133e10783b90d06495412382e311824bc490f44879f4a121c4e98a0306fe280c4fa8437099a1f1c41a8a2f03fe13067f48992892b4d2c313448784923e942034295852a2722203c4ed0bfe49541dc8421080d1116500895b137e20844bb4407890a101a210c5cf0b9a259a203ca0113e6256c4df899102c222fa1dcc95f145a275450289c312f6058433182dd10590e864ec89d71e0e27121bcc9d114023a8c4f9434d890e259416d8962864726cc16d899c85ef39f478742b3a1ee1f1c41a92c8852b27547e089c6849309245138fa504920a164ff89cf050728945148fc11d3e3dbc74289f113c210d475584e1218e2872124cfa50492280c5158a2f12ba43cc4e9837f105e0e1c2688161138109261248281940a09de1368a00849308541248663211a20746f7827721e6275213bc24904ee058406289c284ef0dfc3318f79211909a61248663211a209440e87a31d7a37bc87989d506fe3c1c26889f709c2279c2f683fb1ae205bc1e7424993a20314516424388d617ac34390f3106620c44178edd0fd61f6c1c384cf21ee1344317858b06fe2b644838903218e178c56e422b820e3fb2111c59b26b1088600181571e921aba10fca03043b274c7a289f4842b25444a6895d018a257a107ca2f13aa28144d689c3221a44a452b420385c63ef20ffc6871fe9076e00191bc83af17ac2fb89e083a7085c93341bd80061acc400416982d235f20d7c5f9049106a64ed83ec832f37b454b419181661e420b2c0d50ead03261718196818b3a147808e828097012c37940bb8b86101a032c0650b2d026e06b80c480cb16442c740638c8e1ada012c3551185006e2e784c0803319d441b40039856000c037801900da018c00193a5004a2d3402c80550a2e1464432888310ee21ec2a987e280330594001cc31017616843228e010036064400c84510136000c0d48af108a206a428b851d1ffe00940329121144a090c73340038136032400d8191017645040d79141004a000c189851700ca091c3d041afa6c207fa0c8c0c9003602ec04d865b035e0644726828317d207fa0c8c01b0192111407d8190835f006432c864526c2091c4c640bb8036026c05d82f708a2083c0d4c02500060c4c28b91211cba285a05dc167017506461b988dc8177026c064801b16a6193432980bb0496111445e8153246a2342064c02504d2026e00d82f50a32145c00d80250b42191404d8e0116120dac0d48bb316d215e400c910f088a032412387e717f62fe45bf83b924ce42d41c68b250dde1e9a04dc01b004a06a428b8bb30032000c18982fb041e443c503809b1f9e291426e896f13962aec0c982e51341026e00d8019004a0bec5d981a90a2e443c17b88a7140e0b5c2a782310006283c2e38ba5104a2a6c3a89251013625bc0c881af0406001460e41af83ce262204dc025041e06a428c85170af208545a181bc8037026c00d815500323b0c0d7809b0036006422885a10b52188401293b3144a44848a08aa1084106be04d801b0032009428c85170af205542d485a11d861892064c01921fa06ba00dc01b0192009428b85190af22c6417f41af90fa137a00dc09b035e00942d485b10b66168406486250e0e3ccc0b381d326c2075c00d92350149075e0128b19277e03220e9c5b30b420b8c10f83ad166906be01285170a3215e4064409b8136032601285a90b42188489a409b804a11141bb937d03ae006428c85170af20e848d6901e8033006427d8c30803316a400c80250b42026c5d980c88177009489a409b8b5200642d0905d0135006626c80188137) (ReplayFast.packedGroup 6 0x50406883b48433337410c91a7020908660a88c5d01ba050406891d482a305441ee849b01a201645f3895312b613c46d38dab2296178c014837523523be20a8c3dd0936034402c8be712a6256c278849f1b4e36ac4a781510432178c46083750cfe2bd44aa43dd9b5a15641ee80cd81ae329404980cc8bcf369c27889528ab3317406e83dd82ce0d1e02c80d112a636ac2788da71b5a126c5f3867507ba253c2bd86951afa10e40de822108ca125c1d283d7068d0f76068805912a613c46d38d3b1b5a2f9c23583dd19ba0c2c272cd1708e611ec6d243dd9b5a034402c91a70e3a1c4427283c107ba403c65245358a820f9482744fb876a462a155c38d055511f629a8a6087b311ac1ec43658276404a163c36b127a151451a42ab86020e3a0a8c059058e440c2ff85e682230bbc0b38d3b02a233740bb8da10faa367c45087250eda050c154826502220ab202cc0591b550a6639d82ab0f7100760e7801c80b3016423e8da880b3016468b805509360a640b440599b5601646d384fb1b5901662ac8da906be187465283651ac203446d584ef02d201646d2847320e2242a2acc55908a236aa30ec0530c3a156230fd1cf08b2368a30ec3651b5611440b4455986ca3584072813b01a213bc66e84f98a6a05f223ec4f91b590a2613c8288810f021c0dd8345060223ca1b2cdab053313f46d6426b87ae168a095c14901a2317406e817d0e762b6c2ac8da50e6e1c441b28309025611ac2d1917307821c6a095c14901a2317406e817d0e762b6c2ac8da50e7229cc39b872904d604ac1bd8363071a00346d78895008a02a2068c17701a2059c549428d87ce11fc2d140d19b5a0344082417981ca037406b8da718ba4464652415197ce0c2a068c28d01a212446d2848d08d62f9c148811102a233740ed845b1b5505466d4835500a205440bc87f282a336a41aa810122f10446150884281a303446d39235194a05bc082c1671a7503461468da906be13c4068813502a2494c0a082a11b26210c02780e519ba00ec57340d1851a36a40a08029021a34ec0b78ca5019a03441ee83e71b4e36941af805105220a946cf810519ba044407e802f17ce0afc2a6867f20c206ec0d381f881a3043469d816f194a00a4068428d852236b46cf9197230234ec01480fd020a0a840b78cdd1b26210c652804f019a03441ee83e71b4e36941a98ab6819b034c07280cd07ba369a0a0cbe70292051c09d81411b52367c68b8cdd24a60a64146845508fa09da308d0731949179e5f380f5075213022f1d14b26c21d6c59c85d9004516a607f904504ce48820f1c1e3118d163e3b98cea898b07040e18dbe897f060c0c08088812f175c1c185ff11c2025c2c890e480af131425e82bb00aa015c30e44bb897e12ec46641d382c20e0439a40c18b5203040e945759c063cd44664109821215d22c3cd030b1d08062e784290eaa0802290c3cf0f46294228dc2d9008d124e34884928a0f17a452544d38d0e216c87944cb85b628243ef881d105e381a258c8e51095124e28a86cb086e0e042c38704876f144c2ad87ec87631f1c37b87b3222e13d427987bf1d890b4e31c83b0852b25fc4ca8987052a12144c982e7128e181c7a78980852b26544c3897f052a264400f82d313250a564bf8961132a0a544c7848513263ebc1db897c890b25fc4ca898705a709644a34295932a1484879882f0dea0a548468992852b26548798833153625842e28687052a262c526855b12fa0b9412b8886852b26544c390f3105e1dc41c388330bd625fc8548961052a0b5c172897d04a60b4c2658e871da6260214ac9950bd6261c14a8f4f13022b3c31b42b389361d2a14ac9870566263c4ca8167090a26144bf82950fc24c044038961048e176447884ed1a990ace4ca897f0fc203141598980890b26544bf8987128e0b3c4bf8987052a059c3f082db12fa118e5c685168853173c36943a78bda1e6a1d0c4b1097a0e7426c867b0dc20b5c85883a7074228944ad85eb137e1de450043a1874e136433d86e105ae3c24858849b08520e844ff4429a0060eee4fd8955059e26e21d3c4b1097a0e7426c867b0dc20b5c7698a2d13aa0b944d689c313ee281421b837f0486134a1d0ca2912b20b3c4de439d83fe27dc3458a2c86f3190c32a8462869b135c1c183bb09ae0e0c2eb85ff1da223c486680f31cde12fc0c086288567261c26b81671a960a560b0894683db07bc0f64285869a1dba140c3a7073a0a0a124c1671a9a090e89489c2843f13e40b4420f841e2c8210ec1d1054d06d62e185d112e905a626c8169036a280a107cf37108d080e123893282d3080c107821d084606d4214841d09f605a44e48a0513b2243c500421d843a080c10781b5084610744f48a0513b21a3c142882f259108761018249041f06d447e828113fd05a62bd8d7d03c605a20dac1b5145e080c26b820f0852109c20e89e5043a24c451586870566257210ec41d13ca17dc10f420f89ae06d4517820309f613bc107843911fa257412192791381083e51385eb043906d626b820309f60a5421c83a1041e10a4213841d12621a747508493026223941bc8ae1036a398428388c1090a19fc98843799866145a107c43911fa083a14ac3a106f2107414a88fd12b607fc28d437991fa0de21d0c16712be270c0b08d4c852b0a5474f83a08007))) (q (q (ReplayFast.packedGroup 6 0x8a24bc49712b212c484d90871ed625244aa8e0f128a0b744a544b1892e25644af894d1e1e18ac40a8950892f3dac4aa84972482256a24bcf6b12aa198c7f38f99128a06844a482db12950e4e1c684050726137c9aa41e58cc61ea2029c05303c9124e0298574890b014c25d421f80a6087a22fc05310dd115e02984be83db014c0f6421580a60852224c053096105a602981688867014c540443180a62c32217c05315311096029857283bf014c0ef420580a60812205c05311bd018e029806287fb014c45e43e380a6476a005c05300150f76029882a878f014c475431f80a60c7a1dac05323210eae02988da8747014c46a43a180a6234a1cfc053119d0e1602988cc86df014c1c2434780a62322190c0531ca500d602980348113014c04443119a4634242788d20835724fc3fd40038006139a0c2c5eb035501ce6f192e91bb101c649a90f280df1a1c855406d878e495a02ac5c71e79014e02a888b00de01b40388073003e224c441868700a60b941738849108a215c7af908080a70154445919900de01b40c28053107d0156449883f10ae096443640539286014c02a8a8285f717f480442f98b9e0bae56f8484853f2cdc3d2863484e317b498c42678d0e42fc87942518bba4972111c5f70186148210cc1eb0925079627e821e837b1dd44199014823f1f1441988f909990416152810480b3051c0718a748083072c0e7860c806f000c33d84db0006136433d83a115721b34784830b0d3a0be2001c03709ba000c00f8041059213a402c89d1140226fc3038a2c80b301ac21c867b0d9a01644ea89c3140a170c202837f1f461f1475e87990fd61f341c984f30626126c460830b0e9a288c9ce892680b317ac87988330fd601644da89af06fe101485785cb0ab626e202cd0f3105e1dc41c388330fd6047c4e4805909a2088c95b411fa15e3e8c2a785551f9a27f2035c9ff137a28a430389ce8083000c01b84dd0047254c00f895912a225344ad895f159a0dfc87985eb10661fac2e590af0ab62552001c4e9000619ec1eb86df05da0ff2001c4390cf61b3410c8b310baa10e433d86510dbe000c75c82fb1efe010443c88e31695000e36685d500062cc401b84dd0cf64d242c586df0ca2095c01183c1087211ac0ed849714be12cc22884b7089a0bb41758a67149e2ab4310840b00d6297453b83ab15d22bbc08f826704e210946aa40238ca206f412885d509ba10e433d86cd04ba097c41f895f129625444ad894d1292115c343837f0cce019431c81e50622008c4a281f985b20d1a0f2c1e50d8e20fc21c8497061604c414f88c11d52255c2f88eab10661ff42e885c9128a255419081ec837b10e436684b503f2125c0de86708623113441f8310806f19ec2018036868f257c4a581af835e0a5201bc4390cf61b3401b8f4d1ef643442f085db068d027604e83e2806f427c25a8037144a1b8c4898a29086625d21a3c6f10616482217cc43908bd0b2616484e702ce1f4a164c9530d9a19ec10d82511fa225bc4db81e91da6272c4fc837f0e923e1440742758f8a20cc70b421b8872086634e827683f315ec27341798cee14f47ca802704e505461bf842e828309d4224412b86ea01f41cf85bb08621f0c1ed8282824f210408d411186be052c37e40cda20617fc8804059939226bc0b0894c809703346b081111a2e01640258167152a34ec1798d9f027a36b4075804d05de11c49e19073246a368466e8da918ba369c58d826511f600ec157808f06be1c8c6d7893b0e1a07e48a791cf03e6368c068cfbb0d59012e0668d610222345c0688da9027e013402c814119ba055455084711d86317406980eb1b4e00e4652835f0096368417c8d9f02564cec0938d3b006203f44a088bb15f60f0435f872f1b5e48c4421857e8257098413d8b4880970b5c02c80cd1ac2050466e8aa118ba11c40758ca5011a03446d481551d86369c1af80390222345c09f89530436012c6d5815104f2367c42181cf031236bc095871314e6187a0a8c0cd1ac201640aa8ec315423dfc1cc85a505920e8a0a0c0cd1ac201640688da90222345c0a08da112a6054413282f31b3d054608c89490a4a13ac24f895a828303341778d60825702348d1893d1b4903460668d610222345c02c815d1b5604ac6cf8ec3030a369c07580f1194a31742288cdd01fe22ec3978717238a03446d6412b80b203346b08dab08a233740ae81111a2e3ae415d8928820b0a7419d40d180b20f0490c86be819b041406680dd01ae04aa066cdab019a36a42288cdd01a22af2095c61118b9033609580cd1b5a05e4068834712b504ae0688059025636ac91185e6825704ac0a88a64825704ac10c8da6825731740a08cdd019a05446d684f10e8a368c148812b1a2d08666d6814119ba034410c82911236345a10cc05908d64e24272414182a203440bb81411a76106c10d87d905fd05066d580d100b2254c6d6817902a236840a080d100b22f9c2788da706de0ed410c8c5c876b452c2f1802915e50dbe06680d112b605440bb8afc8437086c580421982ee05ec39c8a7322a207cc02282ff160a38ac43940cd80b236b40688953093e033466e8179157a0412066c0d11b5a05045f3830b1a2e04141b787290e6e396c62e80cd02f505460a080d100b22f9c1ee815118ba037410c89530616256c24f8d17025e) (ReplayFast.packedGroup 6 0x3d62ee867f0652438c7868383077a3b3c4b980f5016a0dd45dc802b0b02130c94c812508c10a1e1c6833e84d301441aa8058819b03d41b683a9019a440c1bc84c0844f462c1f984730d81024e049843e82830dc433e814103ba14bc34b91dc844700c48b940798b16088c5058a110e9201e44fc4223942226dc1118a0d1fc6088c2c58a0d0cc61a1c113882f0ee21bd4166896f21761662113c2c90b162684568924c8447009c34f858b044627ac34786eb105e1dc437a87df059a26844b782e31f4a130c2d042239f5628320fdcea7155e0e82038c7db0f0e1a0c983865d127d004616c8071037a00441118227145a198c78788250fd60a5473981fb12f5089e14a807105b206f400882231d3e280411387f71bde4e42113ce9f0b8622b41348e7313f6153c4b68f91133e3b644da422386fa28bc14a8223004507ee33185ed0b86423441287990fd64844456860b062629a450d401191fa01c41be85ed05b20fec008849b03f60e549cd862b1d5d07ee362837d0bda170c5088eaf09e618b43e882270ff900461fd81bd00e20b641438a1106fa004419789f703f61f144128f0f0c5e3a1c50241fb887219d42e18799072500461be85ed0b860f2c14f879f0f3a153c3cb86f50fee00441cb89210dae183c1898a1b03f6177c4bd432f8666288c19788251242421c50d87e913590cbe34986750bda170c3f58f590c150a1e1fd807106fa0b64143832f072b254c1118294865f170c34781851dfe20cc3f58269039a0df42f687a3079e03641e5832f00a21e641ca882f0dea4e6c490801109422d9a143c3fb050e218c42f89eb1dbe37bc27b428787f619d421c8071037a3a7c1be85c310d6219c4fc839309ee1e646f78825050d0fee0de8071145e162c1fd82d900e206f4517858b0bda126c25a89f50d1e4e6a1fdc6750a4a420c85741bd803e01c416c81bd145a1b1c1be85ed1402047c2e58227258a285a0dec1bd233201c41be85ed05b20fec2e587c510664e44502824309a10fee16c80710d9e162c1fd80710d9e162c33c92850fee37bc9c889f70872170c1be82d90f3a17b42ad87770796126c215c32d0e950fee1be85ed0b86286c43888750d0e4e44486850b1066061425284a701c61e643d187eb00220f2c85787ad0abe3d020dec67b05b20e3430281bd085613a46ef41bd85b206f436d80530c0a0e346ef8b13223e05a20dec2d7003e01c41be85ed05b20b9c1728f3f07f606f44b289970b4a26e20dec37d0bda170c29185ed214218cc51f81bc8a471b2c4bd89ad143607a4289927d14990fee4df89771352285c36581e9004208d414a42278f461fac113829480e30fec4f2852307f6279416c89e700e225a48508e7713b901c64f385bb05b2170c14a823500e116ee2f589e687f7276406289e685b30fec4f382d907f616ec4f186631e1e0fec2dd88e913c5148e00f89e285b30fec4f289d90a46266c2f089b11c3625a416c85e7859e008a2f0c3fb13cd148e1fd89e5071a4e1c29145bb871a23f429145a78ffe0a522c5c2c9141d15ce06083db167512262448697271914f66258c3f02e2314a263c6b90d7607742638457073e0bfa191c6630a7a2c5c2a783230d16127c50286d10762209a29ec66310260e1c37a8a051ee2200a191c5cd0b8e27547868a1a84e327dc0d5c58b035627c44fa82710bae169c123857325c223644eb89ef0bee1a34373882f0dea14f41918ba5248227b229ec9f5122214f22b9c57313e5169e4b589b313ea0bde16e82f884e327d44e3829504e227b433481ab13e226cc233896b0bb2091c17b89f311b237c44f742f784e227b433482f7153d15662fc829484e317340d589f113660a542338ed912d606844ce41ff85ba47fa0d5c1ab04e227ac4ce89b3052a15644fa8a37008e007c0ff455983560a544d985c106462b7a0d5c295136615640d5860913e91696333855b0326149a2b9c5730b17162c76989c68b1726cc4f485758c0e008a2b9c9e90d0e27d43318dfb004605844d941ab8aea27cc1ce82e304ae42ec4f685bf0ae6156c0d5457584e223f44f545738ab227d42e082610bd6217c43189f3073a156c44d82690c1a063c073856d08760d7c521455984e24e1c1644271852a26cc76f882f0dea09c44fa85c108ce3b644b5899d217614f67b589ec84e33b7c41987eb1cd2007c4f9853d12d6171411a87ff0daa09c493681ad0a9e275c81e89ee8a7b007c4f98edf106617ac2b589c725fa27b426689e889ef09b420285c30bd61f343fb84f309ee183c30583630292038c0e68fe08a4b1fdc6f78eb48a4314240b443a78d920e041d344eb803e26a2272c55b14d50ffe2ad81ab215d0e8e1ff868d20f908e605883a2846f28cc7db40bb8bde101405d84f309ee08e411b84a7094a3b32224c5ef03d60eda217caeb113d0ade15b819d0cf901fe0f885fd085e01fc22441f18bfa109c0f844dba56e18f47c544cd86fe10142e5420185ba07a410044bfa17a2c5a25dc9d5135e259c23389d288f7124423d44978b5e169c077809e83f3054c1fe40438daa0a52011c02312ba125c40e8def12be3edc14a402383f2251402182e70cf63d3c9a4802283f312c44a4894b04a607e2021c4d9003e010c85889588087256c0218f3f12a9010e4af84b11292010c405894489634e1c7d782e509623d3c4a644b1871a)) (q (ReplayFast.packedGroup 6 0x346a02ec0591b9211440188eef1b8e11646e0835b1ad6318c06e802f1b96001468d813b009a03ec02e84731b860f5c1b390f5068a077c2168dcd060236c41c681cf11e50176138805998c601446a08d6b000a346c0b680dd02760f62028c005045600ce5838022806301e4017cdcb043e372200bc26b1b81001e07280071b89002e06e810b18c5001e07180dd01ae001c6d08c6319521054089400781ba035c6319021195100166e58c05000a053c8bb82911b62001c28093812302339401880fd021e050c8208dc300a2005c6e28353001600bc63180f11145002e6d881c10396073c0e3806d1b2e36846e68d8500163702017c0e120c1005e241938d09120af45234007800a001c00b8c6301be0bd46d04017800a005c6e440079b8e30140038c630616059c6a08ce502020a446d8814b005e370c028835520c2072c0e3806d1b4236146e087dd0a3e049a017c1671a82040400280f1052236c40a5814f23d600cc7b990610376073c4638dcc800f0a446d88dc70296059c6a08005029e001c6e18491006647ec929803101fa33948158dc5005a0e446e080b500da4182003c2911b62371c0a58355007201440038ecb0e46059c6a08c05205a0c2c672400782ce350404782911b6200140a781cb039e01b46d08dcd000e0eac6e2401781e217ca003c70f1b81001600284ef002e139a002c291005e370c00b8d6b010636c40a380591b8e00cc04c83e722d214c481092531b823714631800700ba001204cc02f1b8601646e380331ad6005c0418f7324a6001a02ccd6b1b62051c0178dc3002e020c0a991971a8201640be87370e220264654900f078246ec018813481330da48b98031230101668cb8d4106d2005c6b5816f2302088c654402f9ad63014028809902a6465c6a080a719ca00ec1488db1015e05bc8c09177195200bc014810f054a09dc21f804b00b20cac1ab8b5911323732057c099232e35040538ce5020235ac041916a814f005c9294099802e494c6e383551ad601440418291000f33940038dc680db36c40e380ae800f35ac01d814915ce36c46b5814902fe0a6400340179ad6020c23584830922371c6e1814900a20d540368ce500760a440538c63002e0262057c0af1b09005e6e3835500a235ac0a484ef1dde372400b9235022a32a41c683a523f23704385878323e9005e6b58dc71dde36c467281490096005c0e588ed24661c8c8168d40822b36c4672803b1b8e0fd46e692bd039e3f82053c2911b6201b4672803b0906371c2488dc306aa01446b5814908d6020c05384ef1dde44646e48ca9075a488c6a0810102de2be46d083f5257a1eda053cdc706aa35ac0a4846b16dd026682f87008107039406e80d71b8a318c88c8ca880db12346028dc908b6076a019c35f013240ac6e2401799523dcc6b58db10096300c6028bff014e04ac0b78b071b96350408691811b8e0a846cb875903e6011415280171b8647ec2488083029a0694019808507c23eec1a48115077e15042958282806700cc187854d0345005e3ac81fd03ea08a401c81cb028e038c1aa82690ebe08fc4ef8e63093e005c99783c900d904ae04680a70096072c0a380e302f6026c39c873b045229cc3b48d97015207cc02291e121cd044e7f58c0501eb082410b80f48217301407280e301ae37146d08ca9052642d42f2820901eb0f5481040e986de4a6a057cdb1180a07040e581cf1b2e36840578dcc816b01447b991691b8502be8d2823b04b6048c72640ad842614ac9ba409986aa0d6c6e183091b8101f66e682970a5a3014089827d057e10f48d5400b80fa002c17e8db080fb14b40ec8c050216428a005c00b1b8e052c154835b005200c40c4854303b2301420590e7034e07cc10884cf0a3e318c03e8dc501320e341fa85091b91026618d87830e1602b47408ca880fb318c6728391005a01260b38d40805b01248164019870619fc1948f0d1d7e09ec00c865508ca0ddc03e92ad082e15bc04c90b504a24c7405a847f005901f6786827b0cfe0ca400c865508ca0ddc2d585dd21c63afc1c1858122e2130c0f08089255603a427383f08033018c057808500fa3c342ee867f0652438c07a8581040a09ec261801881eb4ab47b4844480c702bc03e808504f603d42ee867f0652438c75f8f0d1c1a0efc52984450056160405a84c325562ca409580230c9e01f40428d0300c6083a057c27b0bba19fc19490e31d7e3c3470681e1255642d4057820b250e294c222802b016a1d1c8b891d903f502be19485dd1e1a19fc87181e1255642d413d8ebf1c1a066c0a280af06d6107c0fdc4e707d902be19485dd1e1a19fc87181e1255609ec75f8089015e10cc35a825083c30dd420c8088828b177433f832921c63afc95581451d720ed20a2c3290bba4aac85a8e0d0336098413d867f21c63c3414f8081069e0ddc1b585711ed207840a281fb14c62acc14a804b10862a441f5429f865217749558e0d033609ec33f90e31d7e02240578433068e165c128c5dd255642d41c1825120ae2d1404c427b8bba19fc19490e304f60c94956829f08622ef443c427b81ea09ec78683750bba19fc19490e30832022409281550642137490e82e905fd09ee19480f508a238342ee867f21c64aac14f83991e1a3afc13d827905923f7c3a342c99772078475c82fe853f01f40928aa50169) (ReplayFast.packedGroup 6 0xe0c95789730b220c4c915854f165a29044d14059935a01640028fe31351016602c89231355016641786f5133e3dac74289a313324ccc031401785d2005a02bc0cf0bfe027a002c00505de0aec34b802702ce19d47d587cb0b0e139c5908022800b01647d282bb005e0bfc02b8f7f1d72007c0ae93c307c63b0c06988a51f1e0a1400240598d0616dc7cb856705821a0c013869704ae01642c3821c80b31a5c0bc405181fe23d2025c1411f7501261f4844a805b19fc016403f82da0d9201dc5050a4100ce3498ad2806309cc565402f85761a5c249402d864e10949314025a65228b200bc285000d002e24b83d4800f0014003800b1ad5001e0028007004a301400b8ca901b6035406c8dc518c636846e58503005a0334230402d818218542b94017a0e6001463180e1006100160028d1b004a339407f81390236001c6e380051a3601442398dc3005a37141af802519ca04e401d804d0e463b2c00b8db10b5207040e78d851b2e37340c4893c802f001468d804d004a339401d8139000e371c0168dc506be1c8c765871d0e5201442398dc308d6005c6e58eef05fa012c0e68dcd00662eb2016cdcb005a001468d802519ca00bc5838aaa805f005c277803f005e370c1b380071b8e001468d802519ca03fc09c804d180a03e459e842d0bae0e34024846b093a168c1a2845d07c2370418085fd010e23cc18b828301121df40ad87271b6204740e581cf04c22d646d08dcd040e16c2024c02f1b860d9c01f801709de03e4216838d005a32a400380051a36009467280ff0272246c08d81730e46350438691f9012a318a017c03f005a005c27780071b8e001468d802519ca03fc09c804d06aa11cc830804901f200bc6e080071b8e001468d847306aa009467280ff02721edc8338127071a15749738dcc8093009467280051a362c1c48d403f805a00140038dc71a3600fc6e18473078232a40128ce500920cd458380f901fe04e40269061005e370409b86170f1501260038dc706aa370c01fc3d71b9500b60168dca805f0db4024402d800e371c016835f246a3712016c017000e00bc6e192351b8a3bbc86f80eb000e371c0028d1b08e600946728139007635048398c63005a01641b88dcd09fe00fc0364059805a009467280051a36012407f8139009a4182024c1bb00da056c044402f802e001c0128ce5000a346c01780491ad63bbc9198d4102da246a024c3e71fed00b60028d1b004a339409c8dc1072200b2017c3e709de001c6e380051a36009467280ff027211ac8b48dc102361c8c3868785005e371477791eb2582318c04591ce805f03bc1b391ed055610b200bc051000e371c0028d1b004a339407f8139009a11ac6e584731b86046c391802f233e459c00b8dc4805f001468d802519ca03fc09c811b0e4e1ef40038dc708e6370c6e5846b00ce12bc0178d6b155601246d892bd03820b1c6cb40498066373401fc1cd05fa3682019c0051a360dac18a8ca902e60122017c0051a36009467280ff22d605dc0038dc7000a346c2398dc31b962c1c0b683e71e5a3502003c0051a3600946728139005e13bc02c8d6b000e13e401780591ad6001c27780051a360094672813900760134583816d1a82489c025803315ce01646b580051a3605b46a0803f1b8a372c583835306b2370c1468dc080b300bc2808dca805f00bc6e54033837e072c6cb828f1b6100be0b380051a3600946728d41005e24bc6b5402f9a8200cc6e2802f000a346c0128ce501fe04e40268173195241cc7fb82f505e6318c1f3804b1b6203846e181cb105100ce01993c71ad500ce0198d41000a346c005841080a3001468d802514b2339201fc005160e48cc6e540339b9648cc00293c9006500be0128ce5000a2aac68d4025804a00bc6e281d51b9500c66e292351b9500be0178025000a346c0b38d410062034c07b80eb01e2012c6548c6302e6284c6e3813f06be01441e083c51b86168c6e0803f0e561cbc53987170afe466c1199164807f059c6a08031004a03ac6548a131b8e001468d813f007d014600287031a3500fe0818173025100c66e480250826372a017c1671b9600940188d4100a2370c6e4848f0916001468d8103005e37045098dc706b611ac0128155180a16cc01f86830b360dec1458d850e5e09bc6d8904501a611c2028cd41005e370418180051a36040c5098dc706b604fc2358025007e0dec48582270e561cbc39987810f1a1ef41c78319026e12ac1c6855307820fe46e68dc501f24b9a01fc025000a346c0b9847101d632a2018c4fd1b9100960128a131b8d00960128dc1005f11646e44025893635ac6e580830062001468d813b06260d6c0178da101e6009401f8db102ae01440f183dd1b863bbc23983030ec239646a0838d205101466e681c9038636141448d96807f00c40798c05039e071c0e08dcd1b0a365c10881890a861464727402f9ad6038c01281cb00a236c2012c49b006200bc6e580051a3635ac09d804d180a459c39780251dde37249118d410bc6040c0b683672316370a012c0051a3600fc01289531b8647ac5834051839a07140df8d851b2e09e403e8f308063372c0028d1b1ad604ec63180dd1b92114422c8dc71b820d6c0188eef00a23504081816d00b2017403d84fb1b8501ee025845d00f607340df8dcd0a8a365a03dc00500f6)))) (q (q (q (ReplayFast.packedGroup 6 0xdc01d89670a3626ba01dca3d0043000c0108e1b12cd008600189cf003e00842ad89cd012a26bc968932b1331008600f80950006273c14a86871c36259c11a85c5126d000e33d801f012a1a1c0018faf006e4d24333802106fe00ec011860712ca174406d403b8c7218ec032402180061b7c16b8faf006e007c04a8687136a011c14a4003804201e41c68095003e000c06a89ff0b86101476f8583106a153c2aa86f713fa3f3423481aa8007000c0108079007615d404a403b803e02544de89b50bd643cc266883280433c24001c01f012a1a1c00180591fa201ac7d7803708061b7c01d82d7052a008402389b8804317e434385c9004227644b489b106fe037a010c5c90bf21b1c1be8021008e2592010c51303ce1674010878704621252035c095037a007c0eb89e1142a26f40da897506fa037a02cc095000606f41c6805903ae278450a89bd01b201ac06a837d0a26172413a87990f4622ac97286a080b3007c04a80030d0e3ebc01b93490cce016428985c9017627644b4837f01b737dc14a40bb812a007c00180790bee4e4448688330936127c3d18271218a10e42154059937227ec4b889dd04a609d42e881e90bee0b4c032400380b2000c7d782e5003e025403c84b1071a01ac05d89b90c0e27ea05dc5c30d0e036a001c095000626e42ba89fa800702ec01b809500b20e34011806b02ce17549a485ff000603846c8819312da181c4b240e19f26392c31040bb803e025402c807925fa007c04a805900f221d443889b913f60a5430381eb0f9e02ea02cc095003e4e1c8cc8e71216201647e882d70b7a03841dd880b12ca179c4b640e1942a25d44ff89bd06fe156406fc1e90a261a1c3638df481b7095c1ff409581c2176c738807901c625ec04a8295046a17bc06f80371386036c98b92cf0ff1038e07089c301be00dc129809501b60b9c8cc8a0500f20a542f784cd0eea3eb401140e193861b2c00f80df006e025406d85c3143603844bd82e72332281403c837f080a112414a40e18f12286a04ac0df01b619ec51490cf2692270c01b897b05ae281412981e906fe025206fcfaf14524e1c03c80db003e281436685690a2e09c206dced313a9007e769867b1fa2007c4bb89bf03d227445168a0106fe036c36390cf1c56289450b85eb258a047a06dc2d705ca26a41298095812a008a06cc40900f103564e4801113fd00b60cf802d0111033e41188311eb903361328fbb006d0306543911d144902be2288485015e092c0ac83fd049a16e41c283770352138c6f340b5908e008a057c4b709660e12053c5011bcd026e0b48510812f025c4bd40999e1a0ca42ee8f17077a0dd4829409792ca025c02e8026812f3b4c4bc4027940a009c4ff896d012e28042f585c51da6280c04c896c812f009c4ff896d140a026c03380971f564b8c0d5409b93b2026c47e807881373b4c50185c5014e27ec04d801f140619a42f68675174a4bd441289e90fd612d4841932e814f3c2c78689fd0a9e0e8a04bc9fb12da007c50186690bd620cc41786f51c162e9401b82d703ee095c57f854f0aa2393c2a589fc804f023c05392af140a02bc5008027012d02be0538417011e0e0c78b89fb10fe0cb4057834313fa3aac74c9362815f029c1a6808f09ce4962053c08f014e248c50140a792da173c4ec8a050bee023c053803705be382c40e8def1dfe27a405791ff140102be21c8675109a1a542bd8d7d004e0882053c9d90bae023c0538a01005e23f416088d91afa27f40cb89e909c6207a053c9d9140a17dc4b685cf0131026e16e89b4813307fc4da408f80c6023c50240918122052404d408f80c613740478a2e812b3b547448fa6811f018c4e18063011725ec041c821004501f60b08fe70db2207475e883a80c7018c4da8295010601f403189650cda26c403389b9010f3dac40e8def0e29020e03e806312ca0a542fc89bf0cc618fc878407d80c613744e0406389ba018c50180230e2a20bc3b884410f8e136a03dc68f0df1018e02e82f712d900de0318997135a267c01b899b11fa26a414a9391105e0e1c3b8806d83a6008a031c06309d601e44d6899f006e266c2fb9391106620bc41a87a3070e1bdc03689991d4643147438dfd133a0cb421a82b280db3b4c031c997135a267c02e89aa806f265c4d6899f006e267421b92b7004500de4cf89ad00c6008c4cb816704b200dc4d540679e160062031c023135a267c21c8133134a3aac41783870ee2136c4cb405980b21364031899d132e267c4d689ab25fe2694346924f0045018e02c806309ae2662031c05900ce26a44cf89ad003e26ac03180c5134d019e4cf89ad1f8213644d54063933e26b47e08f61135219a43f289a280b3265c03180591355018e4d6899f00bb0964011405980b2269c02e89ad0bd6267c00f89a921e620cc3f58063099a1aa485740639da6266202ec07900ba266401189ad11fa26a43438059134e267c16790f305ae20cc4188e9115361f6c4d582850cc6427422f83132126268a02ec07900ba26ac02c89a70b86267c1bf89ad0bd61b1c00f86e31e7e26a44b189a303d223dc1db899d07ee143202ec059134e26b4062899e80b330b402c805d135615ac4cf8999135a01744d5892d13523f8c220882f0f8e1dc4743863d132e3e2c011405d935a267c02e8ebb1331017602c85ff082e) (ReplayFast.packedGroup 6 0xbc03c8041097a010402f934e808304ac02a89bd137e198c02d804126f220746f789b12722270a02dc055137a270c02d8271136a00bc03c812b018a02ec4d7405b80aa26f44e185eb137e1a1c09585c10cc600bc03c92e31eaa0b5c06d8071006e095c42d8ebf1371015609589bf005e01e44e1805500b500be01789c280cf07b42be402f825600bc4df868700ce26c4073890f135d019e01789bf0256019c02dc9af011e3e0a017c05b0256025c4d78087136217fc01789b5103a3a141bf8ebd1d56200c4dd8e2704e1021e0958097135e1734043805b0bee1b9c419882f0f321bd499889210626057c4dc402f8256025c4d7805b124200bc4dc4097810e019c073408780b6017c342868f0d1a09c44dd84b50ace399202dc12b137a170404b89bf010e016a04bc26d0255021e095808713761a344da8067102a26ba043c087137217ac02f8f0b0d2615944d78fcd080a09c43478ac12735021e04389b480cf04ac4da8097137a09b44df808713721774194893900ce26ec340868d006e19ac5534087810e04aa04bc9b5025613bc06789b90cd23dac7b0881d04e237bc75589bb1c4e0d0c4df8097003e21fa067d333214a033c00c40e7825626c42fb86e7105e1bd44da8f6b272e3a6c7cc89b9137a259485280cf937e025e343833701ce26f404b80cf02561a1c19b80e7137a025c07b882f0dea20c43ed88331dba198c02f80f913724ccc78683291376153c2f8853f09021a9c0d682a909362bdc87588c081ef20bc37a812b1c1e06c2073c82f0dea04ac331937905ae01c407b8257006d033e09586870cc6033c3ed8e7b048e197432892e101ce16142e389b9259a117c78689bb0a9e48dc86440f99ed604aa07bc12b00e2170401b8e0f10b626e2073c12b04ae00dc33586d1011f20746f787151369015647e89bf0d0e0d344d892c9106620c43ed8a9b09ae26d41c0812b11fa26fc3318423052a039c4b29255048e023c2d6862713720c4c2a7805481cf04ac36285cf03ce22cc94489b9266626ea04bc2710256198c0c34041808205cc34380971362296c964409781b60b7404b404180e200dc12b85c105ae42ec02089e709a62772020c071006e42ec0f982d716b6063c12b86630b8217b4073885110aa270c4dc82e10d0e156c293877b0ada10ec49f840102221fec02040e780e200dc85d86630b82039c50d8f6d21e5039e038803705ae2d6c0c785c10a26156c92887d71bde43cc14a81eb074e281206dc0db0046198c846881d1d7a09b44e189d51f46281206dc071006e095c0a782d702261a1c031801121e604cc42d90bb020101c60388ab1027d01c609f812b04a643cc4178023052a1dc47d6813480d304ec0114063824e018c034812a80c7049c2aa86650202199c01b90bb0266018c14a40698aaa145408a81390d0e17ac3638071126e3a0c8028e3f01b6099c0e58833106220bc1aa80e702961dc442c80692102094c3c9823d0ec611b498483070786472a038c6870b1a16fc0a18101217600dc0118e83105e1dc409d8f1080c7227436a40118d0e0a5411a85c50022153c49b40118d361a1c14a82350b8a061434382350b8a07cc2f780f7025600440b480631e1a26e48da84e50ab6265c16b86d500e21fea008c0111f9a09c47a289b481ef08d42e281e708ce43cc419888f211e18040808f0d02b503c611a85c503ce07cc2f781730226270c27286630a0e29ac1008a1b0852288c2a7818f104a1a6c299859f111d02c60f585f90dd1029e16d866b04a60862047c4d708bd020603c811314521704786854f01021b4441287eb166e029c5028f0b145a279c786854f06520e3408981e513ee0d0c13f808f0046383c4e1815700f9029e5148f0d0a9e044c03c8b3713ce177470683290b82288c00c85e91c1e182c1fb92ab016602c47198157000d0206786854f022618bc331866b145a00dc7858e0f003228144f38e2f15522cda012c51f004a28b417182610226171c3348891111a17bc44d8257031e24fc2b6843b0a4e1fec0a5835f1c11011601b81130b8e270c76c8294805f00bc8e14031814e02040aa803103061322018c451014e03c407c84530766115407b86970d8630b401882730a5201144b340b782260c8c51640a7816e029c9e1401782b20ff2001c003002d05ce0018ae282d3000c25d415d80060a120adc00315ad055e001910c829f000c58a4145800617d20a1c0030c4505060018868827f000c5b8413b800649e209cc003110904de0018a2a826b000c5014133800625e2095c0031381049e0018a20823f000c4f2411d8006274a08dc003144d045600188888227000c517410f80060ba2080c003143102561718fbd012a16bc1718279040605545508fb1258d0256171819d1f7a04040aa9255012a227a085c00309bd040612382b5126503be5d58b7502e22cca075c7af0f620e1c41888030b263a4a071c09712cd002e0058ee481c30c3401a40df906620d43f586f7262a13cc2a792a081b717ac45440d9a09e0d2c213862681ab058445840bb89ae105428640b98422241204ac37501f20222035c3ed11961a0c34b82b904ae165c1538ef3036e151c1f8838b068d01962e38a1480b3494c7de403b842207648c489050172101c30d83a90315008600690b6803f000c04784de80073b4c14a8003003e025434380211f5e)) (q (ReplayFast.packedGroup 6 0x4dc40b692271a7d016e17882ed000e0bd46b480dd00be05fc39c8a7300b607cc5fa830b1f76057202fcbf502922c2c53781051b71016e8a780a91a7e02349138ca680ab05641cf405383b202e2024cb4119a101060208c98808f012448f4045829205f43c7873c80870e1c37a93451c5d010665884f1195d00ce0e08ec88063000c138402780063e5c1384025800609c4121816708c5000e01380330086000c0198031004e28a4516804105c6001c06d829508d60e747078025143501060138a05086e044c0188a290b8200cc235839d005e00dc020818d00a630ba018c027022600cc001802f048e00c498589e7052a17ec50280451446029c01b81a100464e7c1e840458006091c0188027140a17640898033145a198c2fe81f110721f2422b89d5078e055c7914043816e01e2020c0271452009c089802f006e480441187db006628b4331846b073a000c0228a0514363c1422f89d4806723f4018c02708d6139c124402788d6009c0178033099600dc00182e3006206b415d8fbb0d1e008c02c8295045e02fc06188fd024a139c12c80b513b23ae4761806a806700bc01980370046035409a4033804e000c017846b05c600c40d6889b2176040415d8fbb056e03243418005023617ac34b868f0046016474988330fd60a540dc822f017e030c08f833d098e01e449285bf04ae1a0c2c190af07ee04741f78125032216e4019403184ae1a5c15d8059054d00b62f28f67047200d2013c04300060b8c347802f052a17e437388331cd211ac02c8023004e08c417a822d017e059c5414027800600b4021846b05c60164023889b031e3ef415b82b52176032401782ff08ae00c40b38007004611ac02c82b504ae1a3c14a85f90dce20cc54d8831004e1a6c15381ad045e030c02081370202046c2df8054808320cc54d804100aa289450b89e324a218042c486dc80ab008c235805502c235246a68cfd08e613b42c48d4480ab27fc42d89fa804f1a3c3658027018215e49288d291b7e37946a78c35142e1a8c23782ca808f0b8c7de82b508d617649858203030200c403f80d909da01ca021c68f005e0a542fc86e7105e1dc40f580371f7201a4788402d80f200bc011802d008604dc12c8a0080871a3c01782950bf21b9c41887db0006010c01b84cb008e01c408d4043a176010c08d825913fd010e320810104b227ea016c68f005e0a542fc86e7105e000c01687df006e025444d402d80461a3c01782950bf21b9c4178771000604ec0f582d11e220b5c01b809516b5009e08d801180c604da001c003004e001400880e312ee3c1c4b640118006010c0084003804e000c008802f005a047c20e813500b60bd4242809a805b04cc01780030022009c016811d0ba207a436585f71dfe01b41be883307ee01943fe402d869a017a013c011000600bc0168055023601ec08e802701024d3408f4081a5c620cc2f58ebf0202008c16788b911fa04da03dc055023600bc008813502a205840114055802200b4021c2f7005d00b64ba80e30bd63d144b64011822605cc001801114520014516866308d628141248f2309da0d344ea4011800623f44bd80431459000e0168055000600445168a29008703c414a401180aa00bc17b802d0006015409b811b0022018a001c003022600b408d8055005e008c971882f0ee220cc734846b210200dc021805905ae0b3c09a404384ae1a5c15d82a7035a169a001c055005a000c01782f705ba2814372808113a9000e017802d00aa000c17b8a1b14520b7421488250fd61a5c011804314460b7421488251cd20a547c38e8f0c02279a021c5510085000e02a802d005e000c03d82dd0cd228543a98a1a80f700bc02a81e90c62044c016811b25c620bc3b8806905a9000e016807b0226046c2f58003101204d2001c07900f6044c016811b25c6050c01786cb0c5a01540f485eb10661ff400192e310621ec441987eb0f3217ac08a81390a3e18ac317869f04c20b04043847708f21fc4337849b0942127418287850ce60c640938333023e006408e90af0736155c37d40878582098497188331dba147c31786610d3e1fc439c8087093611cc3398127210612e2043d2e3106a1bdc41887b109ea13cc440840d0f5501ee0178055005a0b74043807b0ea627fa043c02f00aa0b740168ffd010220744ea8ebd1d46281202ac02d00f204cc4ba897b0b824b8c071840504da1d4c4bb80df02b900b602a8135005e01e42358005073a00b402a8113026e021c24f8133086e0b3c14a85f90a36407405884410d56095440887b309aa2c5c23b8129039e45f2043c631035d01560168005005e015451682f912ed0156016800500f200bc05b86631ec2009c21082ea805b00140178173005a0b744bb8fc112d900b603c8005026e127c0ae82d71f7a04940b98b5b08d60e74043802d049a415c02a81271d5620d41d8813480ab1a0c23593330bfa1a6c48b8563256201541358548810f04047278087024e0bec09a832d01d611d2043c6650aa612fa036c5f70d1e00bc3658133023a07a437585d106fa20cc3d1926f25120f2c2898127065a04042fe869b25e501969448513024e42b4080405f852a047c77f882f070e1dc4036802680b710742ff84370c4a1f242de85d3023a0404289805b0f8a3a1a02dc37f26120a5202ac10b1bc101062e08064805f) (ReplayFast.packedGroup 6 0x1c2c3b48f7300720bb400e800680770bd402d89191a12000c0048211189603740f9821316ea09141078047190602340548a730e7205fc385876915063dcc01c82ed000e00ac050801d803a00ce256834f073e0ab41588265094a32fc0ac8d22803b073c0e08d290a86344a004c00303b200ec5ba80450046016c01d801d1a26070402782f51a12002462580dd00722dd448c80031906211c54180330df62b9c53984ef23f20e3401f921d0a6e00f4694860506e60d9c69183af0d4a158201fc311125634742268d24807b03ec29b842d0c3618541e980a126d2101a019c0230076000c17682f105ea00f4690921d1a5200cc1b18d22806700f469081d9002e00cc7dd83be807b2dd41b083591a52347402586ac80672dd40ec80fb243a093c0198d290c2a0a041ae8d1c8067211c5ba81d9049e00cc69087f5080d007617a803b1a12002462580dd16ea016c48c800305da0bc40c490e704c200740bd87390e7629cc3b482ad039e34a490e804b015a150c6908d1d08960e448fc8c82803b000c72782f103a21654873826105ea0bb47de82a3007634240048c4b01ba00e402d8919007a073c1568ec90ed613bc00e8d1f007e3dcc42382af1462348a01fc0ed123e0f9c107403d9c9e34a402985630dfd00ee001805b05ea00ec01e8061039e00fc0e88e4f054610440118053244e1bfc2b18d4e80a7439c341818914aa2a0c07780ad0083150c243403f80b600f40e081cf00c200ec004800305ea367462c921d1b3600fc1ef8ca10f56023439c8a73239e02ac1438d98807f016c01e81c1039e36745ea800303b203b412786190c26027a01ec00300a6392c130803b00120bd402d8919055a1d943b487290e7600fc01e87ab1cb6235c9138c4c807b0bd402d89190006014c7258261055a1db49d7802b05e20bb4591803b009a00240ec81710082093c06580af007a235c29e8cb10c3600e40888a3a80830bd406980ed01f6010476440538076013400482f500b6246400181d905da001c02980770886093c3ae80d301f6014402b81710a7a28ec024803900be05fc020c04108a232ca02fc9190e761cf43f791f714aa14bc65540578f561cec3b481410559014e2e9803d8076013400482f500b62464176800700a200f446b8053055a3b243b4873b02f605c429e8049007202bc8bf8cb100820d8c90e8a5480a70bb4003826102b900f6126800300b6489c02982ad04c200f491f40538eca1ca401f8b8d00ad00ee00482f500b6246400181d9175600ec022c0ed049e01142e98056808b03b49d7803d8056032a01dc2f518a600e45d5800300b60bb417888d71932023401d8d71007a073c0e08d791aba0624873893d009635bc3878d6c807b0bd4629803911ae00ec6b88c99011a0134001805b05da001c0288cd1007a35e4022835f06b235cc2298d6c808b00e437d917f14e609848e786ad1ad900f617a8d7118a6235c01c805b05e2153c1b08e631e4e11446ba403b809a000c0ec805b05da001c17882f501f648741278d79039e014466880af1ae63c9c1b18e6280670d3c1af836106b202246918a551a3a056406840098006014c839803d1ee6002417a805b12320bb4003803319062dd406b803b1a4242b40e88d13038201147648a9d04c234741948852808b0bd418880af197e480c1328a4920d900ce001800900b600f4901805305ea2a0c02f803b14e21044019847d015e3312019ca710822351c029860505ea00cc1308d49102e214c1c680448077487401d405f966602f45c6403394e242b420881d11a72205c019403d81e61ed49d7400985ea016c48c80031a12014c839803d1932480c6998a83020622ec398876d0012392c7278261230a3572004c05b11761cbc00182f105ea00248b78f270a5e48746b684a91ae100f617a800300b60bb400382f100a641cc0578cd10fba03fc47a8009839e07046bc8d5d0ac60742001c00305da001c5ad815c8007016c17680070006002401e805f04c6226c01b405f978a017c07280dd00d5017e9138064807b002402d8003028e07cc176800705ea018c44d803d1a1a327402f817101ae106c0bd870900e5018e004805b000607cc038403d84c600da004c2a100b6000c0a381f305da001c536800900c62afc66c400980b629b40018245048207cc1768007029a02241a78009178a494c14e821b08b6363a004c147007a098c15687670e7e0654800800922fe035c06e8ca101263162001c1f300b60bb400382f105ea2eac6ac8263038e000c14e82a1054a3574036833b200235cc39f814b081d000e02d82f51a1204f46ac81c705da001c13181f3055a1d943b387290e7e06540098003025901ce64e906518ad01c6176800705ea051c0388263038e0ab43b287670e521cfc0ca801320da012445d8cbe80e3343464e8a8919b1018e13182ad0ece1c7c39f806280db35646ae8cd10f760894800406b98ae03d46c540659a1a104469b4063832a4004009915719b5017e6ac8d0d193a02f469b405b80460bc402d8c6105ea35a48398ca702de34fc17882f500c6016c59f8c6080b70bc417a8d690072037402d802300c636f403482f505e235a4031805f054201946ca4069890600c2032c04f09de1ac46dc8dbd08f636cc1aa84e909ce0f042358131075636fc262853b23d1016e17882f500b6008c031cd191ad2))) (q (q (ReplayFast.packedGroup 6 0xe0400588ab09a213cc1e68ed50121005e0038021144600f4006c00f000200340138017006a01040158037007e115c01c4021804200f64bd8a05010600ba010c0372176008401b853914364e7c012d36d1135001e0188021000e170401b802f004a010c5008257052a0bdc56f896d05ae00f2021c037004a00bc02e80068023138401440079f56044c0088699006e00bc34182570046059c1dc813b000d00f685d84d313f500a661980310a2e00da013c2e3006d008601380368013003400082e300520024010803f007a026a01bc023005e00dc1298043000a011433582db008e132c03e8a2c808f28040378a04808b010c002802f006e094c011813b026e044c3438a390529010e017803700460a541298075027608dc089401380263e42001d30d000500160028002808310bc001403f842a000a01ec2c3000500ee8fe8002807312640014035a5de000a019c20d000500ae41c8002805306840014021a212000a00ec87f000500669578002802f49540014015a456000a009c5630005003e2fe8002801b1764001400b80863ada001ca290236000c4e78ebb13fd000e0018a1502360a549c78fb68013000417f40078caa195c5c68276800700c478c80030b6a001c7078009003e0262004c46b06520e3400c83430a7230541a88c08800f0514004810f000d0026001846b1c1a3c34194838d001212d4546853918120d4458f8c14801338340cc80030cae1a7478c84391e1a0774194867f1e9a11948758ae127320dac0048121011206442744009a1d61a74798893d054d000e34e83290cfe145c0018009021245c2004ce0d0a2e3c340ee867f0d3a10e413b8f5104be09741b783290012119479590eb010a4e642c083410a82019a004c69d0a2e3c647068f0d03ba19fc21c82771ea2097c12e836f0652177425984b7151a022418f80b303de03a47228b2f02ce0292001c439065219fc593851d1e9900060118009123e000421f922700060a840ec805b05da001c17a800d00162eac5ea8b8d186630a40e08013246a2d4460f925309e2138403c400b85da000414e82a500160ee402c400b85ea000c0ec8001001210fc48f800d005648fc109809d0016143c2bb8078801b00a4076811724c1002600082ed05e20bd4004800d001e0a740828e4d05da001c0ae800102a6000c0ec81f905da001c12285b900d24e4c1f6802f006e0b6c08f400f80b60bd4007800105da001c004800d05e20c2c0668cd080270994961400f85da001c02d82f1001e0464066400f80120bd4000800d0026003c1858cea80270bd402d80010542002400681c10616336a007c00902de035c17a8f73001a003c6628cf10002043402d81470006076417682f11f76004c0bf84ef0b1e49240b584e9247e069c0f780a307b615f2009c73b0e7a1da48b382b12476339c34f8cf30d5a091c819400f80120bd4000830b001b2eac0b78ee88013016c00082a119420bb40038b3303822afc1858c768003000c0ec805b05da001c17a8919001207cc12282110426081c00e804d0002083c0068171002a011c00988d7150614f452a8039039e003c0c481d105360a8c0288049020e005c65683571cc61a9419d8cb0802f394405180e0801f073c01c804d12320f7c0288049001e32b400b8cb106c629fa00bc1590b71003e01c87c122da1c2c00740159666489c063401380020074006817105ea0024122820f0006084c108824703e6016c48c82ed000e011c46b8a830a7a00541ef81c100a201240098033196232b40e08039009a0d54239891d095a008200ac189054614b4020400d85ea00241228001041e007400182130422091c0f9805b1232076417680071756314c023803911ae2a0c64c808d01521c2c3bf87210e5a23ec668800d1af2004c6b98017025a00540198d6f06aa22d419c81c10a7207446ae403380660f943014033820e084c0b14017975611ac79d836b0a6a0f842674001803a000c0048211048e07cc17a805b1232076417680070066235c0008bab18a6326401c808d02ca02a41e0870b0e421cb447d812f19a211ac0068d7900263cec301924b061a133a009c37700a9003602681cf0fde2d546b880171ae50006026821103e6001c3d587370e721ca43a1871f11f600345888c3f18922a8c45d920d0002004c1e0803518b2062414d82a30076073c6378899127a09dc223890880772c447668ab509460cec634403588d607040d98ecd0a720cc41a7834b18c900ce001800904260844019803501ba1d3c588800a806b000c004821105ea00cc54782131756002c6b84033a44e00740018009042207cc02d82f50066314c6998103229e3c0c45d40338066104462640338f56003639c8a730e6e1ca4054800d117500760018009042207cc17a805b1232342462580dd003a05ec39c8a73015245440468cfd244e320a00ec2f51a12000c00482111896037401c8b75042609140f9805b12320bb4003820f008e3dcc641808d01521c2c53987690e7205fc00e81891a260704019401d85da001c02d82f5000600241098b75048a083c0238a830422312c0f98d0901ba320c04680a90e161c8401e803b123229cc39c817f09de007401a84cf071213a201ec0fd020e455c65f401d85ea016c48c8d09000600241088c4b01ba07cc1098b75048a083c0238c83011a02a4539873902fe) (ReplayFast.packedGroup 3 0x60058135005e001c0028037004600040018009023e05dc0ba8294800300dc018800b0052008c0138fbd022604d4000802f09d2181c08e8123063a00b2005c0310016003402e802e801b002c003800f00f223f45008037005e00444ec8fe30bee095c00d896d004e003485d89fd0d1227ea007c007000a002c2778001006e00bc50080291fc613a4419882f15361bd41628f8312da272444d90bb0066063c99189fa80172814017808b006e008451180070026286c2e38f6b006e144c005854f0049002e41386f7103a3af441287a30042288c0188699005e005c03c8007001e281400080151f9a00ec1fb89e7065a)) (q (ReplayFast.packedGroup 1 0xdc002802f0062059c09b81e9027604d401486870006047c270801f0c0e0b3c08e82d70032007428b8fbd216a2a8440d4003a592113c417863d1f89) (ReplayFast.packedGroup 0 0x230016044c0008133000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27712 : (runProg 6 (evenMask 217) (s27712,get4 s27712 0) p27712).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H3_R1_H1_R1_H2_R1.H1 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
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
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z218 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z219 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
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
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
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
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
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
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2574 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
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
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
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
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3907 := (m.poolC true [22] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3995 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4015 := (m.poolC true [13, 42] [2] 0 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 29] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6565 := (m.poolC false [29, 63] [48] 0 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6567 := (m.poolC false [29, 63] [60] 0 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h46 h47 h64 h78 h91 h95 h96 h106 h109 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u31 := (R u95 Z1553 95)
  have u93 := (R u96 (R u95 (R u91 Z1580 91) 95) 96)
  have u87 := (R u96 (R u95 (R u91 Z1584 91) 95) 96)
  have u79 := (R u96 (R u95 (R u91 Z1585 91) 95) 96)
  have u127 := (R u96 (R u95 (R u91 Z1586 91) 95) 96)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s27712 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3831,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1098,(R (R (R Z4880 u14 14) u78 78) u109 109),Z1098,Z1098⟩,⟨Z2040,(R (R Z6566 u64 64) u128 128),Z2040,Z2040⟩,(R u117 Z2844 117)⟩,⟨⟨(R u68 Z170 68),(R (R Z4039 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1336,(R Z5192 u127 127),Z1336,Z1336⟩,⟨Z2221,(R Z6914 u47 47),Z2221,Z2221⟩,(R u121 Z2981 121)⟩,⟨⟨(R u1 Z392 1),Z4502,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1659,Z5986,Z1659,Z1659⟩,⟨Z2487,Z7191,Z2487,Z2487⟩,Z3355⟩,⟨⟨(R u96 Z803 96),(R (R (R Z4772 u14 14) u78 78) u87 87),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u53 Z1885 53),Z6266,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2717,Z7502,Z2717,Z2717⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3875,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1126,(R (R Z4896 u14 14) u78 78),Z1126,Z1126⟩,⟨Z2068,(R Z6674 u46 46),Z2068,Z2068⟩,(R Z2907 u128 128)⟩,⟨⟨(R u65 Z218 65),(R Z4134 u93 93),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u95 (R u91 Z1384 91) 95),(R Z5336 u93 93),(R u95 (R u91 Z1384 91) 95),(R u95 (R u91 Z1384 91) 95)⟩,⟨Z2249,(R (R Z6970 u64 64) u128 128),Z2249,Z2249⟩,Z3066⟩,⟨⟨(R u106 Z470 106),Z4649,(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R u106 Z1746 106),Z6050,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2574,(R (R Z7282 u64 64) u128 128),Z2574,Z2574⟩,Z3415⟩,⟨⟨Z908,(R (R Z4792 u14 14) u78 78),Z908,Z908⟩,⟨Z1954,(R Z6334 u46 46),Z1954,Z1954⟩,⟨(R u117 Z2738 117),(R (R Z7651 u64 64) u128 128),(R u117 Z2738 117),(R u117 Z2738 117)⟩,Z3683⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z3977 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u96 Z1219 96),(R Z4995 u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨(R u121 Z2125 121),Z6733,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2930 121)⟩,⟨⟨Z291,(R Z4220 u87 87),Z291,Z291⟩,⟨(R u96 Z1433 96),(R (R Z5531 u93 93) u127 127),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u106 Z2282 106),Z7053,(R u106 Z2282 106),(R u106 Z2282 106)⟩,(R Z3104 u128 128)⟩,⟨⟨(R u4 Z557 4),(R Z4726 u127 127),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1805,Z6126,Z1805,Z1805⟩,⟨Z2645,(R (R Z7361 u64 64) u128 128),Z2645,Z2645⟩,Z3493⟩,⟨⟨(R u4 Z978 4),(R (R (R Z4824 u14 14) u78 78) u93 93),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1977,Z6394,Z1977,Z1977⟩,⟨(R u53 Z2755 53),(R (R Z7747 u64 64) u128 128),(R u53 Z2755 53),(R u53 Z2755 53)⟩,Z3735⟩⟩,⟨⟨⟨(R u4 Z153 4),(R (R Z4014 u14 14) u78 78),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1288,(R Z5080 u109 109),Z1288,Z1288⟩,⟨(R u106 Z2184 106),(R (R Z6838 u64 64) u128 128),(R u106 Z2184 106),(R u106 Z2184 106)⟩,Z2946⟩,⟨⟨(R u4 Z347 4),(R Z4310 u127 127),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1521 u14 14) u32 32),(R Z5817 u109 109),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2432,(R Z7125 u47 47),Z2432,Z2432⟩,(R Z3207 u128 128)⟩,⟨⟨Z615,(R (R (R Z4751 u14 14) u78 78) u87 87),Z615,Z615⟩,⟨(R u4 Z1837 4),Z6190,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2691,(R (R Z7433 u64 64) u128 128),Z2691,Z2691⟩,Z3568⟩,⟨⟨(R u68 Z1015 68),(R (R Z4855 u14 14) u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z2014,(R Z6478 u46 46),Z2014,Z2014⟩,⟨(R u117 Z2787 117),(R (R Z7843 u46 46) u47 47),(R u117 Z2787 117),(R u117 Z2787 117)⟩,Z3783⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3840,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1105,(R (R Z4884 u14 14) u78 78),Z1105,Z1105⟩,⟨Z2046,(R (R Z6628 u64 64) u128 128),Z2046,Z2046⟩,Z2878⟩,⟨⟨(R u68 Z174 68),(R (R Z4043 u14 14) u78 78),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1340,(R (R Z5226 u87 87) u93 93),Z1340,Z1340⟩,⟨Z2225,Z6924,Z2225,Z2225⟩,(R u57 Z3001 57)⟩,⟨⟨(R u65 Z421 65),(R Z4510 u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u65 Z1689 65),(R Z6014 u46 46),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2495,(R (R Z7201 u64 64) u128 128),Z2495,Z2495⟩,Z3373⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4777 u14 14) u78 78) u87 87),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u117 Z1909 117),Z6286,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2723 53),(R Z7554 u47 47),(R u53 Z2723 53),(R u53 Z2723 53)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3879,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1135,(R (R (R Z4900 u14 14) u78 78) u127 127),Z1135,Z1135⟩,⟨Z2076,(R (R Z6688 u64 64) u128 128),Z2076,Z2076⟩,(R Z2911 u128 128)⟩,⟨⟨(R Z249 u14 14),(R Z4158 u109 109),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1394,Z5404,Z1394,Z1394⟩,⟨(R Z2264 u42 42),(R (R Z7000 u64 64) u128 128),(R Z2264 u42 42),(R Z2264 u42 42)⟩,(R Z3074 u64 64)⟩,⟨⟨(R Z514 u27 27),Z4681,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u106 Z1755 106),Z6078,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2585,(R (R Z7292 u64 64) u128 128),Z2585,Z2585⟩,Z3422⟩,⟨⟨Z915,(R (R Z4796 u14 14) u78 78),Z915,Z915⟩,⟨Z1963,(R (R Z6346 u64 64) u128 128),Z1963,Z1963⟩,⟨(R u117 Z2742 117),(R (R Z7681 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩,Z3691⟩⟩,⟨⟨⟨Z88,(R (R (R Z3984 u14 14) u78 78) u87 87),Z88,Z88⟩,⟨Z1224,(R Z5010 u79 79),Z1224,Z1224⟩,⟨(R u106 Z2167 106),(R (R Z6747 u64 64) u128 128),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u121 Z2934 121)⟩,⟨⟨Z304,(R Z4246 u87 87),Z304,Z304⟩,⟨(R u96 Z1439 96),(R (R Z5559 u93 93) u109 109),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2293,Z7071,Z2293,Z2293⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4735 u14 14) u78 78) u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z1815,Z6150,Z1815,Z1815⟩,⟨Z2660,(R (R Z7391 u64 64) u128 128),Z2660,Z2660⟩,Z3503⟩,⟨⟨(R u4 Z986 4),(R (R (R Z4841 u14 14) u78 78) u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1996,Z6406,Z1996,Z1996⟩,⟨(R u53 Z2759 53),(R (R (R Z7765 u46 46) u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩,Z3741⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4018 u14 14) u78 78) u109 109),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1305,Z5084,Z1305,Z1305⟩,⟨(R u106 Z2188 106),(R (R Z6877 u64 64) u128 128),(R u106 Z2188 106),(R u106 Z2188 106)⟩,(R u57 Z2951 57)⟩,⟨⟨(R u68 Z361 68),(R Z4400 u93 93),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R (R Z1551 u78 78) u93 93),(R Z5856 u127 127),(R (R Z1551 u78 78) u93 93),(R (R Z1551 u78 78) u93 93)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R Z7162 u64 64) u128 128),(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,(R (R Z3233 u31 31) u64 64)⟩,⟨⟨(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R Z4757 u14 14) u78 78),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z649 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u68 Z1853 68),Z6214,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2698,(R (R Z7443 u64 64) u128 128),Z2698,Z2698⟩,Z3583⟩,⟨⟨(R u53 Z1032 53),(R (R (R Z4868 u14 14) u78 78) u109 109),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2023,Z6494,Z2023,Z2023⟩,⟨(R u53 Z2807 53),(R (R (R Z7851 u46 46) u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩,Z3791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3858,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1114,(R (R (R Z4888 u14 14) u78 78) u127 127),Z1114,Z1114⟩,⟨Z2055,(R Z6644 u47 47),Z2055,Z2055⟩,Z2891⟩,⟨⟨(R u1 Z186 1),(R (R (R Z4047 u14 14) u78 78) u127 127),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u95 (R u91 Z1373 91) 95),(R Z5266 u87 87),(R u95 (R u91 Z1373 91) 95),(R u95 (R u91 Z1373 91) 95)⟩,⟨Z2233,Z6935,Z2233,Z2233⟩,(R u57 Z3013 57)⟩,⟨⟨(R u65 Z428 65),Z4546,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1706,(R (R Z6028 u64 64) u128 128),Z1706,Z1706⟩,⟨(R Z2506 u128 128),Z7220,(R Z2506 u128 128),(R Z2506 u128 128)⟩,Z3382⟩,⟨⟨Z877,(R (R (R Z4781 u14 14) u78 78) u87 87),Z877,Z877⟩,⟨Z1937,Z6298,Z1937,Z1937⟩,⟨(R u53 Z2727 53),(R (R (R Z7565 u47 47) u64 64) u128 128),(R u53 Z2727 53),(R u53 Z2727 53)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1182,(R Z4905 u79 79),Z1182,Z1182⟩,⟨Z2081,(R (R (R Z6706 u47 47) u64 64) u128 128),Z2081,Z2081⟩,(R u57 Z2918 57)⟩,⟨⟨Z264,Z4182,Z264,Z264⟩,⟨(R (R Z1419 u27 27) u32 32),Z5408,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u106 Z2269 106),(R (R Z7030 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,Z3092⟩,⟨⟨(R u91 Z529 91),Z4688,(R u91 Z529 91),(R u91 Z529 91)⟩,⟨Z1773,(R (R Z6098 u64 64) u128 128),Z1773,Z1773⟩,⟨Z2607,(R Z7304 u47 47),Z2607,Z2607⟩,Z3428⟩,⟨⟨Z940,(R (R (R Z4815 u14 14) u78 78) u93 93),Z940,Z940⟩,⟨Z1968,Z6358,Z1968,Z1968⟩,⟨(R u117 Z2747 117),(R (R Z7696 u64 64) u128 128),(R u117 Z2747 117),(R u117 Z2747 117)⟩,Z3719⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R (R Z3993 u14 14) u78 78) u93 93),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1235,(R Z5048 u79 79),Z1235,Z1235⟩,⟨(R u106 Z2175 106),Z6787,(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u121 Z2938 121)⟩,⟨⟨(R (R Z333 u79 79) u87 87),Z4270,(R (R Z333 u79 79) u87 87),(R (R Z333 u79 79) u87 87)⟩,⟨(R Z1471 u31 31),(R Z5575 u93 93),(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R (R Z2319 u46 46) u47 47),(R (R Z7081 u64 64) u128 128),(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R u68 Z580 68),(R (R (R (R Z4743 u14 14) u78 78) u79 79) u109 109),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u4 Z1822 4),(R (R Z6168 u64 64) u128 128),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2667,Z7400,Z2667,Z2667⟩,Z3531⟩,⟨⟨(R u68 Z999 68),(R (R Z4846 u14 14) u78 78),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R Z2003 u47 47),Z6442,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2763 53),(R (R (R Z7814 u46 46) u64 64) u128 128),(R u53 Z2763 53),(R u53 Z2763 53)⟩,Z3761⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R Z4025 u14 14) u78 78),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1319,(R Z5106 u93 93),Z1319,Z1319⟩,⟨Z2197,Z6884,Z2197,Z2197⟩,(R u121 Z2973 121)⟩,⟨⟨(R u68 Z371 68),(R (R Z4418 u93 93) u127 127),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u96 (R u95 Z1637 95) 96),(R Z5868 u127 127),(R u96 (R u95 Z1637 95) 96),(R u96 (R u95 Z1637 95) 96)⟩,⟨Z2472,(R (R (R Z7171 u47 47) u64 64) u128 128),Z2472,Z2472⟩,Z3319⟩,⟨⟨Z710,(R (R Z4762 u14 14) u78 78),Z710,Z710⟩,⟨(R u68 Z1860 68),Z6226,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2704,(R (R Z7478 u64 64) u128 128),Z2704,Z2704⟩,Z3591⟩,⟨⟨(R (R Z1070 u87 87) u93 93),(R (R Z4872 u14 14) u78 78),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨Z2027,Z6526,Z2027,Z2027⟩,(R u53 Z2817 53),Z3805⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3866,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1119,(R (R Z4892 u14 14) u78 78),Z1119,Z1119⟩,⟨Z2060,(R Z6662 u47 47),Z2060,Z2060⟩,Z2898⟩,⟨⟨(R u65 Z208 65),(R Z4114 u79 79),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u91 Z1377 91),(R Z5310 u87 87),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2241,(R (R Z6945 u64 64) u128 128),Z2241,Z2241⟩,(R u121 Z3039 121)⟩,⟨⟨Z440,Z4610,Z440,Z440⟩,⟨(R Z1736 u42 42),Z6038,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R (R Z7247 u64 64) u128 128),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z3388⟩,⟨⟨Z897,(R (R Z4787 u14 14) u78 78),Z897,Z897⟩,⟨(R Z1949 u46 46),Z6318,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2732 53),(R (R Z7611 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩,Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3907 u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1192,(R (R Z4938 u79 79) u93 93),Z1192,Z1192⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6716,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,(R u57 Z2926 57)⟩,⟨⟨Z277,(R (R Z4198 u87 87) u93 93),Z277,Z277⟩,⟨(R u91 Z1424 91),(R Z5416 u127 127),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2278,Z7037,Z2278,Z2278⟩,(R Z3100 u128 128)⟩,⟨⟨(R u4 Z548 4),Z4699,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1789,Z6110,Z1789,Z1789⟩,⟨Z2613,(R (R Z7331 u64 64) u128 128),Z2613,Z2613⟩,Z3470⟩,⟨⟨(R Z966 u87 87),(R (R (R Z4820 u14 14) u78 78) u93 93),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨Z1973,Z6378,Z1973,Z1973⟩,⟨(R u117 Z2751 117),(R (R Z7726 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z3727⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4001 u14 14) u78 78),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u121 Z1270 121),(R (R Z5072 u87 87) u127 127),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2180 106),(R (R Z6817 u64 64) u128 128),(R u106 Z2180 106),(R u106 Z2180 106)⟩,(R u121 Z2942 121)⟩,⟨⟨(R u4 Z340 4),Z4292,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1505,Z5661,Z1505,Z1505⟩,⟨(R u106 Z2386 106),(R (R Z7094 u64 64) u128 128),(R u106 Z2386 106),(R u106 Z2386 106)⟩,(R Z3183 u46 46)⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4747 u14 14) u78 78) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u4 Z1831 4),Z6176,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2675,(R (R Z7410 u64 64) u128 128),Z2675,Z2675⟩,Z3546⟩,⟨⟨(R u68 Z1008 68),(R (R (R Z4851 u14 14) u78 78) u109 109),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2010,Z6456,Z2010,Z2010⟩,⟨(R u117 Z2783 117),(R (R (R Z7831 u47 47) u64 64) u128 128),(R u117 Z2783 117),(R u117 Z2783 117)⟩,Z3776⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4030 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1328,Z5181,Z1328,Z1328⟩,⟨(R Z2215 u47 47),Z6905,(R Z2215 u47 47),(R Z2215 u47 47)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u68 Z378 68),Z4489,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1644 96),Z5970,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2481,Z7180,Z2481,Z2481⟩,Z3341⟩,⟨⟨Z767,(R (R Z4766 u14 14) u78 78),Z767,Z767⟩,⟨Z1865,Z6236,Z1865,Z1865⟩,⟨Z2713,(R (R Z7488 u64 64) u128 128),Z2713,Z2713⟩,Z3596⟩,⟨⟨Z1088,(R (R (R Z4876 u14 14) u78 78) u109 109),Z1088,Z1088⟩,⟨Z2032,Z6542,Z2032,Z2032⟩,(R u53 Z2821 53),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3833,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1100,(R (R (R Z4881 u14 14) u78 78) u109 109),Z1100,Z1100⟩,⟨Z2042,(R (R Z6567 u64 64) u128 128),Z2042,Z2042⟩,(R (R Z2857 u87 87) u127 127)⟩,⟨⟨(R u68 Z171 68),(R (R Z4040 u14 14) u78 78),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1337,(R (R Z5194 u87 87) u93 93),Z1337,Z1337⟩,⟨Z2222,(R (R Z6916 u64 64) u128 128),Z2222,Z2222⟩,(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R u1 Z398 1),Z4505,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u1 Z1663 1),Z5990,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2489,Z7194,Z2489,Z2489⟩,Z3357⟩,⟨⟨(R u96 Z804 96),(R (R (R Z4773 u14 14) u78 78) u87 87),(R u96 Z804 96),(R u96 Z804 96)⟩,⟨(R u117 Z1900 117),Z6270,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2718,(R (R Z7511 u64 64) u128 128),Z2718,Z2718⟩,Z3635⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3876,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1127,(R (R (R Z4897 u14 14) u78 78) u127 127),Z1127,Z1127⟩,⟨Z2070,(R Z6678 u47 47),Z2070,Z2070⟩,Z2908⟩,⟨⟨(R u65 Z219 65),Z4142,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u95 (R u91 Z1385 91) 95),(R (R Z5339 u93 93) u127 127),(R u95 (R u91 Z1385 91) 95),(R u95 (R u91 Z1385 91) 95)⟩,⟨Z2250,Z6976,Z2250,Z2250⟩,Z3068⟩,⟨⟨(R u106 Z476 106),Z4674,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨(R u106 Z1749 106),Z6054,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2576,(R (R Z7286 u64 64) u128 128),Z2576,Z2576⟩,Z3417⟩,⟨⟨Z911,(R (R Z4793 u14 14) u78 78),Z911,Z911⟩,⟨Z1959,(R Z6338 u47 47),Z1959,Z1959⟩,⟨(R u117 Z2739 117),(R (R Z7666 u64 64) u128 128),(R u117 Z2739 117),(R u117 Z2739 117)⟩,Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3978 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1221,(R Z5005 u79 79),Z1221,Z1221⟩,⟨(R u106 Z2163 106),Z6734,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R u121 Z2931 121)⟩,⟨⟨Z301,(R Z4230 u87 87),Z301,Z301⟩,⟨Z1435,(R Z5536 u93 93),Z1435,Z1435⟩,⟨(R u106 Z2284 106),(R Z7065 u47 47),(R u106 Z2284 106),(R u106 Z2284 106)⟩,Z3105⟩,⟨⟨(R u4 Z560 4),(R Z4730 u127 127),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1808,Z6130,Z1808,Z1808⟩,⟨Z2646,(R (R Z7376 u64 64) u128 128),Z2646,Z2646⟩,Z3498⟩,⟨⟨(R u4 Z980 4),(R (R (R (R Z4825 u14 14) u78 78) u93 93) u127 127),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1978,(R (R Z6398 u64 64) u128 128),Z1978,Z1978⟩,⟨(R u53 Z2756 53),(R (R Z7753 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩,Z3737⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R Z4015 u14 14) u78 78),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1299,Z5081,Z1299,Z1299⟩,⟨(R u106 Z2185 106),(R (R Z6847 u64 64) u128 128),(R u106 Z2185 106),(R u106 Z2185 106)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u4 Z351 4),(R Z4374 u93 93),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u96 Z1537 96),(R Z5826 u109 109),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2448 u109 109) u127 127),(R (R Z7127 u64 64) u128 128),(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,(R Z3208 u128 128)⟩,⟨⟨(R (R (R Z646 u78 78) u79 79) u93 93),(R (R Z4752 u14 14) u78 78),(R (R (R Z646 u78 78) u79 79) u93 93),(R (R (R Z646 u78 78) u79 79) u93 93)⟩,⟨(R u4 Z1838 4),Z6194,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2693,Z7434,Z2693,Z2693⟩,Z3570⟩,⟨⟨(R u68 Z1016 68),(R (R Z4856 u14 14) u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2018,Z6486,Z2018,Z2018⟩,⟨(R u117 Z2788 117),(R (R (R Z7847 u47 47) u64 64) u128 128),(R u117 Z2788 117),(R u117 Z2788 117)⟩,Z3786⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3843,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1108,(R (R Z4885 u14 14) u78 78),Z1108,Z1108⟩,⟨Z2047,Z6630,Z2047,Z2047⟩,(R Z2880 u64 64)⟩,⟨⟨Z175,(R (R Z4044 u14 14) u78 78),Z175,Z175⟩,⟨(R u95 (R u91 Z1368 91) 95),(R (R (R Z5227 u87 87) u93 93) u109 109),(R u95 (R u91 Z1368 91) 95),(R u95 (R u91 Z1368 91) 95)⟩,⟨Z2226,Z6925,Z2226,Z2226⟩,(R u57 Z3002 57)⟩,⟨⟨(R u65 Z422 65),Z4520,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u65 Z1692 65),(R Z6018 u47 47),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2498,(R Z7212 u47 47),Z2498,Z2498⟩,Z3375⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4778 u14 14) u78 78) u87 87),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u117 Z1913 117),(R (R Z6290 u64 64) u128 128),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2724 53),(R (R Z7556 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3880,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1151 u31 31),(R (R Z4901 u14 14) u78 78),(R Z1151 u31 31),(R Z1151 u31 31)⟩,⟨Z2077,(R (R (R Z6698 u46 46) u64 64) u128 128),Z2077,Z2077⟩,(R u57 Z2914 57)⟩,⟨⟨(R Z250 u14 14),Z4166,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1409,Z5405,Z1409,Z1409⟩,⟨(R Z2266 u42 42),(R (R Z7015 u64 64) u128 128),(R Z2266 u42 42),(R Z2266 u42 42)⟩,(R Z3075 u64 64)⟩,⟨⟨Z515,Z4682,Z515,Z515⟩,⟨Z1761,Z6082,Z1761,Z1761⟩,⟨Z2599,Z7295,Z2599,Z2599⟩,Z3424⟩,⟨⟨Z916,(R (R Z4797 u14 14) u78 78),Z916,Z916⟩,⟨Z1964,(R (R Z6348 u64 64) u128 128),Z1964,Z1964⟩,⟨(R u117 Z2743 117),(R (R (R Z7684 u46 46) u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩,Z3692⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z3985 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u96 Z1226 96),(R Z5027 u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R u106 Z2171 106),(R (R Z6763 u64 64) u128 128),(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u121 Z2935 121)⟩,⟨⟨(R (R Z328 u79 79) u87 87),(R (R Z4250 u87 87) u127 127),(R (R Z328 u79 79) u87 87),(R (R Z328 u79 79) u87 87)⟩,⟨Z1453,(R (R Z5562 u93 93) u109 109),Z1453,Z1453⟩,⟨Z2313,Z7072,Z2313,Z2313⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨(R u4 Z566 4),(R (R (R (R Z4737 u14 14) u78 78) u79 79) u93 93),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1816,(R Z6158 u47 47),Z1816,Z1816⟩,⟨Z2661,(R (R (R Z7394 u46 46) u64 64) u128 128),Z2661,Z2661⟩,Z3505⟩,⟨⟨(R u4 Z987 4),(R (R Z4842 u14 14) u78 78),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R Z1998 u47 47),Z6422,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2760 53),(R (R (R Z7767 u47 47) u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩,Z3756⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z4019 u14 14) u78 78) u109 109),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1310,(R Z5087 u127 127),Z1310,Z1310⟩,⟨Z2189,(R (R (R Z6880 u46 46) u64 64) u128 128),Z2189,Z2189⟩,(R u57 Z2953 57)⟩,⟨⟨(R u68 Z365 68),(R Z4406 u93 93),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u96 (R u95 Z1633 95) 96),(R Z5861 u127 127),(R u96 (R u95 Z1633 95) 96),(R u96 (R u95 Z1633 95) 96)⟩,⟨(R (R Z2452 u79 79) u127 127),(R (R Z7166 u64 64) u128 128),(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,(R (R (R Z3234 u31 31) u47 47) u64 64)⟩,⟨⟨(R (R (R Z651 u79 79) u93 93) u109 109),(R (R Z4759 u14 14) u78 78),(R (R (R Z651 u79 79) u93 93) u109 109),(R (R (R Z651 u79 79) u93 93) u109 109)⟩,⟨(R u68 Z1854 68),(R Z6218 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2699,(R (R Z7452 u64 64) u128 128),Z2699,Z2699⟩,Z3585⟩,⟨⟨(R u53 Z1038 53),(R (R Z4869 u14 14) u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2024,Z6506,Z2024,Z2024⟩,⟨(R u53 Z2808 53),(R (R (R Z7852 u47 47) u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩,Z3799⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3859,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1115,(R (R Z4889 u14 14) u78 78),Z1115,Z1115⟩,⟨Z2056,Z6646,Z2056,Z2056⟩,Z2892⟩,⟨⟨(R u65 Z202 65),(R (R (R Z4048 u14 14) u78 78) u127 127),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u95 (R u91 Z1374 91) 95),(R Z5283 u87 87),(R u95 (R u91 Z1374 91) 95),(R u95 (R u91 Z1374 91) 95)⟩,⟨Z2236,Z6938,Z2236,Z2236⟩,(R u121 Z3027 121)⟩,⟨⟨(R u65 Z430 65),(R Z4590 u109 109),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1712,Z6030,Z1712,Z1712⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z7226 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,Z3384⟩,⟨⟨Z882,(R (R (R Z4782 u14 14) u78 78) u87 87),Z882,Z882⟩,⟨(R Z1945 u46 46),Z6302,(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u53 Z2728 53),(R (R Z7577 u64 64) u128 128),(R u53 Z2728 53),(R u53 Z2728 53)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3884,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1183,(R (R Z4907 u79 79) u93 93),Z1183,Z1183⟩,⟨Z2082,(R (R (R Z6708 u47 47) u64 64) u128 128),Z2082,Z2082⟩,(R u57 Z2920 57)⟩,⟨⟨Z270,(R Z4186 u127 127),Z270,Z270⟩,⟨(R Z1420 u32 32),Z5409,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u106 Z2270 106),(R (R (R Z7033 u46 46) u64 64) u128 128),(R u106 Z2270 106),(R u106 Z2270 106)⟩,Z3093⟩,⟨⟨(R u91 Z535 91),(R Z4690 u127 127),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨Z1782,(R (R Z6100 u64 64) u128 128),Z1782,Z1782⟩,⟨Z2608,(R (R Z7306 u64 64) u128 128),Z2608,Z2608⟩,Z3430⟩,⟨⟨(R Z941 u27 27),(R (R (R Z4817 u14 14) u78 78) u93 93),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1970,Z6362,Z1970,Z1970⟩,⟨(R u117 Z2748 117),(R (R Z7717 u64 64) u128 128),(R u117 Z2748 117),(R u117 Z2748 117)⟩,Z3722⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z3994 u14 14) u78 78) u93 93),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u57 Z1242 57),(R Z5049 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2177 106),(R (R Z6792 u64 64) u128 128),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u121 Z2939 121)⟩,⟨⟨Z334,Z4278,Z334,Z334⟩,⟨Z1472,(R (R Z5576 u93 93) u127 127),Z1472,Z1472⟩,⟨(R Z2320 u46 46),Z7087,(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R Z3180 u64 64)⟩,⟨⟨(R u68 Z581 68),(R (R (R Z4744 u14 14) u78 78) u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u4 Z1825 4),Z6170,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2668,Z7401,Z2668,Z2668⟩,Z3533⟩,⟨⟨(R u68 Z1002 68),(R (R Z4847 u14 14) u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z2005,(R (R Z6446 u64 64) u128 128),Z2005,Z2005⟩,⟨(R u117 Z2780 117),(R (R (R Z7816 u47 47) u64 64) u128 128),(R u117 Z2780 117),(R u117 Z2780 117)⟩,Z3762⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4026 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1320,(R Z5109 u93 93),Z1320,Z1320⟩,⟨Z2198,Z6885,Z2198,Z2198⟩,(R u121 Z2974 121)⟩,⟨⟨(R u68 Z372 68),Z4470,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u96 (R u95 Z1638 95) 96),(R Z5872 u127 127),(R u96 (R u95 Z1638 95) 96),(R u96 (R u95 Z1638 95) 96)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R Z7172 u64 64) u128 128),(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3327⟩,⟨⟨Z716,(R (R Z4763 u14 14) u78 78),Z716,Z716⟩,⟨(R u68 Z1862 68),(R (R Z6230 u64 64) u128 128),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2705,(R (R Z7482 u64 64) u128 128),Z2705,Z2705⟩,Z3593⟩,⟨⟨Z1076,(R (R Z4873 u14 14) u78 78),Z1076,Z1076⟩,⟨Z2028,(R (R Z6530 u64 64) u128 128),Z2028,Z2028⟩,(R u53 Z2818 53),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3868,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1123,(R (R (R Z4893 u14 14) u78 78) u127 127),Z1123,Z1123⟩,⟨Z2062,Z6666,Z2062,Z2062⟩,Z2901⟩,⟨⟨(R u65 Z212 65),(R Z4122 u87 87),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u95 (R u91 Z1378 91) 95),(R (R Z5312 u87 87) u127 127),(R u95 (R u91 Z1378 91) 95),(R u95 (R u91 Z1378 91) 95)⟩,⟨Z2242,Z6949,Z2242,Z2242⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R Z4622 u109 109),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R Z1738 u42 42),Z6040,(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R (R Z7256 u64 64) u128 128),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z3390⟩,⟨⟨Z899,(R (R Z4788 u14 14) u78 78),Z899,Z899⟩,⟨(R Z1950 u46 46),Z6322,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2735 53),(R (R Z7622 u64 64) u128 128),(R u53 Z2735 53),(R u53 Z2735 53)⟩,Z3677⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3950,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1195,(R Z4950 u79 79),Z1195,Z1195⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6719,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,(R u57 Z2927 57)⟩,⟨⟨(R Z279 u78 78),(R Z4206 u87 87),(R Z279 u78 78),(R Z279 u78 78)⟩,⟨(R u96 (R u91 Z1427 91) 96),(R Z5417 u127 127),(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R u106 Z2279 106),Z7038,(R u106 Z2279 106),(R u106 Z2279 106)⟩,(R Z3101 u128 128)⟩,⟨⟨(R u4 Z551 4),Z4702,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1790,Z6114,Z1790,Z1790⟩,⟨Z2623,(R (R Z7342 u64 64) u128 128),Z2623,Z2623⟩,Z3471⟩,⟨⟨Z970,(R (R (R Z4821 u14 14) u78 78) u93 93),Z970,Z970⟩,⟨Z1974,Z6382,Z1974,Z1974⟩,⟨(R u117 Z2752 117),(R (R Z7727 u46 46) u47 47),(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z3729⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4002 u14 14) u78 78),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u121 Z1271 121),Z5076,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u106 Z2181 106),Z6823,(R u106 Z2181 106),(R u106 Z2181 106)⟩,(R u121 Z2943 121)⟩,⟨⟨(R u4 Z341 4),Z4298,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1507,Z5696,Z1507,Z1507⟩,⟨Z2388,(R (R Z7106 u64 64) u128 128),Z2388,Z2388⟩,Z3204⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4748 u14 14) u78 78) u79 79),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u4 Z1833 4),Z6178,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2677,Z7412,Z2677,Z2677⟩,Z3550⟩,⟨⟨(R u68 Z1010 68),(R (R Z4852 u14 14) u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z2011,Z6466,Z2011,Z2011⟩,⟨(R u117 Z2784 117),(R (R Z7832 u64 64) u128 128),(R u117 Z2784 117),(R u117 Z2784 117)⟩,Z3778⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R Z4032 u14 14) u78 78),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1331,(R Z5182 u127 127),Z1331,Z1331⟩,⟨Z2216,Z6906,Z2216,Z2216⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R u68 Z379 68),Z4490,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1646 96),Z5974,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2482,Z7181,Z2482,Z2482⟩,Z3351⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R (R (R Z4767 u14 14) u78 78) u127 127),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨Z1871,Z6242,Z1871,Z1871⟩,⟨Z2714,Z7490,Z2714,Z2714⟩,Z3603⟩,⟨⟨Z1090,(R (R (R Z4877 u14 14) u78 78) u109 109),Z1090,Z1090⟩,⟨Z2033,Z6546,Z2033,Z2033⟩,(R u53 Z2822 53),Z3828⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3837,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1101,(R (R (R (R Z4882 u14 14) u78 78) u109 109) u127 127),Z1101,Z1101⟩,⟨Z2044,(R (R Z6568 u64 64) u128 128),Z2044,Z2044⟩,Z2859⟩,⟨⟨(R u68 Z172 68),(R (R Z4041 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1338,(R Z5204 u87 87),Z1338,Z1338⟩,⟨Z2223,Z6920,Z2223,Z2223⟩,Z2999⟩,⟨⟨(R u65 Z415 65),Z4506,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u1 Z1672 1),Z6006,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2491,Z7195,Z2491,Z2491⟩,Z3359⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R (R (R Z4775 u14 14) u78 78) u87 87),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨(R u117 Z1903 117),Z6274,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2721 53),(R (R Z7530 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩,Z3637⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3877,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1128,(R (R Z4898 u14 14) u78 78),Z1128,Z1128⟩,⟨Z2072,Z6682,Z2072,Z2072⟩,(R Z2909 u128 128)⟩,⟨⟨Z225,Z4146,Z225,Z225⟩,⟨(R u95 (R u91 Z1386 91) 95),(R Z5393 u109 109),(R u95 (R u91 Z1386 91) 95),(R u95 (R u91 Z1386 91) 95)⟩,⟨Z2259,(R (R Z6981 u64 64) u128 128),Z2259,Z2259⟩,Z3072⟩,⟨⟨(R u106 Z482 106),Z4676,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨Z1750,Z6062,Z1750,Z1750⟩,⟨Z2581,(R (R (R Z7289 u46 46) u64 64) u128 128),Z2581,Z2581⟩,Z3418⟩,⟨⟨Z913,(R (R Z4794 u14 14) u78 78),Z913,Z913⟩,⟨Z1961,(R Z6340 u47 47),Z1961,Z1961⟩,⟨(R u117 Z2740 117),(R (R Z7672 u64 64) u128 128),(R u117 Z2740 117),(R u117 Z2740 117)⟩,Z3686⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3980 u14 14) u78 78),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u96 Z1222 96),(R Z5007 u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R u106 Z2164 106),Z6740,(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R u121 Z2932 121)⟩,⟨⟨Z302,(R Z4238 u87 87),Z302,Z302⟩,⟨Z1436,(R Z5555 u93 93),Z1436,Z1436⟩,⟨Z2285,(R (R Z7067 u64 64) u128 128),Z2285,Z2285⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4733 u14 14) u78 78) u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1813,Z6142,Z1813,Z1813⟩,⟨Z2649,(R (R Z7382 u64 64) u128 128),Z2649,Z2649⟩,Z3500⟩,⟨⟨(R u4 Z982 4),(R (R Z4838 u14 14) u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1984,(R (R Z6400 u64 64) u128 128),Z1984,Z1984⟩,⟨(R u53 Z2757 53),(R (R Z7758 u64 64) u128 128),(R u53 Z2757 53),(R u53 Z2757 53)⟩,Z3738⟩⟩,⟨⟨⟨(R u4 Z155 4),(R (R Z4016 u14 14) u78 78),(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z1300,Z5082,Z1300,Z1300⟩,⟨(R u106 Z2186 106),(R (R Z6868 u64 64) u128 128),(R u106 Z2186 106),(R u106 Z2186 106)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u4 Z352 4),(R Z4386 u93 93),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u96 Z1539 96),Z5838,(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2449 u79 79) u109 109),(R (R Z7136 u64 64) u128 128),(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,Z3209⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z4754 u14 14) u78 78) u93 93),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u68 Z1848 68),Z6206,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2694,Z7439,Z2694,Z2694⟩,Z3581⟩,⟨⟨Z1023,(R (R Z4857 u14 14) u78 78),Z1023,Z1023⟩,⟨Z2020,(R (R Z6490 u64 64) u128 128),Z2020,Z2020⟩,⟨(R u117 Z2789 117),(R (R Z7848 u64 64) u128 128),(R u117 Z2789 117),(R u117 Z2789 117)⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3847,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1110,(R (R Z4886 u14 14) u78 78),Z1110,Z1110⟩,⟨Z2050,Z6634,Z2050,Z2050⟩,(R Z2881 u64 64)⟩,⟨⟨(R u1 Z176 1),(R (R (R Z4045 u14 14) u78 78) u127 127),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u91 Z1370 91),(R (R Z5229 u87 87) u93 93),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨Z2228,(R (R Z6931 u64 64) u128 128),Z2228,Z2228⟩,(R u57 Z3010 57)⟩,⟨⟨(R u65 Z424 65),Z4529,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u65 Z1698 65),Z6022,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2501 u128 128),(R (R Z7214 u64 64) u128 128),(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3376⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4779 u14 14) u78 78) u87 87),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1924,(R (R Z6292 u64 64) u128 128),Z1924,Z1924⟩,⟨(R u53 Z2725 53),(R (R Z7561 u46 46) u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3881,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1153 u31 31),(R (R (R Z4902 u14 14) u78 78) u127 127),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2078,(R (R (R Z6700 u46 46) u64 64) u128 128),Z2078,Z2078⟩,(R u57 Z2916 57)⟩,⟨⟨Z251,Z4170,Z251,Z251⟩,⟨(R (R Z1415 u27 27) u32 32),Z5406,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨Z2267,(R (R Z7021 u64 64) u128 128),Z2267,Z2267⟩,Z3086⟩,⟨⟨(R Z517 u27 27),Z4683,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨Z1765,(R Z6092 u47 47),Z1765,Z1765⟩,⟨Z2601,Z7296,Z2601,Z2601⟩,Z3425⟩,⟨⟨Z917,(R (R (R Z4798 u14 14) u78 78) u127 127),Z917,Z917⟩,⟨Z1965,Z6350,Z1965,Z1965⟩,⟨(R u117 Z2744 117),(R (R (R Z7686 u47 47) u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩,Z3696⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z3986 u14 14) u78 78),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u96 Z1228 96),(R Z5042 u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u106 Z2173 106),(R (R Z6778 u64 64) u128 128),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u121 Z2936 121)⟩,⟨⟨(R Z329 u79 79),(R Z4258 u93 93),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R Z1469 u31 31),(R (R (R Z5565 u93 93) u109 109) u127 127),(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨(R (R Z2316 u46 46) u47 47),Z7077,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨(R u68 Z574 68),(R (R (R Z4739 u14 14) u78 78) u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1817,Z6162,Z1817,Z1817⟩,⟨Z2665,(R (R (R Z7396 u47 47) u64 64) u128 128),Z2665,Z2665⟩,Z3527⟩,⟨⟨(R u4 Z989 4),(R (R Z4843 u14 14) u78 78),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R Z1999 u47 47),Z6426,(R Z1999 u47 47),(R Z1999 u47 47)⟩,⟨(R u53 Z2761 53),(R (R Z7768 u64 64) u128 128),(R u53 Z2761 53),(R u53 Z2761 53)⟩,Z3758⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4020 u14 14) u78 78) u109 109),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1313,(R Z5103 u93 93),Z1313,Z1313⟩,⟨Z2191,(R (R (R Z6882 u47 47) u64 64) u128 128),Z2191,Z2191⟩,(R u57 Z2955 57)⟩,⟨⟨(R u68 Z366 68),(R Z4410 u93 93),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u96 (R u95 Z1634 95) 96),(R Z5862 u127 127),(R u96 (R u95 Z1634 95) 96),(R u96 (R u95 Z1634 95) 96)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R Z7167 u46 46) u47 47),(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,(R (R (R Z3235 u31 31) u47 47) u64 64)⟩,⟨⟨Z706,(R (R (R Z4760 u14 14) u78 78) u109 109),Z706,Z706⟩,⟨(R u68 Z1857 68),(R Z6222 u47 47),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2700,(R (R Z7467 u64 64) u128 128),Z2700,Z2700⟩,Z3586⟩,⟨⟨(R u117 Z1056 117),(R (R Z4870 u14 14) u78 78),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2025,Z6510,Z2025,Z2025⟩,(R u53 Z2809 53),Z3801⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3860,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1116,(R (R Z4890 u14 14) u78 78),Z1116,Z1116⟩,⟨Z2058,(R (R Z6652 u64 64) u128 128),Z2058,Z2058⟩,Z2895⟩,⟨⟨(R u65 Z206 65),(R Z4093 u79 79),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u91 Z1375 91),(R Z5305 u87 87),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2238,Z6940,Z2238,Z2238⟩,(R u121 Z3028 121)⟩,⟨⟨(R u65 Z431 65),Z4594,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1724,Z6034,Z1724,Z1724⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7235 u47 47),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3385⟩,⟨⟨Z885,(R (R (R (R Z4783 u14 14) u78 78) u87 87) u127 127),Z885,Z885⟩,⟨Z1947,Z6306,Z1947,Z1947⟩,⟨(R u53 Z2729 53),(R (R Z7587 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩,Z3671⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3885,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1186,(R Z4919 u79 79),Z1186,Z1186⟩,⟨Z2083,(R (R Z6709 u64 64) u128 128),Z2083,Z2083⟩,(R u57 Z2921 57)⟩,⟨⟨(R Z275 u78 78),(R Z4190 u87 87),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u96 (R u91 Z1421 91) 96),(R Z5411 u127 127),(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u106 Z2271 106),(R (R (R Z7035 u47 47) u64 64) u128 128),(R u106 Z2271 106),(R u106 Z2271 106)⟩,Z3098⟩,⟨⟨(R Z541 u79 79),(R Z4692 u127 127),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1787,Z6102,Z1787,Z1787⟩,⟨Z2610,(R Z7317 u47 47),Z2610,Z2610⟩,Z3462⟩,⟨⟨(R u91 Z952 91),(R (R (R (R Z4818 u14 14) u78 78) u93 93) u109 109),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1971,Z6364,Z1971,Z1971⟩,⟨(R u117 Z2749 117),(R Z7720 u47 47),(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z3725⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R Z3995 u14 14) u78 78) u93 93),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u57 Z1254 57),(R (R Z5059 u87 87) u93 93),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u106 Z2178 106),(R Z6803 u47 47),(R u106 Z2178 106),(R u106 Z2178 106)⟩,(R u121 Z2940 121)⟩,⟨⟨(R u4 Z335 4),(R Z4282 u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1473 u31 31),(R (R Z5585 u93 93) u127 127),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R Z2321 u47 47),(R Z7091 u46 46),(R Z2321 u47 47),(R Z2321 u47 47)⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R u68 Z583 68),(R (R (R Z4745 u14 14) u78 78) u79 79),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u4 Z1827 4),Z6172,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2671,Z7404,Z2671,Z2671⟩,Z3534⟩,⟨⟨(R u68 Z1004 68),(R (R (R Z4848 u14 14) u78 78) u127 127),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z2007,(R (R Z6448 u64 64) u128 128),Z2007,Z2007⟩,⟨(R u117 Z2781 117),(R (R Z7817 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩,Z3763⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4027 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1322,(R Z5111 u93 93),Z1322,Z1322⟩,⟨(R Z2210 u47 47),Z6886,(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u121 (R u106 Z2975 106) 121)⟩,⟨⟨(R u68 Z373 68),Z4478,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u96 (R u95 Z1640 95) 96),Z5954,(R u96 (R u95 Z1640 95) 96),(R u96 (R u95 Z1640 95) 96)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7176,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3331⟩,⟨⟨(R (R Z729 u31 31) u47 47),(R (R Z4764 u14 14) u78 78),(R (R Z729 u31 31) u47 47),(R (R Z729 u31 31) u47 47)⟩,⟨(R u68 Z1863 68),(R (R Z6232 u64 64) u128 128),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2709,(R (R (R Z7485 u46 46) u64 64) u128 128),Z2709,Z2709⟩,Z3594⟩,⟨⟨Z1079,(R (R Z4874 u14 14) u78 78),Z1079,Z1079⟩,⟨Z2029,(R (R Z6532 u64 64) u128 128),Z2029,Z2029⟩,(R u53 Z2819 53),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3873,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1124,(R (R Z4894 u14 14) u78 78),Z1124,Z1124⟩,⟨Z2064,(R (R Z6670 u64 64) u128 128),Z2064,Z2064⟩,Z2904⟩,⟨⟨(R u65 Z213 65),(R Z4124 u87 87),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u95 (R u91 Z1379 91) 95),(R Z5329 u93 93),(R u95 (R u91 Z1379 91) 95),(R u95 (R u91 Z1379 91) 95)⟩,⟨Z2247,(R (R Z6958 u64 64) u128 128),Z2247,Z2247⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z464 u42 42),(R Z4638 u109 109),(R Z464 u42 42),(R Z464 u42 42)⟩,⟨(R u106 Z1743 106),Z6042,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R (R Z7271 u64 64) u128 128),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z3412⟩,⟨⟨Z901,(R (R Z4790 u14 14) u78 78),Z901,Z901⟩,⟨Z1951,Z6326,Z1951,Z1951⟩,⟨(R u53 Z2736 53),(R (R Z7632 u64 64) u128 128),(R u53 Z2736 53),(R u53 Z2736 53)⟩,Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3954,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R Z1203 u32 32),(R (R Z4977 u79 79) u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z6725,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,(R u57 Z2928 57)⟩,⟨⟨(R Z280 u78 78),(R Z4210 u87 87),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨(R u96 Z1431 96),(R Z5523 u93 93),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u106 Z2280 106),Z7042,(R u106 Z2280 106),(R u106 Z2280 106)⟩,Z3102⟩,⟨⟨(R u4 Z554 4),(R Z4706 u127 127),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1797,Z6118,Z1797,Z1797⟩,⟨Z2634,(R Z7350 u47 47),Z2634,Z2634⟩,Z3472⟩,⟨⟨(R u4 Z973 4),(R (R (R Z4822 u14 14) u78 78) u93 93),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1975,(R Z6386 u46 46),Z1975,Z1975⟩,⟨Z2753,(R (R (R Z7731 u47 47) u64 64) u128 128),Z2753,Z2753⟩,Z3732⟩⟩,⟨⟨⟨(R u4 Z146 4),(R (R Z4008 u14 14) u78 78),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5077,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u106 Z2182 106),(R (R Z6828 u64 64) u128 128),(R u106 Z2182 106),(R u106 Z2182 106)⟩,(R u121 Z2944 121)⟩,⟨⟨(R u4 Z345 4),Z4302,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1509,Z5700,Z1509,Z1509⟩,⟨(R u106 Z2391 106),(R (R Z7117 u64 64) u128 128),(R u106 Z2391 106),(R u106 Z2391 106)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4749 u14 14) u78 78) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u4 Z1834 4),Z6182,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2681,(R (R Z7422 u64 64) u128 128),Z2681,Z2681⟩,Z3563⟩,⟨⟨(R u68 Z1012 68),(R (R Z4853 u14 14) u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z2012,Z6470,Z2012,Z2012⟩,⟨(R u117 Z2785 117),(R (R (R Z7839 u46 46) u64 64) u128 128),(R u117 Z2785 117),(R u117 Z2785 117)⟩,Z3780⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4034 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1334,(R Z5186 u127 127),Z1334,Z1334⟩,⟨Z2219,Z6909,Z2219,Z2219⟩,(R u121 Z2979 121)⟩,⟨⟨Z387,Z4494,Z387,Z387⟩,⟨(R u96 Z1649 96),Z5978,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2484,(R (R Z7187 u64 64) u128 128),Z2484,Z2484⟩,Z3352⟩,⟨⟨(R Z780 u14 14),(R (R (R Z4768 u14 14) u78 78) u87 87),(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u53 Z1874 53),Z6250,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2715,Z7491,Z2715,Z2715⟩,Z3613⟩,⟨⟨Z1092,(R (R (R Z4878 u14 14) u78 78) u109 109),Z1092,Z1092⟩,⟨Z2036,Z6562,Z2036,Z2036⟩,(R u117 Z2833 117),Z3829⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3839,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1103,(R (R Z4883 u14 14) u78 78),Z1103,Z1103⟩,⟨Z2045,(R (R Z6626 u64 64) u128 128),Z2045,Z2045⟩,Z2866⟩,⟨⟨(R u68 Z173 68),(R (R Z4042 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1339,(R (R Z5223 u87 87) u93 93),Z1339,Z1339⟩,⟨Z2224,Z6921,Z2224,Z2224⟩,(R u57 Z3000 57)⟩,⟨⟨(R u65 Z418 65),Z4507,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u1 Z1674 1),Z6010,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2493,(R Z7199 u47 47),Z2493,Z2493⟩,Z3372⟩,⟨⟨(R u1 Z814 1),(R (R (R (R Z4776 u14 14) u78 78) u87 87) u109 109),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u117 Z1907 117),(R Z6284 u47 47),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2722 53),(R (R Z7545 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩,Z3641⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3878,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1132,(R (R Z4899 u14 14) u78 78),Z1132,Z1132⟩,⟨Z2073,(R (R Z6686 u64 64) u128 128),Z2073,Z2073⟩,(R Z2910 u128 128)⟩,⟨⟨Z228,Z4154,Z228,Z228⟩,⟨(R u91 Z1391 91),Z5403,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2261,(R (R Z6991 u64 64) u128 128),Z2261,Z2261⟩,(R Z3073 u64 64)⟩,⟨⟨(R Z487 u78 78),Z4678,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u106 Z1752 106),Z6074,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2582,(R (R (R Z7291 u47 47) u64 64) u128 128),Z2582,Z2582⟩,Z3420⟩,⟨⟨Z914,(R (R Z4795 u14 14) u78 78),Z914,Z914⟩,⟨Z1962,Z6342,Z1962,Z1962⟩,⟨(R u117 Z2741 117),(R (R Z7677 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩,Z3689⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R (R Z3982 u14 14) u78 78) u87 87),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u96 Z1223 96),(R Z5009 u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R u106 Z2166 106),(R Z6745 u47 47),(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u121 Z2933 121)⟩,⟨⟨Z303,(R Z4242 u87 87),Z303,Z303⟩,⟨(R u96 Z1438 96),(R (R Z5558 u93 93) u127 127),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2287,Z7068,Z2287,Z2287⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨(R u4 Z563 4),(R (R (R (R Z4734 u14 14) u78 78) u79 79) u87 87),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1814,Z6146,Z1814,Z1814⟩,⟨Z2658,(R (R Z7387 u64 64) u128 128),Z2658,Z2658⟩,Z3501⟩,⟨⟨(R u4 Z984 4),(R (R Z4840 u14 14) u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1990,Z6402,Z1990,Z1990⟩,⟨(R u53 Z2758 53),(R (R Z7762 u64 64) u128 128),(R u53 Z2758 53),(R u53 Z2758 53)⟩,Z3739⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4017 u14 14) u78 78) u109 109),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z1302,Z5083,Z1302,Z1302⟩,⟨(R u106 Z2187 106),(R (R Z6873 u64 64) u128 128),(R u106 Z2187 106),(R u106 Z2187 106)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u4 Z353 4),(R Z4398 u93 93),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u96 Z1541 96),Z5855,(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R Z7151 u64 64) u128 128),(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R Z4756 u14 14) u78 78),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109),(R (R (R (R Z648 u78 78) u79 79) u93 93) u109 109)⟩,⟨(R u68 Z1851 68),Z6210,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2697,(R Z7441 u47 47),Z2697,Z2697⟩,Z3582⟩,⟨⟨(R u53 Z1027 53),(R (R (R Z4858 u14 14) u78 78) u127 127),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2021,(R (R Z6492 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2806,(R (R (R (R Z7850 u46 46) u47 47) u64 64) u128 128),Z2806,Z2806⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3854,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1113,(R (R Z4887 u14 14) u78 78),Z1113,Z1113⟩,⟨Z2052,(R Z6642 u47 47),Z2052,Z2052⟩,(R Z2883 u64 64)⟩,⟨⟨(R u1 Z180 1),(R (R (R Z4046 u14 14) u78 78) u127 127),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u95 (R u91 Z1372 91) 95),(R (R Z5231 u87 87) u93 93),(R u95 (R u91 Z1372 91) 95),(R u95 (R u91 Z1372 91) 95)⟩,⟨Z2232,Z6934,Z2232,Z2232⟩,(R u57 Z3011 57)⟩,⟨⟨(R u65 Z427 65),Z4542,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u65 Z1700 65),(R (R Z6026 u64 64) u128 128),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R Z2505 u128 128),Z7216,(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3380⟩,⟨⟨Z864,(R (R (R Z4780 u14 14) u78 78) u87 87),Z864,Z864⟩,⟨Z1931,Z6294,Z1931,Z1931⟩,⟨(R u53 Z2726 53),(R (R (R Z7563 u46 46) u64 64) u128 128),(R u53 Z2726 53),(R u53 Z2726 53)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3882,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1155 u31 31),(R (R (R Z4903 u14 14) u78 78) u127 127),(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2080,(R (R (R Z6705 u47 47) u64 64) u128 128),Z2080,Z2080⟩,(R u57 Z2917 57)⟩,⟨⟨Z258,Z4178,Z258,Z258⟩,⟨(R Z1418 u27 27),(R Z5407 u127 127),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨(R Z2268 u42 42),(R (R Z7026 u64 64) u128 128),(R Z2268 u42 42),(R Z2268 u42 42)⟩,Z3087⟩,⟨⟨(R Z518 u27 27),Z4686,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1770,Z6094,Z1770,Z1770⟩,⟨Z2602,Z7299,Z2602,Z2602⟩,Z3427⟩,⟨⟨(R Z938 u27 27),(R (R (R Z4814 u14 14) u78 78) u93 93),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1966,Z6354,Z1966,Z1966⟩,⟨(R u117 Z2745 117),(R (R Z7687 u64 64) u128 128),(R u117 Z2745 117),(R u117 Z2745 117)⟩,Z3718⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z3988 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1231 u87 87),(R Z5044 u79 79),(R Z1231 u87 87),(R Z1231 u87 87)⟩,⟨(R u106 Z2174 106),Z6781,(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u121 Z2937 121)⟩,⟨⟨(R (R Z332 u79 79) u87 87),Z4266,(R (R Z332 u79 79) u87 87),(R (R Z332 u79 79) u87 87)⟩,⟨(R Z1470 u31 31),(R Z5573 u93 93),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R (R Z2318 u46 46) u47 47),(R Z7079 u47 47),(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,Z3158⟩,⟨⟨(R u68 Z577 68),(R (R (R Z4742 u14 14) u78 78) u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1818,(R (R Z6166 u64 64) u128 128),Z1818,Z1818⟩,⟨Z2666,(R (R Z7397 u64 64) u128 128),Z2666,Z2666⟩,Z3530⟩,⟨⟨(R u4 Z990 4),(R (R Z4845 u14 14) u78 78),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R Z2001 u47 47),Z6430,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2762 53),(R (R Z7807 u64 64) u128 128),(R u53 Z2762 53),(R u53 Z2762 53)⟩,Z3759⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R Z4023 u14 14) u78 78),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1317,(R Z5104 u93 93),Z1317,Z1317⟩,⟨Z2193,(R (R Z6883 u64 64) u128 128),Z2193,Z2193⟩,(R Z2972 u42 42)⟩,⟨⟨(R u68 Z367 68),(R Z4414 u93 93),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u96 (R u95 Z1635 95) 96),(R Z5867 u127 127),(R u96 (R u95 Z1635 95) 96),(R u96 (R u95 Z1635 95) 96)⟩,⟨Z2454,(R (R (R Z7169 u46 46) u64 64) u128 128),Z2454,Z2454⟩,(R (R Z3237 u31 31) u47 47)⟩,⟨⟨Z707,(R (R Z4761 u14 14) u78 78),Z707,Z707⟩,⟨(R u68 Z1859 68),(R Z6224 u47 47),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2703,(R (R Z7473 u64 64) u128 128),Z2703,Z2703⟩,Z3589⟩,⟨⟨(R u117 Z1059 117),(R (R Z4871 u14 14) u78 78),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z2026,Z6514,Z2026,Z2026⟩,(R u53 Z2810 53),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3861,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1118,(R (R Z4891 u14 14) u78 78),Z1118,Z1118⟩,⟨Z2059,Z6654,Z2059,Z2059⟩,Z2897⟩,⟨⟨(R u65 Z207 65),(R Z4095 u79 79),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u91 Z1376 91),(R Z5308 u87 87),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2239,(R Z6943 u47 47),Z2239,Z2239⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z436,Z4602,Z436,Z436⟩,⟨(R Z1734 u42 42),Z6036,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z7237 u64 64) u128 128),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3386⟩,⟨⟨Z895,(R (R (R Z4785 u14 14) u78 78) u93 93),Z895,Z895⟩,⟨(R Z1948 u46 46),Z6310,(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2731 53),(R (R Z7596 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩,Z3672⟩⟩,⟨⟨⟨Z35,Z3886,Z35,Z35⟩,⟨Z1189,(R (R Z4933 u79 79) u87 87),Z1189,Z1189⟩,⟨(R u57 Z2095 57),(R (R Z6710 u64 64) u128 128),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2922 57)⟩,⟨⟨(R Z276 u78 78),(R (R Z4197 u87 87) u93 93),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨(R u91 Z1422 91),Z5412,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u106 Z2272 106),(R (R Z7036 u64 64) u128 128),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R Z3099 u128 128)⟩,⟨⟨Z546,Z4697,Z546,Z546⟩,⟨Z1788,Z6106,Z1788,Z1788⟩,⟨Z2611,(R (R Z7319 u64 64) u128 128),Z2611,Z2611⟩,Z3469⟩,⟨⟨(R u91 Z958 91),(R (R (R Z4819 u14 14) u78 78) u93 93),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1972,Z6370,Z1972,Z1972⟩,⟨(R u117 Z2750 117),(R (R Z7722 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩,Z3726⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z3996 u14 14) u78 78) u93 93),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5067 u87 87),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2179 106),(R (R Z6805 u64 64) u128 128),(R u106 Z2179 106),(R u106 Z2179 106)⟩,(R u121 Z2941 121)⟩,⟨⟨(R u4 Z339 4),Z4290,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1500,(R (R Z5586 u93 93) u127 127),Z1500,Z1500⟩,⟨(R u106 Z2385 106),Z7093,(R u106 Z2385 106),(R u106 Z2385 106)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R u68 Z586 68),(R (R (R Z4746 u14 14) u78 78) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u4 Z1828 4),Z6174,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2673,(R Z7408 u47 47),Z2673,Z2673⟩,Z3540⟩,⟨⟨(R u68 Z1006 68),(R (R Z4850 u14 14) u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2008,Z6450,Z2008,Z2008⟩,⟨(R u117 Z2782 117),(R (R (R Z7829 u46 46) u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩,Z3775⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4028 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1326,(R (R Z5114 u93 93) u127 127),Z1326,Z1326⟩,⟨(R Z2212 u47 47),(R (R Z6900 u64 64) u128 128),(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u68 Z377 68),(R Z4482 u109 109),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u96 Z1643 96),Z5958,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7177,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3337⟩,⟨⟨Z758,(R (R Z4765 u14 14) u78 78),Z758,Z758⟩,⟨(R u68 Z1864 68),Z6234,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2710,(R (R (R Z7487 u47 47) u64 64) u128 128),Z2710,Z2710⟩,Z3595⟩,⟨⟨Z1087,(R (R (R Z4875 u14 14) u78 78) u127 127),Z1087,Z1087⟩,⟨Z2030,Z6538,Z2030,Z2030⟩,(R u53 Z2820 53),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3874,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1125,(R (R Z4895 u14 14) u78 78),Z1125,Z1125⟩,⟨Z2066,(R (R Z6672 u64 64) u128 128),Z2066,Z2066⟩,(R Z2906 u128 128)⟩,⟨⟨(R u65 Z214 65),Z4126,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u91 Z1381 91),(R Z5334 u93 93),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2248,Z6964,Z2248,Z2248⟩,Z3052⟩,⟨⟨(R (R Z466 u14 14) u42 42),(R Z4642 u109 109),(R (R Z466 u14 14) u42 42),(R (R Z466 u14 14) u42 42)⟩,⟨Z1744,Z6044,Z1744,Z1744⟩,⟨Z2560,(R (R Z7277 u64 64) u128 128),Z2560,Z2560⟩,Z3413⟩,⟨⟨Z905,(R (R (R Z4791 u14 14) u78 78) u109 109),Z905,Z905⟩,⟨Z1952,Z6330,Z1952,Z1952⟩,⟨(R u117 Z2737 117),(R (R Z7642 u64 64) u128 128),(R u117 Z2737 117),(R u117 Z2737 117)⟩,Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z3976 u14 14) u78 78) u79 79),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R Z1207 u32 32),(R Z4991 u79 79),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R u121 Z2123 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u57 Z2929 57)⟩,⟨⟨Z281,(R Z4218 u87 87),Z281,Z281⟩,⟨(R u96 Z1432 96),(R Z5526 u93 93),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u106 Z2281 106),(R (R Z7052 u64 64) u128 128),(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R Z3103 u128 128)⟩,⟨⟨(R u4 Z555 4),Z4722,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1802,Z6122,Z1802,Z1802⟩,⟨Z2635,(R (R Z7352 u64 64) u128 128),Z2635,Z2635⟩,Z3489⟩,⟨⟨(R u4 Z976 4),(R (R (R Z4823 u14 14) u78 78) u93 93),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1976,(R Z6390 u47 47),Z1976,Z1976⟩,⟨(R u53 Z2754 53),(R (R Z7732 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩,Z3733⟩⟩,⟨⟨⟨(R u4 Z152 4),(R (R Z4013 u14 14) u78 78),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z5079,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 Z2183 106),(R Z6836 u47 47),(R u106 Z2183 106),(R u106 Z2183 106)⟩,(R u121 Z2945 121)⟩,⟨⟨(R u4 Z346 4),Z4306,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1518,Z5741,Z1518,Z1518⟩,⟨(R (R Z2398 u78 78) u109 109),Z7123,(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u68 Z592 68),(R (R (R (R Z4750 u14 14) u78 78) u79 79) u127 127),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u4 Z1836 4),Z6186,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2684,Z7428,Z2684,Z2684⟩,Z3566⟩,⟨⟨(R u68 Z1013 68),(R (R Z4854 u14 14) u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2013,Z6474,Z2013,Z2013⟩,⟨(R u117 Z2786 117),(R (R (R Z7841 u47 47) u64 64) u128 128),(R u117 Z2786 117),(R u117 Z2786 117)⟩,Z3782⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4038 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1335,(R Z5191 u127 127),Z1335,Z1335⟩,⟨Z2220,Z6910,Z2220,Z2220⟩,(R u121 (R u106 Z2980 106) 121)⟩,⟨⟨(R u1 Z389 1),Z4498,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5982,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2485,Z7190,Z2485,Z2485⟩,Z3353⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R (R (R Z4770 u14 14) u78 78) u87 87) u93 93),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u53 Z1879 53),Z6254,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2716,(R (R Z7500 u64 64) u128 128),Z2716,Z2716⟩,Z3620⟩,⟨⟨Z1093,(R (R (R Z4879 u14 14) u78 78) u109 109),Z1093,Z1093⟩,⟨Z2038,(R (R Z6565 u64 64) u128 128),Z2038,Z2038⟩,(R u117 Z2835 117),Z3830⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27712 ok27712)
