import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1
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
private def s37741 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3211591) (lf 990888686185218086) (lf 155653)) (node (lf 1368103) (lf 112156226453532) (lf 1368103) (lf 1368103)) (node (lf 46734412161093) (lf 9372026955618059157562) (lf 46734412161093) (lf 46734412161093)) (node (lf 130857454854342) (lf 6493974567954688507918) (lf 130857454854342) (lf 130857454854342))) (node (node (lf 1006739467) (lf 3359091) (lf 990906280519008326) (lf 1006739467)) (node (lf 103915728511147) (lf 139649520484396) (lf 103915728511147) (lf 103915728511147)) (node (lf 59928551661581) (lf 139654083887216) (lf 59928551661581) (lf 59928551661581)) (node (lf 16980484269) (lf 6936696429023057936404) (lf 16980484269) (lf 16980484269))) (node (node (lf 1812111379) (lf 95666437783598) (lf 1812111379) (lf 1812111379)) (node (lf 3691421747) (lf 8412535051706494795828) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595529) (lf 1144039658134208602) (lf 132505178595529) (lf 132505178595529)) (node (lf 7986798679) (lf 7674566193072293806102) (lf 7986798679) (lf 7986798679))) (node (node (lf 12483518610) (lf 17046757502) (lf 12483518610) (lf 12483518610)) (node (lf 1531963) (lf 126456051843126) (lf 1531963) (lf 1531963)) (node (lf 9150593986187843141784) (lf 7969714092754625363980) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 3227925) (lf 990906277566218266) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1204363) (lf 3244369) (lf 7674692308155511570480) (lf 1204363)) (node (lf 2751782949) (lf 126450682986524) (lf 2751782949) (lf 2751782949)) (node (lf 98530627489893313900199942) (lf 123159127523406) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 132506789404873) (lf 990883187016384526) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 42333143965709) (lf 3441021) (lf 42333143965709) (lf 42333143965709)) (node (lf 8707709974640019669132) (lf 810743596075876398) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 130306155323533) (lf 9372026965513663807564) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175194287) (lf 990883187419037716) (lf 16175194287) (lf 16175194287))) (node (node (lf 83418980840614172431630340) (lf 1080962875541815348) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 103916265447589) (lf 138550545711156) (lf 103916265447589) (lf 103916265447589)) (node (lf 8855446076609772716176) (lf 120955809325070) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 136904835801273) (lf 7010609507207108591638) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214813719) (lf 117656670388310) (lf 2214813719) (lf 2214813719)) (node (lf 104466155389082) (lf 8486529194683838267446) (lf 104466155389082) (lf 104466155389082)) (node (lf 17114603727) (lf 7010609501709550452748) (lf 17114603727) (lf 17114603727)) (node (lf 3211553) (lf 990888685782564896) (lf 3211553) (lf 3211553)))) (node (node (node (lf 122887) (lf 3227993) (lf 8560136028093227171896) (lf 122887)) (node (lf 15637749925) (lf 1144039658134208540) (lf 15637749925) (lf 15637749925)) (node (lf 7047028807) (lf 14362034262) (lf 7047028807) (lf 7047028807)) (node (lf 909411) (lf 7969849201842958352398) (lf 909411) (lf 909411))) (node (node (lf 5301739535) (lf 100064618266652) (lf 5301739535) (lf 5301739535)) (node (lf 97318524477583) (lf 125356003328046) (lf 97318524477583) (lf 97318524477583)) (node (lf 12322920481182758518798) (lf 9298194954321929224270) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 132507191877809) (lf 8560136008302017871892) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963870386017198214) (lf 13690830855) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 34638307581975) (lf 1135006070466052148) (lf 34638307581975) (lf 34638307581975)) (node (lf 65426780905495) (lf 6051171644292049518604) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523849849) (lf 6493974574551758274586) (lf 8523849849) (lf 8523849849))) (node (node (lf 2214830097) (lf 1144008871808172060) (lf 2214830097) (lf 2214830097)) (node (lf 1135011022429913260) (lf 918836584202731578) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 15101272225) (lf 5682263785514463297550) (lf 15101272225) (lf 15101272225)) (node (lf 3440943) (lf 8560145022098342395936) (lf 3440943) (lf 3440943)))) (node (node (node (lf 1187975) (lf 3506533) (lf 990900782289698876) (lf 1187975)) (node (lf 11745452171) (lf 100067101294636) (lf 11745452171) (lf 11745452171)) (node (lf 15638143177) (lf 126458870415456) (lf 15638143177) (lf 15638143177)) (node (lf 8389533805) (lf 990874391325884436) (lf 8389533805) (lf 8389533805))) (node (node (lf 5435957261) (lf 783720902088310828) (lf 5435957261) (lf 5435957261)) (node (lf 62125695688749) (lf 1135002771931168814) (lf 62125695688749) (lf 62125695688749)) (node (lf 8781587041621250719886) (lf 1144037459110920276) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 811059) (lf 5903651740395191353366) (lf 811059) (lf 811059))) (node (node (lf 14563877015) (lf 15301910628) (lf 14563877015) (lf 14563877015)) (node (lf 66524279136297) (lf 9298239976024551850036) (lf 66524279136297) (lf 66524279136297)) (node (lf 66526426865689) (lf 8559955859918876213260) (lf 66526426865689) (lf 66526426865689)) (node (lf 3514795) (lf 8560081968405024210970) (lf 3514795) (lf 3514795))) (node (node (lf 11476983971) (lf 1116994970222805020) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309487) (lf 1135009369000935482) (lf 105015911309487) (lf 105015911309487)) (node (lf 15906709733) (lf 7674521152677973508110) (lf 15906709733) (lf 15906709733)) (node (lf 3277113) (lf 7231952429390097743908) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 548871) (lf 3342663) (lf 7231952430489609371686) (lf 548871)) (node (lf 88859811120682653817520134) (lf 1135019264605519900) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 97926681079912863791333380) (lf 117661435084876) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1908841) (lf 7231844330904412749838) (lf 1908841) (lf 1908841))) (node (node (lf 9597722763) (lf 3506547) (lf 1044956073788506192) (lf 9597722763)) (node (lf 103915728511141) (lf 1008900880974118956) (lf 103915728511141) (lf 103915728511141)) (node (lf 12249124496039062568972) (lf 927853679062138956) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 8523751535) (lf 990879888884105236) (lf 8523751535) (lf 8523751535))) (node (node (lf 10134659219) (lf 1026916381478387758) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 9297996781644673400884) (lf 1482805) (lf 1482805)) (node (lf 123709085556937) (lf 1144046255204073562) (lf 123709085556937) (lf 123709085556937)) (node (lf 8121147497) (lf 6936714444521079078934) (lf 8121147497) (lf 8121147497))) (node (node (lf 18143888236557) (lf 1080976069681348684) (lf 18143888236557) (lf 18143888236557)) (node (lf 94905178124558541550665754) (lf 139650191573046) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1558312547386998810) (lf 7010501415318493364236) (lf 1558312547386998810) (lf 1558312547386998810)) (node (lf 3162391) (lf 6493992592248802672672) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1597587) (lf 3391829) (lf 990896383437815856) (lf 1597587)) (node (lf 3288670245) (lf 1080981565829988380) (lf 3288670245) (lf 3288670245)) (node (lf 127008023060679) (lf 136353267253326) (lf 127008023060679) (lf 127008023060679)) (node (lf 136905372803273) (lf 7674638246268285353998) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 81000834017446539126980612) (lf 3359103) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 26941189316623) (lf 9150404811357684154414) (lf 26941189316623) (lf 26941189316623)) (node (lf 130306960629901) (lf 1117005965339295822) (lf 130306960629901) (lf 130306960629901)) (node (lf 17114718415) (lf 990888684977258516) (lf 17114718415) (lf 17114718415))) (node (node (lf 98966046916740) (lf 1144013270459334708) (lf 98966046916740) (lf 98966046916740)) (node (lf 12416622741) (lf 918833286070501428) (lf 12416622741) (lf 12416622741)) (node (lf 6107619411) (lf 972874283179769904) (lf 6107619411) (lf 6107619411)) (node (lf 1007707) (lf 990896381692985366) (lf 1007707) (lf 1007707))) (node (node (lf 4228128791) (lf 136348368306266) (lf 4228128791) (lf 4228128791)) (node (lf 68723570860085) (lf 112162668904506) (lf 68723570860085) (lf 68723570860085)) (node (lf 17047486670) (lf 7231979437793722482700) (lf 17047486670) (lf 17047486670)) (node (lf 3227941) (lf 7969822190140798730272) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1171591) (lf 3359067) (lf 990900782021263416) (lf 1171591)) (node (lf 1400875) (lf 1117024657037197340) (lf 1400875) (lf 1400875)) (node (lf 5973352521) (lf 131955757547606) (lf 5973352521) (lf 5973352521)) (node (lf 811051) (lf 7674728318260832927758) (lf 811051) (lf 811051))) (node (node (lf 783705509597364358) (lf 113258757996572) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 105015105904807) (lf 138550143057966) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858300559) (lf 117653784674388) (lf 114912858300559) (lf 114912858300559)) (node (lf 132506789224625) (lf 990896381558767636) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 2214797335) (lf 688133) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091751) (lf 9150548929844295155764) (lf 105015777091751) (lf 105015777091751)) (node (lf 14564384967) (lf 7969633027961332547596) (lf 14564384967) (lf 14564384967)) (node (lf 8523817057) (lf 7231844337501482516506) (lf 8523817057) (lf 8523817057))) (node (node (lf 10805772432) (lf 98961684070428) (lf 10805772432) (lf 10805772432)) (node (lf 138551150149804) (lf 9298077849736501100602) (lf 138551150149804) (lf 138551150149804)) (node (lf 123709890896033) (lf 7674512145478718750734) (lf 123709890896033) (lf 123709890896033)) (node (lf 3260721) (lf 990906277968871456) (lf 3260721) (lf 3260721)))) (node (node (node (lf 1187973) (lf 3457383) (lf 990910677894496316) (lf 1187973)) (node (lf 1417261) (lf 9297996777246626889772) (lf 1417261) (lf 1417261)) (node (lf 6107537483) (lf 139653010145376) (lf 6107537483) (lf 6107537483)) (node (lf 7315693645) (lf 6789095454835348815892) (lf 7315693645) (lf 7315693645))) (node (node (lf 9731956877) (lf 963864887317676076) (lf 9731956877) (lf 9731956877)) (node (lf 11216124826914660876304) (lf 1035923578652672046) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750412361) (lf 1144046255204073556) (lf 53331750412361) (lf 53331750412361)) (node (lf 2040037) (lf 7010456384819777716246) (lf 2040037) (lf 2040037))) (node (node (lf 12416458905) (lf 16107217008) (lf 12416458905) (lf 12416458905)) (node (lf 11511308765289750265880) (lf 102266795671606) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 103972048137830297584074776) (lf 6125012663782550487052) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 3211529) (lf 7010609509406131847194) (lf 3211529) (lf 3211529))) (node (node (lf 55528894308389) (lf 688156) (lf 55528894308389) (lf 55528894308389)) (node (lf 105015844192430) (lf 9150548933142830039098) (lf 105015844192430) (lf 105015844192430)) (node (lf 128108474179749) (lf 5903651735997144842254) (lf 128108474179749) (lf 128108474179749)) (node (lf 3440955) (lf 8560118002699601379364) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490125) (lf 990895283255083046) (lf 77978150488493595035746308)) (node (lf 127005875298467) (lf 113255738097692) (lf 127005875298467) (lf 127005875298467)) (node (lf 8412634141899923931268) (lf 126457528238156) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 66528037642341) (lf 990879888481452046) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403045515) (lf 3424633) (lf 10403045515) (lf 10403045515)) (node (lf 130304812916909) (lf 1080958476085837868) (lf 130304812916909) (lf 130304812916909)) (node (lf 121509793849541) (lf 1117004865827668044) (lf 121509793849541) (lf 121509793849541)) (node (lf 7449927759) (lf 7010501419716539875348) (lf 7449927759) (lf 7449927759))) (node (node (lf 1220629) (lf 12080021509) (lf 1220629) (lf 1220629)) (node (lf 33538930286613) (lf 12080283700) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178579089) (lf 9372081019704308629600) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121032793) (lf 6936768487716607623190) (lf 8121032793) (lf 8121032793))) (node (node (lf 33537051025421) (lf 1135020364855738446) (lf 33537051025421) (lf 33537051025421)) (node (lf 105016045559979) (lf 9150512902146787754038) (lf 105016045559979) (lf 105016045559979)) (node (lf 138553499295948) (lf 6936768482219049484300) (lf 138553499295948) (lf 138553499295948)) (node (lf 3326231) (lf 990882088712699936) (lf 3326231) (lf 3326231)))) (node (node (node (lf 106501) (lf 3359063) (lf 8560226095687728234544) (lf 106501)) (node (lf 7046832169) (lf 131948912263196) (lf 7046832169) (lf 7046832169)) (node (lf 8486430125394151096454) (lf 737364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8855486620552901755048) (lf 7010591488410552565774) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112711552868493) (lf 3473791) (lf 112711552868493) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 9150422825756193669166) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8707854109071898132620) (lf 9150548944137946316878) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1974385) (lf 7674674278363839266836) (lf 1974385) (lf 1974385))) (node (node (lf 84023517546404981246148614) (lf 100064618561590) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 9298077846437966217268) (lf 1499191) (lf 1499191)) (node (lf 48933972254741) (lf 972878681226281016) (lf 48933972254741) (lf 48933972254741)) (node (lf 1711436586065690684) (lf 7674737329858134196246) (lf 1711436586065690684) (lf 1711436586065690684))) (node (node (lf 4228079631) (lf 1117015861816655968) (lf 4228079631) (lf 4228079631)) (node (lf 33538661785629) (lf 12482986042) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510288977) (lf 990899679556829196) (lf 6510288977) (lf 6510288977)) (node (lf 3260711) (lf 7674692299359418548256) (lf 3260711) (lf 3260711)))) (node (node (node (lf 204817) (lf 3490139) (lf 1044956072177893432) (lf 204817)) (node (lf 3959775267) (lf 95669054717996) (lf 3959775267) (lf 3959775267)) (node (lf 14027399367) (lf 15033172058) (lf 14027399367) (lf 14027399367)) (node (lf 1941707) (lf 990906276760911886) (lf 1941707) (lf 1941707))) (node (node (lf 927837190347636870) (lf 8926216220) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 131404458745999) (lf 7896134300734210031662) (lf 131404458745999) (lf 131404458745999)) (node (lf 14027448463) (lf 1135024762163740756) (lf 14027448463) (lf 14027448463)) (node (lf 1085498367919390896) (lf 8560172037099036901396) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 3825410069) (lf 14362402902) (lf 3825410069) (lf 3825410069)) (node (lf 104465954168998) (lf 1035926877187555380) (lf 104465954168998) (lf 104465954168998)) (node (lf 118761685827734) (lf 6124985642184786214924) (lf 118761685827734) (lf 118761685827734)) (node (lf 8389533793) (lf 990879889286758426) (lf 8389533793) (lf 8389533793))) (node (node (lf 123156108083344) (lf 12214255644) (lf 123156108083344) (lf 123156108083344)) (node (lf 69823216705591) (lf 8855364999165921312826) (lf 69823216705591) (lf 69823216705591)) (node (lf 843875) (lf 5682272792713718054926) (lf 843875) (lf 843875)) (node (lf 3473717) (lf 6789149506826970382372) (lf 3473717) (lf 3473717)))) (node (node (node (lf 1253521) (lf 3359083) (lf 990910678028714046) (lf 1253521)) (node (lf 33538393350157) (lf 11543412780) (lf 33538393350157) (lf 33538393350157)) (node (lf 13758980291) (lf 138553766936676) (lf 13758980291) (lf 13758980291)) (node (lf 7315497005) (lf 7674539170375017906196) (lf 7315497005) (lf 7315497005))) (node (node (lf 10805715085) (lf 1116987274648551468) (lf 10805715085) (lf 10805715085)) (node (lf 132503030833321) (lf 9298239972726016966702) (lf 132503030833321) (lf 132503030833321)) (node (lf 62128917192781) (lf 1026938369496268886) (lf 62128917192781) (lf 62128917192781)) (node (lf 1876149) (lf 990876590483390486) (lf 1876149) (lf 1876149))) (node (node (lf 1269787) (lf 16644087928) (lf 1269787) (lf 1269787)) (node (lf 136901614297257) (lf 9371783759039157452854) (lf 136901614297257) (lf 136901614297257)) (node (lf 136903762043081) (lf 7969687071156861091852) (lf 136903762043081) (lf 136903762043081)) (node (lf 3326217) (lf 990895282449776666) (lf 3326217) (lf 3326217))) (node (node (lf 88255274414894044227608580) (lf 15301640220) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 139650796011694) (lf 1026922976333479994) (lf 139650796011694) (lf 139650796011694)) (node (lf 57731273252903) (lf 7010456380421731205134) (lf 57731273252903) (lf 57731273252903)) (node (lf 3350935) (lf 990895283120865316) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3490127) (lf 8560118009296671146032) (lf 1597573)) (node (lf 8486322021408760414342) (lf 1135020364117164060) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1630279) (lf 139651667968076) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205353373736) (lf 7674584203072756809742) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 13624369291) (lf 3219847) (lf 13624369291) (lf 13624369291)) (node (lf 6936768500368374268044) (lf 9372062976718496792620) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306155323589) (lf 1035940071327088716) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449731119) (lf 990882087907393556) (lf 7449731119) (lf 7449731119))) (node (node (lf 46731190542357) (lf 918833288956182580) (lf 46731190542357) (lf 46731190542357)) (node (lf 11363464596172608782356) (lf 125356405981236) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 8265082710607389065360) (lf 9372081021903331885156) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 13872496543862660726840) (lf 8560081966206000955414) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 33537050976269) (lf 136348368306260) (lf 33537050976269) (lf 33537050976269)) (node (lf 104466222637226) (lf 963870381855916086) (lf 104466222637226) (lf 104466222637226)) (node (lf 16913244364) (lf 8560081960708442816524) (lf 16913244364) (lf 16913244364)) (node (lf 3359007) (lf 6936768493214165762080) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1155205) (lf 3490135) (lf 7231970454783723536440) (lf 1155205)) (node (lf 12416524455) (lf 1035953265466703900) (lf 12416524455) (lf 12416524455)) (node (lf 1646665) (lf 16107044948) (lf 1646665) (lf 1646665)) (node (lf 909421) (lf 7010609502809062080526) (lf 909421) (lf 909421))) (node (node (lf 918828891447050372) (lf 3277185) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 97318524510375) (lf 11677630510) (lf 97318524510375) (lf 97318524510375)) (node (lf 44535523106831) (lf 1117005965339344974) (lf 44535523106831) (lf 44535523106831)) (node (lf 62129454063665) (lf 7010609506107596963860) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 118209782145171) (lf 12483338298) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638441930775) (lf 963869282075836468) (lf 34638441930775) (lf 34638441930775)) (node (lf 1531272257522401300) (lf 1044942873944719428) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 2089087) (lf 8560226081394077073430) (lf 2089087) (lf 2089087))) (node (node (lf 1288063580436086798) (lf 1144050653720461432) (lf 1288063580436086798) (lf 1288063580436086798)) (node (lf 103916399665325) (lf 131953878499386) (lf 103916399665325) (lf 103916399665325)) (node (lf 15101305049) (lf 8560226075896518934540) (lf 15101305049) (lf 15101305049)) (node (lf 3440941) (lf 7231979448788838760480) (lf 3440941) (lf 3440941)))) (node (node (node (lf 598041) (lf 3375461) (lf 8560145037491505184828) (lf 598041)) (node (lf 12550774955) (lf 810742496966901804) (lf 12550774955) (lf 12550774955)) (node (lf 14564270277) (lf 16643981402) (lf 14564270277) (lf 14564270277)) (node (lf 1663147) (lf 5903633724897170210836) (lf 1663147) (lf 1663147))) (node (node (lf 3288473615) (lf 131950321729564) (lf 3288473615) (lf 3288473615)) (node (lf 8781505959783715651726) (lf 963865983540953134) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 13893197967) (lf 138546787336276) (lf 13893197967) (lf 13893197967)) (node (lf 974947) (lf 8560226080294565445652) (lf 974947) (lf 974947))) (node (node (lf 5973155865) (lf 1106010) (lf 5973155865) (lf 5973155865)) (node (lf 104465886920854) (lf 8855464075059188760628) (lf 104465886920854) (lf 104465886920854)) (node (lf 48934106603545) (lf 7231790286609372577804) (lf 48934106603545) (lf 48934106603545)) (node (lf 3162371) (lf 6936768489915630878746) (lf 3162371) (lf 3162371))) (node (node (lf 3422855203) (lf 12482723868) (lf 3422855203) (lf 3422855203)) (node (lf 4228309039) (lf 102260621869114) (lf 4228309039) (lf 4228309039)) (node (lf 57731139018789) (lf 6936651389728249266190) (lf 57731139018789) (lf 57731139018789)) (node (lf 3473719) (lf 6936768495413189017636) (lf 3473719) (lf 3473719)))) (node (node (node (lf 1646745) (lf 3506539) (lf 990906280384790596) (lf 1646745)) (node (lf 90673421238059478307651596) (lf 125355869110316) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 927853687049044106) (lf 138553901154406) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175177901) (lf 6051252713483388846100) (lf 16175177901) (lf 16175177901))) (node (node (lf 14027071633) (lf 11678031918) (lf 14027071633) (lf 14027071633)) (node (lf 8855234388183685070992) (lf 9372080992216517935150) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 101553901350691461298454544) (lf 8855473100950141190230) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 8121147447) (lf 6936696430122569564182) (lf 8121147447) (lf 8121147447))) (node (node (lf 6107127819) (lf 16912523388) (lf 6107127819) (lf 6107127819)) (node (lf 1116994424628740248) (lf 117659958689846) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 1117015867454570696) (lf 6493974566855176880140) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 3326221) (lf 990896381961420826) (lf 3326221) (lf 3326221))) (node (node (lf 8412490009117514285188) (lf 16912449564) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13624713411) (lf 1144016568389943354) (lf 13624713411) (lf 13624713411)) (node (lf 131407277777095) (lf 7969687072256372719630) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227973) (lf 8560226089090658467876) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 286725) (lf 3227975) (lf 8560081975002093977638) (lf 286725)) (node (lf 56628540203047) (lf 1008918473160097820) (lf 56628540203047) (lf 56628540203047)) (node (lf 55530505183301) (lf 9372080998813587701818) (lf 55530505183301) (lf 55530505183301)) (node (lf 130857454854310) (lf 6789122473134578204686) (lf 130857454854310) (lf 130857454854310))) (node (node (lf 1812045835) (lf 3391859) (lf 990910678565584966) (lf 1812045835)) (node (lf 97318390292621) (lf 918828887621337132) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124497688531386436) (lf 138555109113976) (lf 12249124497688531386436) (lf 12249124497688531386436)) (node (lf 15906480301) (lf 7231844334202947633172) (lf 15906480301) (lf 15906480301))) (node (node (lf 3422724115) (lf 963865986695086126) (lf 3422724115) (lf 3422724115)) (node (lf 3959857203) (lf 8486322028001467220020) (lf 3959857203) (lf 3959857203)) (node (lf 132506252353743) (lf 1135033558256894042) (lf 132506252353743) (lf 132506252353743)) (node (lf 7986798647) (lf 7969714098252183502870) (lf 7986798647) (lf 7986798647))) (node (node (lf 12483518602) (lf 112159112200268) (lf 12483518602) (lf 12483518602)) (node (lf 34638710399019) (lf 131953610063926) (lf 34638710399019) (lf 34638710399019)) (node (lf 1117015867454455960) (lf 990879888347234316) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 3277077) (lf 8560226083593100328986) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1335435) (lf 3260753) (lf 7969840213335401267248) (lf 1335435)) (node (lf 3288670247) (lf 131948912214044) (lf 3288670247) (lf 3288670247)) (node (lf 98531217785703672605851654) (lf 125358150811726) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132506789404841) (lf 6789194530728616263694) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 42334217805837) (lf 3473789) (lf 42334217805837) (lf 42334217805837)) (node (lf 8707709976289488437388) (lf 810743596478529582) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629957) (lf 963883575726997582) (lf 130306960629957) (lf 130306960629957)) (node (lf 17114718439) (lf 6789194534027151147028) (lf 17114718439) (lf 17114718439))) (node (node (lf 810731505810817156) (lf 1116991672560844852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916265447573) (lf 139650057355316) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 846761398985261082) (lf 5839167571) (lf 5839167571)) (node (lf 136904768684216) (lf 7674692293861860409366) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 2214813711) (lf 1080981567239487574) (lf 2214813711) (lf 2214813711)) (node (lf 1548349) (lf 9298194941127789690934) (lf 1548349) (lf 1548349)) (node (lf 17114521807) (lf 7969840193544191967244) (lf 17114521807) (lf 17114521807)) (node (lf 3244321) (lf 8560081971703559094304) (lf 3244321) (lf 3244321)))) (node (node (node (lf 188423) (lf 3277145) (lf 7674701319752812838968) (lf 188423)) (node (lf 12416589993) (lf 1080990361923141660) (lf 12416589993) (lf 12416589993)) (node (lf 5436416069) (lf 123159664394326) (lf 5436416069) (lf 5436416069)) (node (lf 909387) (lf 990896381156114446) (lf 909387) (lf 909387))) (node (node (lf 5301985295) (lf 1089564) (lf 5301985295) (lf 5301985295)) (node (lf 105015240155279) (lf 126455514972206) (lf 105015240155279) (lf 105015240155279)) (node (lf 12322920480632667160590) (lf 9371981930616901648462) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 132507057856721) (lf 7231979442191768993812) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 963870385950048390) (lf 13691314252) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 93696104730989123407855638) (lf 1144013269855010868) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 12618104419557713788998) (lf 6493893502061884063756) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 8523849841) (lf 6789122479731647971354) (lf 8523849841) (lf 8523849841))) (node (node (lf 6509830173) (lf 11677319196) (lf 6509830173) (lf 6509830173)) (node (lf 138551150198964) (lf 918836584605384762) (lf 138551150198964) (lf 138551150198964)) (node (lf 15101206689) (lf 5903624714399380570126) (lf 15101206689) (lf 15101206689)) (node (lf 3457327) (lf 990899680899006496) (lf 3457327) (lf 3457327)))) (node (node (node (lf 1253511) (lf 3359079) (lf 7969930291925018607676) (lf 1253511)) (node (lf 12550758563) (lf 819749696221659180) (lf 12550758563) (lf 12550758563)) (node (lf 8560262142083443769540) (lf 131956428636256) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7584194637) (lf 5903651739295679725588) (lf 7584194637) (lf 7584194637))) (node (node (lf 3288604689) (lf 810742499852582956) (lf 3288604689) (lf 3288604689)) (node (lf 11215841098488869093392) (lf 963865983809404974) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1712209) (lf 1135032458745249876) (lf 1712209) (lf 1712209)) (node (lf 679987) (lf 6493947550754970746902) (lf 679987) (lf 679987))) (node (node (lf 10805780629) (lf 15436128358) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136281) (lf 9372026952319524274228) (lf 66524279136281) (lf 66524279136281)) (node (lf 66526963769417) (lf 5682272791614206427148) (lf 66526963769417) (lf 66526963769417)) (node (lf 3547567) (lf 6936804518712649908250) (lf 3547567) (lf 3547567))) (node (node (lf 93469629776035) (lf 1144016568389681180) (lf 93469629776035) (lf 93469629776035)) (node (lf 140200551866551) (lf 1144016568389894202) (lf 140200551866551) (lf 140200551866551)) (node (lf 130307766132933) (lf 7969669057857863204878) (lf 130307766132933) (lf 130307766132933)) (node (lf 3309881) (lf 7674674287159932289060) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 548875) (lf 3375437) (lf 990893084231794726) (lf 548875)) (node (lf 88859811120685952419553286) (lf 1144026463994478620) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 97926681115941660810297348) (lf 13690945612) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 62129454243941) (lf 7305631307199385174030) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10403029131) (lf 3539315) (lf 1044956074325377112) (lf 10403029131)) (node (lf 97318390243469) (lf 1080958476085788716) (lf 97318390243469) (lf 97318390243469)) (node (lf 12249124497688531337228) (lf 8486430127586663841868) (lf 12249124497688531337228) (lf 12249124497688531337228)) (node (lf 7584211023) (lf 8560009907512451268628) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403094675) (lf 1080959577006932014) (lf 10403094675) (lf 10403094675)) (node (lf 31339638579221) (lf 9371783757939645825076) (lf 31339638579221) (lf 31339638579221)) (node (lf 132505178579145) (lf 1144050653250650202) (lf 132505178579145) (lf 132505178579145)) (node (lf 8121147481) (lf 6936723451720333836310) (lf 8121147481) (lf 8121147481))) (node (node (lf 33537319477275) (lf 1117004866700378188) (lf 33537319477275) (lf 33537319477275)) (node (lf 94905178124558541550600218) (lf 9298077847537477845046) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 12765696388194831515674) (lf 7231862344203410636812) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3211543) (lf 6789140497428692369440) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1597603) (lf 3424597) (lf 8560145030894435418160) (lf 1597603)) (node (lf 3825541157) (lf 1117010363385823260) (lf 3825541157) (lf 3825541157)) (node (lf 127008023044291) (lf 138552290541646) (lf 127008023044291) (lf 127008023044291)) (node (lf 136905372803241) (lf 990888684574605326) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 81000834017453136398098436) (lf 3383707) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637904994319) (lf 102266258800686) (lf 34637904994319) (lf 34637904994319)) (node (lf 8707854109071898132676) (lf 1135020364117213262) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 17114718383) (lf 8560081965106489327636) (lf 17114718383) (lf 17114718383))) (node (node (lf 98966248267908) (lf 12214902838) (lf 98966248267908) (lf 98966248267908)) (node (lf 103915996881045) (lf 8265060178308352278580) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107586627) (lf 846777891659677752) (lf 6107586627) (lf 6107586627)) (node (lf 1007675) (lf 8560145016600784257046) (lf 1007675) (lf 1007675))) (node (node (lf 4228128783) (lf 136348502523994) (lf 4228128783) (lf 4228128783)) (node (lf 33539064438813) (lf 113262180548666) (lf 33539064438813) (lf 33539064438813)) (node (lf 139653010866382) (lf 7969849200743446724620) (lf 139653010866382) (lf 139653010866382)) (node (lf 3260709) (lf 990893083829141536) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1237127) (lf 3391835) (lf 990906279579484216) (lf 1237127)) (node (lf 3154485291) (lf 1144046255204073500) (lf 3154485291) (lf 3154485291)) (node (lf 7047094345) (lf 136353804124246) (lf 7047094345) (lf 7047094345)) (node (lf 614443) (lf 990899679691046926) (lf 614443) (lf 614443))) (node (node (lf 927820697673220230) (lf 8926167068) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 96218744414351) (lf 139649654702126) (lf 96218744414351) (lf 96218744414351)) (node (lf 14027448519) (lf 1035945568885194836) (lf 14027448519) (lf 14027448519)) (node (lf 1085498367919587536) (lf 8560145015501272629268) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3825410071) (lf 1089620) (lf 3825410071) (lf 3825410071)) (node (lf 105015777091735) (lf 9298122882434240004148) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384919) (lf 990869992742436876) (lf 14564384919) (lf 14564384919)) (node (lf 8523751521) (lf 7305631313796454940698) (lf 8523751521) (lf 8523751521))) (node (node (lf 123156108083344) (lf 1026919677798285340) (lf 123156108083344) (lf 123156108083344)) (node (lf 1564735) (lf 927843783457488954) (lf 1564735) (lf 1564735)) (node (lf 123709622460577) (lf 7969660050658608447502) (lf 123709622460577) (lf 123709622460577)) (node (lf 3309873) (lf 8560226086891635212320) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1253509) (lf 3506535) (lf 1044956072446328892) (lf 1253509)) (node (lf 24741897609229) (lf 9371783753541599313964) (lf 24741897609229) (lf 24741897609229)) (node (lf 6107553867) (lf 126459138850916) (lf 6107553867) (lf 6107553867)) (node (lf 7315693613) (lf 6936669407425293664276) (lf 7315693613) (lf 7315693613))) (node (node (lf 10805715087) (lf 94567060422700) (lf 10805715087) (lf 10805715087)) (node (lf 97318524526737) (lf 1080959575597465646) (lf 97318524526737) (lf 97318524526737)) (node (lf 62127843434569) (lf 1144050653250650196) (lf 62127843434569) (lf 62127843434569)) (node (lf 2039989) (lf 7231817313704694988822) (lf 2039989) (lf 2039989))) (node (node (lf 14563942553) (lf 16107044871) (lf 14563942553) (lf 14563942553)) (node (lf 11511308765289616048152) (lf 7600896327959819272246) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 103972048137830297449857048) (lf 6789095450437302304780) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 3227913) (lf 7305757414586021543962) (lf 3227913) (lf 3227913))) (node (node (lf 55528894341157) (lf 14362001436) (lf 55528894341157) (lf 55528894341157)) (node (lf 1144019321196298414) (lf 9298122885732774887482) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 15369543845) (lf 6493947546356924235790) (lf 15369543845) (lf 15369543845)) (node (lf 3473723) (lf 7010609514903689986084) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 1138821) (lf 3408207) (lf 990896382766727206) (lf 1138821)) (node (lf 127005875364007) (lf 1008919572671741980) (lf 127005875364007) (lf 127005875364007)) (node (lf 1026930679425286276) (lf 131955086458956) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 66527500738601) (lf 8560009904213916385294) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 11476787339) (lf 3449251) (lf 11476787339) (lf 11476787339)) (node (lf 130304007577741) (lf 9371954890327439704108) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1135019264605585484) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449927727) (lf 7231862348601457147924) (lf 7449927727) (lf 7449927727))) (node (node (lf 29139004465171) (lf 12080685108) (lf 29139004465171) (lf 29139004465171)) (node (lf 31339638464533) (lf 117659824472116) (lf 31339638464533) (lf 31339638464533)) (node (lf 132506252353737) (lf 9298194966416557129828) (lf 132506252353737) (lf 132506252353737)) (node (lf 8121032761) (lf 7010555464011580047382) (lf 8121032761) (lf 8121032761))) (node (node (lf 18143888187405) (lf 8926216276) (lf 18143888187405) (lf 18143888187405)) (node (lf 105016045559963) (lf 9298086854736732602422) (lf 105016045559963) (lf 105016045559963)) (node (lf 15034196172) (lf 7231916387398939181068) (lf 15034196172) (lf 15034196172)) (node (lf 3375389) (lf 6494001599448057430048) (lf 3375389) (lf 3375389)))) (node (node (node (lf 172037) (lf 3408215) (lf 990910677089189936) (lf 172037)) (node (lf 7046897705) (lf 136347495645212) (lf 7046897705) (lf 7046897705)) (node (lf 8486466154191170060422) (lf 15033172052) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9150634525732254580904) (lf 7674674275065304383502) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 774698310208405636) (lf 3506559) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122169870) (lf 9297996778346138517550) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707854107422429315212) (lf 1026933971449757774) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856913489) (lf 7969822183543728963604) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 100615582834835) (lf 1008906381149601846) (lf 100615582834835) (lf 100615582834835)) (node (lf 34638441930803) (lf 9371864822732938641460) (lf 34638441930803) (lf 34638441930803)) (node (lf 1531272257522516036) (lf 120958627897400) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16980353213) (lf 990900779739562006) (lf 16980353213) (lf 16980353213))) (node (node (lf 4228046863) (lf 1144037459715145824) (lf 4228046863) (lf 4228046863)) (node (lf 68723570810925) (lf 123157785346106) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332287299617) (lf 990900779068473356) (lf 53332287299617) (lf 53332287299617)) (node (lf 3309863) (lf 7969840204539308245024) (lf 3309863) (lf 3309863)))) (node (node (node (lf 335889) (lf 3539291) (lf 7231979464182001549372) (lf 335889)) (node (lf 3959775243) (lf 783720899202629676) (lf 3959775243) (lf 3959775243)) (node (lf 14564270279) (lf 15301640282) (lf 14564270279) (lf 14564270279)) (node (lf 1941675) (lf 990910674807488526) (lf 1941675) (lf 1941675))) (node (node (lf 1187857) (lf 6040027143) (lf 1187857) (lf 1187857)) (node (lf 7010555477762724118670) (lf 927837186790375470) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 131405666967695) (lf 1144031961552699476) (lf 131405666967695) (lf 131405666967695)) (node (lf 1085498367650955440) (lf 990900779605344276) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 5972893717) (lf 737285) (lf 5972893717) (lf 5972893717)) (node (lf 104465954168982) (lf 1080962874132348980) (lf 104465954168982) (lf 104465954168982)) (node (lf 1777753) (lf 6493920523659648335884) (lf 1777753) (lf 1777753)) (node (lf 8121098337) (lf 8560009910810986151962) (lf 8121098337) (lf 8121098337))) (node (node (lf 123156108083344) (lf 918834384642424860) (lf 123156108083344) (lf 123156108083344)) (node (lf 4228341807) (lf 9150512904345811009594) (lf 4228341807) (lf 4228341807)) (node (lf 811075) (lf 5903633721598635327502) (lf 811075) (lf 811075)) (node (lf 3506485) (lf 6936723459416915230756) (lf 3506485) (lf 3506485)))) (node (node (node (lf 1384593) (lf 3391851) (lf 7674737355146901635140) (lf 1384593)) (node (lf 33538124849165) (lf 117659287601196) (lf 33538124849165) (lf 33538124849165)) (node (lf 13758980235) (lf 139653278580836) (lf 13758980235) (lf 13758980235)) (node (lf 16175177957) (lf 7969687075554907602964) (lf 16175177957) (lf 16175177957))) (node (node (lf 11879456909) (lf 1144008872412823596) (lf 11879456909) (lf 11879456909)) (node (lf 132503030833297) (lf 9372026949020989390894) (lf 132503030833297) (lf 132503030833297)) (node (lf 62128917192721) (lf 1035945568885227606) (lf 62128917192721) (lf 62128917192721)) (node (lf 8523817079) (lf 6125039690877872898070) (lf 8523817079) (lf 8523817079))) (node (node (lf 3959660571) (lf 16643981319) (lf 3959660571) (lf 3959660571)) (node (lf 136901614297241) (lf 112162400469046) (lf 136901614297241) (lf 136901614297241)) (node (lf 136903762043033) (lf 990876589812301836) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195149) (lf 8560136011600552755226) (lf 3195149) (lf 3195149))) (node (node (lf 99517413531813) (lf 15435874332) (lf 99517413531813) (lf 99517413531813)) (node (lf 1144019321196298414) (lf 1080966172667232314) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 108203214782563847118798918) (lf 7231817309306648477710) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3547567) (lf 990896382632509476) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3539279) (lf 7010609521500759752752) (lf 1138823)) (node (lf 8486322024707362447494) (lf 1144027563506122780) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 47834058006599) (lf 13825114190) (lf 47834058006599) (lf 47834058006599)) (node (lf 132506789404901) (lf 8560027918612425900046) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 7453250302387237781643) (lf 3375485) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8707709976289488486564) (lf 9372080991117006307372) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 114912724033677) (lf 1117004865827717196) (lf 114912724033677) (lf 114912724033677)) (node (lf 16175194343) (lf 8560027921910960783380) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801187861) (lf 963869285229969460) (lf 46732801187861) (lf 46732801187861)) (node (lf 11363446580124630417428) (lf 126455917625396) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8855378520966094717072) (lf 9372081023002843512934) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 16712016089) (lf 6936804516513626652694) (lf 16712016089) (lf 16712016089))) (node (node (lf 10478020867438799962132) (lf 136348502523988) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 104466222637210) (lf 1035927976699183158) (lf 104466222637210) (lf 104466222637210)) (node (lf 138553499295948) (lf 6936804511016068513804) (lf 138553499295948) (lf 138553499295948)) (node (lf 3408159) (lf 7010555469509138186272) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1220741) (lf 3539287) (lf 7674692312553558081592) (lf 1220741)) (node (lf 15637749927) (lf 1080989262411497500) (lf 15637749927) (lf 15637749927)) (node (lf 4899528773) (lf 16643981396) (lf 4899528773) (lf 4899528773)) (node (lf 893027) (lf 7674692289463813898254) (lf 893027) (lf 893027))) (node (node (lf 918828891648401540) (lf 1089543) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 105015240155307) (lf 117659421818926) (lf 105015240155307) (lf 105015240155307)) (node (lf 61028331806735) (lf 1135020364117262414) (lf 61028331806735) (lf 61028331806735)) (node (lf 7583965233) (lf 7674692292762348781588) (lf 7583965233) (lf 7583965233))) (node (node (lf 819738705199775878) (lf 12483354682) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 65425170178103) (lf 98962086985780) (lf 65425170178103) (lf 65425170178103)) (node (lf 1761367) (lf 5460875833932270125068) (lf 1761367) (lf 1761367)) (node (lf 14093884496544902529086) (lf 990910675344359446) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1288063580033433614) (lf 1144050653854679160) (lf 1288063580033433614) (lf 1288063580033433614)) (node (lf 139100906021045) (lf 136351925076026) (lf 139100906021045) (lf 139100906021045)) (node (lf 15101305041) (lf 990910674673270796) (lf 15101305041) (lf 15101305041)) (node (lf 3457325) (lf 7674701306558673305632) (lf 3457325) (lf 3457325)))) (node (node (node (lf 598057) (lf 3391845) (lf 7674728343549600366652) (lf 598057)) (node (lf 11611234443) (lf 8855247897879028072492) (lf 11611234443) (lf 11611234443)) (node (lf 15638012101) (lf 16912449626) (lf 15638012101) (lf 15638012101)) (node (lf 130857723052202) (lf 6789077440436839301140) (lf 130857723052202) (lf 130857723052202))) (node (node (lf 5435957263) (lf 136348368306204) (lf 5435957263) (lf 5435957263)) (node (lf 8781505959783715618958) (lf 95663552102446) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 13893165199) (lf 139646433181780) (lf 13893165199) (lf 13893165199)) (node (lf 974931) (lf 990910675210141716) (lf 974931) (lf 974931))) (node (node (lf 10268893333) (lf 15033475168) (lf 10268893333) (lf 10268893333)) (node (lf 1515577) (lf 9298185932829023305780) (lf 1515577) (lf 1515577)) (node (lf 66526963769431) (lf 7674512144379207122956) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195139) (lf 7010555466210603302938) (lf 3195139) (lf 3195139))) (node (node (lf 3422871587) (lf 927843783054671900) (lf 3422871587) (lf 3422871587)) (node (lf 69823216672815) (lf 1008908577555513402) (lf 69823216672815) (lf 69823216672815)) (node (lf 13134568226422340206660) (lf 7010438366023221690382) (lf 13134568226422340206660) (lf 13134568226422340206660)) (node (lf 3522871) (lf 990888686051000356) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1646761) (lf 3539307) (lf 990910678431367236) (lf 1646761)) (node (lf 90673421238057828838834188) (lf 131952938975276) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 1679437) (lf 139653412798566) (lf 1679437) (lf 1679437)) (node (lf 15906676941) (lf 6125039689778361270292) (lf 15906676941) (lf 15906676941))) (node (node (lf 14027202705) (lf 11677319175) (lf 14027202705) (lf 14027202705)) (node (lf 1080961229026328720) (lf 100067638165556) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 101553901350691461164236816) (lf 9372081014206750490710) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 8523800679) (lf 7010483406417541988374) (lf 8523800679) (lf 8523800679))) (node (node (lf 6107389979) (lf 16912449543) (lf 6107389979) (lf 6107389979)) (node (lf 9150418326558640242840) (lf 12214550582) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 1008925627905540248) (lf 6789122472035066576908) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 3244303) (lf 990899680496353306) (lf 3244303) (lf 3244303))) (node (node (lf 8412526037914533249156) (lf 17046683676) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13624729795) (lf 8855446063959214129210) (lf 13624729795) (lf 13624729795)) (node (lf 131407277777063) (lf 990876589946519566) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260741) (lf 1044956070835716132) (lf 3260741) (lf 3260741)))))) (node (node (node (node (node (lf 548869) (lf 3260743) (lf 6936804525309719674918) (lf 548869)) (node (lf 88858040197222780681601030) (lf 1080976068271767580) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 55531042086981) (lf 113263388508236) (lf 55531042086981) (lf 55531042086981)) (node (lf 127558852591782) (lf 6936696425724523053070) (lf 127558852591782) (lf 127558852591782))) (node (node (lf 2885787659) (lf 3424627) (lf 1044956073117417542) (lf 2885787659)) (node (lf 95119232770189) (lf 9150512896649229615148) (lf 95119232770189) (lf 95119232770189)) (node (lf 12248998395249496195084) (lf 139654620758136) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1957999) (lf 7674566191972782178324) (lf 1957999) (lf 1957999))) (node (node (lf 1812127763) (lf 95666437832750) (lf 1812127763) (lf 1812127763)) (node (lf 3959873587) (lf 102266661453876) (lf 3959873587) (lf 3959873587)) (node (lf 123709085573265) (lf 1144040757645852762) (lf 123709085573265) (lf 123709085573265)) (node (lf 7986667575) (lf 990879889018322966) (lf 7986667575) (lf 7986667575))) (node (node (lf 102264984453258) (lf 112159246417996) (lf 102264984453258) (lf 102264984453258)) (node (lf 33539064487979) (lf 136351656640566) (lf 33539064487979) (lf 33539064487979)) (node (lf 1558312547387064394) (lf 6789140486433576091660) (lf 1558312547387064394) (lf 1558312547387064394)) (node (lf 3293461) (lf 990910675612794906) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1597579) (lf 3342673) (lf 990895283926171696) (lf 1597579)) (node (lf 3825541159) (lf 136347495596060) (lf 3825541159) (lf 3825541159)) (node (lf 98531217821732469624815622) (lf 126457662455886) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 136904835915945) (lf 6936768483318561112078) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 80999653353768227677749252) (lf 3506557) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1433647) (lf 8412526041208705155118) (lf 1433647) (lf 1433647)) (node (lf 121509793800333) (lf 113255738146894) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911055) (lf 6936768486617095995412) (lf 16040911055) (lf 16040911055))) (node (node (lf 83572884127876) (lf 1144013269854748677) (lf 83572884127876) (lf 83572884127876)) (node (lf 12685090997) (lf 7600977391653600460852) (lf 12685090997) (lf 12685090997)) (node (lf 6107603027) (lf 846773493613166640) (lf 6107603027) (lf 6107603027)) (node (lf 1024123) (lf 990895282181341206) (lf 1024123) (lf 1024123))) (node (node (lf 4228128795) (lf 1117010364258517078) (lf 4228128795) (lf 4228128795)) (node (lf 33539064504365) (lf 9372026953419035902006) (lf 33539064504365) (lf 33539064504365)) (node (lf 15034138830) (lf 990895281510252556) (lf 15034138830) (lf 15034138830)) (node (lf 3277089) (lf 6936804522011184791584) (lf 3277089) (lf 3277089)))) (node (node (node (lf 319495) (lf 3293529) (lf 990896383974686776) (lf 319495)) (node (lf 15637815465) (lf 1117019159478976540) (lf 15637815465) (lf 15637815465)) (node (lf 5973286981) (lf 125358687682646) (lf 5973286981) (lf 5973286981)) (node (lf 909355) (lf 8560145012202737745934) (lf 909355) (lf 909355))) (node (node (lf 81605370723237347941498886) (lf 1105948) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 131404458762415) (lf 131953073193006) (lf 131404458762415) (lf 131404458762415)) (node (lf 114912858300615) (lf 9372026966613175435342) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507057856689) (lf 7305766418486741418004) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1253401) (lf 13825515598) (lf 1253401) (lf 1253401)) (node (lf 93696104730989123407757334) (lf 963869282344288308) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 12618104419557713788950) (lf 6789041407241773760524) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523849825) (lf 6936696432321592819738) (lf 8523849825) (lf 8523849825))) (node (node (lf 6509830169) (lf 1116988373152940060) (lf 6509830169) (lf 6509830169)) (node (lf 138551150198956) (lf 8412634134196832010298) (lf 138551150198956) (lf 138551150198956)) (node (lf 123709890961617) (lf 6789068429939049660430) (lf 123709890961617) (lf 123709890961617)) (node (lf 3522863) (lf 990900780410650656) (lf 3522863) (lf 3522863)))) (node (node (node (lf 1384583) (lf 3408231) (lf 990906279847919676) (lf 1384583)) (node (lf 12550758539) (lf 9371765739143089799212) (lf 12550758539) (lf 12550758539)) (node (lf 1663051) (lf 136354475212896) (lf 1663051) (lf 1663051)) (node (lf 7584194605) (lf 6125012668180596998164) (lf 7584194605) (lf 7584194605))) (node (node (lf 5436088337) (lf 819749699241558060) (lf 5436088337) (lf 5436088337)) (node (lf 91882494582086001678942224) (lf 9150548926545760272430) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 53331750412365) (lf 1135033558256894036) (lf 53331750412365) (lf 53331750412365)) (node (lf 13651140118577370775602) (lf 6789095455934860443670) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 12416393365) (lf 15436144742) (lf 12416393365) (lf 12416393365)) (node (lf 11511025036863824265240) (lf 9372062981116543303732) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 103971162662587912732344344) (lf 990874390789013516) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 3383707) (lf 7010591495007622332442) (lf 3383707) (lf 3383707))) (node (node (lf 1351717) (lf 13690830876) (lf 1351717) (lf 1351717)) (node (lf 140200551866543) (lf 963872580879171642) (lf 140200551866543) (lf 140200551866543)) (node (lf 15638241477) (lf 990874390923231246) (lf 15638241477) (lf 15638241477)) (node (lf 3359035) (lf 7969822192339821985828) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 548883) (lf 3440973) (lf 8560118003799113007142) (lf 548883)) (node (lf 127005338443943) (lf 113255335444508) (lf 127005338443943) (lf 127005338443943)) (node (lf 97926681115943860034904068) (lf 123158993305676) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 66527500755045) (lf 7674566188674247294990) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 11476770955) (lf 3252619) (lf 11476770955) (lf 11476770955)) (node (lf 130304007577765) (lf 963864884297777196) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301387) (lf 9298086866831360507980) (lf 121510062301387) (lf 121510062301387)) (node (lf 7584210991) (lf 6493992585651732906004) (lf 7584210991) (lf 7584210991))) (node (node (lf 10403111059) (lf 1116988374025961518) (lf 10403111059) (lf 10403111059)) (node (lf 29140480991253) (lf 112162266251316) (lf 29140480991253) (lf 29140480991253)) (node (lf 132506252353741) (lf 1144052852273938522) (lf 132506252353741) (lf 132506252353741)) (node (lf 8121147449) (lf 7305658333195195957270) (lf 8121147449) (lf 8121147449))) (node (node (lf 15944730714125) (lf 1117004866834595916) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178115550791936065562) (lf 7896134305132256542774) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12765696388194831515674) (lf 990882087370522636) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 3277079) (lf 6936714450018637217824) (lf 3277079) (lf 3277079)))) (node (node (node (lf 7158066364012550996100) (lf 3473749) (lf 990899681972748336) (lf 7158066364012550996100)) (node (lf 7046766629) (lf 1135024762163740700) (lf 7046766629) (lf 7046766629)) (node (lf 127008023109831) (lf 139651802185806) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063176) (lf 8560081961807954444302) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 95117487743115) (lf 3408255) (lf 95117487743115) (lf 95117487743115)) (node (lf 34637770711055) (lf 837765194242801710) (lf 34637770711055) (lf 34637770711055)) (node (lf 8117504253868195217548) (lf 963883575995449422) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16040714415) (lf 6936804515414115024916) (lf 16040714415) (lf 16040714415))) (node (node (lf 1237015) (lf 12214919222) (lf 1237015) (lf 1237015)) (node (lf 12148056213) (lf 8412634130898297126964) (lf 12148056213) (lf 12148056213)) (node (lf 48933972369429) (lf 855785090914435128) (lf 48933972369429) (lf 48933972369429)) (node (lf 2072701) (lf 7305793441184017317910) (lf 2072701) (lf 2072701))) (node (node (lf 1812127759) (lf 138547525812314) (lf 1812127759) (lf 1812127759)) (node (lf 68723570860077) (lf 12482936890) (lf 68723570860077) (lf 68723570860077)) (node (lf 17047404750) (lf 990896381021896716) (lf 17047404750) (lf 17047404750)) (node (lf 3309861) (lf 7010609512704666730528) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1368199) (lf 3440987) (lf 8560226100085774745656) (lf 1368199)) (node (lf 3959791659) (lf 1144050653250650140) (lf 3959791659) (lf 3959791659)) (node (lf 7047159881) (lf 138552827412566) (lf 7047159881) (lf 7047159881)) (node (lf 109412288176133264657432618) (lf 990900779202691086) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 7600842263877932630150) (lf 9060384796) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 105015105904783) (lf 918829987132964910) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912858267791) (lf 1080981565829988436) (lf 114912858267791) (lf 114912858267791)) (node (lf 1085498367919587504) (lf 7969876226739257507860) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 5972893719) (lf 1106004) (lf 5972893719) (lf 5972893719)) (node (lf 101717107859607) (lf 9371909858729212428340) (lf 101717107859607) (lf 101717107859607)) (node (lf 119311441649815) (lf 5682263784414951669772) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389599345) (lf 7674566195271317061658) (lf 8389599345) (lf 8389599345))) (node (node (lf 15033704600) (lf 1080962874132037660) (lf 15033704600) (lf 15033704600)) (node (lf 34638576148527) (lf 7896134307331279798330) (lf 34638576148527) (lf 34638576148527)) (node (lf 1013430876934635680) (lf 990873291411587086) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3375413) (lf 990910676015448096) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1384581) (lf 3309929) (lf 990899682912272446) (lf 1384581)) (node (lf 33538393350181) (lf 112161729380396) (lf 33538393350181) (lf 33538393350181)) (node (lf 6107521091) (lf 131956697071716) (lf 6107521091) (lf 6107521091)) (node (lf 8389501005) (lf 7010456383720266088468) (lf 8389501005) (lf 8389501005))) (node (node (lf 11879456911) (lf 1035922481355735084) (lf 11879456911) (lf 11879456911)) (node (lf 132503030849709) (lf 1116988373153300526) (lf 132503030849709) (lf 132503030849709)) (node (lf 62128917192783) (lf 1144052852273938516) (lf 62128917192783) (lf 62128917192783)) (node (lf 2072805) (lf 7305604289999667413014) (lf 2072805) (lf 2072805))) (node (node (lf 14564139161) (lf 16107233392) (lf 14564139161) (lf 14564139161)) (node (lf 101717107974297) (lf 7896044233139708969014) (lf 101717107974297) (lf 101717107974297)) (node (lf 136904298930391) (lf 6936669403027247153164) (lf 136904298930391) (lf 136904298930391)) (node (lf 3260681) (lf 7674692296060883664922) (lf 3260681) (lf 3260681))) (node (node (lf 88253503491431971867082756) (lf 737308) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 139650796044470) (lf 9371909862027747311674) (lf 139650796044470) (lf 139650796044470)) (node (lf 1062977070777794724) (lf 6789095451536813932558) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3506491) (lf 7231970443788607258660) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 1204357) (lf 3440975) (lf 6936804530807277813808) (lf 1204357)) (node (lf 6715398561535624495238) (lf 1080977167783411740) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1026932878448541828) (lf 136353133035596) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 108807751456828358694338600) (lf 6125057700878335901710) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 13624270987) (lf 3473785) (lf 13624270987) (lf 13624270987)) (node (lf 103915460010125) (lf 9298239971626505338924) (lf 103915460010125) (lf 103915460010125)) (node (lf 121509793849485) (lf 1144026463994544204) (lf 121509793849485) (lf 121509793849485)) (node (lf 8523735119) (lf 7674584206371291693076) (lf 8523735119) (lf 8523735119))) (node (node (lf 46731190509587) (lf 12080021511) (lf 46731190509587) (lf 46731190509587)) (node (lf 33538661720085) (lf 12080332852) (lf 33538661720085) (lf 33538661720085)) (node (lf 132506252353681) (lf 9372026978707803340900) (lf 132506252353681) (lf 132506252353681)) (node (lf 8120901689) (lf 7674638250666331865110) (lf 8120901689) (lf 8120901689))) (node (node (lf 33537319477269) (lf 9060434004) (lf 33537319477269) (lf 33537319477269)) (node (lf 103916399583387) (lf 9371873831031705026614) (lf 103916399583387) (lf 103916399583387)) (node (lf 16913268957) (lf 7674638245168773726220) (lf 16913268957) (lf 16913268957)) (node (lf 3490077) (lf 990883188224344096) (lf 3490077) (lf 3490077)))) (node (node (node (lf 303109) (lf 3424599) (lf 1044956071641022512) (lf 303109)) (node (lf 11342766245) (lf 139646433181724) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489772093574) (lf 15301640276) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 9150666052579047833768) (lf 7969822180245194080270) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 918813498284261508) (lf 3539327) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943850287122137102) (lf 112161863598126) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898083468) (lf 1035941170838716494) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584161873) (lf 990893083023835156) (lf 7584161873) (lf 7584161873))) (node (node (lf 118207768879251) (lf 1116992772206690358) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772796951) (lf 927840485325258804) (lf 31339772796951) (lf 31339772796951)) (node (lf 1531272257522515988) (lf 120958628094008) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 139104127525053) (lf 7969930271034297679894) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1288063580436119574) (lf 1135033558995271782) (lf 1288063580436119574) (lf 1288063580436119574)) (node (lf 68723570810909) (lf 125356808634426) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510288929) (lf 7969930265536739541004) (lf 6510288929) (lf 6510288929)) (node (lf 3326247) (lf 990895282852429856) (lf 3326247) (lf 3326247)))) (node (node (node (lf 598033) (lf 3318163) (lf 7969849227131725791292) (lf 598033)) (node (lf 11745468587) (lf 6862999537914772619308) (lf 11745468587) (lf 11745468587)) (node (lf 15638012103) (lf 15435874394) (lf 15638012103) (lf 15638012103)) (node (lf 1958091) (lf 1044956069359321102) (lf 1958091) (lf 1958091))) (node (node (lf 1140973581) (lf 9060433948) (lf 1140973581) (lf 1140973581)) (node (lf 8781505959783715651750) (lf 8265069182209072152622) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 126450683035732) (lf 13893198023) (lf 13893198023)) (node (lf 1085497268139327664) (lf 7969930269934786052116) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 3825475609) (lf 1089626) (lf 3825475609) (lf 3825475609)) (node (lf 101167352037526) (lf 9371954894725486215220) (lf 101167352037526) (lf 101167352037526)) (node (lf 53332287348821) (lf 6789068428839538032652) (lf 53332287348821) (lf 53332287348821)) (node (lf 14167666970339759226976) (lf 990882088310046746) (lf 14167666970339759226976) (lf 14167666970339759226976))) (node (node (lf 2617548835) (lf 927841584031383580) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 9371873833230728282170) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876069) (lf 6493929531958414721038) (lf 1876069) (lf 1876069)) (node (lf 3522869) (lf 7010510435711887654948) (lf 3522869) (lf 3522869)))) (node (node (node (lf 1646737) (lf 3441003) (lf 990900782826569796) (lf 1646737)) (node (lf 90671650296583557193433100) (lf 11543461932) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 13893198019) (lf 131956831289446) (lf 13893198019) (lf 13893198019)) (node (lf 16980517101) (lf 990876590349172756) (lf 16980517101) (lf 16980517101))) (node (node (lf 14026940557) (lf 810743599364210734) (lf 14026940557) (lf 14026940557)) (node (lf 797232803100295312) (lf 9298276001523035996206) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 101553310987325458780586000) (lf 1117010363385856086) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8121147495) (lf 6493974572352735019030) (lf 8121147495) (lf 8121147495))) (node (node (lf 6107144219) (lf 16644104312) (lf 6107144219) (lf 6107144219)) (node (lf 833265998702641304) (lf 113261912113206) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 136904298930377) (lf 6051252709085342334988) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244301) (lf 7674701303260138422298) (lf 3244301) (lf 3244301))) (node (node (lf 125906229502117) (lf 16107044892) (lf 125906229502117) (lf 125906229502117)) (node (lf 4765294659) (lf 1116994970223067194) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798886) (lf 7305604285601620901902) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178821) (lf 990899681167441956) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 1204359) (lf 3178833) (lf 7231970450385677025328) (lf 1204359)) (node (lf 8486322024707295297670) (lf 117653516222492) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 47834057990211) (lf 117661569302606) (lf 47834057990211) (lf 47834057990211)) (node (lf 136904835916005) (lf 6789149494732342476814) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1155085) (lf 3391869) (lf 1155085) (lf 1155085)) (node (lf 8707655931444491223180) (lf 98967723868206) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 130306960662733) (lf 1135019264605634636) (lf 130306960662733) (lf 130306960662733)) (node (lf 17114734831) (lf 6789149498030877360148) (lf 17114734831) (lf 17114734831))) (node (node (lf 83417800140907063963435012) (lf 98964972716084) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11363464594523139899412) (lf 131953475846196) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 8855446076609906966672) (lf 9372081028500401651824) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 16712016057) (lf 7010591492808599076886) (lf 16712016057) (lf 16712016057))) (node (node (lf 10478020867438799962124) (lf 139646433132551) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 855787295844155546) (lf 1116992771199811638) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 15101255887) (lf 7010591487311040937996) (lf 15101255887) (lf 15101255887)) (node (lf 3473695) (lf 7674638256163890004000) (lf 3473695) (lf 3473695)))) (node (node (node (lf 1351813) (lf 3178841) (lf 7969840217733447778360) (lf 1351813)) (node (lf 11879653541) (lf 1117018059967332380) (lf 11879653541) (lf 11879653541)) (node (lf 5436416071) (lf 16912449620) (lf 5436416071) (lf 5436416071)) (node (lf 893003) (lf 990895281644470286) (lf 893003) (lf 893003))) (node (node (lf 1171471) (lf 95666437472284) (lf 1171471) (lf 1171471)) (node (lf 97318524510351) (lf 11677679662) (lf 97318524510351) (lf 97318524510351)) (node (lf 12322920481182758551622) (lf 1144027563506221134) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 132507192074449) (lf 7969840197942238478356) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 963853893275631750) (lf 13690830853) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 31339772698647) (lf 1008905279020630068) (lf 31339772698647) (lf 31339772698647)) (node (lf 48934106488855) (lf 5682236762817187397644) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114718399) (lf 1044956069896192022) (lf 17114718399) (lf 17114718399))) (node (node (lf 1318945) (lf 11543085084) (lf 1318945) (lf 1318945)) (node (lf 139100906021037) (lf 138550948364346) (lf 139100906021037) (lf 139100906021037)) (node (lf 15101304993) (lf 1044956069225103372) (lf 15101304993) (lf 15101304993)) (node (lf 3522861) (lf 7969849211738563002400) (lf 3522861) (lf 3522861)))) (node (node (node (lf 79791760605869320014184452) (lf 3424613) (lf 990899682778054716) (lf 79791760605869320014184452)) (node (lf 11745452195) (lf 9297969755648862617644) (lf 11745452195) (lf 11745452195)) (node (lf 14564335817) (lf 17046683738) (lf 14564335817) (lf 14564335817)) (node (lf 1941613) (lf 7010438369321756573716) (lf 1941613) (lf 1941613))) (node (node (lf 2214731789) (lf 139646432673799) (lf 2214731789) (lf 2214731789)) (node (lf 8781505959233624260750) (lf 1026916379263664174) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131405532684431) (lf 1026943867054456916) (lf 131405532684431) (lf 131405532684431)) (node (lf 974899) (lf 8560262109091584475156) (lf 974899) (lf 974899))) (node (node (lf 10805780631) (lf 15033491552) (lf 10805780631) (lf 10805780631)) (node (lf 31339772813353) (lf 9371972909123995729972) (lf 31339772813353) (lf 31339772813353)) (node (lf 66526963769429) (lf 7969660049559096819724) (lf 66526963769429) (lf 66526963769429)) (node (lf 3416479) (lf 7674638252865355120666) (lf 3416479) (lf 3416479))) (node (node (lf 11208532131) (lf 102260219002908) (lf 11208532131) (lf 11208532131)) (node (lf 8523341879) (lf 1080966172667183162) (lf 8523341879) (lf 8523341879)) (node (lf 13134568226422340206628) (lf 7231799294908138962958) (lf 13134568226422340206628) (lf 13134568226422340206628)) (node (lf 3178809) (lf 8560081973902582349860) (lf 3178809) (lf 3178809)))) (node (node (node (lf 7379454317793767374980) (lf 3285391) (lf 8560262135479863541828) (lf 7379454317793767374980)) (node (lf 90673421238059478307602444) (lf 136350985551916) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 44535388872717) (lf 136355548954736) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 6493974571253223391252) (lf 15906676909) (lf 15906676909))) (node (node (lf 1204243) (lf 11678048302) (lf 1204243) (lf 1204243)) (node (lf 1080961229026295952) (lf 819754093865517108) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123709085573325) (lf 1035953265466703962) (lf 123709085573325) (lf 123709085573325)) (node (lf 8523800663) (lf 7231844335302459260950) (lf 8523800663) (lf 8523800663))) (node (node (lf 102264984453258) (lf 16912539772) (lf 102264984453258) (lf 102264984453258)) (node (lf 1116994424628641944) (lf 123157516910646) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 1117015867454570648) (lf 6936696424625011425292) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 3178773) (lf 990900780007997466) (lf 3178773) (lf 3178773))) (node (node (lf 8412526040113556504708) (lf 927853678659469340) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1613893) (lf 9371954898024021098554) (lf 1613893) (lf 1613893)) (node (lf 128108608413863) (lf 6051252710184853962766) (lf 128108608413863) (lf 128108608413863)) (node (lf 3342661) (lf 6789194543922755797030) (lf 3342661) (lf 3342661)))))) (node (node (node (node (node (lf 90119) (lf 3293511) (lf 7010591501604692099110) (lf 90119)) (node (lf 88859811084653856798556166) (lf 1117004865827602460) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 97926090784102505085681668) (lf 13690896460) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 130857387475110) (lf 7010483402019495477262) (lf 130857387475110) (lf 130857387475110))) (node (node (lf 1812062219) (lf 3473779) (lf 990910679236673616) (lf 1812062219)) (node (lf 103915460059277) (lf 9371873825534146887724) (lf 103915460059277) (lf 103915460059277)) (node (lf 12249124497688531386380) (lf 139654889193596) (lf 12249124497688531386380) (lf 12249124497688531386380)) (node (lf 7584211047) (lf 7969714097152671875092) (lf 7584211047) (lf 7584211047))) (node (node (lf 3422773267) (lf 1008901982968873006) (lf 3422773267) (lf 3422773267)) (node (lf 3691405347) (lf 8855274923874838855732) (lf 3691405347) (lf 3691405347)) (node (lf 132505178595473) (lf 1135039055815114842) (lf 132505178595473) (lf 132505178595473)) (node (lf 2039929) (lf 8560009908611962896406) (lf 2039929) (lf 2039929))) (node (node (lf 18143888236565) (lf 963882479369502796) (lf 18143888236565) (lf 18143888236565)) (node (lf 94905178124558541550665770) (lf 138550679928886) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1558312547387064346) (lf 6936714439023520940044) (lf 1558312547387064346) (lf 1558312547387064346)) (node (lf 3326229) (lf 1044956070164627482) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1335443) (lf 3375445) (lf 8560136023695180660784) (lf 1335443)) (node (lf 7046766631) (lf 139646433132572) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821735768226848774) (lf 131955220676686) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 136905372803301) (lf 7010555459613533536270) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 81000833945388945089052676) (lf 3539325) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 34637904994343) (lf 100067235512366) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886822541) (lf 1080977167783460942) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040911023) (lf 7674638249566820237332) (lf 16040911023) (lf 16040911023))) (node (node (lf 810731505810817156) (lf 1144013269854748679) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12416622757) (lf 918833285667848244) (lf 12416622757) (lf 12416622757)) (node (lf 5704933395) (lf 846773495223779376) (lf 5704933395) (lf 5704933395)) (node (lf 1040507) (lf 7674701301061115166742) (lf 1040507) (lf 1040507))) (node (node (lf 2214780943) (lf 1135024762902249558) (lf 2214780943) (lf 2214780943)) (node (lf 33539064504349) (lf 9372080996614564446262) (lf 33539064504349) (lf 33539064504349)) (node (lf 17047486678) (lf 8560136003903971360780) (lf 17047486678) (lf 17047486678)) (node (lf 3195173) (lf 7010591498306157215776) (lf 3195173) (lf 3195173)))) (node (node (node (lf 581639) (lf 3342681) (lf 990899682509619256) (lf 581639)) (node (lf 15637881001) (lf 1135033558256893980) (lf 15637881001) (lf 15637881001)) (node (lf 7047028805) (lf 126458199326806) (lf 7047028805) (lf 7047028805)) (node (lf 811083) (lf 7305793436785970806798) (lf 811083) (lf 811083))) (node (node (lf 96216999387275) (lf 112159112134684) (lf 96216999387275) (lf 96216999387275)) (node (lf 131403519221903) (lf 136351119769646) (lf 131403519221903) (lf 131403519221903)) (node (lf 14027448523) (lf 9372081009808703979598) (lf 14027448523) (lf 14027448523)) (node (lf 132507057660081) (lf 7674701299961603538964) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 1677910037) (lf 13825531982) (lf 1677910037) (lf 1677910037)) (node (lf 93696104730988573316399126) (lf 8412679166894570913844) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12618104419007622332438) (lf 7674485122781442850828) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 8523817073) (lf 7010483408616565243930) (lf 8523817073) (lf 8523817073))) (node (node (lf 10625756950164750401552) (lf 12080021532) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 1135011022429913260) (lf 9150503897146556252218) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 123709890961569) (lf 7010429358823966933006) (lf 123709890961569) (lf 123709890961569)) (node (lf 3244337) (lf 8560181050895361425440) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1646727) (lf 3424615) (lf 8560226102284798001212) (lf 1646727)) (node (lf 6862972516324592599178) (lf 102266124582956) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5302231115) (lf 138553498501216) (lf 5302231115) (lf 5302231115)) (node (lf 8389501029) (lf 6493947549655459119124) (lf 8389501029) (lf 8389501029))) (node (node (lf 5436219409) (lf 11543814188) (lf 5436219409) (lf 5436219409)) (node (lf 11216124826914795094032) (lf 1026916379263713326) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 62127843434573) (lf 1135039055815114836) (lf 62127843434573) (lf 62127843434573)) (node (lf 2072825) (lf 6936669408524805292054) (lf 2072825) (lf 2072825))) (node (node (lf 14563877013) (lf 16107044869) (lf 14563877013) (lf 14563877013)) (node (lf 94300641405253634983526424) (lf 9372080995515052818484) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 103972048106303450790821912) (lf 5903651734897633214476) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3178761) (lf 990893083426488346) (lf 3178761) (lf 3178761))) (node (node (lf 29140078338083) (lf 13825064988) (lf 29140078338083) (lf 29140078338083)) (node (lf 140200551833775) (lf 8855401027962940342330) (lf 140200551833775) (lf 140200551833775)) (node (lf 15638241445) (lf 8559964868217642598414) (lf 15638241445) (lf 15638241445)) (node (lf 3391803) (lf 990893084097576996) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548899) (lf 3457357) (lf 7010609516003201613862) (lf 548899)) (node (lf 127005875314855) (lf 963883575726948380) (lf 127005875314855) (lf 127005875314855)) (node (lf 918844288368394372) (lf 125358016593996) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 66528037642343) (lf 7969714093854136991758) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 13624254603) (lf 3375481) (lf 13624254603) (lf 13624254603)) (node (lf 103915728511117) (lf 9371909854331165917228) (lf 103915728511117) (lf 103915728511117)) (node (lf 114912724082829) (lf 1026932871938080844) (lf 114912724082829) (lf 114912724082829)) (node (lf 8523735143) (lf 6936714443421567451156) (lf 8523735143) (lf 8523735143))) (node (node (lf 84672462880915) (lf 1144009971790233646) (lf 84672462880915) (lf 84672462880915)) (node (lf 33538930286629) (lf 113261777895476) (lf 33538930286629) (lf 33538930286629)) (node (lf 123709085556881) (lf 9372026976508780085344) (lf 123709085556881) (lf 123709085556881)) (node (lf 66528440164409) (lf 990883187553255446) (lf 66528440164409) (lf 66528440164409))) (node (node (lf 33537051025429) (lf 1144026464598868044) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124557991190806554) (lf 927841584836886582) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103322218701) (lf 990883186882166796) (lf 139103322218701) (lf 139103322218701)) (node (lf 3293463) (lf 7010501426313609642016) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1089541) (lf 3490133) (lf 990906279042613296) (lf 1089541)) (node (lf 3825606697) (lf 123151745499164) (lf 3825606697) (lf 3825606697)) (node (lf 7896134315035445444742) (lf 14362001492) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9150666052579048063144) (lf 6936804512115580141582) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 112711552835723) (lf 3441023) (lf 112711552835723) (lf 112711552835723)) (node (lf 91276186993368266130636814) (lf 8412553062806469427246) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707800064226900869260) (lf 8486466157483194499150) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9372026984762097385646) (lf 7231952420594004721684) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5838921751) (lf 918834388602028086) (lf 5838921751) (lf 5838921751)) (node (lf 846777897163456660) (lf 9150503893848021368884) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 46734814781461) (lf 936849884207251512) (lf 46734814781461) (lf 46734814781461)) (node (lf 8389500989) (lf 990899680227917846) (lf 8389500989) (lf 8389500989))) (node (node (lf 4228079639) (lf 139647037456474) (lf 4228079639) (lf 4228079639)) (node (lf 68723570860061) (lf 117660227125306) (lf 68723570860061) (lf 68723570860061)) (node (lf 1843297) (lf 8560145011103226118156) (lf 1843297) (lf 1843297)) (node (lf 3162407) (lf 7231970441589584003104) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1630343) (lf 3473755) (lf 990910677626060856) (lf 1630343)) (node (lf 3959808043) (lf 1144052852273938460) (lf 3959808043) (lf 3959808043)) (node (lf 13490512069) (lf 139652339056726) (lf 13490512069) (lf 13490512069)) (node (lf 1958125) (lf 7969930266636251168782) (lf 1958125) (lf 1958125))) (node (node (lf 927837190414786694) (lf 117656670355484) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 105015105872015) (lf 918829987535618094) (lf 105015105872015) (lf 105015105872015)) (node (lf 16040730831) (lf 1117010363385823316) (lf 16040730831) (lf 16040730831)) (node (lf 8892402629997261095088) (lf 990899680093700116) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 2214797333) (lf 14362386518) (lf 2214797333) (lf 2214797333)) (node (lf 105015642742935) (lf 1026919677798596660) (lf 105015642742935) (lf 105015642742935)) (node (lf 14430036119) (lf 5903624713299868942348) (lf 14430036119) (lf 14430036119)) (node (lf 8389599329) (lf 7969714100451206758426) (lf 8389599329) (lf 8389599329))) (node (node (lf 15033704592) (lf 1144013269854748700) (lf 15033704592) (lf 15033704592)) (node (lf 4228341815) (lf 927843783860142138) (lf 4228341815) (lf 4228341815)) (node (lf 827491) (lf 8559955861018387841038) (lf 827491) (lf 827491)) (node (lf 3424565) (lf 1044956070567280672) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1646725) (lf 3342697) (lf 990906279982137406) (lf 1646725)) (node (lf 26941055082509) (lf 113261241024556) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893214411) (lf 136354743648356) (lf 13893214411) (lf 13893214411)) (node (lf 8389500973) (lf 7231817312605183361044) (lf 8389500973) (lf 8389500973))) (node (node (lf 14026940559) (lf 1116987274514333740) (lf 14026940559) (lf 14026940559)) (node (lf 132503030849681) (lf 1135002771931217966) (lf 132503030849681) (lf 132503030849681)) (node (lf 62127843434513) (lf 1008923970718351446) (lf 62127843434513) (lf 62127843434513)) (node (lf 2072757) (lf 7674539171474529533974) (lf 2072757) (lf 2072757))) (node (node (lf 7969822190145161576596) (lf 16643981317) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 136901614297269) (lf 9150422830154240180278) (lf 136901614297269) (lf 136901614297269)) (node (lf 123709622509721) (lf 7674539165976971395084) (lf 123709622509721) (lf 123709622509721)) (node (lf 3293449) (lf 7969840201240773361690) (lf 3293449) (lf 3293449))) (node (node (lf 88255274414891845003001860) (lf 15033171996) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 139650796044462) (lf 1008908577555562554) (lf 139650796044462) (lf 139650796044462)) (node (lf 1892455) (lf 6936669404126758780942) (lf 1892455) (lf 1892455)) (node (lf 3522875) (lf 7674692301558441803812) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1335429) (lf 3457359) (lf 990893084902883376) (lf 1335429)) (node (lf 8486285992611741450374) (lf 1117005965339246620) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1026932878649892996) (lf 138552156323916) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 108807751488355205487591464) (lf 7305649321597894688782) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 11476885643) (lf 3187075) (lf 11476885643) (lf 11476885643)) (node (lf 130304812884109) (lf 9372026947921477763116) (lf 130304812884109) (lf 130304812884109)) (node (lf 121510062301381) (lf 1026932871938129996) (lf 121510062301381) (lf 121510062301381)) (node (lf 8523735087) (lf 7969732111551181389844) (lf 8523735087) (lf 8523735087))) (node (node (lf 29139004497941) (lf 12080701492) (lf 29139004497941) (lf 29139004497941)) (node (lf 11363464596172608782372) (lf 123157382692916) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 8855446076609906966728) (lf 9372063007504822370404) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 66527500640313) (lf 990888685111476246) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 33537319477261) (lf 123154228576340) (lf 33537319477261) (lf 33537319477261)) (node (lf 105015911211163) (lf 1135007169977679926) (lf 105015911211163) (lf 105015911211163)) (node (lf 138553499295948) (lf 990888684440387596) (lf 138553499295948) (lf 138553499295948)) (node (lf 3522845) (lf 6789194540624220913696) (lf 3522845) (lf 3522845)))) (node (node (node (lf 565253) (lf 3473751) (lf 7010609525898806263864) (lf 565253)) (node (lf 11879653543) (lf 1080987063388209180) (lf 11879653543) (lf 11879653543)) (node (lf 8486466157489704943750) (lf 15435874388) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9150666052578913616040) (lf 990893082621181966) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 7527046280383705464964) (lf 3244417) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 91277957943849737030778894) (lf 113261375242286) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1695823) (lf 1080977167783510094) (lf 1695823) (lf 1695823)) (node (lf 7584161841) (lf 8560117993903508357140) (lf 7584161841) (lf 7584161841))) (node (node (lf 118209782161559) (lf 1144014369970962486) (lf 118209782161559) (lf 118209782161559)) (node (lf 34638441930791) (lf 9371873829932193398836) (lf 34638441930791) (lf 34638441930791)) (node (lf 1531270608053633044) (lf 120959433400388) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 139104060407996) (lf 990906277297782806) (lf 139104060407996) (lf 139104060407996))) (node (node (lf 1288063580436119566) (lf 1144046255808168048) (lf 1288063580436119566) (lf 1288063580436119566)) (node (lf 68723570745373) (lf 126456320278586) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510223393) (lf 990906276626694156) (lf 6510223393) (lf 6510223393)) (node (lf 3375405) (lf 8560136014899087638560) (lf 3375405) (lf 3375405)))) (node (node (node (lf 335897) (lf 3514795) (lf 990896384243122236) (lf 335897)) (node (lf 11611234467) (lf 98967589650476) (lf 11611234467) (lf 11611234467)) (node (lf 14027399365) (lf 16107044954) (lf 14027399365) (lf 14027399365)) (node (lf 1958059) (lf 5682272796012252938260) (lf 1958059) (lf 1958059))) (node (node (lf 2214731791) (lf 126452897726492) (lf 2214731791) (lf 2214731791)) (node (lf 8781442908838841073806) (lf 9150512897748741242926) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 113813078204559) (lf 136347495645268) (lf 113813078204559) (lf 113813078204559)) (node (lf 1007735) (lf 990906277163565076) (lf 1007735) (lf 1007735))) (node (node (lf 5972959257) (lf 737287) (lf 5972959257) (lf 5972959257)) (node (lf 855785096552431766) (lf 8486529193584326639668) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 66526426882133) (lf 6936642381429482881036) (lf 66526426882133) (lf 66526426882133)) (node (lf 1729451534196801632) (lf 990883187821690906) (lf 1729451534196801632) (lf 1729451534196801632))) (node (node (lf 2885984291) (lf 1116992771199516700) (lf 2885984291) (lf 2885984291)) (node (lf 8523341883) (lf 963872580610719802) (lf 8523341883) (lf 8523341883)) (node (lf 59930430971941) (lf 6789077437138304417806) (lf 59930430971941) (lf 59930430971941)) (node (lf 3424567) (lf 6789194542823244169252) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1384601) (lf 3457387) (lf 8560181070686570725444) (lf 1384601)) (node (lf 90673421238059478307651620) (lf 123156845821996) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 13893197963) (lf 136354877866086) (lf 13893197963) (lf 13893197963)) (node (lf 16175177933) (lf 8559982885914686996500) (lf 16175177933) (lf 16175177933))) (node (node (lf 11879587985) (lf 837765197128482862) (lf 11879587985) (lf 11879587985)) (node (lf 1080961229026328744) (lf 9372062977818008420398) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 101553901283135817486237712) (lf 1135024762163773526) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 8121147479) (lf 6789122477532624715798) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738724379) (lf 16912449541) (lf 50031738724379) (lf 50031738724379)) (node (lf 1116994424628740264) (lf 12214501430) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 136904298930329) (lf 6125039685380314759180) (lf 136904298930329) (lf 136904298930329)) (node (lf 3260685) (lf 7969849208440028119066) (lf 3260685) (lf 3260685))) (node (node (lf 6641602578041397330052) (lf 16643981340) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 13356277955) (lf 1135009369000984634) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563297027211302) (lf 7674539167076483022862) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195205) (lf 8560172045895129923620) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 1597575) (lf 3211601) (lf 7305757426680649449520) (lf 1597575)) (node (lf 1384489) (lf 125351037141020) (lf 1384489) (lf 1384489)) (node (lf 56630687948871) (lf 13825163342) (lf 56630687948871) (lf 56630687948871)) (node (lf 136905372803303) (lf 7305658328797149446158) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 24740957921293) (lf 3416479) (lf 24740957921293) (lf 24740957921293)) (node (lf 8707709976289488486540) (lf 7527082325669036064814) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 121510062301325) (lf 9298194953222417596492) (lf 121510062301325) (lf 121510062301325)) (node (lf 16175194319) (lf 7010510426915794632724) (lf 16175194319) (lf 16175194319))) (node (node (lf 83418980732527781374738436) (lf 1026919680013271092) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11363464596172608667668) (lf 136351522422836) (lf 11363464596172608667668) (lf 11363464596172608667668)) (node (lf 8855446076609906933904) (lf 828740403405979662) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 16711884985) (lf 990893083158052886) (lf 16711884985) (lf 16711884985))) (node (node (lf 10478020865789331144716) (lf 139647037456468) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 103366643761306) (lf 9298167919530025418806) (lf 103366643761306) (lf 103366643761306)) (node (lf 17114603735) (lf 990893082486964236) (lf 17114603735) (lf 17114603735)) (node (lf 3522847) (lf 7969786161343779700768) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1613957) (lf 3211609) (lf 990895284463042616) (lf 1613957)) (node (lf 12416524453) (lf 1135032458745249820) (lf 12416524453) (lf 12416524453)) (node (lf 5973286983) (lf 17046683732) (lf 5973286983) (lf 5973286983)) (node (lf 892971) (lf 7674701296663068655630) (lf 892971) (lf 892971))) (node (node (lf 3154255887) (lf 95666571690012) (lf 3154255887) (lf 3154255887)) (node (lf 105015240155303) (lf 123156980039726) (lf 105015240155303) (lf 105015240155303)) (node (lf 12322920481182758551566) (lf 9371954909019137376334) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 132507192074417) (lf 990895282047123476) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7896026202252887867526) (lf 13691297868) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 65424767508503) (lf 1080962874132299828) (lf 65424767508503) (lf 65424767508503)) (node (lf 47834326425623) (lf 5903597691702104670220) (lf 47834326425623) (lf 47834326425623)) (node (lf 17114710206) (lf 6125039693076896153626) (lf 17114710206) (lf 17114710206))) (node (node (lf 2214830105) (lf 94563637493788) (lf 2214830105) (lf 2214830105)) (node (lf 103916332548268) (lf 139650460008506) (lf 103916332548268) (lf 103916332548268)) (node (lf 15101272273) (lf 5534689832924518449166) (lf 15101272273) (lf 15101272273)) (node (lf 3408175) (lf 990896382364074016) (lf 3408175) (lf 3408175)))) (node (node (node (lf 1106053) (lf 3457381) (lf 8560172059089269456956) (lf 1106053)) (node (lf 12550791339) (lf 9371756731943835041836) (lf 12550791339) (lf 12550791339)) (node (lf 15638077641) (lf 125359358771296) (lf 15638077641) (lf 15638077641)) (node (lf 7584194661) (lf 7969669061156398088212) (lf 7584194661) (lf 7584194661))) (node (node (lf 3288473613) (lf 139647037456412) (lf 3288473613) (lf 3288473613)) (node (lf 1450033) (lf 1116988373153251374) (lf 1450033) (lf 1450033)) (node (lf 16040714383) (lf 1080987063388209236) (lf 16040714383) (lf 16040714383)) (node (lf 811091) (lf 1044956069761974292) (lf 811091) (lf 811091))) (node (node (lf 12416393367) (lf 15301640197) (lf 12416393367) (lf 12416393367)) (node (lf 66524279136309) (lf 8855473082258443518004) (lf 66524279136309) (lf 66524279136309)) (node (lf 66526426865737) (lf 990873291277369356) (lf 66526426865737) (lf 66526426865737)) (node (lf 3449251) (lf 990888685379911706) (lf 3449251) (lf 3449251))) (node (node (lf 11476967587) (lf 1008908577555300380) (lf 11476967587) (lf 11476967587)) (node (lf 8523341871) (lf 1116994970223018042) (lf 8523341871) (lf 8523341871)) (node (lf 13134568224772871192612) (lf 7305586271203111387150) (lf 13134568224772871192612) (lf 13134568224772871192612)) (node (lf 3227961) (lf 6936804524210208047140) (lf 3227961) (lf 3227961)))) (node (node (node (lf 1138699) (lf 3482023) (lf 1044956072983199812) (lf 1138699)) (node (lf 97318390292645) (lf 138550008840236) (lf 97318390292645) (lf 97318390292645)) (node (lf 59928820162573) (lf 138554572243056) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484301) (lf 6789122476433113088020) (lf 16980484301) (lf 16980484301))) (node (node (lf 1543675923) (lf 918829990421299246) (lf 1543675923) (lf 1543675923)) (node (lf 1080961228892078224) (lf 819754094268170292) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 132505178595533) (lf 1135032458745249882) (lf 132505178595533) (lf 132505178595533)) (node (lf 8523800631) (lf 7305631311597431685142) (lf 8523800631) (lf 8523800631))) (node (node (lf 10403070090) (lf 17046741118) (lf 10403070090) (lf 10403070090)) (node (lf 1116994424494424216) (lf 125356540198966) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 1117012018962432152) (lf 7674566187574735667212) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 3195157) (lf 7969930273233320935450) (lf 3195157) (lf 3195157))) (node (node (lf 8412526040113757855876) (lf 112155823800348) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 55530505150531) (lf 9150611983537613340730) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143297191) (lf 6125039686479826386958) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162439) (lf 6936768496512700645414) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p37741 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x35b60c381931ad939be86089389ac30f2c4bc86670e4a39bc6b091c29d0714c48cd4d61807200f412c82a10726230c741803b1ac23a2c0c48e769cdf0f2c4bc86670e4a39bc8e1c93911f243061d4824f06060e1c86087e49cdf176401c803d04b20a841c988c31cde3a0e08d894a9cdf00ec01f8d611d0606247374f8f8e56093c1e683869d2301ac03481c89b133a447c781931b111f4618b885f10fe1f428e0c3e1237f0f241cc51bd807200f41768255053946ee42e88930f71466632b86d0a1631f0c3f54e1ba1621b923e0c6930e06080c3e082b49c2f466402e4e159c2a386c2f88e16a3731a7c28186caa3671a8412f83e105b937f6034806d05e935068d98039007a350406e8dfca36700e401e91b2a36f1a7439f51b58cae0a726b0c03b007200fc6b085d91ab146ce06b80d51ae93f4601e803f1fa240342ec9008a3631a6c301486790ce224c40a51af90fe217a8d6c3dd16d1214634785f28ed722343b5805c89f313e4428805ca30301748c081eca357217444988a0a353057c03e51a7857e085a8d2c83d0f13225c3c451a38aee01f28d0c869109d462e0b4918a9107227c44186e4a33f467c53383a914ad467e1d683b31609466e8cd811f233b20fc3bfc8990efd466e222856aa3331dcc3b451978f46071a8cac16102751f7e17383690f8f1f7c3e351938a2a01f28c8c6fb0e062e9a3ebc8930fad221644988850dc921064468840a31f1c042a191210be5207e40f877391321dca8c6c16b231703dc03e518981f201f28c3cc730e8a317a8c2c8270a69460e39887c50e7546063d38768a2ff15ac3b6c05d0eda210a8bec05d09f62146428876aa2f713ec8bcc84110a3223441047a9911a1ea20c1c6fd0a52161c42888570fda22cc1c586450e7506060c18021030145de638866f14f145d617691738d420b622c6c38b22da16328b8c35906a204340af813ca2df08a40f651378d5644da8b6c7ef0fe6214a8b5c6a30e7d0d1e3828346a2d321342a38835912620d28b3c857103142e63958177217145963f987ee90d321fc434511d8e560f4488e51638e560c141e78386885b10b43005161a156226a8afc72b02f616228aec07b05fd448e2e89122a2b703b40654347825e0d1a8acc41f0be5455e121837ea2ab028c2028488a2a73b240ca8fbea2a313fc270514f88de12aa8a6c76d00b91f7e44687de8fc721543f1514b8a5215128a4c5fd0c65451e33b86caa28b1a84368487790ee193244ec6a105a91d763ae889ca287097c32d4849915621228a0c42d039d44fe08681428afb15542a245798af201e42be42fb848a0bd217bc2fb00e60bda89ec679079144ee34f865a88ef11dc23a802c8bef17442fb513988de44a289bc3e50e7d21c61f3873e8ecb1d94438864ca26b08dc15f82f48ec31d844285133913e212a898c47308e200b228ec51d109544be014817ea25b0ef4340829a901f21fc40750a78b1e429a895c66509ce119c0518486a2531a0c87251098cfa43923e2d10911511d8e3b187c48f8317d43e091279126219a892c24f05610de61bc864ca247107c2fb512190d221fc41b511f8c9a213c43f8876a23b0c141c3511b825e06ea88cc24f060a0e3a88bc585222b121c888d1111091444e45491119156202a887c16d06fd44360ac9100a2172124884c8ab11351f0e43f87c2a20f0344067802100e204f2882c2150d4e0862881c04d042a1a9c864510186d201743f0876d90fa1db287fc3f7086143f601e823503ba07ea87dc34b06e943e60268237057e0852059c039051e02ca87bc6a1017602cc33b808f04c2196a87ac03b0dd604aa879c5c30da143662fe845521b117fe2ff865aa1e307740fc86f103ed43be19786eb0de2090431950ed809e0fec237842e84af013412a8257042d43ae11b8235053543a626a83fb085d10de21b90e7086a10cc26583f70955439e2278451095510de26a8436a1cb096432d50dd82da118486e50e38d4a4386237865aa1b3013486c50df86920afc1f450dd809a08e403e41238216048a86dc10b02ca048a86cc219005610ca86bc16903914356027845500f93f2e35b86bb1f95434e19383770dd207ea868c37d0dd60dd2190c32106e9433e86580b50d060a6a866c0f10391432e01c80b28f4f22643d350c7809a431a864c235009a077410c50c78432005c03e47ff912e1ffa862c50900f91f9e3f3889f0f35430e3928589109243063b290bf91361cc285ec7250fca1fb43b28761113621442c4863d0e6142ee1e980c3036d42e61c686e30b151d7e0f583b10ebd42de39386ff07ba1cea85ac45f00f942ce859873111361d943f28881070e192437250b38c7618fc37283872163221444987e8901b0424094475f880a028c2e785df10ba1d7c3dc880d2136192c24450af80e215ea856c8110c9a1d8443c50ab91561f9228ec75d1159145e28b80750a39426e338909aa12f173c3359096a153046c29a50a78cfe1cda852c72707ae05cc1d5824d0715428e0bd838ea14304bc0da509f915a427644f87e6a137028c13d509986060e1a84bc1eb0bbd21ce32688ad06f3227c439437786f201dc1bb50958e5214942c2509387ee113c3748412a1231ca40bd838aa11f22ac454508d8ec222ca0e7c6a70426181a0e6c1cd00e2073a21bc3fb086d18be038807705fd18b6316807b0c5d) (ReplayFast.packedGroup 6 0x1dbe43a864c80bb1dc402e47698ede01723b3c76900b91d6e3b3805c80231d6c00851f5880a19a4244809d054207942ef47ef8fde1fcc45a873aa3e70f5c0bd83890dc61c9c1c5864b0dba191439d884b915a227c425858a870f1cac1c3438f8e560e3a1c4c72b07110e36395838c8e631c94398473b8e4e1cea2c4c7290b11161639485848b0f1ca42c3458b8e52162a2eec5cf0bb9177e2e785de8ebf19c43af51d5809e4752262c04f0989474e02491d2a38719e48e15195809646528adc04922b53ee633b8fb89e1b19dc786517584aa45d2881c235220544160269104816703cc05950ff809e43fa896c259225944fe025913ea1d3013c87450db8076436a86cc23b21b1048e01d8122842b013410a4217809a085a10cc04d04310876026821c8867013c2194431809e10c2217c04f085d10d602784348437013410d41f9807a07e205cc039017102d601c80b4825300ec094412580760492066c0490199034602480d0901b00ec406413d809604f209fc04b027d050e02581428283012c0a040cf8092033a064c0490191032e02480ca816f00e405b40bb807202ea093c03b024d04ee025813aa3e300ec09541f7807a07da0ffc03d03fd07ee01e81fa83fb00f40fe4411807e1042207c03f081d105601f8414882700fc2094417807e105a8ecc04923b1473639291cca3931c948e451bd8cf246f2849c03f212547be1d691ed82f642f484851eb8fc60da23acc759002147a607391e7887a13e28f2c0c90126025432d51e380ba04743bf8768a3c331fc56482e114fd418e8318fb10b623eca831c5b70b6a418a741c153006e3a0a8efcfff202a0cf478851dd8052008423c51db898e16ec28c508d8d1e17d240cc7270d2a12fc39d908d1031476607784c923a5475e12a80ef01ea0b5c864829c898b13148eac3fb0861474e04a80caa3a3012402682d6a39f084c70a51cd8e521cac5fb51cb8cd607ac13b51c98e521c9c68651c78d3e187c21651c58b9e174468951c385e6141a763c3731d8d47067e185d91f2146fe8c185cca34736b476481931f7d466e0b581d2a30715d48d150c7830e064c6b950bf8ae6154284cd059004e043410b83589d8f0dc403e4ec59b8e3b1c25c8ec4a0b3012c02683589dfb37a469f818d1b8538267048efd035a3d22829c4051b61401e7a88f05035a38427eac01b003a05fa6d8cecf1ef606346d84fd398ce070c4fc4fb98d3e13fc36845078d3e141c36845018d3e18a428086ca8fcb17443498703040617d23dcc15122011ede3338725217d017e73d87b9237a1a844bc87250dd200ec01c803d061225844738667076607ac02f83c112723a3c6c38303049a1edc45587e5071a063446147b78b9e21643db85dd04ee182416f86cc80bf1ee402f8f09a26e25fa02fc3090f7246f44bc88e707661ba44b081eb1faa24ac02f83c9007a0f747f5405f8f7225e418486e912c246f447381eb1faa0054035805f027601b41ba892b076601a401e806f1f72431c1e48fdf1e120cf47e94fd584be46f48e047bb90fe1eea7dcc6a10c3e180c15f8d609e1b00e401f850d09693a7e23590948f731ee473dc6eb12251ee602f801700da1ee410a8e151cf601ac184806d06ea017c00b8215007600f447c892b12c60f6c1018ecb200e3a7c1898fd49d971ce41f84e7b80da1ee401f806b00d200e400980191cf625fc34e91b703a216f487985c30b420bd425a847921ca0fa273dc7b91cf625fc761c3e9236d3a4612790989cf7017c03680170f72085470a830912f21ba40358015007a258447c897f1256258c34e91b7040604ec73d88e7076607ac1e48fd29cf700ec01c803d04b24394150839311863a444ad81c31aef3cfc6bb818d1cf53a4602f806f0b3e16844a790e9128a04bc20f8f0c9c2b187c8d847b99d221ee26c4c2810cb51ee637487b912c1217e6b0820105be0ac23dcc979061201a4036885f05ea35843dc83c1007600e401e88e7076607ac7c68d871d1e064c46147b980d201b417a86670b9e0c24454897f11ce0ecc0f588f912c61a5c12586fb1b120f2c8df86570d9a18242ee885910ba22ac44988630f7217d415382769b13199c3928d889b531a7c28186d09b13258c37d88f90d2e01b402f8017042e173c03480130192362430485dd233621626c4c96300be006401e806f0d9a1a7c4a28431018638526b0c61f1a831a6c36648a987c646da42fc9791ac2217c4548d4111f20f5449c4d418cce1c948e148a99b1225e46b0885f0cce173c198872500d200bc009805f0e0e0f2c45d88f912720ea4127830301920e1c6a087e5115621643e685df0bba0c5c18e844702a208cc880485f807200f412c82a110be362447c88c307be22a26c4d1b712fd22a601d8039007a362242fc3a30cce173c39283cb07c625fc3a288f912b61a5c39888a31142226c43f88931156217c3e788a90bba1cec36e86fd062e253c1ad856d0c121c8a6b0cd61236e25fc02f801700da230c6d4861f042e1c741a84da991f20f7c6d44e6f8a52161a6d7cdaf20b1205e43f88169b5f17648294da9807600e46d485d91d9636bc0c98fc09b5300ec01c803f1d863ee40c98da89ac3358430f8963079625e4333872511f239bc47c86930796199c3928039007a09641f182a112fe0e8c37d9182a33722ac454873aa18335b46be818d1e89)) (q (ReplayFast.packedGroup 6 0x1aac6138ac507a642e496152c582f630e4292858710a645941e583e7158a093c84883af13e94b0e127817b08d61a6406192852176130c94781bb056e039421e822305d205249124ca782f60e325eecca702f62f7474f8bd083b72e0c0ed83e30e7e195c1cc873318fd4b060f5831683b72e0c1f1916b0e7e1aa4960859f12d6259c63a8c271892076c61c52c18e5a165295fc175257b14942c352bb880a177a94cc75d0e6149f620c8550a2d311ac34c84c2994f161c2c4852508d6329a67ccb8324fa167c2d09299079645ac4fa8c751892309c67c8175083e04bc294846b22d2162294ccb83199a4a64429879f226e4ad45628c49025e06ec95cc0c3184d49f693e83d9226e2b1295bc74f18f949f693e92b582ea27d293ed2b5226e49f295ac58908d6161c29492b4a4fb318c56288530f3e4acc0da812f24fa4ad662485a3184d4ace0e189f4a563080c1a352af88ee196a372c7db0dc94ab61d7817725014aae3238584a52719bc94952a981861f02953c24f251d4a461809290a54b1a5485b52a38cda1cc2950c12f0a8b155c2a2529f8aae14ca94ec0c303754a6e3369216a53316142c3846b02ea285294bc12f083e151a67cc7030e0a33e294ac15b0275190637f884d0ec222144598641216d4a4e1d98730a52317443818884a22f1a6488b527d87b249f28b1c24d075a458a947c0c30d320aca946c857113515f609787050a4615f2945c12f22954a2632c829e999b14a42928ccca50f04bc382914aa50b11ac0618699097d4a0e1828388a50342f41c4527f82c2050293ec46b018616240db879f10a51f563ea86e4a4f711bc2d252798472086a93bc07300ee072a93ac73f0cae0e6254ac6ab0e7d296e52d83b507622a5252dcb61076e296a939c07503a149c60b4837c8f8f1f1c174526f80e21482936c173071149ae1c98180a4d3057409d523b8a4648ea933c0710b054996181838ca4c709341c552618d5a196a92fc39307d949761cf825f07e1496e04980d0a4b309641cc5257811a432a92ac8a524a71e540ce52518fe62082927c4050cd2213c926d1af0bb5150e20c8542a497046c1da85370e6220bc452524984021064303524787ee10ba902c1732409491629485572469098635186070c0208ec31b40c784c2031c16c5243a2da47ca920c23b042948fe1da8730a47b101c3f8805ca477155c2a152398e4e0f5c181873b110622b291bc76110f548d620291f6a46702440645231821a48be0af813aa45b00a4218509582da160a435c2470c6920e612183748ab311ac294886510d644cc8b388390b16130c0d6854683b7107c348846b0a521ca438085d1212a213c426881710d220d444284c3097a22642fb854301860304225822703b615643b487b30409097616c82db04ba0862915c5290aae4254914c543244f20d442652258f961da2911c25f07311fbe1eb87ef23e5488604880d0a43f1da43e582e6a43b18348c7c669231d47de8fb90f6a43722b490cd13321ed485e8858730a42b19bc3985213826248463c4875aa34f01dc2b991a70e45483e04880caa41b171c391520b8c12154c391520986060e3a903c5db0a6620bc4305205849e0ebc39891610715480e07780cea3f711ac8fd9094a403205c42751ff8a5247f62348584a3f7213c40b84bea3f311ac2c251f78a6647be415884ca3d3043409d51e782ea47962348588a3b71da43e582e8a3af09148d3c6e90c61463e20285daa317199c3985171849e0e3a8b7c2450c69456640a88350a85446607680cea22f092c437510787ee10ca87dc155220143de2349094a1e3011c8f450d3808e479a2c6c72b0b19433e3949116a1671c9485950b9849a47ba851c04923c90bae17591d6a11b17448c74e9188d242e2737d05922e1060e39581829adb00e487b48ab807a43c244fc039219d1f062e887c091331c048ac4437809e10da44bc23f21a5224e39590a2912312348ed488d8ba24232445c1951ad922263958e9090a317444284887809a469a440c243231521fe3938e6e90fb00d48b7487782be43ea43ac04b220d218e1e69118825700e40954321847e0c821c5c72b0715176e2e785da823b00cc08e45f38ba217ca0f7c03503dd07b601a81ec881300dc2044407806e101a205c037081502a601880a8814b00c405240a78062029a055c031015504c60218130824300cc09040c580820312103c045040d08260228208840b0114102440d806e10320f8c03503e1082e022820a823f00cc08f4423808e108a212c047084910860238420884f011c21345f58ba217d2414c89f1051216e44f885a90af22ac43a48319156218a411c8ab10611e6645587988ff721f43fd47b190fa1ec23d5c87d0f551dde43e87768f9321f43e4480590fa208a401c87d10091fe644687f88f0322343c047f3911a200a3edc7f30fb51f563f987d48f7b1fcc3de479f8fe61e7a3cbc7f30f2d20e642b8838905f215c417481190ae20423cac8570f2921be43f887690bb224c44847cf91261f3a415c89310551ff6449885c8fe31fc43fe486d8fe221ba423c7f1108d20963f8882490131fc4404485590aa21b23e5c8550f951ece42a87b28f5b21543d64011913200423fbc8990fed1d6644b87588f5f225c3d746e591161b9243dc8890dc921e644386e490eb2204372464d90f619323b8c8790c99) (q (ReplayFast.packedGroup 6 0x61c0808e82a87f21bc3f5838ca87b01cc038837ea87701e403d837ea87305740e4543782c647c2a1ac7950fd950ce0858128a863182c63b4a398c1e184451c4b5f96b218345af542f81aa4532a16cb1116321014586542b8b761b42a14d0ab0f99509e01080b4a84b1fec3c6542381c6476aa10ca430c1a28ea903c669080a481aa0fc4d1269550762948586a8370bcc36848bf90aa1da245ec8bd117e01f2524c4570821291651e8a490c162912a0cc16523e1505e456909d0711489610c82d485c74894171541581ea1462a09c2ed0d9943c625c90f0a823091c1ba540f90a645941c4540d88d61622a05c0fb0a3d452622a91488edb1db42b25251a4a213d216cc64f0ca60b62a04c1610a9a114c2bf514984764522a03c3f7082550162b2840b28071fec42154018efe04729ffc1dd03ed4ff607990caa7f7098c1cc53f98c0e490430053f78d060a829fac16702454fce07980fb095d4fc633b851101e212c29f7c6c70d82196a9f6c0f723354fae294858aa7d310149e9529b8d36187c36546d5a53647fa369c6d50c9e1b4a9f3c6770a1a1b2a44cc5d111314f9635a84bca7c7057c0a051978ed6465a9f0c67d053d4f7e10b8350a7bb120c27186caa7b7186c34d86caa7b31c4429953d7a35e213a9ead3d109114f4e2ed848327a3204443053cf848207fa9e6c45b082d4f2e1808856a79309341c353c783ba08529e2c4fd229d4f0e1ee90a0a78307d433e829aa77f03e40e853bd8c56017c03e5367a6ce103a9ddc08901d2432c05a934b01924e1623786ad27091fce06d80a70eea1fcc25c8420a7731a9c16a53b78a6203fc09053b58c9e195425753b38c0e18c225ac4b50ca212b29d8c4a9092a196a9d7c263073d4eb608e83650fc61e129c1c43b07ea047c9c18406a757058c09253a98be2081a9d3c15f04720d341bd47b58be2081c21388090f694386209840f0cf643829d2c03101c21d6a2f1c45b0992196c24cc5e3093210429cfc0dd0062010c07f87670efe4e7a9d1c6530cb212c29d0c6c30d7a196a9cfc193023d4e760f4840aa6d3116c33b9368a73719cc31953998b8a1b429cbc8090f214e5629883f5080d0b963b487cb05c94e4e07d8520a72301c42c0538f81ea147a9c6d3730a414bde03b92f6a7170bf412182450e454e2622a8434a70f193c32a84b0a70b1a0c4b553838fe21e1a9c0c16b0b010c860b48320a6ff01ec039851ea6fb11043b5537b81f6147c9bcc07b05f94dde35382130c054dd6328865905354dce24784a10cb54dc611580350086052c8a6536f82a603fc29e8130a6db126c07a802501694dae4348878a6d3178c20853678af613f4217432d8482009c19693658bce07ea9b1c53b0af54d860858124a6bf17a4209535d89964d6e2a7842ea6b3022c05a535787ee179484984110a1a18da9aac09702fd4d4e3a0874918cd4d463a78c86818b0204062534f8a9210ba9a6c5e508254d2e04480e901954d2604680f501694d1e11e81faa68b07540f782090baa17bc319400da29a01743c68809026200342105343889216cc07284f8a6832c8453f83a517794cfe18290b2a67b036406b8f9ca677039406d8e009d2700cc01b80351d254ce61a482cf07e14cde07682c321454cd63d68768a6670d2c0a053318ed24cbe42a8618a20f113c883532d85060bd2995c1d503d94ca61d589c6a64f4c9c1d283a713794c9e53383b113b14c9616180ed05e94c8e1da89bc8fcf0f4c12790bb0fce0e2a990c74518fd4c7e61c8b1d14f61d7c636531d84b20e7a98dc16723e14c6612c839c9a2b05ac939857a994333a46508b631a2a1d7c54b531784be0e7a98ac4b90a8d4c4e10c82d6a62303c405d530f82ba0502986c0eb019d4c2e045817ea6130f7c983c6970e75381e0d68e06a60b1f3c18c53038ca60e7a980c11b06314b7696e873e83b7076c62b52ff876e4852950c52325414bf61f192dd25bd4bee1f1839aa5f319a495d52f780e20bf297ac3e125e7097c1d052f188d21222977c11b0a6d4bb64248792a5d7173c88b52e984260d6240fc81f01514b9e086813ca133426410b802302fd4b961808342a5c7092c94752df87c61cfa96ec65707414b5e127909099f30fa439f41db83b6320496b8cf910a61d843cb88b325ba163c4fa8c1302ea30e496f8c490dce31f492286ed18d94b861dd8b1ca5bf167461386950dce31f4379873b07960f7c56292df07ae2ee296fd22307460eec1de8b1d25aa29ea96ed2d703b64b746404cf99872149467c52dd98c61d243738c7ca5b716c424152d982362c7296bc1db190231fc61c85250e8231f44fa81750b0e1d8445286e90dd631b458e8667247d4b56051811b033d4b4e1d391f2885b1a9421652d188c218da967c11b14954ad60f585dc999b0c044424bdd8b9e22124b3c3a91111076e4b38bb902f6076c5ee85870b4633320edd2b503b6259c5dc817b060a0f3c429916507122ee4966c9f5074e4b3295ac1db12ce2ee418283cf18fe4ab44fa4cf9a56a161a4b3c1db066233e20edc96703b62e0c63f8bb910e22b1461c817b0a4a161c429916525960c0c966c6ef163921c63558870a5970f4c1278892a59318fc39852c784aa0a7a962c25505b14b0e086835292d7095432d496783b62e0c4b5896718722ee4292817b0b0e213c42987c3102e1e7c962873f0d52) (ReplayFast.packedGroup 6 0x509420554e582d6207a9ccc0290bc240541158fd90466409c9af901d1d4a08947ff80531e22087c18490ef11561bac37886ef0bfa17ec31b901f0cf2015c811902527321652a70c57927324092142c285276202d2a6ac5fb042e1a8431a48978bd218ca435c72106f9015e1fa805b00ae53549db85310baa1e0c3fd840a8bc3539444b94e110d6407c2f080531e2200a47528309043e1bc4a6b901d29aa408c0b690d0a9cb0ca4a7054d58a7a016c02b93b70a621df43c187870ffe1fec42385650ace1c1ca6a54e38042432aa02c05b00ae5012a01d4030ac9538643585e1004e538438e8376a9c3087c81382271ffe536610c91050c0121ae435871d112d534e2fe8218912f178400a8027204e08b444b8fd890d717844358376a99b08547ff539da8c23892887c1c721bb064ca4e8d9090d70c9c3788fd9044208b47ff9149204d178600a8029221e3f64110822d1ffe409c9ce85fd08aa10c438e914910d61784a66850721b953368878fd904423ffc014822d204e4e742fe94d30e3a45242f2901d0dda175407e80531e220cc402b853b299a04c29ced10f1fb208b4813871d203e443c7ec822d204e0cc40298f1100b6015c10f80fd00524e740b68461299e14ec098878d269a200c80e83f5084a17bc31986f129254e7680f939d2045535602d821f07ea108421284070bde1394319845f20414e7607e80531e220cc402b853d02621e2c3fb877f221e3f64116902729b2538480e83f529aa016c02b93b70a624e72a70c02929bf116c9a654dd894a3644a6dc18d295553668878fd9045a409c0298f1100ae00a418486f106523a949db901d29af116c20954d5a8323a92a69c4550865533e0b68461293352642c054cda99e408aa5dc7110acd443ea5d8027043e0c9c0fd85eb203a17543749027044e3ffc1a4901b0662014c788805b00ae03f4010910f2046533480f81a903663e6471280eb29a3136c06554cfa04a1e2c3fb805b1a9a3a94298840d08f61662a66c3f50a7a04c43c587f7081614c46a68ea4a99706346c880f12993129405a54bb864e52eaa61c16d0e4211842bf54bb843e009c9b24053843e014ca5d9015069a3ffc1138221204e52d47ec54bb80a652ec112822b04663ffc7ec9471204d014e10f8053202a057ca618374a98f007400a8457231153162038d91297f11eca00c0f10169014e0848ea5021a3d6402b821f01fa009c0148225045608cc7ff8fd9204e08642fe901f26be4074a00807902c205748118f990a62061c9c1847b00a550061199027043e009c1128fff043217f480f802904563f64a38935f203a0fd418485ef02123a9402d805701fa5004811853102421df43ff84250a760502a00c02904563f641199027043e009c1128fff043251c49af901d0dd6179c08488ab04d217f480f8ea5021a3d64230857f298a50040c38f9886f71c7c1bd5401843e009c29d9401202a530c1bd871d0dd2409c0fd822d1fb150060848ea500b6015c10f80fd004e089411582331ffe3f6481382190bfa17bc80f83f528e210941849401100152ee10f810929860cbc01386f103f209a401494bf204e4d7c80e9015044a3ffc37583091d4a04347ac8133069e406ca5d81a51f3152ee1128fff2292407c10f94bb298b007400a807d0c6e207c07580f90d62364471290210972134aa61d4bf204e087ca61834d1ffe52d41108fd8a987057c10f90d0a943528471254c181e2432aa5fc22d04663f641939014a97b032c71254bb80b6015c07e802100ea115422f846108b6407c8109023203a14c409087830ff64e54a5cc47b08fa52de05a8d90a96b009c1939364a96708647ff405382a600a4a5780fd023e1dfc3d080530b6a071aa58c1a703463c440868f58a95f14c4207901c87ef0fdc227840ea95b038423e80a6a957020c05354a9887a1082a53c24700f952962d285a70d521cfaa51c23906e95286167901aa93f114c217549d834e526e9dd8e24a93316e48125497811203a405a5495893602d2a49c24706fd4df6023937ca923005400e807ca91f004c00d807ca6c7010c0a3875b0f124d8c098548d910621942fb534f88ba132c9a7548b894a103a91ec04707ea48f2a44c62f04aa4bdaa43c6a50c055216046808f0cb5520e2a59478a90311740b0947f8a9615ea9afc45b26bd4ffe11a93fea8a300cca28547d8066054c2249450a8f70fd42f884228153020423e80a8a83719e4a0d547982c24b9aa3bc0e92195207e01c80f100f9134e22180db08fa020440f84f689931324269865a89bb19cc8dc44d789ae137432d5475857a0b1c32d5473887201d43fa939508f602d2080c1010626047213ec26f015109d613a863f04f951c62f390fca8df05842a5813ca8db01141b2c7690fc60d92a35c4d923a546560869194a8d308ac19c8364a8cf136c21750af80ea42ba939c16b24e64e02a32c0230191518e11081d503dd518626d920e800b200c8a680050841491e22784db248d42d607d90b4a8bf00dc222914ca8bb125c2074d4d86525062445c88b1a9a062c6ab545b8dde1bb40fd545985360a84a2bc0f30169216e42d8864a8ab183c6355453869a0862a28d14d0f06047aa27c03d00720a82a26c0830149512e0ad81090249512603b81f323e1511e24f80b4a66b4cd40f8518183aa4602a22c2c305f9510e04480cca883)))) (q (q (ReplayFast.packedGroup 6 0x527480f42a39e22117c3c388470efa1e240198021004e00a429e936f0546159c8ef83f50e0e032c06494d50596178c80e549d8042517626680ca8a0b11ec21c85d50806104480e409f9d4a00a404f90230a62537c80e41f980861414788409f80ae016c7ec8ea5204a118404f8f1102c207e204fc05301fa051c04f87070fe31c8480a8313023a1e143f1836a813f051c230803301fa027c7cc80dd0fe204741848313202a4e0e0b694928fe3010c230805300521e0c8a687f1273a407c21d843d203a517481047f18b72160a04fc5c702d6160a02bcea5013e1fc49c18d91031a3d64812810d1e22015ca4e90230b8e05ac38d8582a93b015c0148531284b4d3480e53838042007407880b5113e408c298901d16571294812489f88c253923f8cf99030e064c7ac8d91021a5274788456381ea127c9a4889e86bb14c4a5784a52039027e752835d0ade3c4404f90dd1f31095e383837683e3034c0729359093e408204fcea506ba15bc788805b1fb2409404f949103e2408c38d938283e303e481080d3028e010c019805301fa11248a68783108604841848313202a16c42b587072879027e752805b06ba15bc78882571b2240940a380431fb200cc02980fd004e01c40b5816920464054197831302421e0c3c287ab0fc6027c0f681f12656003c2ea8fff0546407ca69914906621c1c1b342a3887e1fc204fc0530052027c051914d28be112480e9021092e17242088b2b0a42158c3138b2e85330a6432982a284af051c7ec805301fa008400e8027103e03c4865816b02d2227c1349023202a095418981210efa1e0c3c487ab26563ffc10a8257066217f49b7901e8adf00740868f59030e06347cc8d9102ba207a1aec0750872115422f846108b6407c8109023203a054c02b80a91e21015e230902308b6407422a901f07ea117c810843900ea008429e80570ffe52a4196c4b7097252f2054c03300a600840868f59031a36449dd80b51c4a11eca50405b9d4a00cc0298021003a016c788810d1eb202a41968f9902ba15bca12835d031a3644812881f01e24eec05a849f29961154712847b2042407480f94a181b648f2a12c15d00524d7c80e85312046409438d84612707171c2c1435d9d4a016c788856f0a0a0cb47cc815d0152014c07e8021003a00541ae9451203a034c03e90d508be407c810938301c211eca5b456f82a252d480a4505804e00a40238045284a407c7ff813908aa17f4219432d80520cb4752805b1e2204347ac8187029e02a402980fd003a0054013856f0a0a408422f807d02c204cc8118531284a5144a4dc0dd01ae51cea4d8d90a84b011c022901f29a63ffa282c56f0152016c788810d1eb23a949cc902302c21184282539981ca061c0a7805301fa00842989451008e010480f94d11c4915be752805b1e2204347ac8187029e02a402980fd005201d403880d30a0a408c2989451008e010480f8e250a9e519a282c05b1e2207e638d854b0afd02a602d8f11005210e42b7901f06ba40742228443204640840b0854d292210bc282857a80b700a402d901f06ba407405484450886408c9a79020817f05ac07c94908153016c80f835d203a11547528147008600cc029801d004e02fca12807101a61dac3ba93991f32207c07c80eb1b22408471280a904d207dc37881f8a84b005486a939d82d63e649ccc455272f00a42a4946721df52c471240bf817e408a435c071103e03e46c8847d204102fe2f3805b203e0d7480e84551d4a051c021812d0066014c01381fb06124edc3be87830f5e4534069886b21de17bc2fe8fff23be043c10580bf273921ae0138803864e07ea02dcea5005215bc02d902301820cb23fac0e12041030629e8147008600cc0298021004e0fd429887f1276e0c240fd85d508161fd43fb87ff01821d9a3f8c53d0086014c010877d0f061ffc8a680c18842034c25b80c12979016e2b7805b06623a940a38043025a00cc029802708c20d7480e83f510061d6c3f887ff03f607e419391df21de44142f786eb084a18dc29d867929c1200e198812d003a005401380d300fa05b40b5901523be3e6419c821501ae52823f8c5d507ea0cc40a38043025a00cc02980270eb601743ff87f1081211ec4019397043221ac8ef539788c217bc30e84250a7615fa401c461066204b4038816d202a477c19c8219042a406c2f7861b059e108c71284b70972146c810456f88760d7480e405b9d4a051c021803300a6016c811846106ba40749cb90150ade200c81285b90af21c1c88048038042007400a80d300fa05ac7cc80e501ae40842f0ce2509a2032a2b7c3f508c2010c02980fd003a005429d81310bc21e2c3c685ef0fee200c8a6842101a612dc03e816b0ade15cc7cc863301ba03942ea8d912042102423d9414a72f1184021805301fa05b43909491299e034c29d92128bc304c49cb842486bb00a49af405b804e00a402d832da6be407202dd36f0f161dfc0a39425276e175418481fa80af051c02180530042117c22d9021203a4e94a398d9080a7009c10f805b00a63c442f09015045608cc7ec902727321154230845b203e408c80e832d1d4a015c184835d03f61754a12432d8bc24054119902704560cb47ec53998bc24054119902704563f6419685e1202a08cc813822b1fb2087c013939926c9509629883f526de) (q (ReplayFast.packedGroup 6 0x4052164c04305461134019805300424df43ad87750ffe109c81284b7059252f2251c33101823c440218057204e016c811844d00a23a94019805301fa477c2f294c706ea408418480e123c5102e2f785f129650b2604080a708f616f42c942a3889a00cc02980fd005201d406980f101d64df4a288d911c4a1dd40f8d4af0102031623d80a681833c440218057204e016c811844d00a23a94019805301fa009c27b901f0a7a07c47cc80c1203a0a8c06980f101d603e49be875b1b223894810877b0ffe1e2425c80c5084e04c415285f106625332060c05b204614f402b9027089a0144752853107ea03047ec85d908161fdc41f94ba8547015c813805b204611340288ea500a600a41519021298e115c0b490150e2e40942e48497295e148420885670d62175499788448547015c813805b20460144752802105460b24248cd9108c7532481242c980ae409c02d902302d2405438b8079008611340288ea50066014c07e8027005203849d2914d204a1e2442181310ace0cc42f28339295e441410a901b0922128c164865a8547010c226803300a6008481294c91b2203848a68843039616bc388856883e3409c811844d0042064c15181f11b2240942318075299113de788802109ee01d4228844f20424074a5c87a300b6408c75285310086015c813844d00a200cc0298027229a1d9c3c187f7276e103620683090baa17640fd8fd88fe303943f847a381c2036ca3944f79e22010c02b902700b6408c22680511d4a1e8c29d84f703e300cc02980210052061c0c982a31eb23644812902103e20d743f8c5b30ed91e8e0148511a8ce3894a5884f79f324094211c5bd03990dee21784cb28ce408406d8e2480b7027c7cc805b203e114c9cb405b813e3e6402d82cb817e4082151c1931b224094104c0f5288d02fe01094b11c4a02ae26880ef0195016e023805300ae409c22080511d4a00cc04f8f9901ca45343c1937d0eea00a405f807900e205840b68f11202a082480e82a300b602aa151c193054502ae04f8f9901ca014475280fd004e00a408e830906263f640fb826901560a8e6c8948b204908267528033008e015c813844100a6014407287670fee00841fa94b90412102205fcea50066011c02b90270882014c028809f1f3203943b387f7229a1e0c07e8021004e02fca488459203a0fd4a5c84090baa17641048fd91e2207ec08683091eb2061c08e4209808e014c02b902708820144752803301ca45343c180fd004e17542ec8fd903f60c2486e811c817f014c02b902700a23a94019809f1f3203949be87a300ea02fc2d78209221e3c42104c5af013e3e640288ea50ade071a05fc0bf28fe3c4205fc057204e1104752809f1f32039405f83311d4a027c7cc8057204e110407280bf025a106401390d129b2477a05fc03300a603f49b1409f8b82073202dc47b081d0166023810d1eb2112c019805300b236440c6808301c2385ca56405982d603c481285c70395014602b90271d4a009c0a28059029e051c0a981511f323c448119015021a3d640288d91031a020c04f901d040e407c1fa805b2042117405f420788a615340fcc71f2931027e01484590e3e104c2bf86f102720dea02dc47d295a1dd43fc84090baa17644018fd880a33a940a38f1102a240540a99023029e3e640288059028a015c8138021003a009c078881f08a6116422e901f203a408419694bf00b61ffc40e86b509ed016e1fa947b08463ffc2f7945280af3a9400e809f00ae053c0a98f99113e408a02bc09f00ae016c7ec8ea5003a005415181f92046118444f8f99040e01f407490ee840f007444f8f9908c2014c07e802702c205b47889015062604743be87830f0a1ebc3d587e328d2406c10382090662085416790ee841303f480a80532759081e7ff91df268907e6151809f03f2015c752805301fa0054014836b023e1df43c187af0ff60b2c288847b16564074222945f272a1034203901f0baa003c22a90d5229218cc7ff85ef040e082415285e51f32035c0728e2520421334a2145e582ba05a48ef45119d4a015c0fc809f00520daca1382cb80a603f406980f528fa4082151c09f00ae016c7ec8ea500520a8c165902306d714c480e902508b6522a165c70700a603f43f842a39d4a016c7ec805701fa047c3c287e30e0e014c1b5409f80ae016c7ec8ea500a603f46c8809f0596408c0a9811f0f0a1f8c151870706d71c7480a831306d50a8e752805703f2364404f82cb2046054c43580fd023e1e0c02980290a221fcc151945128fa517c21f9021203a407c2f2842f0c6e13fc20842a3a922408c0a9805501ba038406a8f9920420a8c712486b80a603f421c845f0fea51423f9c53b1b22027c02b80fd1d4a0b2c8118153023e1df43c48511292204d4788810f02621544198802728c2534c71291df296205a47cc451181fa054c08f878303f2014c01480d328fa517c810901d0bca18dc2888410859707e402980fd003a005401484610e364d3480e82cb1e22051c3f9807d2932034ca28843b0a92407a3f9c14700a605ac9ce8f99203e10ec9cf42cb88c207e402980fd003a00540b0807d01a60b2ca28843b203e178e2a69498859704347ac8083002a118400e816100fa01640a781511f32405405f886b01d6533c8108e250a76153480f83f50fe50a8e0ae81690546) (ReplayFast.packedGroup 6 0x7e419a902328ce0df471281ad1eb10c2e81381f9010614ec003833520460c2c11a837b06fb3f6480a800700f601dca4c802902163a9419786e90626104c80e85d916310c2e041901f0a8214fc81381f9202a14ec003807b00ee0cd48119499025a349c6928fff23be18142f8837b02160d5475286eb0dd21b9c5818ba117460c2c42b87b686f7001c09680830a7601ec03b83352046526437591f1021d07e6041853b000e01ec03b833503f2408a19fc42f290e10ca19ac0830a76001c03d80290a7a144480f400980123e62165c00700ee01cc16542a3800e01ec0148531295e0cfc80e4285a77636420f3c00700e600848658285204904d6189932b04d2432a041c0831f32001c05fc07700e60722041c043025a001c039805301fa0084014814903423d640858ea5006602fc81080e500a245343ad878d0ffe04c40d494b12036389491982cf019651847ff91df096e407c1238083084d03160ea8204814f4dcc05a40838be2409a005c03708864532003c007021604247ac8f11001606847cc405b896e10ba028c43900b5002e003816300160144a48405b8896110c02bd425204d01460858f5902123c4407581ad1c49002e03a800702c600260e585bd2049001e02980fd0042007400a8ea50066015c813805100b6408c226800b021a3d6415180c502ba001c81080f9298e01f480e84510a62407c023923d28a211ec0c694b6800f002c062815d00b6408c75280070a62407400480470082407c712844f01d65242004c0211d4a002c0868f59018a016c81180070a62407481294cb0546015c813844d00a200cc02980290ece1dcc004807501e252bc6c8847b2955002675280fd0042002c0868f59018a016c81180070a62407481294cb00a2015c813844d00a60a8c019914d0f06047418487670ee61d6c3d7815d003a0054013802900fa53242278d91203e020c05380a508f609a420a81f71fb20c4c0f39015001206c471280c9054a4ea47ff86e9274d002643b901a800f0314151800b021a3d6402b902700b6408c22680511d4a00cc02980fd0042009c003856f031a01d46c8902528024eeca64847b1c4a4074020914d0ece1e0c3fb840d0241001e00580c502ba0a8c02b902700b6408c22680511d4a014c07e8021003a0054a28811f008e010400380090f06407c71287770ff603ac03e844f203a52b4a6240c58546002c0868f5900ae409c02d9023089a0144752805301fa3e640c380c5204216cc09a901d0a624e64741945100e21c1c38b8045202a3ffc1a6837c826b04347ac8187089a014c07e813528a2011c020901f1c4a153c92341358b6600cc0298021026a01d4227901f065a1ad48694135a04a16cc0868f59030e11340198053005252bc1ae847b1b22020c05387750ef24df4412901f09ea12dc9ad40c59d4a002c0868f591f32061c1518057204e016c811844d00a200cc02980fd00520cd46c8808306f6115c09a876728a21dcc06294ae826b007400a8029008e010480f8e25099a03bc217813500f90dee151800b00ae409c02d9023089a0144752805301fa00a480e853128a2011c80f845126b90cd6752800b021a3d647cc81870546015c813805b20461134028805301fa008407a8335203a14c4a2880470082407ca2e8e24866b03d42f242a381a6002c00e8015054601f40ae949b1f310a8e15187a320410a8e03c802105463644069941f1c4a035c7cc82cb8b86072a151c0d301aa178212bc531203a409422783f706ba125c3fa8d9083e31144266842e8183153c12b400b80ae409c02d9023089a0144752805301fa00a478880430182002c80e853128a207c429d853d203e095e1bd84512042038406d8d911c4a136c9a541f1889a1c44164400b81823c440218057204e016c811844d00a23a940198053054607c47cc800b0fe20b2a005c44d066a0a8c021800b04ad0cd6021803300a6115c81080e50b66465a005d025089a00cc0298029295e0d7423d84971b22408406e85b3274a4df48a687ff0eea208442180a709f615a4005860f0849095e812844d0546010c019805301fa00a480f844f07ee0d7424b8d912042037419a85b3274a453480a87890f06210c098811d0ad20cc418482568547010c019805301fa00a429d853d203e113c217837b096e132c3b59451204220842aa94af08f613d20f8c02103e23644078846283e30a8c80f844f01823c440218057204e016c811844d00a23a94019805301fa00a419a901502d2524406980eb0ece5144712877303e10cd680f844f089a00cc02980fd0052349c6928717059214b4a5784130baa0cd4810833f892e409219ac04301c24e943b4878910aa04c430a8619066a0cf419f868729190b2608f919d0acd0a8e0608f110086015c813805b204611340288ea500a603f4010802905460b249b7878b0f121dfc08f9025299236449d2902108ae125ca5742c99d4a015c813805100b6408c788804301820a8c226803300a6009c198840b0592364427b8e250bca408425c80db084e202402e45e58042525227bc02700ae409c198840b0182016c811844d00a23a9407e84f723be17941ba83092696047425b877d0ffe109a27bc33100ae1064251c02729b10b260138057204e0cc420580c11e22016c81180511d4a128c10a82c901c203548108e25298e0b3c0b4901b0672))) (q (ReplayFast.packedGroup 6 0x7ea248c6790d9d118e0798082884f03b4919440d81ea127c9ac440b84c218b2203c01f08250df60b3936086f7193c32b829a86d71f243d2435d848a42d204bc099012e196a1a5c69f08de0cfe33b865a866b19b42348482865b05748c4430ba806101a16dc64b0c8a205c43484bd0d6a17ca169d475059703b485142b388ce120a151d23f06024a32142c4510861095e0b181c8840f01d49c841f985b6195c16941ef8d1a0aca0f3c6d90dae19320e8cb930b422e7a09ad3c30f3e22d485b405b80b612aa08fc0c31c4d040625684b10cf6501a07ec07908250306075920e81530e9c1c4408781e2020e04590ca80b71a0c86584b480af1a6c3004051883e183484640118a9e04f2007c15f069604ea004d14d108615a2003c05100220024811800f0a76001c029c07b00ee15ea028c0092046003c29d800700f601dca4c871b204e1104028401180ae407c02385af0012408c0fc80831e220424752803300a617040088f992936465a02cc0e5232d015e004902301063c44007853b000e01ec03b94990e3600a4219833f041e0502004c00f0a7607e40418f1102123a94019810d1eb2001c03d80530052015c00482a3295e1554810847b204a0d746c880e129b61dd43bc876b104a011c27a805b203d015e21f805180a2407a004c1f901063c440848ea5000e01dc039805301fa002480f804700225144a4d8f9903a2020c78881f902123a9407e8011023e1e1c42380070b5e15ac3888715204e091c80a401181063c440848ea5021a3d6400381871f3240942de9276801307e40418f1102123a940868f59000e01dc039805301fa004402b8e25008251440c3800880af00a4003807b001e14eca3340118052020c0608f10801f07e40418f1102123a9400380fd001e407c0288057204e090412380111fb24054811831300b204843c388470e2a159a02cc00700ae409c11d8fff008a003c80f8011204601440fc80831e2204247528033021a3d6403d80530052095c1b594af0ece364423d877329b5015e007901f00a207e40418f1102123a94019810d1eb2001c03d805301fa00a402b902300b2407404380a9047e08d480a8fff0e2e01141648257295e1d9c23d90250ee65372054c059203a021c02b9023001e407c02881f901063c440848ea5006604347ac800700f6014c0148fd90152095ca57847b204a12946c894db0eea1e043b58101008a405411c8ffe8153016480e808700ae408c007901f00a207e40418f1102123a94019800700a603f4014811f05921e0c38b901504723ffc02280c12299021e0418f1102123a940868f59000e01cc010818d09210166007901f01063c442a780572046020c78881091d4a14c4304800f203e001c03d802900b20cfc02b902301063c440848ea5000e08e411a90151fb20cbc38b831316910166014800700f6003c80f842f08661a9402b90230c1201440fc80831e22042475280fd0e0e0b2430181e70dd608e47ec8b390626405202bc609001e407c0418f1102123a94003807700f600a4103854d202a526421784330d4a180c84986e90dd608d480e8fd90bb20c4c5a3405181063c44003807700f600a4028902100ae409c2268447204640742a6936680af00a40418f1100a2408402a81f902123a940868f59000e01cc02980fd004208ec12082471ffe3f6480a83130022408c15181210f061ddc3d5932b28c609a428294db088a364480e849b016d00460418f11000e01dc03d871b0bc5003e003807b0052003c21d844100ad003e0fc80831e220424752810d1eb2001c039802100223ffc11a823b204e003c0c3818d1f3240946c894cb0ac6407481080a90a620164811400f81063c440848ea50066014c02381f9000e00447ff82351fb208e480a810d1eb204043c1914d00e60084a4d8f99001e0cb409a400f81063c440848ea50066014c02381f90f064534a4d8f990f0a1f8c3d5877d0ffe001c0088fff0472405411a8fd9062608ec813807700e600842138421001e0fd40f7901d0c1a021c1b38e250662032c0a0859d03a1004602381f901063c440848ea50066001c03b807300a603f401080111c4a032c06484b7054a0b2c80a84d120420a141858fd90482409c2f884271002201c3ff877f0f66215441e875b023a082c1af83310c2e0504279854b0ad2408a185c0111c4a011c142800700e6008406584d120420b2c80a84b703f2020c78881091d4a014c07e8313023a1e0c3d18004850b020c78881091d4a04347ac818d0509079e0418f1102123a940868f59031a079c6c842cb80223894010800700e6032415280cb096e014c11f82471fb2409c0ea87b48023001c039802100220cb481082cb29623e62008c0831e22011c0fc81091d4a00cc0298011001e10843ff875b01ae036c7cc813585964082008c04703f2020c78881091d4a00cc0868f59000e01cc02980210022109c21085f107ea409c80e8241048e3f6480a8087229a1da43c187ad020204d40c68d90810f001c039802101b60354185401181063c440868f59010e011c0fc81091d4a00cc003807300a603f401088010ffe00443ad83f501b6035480e830ba04252546c841f981063c440848ea5000e01dc03d815302a2408c80a871f0a965262041c0830a76001c03d8077066a408ca4c871b000e00a403d80830a760c2c19f8235204e) (q (ReplayFast.packedGroup 6 0x359aa80c3bd24b117c612c85f0a90315bc2309480a9ff0f9491153cb8df24f2aa7ec6a30c0125ae340896aa9f7116420b50ada15a0acaa79c4690a4a173c334840529e61dbaa7cc609085948d62929234a12b50ec84a54f7999a2132a7ac3011a65514629194508a8b148c2a254f3905614caa78c47d1b4953be4078482a9db1744348846b10dd53ae35083f0a9d3022427054e7a90a02e2a31c89b10924dbc29288a11056228c4079462a9cb01cc3195463a8c64bc2a03c4b1280e12ca859c305216553862268008a9bb09641e454db82ee162aa6cc52328c1535632486e1070d42ce29190b2a9a705ec0b98a34a9a34b0c0bf5315825e1c1498a81baa99b53347df54cf831a360aa66c3931f69532e20282b2a993119c43747a98d3221ba3bac7a90eea5132859c7052165531e026804f0c0d531610287b18f621e3299fc6f9267d52fe0b89398a97b077410b482187c64e5a3fcc033006e14da204c8210ff21022a5dc67b0bd952e60bd9394a8c31744a3047d3905e1f4a359c4050b9e11a433191af101e21bc8c786b3090509e633591af0f7652d413c83fd013a12d2a5bc5311f9952d633585daa96704a4752484388ce210a248c69b09214f469e892f0a96314cc417887aa95f05dca4c94ada2da0e2aa55c6910ec952a6424936ea53f148c94f54a18c960e32a4ec4130969526e1098350a93305dc9b7549584260d52123d377048e073aa46c7970335522e23e9046a90f01e4a40c0770c6d34d60798d34a5db4dbc976819ea8ff40949a18da48bc7178c9b7547d9092162aa3dc1871ecd51de2c58647110951ce7b394331d6951a6292817728864dba84cc6032132181aa31c18d0a6d51863808884a23f1494346824f0e56198c9b7911f0db21b84a2154538d46180aa28c5570a69511e124886ea8871cac4268853110a4594324838ea87f1164207458d82f616322acc41f0ab21eb288fc469223d509e3288659054150960bd846b0b19507e01e80390531061601281848a8b1bdc2a254078a12104aa01c4fd27b711bc2584185805206129e4d04b08fa367a666c6f919994f1ea1e90d6a7873e8471581a71e2d4ef6051867104f14ee603b807105e9447e88f936ea76f3afc6d281931f694eb69479395275344cc3df53a78ce221ba9d2c24305e9003e086800ea73f06647da43f987f211e29cec18f1e854e6612c83b9073d4e5e1dc9258a72b1494235858aa7230f9412f839ca71b3aa47af818d1b2d129e24984a70cb54df604584aea68b10149a2936f8a4a4d729b3cf671f5606246cf5365a5ee464a9b1d1af101e47d29aec4690b154d6ea4280b4a6af06540cb8d54a69b516404582a0a68f215c42c5345a7ae177a9a1c0f301754cf6327865509554cee22c8412a66719fc9e2532f8cbe1844292840508d2176c9eb858aa657184495a53299c7a3ed40d38f24a6470f8491152c7a58e3e62897c025225d4c861fc840ea4bb49741cd52cf805204a2963cd9103123d62950c05d104a13d2946c1a11f4149de03a80790391491e7d08ea9030e3d7a91eceb51ece06346cf522b8472085a8fbc5572115478e88f858aa3bf03d404151a782c204f28cec62f232703dc0e4518984264ee269ac24505fd34ce69a8d3310ad452604c808b0961443e8278eb50a62411a881c5250b1543fe9678b62a1df0b548ad82dca1bb009406550d596060e822fbc691083e15642fb50d390d217da867d0331d5214c48164e918de61bf4667464d88d219344379165109e3a42862c7610b1142d604580b8848f091c84cc4550c6d423633c86d0a0471f0c3ec501fa4420344049839ea03b042409e4fff8d420bb433c86cd0536182470bc1e51a49349e16f86d29a4b199c2ee4ba38a1e43125d0c67904b20a6a5cfcb03275d2e4e395943e9693092c8e54b47a5be195c2f84b3b8c1a1f9242fc85f1c292ce612a86790cb52cae22a842e964f1a0c9fb9347053d2c0e011802702fd22ae23490c2913f2cec2348b268f7b1ef445348998a26464a44bc60b0fc9223618183a724d9221e18183a5279121ae3f587e9235e1f3c2ee8713062d218e84c821a90ab03d49c648518c524ef2000c43f00010c2e222830a8593054c164484382ae4d0a41fc6f7245519063938640901311a4867400582b20012228c45126ad201e38292a0900714948fb480180f2469a3fdc2351155181618286048fef1a8c9fc400d829a0032196c04b065909f606f827c8feb1d2c99047f3874a4ca23f8c3b3264515ae079856a8a23090428844978482125a24cc45f09311f2612093648f6f16fca4047b58476534a3d6c69111311e8e33993da8f170ef498e478781b64cf23c2c0e726751e060af93328efb1bec446477b8df621423bcc237110d1dae39588628257058c0954089811251da36bc235278d1a1e0b19360889f113ca0340e981d2510a262c451098918660ee91028c2b113c87f4605849a0f441c345f187c60e622f4c1931d59179617692c68bc745b41c645e18a3a1cea2b7c4610b0515ae11e828b05fd159e22f86c9048a18da2b1d3af073e097c10a454d869243e22a0c0f5017514fe22884cb0869144622d8896801b14f40828130800b1c5c1b44001808e14f4006800500021e34098450580f601d417a86a105fd13de03d80750d5a13ce34f82fc899b03bc268920e895b1ab427044978bd2) (ReplayFast.packedGroup 6 0x279aa3bcb152a9e2c3a995c381077d2d4e0f5866b10d52d3e3a48d3296531a7c9954a918df20c143958a910fd21fb43e787612ae21d1c5a9852502ee51da548c3d1250618140bb87471521296637c87cf2ae20f44182872b295e22142928a59169e561459454af8b9e19245a794af1659560634a873aaae30c14ac055479b363e940c48f62aa5b095416b551b8ca219543665253a4a61fb2a7bc6a70c0509fe13f828d0cb552c628686d2a6d717449b587e48853188434d84290c014f862e7840529614b8e17092e2a44f09649f0413f82b604fa28ec51d1a662df290cc0c322d134ce6998c51243230842d1952ca433314490c86ed18be173c91353d9a46a43dc388924ea44f149439492190dde2c5ca7b8e9e9a67486437c851d0e0e314429286ef162e0ddc1af8301244e0e8c4f7811b06321f343998d32a44f4864aa38c690e8e318c3778b1718a2149439392270a3a1bb462f85cf2796333442c8827109a4f6474f8c0d1842546c92e5219aa8e489c1e58c6724320e8c9a98c6907ca2afc3a68c6318a255c4398865d2b1254b6621958713dd4b961af92e4a433319caa3922707964d4c63483e5157e5634606866d0e9a318c62884692a5a310c9459219106554b639285a32b12308433986791d3e317ca968a76ab1b551c913935318d20f9455f8c6707961d34631869d0cee314429295891886155c9458833226620a474f8585257a14cc610846502e20ff47dc84ff073e4fcc36582452b17096417a55898d3a168c6108e9f0d32030c42791fb0f86205c43484e322d21b44365841905be182415a87e50402181c63055719142226c41a884925163a7cab88c42ab0f149437c855722955616aba824d2ace1faaac1d35318d155ae237956a92d7093c8b046ad8d5a25aaac0c35f2aff046c1d38318a5171be42ab928aaa030c143949500a2c345841c35163875a458c8b0d1610e6154d697f81752a6a226aabec35f06020ed49804e39818638e2abdc03f007212ca982d305114155e61e7888caaef09cc978557587561812ab4c02702f9553e1e89560aa6711aca99532b89fe451a869d0d3106d4aae1d790b2a44f553c995851d16fa314429286ef162e0d7c18089ef0236489c3e6831907460ec492c8a76a44f1ca442492ab2795452e09781752296489c2c353a788ce4e9aab0c6950e7622b48998e9eaa8f1be4aa38bb2aaaf0e9c3778b16aa9f553c5d955558476086aaa7c51d16fa1be4aa3cc512a8b0f3c182872b0a4a54060bd887b0b16386e32586471c36224a995cc6726561d04634532b98ce1d34aa2487b879e0c140bd94428a3b31444f7887b0a4a2ecc99583cb07c2553c55f8c690d2e05d4379851d0e754cae62889ef0a4a4cac62185572ad22c5c08d8535104e212495f532b90f62eccaa3950114ee31444f785250dde2c5c08d83b12656555462f866b03d61d7c60695612aea3a7c610955708de19fca8087332ad555d6427884d235e20ac3e785dd2ae714d4ab2c717063d55861cd93fb28665592995d54710f62ecc3778b172a0229dc6288c692ac2168c3328c211d3e213c8d786ed2656317a43dd56918a2149439489ef162e05dc08d83a710f6161aab8c5a3184146ee32f82e1256a46ec8e5540181165002ab7c0e3232d55b63a38c68aad71a7c27f94e9089e12aaab4c6ef2a8d505e34a817307ae505c39d5429860609340f5838d28520c72ab3c0a3080a19ac8d7880f0f76463c24593bd0c12138c693556583fa558e0f583b11d1d55866318c6911522ecaa1ac173214a50d40cf51858dee148c2ab88572309557e90d93088a3b14742c354f38cd211a42e787270d2e093ca7987650e2221648c7555d909a1612aadc53523de1612aacc303074a221c0f5886aaaaf1d1c63153d9880a4f648c755558dda551aaa9c6750e6d55468558858aa8f551c633554d89c61b4aaa3c7412a8e5534634954f87c62ecaaa6c7412a9a31a2aa4c7a9109d229e0bd90910fda45943b088a72a9155361e58871157e3144127817b257a214c8b2838b075e27ba3d4c46b0f51551e3a687412a8d1f4e29283032a86046c385870d0a6a1f4c18c554b8e7e1aa42d255498e6218f4881554798d255168db8c62aa87149408d830302ee0e9c43d858b0c96191c70d838caa83195c14f553f89c612faa9ec679053954ee9919385079154e633c829eaa6f183495a487b86062134429876110561f3c8b2853506320e34387864910f554d642492bcaa67107c41f5531a156329aa97c0eb019554b62e79117109d4b5e1e992d6aa5743f416b4fff84aa3ffaa94c54126861b42a6ad09d29aa0de280ec15b20393e6e7cd8f13034e389aa23c80f235e173c334944723e9549e33484050cea1a84176896b257709542329375053e079404e93d525754f76334840508d21a7433a90f7109e46bc40793dd231d54969e6841708ae1b2a9eec60927b9544e395909d2a25060e0bb8182a9d313fca7493daaa4714748fc51438d42450a59cc6a11671548611b82f4a957174423594aaa6f301d49bc551f879646daa8ed3cb0f99546e1cb834aaa3305c40db5517a85222323f3c1730fcd5376a6e83a0aa2b0e5432d5513a9aa220a9edc67709fe4f6aa88d16d25794ea69d4928eaa1f390c79481a71f7d543627f950b88de12baa84c457082d541e0bd936eaa0b05cc7a255038332))))) (q (q (q (ReplayFast.packedGroup 6 0x2c8c81f811b076251cc540817126390c6e61f89fb04ea321c18d811b29e50c6e62e8275190e34ac3778c3f0a4a27ec39483bb04ea321cac78bbf295e2c8c18083b115021a0412c90e327961f34413831b0a6a07942ae912d054231a4079858f26b21e2a871c5cf2a2d34ae61f8c5d0a4a1ca41dd8275190e1c1c19890e3104e548c3778377164634ac9e5552384ea321c37794aea1c730fc2928275190e14d429b855d18d2163ca918c18877730fc4fd8275190e563c5df83a3077652bc591830126021f3462e85250e66438aa7ac0b9216a09941cf54ab804201c409353458e5247fc29492368fa30ec43e8526181462a0213ac27513f5438e37c870706620ddca5794f51645349e63d842d189d09d613a95708c77097c9304275ab1e2efc31d90e3183219b49a28a81076e1cc445191af101e1eec13a86f118e6463c61f4275a956182405182750bb21224245864b09c6349c9de4275814609d484d82df0c9655342435345983219b41dc93990cf209640b8934d03ca07d46398c5d268a30faa5ac52923f1438eac9958f177e438cac854ab8de231ca871ca81076e19bc871869f0d421a6c6168acb18f6092c3988c5d2956226a871ca81076e19bc33b850d27ce1b4487192eb08de317461687311136212474f8c3ea5d719dc8a150e3848a182454083b70cde19dc3928acb05ea1cc445191af10d2438c3f2865918f64fcc30d83fd296a31ca871c6090cee21a43f28c7b21c6186c32d8c2d18e6119497555938cee5644286863b2b1e2efc19893972b261b4417683f0ab270cc4ac78bbf29d64e5a31dcb23295e1be462e8301187e0ed439293010a4a1f343e78857114218ec91f55918e9e31a2ac7cd33030630faac6c6790d4209541768da90da230b4271850d183219b42338731114646bc4078487013a0a7437881e51a4a31caac4c80b10921622a64c677299156161d48b22aa6f19aca9b54ab8e5252aa9cfc193273d435613190d4800b08cc002550d8cee543295ac66b256951b601a946caaeb01cc31b47d18cd64ad40f587d0aae31d3464042b38cd20acaaabc3a70756297aa93c6ef1625548e20295178dda31caa89c6ed13e1540658d86ef18f153ce3778b22a95f0d7c59153e188ba146243cc5cf27c210143348878a8d31d4c64052afa7ce1472699cd33255e51a44f652af879e4aba99fc50d096212d49c3847129ae4f9a699d469162a4cfc69994690e9e51de3778c5aa67f51dc99f94aea9931434368533fa8d2167c4f68c41075e148c1e7933ea95f060ca348c5ca8ef1bbc62d94698df25512324c84d10a622148b286490719458e3379162a59b01e496654138de231c22a1c54329f92d66307860d16b10ace20282b2a783030c721532b8c3617b2933c07524cd42b623390ac8567139415952cd80e2146a957d5172ae149b618283cf24d94a0e1af8a9ca49b0f3ca804f8f860a3e3a90dcc730c2232021c3c24f070d4476014812496a70bb455e4a918cf21a84a094a598d3e1382435c695274d1f4e34f92ae815305dc054476b8cda53221f5c50d0f450e3e32a84b286331cac34b824f10dd060e18c874118b61d2463383d10df252bc0c191652b0a22d4626859d2499060e18c8741295e27e43a38c7f0e92319c0c183d10df20c14aba838f0ed64a0c53f824915920e9c33c86a105da2c846d4829b0d9a1b449e0924d03ca18242868c711162305c8d783ea8c0b486c39d447faa4656021f5c6690bb90c660c183d10df20c1418c87470e924b341f5955713dd0fae85386ef07d62c441d389e887d71bbc376838107d60e9c99389ed13e22794a9394f313850fae4e38b0d28d22c5218cc6ef0e0e0cc41bb81830e8e0f4439c838106322c741af83ed206d0c663a483191a6630ca18cc6750632060c383833106ee1bb41e88739060a0e048538605162229c423f8c07186a0d7c1c48f630cd221ac81b81e507d609549a646058306429c18c870706620ddc37683d10e720c1439583810c0a0d7c81b83eb14b21f4c4de89f12a4e279252cca7518a6549c605460594ae2c64586952728ed0c660c186ed0e920c143028319162e271c58890a714b10c663f487cf06be2d4c18c89f1023630d252cc6050fd209a452c8a9085ab095435082ed05a9060e0c193530e82060c1d183d12a264cac3a081830df2316c1e889f902ee4474ac2d165116a1fb43b085290e76190c2c55513a50652be62d817713f14cae3a081830df20c141d18c2b282e27e2926d5811855410e3a38c7e9a5b1a8416b464d85da19d46d4447f93d205dc61841838e92060c619874703060e8c1e887390df21c1c182872b07020cc4926830906be0ddc995868113d230c461c81770712459445a95811836140c6d482ed05020a3c1f58ab90696367469690430d2e093c603847f0c994cae184932aa49b1bbc5884b4f82ee4d720c1cb4f07461d041e886f9060a4d4c62d85252a2622b4ac08c2b13f2060c88ec59d189921e643c871124992d3e3778b4f0e8e315c37c872b163a550c4fa4b4f8dde2d3c383833106ee19d41d183d10e720c141c0932b223a36a4176828107d60d2ca3b835f1a5a52bc3f492831112270c0bb8abca95f1be4182872b0f9e2214ab8852513d951de58a89c7153a2c340bb824f0bc544761e886f928ee52bcab887cd211e42ac88e954f8c8a1ceaa57c9ed2a9e) (q (ReplayFast.packedGroup 6 0xdb4085832e90d71baca0491810cce0e0c34f9385227227dc5638bbb07aa481218cd0251c7a0aa480842a18dd631943758c3b0542213c18c476b83024d6412c829e86331bac60a90f718b10a864eb91af2812463c30492f903ca101440791810cce1c941c185cf0dd62714369886b18521a54233826b0ed6122453e8249013a19e417682a1158e0ee418c8bba90d71bac8d79409231e182497c8405101e46043338383237219e453e8a2b142e27da135c80f08ce09ac43549c589c6140c4e24a2b8c9609aa50bc3b72acd2786202866725e2518c398819103324dbc8f795a293af1bac60a430791620c1c45649c5982a532c61443078eba50248c086670e621d748d791810706502437583a3060e30ec60a89f725f24bfc1d781e514fa2eec33c939904b24d32183c6eb18760e0c3ae913323021bac4fb92ff075e29f45dd825906960c1c61448838dd63192410d4090dd64ddc30485db29364ba4192832920aa14c475c441d880a42b20bcd5ab0dd650242e7838323021c943338179083a30ec2358c651d3e213c42988170f3e46dc1e5882117760f9456380c3222e4a1453e85b72a324e62410c46b02f61e744fb44ef849e1ea220ec41d0dd6168c614441d89de220c20e88209107149437591812812199c0bd85870ec2229439883af13ed208627786eb14fa2eec0bc838328121bac12c8c651852312c1a58555246a305220ec6eb18764604a9a86eb13ed05e68c086eb0b4205e420e8ca919722a14a9a8a16883b05e43759409070646048db83cb0cce173cad58821177644dc61d8a7d158e092c20e4821a17229f20bcc6eb28120e0c8c085a102f2316461486790b5e1ce433386b118763a7c40e884f0eae0e8c8d788b9100a20847ff8ac690433a7c427881708d61c94061869923f60394a2384c3087a13ea40ed2171d3d10763928e9f109e1ea456341b5a886162a0bcc383236e0f2c2d0859f2812460433386eb02f244dc438881d036a32a46588bd32a8a2e420dac81d036a1e6c899841d296a333a40eccf519ae28cc5fa92ab173906d623581b502f61e745128a2b2a8a275a3cec3af218506d65f489e116de05d48504179870646dc1e585a10b3e50248c086670dd605e43ce8adf15ca27145768e9f02ea214c3b0879f114a06d4398812f07460ebc5548b4715611e761c191b7079650248c086670b9e1bac061881d10421e740db817b02ea2782410ca33240a2fd23cec79b22661e743928e9f0f52093c5ef481d81860e0c8db83cb0b3e1bac4548c4b103a1e6c899841d296a335a40ec1b7037204bc5ce817513ad107689983079d3e31620bccca9197232c450b8ad70a4a54d40ba92050b0e2a145e9885310421e7c8508b90820f030c09787050a4a1ca42e79235250e20dc419883b102e44cc441879f250a45a49ca8107060e06e4072843d083a05e43ac881d09f555163829544ab5b13fc237869f0cee1bc422784e105963ee2449c173257a214c3b091651166224c36e9308ab5318cc36955a38a4a101429b50d38cf20dec3684daf9b5e3faa275d0d30a8d0e0e8c083830dd60e163a18c7c87071bac1c18c29070a1bac63285a12b4d0e168c086eb0ea231f21c1c6eb18fa0e0c3758bbb2302568c1c294090cce1c942e786eb061225cc61d896f18b23a7c235884f222e29f49cb83cb09d627daad1c3832b4e1bac89b8bba870b1bac5634383a812460433387252b4e173c37586ef2b5213bcad585251d3e11ac0bd884f0ec222943988c7d0d1621bc1c183852886568c5c2859f0e0a312aad5c6eb18b156a63758c3b28124604ad483d3049e199c39285cf240a56acaa4d5491d3d56ae3758a32ab5350248c086672b4e1bacad495ab10e22bb2ad5ce9f0ec222944388731075e2712ad4c6eb10e22b7a8c0c6eb0dde320a2acc7010ab121fe43f90f689df1bac61d44eb82ea1a3474f80c3109e214ca9a91fb235e1f0c3cf86b50d7613bc27581b71a4a0ad40df9180ab4f1bac64255a5a31e46ac39855a3990656763a88c64aa6710148c786b50669504e84e875d25920e2aa04c6eb0de231bca0486f118695026a0987412a65083e303860127f2083c31b509987c24c8c192949a83e71b5c0f99098a5d34ba4a0481ceaa6754cca0986f12b395686362865aa7534ea474f559f909e205c8b4559d8e9e14743a68c7318da1a8c8b5959f0b42167c1e58ac118463114629869908d63a7c061883f109e213420c87c3106a181c945820116fe0adc454824f176954cea0986f12a661d046395533ab3a14743788c6b18a616842cf8c232a663112acfc871226e2ed46998b7eab3b1d3ca09559b8a9615e2accc4ed1d3e21fe90092848bc3178443f54138dde504aacbcc590c22314aacacc39186a184461d559380f201dc3188722aae34ff4368554d8c4e1b4a135c26b09114b6e87b884f101e11a4202866925b648d245fc8bf0c2d4f5e87b93d725f1548e07b82feaa2f0f0c7b854a788be529aa57c671014620229ffc2df0da12db6180888296d72db45b542b9846e078415c821496db10b45b653d1902e130a8c0c22123014f2e14493fe89e703b416584f3019d44b61478462a1c7058c09141218f060482695c0b9017642d49a19311004201c409392468777463c20293d086371a849f3427584ea321c377831b13f630fc1dd958f177e1c1c1988377295e) (ReplayFast.packedGroup 6 0x1d34a04866703b2060c3788c81183209e41d18329177e158454089fb0efe1ea22b0c18302f2040c378940903ca1d346408c1904f20ca4377826907890ca61d186770cce0ee4ab58c2d103a317213cc6f1030605e4081874d19021d3c28e8c1903ca19dc99f86eb06521e0c0bc810303060ca454086f10e9a32043a7851d1832079433b933f177e0eb413c856107de2b2c616934b07a638e213cc24d02060eb40bc874f0a3a060c3a68c81183214340f281d928121a84a6482df04f2228c90a4329830605e4081874d19021d3c28e94090cce07644fd8329177e1dfc1d787a9ab1a2b2a194c103030605e4378874d19021d3c28e8c1903ca19dc99f93bb0a1a09d45c481d90dd64c8c9cc8561159630b40618e3d1caa0ca432a869b0d7e12ac2888ba0865327ec05790e502fe124c0858e4b1b9a14c40ca83288f071e0c23193fd011a0e7a3c1c50d0cee532436986570caa1a6c1cf84ab0106116ca7245db8e4a552215ec3a3264507960f286ef0b3107960bc81030e9a060c64082bd03061e0c0f28c5c8a4f1a6c9fc41e5a812040c33381d91d3e213c8d785db07fa34940f288530f3e05e40c1874f0a3a0af42938811103a0e8c80f850d0cee1c942e7897f13f62b2c0ba83b701861ea45408249272e4e649fb90d307961eac9d886bf036e042c0ca8dce9023097c616827518ba20745c483a307c20e62293c667185a31744fd8bbf075e2072256c0c32b3e3a7a15ec17902061d3c28e874d03061bc423784fd19021a7c7dc834b0cee158415e8527089e12b22b0c5030d3e1bc42378fb9165219dc12284f30b3a138422785390ac11a5e2e786968bcb19e42f2480582e60e323d5cfd5160605fc898937c8f430a0c9fe4775813a4ed2309c525240d0c965df8273875e27ea0ecc3250206060c0bc940906121e843d589d3187e101429286670e4a184c384871110f214cc4168827105646bc407884911424be44f0833525e24dbc39881d901c209cc3ba81ec8f57183463d47a1830631723c1c18318591dfe1e992048eef060c61f4527a7e615821b6c74f255d0c9619286090a4e0db40bc81830de2486a2b0c65b095e521414190ca8a7301d487693f28a4f50240bc860d030631ea194ce11064f170472943258206060cac88178823b201445c41038dde060c643407fa81205e408184050cd2463c43088112996119c244882f08f61bc44eb93cd00fe047438a8329208e14dc192819920b90476a04918f10c220bc202866903061bbc29c81992b4a321a081c6db0e16481a03fd409080a1bc423d8669231e218440894cb13ae4f3469b8467091203848d78895105e216425b81790b9e0c2429392070a6e158438a9047064a0c9c82e8ff504e6215c081811d0f061ddc3d581d9014a21f403f8081205a456c72545278b5e05e41848527065214e438c907b02a204743bf87a1038e17047e1432982f21c54296904706523b3a4ebc4b720fe113c20a8417210a009403a84b9019639524e9c1831832220e6058179142e301c28e89d7110645ac2d08ba92812199c39281790b9e34cc0bd92bd109e1d844528731075e274c1f38c0509de2ad250bc9d70e9e05e24ebc6ef182d220e3778c17030630648b58c0702f2220c4a0c74f127b167c28e488387c60f946058c07110605e4a048c09128224f45b98ab50aae1d3c3a6851d020e224e2d08c0491070f2c8b58183183106760e080a1033920863778c7e87070f541ed8b6884f71bbc626427784f6037c13b426b8aba14720c1c1790dde0e0c3a38c7f0706060c3778bbd04d61a7c1c1888310420d2c7dc913904ca097c9fe95ad2a1920860bc94090dde305c9ec8c5a84d705e41c188830de650243778c2b0d2a09ac458873b216e4c241e58b8715924e5c84c889314fe27e463c8c170cd6028c202921d08ce4f52135c3830dde30ac44187272812173c8d788211592224c60b8669080a463c97c8609152209ac53f489384be0e0c0bc86ef18561a5444186f30cee450c62d84731d3e1d84459873b216e0f2c5c3922307420c94a684821870605e43778c2b11061bcca049309115a44cc4108a7f273205c49ca8c5a90431c9c2e7866b04961ea462d46978cd6445a1b6c69b27cd060e0bc874102f2060c3778b870dde05e4441836d112620d41c086f30e721a5c1f78821039e106491d8c4d18b645043f7869518552086377817906da1bcc63c868f10411a5e1b6869702f21bcc37788218fde316a34bc6ef02f2220c1b688930ffa0f5c31c868f0d2e1bbc63c88211591224e1eb86f30fd222bc39d86452122316a1b6c1790e821bbc1b68a7f075627e21b6c1790dde0e0c82186ef07060e8c0bc836d11061474379940913f2224c60b89d71592557c62d49d7880a19a433c8b3905da4aea449c5dd07ae2b24127889318b527163778c3c91071bbc1c18c3c90d70b7ca6443838e8205e21b6c74902f10a869918b8682f34604150874502f2569a183c3d307150a863758179190a0a848c086eb187629f462c953513ed0a86150830707061bac441836d07964e5c5dd83d5158e177635082ed29910db6375886b18521a5461d897112ea0e0c28686772812460433387250b9e316423595811d3e207436e86ff0df6213c1d18b8518ee46bc43789f70d360924956865b0da21b2ca0d8bbb08e60bc430486212732177403e817f03ca))) (q (ReplayFast.packedGroup 6 0x1a5c4274ae5a60a1cc256fc6290c5601f256bc69f009e012423791509567107c5db4ab18d46531a554c69f0ca2131c3654a858c3e180205ec67905da45d436880bd2a7d28ce5dc8bbd0e9a2eea50bc6832789278608d8dc6929b51d4851446d88da162a4a5c94b129a01f24ebc0b5017619e4a4249d382124a524e2c74b190925ee32c86532af5250682b8dad03323b2249ec3ab0146494c4474895845e508a15bc34720460ada3efc22f0fbd02a618180a8911f0eac931464582be4b9a15ad05d1d7e14c483442af856a191415742b18d260ac2442c8490dbe47e2441c11b1d9d21ae23594b52402130a42ec89b10924d7242bc30322c120a637e873a868b1c041a248238df61cea410c525110920461d3817724c9122e127928f216242420f3c1e72b010c1e1278306890b122c31e84848fb7228c8d792b48f0745ac10b476f8cd21cc238cc5cf0cd2119c3b845458c0e180c1fd8b2a85630f347c7820321620ac2131c2630741150ea4280b28a7336740c48fa686f34954949436d9c5e069c78d43458d22448a13dc11b06390916a19839e830719b491f417987ae1cea083c691083e17443b78379224e204c9f287ac820709d45c4407f868a060c29d810302f201fca0486f10dde09ec083851d0ea6491463f8c170d3a46dc33b85a516523ee423784ff06964cdc12282bb09c2113c29c932d2a190d163778c5b04f7040c0bc874f04f61472083c27b00fe041c43885a10206060c29181790aae502437783450d3a46dc45483cb27b20db4028854329920b7c2a28ac9049e05ec9d64545a9920b7c5db8ab3018615144278e9e8a8b1a643e18817056a49248b445438dde274c64f436d80fe1bbc2d0827b18550d1661585230aae014463c86a3068a4b7c42794b9177901463488050868b11ac39488710d464b7c63f85cf0cbe1a2c4378ac9049e2ef213dc10702f21d3413d94090cce01fc43885a102060d146138ac5103a215c1d18b4717710d16a048179020e1d3413d81030306199c03f88710b4222a41a28ab717561dfc4f343458d3a4f6433385230dee155c74f846b103a213c426883f074646bc415883510ba107ca28811106da1c64304854327ce304213dc27b2812199c03f887117622af43bf89ec84f701fc4548c56820f01fc2d08179020e1c943a6827b068a307c3ed8c5700fe44dc0c1810302f204bc2a2883b0f3e20dc43487c32812173c34e91b7157a0f2c0618699167606ec0b893990f0629d23edc10302f234cc5d8478384964e9c947886b10210d16083810302f209ec3a694090cce01fc2d08183025e4a2c9ec8837106620ec41191af226620a43ae87db111e3a7ca28873102220e8c1b68345184d0db61ad87131c2e0cba1a2c07f236e0f2c34e85a102f2060c37b81030aae50241a287190402182430693e70c06322a13dc179020e1d34a04866700fe168408181830a46155c29d85cf17061a7413d913716ea2dec55393d90bb61a645b9824b00a20db45308b810c42208213dc07f020e502433385a116ea2dec5b4817b08d61e744e8410780fe16842d78103030605e42ab94090dde25ec4bb8c2b04f62e1c3c183d9025e030c2a2883710761f0c3cf81bb02e2316c9cc810725c629fa410d39922522c0c87487f6902301fc4418c988a4f18443068c7483071bbc4108c4d00fe05e4081874f0a3a50242e7818310222084333874d0f5616841528b79189230746208e9f103a176c256884f0746092420c8869073e2cec6238b030a4d1ea63d48b82904301fc0bc8103128201fc4088183020605e4a0486ef112a20843a9893c912b168c15291b707d20a941848b871856316c3948e9f08d612b4427841910d21a5c59d950114fe149c58193989023060c081807f02f220444a0878290232aec89b87ab975e34cc5bc47a99a662ee23c1c10300fe05e43778ac9226e09ee5de8d33170d060e3d5827b00fe1e0c1f383e302f2040c0c1851d28122044620817902061ea428e4811902221f62cf8aba9023199c2e7859f1021215e33385cf065120461948bae8f5705e408181830a3a1e0c03f83e307ce09ec3d494090cce16845688bcd0efe283a3d4c59f00fd1e6e2cf8c4c86531cac194478384f601fc0bc8103030614742cf91b70e9a312213dc07f02f2040c0c1851d0b3e09ea0c1c1790e9e060a3bbc69d228d060ea3b807f02f25024377874f10e21ddc1f1897715922ef44bd81c503051dde03f81790ea61d3c37791b718fd060e61585a31899040e08181828ac314a40bd858a82071584a0489c50cce040c2e78bad18621ddc55c872506511dde2b08c3108d6040c5d6807f02f21aac0bd88710b3e1cfc5bb8c2f07961be418285290369158603f84e98b42306a0ecc1d90b150ca60bd846b09de1fac42781e586524b2a0e2c3d302f611ac13c81c50fd6213c0f243298dc6162a0e2c1c501861a6423583d3049e1cac2e787c3102e13bc34b928f056e4a1432f822309d2508a13cc17b08d642ec3cd9133213a07962c586e322e1040e081807f226e2ae2081c10300fe30c44f48c390306167c61788a9236e16840ba852916ee0f2c60d8587025e030c0ecc8530f3e06ea0c1c9c502f21d3c619410382f21d344e2407f8eee05e4a048279080a040c0ec918f10c220bc94f874f0a3a079403f8183185a1674627427983ca05e4081874f0a3a) (q (ReplayFast.packedGroup 6 0x1bdc9a2452d8236157476d44b3a846410418a8eb685f3238c034803d00da09a417081eb05f23f72186c61312fd0ace15991111d3d014637395a70dda238c0358069007601b40378051121a22f418686370a5a23fc2c786ef0966240447a82f911c2046caa48ea88a5b238c186890b120a2404308865f007600fc99783bb080a0634768430d91c6184c48789051d1e23fc9ee890080a3184c02889b913520c34747898b27ba2662186c0511352236c376803b007e01b40378c7d0c6e197c4cc830d0dde248c08d84b31316101423495a31da220b435a94ee89671a044718069007200f4036858f12f6513a186c05111b631f44cc806d00de1bb431b88e300d200f401f82f911de0b84186898b0b1e40d481685d91fb50c3601c803f1b250146a72861312fe1bbc3768051080a0c349ee891d11a10c362cf806d00de18dc202806b007600fc2bf84b3061a184446c898313450c36202803b007a00fc83e8ed11fee34e4296870b061a21e2259c03f123e246c2ab907c80a31bb4035806d00de264c31b859f0afe014448f89191236163c8fb405180da01bc37689930c6e00ec02889a3119e261c308820f8236163c76f405180de01ac2bf806d0dda264c31b88e30072005c00c803f0a46155c463867f0b1e4ccc259842f0caa083c4a2805112c5231e01d8989118e184476e49939d1e24fa48ec99300d600ec01f806f0b3e24742bf89a10236260e2ab8ecc8c272e444bc806b00d201b403786ef1226260c49f894b0dce25c41bf88c30dda2584202803b007e046c75787130e2a184c4aa4983930625a474786e72b213a3e2c78f0c93072e444bc87470dce25c2463c8c71305074e01e80391b0e00ec747806b00d2230c0e981931f19508e1879422a97700f401f94baab0b238c0348039007a01b43418259289f0bf414e51ab82365142542c69b15092e465c894e4973b19cc8d54b91973a2e4437589130dd21cb402f89610cee19e449f932b9242239a8dec8e311f146ae01e803f265545561808bdc9cf719b490b90f6918f231c08d8918924310148aa48d991b2046c490494f8cee017a471c8e30dce5394471894f12f22e748de86e900be239c4b08677127e101473d9155a52646ac84b4b3b8ce24552471c94f1722238a2f6c6730bd9238e4b8894f0de625e459d872700d601a4036806f00fe238c4a588e7289e255446195431271238e4a788e3237a561259dc9792b4a24fcad389712b5607ac4a7806b00d200ec01e806d00de252c461811b16763a62ad5c07f1225569e37689609677163c59d55a592f253944b886ed12c24f644aa559f8146046c6af5591967625c2ac6c2bf06a956163a38920923f247c3088920a427010c9095583a5ea45041098e6eaa3354642594f099d0e36040c68f4e915719b44554efb9f160c547d24e079e8e381c77d494f9e12253c4bf5567a81e161a4a7c06f00d601b4034894b00d601a400a801312aa253c0e988c302fe559cabdc6e70b29559e4ad81c3007600e4a67494f8d561cfc2cf83e507ce253c49c95451255533e74494cf1ea152de7e194b71d1155461d881772851552601d8039007a357c1378e98aa7f1a0c14e4d93880a028c6c951c1a3823f3aa8cc46f0a3d3c26784897eaa03355c74081891cd553760aa8eb29e133c24a6e94e580d601a4036806f129553764b8893910e234cc495544f877a513a931c66f24c519ee01e803f0cf617b43748634a9a3101484b54c78236398aa27c2550d02513aa5cc23b08aa17f4318542f80620104a17549b9596523e1eb8aaaa8ef01fc98d546380fe47c2a23c28324ad508e1898ec0a7d319a49f4540996421d0458f53f7851e0f22210c3f508414f9607181c6a46703b4919517981da483a2b2ca1d1442107c50644f5889213d48bc8564a7ab14f43b64b3d8a3a2cf29e9c6b7278b1c4c63e53b58e2231f29d6c59f03954e9e1d68730a74b1ac4318537d81e2095a9a9c0f102d607229a8c15d25cd3266025804f0aa11fd63fa8c98a65b127c2a053058cd24f4a919c2c324650b9e35d82e6a5d303843b352e382d2464a95dc28f05ed4abe62981eb14e94a560758256a5030e4c1e1526582f64a02931c24d22c1495611d8218a4a7494c1da83a71805494e52783a913c548ee1da89faa43b1c5454c520780f201ec1ba5205a132320285ccc81217231a28ddc323283146068cf8c868207040c6424273977e09cc64343cd977e0f345c45171a56a5544443515ba91e432a8a8d585177d451e03a850b016944c633395a490a30dcc428512383f60a7287fc23b042d0ba611780e305d1434e0e189faa1871c049a250b98ea2321a856c07500e618c284ccacb05c22a024e2c753138942462e381cca10b0c441898ff0a0e3499c82ac45d0a3d33866708c64817b1a8405e4ce9a1fe33a2821c24b237533ae5268b65023633aa811d0230b6e16d484350239f9a16c47e4501f96ce293c08d8cec9fff194c32b86cc9f1f321c640874d19090e163a0838499c314746704e398e92373a70bce172b06319270bce1719061d146424e17a6a64d426e7c51d18653676234846b180934de07b93a499af14746324ccf9d9241c4298906c996302740cf4ca9957a0b8453a4c9998c61d0c6334c8ba9ba0e6a5e6c02b042210c25d0c6e918e52e763a1896897231d044b84b3b8e92265e28e899695db) (ReplayFast.packedGroup 6 0x1ca427748e18e0a238246dc69f11b5240e1ef948e920319bc9d345458caa15120bcc69502f115663488558877719a41dd48ff8e9251a247cc3a5285123de077945c884310ec210422187c2560a062c221018911b6295846c8f9301fc3e442a38e4a0a8a47ac22928d923be04b817e91cf19dc99f48e3875650d2470c5292295236e23794e891b319dcab548d1860655fa467c7292a851ace39486b28003053400048cb86564f2a463c07f28e122f61a6922e85170a2c23148bb96ca33ac54c8a4d2ac6345a43bc3b70766273a2b3c567076e0ed452b4867875e49b2183c173060d215e7c28e53035a3cea416c1a31bc91fee0d581b31e011fc623e8fc28fa3493c87b4779a7761382279d47509e519ee864861f15221fea310c4df09b2196a30ec07f0791184e2a5927e8597446426f82ca8c1b030c34684c30982192c35d928e807719dc5428e151ac24a6c01d82b921da4fba28cc6231a810cfe8ec80cf0196147c28c80930d420cfa2f9c011294d159e3f889c68a5f00c407087688a5b0dc41a8450b8a8202d41499484897f01d40398634896717cc43384bc8903110c225907687830aac1549012861b38ac71082a71c850be606c80df1a950a7e0af90d083bf01fc43b406f8d020a6414f81df03f501b61a9877906a901a6008804b2351017e8378dad08fa41b201fd217220500f69429201272900ee33b869b0a161884365401180fe0042017ce01055a3e4a00bcd670027358c0d38d3c802300bc4bc803b127e00fc47388e311f2244c1d9803f00261824a5d88e300d201b400882fd061a00bc00b803d09660b844b0860b03d6258c7ec86a328a61cfc1e083e30429004e0088969237a004c01d8913002200bc036806f12f224fc01f88e7076622f433d861d0e9a25c201fc8e300d201b400882fd005e56141e1941e8027004c1e580110076244c01784b312f224fc33094bb12c20be44739585127200e6181803e8027238c47c801700da238c186916b042e01a400882fd0076004c02f80cd007200f425984bf05c224fc24088e6897f38b481582ad2005120639f8683236900fe1d4896a8077017c4a291bd0d32119c034806f0022017c23d851b0026238c0668913005e00ec01c803d007e14b40618e491a8e38646e48481062a12fc409875d0e6225e2296c4e7096700444b441d38cb212ba0e2c2e11691017e309805f12fd01ae8288ffb06263b7a02fc01112d2074c2d0875112b500663a892b6802b06ac0d98ef48023244c309897f00da01ac02f837f11c601a400a801700de074c39288f912e20044304801912c22e744a5821712c607144958355027a167c3a7895a838b1bd401d803f06020d7c9b58203201214bc74e401992e20044036806f0baa18cc0e289390d3a238c00b801900de1d3c454895b0b42159c9fc41c58cce238c47c83a9049e547c42b40118a5a25843338011127212cca8f86792ab2239a008c52d12c21a74471806b002a005c03681c512c646c4300821507c600441a941c591c623e400b806d0bde085c158892b06be0712259c69d003201bca8f84b30e9e258c4ad86010bdb16842b3c59f085d12ce47188f912ce093c296896100761a4c306917111ce199c2e787250fd646bc4378d2508ca12cc32d82811ffd14b601e803f0bd90ac61f1835083a700bc4bc405f805e25e4374896103a600bc02f867900d601a4036806f2656252a0e9c02f129e24fa0e2c2031fa100bead586e7005d014602885b10b6a3a12028ced50b6e3a1a017c1c5005e01440358039007a00fc03785830562074c18a8fe51fc23614298819911950ac6184806b00da0dfa0e9c05100d601bc2c181c500d200ec0368eb312e209ac4a541c5805e0c34028806b00d200ec01e806f061e0c443738583038a3a5c38a85b5133239e42aa93ad134900be37382b1005e0144296831303a514b6158802f00a201ac01d806f0b063af438a897085631b9c184802f00a21bb4035803b007200f401f806d12c2256c1bf89711b3640e47ef87530bb207ac4b484b311ce19d4a0f94270ace12bc81d847d127d07164cb89b0805f01fc00b806d11c600bc10b82b10a5a1b9c49c87d1061a168c47181c511f11f46036806b06fe005409e8354805f0c3429680510dda238c49c882d0b461f4448388e3005e23e2416c52d0dce0e8c0288939061a45ac1e585a5118e22ec41648c7861a1bb401c803f00de19fca86846f04c2132c25748c382f614a4ab348bb92aa24fc127846911761b8c2c648bb870e45b4234915e905b1bb44718909121a23d447b8903120a23fc2e7830310591f4649c81c580a21bb44ad802f92c225544a2802f11760712158c52d0dce0c3437688e3002e01b403782150562514c7618636856314b403686e707460c34376806f0c661f4433a869d0d9a0b7c47188f912c624e4495824f05611f46471806900da0bf429686e707460c343768039007a1f44340829d0cae33e23e8c97112c2149c45e452d80da01ac373837f061a238c00b852d25be0f8c35193de8a5b0ef437386ed0a5a25c44b089631186244c49588e70c1a0c041af87d08a5b01b44718017042a0ef46fe806b0dce0c3402886ed00d200ec00c806f0d4645ac9fc8603072218dc33a86d10cb64d3c448897112b6230c489852d129522f647188f912c2244c473904312d121e63089042905b)))) (q (q (ReplayFast.packedGroup 6 0x383272dc0dd01ca035c6a34e298ff63eea3c3c1550292396a3c2c7870f0a38a2755cf9d0d6a3e8a722ceab0d6a3a9a6e3ce451b8e36fa801c0dd01ae350a7fec97d0e86260272fce5f0e9a56727fbcc2b18f2156462d4fdf8d623f7a7f9cabd15762b0c2ac8ab69dd33ba44ae4fe5aa3214827f0ca7d05c22b1a7efcf8f070a1d1c6414fd19cb639fc0d38dc497bb052c5ee4f938d623e0e3fa90b89cbf319c3a98c829caf053c72f4dc19b82398c0d38e569ec3139c6104f4781b23832795c635156201f2786c1a71ddd3ba63a8897c9dbb09bc53c4ed58082377a768c0d901be34fa766c0ff02613b1e3a68a7c9237010c48d4e5f82a6051c7814e5d8292055c72f4e45834e06ac72e4de79d8e39140d48de69d8f069c0d58f2a9d8729dc1708abe9b8f06a46e34eb78a9e050a6dcc6bb1b713ace35d8ed89d5f0e0c5654d819b0206447a74e9d9d3a405c1148fe69d3b08ac1178fda9d2f3a5c74e82310446403274ece971ffa089c80c4e97844a08cc11790029d1f3e541128faa85830b0411bc2370429392666b8cde911738b40cb888a8b1b11a42c64e059c0a3d140d68ef89a9f063c0c88d4e9c5b4304a804df19dd23d1c0d38df09bb7376c0d881a5035e374a6edce07034606846ed4e1993b205ec4f6497f962e070c4e3494589c6251483a42b78406107c15b497193ea217e4f7875113f120a67a68f4b0b6215247a747d98a5248a4a5a4639877a429a2c2c67d0cb50c6e3a08e7b0fb2161442787610f86229445987312316485436e863f0cba18e418d897f18ed0c6e3a187450e5a1ce418d83850dd231b218dc31b182a0fae3748c0e86370c6c63783eb1c2d0c6e34d861f10be4f9c18d8a91157d16163ec87430a4a1d0474f92bd0b0a05c40bd81750c9618f432187311146226c3e1908f0dba20a485b8e191b3a309c6148c250cee217c4b84e198e5a27ac4f9859d0e72385c8e387f492e338644b88b8516ea2de48e38b809c332b1c55b8abb238e2b0a4b8d2f5176e25c45d547d987be0f5c1ee8e7b0e821cb439c8e191c2e0e145dd8b85158e305497a86a102e253243ec82ed14f93866374874307be0f5c1ee83cb1cf61ce470c889b10924af40b881751c9238b49798b689c930f7c4e14e2da5ea276270cc7312316386218dca6d14ee0c6c5284e198cba1cb46079177230e31b4560850d05da45123ecd2bd2216485215bc0c30d320d1c15b87d90c964f426fec14d0a7a15a2163c2c705861cfa6e4c15302ae056473f44d785020a4426b4d93804203226c5c0eb1b0b519c26d90dc859314f407f82c88af705ac2bd4d419bd63d040d38ee29a73139ca574d259fe641141898ec89a2f148c382929685b70b6c0834cf9823607ac74c4ca79f7e3b240c38f7897df04b480381a1034e37ea5f4c6bb243d2f760a881551cb12e8e2da89de945f3dfc2db8f4e93bf28bc4ef817517dd28be0b9817b145d2e7623786a509c12e460bd9511194d28de0e192bf02ea523442947d58faa09ea1c4c177074e43141c44a1389e2139450a4a03946e280c2738a1296df1c149a24b6b880a213c426880f10564bc40cc95a296cb2d9435d86b71f052d967ae86b51ec121ae20f886a969300dc01a80311b152b7ea328214953305d497642cd859a476432d4a2b823655424dcc821109926d606880cf004601cc10a49b189ce21fa4d6c12f03b126a630592b4934f06646bd49a58762046c05192ec93471ca48f149a1a6061cda110c6a704be0f8410992f5044243bc04882dc933301e4937499786062f724c9c41915092646136830f14ad262e33a869d0d95262624d840e814f5214053487d8086003421f921087a31aec07384fa87772af44c483d10baa0eec55a86ef153a429c55c86110b9e1ca44e1811b13160ef45558303230a21f24c5c5a1156e2a7452892b510b2212474f49898ea62afa1ddcac115721844997918f0776218441795a3031a270a1e8c74715950e0e1c18aa707a22aaa4c3d4512176065496b438b87aa4c1a1c4c17711661fb41c486e30715260e36e8c7692f74b845dc4971896e25c44bd497f8dd231aa4bdcb6f22822fa24b8c61f239e2daa411c6e717751b7634788228717559c1c586dd2a9d25bea56939492bf08d4a5e49538d3619d432d4949a20e13823fcc97112de254c3fc86e912bd1fe64bd8861105e1fe44a4497b806a00dc33385de82fb022c0be4979847e0dd24adc0350066256a4bbc6090ab125c64bb86e712dd25ae33892f092d319e48e180112371216e42d877a89bb189c26e49638e4a149491b8e9e92c30ebc18348f982e623e23fcc5250ff1256e41587cf0ff21b8c18e4955806a00dc2ef494f97520ea4586494b8e02107c348846b0a52456425e4945a10211f46d9493f829a054c730401180222b7a3e9c0110fa524e60088ba29133004444c432d80220cb21aec01106b924ae00891be92470044763491f8022460a48ec01123192206008888088ef004423b402d802200b203ec01100f9246e0a693d49233365c817847d2059244e4d689a7132215644da490f8d3a53aa486c09908f1086e10d927904761c8a485c6ab0d46085a3c1c8710f0513d60a6853d097213d21bcc3b506f11e760bb879c90431ca4410490987b24ac233dc67b0dad122e1e9848a84f30f4c13c49078cd2532a482c63f1455178637e85e089df) (q (ReplayFast.packedGroup 6 0xbdc165882d28de49fc01086e90e3e3cb4a2c502f8a4216e468a82c71db2525c81790d1016a00848d3882ca05f0b1c68a85210b7e16e42bb90511db2525c416946f205e40a2828d0f517dd40be01094568a4315e48178520a06b1cf432d45218af21ac4857852100a63454aa590070d620bf4a22887124fe20b2803c71b1bb934562e08d149e573c8c71d81ad1ed93bd616191189bd337a44fb4ee3a48e1aec5f74ed9a17241f47da4d999d562d940d08ed90d76366276cceab1dc61adc76c4ec18316061c7604db99f9e3e1c0c48dbc9b2b3f247c081891b6d16466ca86b71b710b1e16385911d6716e42bc42c78b2215e42d08eb30d623bd416391189deb15e42e085a121a201ec416946f23ba40d24a6c4d912993ace35885910b0215e42e090d100f61ac46ee84611e5605848c34e458b8249ca4ccc5c12701160622e85bf13321602704ce450d6e3aca6f4c74d13f137768c28ef48b2316440b390f48b231b9c2c848759c1237a40d181a11bb916462c885b90b82168443a900722320b0c8285089851e4d0a814c6bb0e3640a243ac5910b7216fc2e085a12112461c93f887110e9461e78b86bb1b223f22844c5910b721704803d089105916463588053215e552c803944523360bf4438927f0dce164441650078b26401a8c2c6bb2051431e0d18e54a00f1b9c68a86b1215e14848038fc917de3f4c3a889ee8a4311742905007a00e422693f92fd1c5940d617f82fd05220a04355865a9db33b645b2502f8dce166a814c6b520693bd681786b7211135066a08ef5034606846ea4ef59c0206b477a50078d763c5e78b928d1ebd3d7617b913707893ce67808e0d035a3d3276cc1a11e713a9e72286b91d6538fe6a794ce97df3e0476b81871f9120b68638bef105a401a3bccb651d563a9c0c386b71db10f060d78e3e861b0f04186877920513a9e7ae8ea7030e3e727e5ced71b6e06347c04eab9f963aaa8bbd1a322ee45028c1c3c9073d45de8d181a920ed450678281b31c2136467c081a11e6d35e681291411f41354e6bc8d911aa6065c7524d799f3235e40cc8e7ca2bf2c145888afb1a662c7a6c8c193032a364205bc08b016d074e32981d292e31ac45228970a17342e46d281891ee142e60c590b8a2b33b7c0c98dbca297452c7d04f3380863cca6b7c187032635ba804d0091b99452e6cb81931d5140ae8158fb6929727cc4f689e7129627aa016c265005945167e49065032e36da8a0c1971b2d1de6156900080b711bc02d844f0ef104fe0c78f508213042409f5101961a2c1454e8b11223e2c5286ecfd9062a0c447eb504d857e0bf24e5c32f1d6247044e54f2d8dd64132005c43d1e5a002c0d38e469dab010c76a50c9960606041dc81fa80f701ec86450d180ea01c42bf463588c218d4864c0770afd431e5f78ef09cc74de497b857e9c5b01fc1e1490b9df642220eec1dd121536261488d889be737cc7e44d4fa18e39d40c48d5e9117222c7168d4f2a06398a862cd6b032639a285dc9f7138e0d7c4e850b9832e35ca83ecd8303223d4283bcd65032639827dfcf051f7e06bc7a843c187820c326e3cdc703564022836c2a7055637fa835c3a7076a2ef282dc1931b65016e05780b100b53cc679890891e6e412c77d83392201414603f8c8b0785413687e8350a0770a0c149865aa07343249ba503788fa4172818c05b01693aee75d81871ed940b67e7906b032a3b7a815cf990d723ec280ac6512511370e3279540948b370c5228e889b874edc0cb81951abd29169cf8d8294731ac451c4a139f0e061c76f47878f0e370a501c6b11406284c27689fc947328e4522445388a610d22ffc18d1afd10bea2994fd085e17fa806c683096140260c98d4a9ff302540684ac19ff22c321ddc3bb158140161eb91aca00711dc2704fd99fb240541898ea484bb1aac12e4ffb87c60d4a78dc3b314c10d0678d9037068240127fccb2116261b5458a4fef9fde419c2ec905a96b32adc1708a6e93233fe4826899120612d5e3588b590c222d5a7f1cc6b188a308c4a58c529df7111c22090729d633bec73c8e7f061e3a0274ace951d623aec1898fee9d2b3ac4188830f1d293f7655a8ac90ede2b02758cfe31d620c5481d4e1f808e01140208e1e9ab30a2417b4037806600dc0188d589f473e8c7ee4ed5808e3b52796c43d08863cb26e1cdc31cb2052c73f4f31808e010c7984ee19dc251546374fa381c63e8a7eecfa301ce037c6bf4fc1830a11e2278c4ed09e230127adce131e0e06cc7e04481887a1202775cf5b045608cc7fd4ddb86720d048054dd19ba2376a770c6112861381e0d78f449be73e8435c8fce9bd337cc0d38eea8f0b038c3c24ddb9c0e376c6f481b31dc13d1e7a387848f0f053c3c34f8b845208bc7c54f4781ce3d1a7ddc22b04663f72217c3fb085d3d6e7f3822d20a1374e0218dd29df73bec18883131f193c6671881a91bad3c560208de49e2714a49264ee39f3a3d740d08f149b8337047ad81b31dc537060d881ad1e2536fe6df8dc09ba701046e94df19b9253726e1c151029e051c77b4dbf9b86068c0d08dbe9b8739640d68dc29ba3376c6f881ab035237426ccc6b51e3136566cc86b51b293e8e7d180dd01ca36527d1cd7901c23e7272dd0031c0203546bc4d3f9cb634fc7d14e299c52383269fc0e101b634fa7d1cd7f01aa) (ReplayFast.packedGroup 6 0x3dc2136c26d04e235d24b8cf5f0d723e1a278c4f118191e965ce87a49297118c522430f9d7e3ad41878e989293053c75a47f18fe2360a3fdc7fb1f91242e4fd874b13dd1fee76b81931b6d1ee601987b88ccb197c3328a788f6f37346a5818d1bf51e962379387129212d233ed19f268118d6085930a8bff284c7e7458584820dea2b5c0250825120616690a2865f417c23e8da685ff1494ab340138326004a103ced11cb5039627389e6816f43140c481871aa9014e0298e711ade3d32029c0531ade06246ad40538bfe3a12005c00b06fa014a035ce3b034e3c8a005c06b2776014c035808b001602dc2dc85a5040e4d640c090cb0d5244e205bc6b100a6002c072857900f64344a6186350b7e4b448b5926b0dda02dc24082ff0bce0cbc2b58e950d763a347ec456b963e1d3459044818c6a45ac93586a300f64b4424085e7030215ac9ba40b78d62039400586350d4645ac03d92d10af21684868805300d6022c05b867d0506161423c85451f8200ac1f190f88cfb0394a61805300d61ac4005863522d615e4935846100f64b4486880b70bce0cbc33e83cb0d4616fc4cc948302e24dd414d910904aa44049948e25210a0c547f340e580163acc0724787987a16063a68c3a81cb03942df805300161ac40c08ddd0ad744dc73144818d0643940c0406b80a601ac00585790b42060489b922088a70864438821680d701ac02980e50b7e16e489784b529be0394029912f0b7e01ac2dc84b5267603942d08053225e527ca7e85bf00d616e49c3818125be4e8c581800b1c8a1ac4376807b0432114c1f28e631bb9114e35882dd1cc637a42298df280d701ac0c0805288a716440c98e08851b280c229406b81ca16e42e085a10b5e1ac4005858100a6520c2a98b03225e527c14683e307260f943fb8a45244208746f486ed0e6e1bbc316868106ee01eca1f8e6303ee1e1c01b8e9700d50a360728053160616e42e085a10d62002c2c0948322d612042b586ed0c5a0a347708de68af745647e7456b8d6237a48d18dc7051a38a4230916f12e112068b5920f22f2488403988710d56097c9124453a0de1fec72840e58af2002e029800b030101aea7e8ed50f0a3aac8cb84811df62644035400b8e3e002a035c05b1fde3f8a02dc6b50d76409a005c71b00a6016c2df85b900d60394229807f226e49d439e8397094e016c2d0806b00a616e42df85c10b5e1c1ca41912f293e1fe4374878726961ac46ee93290ad63bac2bd800b0f6e065435a8ed68af73ac42bd4453872644bc39f933d038f1ba499d40e58e36014c02d85bf0b72114c035400b8016039406b8e5080173b540e391970f4a002c485457ba3822c62229d35901e63772035c71f00a601ac0c0428d9eb61ad4714406b851a1cf432b839900a6520c02d85c10b7e168414686ab24421a8c22987070ff216e437393870e7a15d438d870700fe1ba420b83a31a7e1e1c56086b11bba35647758d251e621ad4035428d80b6170402994830f0e16e42df85a10b5e154c358873f0dd21c6c2bd8a4503022c0c897913707c60e5ca4f933b24424fe401b84b51a7e3b544868ddd0cb60bdc1468eeb1396252c24091968af71cfc935805280b715ec02d86b100a611749c786a90e7e21541cb818092e31aec8a542b78ea22df213fc3d9056d016eabd90af04fe15ec02985a50d521ba402d808284ff014c13f857b839a014caa5926b0dce55ec4b8427fa15e4d62029d47700a509768b5887104b9014e796857b00a616e42df85c10b4209fc3588de10e7a01ec8688f391bd2429c33f86ed290a150c96890cb16ca1e2c70c4f39a1a201ec3588bef1dc61ad4731904d05fe0aec057828f094e40b481885450c69378679680530b4215ec9a585b90b7e170413f807b21a23744a378161292211646f04f2d80a615d413f85a10af616e42df85c10aa63cb479c946f24fe00a497e86e908264cf439f871b069e514c4a586b51c323e1a79cc0530b8216e42bd85a1269620b2796c6e70d622fbc77186b51e223c9e38d902c9e230a3c7ae47b785ee1c6c147902c8af709fc02985bf0b7212d422c85c11e1a1edc2bd4f0d896a19fc37684b108e2104a3dbc27f00a616fc2dc84b508b21edca3780291e0f1ba420947b780a609fc2df85b9270e1cfc2d085c10f6e3bd48c347b780a617042dc882c8af738fc6f440538af2014c22e86b1215e415426887b70af61b9c777c59510590bf634182870cb5014e02986b104fe15e485782fd1e0e1b9c7774f0785fe4e142d242fd8af21b9c35890af00a60bf4777c5791d4f165480347799d562d943bc81871d4d3a8e03f83be9d1b4374751830f1d193b460718ed09c4b3b5c35d8ea89bef06340c78da49bc34cf439f438f8c9e0e3a3c2c7851e8d36465de87511765345679c8d1503463c3268acdf7034237821e0c3c11dde37dc0d98f74878334541e08de09a2b06c40d68f26981b3d8460645219c263d4c0d68f06858f38947ac81ad1e2109fe16386b10a4216fc2dc827f0dda1cdc373868100f6434496882ff1bb909fe8178de90a4240bc2dc85bf1a2a09fc7c08fc91b2249fc97e8e1884ff345429085a10b7240bc796873d058e1ac48148ef5105a51bc80e927f0f0200a48ee8871287e1ba438d82f704fe272c35a90c71f0d3cb629085b90b7e345416386b10e7e193c32b86ab200e))) (q (ReplayFast.packedGroup 6 0x138c98250f98e822eea86ec7411829432661690c78e8230a2862c741158d42e67ef8c7ea15f1d0c62b509f8cce4a621c5c3a707150fee1fd890c8c9319242c542a38e0a0a8a323c3b50e620a8c44d864728f9425e2c98736a0fb1bac1e44359a4560d62838c3b1208541be30892b4a0bf107c2594fe9860619263958648816f02dc7f4505b8176432c7c593b1094e19dc7a9c08f095526464c88fc49d17097cac5426384c61b4273bce770316063c7454e779cee06547a9505598ca55b46314ec19ee63b047db50518d420bb4846438b87aa0e2c4445019875e3fb633087309d873b0c6314fe99cfe35ec0c68f429b0f361c23e8fec818f44140634df18ca21954365432f865e419a3ecc41f0fb136866d0901a9ab335646f88fe904524062826c6e70789394672f8e509c9f16dc7275031a66e19d434082f69fd708d472b8e869be308c46f84ee19dc231b42938c7c9aaf00cc0188d569fb308fc0fb4f4f80f201c428f4edd9d4e390c79481ad1ef13a9e7538dfb035e37926d7c5b51fb136866d78feb1dba3682720ce411f7a39047a781b11c1d40be025815f12460502814d1d90d8e1b041695027835606c47a85009ab1a0d4a4e2c61f21fd23fe4e288fea00f0f5c5d44fe39bbe0fba171c8f7004a07c2153c2a704460b8a780c5b11e013f662d88f4c9f83068c0d08dd89c833f047bb81a31c813f5e2db8f7e9f8306940d58df89d1b3a348a0950e9f7f1c8c37493cc8f4b04043d24fbb80ee4b9a220c44d0882420a7cbc0fb1f2d3e6e0a68f9a9f1703d47c585409f37056477b45178a2e293a7cbc50b20763e2e92b93729f13293c43b89c09eeb494c58583af16cd3d8607a93589ebb01d4aba4e559f9e39540d38f3c9eb7494c4e74f4ba28e505228bc517144d13c633784f094ab0edc52a4cd798661b9c66b4f478b9e1cac1819347212d3ce653c840514d93cce7828fc50a7a3f324cbc72b132d3cc67988c2f0aba312a3f9d3270fe6295a798c55b0aaa30ea796cc6713de3c8e1da8b169e231bac58b4a7f8ace27e453f83b116413c3e8348fb50b66419277fc07f0cf93bee27f834b27b6195c141908c9ddb01fc58b484b88d6212cac04eeb8dd62c82146c62905193b9633c913a9c771a7c27f8e3b1f711ea63d48c7c9da73bd490186d09da32ee40bb8c569d9b31f45c1835f16393b268048e109d674dcc3684dad9b1e3a840c98f9488bb3b247bc818d1b59098e34d845c805b043c131802d0741117622e95a88f531ea461c48ff91fe31f219fc0ef067d3ac634e908c9d5f05b48ab4ea7836206cc7784e978882111c83a4e959dca37b40d38f428c471a6c31186009cc7398c7df4e8d9d1a06a40d38e429d1b3ca40d58de49cc7398c0d481a11ef1398e77881a51e51397672e8fa101be360a72ec0e301ba365a22ec46108ba1b4a72dcb7506be2c3a728c01918fd0f6e1ed8e4d8df65582722cc3918da10146094e3b85a6138271cc5252ab525be0bb896e9c53018417a4e0b85e20bcc03e4df586060bfa68ac6510caa1b42520c3d71779280e35083ee9217123436847fb823650b23e2c6671039166e1e980388b07046c51b438ba13e0e2a2b9d18b0f8a1b7228bc9c1139e282c4908a4089e3199c53c4407804655a2146c627080e0042140c2810b46242c60642818ff613c42a5828d0ae6145c358947727da166c844890b24ce37d42c1829105020ef4355865b030251ac71f8a031a29242e373828c8b371ac428b828d09e21fec2b9867f0b36150c50944f18ff60a342b9851728ee4fb4485828f142613c2485c28d0a2e1ac43738df48ff71ccc14644f1921613c43fd4e01a6764cf26d3d1d328e9160e97b93790b0511c623884b0851b369c14640cd88e603322cdc6ab0b350a362ca851727da15cc358854b0b523c44700873f0d564e1c88c828c9c03165477a926b105937d6317926722ba160a238c4712939166e95d9386851b166ca3b917705191ab61e992648ae71ac428b845d28164e4c23785730d5a11746e04ddf85760b1432d46ad8c5e1ab497b4dc18dce160a2b9c6b10a2e11746d3940a879b37042b9438387060f347574ceb99d6382c77f81ad1e9533ae6758df5034e3bb2675c1a30342377a009c18700250bfe0bd82fe8e971d4c3a58cea8a2f145c6fec7330b2937c611682331d2e43f47eb4deb821a4c2a6e7cdcf18c9284e50984b48a2f145c6f58e5f0d621bb4a408ddc9bd7145c35890710b4630324e5c7071395379e0a78df09bc31ca4a764dd5887e37f22fbc7010bed371e0a38ecc9ab308bc7dd49898e424e0a11ac14f1cb907d622b898883bb08d40ee41f383ea07ca259c69109651f061ec87c08ae7389c6ea81af1bd500567cd80151baa06a47004517a8ee145c3738ea68ae340145c445178dce15c43588dc70dce01fc1e183c904b21ba42b993bf0d62369c9bf85170d060a748648d589b8f369c9c74903a936240c1e98bbe85fb521417e4da78b463e4a6bac047008239326b7c0471e65356e96d89e89ab338fc42f4ce19da63df40c68db2981b27145cecc651c723382560c339066e3c3a17ec2fd2195078e32c81e308ed284e37684591e1a53ea4e5c7470205035e06b80e31c5526667c58f8904563e5a4c8d05b1da525c64b88f8084e30e7c1f7413f84e204fc744818b1ce904fe1388195027d09c675f8fb5030e) (q (ReplayFast.packedGroup 6 0x147c3bc4f4ba7a617fa73ec3c30302073473e8e3f101a47c40388f4b28d607344164f4b839a060471f8129004247c4038880d167203244164e7d8d020a3c14383cd1cfa4234a428eb3098e3d2a6dac69d0cb535fe6bf8715208135fe3898711207916c66d190631b6a36bc2d88d7e9f4b0db47d24fad9dce069c6f74f698386030c70841a5835206947734f219f5a3c840d08f68a1cf0344a5580ce9d833b047e64f998da64e6c3684f598e2a05643ef4ea5a0ca11248344e678da21b4c6e4c69b0c65061e0c38dc90316065473341879f323a940c38f58886710cc52c50b9838638120bec10b02f9422e1a590729fd71aa42d18fea85030a0400540cda2321344066507f851e124a6d1cda31b0336040cb818b1ae141e61498e7f0e6d41ce8db85a8a0cf543423791071c75415663289df0e2a3d8a1e6c69d0d3e16a21e0c3cd0d760f02724c18118ca277c38a8f848ef3408c3bc8e48a043439c218500fa3863ee405a4feb852603cc9ad927b2075016e02d90670d6e40824b7c747163d110e6168acb18ba30fc4b78bbe8813110c20484fa9f3f11248bd92d09f3b3e7c2d88f9c9373173c4dc4fd795922b2c3a28abe9f672c7463e8c8118ae2ee48ab8c389f63163c33f94029f37046c1d892ec9cd339a49704f8f963e0e9c5dd4f8da5ee2c327a7c6d30da2115434d843091ff23fc82a406f8dda01bca2482989e871c542b44f4184b2495a784cc8316420d7c5c3438383f20e0a743cf8f070a42e272fc80d02524c6c8f880290e46154403c861f0861394672f8e5118c525be127896e86833a1c1a08f21067a403a30cc2d90c3135766ae8f089b6b16dc2da8db503123f5a785cf4f23e1146628c82149dbf194c8cc45198a320872760c1891b753aee53f82b49cff03cc73f4e8786820ce419b8f0a9d0347542a84e7fa5764d6a6edc5fd21fd35f68a99056892747c4094807129c50fe624983f89583376c5608f1e92933ad47d58195207d05566be8155129135f67d581511d11124692084910439029e07a80a69af731947608b169aab00cc0188d54934f1bcc37f8b848bd317a49ab89a69ad735ac6be8d7a9ad7062c0cb8d6a9cd339a40ca939c934f269c7d24d7d83223d0a6b4c15902a23af24ccc9991afa3e3413791da846b08d46b44d779d022c5a6a8cd511aed39f614382970cb539e67f08c7c95433afc81f9085154139ce6d292b71ee1063e81f8eb5031e3d9a738d0871dae14c483c4e659dbe422c298907e9cb32a9c9418ac68c33095430c829c887710ec21f907a99bf147466f4e578d0219fc85a4de7889210f48414dcb806600d473c4d699cae3fac0a68e588e2f1c5ca704d5d9ad235740c48e729ad3064c0c38d709aa335a46a881891cc935a60c981871ad1372673e8f4094bf39c473f4619a58a18640fc4a559bce37246e546258c4a297c52a415782ae3e6a6d1cfb31b463dba066d50b019a12ba6e5cfa902a205547434d499a92372c7074eb9887e11148394dd9808601046ec4e859f5a3da40c38eb89b97064c6e54e81874e2eca0a7c14f1d02054c7d9414f82ae053c75e4e7f9d763ec24d3c9a71cfd368e0c48da29cd339a40c58e7e9cfb063c73e4d7f832235fa738ce85031606547384e859e9a063c7424ec186be2df273bce771d812cf659e8c64a6072eec1af8b68a5ef30541af8b72a5e711243b64e5b9cb630a2970cf631d5a061c7d252d1889215a2550c2b506322a825afcb5f18f94aee079944727614ade0c68ebe894b058c87a42098d3a19dc09f888b092a1294a4282090eee1b4431593f320760bd2958d1bd10992b360c68eda87170e2c5e046f58dea233a1c5cc9507162b3294cc74918754a5e76d8fcd032636ea4dcc9b91d3d41ae051837894ab0ebc52a4b67980e028c53847f3a64e1fcc5824b099952315a534d06b160a0ebc590462594be18945844a5f87620e9c1da8a6890ef2d9c43b83b514bd4a360c38dcca36b46d464352898e0a4554aae527f982649e63a38c14a30f461c6054af595ea309a939c5290a4a30ba937cb1118760d7c5bb518794ea2c548c38c30a4cb295c08d8a7085c30b8455c524f817252ac05d52299dc215ea912cfa11ebe06246cb52159f5651ec75a52119d6a3eac0c98d9ea35346a461d4d9b9056568a2f4cd9b0bd23e92900d433148947de71f83932345478e3a18ac4a39f0edc53e51c1805610ca8dfcb1516f60d7c62c477591422294415879525de067c1fe877490bb21740c151bd8e0a45528dac3b5164546c662b91178e9a316216dc41f05b521ce125846b0e52445c36d86df10e6560288bc46b0e5247e423f884f0db2445a8d6c661190145061da8b128cdf19bc88b4e39883e45023eac3b10fa933d648384e3253512c6286867709612d9e5b383b11535332608d8e388f5730bc3d58c4a97332e646648d3319e945de5bd9177186146a63a38c38a3370eec562518d85c22aea1ddc3bb158d461e3af8c52a30b1bb45da51779a6631628b7c53522d31c3c4684fe9874e3fa28aec74718751f562e781eb0fa9456603f8a9ca2af1bcc4674af98dce1d1c62c441d8b9e107257ac74718512bc697b835c94bb2be4578874715e918961d383ab14b9083610686250c05451e6038d3316e545061a282ad22d144ee36f86d90dc21922882c74118b1440620286a10cf20bb454886d10c12) (ReplayFast.packedGroup 6 0xd0472b806f034a1cdc0e6808b27760e4c89683bd0106477c03a807300e223fc25f825d1b82408c00a41a586820694aa944a98d3a3aca1a0c3411ca10de61cb90348683014429c930b021a2c0c2cb8495095205c404e806f079a4bac9d895152252495c1cb8a7f00e650f41a9821506822df45308afb170e070c1bc45399ca214e40e6805100de15bc70b869d1152156c1bb90231e5a35ec81f456f8a720734028806f27764fd470b869d115244dc1bb855b0ade118c7f589491af6396c7b48e588adf1b4484686772169156e8ef8f6104b24dca29cce5100de141c1ca8051225a0f2414b8eb30d3a385a283ce5100a20f245b28e16897f04340bf426d9f7a3ddc0c48daa80a30144037853907360144283880d039a14e46e8826d00de394447f878b22d644dc97e82f70ab6439c0ed87350d52134485184bf1b3114e60e6850704da0144037856f1db2394498d81db0f1623fc6d192fb27220ddc17b85390e2a29f458f8fe107624b1a2b7c26d00a201bc2b7878b0b620f8c1f287330ab70bdc1bb81cd26ce156c91245b184da23fa2b7c26d1ca1141e028826d039a38fc44587331ca112366e18299202a44240fd42cb8cb618847fc426d891a01bc28391370ade19d4165856f00a201bc3c5848d101a141c4548377226e073424f8d7b038616c49d786ed217207f498d91f124de36049dc855d1a8209b453e45b1891a203402881cd0ade1ccc416456f80de01442b786530cf2460a2b7c48d00de141c89b856f0597439c16584d11dbe18822b7c48d101a01440e68eee891b0734028888b1c7e1ccc037850711520ddc0e68051016e35ec4458e3f0b6244dc34e83c904b243940e191bf0b2e05d41a5927b091a11cc72d80d100a620a425c8efc8a0f0144037850724ba01bc2838051073e096432b865325ea0734445931b1b4620349d785e91a9a2e7436683551e62376c2a845399ad6551a28ec5391ec9141e283856f00a201bc28e91f100ee01c474583a08bd34bd49dc91f08a0f15bc28e85a9101a385c33a805100de073434f84f30a0e097c8518dd08a3b147470b45b18e6a44f22b7c06f0722385c33a85a90d3e196c26a85a70a3a203498d85508a3b073402887331c7d13ce34f865b098e1b4224fce95093e380c0d68ef6893f068c0d08dd685771344901405189e6127c037805124ea16a447f86ed0cea425c237950d089e38ea028c4f3093e1bb415d8b03039a01bc1cb80510a3a44dc5a383772866164c2f48b271af63b3417b87531fc2354a2adcec31d9a147e3a98fe08a3b23fc028c06f072e13cc24f86ed05762c0c0e68171079a19d447790970cb6042c593834b08ca12342d4898b0da222a489b93b906ee15bc2f48d7b24de46fc72d805102361ca495e926516322bb454e44f38b2a0aea24fc2bb0e66127a1acc35906a5005617b8ec30029127e72882bb0b2e01bc1c9839521150aee0e6920100de069415d839311fe0734376916b286611de3169228857706947284099813205fa0d2c06f072646dc0d2867500de0e4c1ca81cd1faa2c0c1e685a92a2a188423b810d1d190696037839320e60f2433c806f1c2e1a7404b817f021a0e4c1ca81cd0c423a320abc6bf0d8a23ba037c06f0302055c0d281cd077e124c09f932d14be215435d86b5030e34d473b41a5857601bc0ab8675079a069215dc06f02ae0efc0c081cd0926165409f4267a5763b7a0d2d4851f1655c20abc06f077e1fcc0c081cd11164c6c6d181571ca247c4a0c862f258e1bb482a8779290e16d47db4157834a19d4358806f077e07340c0888b1db24c6c6d1880d0fe643043768d4d23e204a40ab807900ee01c401480270042104c0ff8b49093e16c42da88911df23ebc0218445079a425c32d950d04ce41cc06582bb040e2664963449f98ca2cf428e8bdb19ba23e454441a580de0efc0e681810b2a3b620c5cf21034a381c77c406f80de2e8c3408e49101a147c0c081cd212e1cdc37692cf093e4c6c6a691f100f213cca438d7f13be35dc2ad85a50aa210c43518e7f031636bc517418b83163aac768455b839a060428f8ba30d021cdc0379097093e392498d8d4d23e21bb4279948713be35dc6bf85a31f1e1d4c2ad49dfa0c6277c6328f630e263dca6bfcba300de1a0428f8737212e127c47f84f38d020f3473f908c84b7008c00d802104b61f4a037c51f039a0604724931b1b462e8c340880d212e1bb40378d4d23e204a403c80770052009c20981fb164e509ca4481d309e61b246bf8d6b0e2a3e3a6bfcd7f217231925d1c1810a3e392453481cd0b2a4c6c7da8f71174641a2724ce7d0d02147c0c081cd027e222c84b86ed015e127c24a8a5f1e16392442a86bb0d6a061c73b90790d4618b2785c5a911fe1a7c81d900e9cfb147c0c081cd111604fc2cb8495093e385c7288e49879a40ec7584cdf9ca22d9633c869d26b603d4a0d451f87861ccc28f455b98fa31246318ed10ab628ba42ac1cd18fa337c9598c39163a3b44a6347798d6e4ed228fc3c30d0206040e686ed1cfa147c98d91f10252506403c8071290e00a4209877920fe0a1c42a902313be31945b28cde90ab21542678f0a8ef34d9c7f290231c91147e73e83c30dda1a040c081cd1c7e0a3c14392470a3e029c5f786bb18fa337c2db8ed11ea1147e0e6924711fe1a8c354862d1e96485484a943d2876)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4414204818b0ae51b8e3788c228ae71d0461d831b076a01fca04431f9962542a177c3af1761062e183831f030216742cc8409159a19dc03f8a690786062c6a086a127ce532495d82ef1116214472f431f860e16742cc84090e86076c33b86e9253601fc5c78cdd063e0ed458a431f8b3a1d0c0ed86e90cee4a6c66e831f19160f2c629857318a90c7e3a181db0dd219dc94d8c310b3a05c48978cd106b62c546298c550236199c8c586fb15ca228444d86e30f9e423c3ba831f261253245a992ae99bb33741d183b526462c3c54e8b1b16220f7c7264cdd863633743b088a5231630d266ec17517d7503460d4b8f97d633745c74beb8cee4a6c8978cd1240e104c5f54cd3821a1542668c67725361c8c31494d717d710c42a8810d095d2f6e0ba858696972ddc9528c1a8813102464345e18cee4a6a204c5990bc20c1c62e8fdf0b3a11ec2d78175187e149495e9535109e21344298761102e20ac3cb88a5190230b454085dd15964a14256807f236a2c8c8c5811b25de066c1fa81c10811178662e81750dd230fc95e8761114a01fc8da918b18e512be04c930b095d0c1e2cc85e1060e2d2c62d8b4b0b5a11bc0ba8fdf190631fc62686f3283a1d844599309159230f497590510aae060477f83c51edd2d2e2d691050e861d0463e869f0e8230ec18d8d67227235fa183c5ad190e31747ef8beb10a61d848b288a525fe320434f8a810bba44e413983068bc316642d685e10cee3ee434f929b2576419a2f0c5990bc22f6c6438c5b0dd629045a5868918fd2f6e5ed8acda15e1d0c5668175217a47cc5dc4bdb98ba09cc5f58761114a46b439845e18dd633440ed8c5b190e16b40ba8bdb2a76313434485e107be2b22668ccd119a63172668ccd119a71d0c0ed4cd183b6334444d884917d705d45f54cd18cc248fc5914beba57a50746694b4b82ea17846688beb16960c0c1d382fe9cfb0f3c9554e77914a4062270c69f0ca619642704e698ca6195c365496b814625aa72bc3f10741381e09491f10052381a66ed05127323372270c2d309c1392685b8b869c0f01e42074dd78d3a167c33c8e070d9509fe349841f04fe04bc1018dd69c0f18242f44dd78dc613aa6e0c1ab1e3936be7fb8c4c892319e48728545092236ae015802308f125ce4b9917e9b4f2de45bd85591701368e4ec958f13a136664fc88f913f521ce34a83df10e50a861d1859d20a230ac77f92a50541360603f91b48d9f19cc36748ab82ea22aa6bfd1cf190535de2ab945102223572183cacb060e2efa6b5c3df158d359e1d790f899b305d466c4d1399ca463c689418b87860fbc481818a9aa7009c0364d4187da40140c5c18b28963a1269ad18b181d337e6df853110e933761f88c8a971f0f2492e4ad3971e21c45694cd99e923d3423e8d6685b71c0416d4c4f8d1e17825f4d0bd10cd2f6e3448743170e316c62683dd02ea17825d1caff04062d425cecc4f18ba47fc60c4a35949e282c51a89e31eb6534c4554b6ba26e270a5a4d119167b03b46d34af19a662742576cc3b02362c7a063c0bb268601cc0634acd875e2ee2544c3dd170d29ce8c68a72818f525c05c80bb03f2008c0634a61a282313252fc3d713b129261ee89d0947b0a4c9a14a3b87aa2762517c3dd154d281e1eb8bac93bf156c4fd49a1987e21f661e87431871146660c8c170e86304a11bc2370a31124611b8490830f0ae40c343f98d922bc2047c08f07f10836353820c81cf039c5f4414d829a21f2275c70109d513d606d84f4923710fc48d494b929604fa4ccc66916d50b2621f82c89293281c2028a3c92170ebc5dd48f98e8227da42ac3ad24c520a65118a3b080a28123bcc54f028112ce23384b28e6b0fc492c45e993da27cc4f5855913cd16c649d8917075225f22b7ccd9195633942ac8cd08ab727d43a189f88a730c347f9451f803a018c092451d81e64aec4eb45078d3a3e6225fc17502e62ec2254d2030d560b3439f44958dde0052136c26d0e2a1472206c69d0cee0b4c165d25b05950f3668a8a5885a7136434f84d105a61b421cdcc291a662eaa1a0c6bf2b410a0633b890b0cb5099e339867726d22924369425d88923ae20f0c1891b1d061e32981e10a3101be6dd8acd1f09014603f801580a20e6c12e806f002a099c3c58493039a04fc9968a5f25f60ddc734939124ea1cf40d282f71d9a1aec0c341a58cea0692133c25d07360054028806f0502268499688ff29ea0e7c32b8266850301bc00a878b073509761cd805100de0ef4249825d073601bc1de801500a24bf489b8341079a014499681cd05ee076c1408dcf03861d4c7f08f9c879b0bdc1bb81cd242a35ec766851f248d0d0633a869d0682539a12ec39b00de0ef402888ff0cea0f3412e85a8879b0f34a73439b80a212542498051073612549968a7f081a00540378e1725f60ddc0e693bb1cd235ec85c861320c5125670b840d07360054028806f2632096439e93b119bd0e6e24a840d002a01bc0288e1707361cf472884a901e63d041cf44a98cee3acc36882591f1512560288015081a385c0e6813f19be493a206c50700a20f2414b828f00de096470b84a91ca10d0634e86771f16150c368425d8cee1a7c2a18fb8802b01440378341002a1ccc12e8e5724ea425c24a837884bb01441a0801511fe103472b83cd034b39fc368401580a2) (ReplayFast.packedGroup 6 0x240433b869d299227447bf84b907fa26f4a0d851d10e203346fc42bd93ce3a7c4299165109e21a440b82bd10e21bac177916b079627644e18967138d0bbe4f589f313b2270c4e38e3912cd0af64f589d12a8a2762157c59f0b420af46f481db0d3a1ddca64860905be27a44f38e9f109e1f0c4f385e922d62dac1e584ad0186492415742bd8b3e07cc2cf8b6b13d20af474f8699095a030c427841923f61f0c25789eb083e27ca15ec5a113cd02f608e89f9023a166417789e9057a23e429289df0cee4a6c18389e713b227cc2358e9f0d2a1bec427876108fe205c45283cb147624044e180bd13790af62cc811d05de27a447c855b060e19dc94d852513e61bec4f3847f14920f7c4e182bd06350c1e2ce81ba85df04744fd42a393824a4c4e741bb8cee16b40dd846f06961a7c7dc8e3b0f464aec22781d2837719dc2d690670d3e4aec7dc418b8ba21b94484411d823a316c2cc818b023a0a8c0c0859f0b4230c40dd82ef081a21c4183869d299246dc16f851d07962ec40b994130f7e310455e8961049e1fa4947882b1aee32e2206cb7b09f610320ddc18b0b32047415181810b0221c437583c303760c1e5d88abd060e315a2c0c11d16f6062c08e82a30b3e30c462084fb9cfa2ec2206cb9917c90a8e08e8c5b031615cc2cc818b023a0a8c5bd91370b42307c2cf8c3109f61a74a64840d0a3a31040978abd018616042ab8c588b03378ca258d4889f7445c0ed42a396f6168489b8c1f0b3e30c415186770d3a46dc3bb929b29920f2c30482df04122b8c9548cf28413082462a42a38b3e30c40ed86611882148c3748c530b9e0a8c03f8b148413345c89087ac837719dc34e929b29920824a258d4d1aa604a208ec18b023a13ec2c081bb0b4221c42cf8c8302ea1bc442991650f3e21344158c3d177a30ac5648987189916060c5811d09f615ce1f190d507c6167c43892fd22d639bc1ac8fbb042d13ee0dd81750b42167c378884d106a31346418c3d100e2e1a0ddc1750b42167c378885322ca06ec375887103e629a456492d7177907ce43892df25fa0f8c3518b031cde48ac3ba41bb8b4205d437888530f3e167c0dd9137189a2e1c9398bbd0e0a49320ddc175189a2b245c38c2b01860f6488d411d8316166408e859f037607cc0c0817524e613ec34e94c9236e21c42d082df0a3a0f2c2c3884d10a620ac8b285730b0211ac35a83af23da18fc3ce46b5977635dc5d74581956e25845d54573975a306c55c83af091513ee939817510e2161c429876122ca2294519896120322b120ddc59f03750e6e1cd8b74837707cc0dd8175281a214c8b2884d105606043d584fb0d3a532428e85731aee2eec4338b848ae72eb44338b7689f705d4a068761114a1ea480c8a3283e707cc0ba84fb281a1d8445283e3236e2d1c0ed83a31fd913ee1f191b70b4230a43a68c2683e7167c0ba81bb281a21343e781f318962de4617957d00fe2c4a0f9c175281a213c43481f30cee1a743bb94c90c1214743d6869d02ea5034429879f109a20d441584b709f615cc8b5913707963b4c2c08b85154e155ca2880c3022235222c0c52902ea561c98a803d158d15ce63b8807170113ee5bb8c37025e45ac89b83cb253a2ae20f9c175281a1d84452884d106a076c330923f09f61a8c89b87872a6a2074763874d074609648948b1f276207cca1344fb8b021d345c28d1718ed06ee2d08c1d02ea5074426883516ea30a44038c1a823b05d40c587390b3211ec2d787070b3e06ec0c086eb14d20f0c7a28f6d1ede070422492730b0e1d8445287310cc21d5c08e84fa8377167c89b81bb25be0f8c97e86a321aa39bc1ac8fbb0f0506ee2cf85a102ea15cca06884f0f86205c37180c3250a486420c81bb095f00ec351916b0c0e076c1e582010d760aba0ddc175281a214c3cf80c3109e1f0c2cf84af03b61a748db877729920f2c30482df03760abc6d3812f0406311a257c175281a49cc4278817250a030c2578c4716f21aec35a87c0895f50344278817250a214c3cf884d106a1dfc2578b808dc705d4a068761114a213489b87e50076076c330927315761b8c55347e5a26e1f940ed87770c123fca3f2c175281a213c5618abb0eff1984235872905b515ce89b8175156e15cc0ed86770eee4a6c304877f195e2e3465187e523424af23bfc175283a213c4348b750fca30922b9d1370ae6307433081750a5250744268761114a2dd4371c835226e04bc38285470e6210641d18b9f0fed15ce55b8c1d02ea5074427876110d222945ba8661247e309458788970dc512be1ec93148813046c76243078cc21dfa150c41f0959062e0c58c5b095e062c20483070b3205d46418c3d0de64af4429876122ca22cc3a3930918fe2b242b98bbd054247ca2b9c74718fe4bac2378c2b254a2e1c2ee861d264512be0c58c5b0316102418384af02ea1674378885322ca29045de80a91dd512be2cc818b02ea1024183859d0de21d8445988530f2e2134415884f102e14ec2d7807f18561a5423592a5170e2c842b983cb07be322c61e8ac90a4a046c977932307fa0e8c1e4819b0d0606ac25784c3027249f22b9c1750e0e560436e86db10a2046c977853518f215cc1108ac890a321f42f08ce48eeb43fc39146f1a81a4af46554573888a11ac25680c307ea10940ec87ff107a37520c5c4090316)) (q (ReplayFast.packedGroup 6 0xe2c1f581a529322134415858f0cea0eac2cf81810dce1eac13c8d7717090eae34e8b652a5109e6a4c885322ca34cc42d926c834b05dc33a869d0b3e06041d585a110e246dc60d8ab91da649cc2dd83cb049e09e406181a50b1a065c69e43ab8b3e49cc5a7885322ca1bbc1d543eb8b3e2eb41f585a110e24f745d58aab175e16ec5da84ad0f462aca1f5cbad0b3e05d49b7884d106a2ebc5b4928b10450e2e1c589ed0716163c605838b03022ec40b983eb0b4221c462b8c1f157a198c3458467049e1bbc58a83a706062e4c3998d2287d70e2c5d886e722ed0e2e2c7838b13ca0e2c4f489d902f6541c42991650dde0fac43889c3049e0f4c904911f13990fae3738af113ed0e2e2c786ef07162ea46038b0d074e0c0c1f58871156a0f4c17f43eb9752167c5b9954518110e2e37783eb066216844388175090a14949b7884d10a620ac3e7879722ca0e2c243811b074e0c0c4ad92ef11a23fa429a92d7063a4bb40cd840104561c3c47d80a121f5121e58e8b0f13622a721c5cbab071621fc555448582ea11a45888bad1872306c55c83a70cc644ec19443eb8dde167c939817526ba2134429882b22ca0eac1f586e722be1eac8d5954517090fae5b48baf2b0e208a1d5cb1116ee55e45d6438b9756139c5dc43898f0e163c1c489ed0f161bbc3b843898f0e09b489b83891386167c2b9858f0dde27944f489c713a227ac1ec812f0e0a43dc42687d725ca219a1c4c78704da163c1c491370ae6167c0ba87290f161bbc93983ab071612145868b7318120c04ac38705182a1f541f5448582ea11a49b7884f101e2cec37386ed10022dfcac38c44875749cc0ba8729157230bc5388c0716ce2c445bb941d0e0a092c2348671101221343b084e322aa1a4c4c58c350c3630da1c4c38913da163c1c489e913ea27945b585a11362279a1c4c58f0f161bbc3b8838902ea163c377838b07561bbc2928b0d0dce30542c3884d105646ac2cf8c08875714940ba80a30b42076c69c8f9b161d0e2e292878b0dde29b43e0936e871305d42c7878b187229c460384692b1244ac274426d8f0e1814243826d13da1e1c302848704da1bbc4ec817b13f60f5c4f48525257a1b9c4e3830328861bcc4fb426d8712060462e838b176230c41eb81730dde2c5408d83a7060622343f487ed0f9e1e54468819f06b602743738c590de609b4a0b83ef0c9a307a1c5c58f0712317433a864318622ec453a8c0b07ae05cc0c086b1214a028c338824d127a1fac47183ab101e1eec019853112ae4ef484d8489090a08a442143898b1e05d43f2838b257a214c8b286ef0712401c5d4888d16190e260ba92bd10a6459423486db07ae0e248f98999100f1bb458c46db82ea4af4426882b160a046cad191848c871bbc3f943ab9ae2525ca948a031c810e2e0ba858f07561bbc3218bdb0b121b6c2328469113e2ce41c5464390a6459458892d317590eae0ba880717822a0c85283ab0fda1d845ed85890db6190c3f7480782ea11a42c4885322ca281c5d6888f14e11f962c78c190dde30fc292817526de213441587cf0dce2c8c08d8535177e32148b48fe8890f1e1c2c7848713da27a44f2878b0dde43dc4e3884f235e26f4a6895128c830c0432047c7938e26f4a6889f0890f1e1c24388068ee31bb48c344878c0a1e1c3b884870b1e1f1c292878b0dde2f6c427884d235e20ac3e78a6d0dce2c3408d83b10a6a30543768c0f03d6559495a47c78b1e11a4292878b0dde05d45ed884f109a214c407882b0f2e1f1c59d896b0dda2c641d8883e8f8f14945ed87c1909a20ac37687e4890f1e1c2c78c0718621e1c2c7878b08d21bbc33a81750b12213c3b091af101e22cc58886e714e2028c338848709c630ec37993091572450c6f88609256a1efe3768c348ee3163c3df89fa8d27174434987708f7f1e2c3778c3f18ba30645918a8102ea2692302c7870f8e1efc3e08a5f0f0e163c4fa89ed13ca27a434486050de6219a3e0c7bf0f822be462b47c1897e163c43e8c13180e2ea480392bd10a61d1c8b287c101521bac586487d897e11a42c4885322ca1b9c43e86ef1f6521f63a38bbb23e6216e3778f8e8f7f27ec2c78c190dce30fc62e8c85177e1494a83884d10561f3c37787bf16451f1e3e3878710b627d43a388678dce27da42dc9fb0f8f1e1c3e3858f10b630623c5c3bd0f15216e2c786e724fd214656293231705201e2c787330dda1e2c37791868f8f1f1c3c38733100d20fe3f292d52859201e2c786e7100e1e2e5cf868104b21e2c9a6945b0ed701cc11e876a900f46a437686ef03b61d1c400cc6f14fa1d7c58f47e594ae3ce497747c78f0e317461f86ed00fe43dc426882b1646046cad18c728f8332445e38c9b0a4a05d41eb858710a61bbc8b2888d165d1efe467811b22dd1ea608e8c888f3b44bc48647878b7602f23c1c12f170d1dfe42d918e8eeb1c0482f46f193ca27444f489e713e21b8e9529113120d1ad630f8a908b033a2c9f744fb845e1f1c1b442d1a4060b3616882cc895f283c50689d52166276a206c10d23d248bc40042efa4c2306215ec0ef241d0abe58e83b5063504760ba940c819b0f645c440bd823a27b408e89f9017a04742cc85a10b3e0abc4f482bd1bd216842cf89e913ce3a7c3b088a5109a20ac235818113d638644fb89d913ea34cc2ab883f253e) (q (ReplayFast.packedGroup 6 0x14c0e386290a1a178433b80f10b7a167413884ab23aa08240e442718c2a0a34104c15d217d06ee095850d037619dc28685e1086e082477d88da841304ac2d641578e36071a095c50d038e18ac029869d299203cc0ab812b00c618a48ad8fd50a3a0a0c2e684a728ee0bd44624157a36e1a74a64805301e60b7c1e58677290a16842cf808f038e182428685e10dce06f42de85c126fa01fc865854320a20a0c81d83e9094e11941cf817102ae306c15a85e918560ed45874157906a055c138820915b64aa466a4271a7d6214c3cf90a082af055c15a8a6113d5055e56c92a91995014e04781c70c4e14342f086e70e0e239c138815700a616f428680bd15ae147c21a88cd1182235c46a88c911be0f6c4e144358a1a012469f804b046a2b5c23d86b10b5e16b47ea853b0ae9014e047850d0bc2071c0ab955504e2189c47386290e0e1fe433b86e708f61ac42d7869d0b3e168416585bd086a34fc70f80bd0096018c28f8fd5046a01fca0888c51aba014c6a880b7089208948be415784e2071c31388e7011e182428685e10dce17740ab91b70b3e44dc2d083cb0b7a060477f83c5017a147c489888b09e212bc466881d11a9055e35094c904e2071c31388e70a1a1b9c23d86b10b5e1c1c18385bd017a012c024801d0a3e08d469f8157118a35740298f9f0a7616b2138c1c70c4e1dda047c271011e071c313850d0dce1f9c3bb80bc8fcf16f404781c70c52189c286867708e11dde2dc88e68aeb35747cf8052811f09c404742f58a1a19dc99e813f0a865322047c1c70dce1434047871b017b02f42e6412b8dce24ac48f80bc811f071c314862b0a1a1784078812b011e53247dc869d04e201f4491815d06aa43fc5e690bf0b5909c60e3871d04e104ae07885dd1ad9023e0e386bf05be03c40de86290c56182428685e10dce01fc38d871d27ee04ac138807d05ea14740ae903b1df60d4c1aa806d23aa023c1e58201173e2c0c85f85ad0aea29a46eb4575856a15bc2ba87e7112e1ddc56d47e7976e2f5c5ec855917951dde44b87e7194915d603f89c313b227245068699124109c6025804d06a9071e28686771be2269425589d50a1a37c44d284b10dce52c40e389db00fe4fdc07986770d961a8432b87770aea0bd4043952104e214b22bad4b10a1a37c44d284b101e6071c178891f0ae926fe4df89f893b7071ca58850d1be2269425880f30cee12ac36589db0dd201fc50182f1123e1c8c0b488389407141420980252981276e2868df1134a19dc25589d580ce007c7834575a1ae1c8a0e3c50d1be2269433b84ab0b9a15d400f81c68aeb52c428689a50b9a15dc2ba8e0b1be212c433b84ab0dd22736209802527f926962dc8723134a018c0b481a4934b16e4a58850d134a0bcc4e681c9193206924e6cb290a1a1ddc2d649bf8752271a4d2d4b10cee1b2c35089a50dce1c8c05e82431c51269669b920c93330f741e78bbe930f534c5fc496b8b6e3c0a243c12f090d25863828f1283cb05ec23581e492b715b4005495789960a1249ece7f257628f2490d1252162259a484c3bd214e1e2a210c43d08fa4944210466f8e4a19ba3c3c5bd0b721e1a056c2f3015a14546e1941a920f3a7c8888906920306942e648fb849a0c0c1d28b9088b7163c28694c90dda239c99e86d30d36535c22d80250c6601cc86548e393ba238c50f48f98cea429c2c794c90dda150c47348e3939245c44df438386064b2a1abc3570705190e3218efe817307f401180b891a32b248f188d0913f227c52e48d195e61d0c565489f870a2bcc3a68af6912f0ebc0bb8f70805f41b4017488fa9a6278c0ba8bf890ff1d0461d487da81246d238fc71f06a5216e00589f490871cb44ef483f8b72069241acda716e91f9673d87e50c7e199c8f68bc49047467c27887e49013317473d8c1890030ea458a47e59cf61cc4273c4e711351f5633c90e48cfb0fa4828867c8f830fa41d1919f0cf20bb459c8481207254b2302c60514ad1dc61d48b688e670e8c78d867904b247d45bf470f906a14943878b131636345c587470f8e4a4a4462391bd18d51b6e1f49051233d198e2928c171642190487b464d8cda199c64b4605961e2a7434b8b188b37414459c91d922e916366058a75162a248462945879cf619b487b884f101e2a0463984052aee4f5a274cabd0b362c52273c8491d3e3012150cc09180a2ad41508c1089130c040c541ef81861f0c40b92850d7607ba243c6f925c912160bd830307521cc401f889b0c9654c21f5c3df15690e2e3e88d1883171c140c543899b4627da13cc9fb04db27d43a389f6834b06944f681a50f0e09b41c48c3104f20e2c2cf81810dce31040b986750d3a45dc62c85a110e2155c8db8c1f157a3b4c0618df884f30e245d881a58f0e163c0d289e50f0e09b41c4838b034a06042c786750756167c4ec817b13d2541c426882b0dce27dc4f58557253e35c42dd847d1efd06963c3826d07120e2c0c081a50b1e167c5d481770cea1a7413c86e707d6168443891b7180a2ad47698c09182a030c2ab8df887d7163c8a38c1484f3163c60341a58f0e09b41c4838b07d60694a4c885322ca2134415884f0f86163c33a83ab0d3a167c0c082790b4221c48db93dd0b760f2c36880a905be12142438d772a4d121e56392a71851121637486eb163109e63c3826d0712) (ReplayFast.packedGroup 6 0x1ba43f240398022014c62e91b70b420f2c095805718122d146568be50cda119c3748303007233c442a8ae322022a3202bc3cb0e4a148c6058bb1162a19b4400830321664a8c27480571142226ca3090ab110e2e6c35a8a6280af0cc4438815b2546228c450889b101e205c855807d179e2ab437484670d32030c5f884c32262106420f860900ae2eda03ec66d0a461c941818039110e51845698a5315d21ba433c8cf500f9056e5e18acf0dd2193401c412b915246dc1f285a10d3a0044029812b0c3e385437481870b1a19e42488513085d04ae62087250a4604ac5bd8c5509122af2095caa317462cd45a88aff0d32107c09784ea815b0cbc7f785d91b0d01f65528add15ce121455740118ada0044391807d0b8605a48c986d280fb15b464c807d1201026e338887280fb026c2ce807d0ada004464c872306b601fc374805309c6144c28a8923015a04ac234815b18362d2c5888b77115e22b437f83dd06021f5c8998819068606b4a06415b8a4a43dc427880f066a1014a16864116fd04ae4918c1f1862314c3718b7a815b1b9c62d856d00221c8c64c85130a2a248c04d807f0dce014c61e8663170d026e2b68c99015a026c28a8900815b15b437380530a2604aa04dc59d00fa15b40088c990e4601fc37386e90b3e248c0d285cd09c6026c6868ced1a32241c663409b987e31742c38e7b15220e8c39a915080fb167c0298c190ada004464c807f0e461b9c374859f00a601f42ce80ad0da63ffc28985151246069404d855102b60fc40678e8c82b7248c7ff86d30d422a440ad81c71c2a082415e93391cc508268b9882d24be29fc99441c792ae009401580cb2625056e11c820d05ae255c01288f68137057c14f8779027648c4a5186230042026c06583a102af0fc448782d6815b01f42b6801119321c8c3738053048602b40af8899025502b6008856d0aa201f42ce8c990e46014c0ad8e15085210ac05690df02ae1454814892305724fbc1fd8dd0815b00442b685510b3a1c8c37380530256090c28a80ad1d160fec23c83a1004615320adc0110ada1544391824300fa167403f86e70dd2014c04d8157098a02b20abc56d0dce014c095c5990b9902b628a858080fb15b4008872325c601f204dc09b238a327464f8c9316622f2429286fb0d1e48e204dc94f180e302c04bc4e71a6901f600885c30da50046008805318161b9c0088053182e014c2ce807d0022187c04b8c0713ca301474f8761182222cca9a86fb2b0229b482883ea812f014c2ce80110dd2025c04d8c8f13fe462c88587a88137025c18d807c812f01fc00880530746025c4a7407d80a6167c60c80118dce055c095861f0c5218ac374859f0ada014c2cc859d002238b404d85cd00fa1b1435f80f71d16464c32d815d1d0101f61d186290c56187c76f807d01d602b433c907c815b16640ad8761114a345430f8609228602b41e590d51fba2714186415b88d243dc2c4817513d102b64278761235e229445992a31a2602b436e838a815b33b436e8ce480fb01f403f815d0792154433c8431004a00ac05a91228137014c716859d0c561ba428a86c90d861af403f935b07920964872829d1b5607ea008c0530b3215b42ce86e90c52105c09587070c3e1fe42cf853b0b5e02b40c0801101361734a97815b0d8a464c0ae855123aa3f8c76e415b9dbe056c07895391dfe06ee82e94f120c9056e76f86290c561c1c03e807f21ae02d40a2815d123254e417c93cf1dfe3a746ec90691d4a002204dc0ad025600440c080530b32167431586e90b3e138c28a88990b8601fc06580b51db228d40ad882c80230084011818100a616643748629082e18ac304859f0ada004428a86c90d861af42e1807f26b63b640fd8129146a0a6452f88e31dfe0ad2008c56d0b3a187c3148025086204ac2e682090c5218ac008881f232603ac68a8edf013502b602985990dd218a420b812b0c5615b45cf80970b9a071c01081bb27561c740ae926900fe00448c9932303f603ac05689c514fe2a820e3c56d0b3a18a430f8271038d06ee2b6859d0c52187c01284310aa1025e5cf80530c56145436486c30d7a01fc9ad848d0376099404b839e837715b402985990b3a18a430f8271038e170c76c80530b321ba42cf81bb0a2d071e2b6862b0b9a071c07b8e8b073d09c6897817f0862334a0e3cedf073d06ee095856d0b3a18a4315861f0dd2014c27185151132170c065815b0aa210c4897882c82b704dc378415780a61ba431484170c3e167c2ce81570b7a1b9c8e48c5d1862315460f8c530cd21bec2e8869508ce18248c7840510b24c1484788310eca1b743bd85f504920f2c25c82011c964c3444e86c51679055e095856d12021674314861f0c121ba42cf856d09c61b9c8e481570aa210648ea93a10492056c0dd8d051a1a340465e86910cda10720ddc1bb19661dfc65a41bb88ce1a5425e881522ce449c38c877b19f9056e66a8cdb194a1bec25941578b7604ac3158899028a15b431485150d7a1b0c36480530dd2105c38387f90a7616bc38e854f02b64d6c6188e5d219e443c117815713224a5c023843b0011055e46994b7219e038c8cb843b080241d2095c56d1931023e33b846f0d3e3ee4a42903b27f9014e02993bb02ae04ac047850d0dce06ec05e801b00c23f54865905100960fc46e841bb8376)))) (q (q (ReplayFast.packedGroup 6 0x10ee37986fd189510d614393a2839f0a1c9b940b187ae2eea057c0b10b5202c40e7843513f61b9c377858f015e10ec0c0943708862c2c5f1811b1ce9110e6428b23187e317437a8c7a815f02c40e7843513f606042c786ef0dce1ac485386ed0c5a02bc22185ac815f38fc05780b3248e1adc2ff4443a89651dc8f881290aa201e491644358d621a041de825926461abc5cf807f0dda2c9c9d88736839f073c4fd86ef048e18e45df42478dce00520e7d4f3016227ec35883a70dce1bb42d68435039e091c2a79494886b0e042218381120510ae3588434816310ac3738c0d214e3ec4340846f01620bf435280af016613f42c786e70d621bb43168ddc887705d44c344358dce23fa215cc190e8e1b9c60a442996ae2c7a20ed2bd0b120fee2348c0687f3169c2d4854f14b10fae077848087d305ec18183a9281e4faa1edc69d0fa90f162c7850d11f2116c786865708c60e8215cc0631f310a861a584ff011e0ae40e9401380260a8205ec01301790ede0098786834b004c0d2436f802620fa1aec013200509d600983f8805b004c01641e38026382a0e5c01303c5049e0098968816f004c2f9406780261f4a032c0131271018e009889880c3004c40f404f80260d72025c013125501260098922803f004c48e401d8026220200dcf412745005e00b85b51e01005e4b58f348027231400980510026005c373843a802702dc0098017009e018c009c049003a012c7ea882d0b7216ec46280610036007c033858f016a103c28f8d5d1b7e337c009899519b22612031c0b71ff9013e24489b6809b38fc52283931d19007603180610391005e030801700c6072200bcfd5009a2314030801b0092012c00e804f1ba2019405a898f06de23cc05189af02ea005a032c04d009e049c4d9801d126e014c13a89ba809f049c00e8065009e24cc0e580530e8224d20e5c01d009e01240258dd100ca2314497836f11ca0edc4558930809f0194396844f0dfe01240258dd1079601940278ad700a6251c3a089ab2ac2266a027c065003a01240258dd10796006c03080b506de013c3a0804d0396263400884290b59013e0328741009d0dbe026845507e1013e462804f11e223ac542801102ea23b462788e88397019402688c50096028c20e8959025e05d46b14127809a0fec032401d803a01342158064803b41641e58063003a23141b78127009601241f4804d1b7e072c494811b133d072e4b280650e5a231436e88ad0eba113c02989170306250a026c0650e5a23140318061016e072c0288fd5009a10d41b783eb12760f0c2d89504809b02dc1f5806300c2072c55883c507b601321f5c8c5038625721e2c0b700c6231403081cb00ca1cb402591b700920f9422a8eff078a42e44ae43db87d6259205bc5a10b3e2ac403080630392006c00e817f07b625944a8841f128d01360268049009611e2032c97d0dde3f54032806300c20724024804b1ba101963738063009a012c032837f06aa231400a890f0cea018400e801b003e019c47c80b5081e23bc032806306fe0074462812700c20724024804b016e38fc9378cdf0b723572244c7391ffa25b223ccef31bfe06b479f445584aa0bb435091d0889f25f43a2895c88773ba44b6420d8296083221ac3e320b11076396842b12a2004420e895c885726043a0897486df0134025836e88532b5c4a1441d92fa0fee3a2898087d724b410188fc85871a84161436f86de0d521f4c04f009a1a6c30343db809e01240258cea8723437460c438b90fe30fa1a3c9f71216320a1a1c79b18cd0cd63a78bba865f1d3c5c242f988de1a0c32d42f596262de41af8c4a85d729a44fc8a6905ae0ea44ec42d794d2271a161c67920a22a4459c82ed1ac20bac22f88908573113c27042a18b7a20fa14fc80d0aa10a366378b1906be2dfa138c9fb0e9227da132c2c32061096e0ba8c50846f0434934420d844a0cf49094209889205643b441c788aa376c2fe91c0830f134419f41218cf2096a084c0ff26e20c4c090407d8b9e2dba02bc675228500e600880530072015c03e86e902122ccc5a68b5d08d247fc2c38e7b109e19e41d1915104b24d8a084c6e90a4a0044029869d236e168445483cb0fca253c8fe884f101e0424271942d0669042641186790d964a6c5898b1b12ee2c3a04bc515283501f602b80390e5a00440298b23236e16843748109012e145403e867c821339ec59287c51659025e34e809700fb0f9403e8b25153e12b44c982a0812f208c36d83e90d6a1f0203ec52523fa213c234869d0e4a0f9430283a30cf2439403e802b121a4eba03ec52523fa213c4268469074619e412c823726c638543878b0080af00e4008805700fa46dc2d086e9012e39ec0ad81091769056e87b884d10564f5c18a95a2821343dc42687d7109e203c8d78e7b08d20f2c1f288a90e660c043878a851c2a10641008347157612b460e40978dd246dc2d0801100a6042404b869d129e0ecc1f288a914da1244150410980a6168437491b70022144c28a85c30b7616fc084894f07660f9453682a10cf2096430f842e821354241e587e507ca22a415d812b205e04240a18723056a47741c893a0825720b41c9932880fb014c60c803908d200440298e7b074645441d98b9d1502213c33c8259235e203c8fa8ba080af014c1d488090702014c8db85a10796) (q (ReplayFast.packedGroup 6 0x2bc3089071150100fe5918c3f006a175401f80a5022e044c081862d25ea4c8ca1983a313f63b8410789fb0b0631a208bc035007e19fc052845504be1a9c32d8473022e044c08141178d4e097c1f0821321dd044e373803e814b02945df403f9646029461f8525006a044c6008c030cbe223c08b868313c6494c08d923f249600fc51b88a507fa11ac5fe879517aa13f418f41179806197c292872914d6460494983eb007e2284304860b08d62edc5ea9377085a2dc48de8bec82272c8c61f80350226321c3338117033a05d44ef419d8a4a067450d811b247e0ed49258a371142229401f83fd197e20ac3ca84650a6a067c0cd91290aa602740de81a5071d0676235923b007d045e643866702262c8c61f819d02e2075c08b8a8683af05c433381eb07664a4c1f5803f11462284304846b235e1f3c66289a919864ddc128419d987e321c333811316464bd40ce873111421f3c0eb81eb03da09465ca830104f6286a0f6cb23187e321c333819d1039075e333819d103a2a1a0cec3b31501045e9ca8761114a045a089cb23187e149401a85cf0e524e14089819d1a3a2a6c5d3830103ae346c4d49191268d075e9c28a9b0a4a1ca40eb884d257e293a0ebc7fd237a4ad4a7c8cfa833b1ca461f85251646044c01a819d2526228445191af03ae0fac3048b89237a349a0ebc9a925222e920cec4550cba4e142928729152e299408b88a1237a2a3c2ce87511525045e91f82a2822754ec01a40a5987e05ec0eb80a5139e270452583030cd60e94126819d071a1fac37391af20de2932052c1d702f630fc2929557014a044c181811b1456045c3e688270dce4c0490e85348227075c5b180a52aae0e041df8035187e429c3738b550e9628da052c1d72aae30fc1c0818102f6044c1e380a503d3004c7b841d7870206040bd8c3f006a27ec0eb8f7502260f0c0528f711646046c1cd8e6a83af3204373842a833b12145274117909242aca50819c82270e047ba92bf146e1d846748e77203d02965aa8d0f1a22197c2424035987e30642028525006a075c05289e325de223ca548826814b306420284690a4a12440eb82590226213c4268761235e20ac45292f9010a14dc18a876f014a293a089d0f7183102961de868126c500d623c81d70226176408b8827006a325450580858a4a4bba01ac117104e202c23c81130bb2075c0f485d7006a0c0c248826908d230fc29292f125de568c0f685330906038418a844d11ba1d9c3b9944d014a02142f14117987e075c08b884921ed045e8558849192a282c408864b0339044e257864b0226212408b8c951416067629294da822f4f5c61f4113895e0944129863f03ae0c0c23c88590f261f3425e85df12aa4be420183ff144e26740bb83a7063a0c5c08b811304661d640ce875a895f075c2578525180e289c0bb88110fda1d848f244af895e075c42c84bd25f2289c5a7916d102112f63e68303192a282c1d3827a895f075c85588111416075c855881127ae289a248c9fb03ae306461f875f150111e660c8c3f080a14940eb918f10c220bc97789fa840b08143d9852e87d71f6c94941d79666075c1f541ed8a4a1014ad181530a65075e2d78669168610142348925124e43dc3e8923527ae213c426822d089a203c415848325e2568c07081530ece01743d3886d03ae1acc27c8de127b2185a0ebc1d7120a07b21f5cb5516864b6c59943c5a4f2306204dc6ef00af0fac61c86e70922026c24886e700ae3a4423c8c3112120f146038b11187627a49398a7123ce1904427876116ee46bc45993091572088461b95370f7d0f162c786ed11b216b202bc9e90dce124402b809ba53230ca02bc6e7092219d423c8c31121212bc1bb926f01361a8402b88f92a5216748ee81290026026491e409b87e2167404d8c0711f2116c28283c4895f242437384911862167425780130dda554c04d8c07096723e422d850d11ce141499e856b0165026e5388ab90136306a257c6a100ae4bd447c879c892330fc23cc6e708f112269dc919288f30fac6188c3913d21bb461a84792aa61206009801488f3173c58888a916ee0c049378c3b0e520e8c1de801514e2167c96092732a390fae1f583bd0d021cdc37783eb0dce27a43c5858f0029113e12c934d173e1dac0fd43fb858a0fc21f5c7bf07d630fc23c8c3318621bbc89b865f0baa173c358872914e22ae4346824b0dce5654588844f208621641d18765214e0fea170c2e114e111e6373875318751156237863a889f29c495a8b1087d71b9c8ae42a1854216a21cdd31b286e0692159c6270d9d056e15986e905660e6c373873900fe2eb45de803917622ed487b884f101e46bc73d815b2a662c1a1cdcbb305661ba45da8bb125b62eb219acd911771099633a826507d61b42159cbbb056621c45b489d9175a561c5d842b390e20cd42278baf177a168c6e786ed05662eb403f839a85672fd45e98bdf05662ffa1cdc47b08aa499c9f0837717622da41cd8b051d3e1be4272835f06022134697882088ab0ddc2ae8bb116d20e6c5828e9f0df20d7c180884d1a62208219ac335089f167c5d74335866a2eca221c175283910ae0578103015e10ac34486b1139623fc85389a717760e8c3f7917688571ac431c88fe815f10ac31c842b0dde1b9c23d80af0e8e25bc8ae90a701622eec62c83a31be9) (ReplayFast.packedGroup 6 0xcf4822414783c23e5206fc08101be015209dcf9103123632088cd6503123c1206fd44b1cc5020694a805580aa38fc088812d01d6072493b816b00de02041048e3e810338fc07581c902d601bc0e685c31f96112486b923d00aa16bc0a28f43108a05d43e5813b188238fc0e680eb21ae07240b587230b863f2c91e808100aa0444096833908ba0cf493b83310b3e16742a883f11dea09ec152938d1b1e037c11782e68277015471f80eb039205ac03790d7247a1c540ba8c58825b39840c68d648103015471f80eb2872072486b81cd02d648f42d7806f0e2a04ec0c68d65010236cc00691a51ba9020671f80eb01021174a1c8055027606346b28df721ae48f40e4816b00de1c540a280bf24ee04b49c6822f06d21f743c48dc70a76362a09dce3f01d607240b5806f028a49dca1c80551cc2041409d8131001a14ec0a3413b80aa357c0c88e731c7e03ac040845d2872398486b923d039205ac0378715039a16bc0a280bf0f1e1e443f188471baa3384096938d045e0da2096d32509ae3bd2040c0551c7e03ac04081c91c7e05740d78e608103015471f818d010205740d78d64810338fc07581c880ab38fc07581c91c7e07340a28e3f02ba3bc473a8d73010203fc11181310f22211c0b5806f02d248f402a813b0259088e71f816b00de05747788079041314ec29e81479b16338209dc225045608cc7ab8f55118e3e1a02ac5af00aa3d0a096c1451c7e05747788e751ae6020407f81310f1a16bc021816b00de05a491e80770062484c38b945f089210fc7c38db11f021144670411181d650e2040c09d022204b43db80d5010104b6088809d031a38fc0758331017e072486b815d247a3bc419e83391eae11741678ade8103044404e8e3f041202042e0806e8103044404e818d066208242d787b70102010471f8147044604ec77885c31f9604b402e938c8277044404e8e3f017e49dc0a9818d006605740ef813b065a464c91e80291f964e341178717060e4bcc7c387730a6236c4207935f08f609f47aa42239c7e02fc93b87b70662117476e83dd261e0cb42ce8fcb0a9e167c7be84b9185908260e68e3e828f14ec198812f261e3bc2096c111013a1edc02080e1033239cc71f818d006603dc8c990d7039a05140ae816b247a16bc7788edd00de112438a8147001204bc0964147844a08ac7ab8f55057e0a24a90412d808200cca17917f0fc2046c1b3405d813a04440c687b7025a3b7422480e1028e00cc021805d1eae0b941118349247a08bc104871523d5088e0c6805d1eae027408886bb05be38fc0cc8e73039a16bc07084e301fe051c0198b8304461b4c878921319c214ec86c42e5813a04440c68e3f033239cc0e685af017e051c0198043066204bc11180090e0e1c54938923c844738fc1178229247a0c847aa405d813a044406a8e3f028e0d3491e82a9044600cc02181cd21ae16bc07c85c11f9601bc35d844900ba0b9441280a307a10d361548e3f067a07342e185c11f9601bc35d8f5881d3132407443439f16142c141937286531b044eb848f1f2d08e603f834d047222f43bc94110945077e0ef807321ad0c7e01080aa862f1a84a3a86cc860f054c019844925d107d69b681f48547090c15142e980fe20e2151c45701f601a2150c07f286509ee3da85fd0056136c218427392821edc73981b11ae6066473a425b84a2373a129cf2318cd09464f7825b186609cc12885a3236e0f2c374825304f63142129c6e704a509ee95e8761114a214c3cf8c2113de030c0db8c5f0cce01fc91f897e84e71b9c63385a318c619844f78c3318a2308440e83b51dd909464f78273157e44dc4388251176509ce66b82538a760d0a128c3af02e631445f48b7c841f0ba41b593e483db17c44e840e581ca056c35889de82b727a4072885f13ce167c4f689eb1362270c5b5887102b625844e841e98f3e06f40db40e593ce039443386ed13e2119c30893e913d1075e8218b6a838b422433f80b308e60094079828f24ae4fbc25586ed082506d61e9846b02f60ca436f86d90dc206d20cec5c9034900fe17682552a7900d60ce89fb030205d401a8273078607a40e24035833a27ec0c08175007e00d40eb858f11f21a841f789031ef1075e2ea8035007e27ec00a80530541071613985952a2d06764fd803f006a17540e2819d00a614340eb858f11f2239c22d8505139a4cf20ebc5d5006a00fc0e2819d03ae14340298c3f0a4a46d41e48b9f03fa045c45d81ed041e4f1c75f85c71d5a1c5475e420f817a154c29a882b1142462c64341ed987e046c80f87c5166d075e286830711b106760e2803f006a1754123859511b206720e2c03f006a09641a581c50b51067661f91b50339071601f803504b20d2c61f89090a1a46d464386670e62226c42481c502ea4e5459b41c58cce1cc44528795114220ac292811b0a6a154c05e81bd02ea066a0cfcb9f03f5067664387c51859045e98d9437017900fe01a8c3f164600fc08b8c81033a197c29289fb190e046c1da923f249622941fe8175103a1e540cd8c2d037a0dbc50b419d9f06045e3738116807f045c3738a81007e2c8c61f819d023621dc17b92050792001ca59419d9386292c5278f89033a0a8a08bc1171d0d06763de81c4822f27ec01f8b23014a00d2089ce751f0e521c8f840a58baa466c6408103190a))) (q (ReplayFast.packedGroup 6 0x1a0439b86e7031202e49dd828f052a046403d940101e249dc9e393530392105c0ae8c3102ea37ec7af8f551ef639d47b38f851de20364222810880f7028434081190e6e01ec1de81a9830230c40ba8f5082330284340873701720a54147807f2776062403d86e704d211ec37681a91d1238447d08dcb1f22046408d804101b208a40d78fc32a1253ec0eac5cd002906be2028401266906a605086810e6e02e40c483bd08f601fc376940124ee105c25f8f7b0ff639d205cc0a10d021cdc1de81810dda028434086e70e6e0ef40c4807f1c7e073405f9277278e48f40d781a9017201ba0d7c47b082e414c6d881a900de14c438a8e7502e62ffa0d4c47b082e36c471f85cb003e3f2c48c8263033b1aec72241898dce01fc4069437286604a400a8021044602ac41640b98e2a30ea03dc6e700fe06f403d880d286604a400a8021044602ac05c407b81421a0439b83bd00f606046a7407b837a02843408737077a1b9c23d807f051e0a1c03d80150b9a03d40538189099e146c22f943b1ec206460de924702933d2c90a407b8dce01fc00a80a10d021cdc143828f00fe4eec0de83bd0dce11ec37681490756062413186d320a201cc03b807b0476524c1f793590a960d5c6534189875606f47b080a70d42061648183ef194d05262df86ed08f6028434094fb0e6e0a3c1de8181037a11ec03f86ed248e2fbc35d8b1d1872391444140a188f602840de814900fe06149008ed8830b01fc85a8493027d052605081bd08f601fc3768185216a15042498d2b17de1aec98f86ed0dce19d40a441859d4602840e181bd00fe06146a780fd035206ac83b8ec9290613342e68a77162e567c61941858142070c0de807f0dda06141118a77162e317c3af8c32830b01fc0c280a0830f35940d381a11a9613346b94185901a50cc094831f017306f441640a188f601fc37680b9013a028c53c8187014249dca1b841720a629c20a5c5c3002902b67af86bb1f0102860c380b9015a11ec03f90e30146028404e86ed039a49dc20b81850726170c2e0805f0296467448c8a7b14e21aec738414b88f61bb403f9277082e02fc0ff90e314f21b9c33a814b278e50e453884051ce2443c7678ff51e5e41ec22483390456010c38a87b8830b1bb493b80bf0dce554c31b919d039a170c6ee8a7a815b061c37680b9014629e404e847b00fe1b9c0c28407082a07f40e680bf24ee0efc3f9955320ba170c31b80ac830f02e4051818700fe50cc9328e88830f01fc05c809d0002053671f880d105902e623d807f029a02e40c38d830a8234ac35d8fc8830f1bb4988919d017e49dc6cb86b71b7a1b9c31b414d8dda11ec37386750292360c05f86ed0dce19d40a5807f286e357c0ff8d8d039205a40b58d9f1b761c541898b1e829701d403980f901ee399a0a4c541268602eca9486d300ea01cc6e440b988f601fc37680b900fe1bb458e8a7b03d631b205cc0b9262202fc0ff8d8c8173360c05c8f90828f3e2c05d80f10b9904ee9e695090da50496067869f214501560b48054822329cc624410982960422082d10518b503f68fb8a448103137c04040ed80021eda070c4bf1c31037e079834281bb03ec19440cb80261652064c5c50339031614c8da0808b0114153409588de1e92049c2fd26b50206076894c80ab05acac9402395820642006d25720b5000e31293111ce500069dd8055252a000c02a944b1de235cc7a88ed9001a0c2419583231eaa3d9c040800103523de416789b50662480c7c0822b01ba0524021803106ca112404940018006015476c800d06463d9c1958f550456512c01180010125008e00184d10102015476c800d06463d9c1958f551ea2512c778814900860cc419c8f79059e02540118027019201c4092409580063e047a88d7300620b0492092251f0e25c4137844b1129020600180551db200341918f6706563d54184944b0102024ea3b8f8481033bc47ab833d045635cc7a880dd0292010c018800101023e040779203054a03143d787dd0eb60d9c21c855f0196480c01280950126037a040c1d50456112410288f5054a44647af40019ae63d4406e8ef1096e0004040400d80aa0034010812881bf010c19f85af12363df40f884310a7653dc2fc876d0cb6111424c8f7a801b015400681288103136c7be400d8006015401480ab035e00347bd85cd00a243d437480fc801b000c0558f811ea206bc7c285b300aa35cc06e944b1de20034065807121ea1734028400d896e136c7be853d0841000e02a80811db246ec02a800300a200340c3807921e900360068003010201440d780552896154426d85a920460942006c003010201440d78ec100aa512c088800d21ea01e403880df0a7a36140c440dfa04605d4677400d89a21692001c08126ce015407082230102037c77a9225045e397402a944b0222052c08280ef2406032c15282cf004a051c19e85bf1d82000c0c482e3050a14ec2f781310f62082a001c14d001a000ca6240e18b3a136c04081e126ce0154a258111029613446ca84b7008616bc0c4843d046614f4760827b03424d9c76c8d83006203843f892a102763a3a13dc1670ca6193c22c911d21c108ce0ba8c4083133f140c48db2844751dc2e641e181be0784104c2cd0575078604085cd035f51dc02a413b845608bc09d88cb244906468098ac11e52) (q (ReplayFast.packedGroup 6 0x8bc222910c83bf4e8c80691828363194468a8471033b3efc7e5938d033a36c2062d2b911a1017e0e6801300b6072407c80eb24ee02fc030837f232647c402f8f0d018a04b61e18a691ce5031600984b527463c341cf83c90d0654fc2f5847080bf073411386e7039a170400980ed00de3f2c9c686bb00be11740ef805d81da01740d6812c80bb35cc73a805d1de1017e6098c3918ae31fc58e81b103f9016e8c981cd017e0dfc0e480f9044e03ac93b806100b603141ca8393225e2c0c0098f07096a1b9c374871d079207ec6ee829d0c9e0b6439f805e845312d48438dbb20f611f428c4095812a103a105c191184d017e28c88d100be074e1ef8c80818b1b9c1e1405b8302082c8c980bf06fe49dc03081c901f2016c1a481cd044e03120cfd12f0826004c25a40c587c64c8c07581cd0dce031453f8299244e067a062c8d100260c6202dd0e3039a089c93b871d03024fec92c932307323f6432b86e90e7e074c20b805b0dce29fc0628ca107be2b120e9c1d3225e104a113c04313121b4a02dce090b22066402d422194b60ad46738b3f151641ac603420b817e0dd2102d0851fce0c5481f41fd8a4a21720f0cea91d420aa46e641d582d225e20cfc0bf033d07163a18b22826b2e1c6438c4d0d1204d20d4c799036d06466158743185905966a28dc5033238ba09dca39284231f208bc42916bd038e03f89c6816f0e4460b4097a622530433f8f5280d34c4493b83c914fe39cc15a912f081d000e2de801100a6010c37387230c12187c7df807f022e01a404b800307923aea04bcc07186215bc8f38761114a060c588400380a6010c39180110b5a2d94828867900d216f403f91b700061a7439c86e7022e3efc30f93890c4e1ac42d78707007202dc3aa90e5116e4774420809900de33846d88dd50a623982034c5bd008601fc39180110b5a46dc00187390dce045c0298fbf0c3e4e24313870700d219e482880a516ca2d2404b8039035228b204bc70701c6301a001c3cb0d3a1b9c0218723022e189c30f860900a600449a8930f287207cc04b81910786000c47140e9835a39d2071c0e30aca2512071d0871ce23cdc84082c91dad035e82b8f25036638f2021c04301ae145407b871d0da5035e86b80438e3a010a034c3c914fe3afc8348f2520c20ad416440438086090c03481890a2a014c28181810f3a1602034c1890a2a144c0d28043048601a441681890d8e140c5a44043831214542898049034a059400880d7099a4f8c0008fff2a3607840c480530e0e16bc11a81c500863f347d08fcf1e0a08c407f8e831f8604ec0ea86731cba0c5c074404380863cec0d08f848087014c38385af01c63bc47c38f5f00861134118956e81c7510407181a11e79038e78b823101c607540d08f2e838b3a2473081a11ce9035e0b281890a2a144c02481e1038a035a0f0c7070ff107160c485150a26012400893e281af069472a81a501ae08c411682271fb619ec80040d7834a07c411a818900a6004438385af0d62071406b81d503c214fc2f788bf089a111c83d41f180863c520f0c1a501ae08d438385af1ade3a5c8a688b903c245fc867921f0eae3a341528eca83c3394c0d38f3a83ab1ac41fb813b1ade17542209330838b08d47e68dd31f42384422680d9001245fc79983f7296d05960b290f4835f3dbc7b58ee709ea37ba0d4c9c31432291c5048a3f0186107c2028e468323014c008873910e2168401c80b6831306942e6408f811e4f6a0a4c75113e904663a789f682131c5494340b98e8a27ba05bd1cd016e327467b8cbb15de2fdc6818cff08ce030c20f8699049e130c8b38718816f02dc6558c0717c22b846718669036902de8e2869d18e202dc30486cb0cba305c87b884f0ec22ef42348ac9049e13bc3498cc0816f1f446048c9f0ab23232059c6071656180a052c6791b523ac42d640a180fe1bb431c80a1014a38fc4738d4d23e24d9c3179487244a4f4c6dc40a58cfe1cdc31c80a508b623e428281c4814b028403f863909264eec33f87370dda029401280290166432c07a943d1eba07546ee9215032251bc63e87130a410296050807f0c72124c33f801f0dda02941d083cb01721954084850f09fa046492381491cf22c2429281a90bfe521c31680b70d464854902870d031106a673c83cb0e121cf4902818988fe2bd20a4d2f50d4e0ddc31681488233377c17b410980fe1bb470081d48173028403f863909264eec33f87370b5e1bb4a428f8b094e150c86581d517de491c039943d1eba434435d81ff242a35640c8854b0a9231f47498bdd0e263f1c8788e12814b19fc03f86ed0cae19647c584ab26760752050c67f0e6e18e403f86ed01424eec896808323be116c03a80711eba07542bf8549290644bc209933d0c023b8472a40a18cfe1cdc1c9807f28661bb447380a10e7e44bc32a9406814301fc37680a1190a31cc5918103243602942bd82210c59028607e80a107ba0f7c5c2919b044211da050c0fd0e8e31b41ee83df1706466c11085270c5a15ea00fc07f00ae30c40c0807b180e19fc39b83a30dce007c0d481c31b9e05d40008dfb16222eb48138303111a230c3f68c2f0ec216745f5401f80fe015c0c08c3102ea01ec603867f0dce1bb40e680bf24ee4f1c7b38c3b0e261c547c38f850c6e172c00f826280f701fc376847b0142) (ReplayFast.packedGroup 6 0x21c43d5423597522c346058c0708d6332438588ce83df07640f78a7d0dde27dc11a8c15002a27dc3778aed18762c7c853858f0c720e8c5dd80e10302316418182ff000239d44068ea6846b27dc240807a83df07bc0ec89f7092a27dc1348c5902ea08d460a90a70dde0e8c1184235a3ce4444895423193ee429c2c78c3b15da0efc74f80a110a606f4a46422d982a01ec4fb41ef98b207bc6148bbb03b208b453e807f163e23ec61d422d8dde27dc00a80130b4201ec2158c1483df30a40f785a100a227da0f7c6b111fe321400981d900fe2424358826d02ea01ec60a80a11f622bb4a1b80871ce907663588e871ca207bc3a681d90b4230a20ecc6b11ca23a1c2cf81ef0d6246c40f7874d189608c45c2812f0e0a08b43588e870a5211ac11a8c7722d60f2c1f28ac70186076211ac46b0a521984392841f05b620dc2a34231845a07bc3a686b11ca23a1c2d0859f07c64bf46148c4b22d639bc11a8c77040217da116c1ef0cc21d343588e511d0e08b443885a104622b1a116c1ef0e9a2eec3588b85045a312c8d882398e0a1c94119422d8d6239442cf8e8683df1ac4743822d0b3e39420f2c1ef0fd6213c0f2422d8d62394474385a10d623134743822d22d60f2c11a8c830e521bdc615846b047228cc2b0884f03de2b244388233170d07be12781ee84731ac4743823522d60f8c11c422d845a320a11cc6b11ca23a1c11c85a1185508e611c8ac9170e0f6462685290332030c23581d983b205d46f442398d6244dc74342358d6246c462d4233860a0f3c2948e1b0ac214a443d423198b22eec0da8c28845b31e43078dae84534b9c03b8862844f3c640d38dc08443512c086930b01f907f69b98f60819b0f7c06641e3945e2b2a0efc0c317a106c63829237283906a60f593d6833f28040728a30833b39840d38dcc83331e0c62640efa3b203bc8a181248323169c28185ac831b131c4864187830e360a0c1c0bf24e105960af823882b307fc67c412d83c6423202fc16900bd03e6009807a81d71a7447c40d380861c8a034d19324ee073405f81c900c201a4018805d002603e493b8f0d0dda01ec7ae8ddd182501760188069039203e493b80bf232634543698edf12a61bb43194031839a004c018404581862b1a020c04101862b2c3a08ac8808330b43a08c2a8063464c0e480f900d2017402f9277017e0184a3180451d0e34549f8804101a603ac7ef803101f207342d785c11db6421c0ef903300de0664117906921e20f2484191c30cf244bc7a740d39d0e1c5458f8c83190a3054051818314fa226c8469051211e1a6c0968982808303e407580411fbe034c0e685af0b82357c6db8d971b76077c0198449045e487c06184f8820330b48638c2a81d703e47438d1501d6034c0e681bd08464fc41938fdf0b5e1c540ac8b1f02ca320c60a80a303063734715889b031a04040d4416582b21c5469d8d471a8600cc08d822f089225ca096cd6b1909040664283dd09f5011607c8e871dbe03ac0698d55020237140b28e231a8a38cc0c683c3079237b471b839304d254f48469051212238c434d8e3512be11240a980451c3904060e681010026367a080c0f91d0e345421193f11d6a412c91e8edf0da6066481f901707924a04a9e908d20a2411434d82ab0a22522c55a40e7820a317202ec069039203e493b80bf00c2073402f80130b82017478694630dda01ec20b8c07221e039c03787151829039e93b81c901f202fc03081cd0026017478685c128c61bb420b805f00f6301c887859f00d206049738ffb1f1901760e685a10b3e17040098069039203e40759277017e018402f9193037a47c402e8171030244bc58192e71ff617b40738f09237e49bc95e88530f2e040409683a3091a29fa096c19b02361c5457d88e11625040658f8aed076a066a073cf1f2092412c71b904f097214f460e405d825a48f497e91bf028205d47c08f5f00ba01ba06bc07b182501a60e49277017e01840e6805f232601a48f885c1039a1b9c06b85a101f2034c93b87230dd2004c00190ad0d4604042cf80e70bfa4fe40d881f3030104060158b03082612d40ce40e7839a1ba439185a101f249dc0098003215a1a8c05986070a8a44bc080819c81af44dc0098181025901a687a809f00d2072407c80eb24ee02fc03081cd00be464c0c8801301ae0fb41f8819f054a1b9c92e823714fe40fc6ab90251bb235a4117906920ca1124073419f84be0a646e192272a55035e3738273046e035c53f925914d106468c9805f24ee02fc0e4806100d2027c3738423039a0f2407c8191078603ac93b86e903fa067c30c92810339067e05f819e83fb1a0c238419f87e2435410a830d11a1064607c91c3000501a637391f1039a004c0e685c10322072407c80eb039a49dc02f91930e4644bc0348d150022187c219800280d3017c8c981910dd202fc58181fb039249dc030819f039a3a740c08fbf006e03e439181710e0e03ac06985af00d208a414c928106a60d4497394b90a7635d40fe4069837a01a20fec25d001205640a9947283bf05640a88eda80d30f240348a7f264608841709024833f1ba407c81cd24ee067a0c8c1c901f2034c93b80bf00c2073402f9193002606c2062c8d1018a030c0c841b1825a48f41988707039a49dc2e086e90362077c7df80ed271a36c403780370082))))) (q (q (q (ReplayFast.packedGroup 6 0x15e2df859f11ce521c0b78057028601bc351916b069e180a037c13b0bd1015e2df859f0a12138c01481330bda104ca0390bb04c21194887813b141a28743ba8a20804f01fc376801f006a203411180570dce429c2868509237647c409480770052009c01085ed0156098424f845306aa42ea02bc01f006a01fc2cf8223101a1bb40948e0700421b9c055887504ba27ac4f689e513d249144f8401f806a015c34e88f9002601ec6058057006a004c03f869d236e0994aa9926b11f219d43769525003e0eac0a694370b8236c4037853102ea39d202bc2bf050a1b9c02b801301ad015e63e80350dde163c376801f0a4a05d495e884d10a620ac8b280570302167c042916b07962c748d580a917cd02163168f870e2242a408b40578b1e007c37686ef214e0e0431c80a1286e02fc53d897b02b231b201ac0570b1e09ec02b858f214e00d40bc86e700fe03e43768525010a1bcc0bb89f1015e0ef4153826c815f271c1df89d9071202bc21a899713ea0d2c457905113ce270c1ea958082ef021407c852500ae429c1d180350dce01fc376827302ea2f6c42987970e8e05dc08d8b05163a0ef41534177a14e0e8c2c781a90dce39d40cd8181037a0282042c0f90a4a015c85383a3006a1b9c37689f704e62eec08983bd054e31f202bc03500fe03e40f3808500ae05da042c0f9010a1b9c376823083cf079c07c807f010a1b9c376822d04630b240099552845b015c58883a71759079e37389f713ca03e44f486ed27b227c20d4c179014701fc1cd9437044502161d186e700fe03e437681a9077a026c0f390f7109e46bc3e3808514f2028c58c4085909a20ac427880f08d2101459d808514ad079e29289e5182a2c345368c0f023607ac5ed884f109a46bc41587cf2ae64ad20d4c3a3006a03e40f381a91751079e07c807f006a05dc29286ed03ce2c145da89d9080a12fc9ae91ef0109079e07c8035035303841604177975a27a40bb82c0806b01fc07c86ed006905e603f80f90dda00d40d480f902f2026c27186e70dda09e44f841a981f205e406486e700fe24240d4817503ce29f411683b109fa08c461441e781f205e404d85250352046c03f86e701922f6c426882b0a6a021442791af02ea242403d86ed0e8e0b3438a871128e64ad49e380a11e7106a6064807b00fe1b9c58f8747163a1434586417981921b9c03f80f90dda00d40bc89d900f62eec5d487470a1a2ee20bcc0c904f61bb407c807f0dce03240bc86810e6e0e8c01a81e709c606a413cc2790a1a140c4f2890713cd079e0f38bb5035227c20f3c01f143d06a6292827282f301fc07c86ed006a138c07c86ed02f20a145d68bb5177214342818ba9120e2eaa0bcc6e70226079c0bc86e7035230a42818c7c835301fc07c86ed0de606a461c8503183506a629282cf0a1a140c6118c0503522c3a167cc6d163a309c7a384fd1c89079e0bc86e714fa29bc3a3850314f505e637380f90dda05e453e8a7909c629c43a3890714f61434536417983ce05e403f880682f31b9c03f81e7163e1bcc126869501f211ac39485cf0cd621bc458817883cf03e437386ed07ae079a166cc0f0a1a31b20f3c3a50d2a221c0f391650cd622d439d86f318dd079e34a81e68593044c63e8c1327b231b201ac03518e50b068f9916d08390a9e853858f096503e616086e7054e27b407c86ef214e163c05083be81f327b407c8c0a85830a9c16486ed18a649dc1608c0b0cfe163c04b8470858329d44f68c310dde1d7c58a42a78dce30c448481810dde0b2437682a7214e163c15f89ed11ce177447c828f267a1b4ca6b802902520b32153c2a705820b2482886ef073630c4484818113da0b361f78b15097e240c08d8e6c85830b044f642c981920afc4f6850d058301ec60542bf8dce0a9e0898c56850f4f2482342858dce044a137c63704dd09f607289e484f7007c4f44273a4862f6a051c0a302362a6204bd4c10ad6025a137d10f1cca044c9e24263871630f212ec9491449092e125825198ba1d0c62d424b9a1242bc6834243977e1d0c5de423b822627d211ac7010fb1079e126846b0e4e221ca6a9165115a079a10ac24d020d07be910800083b305d490b941c83af05040a180770052009c10a80b282b70f4c0f2411383de1d4c6e781d90226056c0eb41ff8496093c533415b81f216840ad41d78226076435880f904f1044e03f81ef0ea607643588dcf0226271c13c89e5214e27b44f486ed0b4227c44f3865f0c22075c48489d91a66274443881b50775075e1d189bd03ae0efa089c6b103b207bc3a98dcf0e8e044c1e28b230856429c2c78c3f15021bb41df80a1023631cc90d9277017e50dc0f5863703fe3a6a089c1ef03b21d4c6e78235047624240c080e10d62224c2c786ed003e16846118b0f0c22046c089423b9126429c37683a3077e168489b8c23161e29bc43c83ba846b0764376823b0cca07bc0ec86b10ea6373c121817508d61a2c11a8a5716222c3458c8525214e173c4d183bf049644dc8cd423583b207bc3a98dcf0476090c0ba846b04a229b411a8c0f226e184483883ba84a3429c2c783bf0142007c9e3811b19921c54a39424394ea302c58a90a707621bb41df959718a644dc8218abc847707640f787531b9e24240708181046a163c376801f0d6200042cf8dfb0016030c7c2919b0aae) (q (ReplayFast.packedGroup 6 0x20b403f809c81cb000441640e1909e214c40b879f250a06dc27181bd0b99018e00f80630022167c2ce80e702ea30ac6418c870de6039456483df01c1039600f80e50b3e321c03180eb07962904991859b0c3903ae00f80630b3e321c0088c830de6167461580e702ea0382072c01f0b3e321c031801119061bcc2ce8c2b01ce05d454480e19096149461e40d787c20d4a031c01f000a167c2ce83b71d0e092c2b680ab0dd6007c0ba89a1257a1d84459820b00c6321c00f86951c91027600f83b70b3a0354a19912f000a02f474683cb013a03f432786550d4e3d84810855081ab133406085cc80c7007c4d08175076e0354a1980d707c20d4c02f80630179035e00f80c503de373408d8b2081ab007c00092f5018a37ea055c01f049605d474381810dd60f0c5348f70813b49ac1cb943303fa2912031c0311d190016a258004809f007c0734047803e0942019cdeb1d9100c62668000800b007c002859f00621c1c0734031800a167c0188d0b003e0412018c01f0b3e00441254005806600c40024033803e0edc2ce80052696153c6ba8deb013a152c29d85af017a138c0ba8f511f0a3df473a81bf038210fc01981f51ef614c41fa876d0616501423491e50cd24452018c15d2199001600f854f0a96167c8e483b70b5e00c405e89911c7e060458180fd008e484452a8e3f02e214ec94b8715087e15a4422883d0fc61ffc02791e900ee001419b8333067636b410c85ef084a174c295923708d9001600283690af608ac3e48e991b1a064c7c8404f866204dc00283690af608ac117804f0f923f6a023c01f076e00c471f912f021a02640c080fd00fe16742a580bd057a3b24522926b0a9e2644023859f0a76057c0b292971b5a10fc15680d7006e06ac0558d83296e054c06a806281af007c22b82a30826103c0fc86e90962227a031c01f0b5e1db410f8063134102d603f805e815f01fc0344031803e057403f803081570a7c74440a9803e098a050c9fd01ca285204dc01f1c2d025e00f8f82804324f4445401f80fe007c1238021138d024e06681e2810b26642b8407ba692029a037c06f0ea201fc58e830307521ab462b406f8e9e093c1c0872d00de46dc1e5807b18b20d1c8f6407b80de46dc1e5824f0dd201fc03d8b151002314c181866722c101ee1c0872d23da0ea416b406f8e8a093c15283811206317419291ec80af1744861403d83d619ac3f587e90f761f3c8e5827725820c740a887de804f13b401e4021803e008418486e7002a27da010c01f0042009c4f740218e0e044c0104035844e3bdc70181b31f4d0086010802713d90086013801f004209ac4f44021804e27d4010869d0cea007c01a826505a641ca01ac01f0e0e008401a8593004e27a429281cd0e52015c0378e0f1c9e13fc4f38e9f109a214c03d9165010901be00f89e90a4a1ca43838309212a15e42d189e71d3e21344299165010a42ec4e88d1f1999015e01389e90a4a1ca401087070612015c95e884d10a64594042806f00f50216454887113b20e0c4e1407b8e0e0c241bb90bb13a234c4666406f803e073484a85792b36168c4f380c313862dac43881812176127a02bc01f039a05c407081a311520ddc85d8fa90c26127a01ac69d003e07348db955304ca49ac416959b1f0a394c0d18fcc804f007c0134021803e0084013c70706120052010c70704e1007e009801f006a1bb401086e7004e19fc85385a10b3e170c93b80bf1e1a025c21a828f1cce18dc217806e804f00842e0802100fe50dc01a86e70dda007c9e39277017e105c02b809b221e42ec45485a1004d015e0108035017e49dc03f86e7278e007ca1b89c70dda167c2d085c313d6009c33a869d2aa646dc73389d907460efc1e582df1b120bb4181846513860e1c12787eb0fda1f0c3b0928f0ac22842013c41704de0282010c057012602a4376801f006a167c2d080210c9e1a040a38553001601ea010c01f012600d42d08057015202842cf8085004e525c37686e701564d6c05a873d0d4600940108dd10c5a04ec20a91a71cc902ae07a90d10b9902a601a86750755024e02b801f006a1bb433f86e7214e03ac2cf85a10126216c2e640938b3e138c287848f0126044c3518a31142a28a4521813b08d61dd202bc6ed006a015c042867f214e44bc93594070caa1cfa042c01f006a16840c0912f0dce243411d86750d3a5454aa9405780ae009c00f80350dda0214a8485bf0b3e1684373823b0cea46dc16880a90f0220b2054c01f006a01fc4e3859f0b42554c1d180ab14aa02a488740ab803e30c4506809b13ba2874512817b0a5211ac18186f70c9102a6aa983a30d62007c01a807f217622a443889d9077e270c13489e9003e00d42d085af296e27b44f3820f0915028651180e5180d021602b86ed003e00d42e685530b3e1684005807b0d3a1b9c8db808504ca05844164085806a002c2a986ed003e15fc230898b00f7067c5118a051052200a02bc0571426173202bd0a707463ec437686e70cfe009c00f803500fe271c02b807b0a12239c2cf85bf028204f443892fd0052270c4ec89eb0bda104ca0383d31112098420584650fda04ec3b08e650ac230c203dc82d0cfe12a401a405791ce521c4e3859f00ae0ddc0af887125fa270c15d89d913d60f4c6e8872b11120c0c4f4834902261fa4a6c94531485) (ReplayFast.packedGroup 6 0x140c00e8eaf0311064e2cd819283bb0a2498e41d58b42000a0e4c721008506d67028fc11f59069640e863f0cba4ffc9d4416580a2056e12589ee8233029c4f5411193f607d405081ee814f029c0f880a103ea029e4f6811113de051c05389f501420462088c11113b21cac02a83e713a21c141194111828e27644e1824f07a627b408889ef0b42279c0da872f02b5044608889d8814f051c4ec8661014e27bc0b289c30b42279c0da89ec82cb029c4f78055028e27641f389d1047227b2053c6b10292051a050c9d9014e270c05089ef022301bc0a340a78d42044433c905104aa029c0f185e48223051c05089ef13b21d144fd89bd10e2458c4e840a1828e00444f5805313b2279405086eb0445028636a89ec80c30f9402aca9500aa01840b2916b21aa04441ac4061830201560508165236e004c39f868500aa45ac2cf85a125fa07240d2817b00c23de20e4cbf315d632dc1e993c0834b2aac5db81df17a221ac5f340a1a36e004c39f805522d6167c2d0934b240648849868031270e154ca3b8e3f1462290c5148235014105962d0859f22d601548db825280c32b141e98bb880ab167c358800b0226004c02a93650b9a03ec9c5405580c2167c005811303e61cfc32b916b21aa087402a816504c2168401880131d19059600985a1006245ac2cf87230c1214e202ac59f0016044c358806103e61cfc32b864f22d601540b29397053a075493b80bf0e46179c318416580c206cc93a40558d6203c48b586e900aa0722083c1dd0a5a07ea030c6b10226004c39f859f001645ac03085cd02ca1c8c08f845f00fe1ba408380bd0b0a18c20b2c1130b3e1ac4009800b00c217340c085a100620594375837306e202f487a8065027e09f20b2d3e31ba1047e391845f23ad01862d0859f001600c49b2810702261cfc93b80bf023e1bac05e8dc306f603c403081dd21ae05741aa411f8b8606042cf930f078104462cf864522d608a4158403180624c340d241078b3e002c8b585a1002600c408881070262047c0a8415b8a52509208fc0c31c4e0f4c09941078cc2041c55d8c41183a06d45d741078226041c5d58ab714de0f4c1d6904d2035041e0b2810717622af41e9811e820f198423581071556294410a8ac2820f11ac33081ff036a041c5db41118d6e04446548b590ab22edc0ad8ac284c348c41d0425384a63122070c0c30a5211ac2c5801301c1097676f82fb1cd1094609b815304a204c2129cb83158a31d413f8c2684a309fc0a8424b8232051a123cf1118c9090e350867904aa4144053803e847703dc9c54191802206440c4423182a63c6c57d422fa8963a3200fc01f0485040600f81008417007c10540b7803e02da0ccc01f033104d600f8134845b007c1294227803e0cd2111c01f137d087e00f82d68433007c175420f803e3c22102c01f11a107e600f91b483ef007c4d041f5803e36620f8c01f13bd07be00f855a83d7007c53f41e7803e3f5a0f1c01f1c59074e00f8d9083a3007c42f41c1803e3e4a0dfc01f191506ce00f861c8353007ca04419f803e4fda0c9c01f1d0d060e00f87f482f3007c0e84177803e47820b2c01f2399058600f8fd282bf007c6384159803e305a0a9c01f170d054600f8ac8829b007c6334147803e27e209ec01f0b2904ee00f8b60826f007c63c4133803e2ef2098c01f185504ae00f8c4c8253007c6434117803e31fa08ac01f18b5041600f83c881f3007c59040f5803e2e2a075c01f1661039e00f8b5a81ab007c5cb40cd803e30f2065c01f1681031600f85988183007c2cb40bd803e0f0a055c01f0195028e00f8c82813b0814187408d9dbe02343d0406382563a32019ce1100ba06040198e8d025606540cb8dcd0c6a352a019d44b00650176708882d1bf6512c9464045a442496c1d0400988d64a4c451889b110a19ba002c01f00ba00440048063000a167c2ce83b701ce05d40f780bd037a432408e88530f3e01040db83cb0139010600f80410089027600f859d00120edc031859f00ba004407381ef1c8634840028edd030202f404e80a306a6078a051c01100fe4f1a04ec11d109e11ac1ef866f019a2a041a99397278d017600f8009000a167c2ce83b71d0e082c12588d1018a05d42b6811d0062213c07088170796074c9428e8d0d764d947154031a4064c342e64009803e16741db8031013a007c00480310b82170c03180050b3e16741db853b0b5e03040558e870416092c0ba8707023a3e146fd8ef11f021d844d080a3127e12ec96888b32a6a39d441e805d023604543c49399164642dc09840c1801200c415280630b3e167400f818102e206f4105824b023a268442995350f2e017406083a3077220740cd866125b1030608e8761116603043a18695216e2142060c01f134232043308d811039017653d87431501002600f80310b82170c03180050b3a0edc29d85af0022414404e81f1018206045818087017e0354991818300fe01742b381f721c6051471e9065207e41a47f88d5701b61c54224822b0011035600f90510c39030600f83b70062167c00885c320a2013c0ba861d003e3dc498b8efe813b03040004031803e018c002859f0b3a0edc04e8011017a4d2c000803101aa4144a3b807f0792291205ec01f1d1a20b4935807f26520ed443e409d803e00142cf83b71d0e15b405580bd0062))) (q (ReplayFast.packedGroup 6 0x26c6bd91370e9e0cbc72c8b1f06021694070818b263a0f6c63b81711552186c0d885cf0519038610783b314fa0d7c11840c7963e042457d4085841e087c1d49302806743140a8400b8066002c1f280c68017002c1f285a10109031e00589c30032031c330814901c203ec3b088a5247e456207dc00b138604742218ad50b3e2b42070c00b1579031e0058150810b031c0a8403380aa002c00c873f0d56066c55f4021804204fa018c3e3037d00be03f81be804f05040a180711b25005e11d938b01f60622005c1170016168401783e3002e2dd42cf85a1183a1c1400c81310cc2279c60f852902ea191c03f8b0e802f045c00c800b12b600bc1f180130b420a9401880c30e7a167c01381d7079600cc00b812f1bc900ce4f58c4102ea047401981e910a5009e061801912b6167c01783cb054a086c0138b79188e080c71040278032256c00b827f13e6038462a40178032256c4e880e116f5002e0138117005e0f8c1528019002e0214005875105ee054c095811502ee1c142948729019a15542be8d29106601fc5b680f8810b00642d1808502931d4400c4017804e006400b85a30ea2021608a81312b32033200bc0172732045c017873d07c6169489c808501f2054c095811502b21c1429491ff0e5221348aa86e902bd021600c8751004f3bb40a683090032198412d89ef188608b40a4401780fe045c0b880170b46009c12d4017803200bc1f181d1039a44fc04281610386005c7824161829a08b4621866102930764628402780321d440988115004e033200bc02f07c644fc2d280190016108c00b84c706f212742c94085803206640428751025e310a094cb0303f5045e089801881c305d4070400380060622053c1d50311016e0b4805a812f2024094406f81f6160200ccc3918ae029c2d78097022e0064017806f07c62e0c0a48c750e0617440b08c490b46309c1f28ac501861a641e58e9f08d647ec4b1884f10a619bc2db83010f3e29ec0db94bf1639052605385af012e045c00c802f00de0f9456283e302c231242d18c270e4a1a8c3748c6d18ae173c33392db1d3e11ac256881d0bb6304c427869708320e8c1248a7b0c0e4fe434190eb1606158a037c0a7022e16bc04b8019005e0f2c5dc806f158a0f9c5c18c57060a4ab40a4416198ae029c2d78097022e0064017855502c2089c1f18b8311c205220b0c0a70b5e025c08b954500de2e0c4388ac4814f029c08b81611086029c6408117055e315a0b0c6eb014e058464040a798ae318c02a83cb0a4a074c053857300c2168461389f517062b1423580c302ea26b2053c1d318c601541e58117014e110c3b088a517720ebc0ed41d383a631220edd2c9114d05ee0bd848507520c0c31f863d071a45b488141d398c600144fa418d82363a24a198183901a03920b0c385022d04ee5818e3e826f1ba487e410788be4b340c684cb099e44249d9403d9db250cc4a5402f952a46dc0178107007a1d440378ac4807b00f402a813b026e310a09dc73f0d5201546104137820e46dc02a870722d62a540178c63018e318420f83d3048e259c3f587c3102e1832083c055029a00f439f86a9026204ac8db810709da045a083d16b236e04dc20f802f152a054412783810e7e1a141e980c3098201fc40a881310360864893909d0ec61eb4444928f0d6e04ea017c107007a1cfc3548a9522d600bc1988251025500be083873f0cae46dc02a822702a60e6497e8dfd074605840e6802f2999041e083873f0d522a548db80550305041e8db8055020e074c5fd410780fe015401e873f0d52195c54a91b722d62c5c6108abf18c2310c061827f010a0e6497e83a3286601144f78c33005e2782051c0552a9500f601e80a3236e015411340a381462a548db8055158a318c03781168147041c39f86a9152a066c1e980a283371d440a8410780aa096a051c75102a204c40f28114807b1cfc35486570c9e2a548db8055007a152c03f80a307324bf40e681051bfa1ba412d90d51bd6041c811937b0539028e01e873f0cae46dc8b5840d074100f639f86a9152a015493a81cd25ba0e8c02a9221027a018a017c0a3007a0534094916b236e045c39f8a950d52054409883d907a6030c276815302664bf402281cd02c238349bd937f10c600ba01ec03d03b646dc051890300fe06fc0b891b718d227ec8698b230dd231cc8c588a50f2a066c08d8c3e83b700f404b916b0e7e1aa406383d907a602140c18bb318c2308497e825b1cde310c10083450dd2219484f8c5e8307031c3a88227184e076c0618045039a4acc70840c7958a1d4455f4085856e2e0a01ec03d152a025a01ec0a3236e166c01e808504be031c1a585a8818f31a486981cd13f60bbc06380c51b0500f68db859b15021ac4152870706621ba463981ef177e093403f8b23060600f440289fa81471ce41eb83df07ba028c0ff8bb303ce060c0f98b7c83ff1ce404d40a38e8a1d2405183d70e8a0f741ef87390266079c0c1815303e7166c0f7d3230dd60412040c0811691078618c81e1062238dc80582a9202d078e7d184cd040d077e0b1816b00f2004c20782b50151023e0b180710d3e023c0068e72811f077c16f850300f244bc047840f02c605ac15a8c0720ca40dca3f41df82d6058c6d48fb9262239cc8978267056a2d9c6d240af82c602ba00ed43b1b52) (q (ReplayFast.packedGroup 6 0x1402c8377006a49dc04f80f7261e02a4073800b00c216840a1826f21d23c7c71b9049209e14f455d80c31839039e073803500fe01140a5801d07e2044c12740e7808a01fc00e805906ee005400980550326411405bc05501250106022803500fe01a403881cd02960104054c11301d50106009807f003a0ddc02c82590226050c1278239046609bc0208e36806b01fc00e837700b2011400a8013000a02a405b80351f5502de24f93bb26cd00d60099433242248549dd80351fa20e4c0ca836c8153203489f9214813b453c2d6404f938e040c36b809c808b056c0fa807f003a0ddc02c89c70016052403085a10b3e01540a182cb13860f2c4e8814713ce27dc4f689eb06021be439280c30a52121c68f86e4803b039c0fa801d01ce0352020c0f5020100de0ca8dcc803b044c12c81430c4208c426a8045008204240a69277025a057476a80c70c1207a40eb935b02c605140d285c100fe4f1c0de847508ca004c2ce85af096e00741f083cb01ce438401b81f5009e02dc05481750b120a1c738884f10a6379c434879f036e036c27c822b044a04541c9844f03be07940fc843b0efa557c561411583ba3d52022c2590286010408481e9029a004c00e83cb01ce01fc0eb818926b64c6c07e81f48083039c04d4033845a27ba00ec033054a045412c83a101ce01fc04d801d02020114020812b164650cc054811b00263732095c3df0026390a019c0e70256064c019401d81ce026c0898259074201fc86a801c8257039c56580e70325045607381f48223096411881ef0089039e03f8259001609dc01883e30ae6050c0e68099021a02ac7fd943d01ce3a32081c9c703c2270a07ac4b7008103ae0a1812501de093a073c26f0c42474a065c259017b01fc001406b838a03e2001c1810005001e81680071be606540ce4007800e40ac35c806a800702f405580030432032c76c813f101a4eec0da408f82ba01a200fc113022d000e05e81cd0006015439e82190196001400985c30b8216bc02f927700d201c40ae81631ce6063c9dd803907ce007c13980e6803f3cac739808d001a08540a1847b094e196c15a90ed186205d40d74003839a086406580130b8603ac034807102c639cc0018113049e066a001c0130b86170400f824f011e000a00fc01f02e63dc2075c1cd0432004c1f7890320ad039e16386bb1e5503562d480050b59032e08880a18196028408c859f02b5032e08c808583a2167c0f8407b827e38fc0e7829700f500760a1801d2586019a01cc59f00aa0f2c2d0803900160214618811517622dec620880121650216005808502a6033409595450265021602c800b0dd20f2c330808501962c4458995451609032e18080cb02f62ebc5da8bab0e0a26e2065cc1b185e2eb423583e8810b2ddc57d8771103a2dd201cc0590b421ce43748085019600e43948c1b185e49cc5888b77186a4ac4a5a40cb810a1ca402c85af0dd2014c1ad85a1019603546ce927302be4a2409540d581aa05e45bf80f51d3e4f5c42683131b35032e07380eb019648d490587d0810b016439c8c310072045202cc10302ca167c8df8059010a49bc107838122be05ec8df4103841e040c93781a9063646fa0d4c20f020606a41da81f4810b4c0c8af4059810a016200ccd2d0031002e358800a802f1ac400b401d803a0062047c08f0031029e0538018820f1ac408341c98392006212ec25d003106460c88018823f1ac408f42438486006213bc3db003102860508018811b023400c42738d624d92138d42b0031082e358820a84df36d400c415782ae0062021c0430031000e001801881a7034c00c40ef81de0062096c12d003104960928018814b029400c40dd81ba0062136c6b1233909ae1fc801884cf54f400c426585720062131c2b3003100fe01f801884c31f5400c425b85860062029c053003100460088018807300e400c4253879a0062102c6b1040909462cd801880df01bc00c424fa0a200620fbc6b103ed07c635881f0849b099c00c424b8a0e0062090c121003109269d08018848f0d0400c423b8502006211cc4f3003108d676f8018801b003400c42339a2a0062118cee5003108a67588018844f1ac4a914223aa9a006210fc4dd0031049e0938018843b19ec00c403b8076006210dc90f003108564eb8018840f2a1400c42038bca0062033c0670031080616a801883ff236c00c41f391b200620f7cb39003107a61a5801883cf22a400c41e58f4600620edd1c7003107668dc801882ef1ac40bb41d7a38600620eacda90031074e8db80188373140400c41b1a36600620d2d0f30031066e6b680188333189c00c418b8c3e00620b4c6c900310586362801882b31afc00c41518d4200620a6c69f0031052634e8018828719e400c41318cee0062097c2f3003104761768018822f143400c41098a06006207dc515003103861788018818f1b2c00c40a38da6006202cc16505ea16bc0708b1f03522bec4888915018e040c1b08363025e20dc419883b226e028c2d0881722661e7c72c83cb1cb6486494284430186106c02c81b881c30bd40898019041e1b5497b850d01c244dc051869d0b4239641e58e5b034a49ba070c20f02060c6c054408585ea14a404280e10352031c08188330b4244cc8fc8e5a81c3083c1da90ba810b044c00c820f010a0e8c17a85290e4a) (ReplayFast.packedGroup 6 0x60c71f828f2776491c02e80d9009601543c080e480ab48540aa84fa809738fc9dd805d040a3b8c061807b099e082a020c0050dd6000c01d80110dd6000c0f381cd0286000c12c83a3027a0354118862100c6203409c80670276435414a834f039500ee00581c0805f01fc0178002806f002c05e402784760302004c147001202e401b803b0232010400a805304b2050c00487390092270c02583df0212049c0eb81210462087c0ea81d9037215dc075807f08ea104401381c90312271ca2c801302c6057469289e9072603a2024c01907c20942020c0090e7207d44f6803700a626f402080488097002401d87390b59012601d89ea808327948ff8761114a4a4c071403b80121ce401b81f5002202e2004c9fb014200dc4fd802502b627ec00489e5006e27b401289ef0dd2356c4f84009806e27ec4f6807f138e00ec4f985d10292002489c81e713ce27444f487030602258a004c9fb13da010403f89c7020a26f4a7f85a30012270a020c07f138e00ec01b89fb13da00944f5804113ca04c40248105137a04f4a7f8437138607fc004c00913cd0126012927b04ed01064fd89ed00fe271c01d89f300ae1b5418083a303da159a01dc07f13f600dc01289c70082056c4f5803713da079c374803b13a227c44f2830100f9010601b89fb13da010410381db16d610644f384ad13d1010601b89fb004a056a01bc0850082046200fc01f0b7e170c01b8025032100de00780410301007e0078113004a07d2007c01724d601fc2e18017003e0184007401f8b86004c01b8a45003e3d8201bc113289613342e18013004a03ec084804902024ca40c381971c2203d4101807f03d5005e26685bf0b86004c01b822f00aa35f45228f610936005c08b4037899a170c009822f00aa001401b8f6109fa16b201bc055000a13342df85c300264a5c7468ec9234604349738645227e026403b814524220cc438a804b00ca00dc03780b1190901960f1914b05561f7a025c005099a170c0098e8d25ce01dc03c913f0c8a468c76480550b7e044c01b872300fe452c00181050dd20aac12c93a52312081201bc00f000a13342df80131d1a191489f872306a205a413a8213023d005e0fb94b7056a06ac01b400f8b7e004c007926b148a037c06e82c5002d003e93584cd0b7e004c5228f6100a6012c81687230d6e003c9e1404b802629148ef80cb1ec2128414d85bf07960904032871d02de088405e4039802601b401c804b014501b6009805b86fa173201cc03900261734a4193c30d6e3c9a01cc0132776133401c404982fa005404140399af21aec8a24007800600d4009839307962c0c00a8049000e016c9198039009e03f4406932880b7000c00a801307260f2c14c848d00ee08fc120812301fa027c391400780263d84a00863526b24eec0458deb01e605fc003804b8e361732024c003002a00d400580d500260e5c1c9912f16060be434184fd142e137c9c391490c6a37ac0bf804909ee3c1a024c37b092e001c04f805b0e4500e60018035001603540098397160607ac0fc801500720be49c284fd09ee1a949c383f101e637ac024806c8073000c01a8013000a0f2c025829300c200e407e406180060e5c1c982448097000c1cb8393269a0a2c11e8003002a00d40098005079644bc01c80fd21b64fd409181370312041c39140398006002c0b881bd26a200e401ec743026900d600183970726009406a81e9006a07ac00a8143043e113a01ac003072e07a40a68109002600141c9912f006a029485a803d21c6027c0d2824d056a06ec603403d80060e5c0f48005021200d405290b500260f2c07e93f5031100d600980030726013c01e8035025e0384025403d88c602ac01e404f809e01fc001922324b21222027c07f232605ac0e680f704ae02fc93b943921ae000c1cb8013009e1c8c0308073001601ac0f881f700eb046c75f40738006014c0a18199089d018639180130b8603dc12b9233044e021c89a8011048e355c874903f20ca38f47928ebf20d24044830844901b603fc29e820c809f0734009800301ee435c9198015022644d424481b100b240fa022c1632325010e1aa80d7038d00e613992e3201100660a18255048604741278251041200641f6821d0029009e070812903b900960128573017900962cf8027017a018400a80250072010c02793b902820112027c043007202f40098027004a005402a80610b3e01cc4e9878100fe06cc09f804e80e7010c01c80bd004e0094022c07f01cd010e01c8027017a009400a859f00aa49ac89f807f03d6040a01cc027017a005403085c324ee02fc244824b00722c0c89785ed0fed00e601380bd002a018424485c3046a0112013c039004e02f201cc5c10b86029a013c061002616842cf8043004e01fc01c404380861c840b685bf05d2028a012c5a100c215cc2cf8149019e44644da80d100ea01cc038802501660992013cfab01de38dc91080271ece068478f40ef8346069c7b3913f1e3d03a607480ee820700e41bb8fa481df3cbc7bd81ad1c9503a642b85311cc203a46e640e786ee016424f40c78e36028a054c71b018d01160d9839e8083002c0f8403f8dd6000a00ec3930772050c00a825901de4eec0888655003a0494213807304c604a4133401d823a00fc100826321f9005600e807f04b2011402080150026)))) (q (q (ReplayFast.packedGroup 5 0x11c0ba8e75023601fc035400b8062002c0c04031817a005c00280070026007c018803901e6118c149828f05064d6404e84a707f6496201cc031002e0014003913f002600e4522804d22f2136426f8d89036500e601881f7002e05c40098005003e001c0de927704da00f401c83a305220204897803b096a025a01dc09501a900e6027807f03f100c600f8017002607dc03f806b0236389200fc0170b86005c064800f00fe000c005801f006238fc03d8f8a8063133c06a401f802e0324003800f13a6039200dc01b015629149dd8deb2651006e09e813e802f00dc0e04007802e007c37580030076001c0188017039a00e400d801f0dd6000c0f380ab148a477c85a894b03d61ba40f985ab0a76031c83280070062005c0e680390036291485a847b23be02244a58785003e1bac0f58707029e3c3c7cf9068806300e400d801f0dd6000c00381eb002e0734445813f00620e7c99680890382196413581b48073001c0d9401f802e014200dd44b0542005c0e6813d01c9005e00b801b003e00e437590e28073001c0d9801b1606004c003801f017e005c05e857326461bac244809f00be023c0f5902506aa085c01c804b040d00e61aa85fd2126034c15a82e0803f004c00d8007003e0244044817f021606cc522401f803600fc007801b00b6005c00d80bd000e007c0268463036600e201fc01b003e520c0c4401f803e006e00b8007000a004c00d85c300861bac97a810503d60aec01f813e809705dc3a190988087001c75186431db204fc044803fa03a06d200dc01b0026005c0c48577000e43d4021401b8026005c00386eb020a000c03481eb00e2058c739839f003602ea00bc017007e170c03f8007020a000c0349323073e044c038825c807f005c0098007007e010e0d9813e807f005c0098005203a039200bc113017a004c0078007002e06cc003932307324d5411a810b0912252a00bc07f0069001e01f8043009602f400b92590dd6001a025c07f039a012c0558055045a07e40e1874501f20634066405580fe000c00b8043039a02ac92c83cb00aa070ca66405580fe000c12c8017048a02ac58b80751865012e00b85f10179010e00b931d00061bac01f404180023b7200bc017007f005405e4017807e005c02094a507c6169a00bc0170b821bac02f84a5011e000c1a98393021e010439180430dd20d5403480710ae6170c0099277017e035425b804b274a08442fd800106b9012e02f80030b861704134805301d602947df80e9033e36c461880ed1f96134c0ba8d72802f00fc1dc8041009606fc00b818928f21c7a025c03f002615cc1dc80410e0e09a4198839307c2) (q (ReplayFast.packedGroup 4 0xddc02c810503d640fa000c01f001a002c00281430002000c0a8811d049e09c403d40038006007c006800b000a4e6401280130041001600680032732002c00f8025000e001400985c3261e093c1f980408007002c00f8025001a005c0038003002a00a40138e568053002c00f800d0006001401480250002001c987804907e200b2014c00d005600a4005801f004a050c00b806701a9007e0e6801e804300040c2401f80a2009c003801f005e0004005814900420034000828f027a38fa00fc051003e009c003802f87e200ba013c00b001a0004003815104b601ec127401f801a005c000800b029208a4013807a801b06cc03f800b0006005c1ce801f001a000409f800706de086c9d880c0801b002c00380f10436003200fc001111607ac0e680131ce5005e000800b0cae007c01b8031002e222a018c0370365007e32c8657001600c400f40378016196432b803184c202f200fc07f0cae194c005800304be12240d281cc802f3e2c04640018002004c09e80018002001c4e981cd01c9000600389d3002e00140058025000e039402080010b86028c11a80d504a643640ab4017800e274c02280e48017005c009801f000e002c4e9803101ca005c00f8013001600c40b19193006e011c0ba80ac80631a1c02d400b806e07dc00580170026) (ReplayFast.packedGroup 3 0x7ea007c1cd016a001c05e801500fe04140f58059002640fa006c5c30399001605e800b000e003400b8001001a0e4c03f8397048a003403f81eb00020e4c002801a801b02ac03f8001000e003400791e900e20044522925901050046002807f0136001c000800d001e46549188723021a026475b800b072a0414124801d003208c48118c2101262c5c2048c32801f0004005800f0746041400e8062801f29149dd8e8c801b01fca198000800b004c002800126c2059c0078188800b00040058007017a00140298011227e00340268e8d216a005e00c83f0801b000400593bb148a00740d94005817a005403f8003800e))) (q (ReplayFast.packedGroup 2 0x73405e8007002a01fc0068001020a07ac0274007801a03dc05a80af000e000411b80bd0016014c8c980bf24ee05ac74580d30732091c0ac816103164c8406290d524aa020416e8023091202dc9cb8289199e349457e400d80fe000400581cd001e014ca00800d044602fc11a80bd073204140a1829d21aa) (q (ReplayFast.packedGroup 1 0x2c003807f000a009409e8001286602f40a481d307960e4c1cb80fd277607f46f5932903d600cc0a180a92045001e03f800b0002001c01a81cc800f) (ReplayFast.packedGroup 0 0x2400580bd000e01fc0028025027a000400a80028003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37741 : (runProg 6 (evenMask 217) (s37741,get4 s37741 0) p37741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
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
  have Z35 := (m.sepC 1 (by decide))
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
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z706 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z708 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z711 := (m.upC 14 0 [15, 10, 30] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z717 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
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
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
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
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2597 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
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
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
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
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3058 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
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
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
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
  have Z3858 := (m.bitC 59 0 (by decide))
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
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3923 := (m.poolC true [31] [1, 2] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4203 := (m.poolC true [22, 31] [2] 0 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 37] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4455 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 61] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 38, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 38, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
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
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6455 := (m.poolC false [23, 29] [60] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6497 := (m.poolC false [27, 30] [48] 0 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6519 := (m.poolC false [27, 45] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 45] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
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
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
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
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  intro h15 h32 h46 h64 h78 h79 h96 h106 h109 h111 h122
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u47 := (R u111 Z2401 111)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u58 := (R u122 Z2946 122)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s37741 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3644,(R Z7574 u46 46),(R u1 Z5 1)⟩,⟨Z917,(R (R Z4841 u78 78) u109 109),Z917,Z917⟩,⟨Z1723,Z5583,Z1723,Z1723⟩,⟨(R (R Z2660 u113 113) u123 123),Z6934,(R (R Z2660 u113 113) u123 123),(R (R Z2660 u113 113) u123 123)⟩⟩,⟨⟨(R u1 Z176 1),Z3833,(R Z7819 u46 46),(R u1 Z176 1)⟩,⟨Z1104,(R (R Z5126 u32 32) u96 96),Z1104,Z1104⟩,⟨Z1943,(R (R Z5649 u32 32) u96 96),Z1943,Z1943⟩,⟨(R u117 Z2788 117),Z7072,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4214 u106 106),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1239 57),Z5321,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2062,(R Z5827 u109 109),Z2062,Z2062⟩,⟨(R u57 Z3013 57),Z7196,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),(R (R Z4468 u32 32) u96 96),(R (R (R Z648 u78 78) u79 79) u109 109),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨Z1447,(R (R Z5438 u32 32) u96 96),Z1447,Z1447⟩,⟨Z2293,Z6788,Z2293,Z2293⟩,⟨Z3415,(R Z7384 u46 46),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3691,Z7646,(R u65 Z28 65)⟩,⟨(R u4 Z973 4),(R (R Z4863 u78 78) u106 106),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1787,(R (R Z5601 u32 32) u96 96),Z1787,Z1787⟩,⟨Z2698,(R Z6967 u46 46),Z2698,Z2698⟩⟩,⟨⟨Z243,Z3876,Z243,Z243⟩,⟨Z1127,(R Z5198 u106 106),Z1127,Z1127⟩,⟨Z1966,Z5704,Z1966,Z1966⟩,⟨(R u117 Z2836 117),(R Z7103 u46 46),(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z464,Z4298,Z464,Z464⟩,⟨Z1325,(R (R Z5350 u32 32) u96 96),Z1325,Z1325⟩,⟨Z2082,(R Z6085 u46 46),Z2082,Z2082⟩,⟨Z3098,Z7248,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z706 15),(R Z4590 u109 109),(R u15 Z706 15),(R u15 Z706 15)⟩,⟨(R (R Z1499 u89 89) u125 125),Z5494,(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R u111 Z2435 111),Z6839,(R u111 Z2435 111),(R u111 Z2435 111)⟩,⟨Z3470,(R Z7430 u46 46),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3727,Z7695,(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1012 68),(R Z4893 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1828 4),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2726 53),Z7004,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u15 Z290 15),(R Z3992 u78 78),(R u15 Z290 15),(R u15 Z290 15)⟩,⟨Z1161,(R (R Z5241 u32 32) u96 96),Z1161,Z1161⟩,⟨(R Z2002 u47 47),Z5745,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨Z2895,Z7135,Z2895,Z2895⟩⟩,⟨⟨(R Z544 u79 79),(R (R Z4423 u32 32) u96 96),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1358,(R Z5380 u106 106),Z1358,Z1358⟩,⟨Z2209,Z6717,Z2209,Z2209⟩,⟨(R u64 Z3265 64),Z7295,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u15 Z760 15),(R Z4767 u78 78),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1548 u96 96),(R Z5522 u106 106),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u111 Z2487 111),Z6885,(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3539,Z7459,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3782,(R Z7750 u46 46),(R u68 Z160 68)⟩,⟨(R u117 Z1065 117),(R (R Z5089 u32 32) u96 96),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1864 68),(R (R Z5633 u32 32) u96 96),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u53 Z2755 53),(R Z7049 u46 46),(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z347 4),Z4122,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1186,(R Z5275 u106 106),Z1186,Z1186⟩,⟨Z2026,(R Z5773 u106 106),Z2026,Z2026⟩,⟨(R u57 Z2927 57),Z7173,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4446 u32 32) u96 96),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1403,Z5413,Z1403,Z1403⟩,⟨Z2258,Z6746,Z2258,Z2258⟩,⟨Z3337,Z7341,Z3337,Z3337⟩⟩,⟨⟨(R u65 Z849 65),(R Z4823 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1590,(R Z5549 u106 106),Z1590,Z1590⟩,⟨(R u122 Z2597 122),Z6911,(R u122 Z2597 122),(R u122 Z2597 122)⟩,⟨Z3585,Z7514,Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3651,Z7580,(R u1 Z11 1)⟩,⟨Z941,(R Z4847 u78 78),Z941,Z941⟩,⟨Z1735,(R (R Z5589 u32 32) u96 96),Z1735,Z1735⟩,⟨Z2666,Z6938,Z2666,Z2666⟩⟩,⟨⟨(R u65 Z202 65),Z3840,(R Z7838 u46 46),(R u65 Z202 65)⟩,⟨Z1113,(R Z5150 u106 106),Z1113,Z1113⟩,⟨(R Z1949 u46 46),(R Z5653 u106 106),(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u53 Z2808 53),(R Z7078 u46 46),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z415 65),Z4230,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1288,Z5338,Z1288,Z1288⟩,⟨Z2067,(R Z5834 u109 109),Z2067,Z2067⟩,⟨(R u64 Z3057 64),Z7205,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩,⟨⟨Z654,Z4498,Z654,Z654⟩,⟨Z1470,(R (R Z5442 u32 32) u96 96),Z1470,Z1470⟩,⟨(R (R Z2319 u46 46) u47 47),Z6797,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,⟨Z3422,Z7399,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R Z7656 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z982 4),(R Z4872 u78 78),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1799,(R (R Z5605 u32 32) u96 96),Z1799,Z1799⟩,⟨Z2709,Z6976,Z2709,Z2709⟩⟩,⟨⟨Z251,Z3880,Z251,Z251⟩,⟨Z1135,Z5219,Z1135,Z1135⟩,⟨Z1970,(R Z5714 u106 106),Z1970,Z1970⟩,⟨(R u117 Z2846 117),(R Z7114 u46 46),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4312,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨(R u122 Z1330 122),(R Z5355 u109 109),(R u122 Z1330 122),(R u122 Z1330 122)⟩,⟨(R u57 Z2095 57),Z6473,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z7261 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z711 15),(R Z4638 u109 109),(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1507,(R (R Z5509 u32 32) u96 96),Z1507,Z1507⟩,⟨(R u111 (R (R Z2451 u79 79) u109 109) 111),Z6848,(R u111 (R (R Z2451 u79 79) u109 109) 111),(R u111 (R (R Z2451 u79 79) u109 109) 111)⟩,⟨Z3491,Z7439,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3733,(R Z7714 u46 46),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R Z4898 u78 78),Z1023,Z1023⟩,⟨(R u4 Z1836 4),(R (R Z5621 u32 32) u96 96),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2732 53),Z7010,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z328 u79 79),(R Z4008 u78 78),(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1166,(R (R Z5245 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2007,(R (R Z5753 u106 106) u109 109),Z2007,Z2007⟩,⟨Z2904,(R Z7141 u46 46),Z2904,Z2904⟩⟩,⟨⟨(R u4 Z551 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1372,Z5387,Z1372,Z1372⟩,⟨(R u111 Z2220 111),Z6726,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨(R u64 Z3270 64),Z7299,(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R Z4789 u78 78) u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1552 u78 78) u96 96),Z5530,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨Z2495,Z6895,Z2495,Z2495⟩,⟨Z3548,(R Z7475 u46 46),Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3789,(R Z7759 u46 46),(R u68 Z164 68)⟩,⟨Z1076,Z5113,Z1076,Z1076⟩,⟨(R u53 Z1879 53),(R (R Z5637 u32 32) u96 96),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2759 53),Z7057,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u68 Z361 68),Z4156,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1208 u32 32),(R Z5287 u109 109),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2035,(R Z5785 u106 106),Z2035,Z2035⟩,⟨(R u122 (R u121 Z2974 121) 122),Z7179,(R u122 (R u121 Z2974 121) 122),(R u122 (R u121 Z2974 121) 122)⟩⟩,⟨⟨(R u68 Z589 68),(R (R Z4454 u32 32) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R Z1419 u32 32),(R (R Z5418 u32 32) u96 96),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2267,Z6766,Z2267,Z2267⟩,⟨Z3352,Z7353,Z3352,Z3352⟩⟩,⟨⟨Z879,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z879,Z879⟩,⟨(R (R Z1600 u79 79) u96 96),Z5556,(R (R Z1600 u79 79) u96 96),(R (R Z1600 u79 79) u96 96)⟩,⟨Z2602,Z6917,Z2602,Z2602⟩,⟨Z3593,Z7520,Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3677,(R Z7593 u46 46),(R u1 Z18 1)⟩,⟨Z958,(R (R Z4851 u78 78) u109 109),Z958,Z958⟩,⟨Z1761,(R (R Z5593 u32 32) u96 96),Z1761,Z1761⟩,⟨Z2677,(R Z6942 u46 46),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z212 65),Z3860,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1117,(R Z5168 u109 109),Z1117,Z1117⟩,⟨Z1955,(R Z5669 u106 106),Z1955,Z1955⟩,⟨(R u53 Z2818 53),Z7086,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z440,(R (R Z4261 u32 32) u96 96),Z440,Z440⟩,⟨Z1300,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1300,Z1300⟩,⟨Z2072,Z5852,Z2072,Z2072⟩,⟨(R u64 Z3069 64),Z7228,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z660,Z4548,Z660,Z660⟩,⟨Z1475,Z5461,Z1475,Z1475⟩,⟨(R (R Z2395 u106 106) u109 109),Z6819,(R (R Z2395 u106 106) u109 109),(R (R Z2395 u106 106) u109 109)⟩,⟨Z3430,(R Z7407 u46 46),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3716,Z7676,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z989 4),(R (R Z4879 u78 78) u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1814,(R (R (R (R Z5609 u32 32) u96 96) u106 106) u109 109),Z1814,Z1814⟩,⟨Z2715,Z6983,Z2715,Z2715⟩⟩,⟨⟨Z270,Z3884,Z270,Z270⟩,⟨Z1151,Z5232,Z1151,Z1151⟩,⟨Z1974,Z5722,Z1974,Z1974⟩,⟨Z2859,Z7122,Z2859,Z2859⟩⟩,⟨⟨Z517,(R Z4340 u109 109),Z517,Z517⟩,⟨Z1341,Z5361,Z1341,Z1341⟩,⟨Z2151,Z6513,Z2151,Z2151⟩,⟨(R (R Z3183 u46 46) u58 58),Z7272,(R (R Z3183 u46 46) u58 58),(R (R Z3183 u46 46) u58 58)⟩⟩,⟨⟨(R u15 Z719 15),Z4662,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1517,(R (R (R Z5513 u32 32) u96 96) u109 109),Z1517,Z1517⟩,⟨(R u64 Z2471 64),(R Z6859 u46 46),(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3503,Z7447,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3739,(R Z7728 u46 46),(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),(R (R Z5060 u32 32) u96 96),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u68 Z1851 68),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2740 117),(R Z7023 u46 46),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z333 u79 79),(R (R Z4018 u78 78) u109 109),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1175,Z5259,Z1175,Z1175⟩,⟨(R u111 Z2012 111),(R Z5759 u106 106),(R u111 Z2012 111),(R u111 Z2012 111)⟩,⟨(R Z2909 u128 128),Z7150,(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z560 4),(R (R Z4436 u32 32) u96 96),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R (R Z1389 u89 89) u123 123),(R Z5392 u109 109),(R (R Z1389 u89 89) u123 123),(R (R Z1389 u89 89) u123 123)⟩,⟨(R (R Z2239 u105 105) u123 123),Z6735,(R (R Z2239 u105 105) u123 123),(R (R Z2239 u105 105) u123 123)⟩,⟨(R u64 Z3278 64),(R Z7303 u46 46),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩,⟨⟨(R (R Z809 u79 79) u96 96),(R (R (R Z4800 u32 32) u78 78) u96 96),(R (R Z809 u79 79) u96 96),(R (R Z809 u79 79) u96 96)⟩,⟨Z1566,Z5538,Z1566,Z1566⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6901,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3568,Z7490,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3801,(R Z7787 u46 46),(R u68 Z168 68)⟩,⟨Z1090,(R (R (R Z5117 u32 32) u96 96) u106 106),Z1090,Z1090⟩,⟨(R u117 Z1903 117),(R (R Z5641 u32 32) u96 96),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2763 53),Z7062,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z371 68),Z4180,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1221,Z5308,Z1221,Z1221⟩,⟨Z2044,(R Z5790 u109 109),Z2044,Z2044⟩,⟨(R u122 (R u121 Z2981 121) 122),(R Z7184 u46 46),(R u122 (R u121 Z2981 121) 122),(R u122 (R u121 Z2981 121) 122)⟩⟩,⟨⟨Z599,(R (R Z4458 u32 32) u96 96),Z599,Z599⟩,⟨Z1429,Z5430,Z1429,Z1429⟩,⟨Z2276,Z6774,Z2276,Z2276⟩,⟨Z3359,(R Z7358 u46 46),Z3359,Z3359⟩⟩,⟨⟨Z890,(R (R (R Z4832 u32 32) u78 78) u96 96),Z890,Z890⟩,⟨(R (R Z1604 u79 79) u96 96),(R Z5560 u109 109),(R (R Z1604 u79 79) u96 96),(R (R Z1604 u79 79) u96 96)⟩,⟨Z2623,Z6923,Z2623,Z2623⟩,⟨Z3613,(R Z7527 u46 46),Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3686,Z7641,(R u65 Z23 65)⟩,⟨Z967,(R Z4857 u78 78),Z967,Z967⟩,⟨Z1765,(R (R Z5597 u32 32) u96 96),Z1765,Z1765⟩,⟨Z2692,Z6953,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z219 65),Z3868,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1123,Z5191,Z1123,Z1123⟩,⟨Z1962,(R Z5682 u109 109),Z1962,Z1962⟩,⟨(R u53 Z2822 53),(R Z7091 u46 46),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z453,Z4266,Z453,Z453⟩,⟨(R Z1311 u58 58),(R (R Z5346 u32 32) u96 96),(R Z1311 u58 58),(R Z1311 u58 58)⟩,⟨Z2078,Z5862,Z2078,Z2078⟩,⟨(R Z3076 u58 58),Z7236,(R Z3076 u58 58),(R Z3076 u58 58)⟩⟩,⟨⟨Z669,(R Z4578 u106 106),Z669,Z669⟩,⟨(R (R Z1495 u89 89) u125 125),(R Z5473 u109 109),(R (R Z1495 u89 89) u125 125),(R (R Z1495 u89 89) u125 125)⟩,⟨(R (R (R Z2399 u78 78) u106 106) u109 109),Z6827,(R (R (R Z2399 u78 78) u106 106) u109 109),(R (R (R Z2399 u78 78) u106 106) u109 109)⟩,⟨Z3460,Z7424,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3722,Z7689,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1004 68),(R Z4889 u78 78),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1818,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1818,Z1818⟩,⟨(R u53 Z2721 53),Z6992,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R Z279 u78 78),Z3890,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1156,(R (R (R Z5237 u32 32) u96 96) u106 106),Z1156,Z1156⟩,⟨Z1984,(R Z5729 u109 109),Z1984,Z1984⟩,⟨Z2878,Z7128,Z2878,Z2878⟩⟩,⟨⟨Z535,(R (R Z4370 u32 32) u96 96),Z535,Z535⟩,⟨Z1347,(R Z5373 u106 106),Z1347,Z1347⟩,⟨(R (R Z2162 u46 46) u58 58),Z6623,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3211,Z7281,Z3211,Z3211⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),Z4726,(R (R u15 Z730 15) u47 47),(R (R u15 Z730 15) u47 47)⟩,⟨Z1531,(R (R Z5517 u32 32) u96 96),Z1531,Z1531⟩,⟨(R u111 Z2481 111),Z6872,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3530,Z7453,Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3775,Z7739,(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),(R Z5080 u109 109),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u68 Z1859 68),(R (R (R Z5629 u32 32) u96 96) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2751 117),Z7038,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z340 4),(R Z4034 u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1179,(R Z5268 u106 106),Z1179,Z1179⟩,⟨(R u111 Z2018 111),(R (R Z5766 u106 106) u109 109),(R u111 Z2018 111),(R u111 Z2018 111)⟩,⟨(R u57 Z2920 57),Z7161,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z566 4),(R (R (R Z4440 u32 32) u96 96) u109 109),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R (R Z1393 u89 89) u123 123),Z5404,(R (R Z1393 u89 89) u123 123),(R (R Z1393 u89 89) u123 123)⟩,⟨Z2246,Z6740,Z2246,Z2246⟩,⟨Z3317,Z7333,Z3317,Z3317⟩⟩,⟨⟨(R u1 Z819 1),(R (R (R Z4813 u32 32) u78 78) u96 96),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u15 Z1570 15),(R (R Z5543 u106 106) u109 109),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨Z2576,Z6907,Z2576,Z2576⟩,⟨Z3577,Z7502,Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3808,(R Z7804 u46 46),(R u68 Z172 68)⟩,⟨Z1100,(R (R Z5121 u32 32) u96 96),Z1100,Z1100⟩,⟨(R Z1919 u109 109),(R (R Z5645 u32 32) u96 96),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2783 117),Z7068,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u68 Z378 68),(R (R Z4202 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨Z1231,Z5312,Z1231,Z1231⟩,⟨Z2055,Z5807,Z2055,Z2055⟩,⟨(R u57 Z3003 57),Z7192,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z614 15),(R (R Z4462 u32 32) u96 96),(R u15 Z614 15),(R u15 Z614 15)⟩,⟨(R Z1443 u96 96),(R (R Z5434 u32 32) u96 96),(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨(R Z2289 u106 106),Z6781,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3380,(R Z7366 u46 46),Z3380,Z3380⟩⟩,⟨⟨Z913,(R (R (R Z4836 u32 32) u78 78) u96 96),Z913,Z913⟩,⟨(R u65 Z1692 65),(R Z5565 u109 109),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2645,Z6927,Z2645,Z2645⟩,⟨Z3635,Z7555,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3645,Z7576,(R u1 Z6 1)⟩,⟨Z935,(R Z4842 u78 78),Z935,Z935⟩,⟨Z1724,Z5586,Z1724,Z1724⟩,⟨(R (R Z2661 u113 113) u123 123),Z6935,(R (R Z2661 u113 113) u123 123),(R (R Z2661 u113 113) u123 123)⟩⟩,⟨⟨(R u1 Z180 1),Z3835,(R Z7823 u46 46),(R u1 Z180 1)⟩,⟨Z1105,(R Z5128 u106 106),Z1105,Z1105⟩,⟨(R Z1945 u46 46),(R (R Z5650 u32 32) u96 96),(R Z1945 u46 46),(R Z1945 u46 46)⟩,⟨(R u117 Z2789 117),Z7074,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u1 Z395 1),Z4218,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 Z1242 57),Z5322,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2064,(R Z5830 u109 109),Z2064,Z2064⟩,⟨(R u57 Z3014 57),Z7197,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),(R Z4474 u106 106),(R (R (R Z649 u78 78) u79 79) u109 109),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨Z1449,(R (R Z5439 u32 32) u96 96),Z1449,Z1449⟩,⟨(R Z2294 u106 106),(R Z6789 u46 46),(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨Z3417,Z7386,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3692,Z7647,(R u65 Z29 65)⟩,⟨(R u4 Z976 4),(R (R Z4864 u78 78) u106 106),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1788,(R (R Z5602 u32 32) u96 96),Z1788,Z1788⟩,⟨Z2699,Z6971,Z2699,Z2699⟩⟩,⟨⟨Z248,Z3877,Z248,Z248⟩,⟨Z1128,(R Z5200 u109 109),Z1128,Z1128⟩,⟨Z1967,(R Z5708 u106 106),Z1967,Z1967⟩,⟨(R u117 Z2843 117),Z7107,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R Z487 u78 78),Z4302,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1326,(R (R Z5351 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u57 Z2086 57),Z6253,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R Z3103 u123 123) u128 128),Z7251,(R (R Z3103 u123 123) u128 128),(R (R Z3103 u123 123) u128 128)⟩⟩,⟨⟨(R u15 Z707 15),Z4606,(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1500,Z5501,Z1500,Z1500⟩,⟨(R u111 Z2444 111),Z6843,(R u111 Z2444 111),(R u111 Z2444 111)⟩,⟨Z3471,Z7432,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3729,Z7699,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1013 68),(R Z4894 u78 78),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1831 4),(R (R Z5618 u32 32) u96 96),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2728 53),(R Z7005 u46 46),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u15 Z301 15),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u15 Z301 15),(R u15 Z301 15)⟩,⟨Z1163,(R (R Z5242 u32 32) u96 96),Z1163,Z1163⟩,⟨(R Z2003 u47 47),Z5746,(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨Z2897,Z7137,Z2897,Z2897⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4424 u32 32) u96 96),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1364,(R Z5381 u106 106),Z1364,Z1364⟩,⟨(R Z2210 u47 47),Z6719,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R u64 Z3266 64),Z7296,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4771 u32 32) u78 78) u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z5524 u109 109),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R u111 Z2489 111),Z6886,(R u111 Z2489 111),(R u111 Z2489 111)⟩,⟨Z3540,(R Z7464 u46 46),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3784,Z7754,(R u68 Z161 68)⟩,⟨(R u117 Z1067 117),(R Z5094 u109 109),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1865,(R (R Z5634 u32 32) u96 96),Z1865,Z1865⟩,⟨(R u53 Z2756 53),Z7053,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z351 4),Z4126,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R Z1203 u32 32),(R Z5277 u109 109),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2030,(R Z5777 u106 106),Z2030,Z2030⟩,⟨(R u57 Z2928 57),Z7176,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4450 u32 32) u96 96),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1404,Z5414,Z1404,Z1404⟩,⟨Z2259,Z6748,Z2259,Z2259⟩,⟨Z3339,Z7343,Z3339,Z3339⟩⟩,⟨⟨(R (R Z859 u89 89) u113 113),(R Z4825 u78 78),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1592,(R Z5550 u106 106),Z1592,Z1592⟩,⟨Z2598,Z6912,Z2598,Z2598⟩,⟨Z3586,Z7516,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3671,(R Z7584 u46 46),(R u1 Z14 1)⟩,⟨Z942,(R Z4848 u78 78),Z942,Z942⟩,⟨Z1736,(R (R (R Z5590 u32 32) u96 96) u109 109),Z1736,Z1736⟩,⟨Z2667,Z6939,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z206 65),Z3841,(R Z7844 u46 46),(R u65 Z206 65)⟩,⟨Z1114,(R Z5153 u106 106),Z1114,Z1114⟩,⟨(R Z1950 u46 46),Z5658,(R Z1950 u46 46),(R Z1950 u46 46)⟩,⟨(R u53 Z2809 53),Z7080,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4238,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1291,Z5339,Z1291,Z1291⟩,⟨Z2068,(R Z5836 u109 109),Z2068,Z2068⟩,⟨(R u64 Z3058 64),Z7217,(R u64 Z3058 64),(R u64 Z3058 64)⟩⟩,⟨⟨Z655,Z4502,Z655,Z655⟩,⟨Z1471,Z5452,Z1471,Z1471⟩,⟨(R Z2320 u46 46),Z6798,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨Z3424,Z7400,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3710,Z7658,(R u65 Z33 65)⟩,⟨(R u4 Z984 4),(R Z4873 u78 78),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1805,(R (R Z5606 u32 32) u96 96),Z1805,Z1805⟩,⟨Z2710,(R Z6978 u46 46),Z2710,Z2710⟩⟩,⟨⟨Z254,Z3881,Z254,Z254⟩,⟨Z1137,(R (R Z5222 u32 32) u96 96),Z1137,Z1137⟩,⟨Z1971,(R Z5715 u106 106),Z1971,Z1971⟩,⟨(R u117 Z2847 117),Z7116,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z492 u78 78) u106 106),(R (R Z4318 u32 32) u96 96),(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1331,Z5356,Z1331,Z1331⟩,⟨(R u57 Z2100 57),Z6493,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7263,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z713 15),(R Z4640 u109 109),(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1508,(R (R Z5510 u32 32) u96 96),Z1508,Z1508⟩,⟨(R u111 (R Z2452 u79 79) 111),Z6851,(R u111 (R Z2452 u79 79) 111),(R u111 (R Z2452 u79 79) 111)⟩,⟨Z3493,(R Z7440 u46 46),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3735,(R Z7719 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R Z4900 u78 78),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u4 Z1837 4),(R (R Z5622 u32 32) u96 96),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2735 53),(R Z7012 u46 46),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z329 u79 79),(R (R Z4010 u78 78) u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1167,(R (R Z5246 u32 32) u96 96),Z1167,Z1167⟩,⟨(R u111 Z2008 111),(R Z5756 u106 106),(R u111 Z2008 111),(R u111 Z2008 111)⟩,⟨(R Z2906 u128 128),Z7143,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1373,Z5388,Z1373,Z1373⟩,⟨(R u111 Z2222 111),(R Z6727 u46 46),(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨(R u64 Z3272 64),Z7300,(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),(R Z4793 u78 78),(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1553,(R Z5532 u106 106),Z1553,Z1553⟩,⟨Z2498,Z6896,Z2498,Z2498⟩,⟨Z3550,Z7477,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3791,(R Z7764 u46 46),(R u68 Z165 68)⟩,⟨Z1082,Z5114,Z1082,Z1082⟩,⟨(R u53 Z1885 53),(R (R Z5638 u32 32) u96 96),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2760 53),Z7058,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z365 68),(R Z4160 u109 109),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1211,(R Z5288 u109 109),Z1211,Z1211⟩,⟨Z2036,(R Z5787 u106 106),Z2036,Z2036⟩,⟨(R u122 (R u121 Z2976 121) 122),Z7180,(R u122 (R u121 Z2976 121) 122),(R u122 (R u121 Z2976 121) 122)⟩⟩,⟨⟨(R u68 Z590 68),(R (R Z4455 u32 32) u96 96),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R Z1420 u32 32),Z5420,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2268,Z6768,Z2268,Z2268⟩,⟨Z3353,Z7355,Z3353,Z3353⟩⟩,⟨⟨Z882,(R (R (R Z4829 u32 32) u78 78) u96 96),Z882,Z882⟩,⟨(R Z1601 u96 96),Z5557,(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R u122 Z2606 122),Z6920,(R u122 Z2606 122),(R u122 Z2606 122)⟩,⟨Z3594,Z7522,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3682,(R Z7601 u46 46),(R u65 Z20 65)⟩,⟨Z961,(R Z4852 u78 78),Z961,Z961⟩,⟨(R Z1762 u106 106),(R (R Z5594 u32 32) u96 96),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2681,Z6944,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z213 65),Z3861,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1118,Z5177,Z1118,Z1118⟩,⟨Z1957,(R Z5670 u106 106),Z1957,Z1957⟩,⟨(R u53 Z2819 53),Z7087,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z446,(R (R Z4262 u32 32) u96 96),Z446,Z446⟩,⟨Z1302,(R (R Z5343 u32 32) u96 96),Z1302,Z1302⟩,⟨Z2073,Z5855,Z2073,Z2073⟩,⟨(R u64 Z3070 64),Z7229,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z663,(R (R Z4558 u106 106) u109 109),Z663,Z663⟩,⟨Z1476,Z5462,Z1476,Z1476⟩,⟨(R (R (R Z2396 u78 78) u106 106) u109 109),Z6821,(R (R (R Z2396 u78 78) u106 106) u109 109),(R (R (R Z2396 u78 78) u106 106) u109 109)⟩,⟨Z3451,Z7411,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3718,(R Z7678 u46 46),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4880 u78 78) u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1815,(R (R (R Z5610 u32 32) u96 96) u106 106),Z1815,Z1815⟩,⟨Z2716,Z6986,Z2716,Z2716⟩⟩,⟨⟨(R Z275 u78 78),Z3885,(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1153,Z5233,Z1153,Z1153⟩,⟨Z1975,(R Z5726 u109 109),Z1975,Z1975⟩,⟨Z2865,Z7123,Z2865,Z2865⟩⟩,⟨⟨Z522,Z4344,Z522,Z522⟩,⟨Z1342,Z5362,Z1342,Z1342⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6517 u46 46),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u122 Z3203 122),(R Z7274 u46 46),(R u122 Z3203 122),(R u122 Z3203 122)⟩⟩,⟨⟨(R u15 Z722 15),Z4672,(R u15 Z722 15),(R u15 Z722 15)⟩,⟨Z1518,(R (R Z5514 u32 32) u96 96),Z1518,Z1518⟩,⟨Z2472,(R Z6865 u46 46),Z2472,Z2472⟩,⟨Z3505,Z7448,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3741,Z7733,(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),(R Z5065 u109 109),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u68 Z1853 68),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2741 117),(R Z7027 u46 46),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z334,(R (R Z4019 u78 78) u109 109),Z334,Z334⟩,⟨Z1176,(R Z5260 u109 109),Z1176,Z1176⟩,⟨Z2013,(R Z5760 u106 106),Z2013,Z2013⟩,⟨(R Z2910 u128 128),(R Z7154 u46 46),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R (R Z4437 u32 32) u96 96) u109 109),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R (R Z1390 u89 89) u123 123),(R Z5393 u109 109),(R (R Z1390 u89 89) u123 123),(R (R Z1390 u89 89) u123 123)⟩,⟨Z2242,Z6736,Z2242,Z2242⟩,⟨(R u64 Z3281 64),Z7305,(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩,⟨⟨(R (R Z810 u78 78) u96 96),(R Z4801 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨(R u15 Z1567 15),Z5539,(R u15 Z1567 15),(R u15 Z1567 15)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6902,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3569,Z7491,Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3803,Z7797,(R u68 Z169 68)⟩,⟨Z1093,(R (R Z5118 u32 32) u96 96),Z1093,Z1093⟩,⟨(R u117 Z1907 117),(R (R Z5642 u32 32) u96 96),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2780 117),Z7063,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u68 Z372 68),Z4188,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1224,Z5309,Z1224,Z1224⟩,⟨Z2050,(R Z5791 u109 109),Z2050,Z2050⟩,⟨(R u57 Z3000 57),Z7189,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u15 Z602 15),(R (R Z4459 u32 32) u96 96),(R u15 Z602 15),(R u15 Z602 15)⟩,⟨Z1430,(R (R Z5431 u32 32) u96 96),Z1430,Z1430⟩,⟨Z2278,(R Z6775 u46 46),Z2278,Z2278⟩,⟨Z3373,Z7360,Z3373,Z3373⟩⟩,⟨⟨Z901,(R (R (R Z4833 u32 32) u78 78) u96 96),Z901,Z901⟩,⟨(R Z1605 u79 79),(R Z5562 u109 109),(R Z1605 u79 79),(R Z1605 u79 79)⟩,⟨Z2634,Z6924,Z2634,Z2634⟩,⟨Z3620,(R Z7535 u46 46),Z3620,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3688,Z7643,(R u65 Z24 65)⟩,⟨Z968,(R Z4858 u78 78),Z968,Z968⟩,⟨Z1770,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1770,Z1770⟩,⟨Z2693,Z6957,Z2693,Z2693⟩⟩,⟨⟨Z225,Z3873,Z225,Z225⟩,⟨Z1124,Z5192,Z1124,Z1124⟩,⟨Z1963,(R Z5684 u109 109),Z1963,Z1963⟩,⟨(R u117 Z2833 117),Z7093,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z459,Z4278,Z459,Z459⟩,⟨(R Z1312 u58 58),(R (R Z5347 u32 32) u96 96),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2079,Z5868,Z2079,Z2079⟩,⟨(R u122 Z3092 122),Z7238,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨(R Z675 u46 46),(R Z4580 u106 106),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨(R (R Z1496 u89 89) u125 125),(R Z5483 u109 109),(R (R Z1496 u89 89) u125 125),(R (R Z1496 u89 89) u125 125)⟩,⟨(R (R Z2400 u78 78) u106 106),Z6829,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨Z3462,Z7425,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3724,Z7691,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1006 68),(R Z4890 u78 78),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1822 4),(R (R (R Z5614 u32 32) u96 96) u106 106),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2722 53),Z6995,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z280 u78 78),(R (R Z3923 u32 32) u96 96),(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1157,(R (R Z5238 u32 32) u96 96),Z1157,Z1157⟩,⟨Z1987,(R Z5730 u109 109),Z1987,Z1987⟩,⟨(R u64 Z2879 64),Z7131,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R Z540 u79 79),(R (R Z4372 u32 32) u96 96),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1348,(R (R Z5374 u106 106) u109 109),Z1348,Z1348⟩,⟨Z2189,Z6713,Z2189,Z2189⟩,⟨(R Z3237 u47 47),(R Z7283 u46 46),(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),Z4728,(R (R u15 Z731 15) u47 47),(R (R u15 Z731 15) u47 47)⟩,⟨Z1533,(R (R Z5518 u32 32) u96 96),Z1533,Z1533⟩,⟨(R u111 Z2482 111),(R Z6874 u46 46),(R u111 Z2482 111),(R u111 Z2482 111)⟩,⟨Z3531,Z7455,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3776,Z7742,(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),Z5084,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u68 Z1860 68),(R (R (R Z5630 u32 32) u96 96) u109 109),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R (R u117 (R Z2752 u113 113) 117) u125 125),Z7042,(R (R u117 (R Z2752 u113 113) 117) u125 125),(R (R u117 (R Z2752 u113 113) 117) u125 125)⟩⟩,⟨⟨(R u4 Z341 4),(R Z4038 u78 78),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1180,(R (R Z5269 u106 106) u109 109),Z1180,Z1180⟩,⟨(R u111 Z2021 111),(R (R Z5767 u106 106) u109 109),(R u111 Z2021 111),(R u111 Z2021 111)⟩,⟨(R u57 Z2921 57),(R Z7163 u46 46),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4442 u32 32) u96 96),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1394,Z5406,Z1394,Z1394⟩,⟨Z2248,Z6742,Z2248,Z2248⟩,⟨Z3319,Z7334,Z3319,Z3319⟩⟩,⟨⟨(R u1 Z825 1),(R Z4815 u78 78),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1571,(R Z5544 u106 106),Z1571,Z1571⟩,⟨(R Z2581 u58 58),Z6908,(R Z2581 u58 58),(R Z2581 u58 58)⟩,⟨Z3579,(R Z7508 u46 46),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3809,(R Z7808 u46 46),(R u68 Z173 68)⟩,⟨Z1101,(R (R Z5123 u32 32) u96 96),Z1101,Z1101⟩,⟨Z1924,(R (R Z5646 u32 32) u96 96),Z1924,Z1924⟩,⟨(R u117 Z2785 117),Z7069,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4203 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R Z1232 u96 96),(R (R Z5314 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2056,Z5816,Z2056,Z2056⟩,⟨(R u57 Z3010 57),Z7193,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4463 u32 32) u96 96),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1444,(R (R (R Z5435 u32 32) u96 96) u109 109),Z1444,Z1444⟩,⟨(R Z2290 u106 106),Z6782,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3385,(R Z7373 u46 46),Z3385,Z3385⟩⟩,⟨⟨Z914,(R (R (R Z4837 u32 32) u78 78) u96 96),Z914,Z914⟩,⟨(R u65 Z1698 65),Z5568,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2646,(R Z6928 u46 46),Z2646,Z2646⟩,⟨Z3637,(R Z7562 u46 46),Z3637,Z3637⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3647,Z7578,(R u1 Z7 1)⟩,⟨Z938,(R Z4845 u78 78),Z938,Z938⟩,⟨Z1729,(R (R Z5587 u32 32) u96 96),Z1729,Z1729⟩,⟨(R (R Z2663 u113 113) u123 123),Z6936,(R (R Z2663 u113 113) u123 123),(R (R Z2663 u113 113) u123 123)⟩⟩,⟨⟨(R u1 Z181 1),Z3837,(R Z7828 u46 46),(R u1 Z181 1)⟩,⟨Z1108,Z5145,Z1108,Z1108⟩,⟨(R Z1946 u46 46),(R (R Z5651 u32 32) u96 96),(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨Z2806,Z7076,Z2806,Z2806⟩⟩,⟨⟨(R u1 Z398 1),(R Z4222 u109 109),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1248 57),(R (R Z5327 u32 32) u96 96),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2065,(R Z5831 u109 109),Z2065,Z2065⟩,⟨(R u57 Z3015 57),(R Z7198 u46 46),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4476 u106 106),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1452,(R (R Z5440 u32 32) u96 96),Z1452,Z1452⟩,⟨(R (R Z2316 u46 46) u47 47),Z6795,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,⟨Z3418,(R Z7388 u46 46),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3696,(R Z7648 u46 46),(R u65 Z30 65)⟩,⟨(R u4 Z978 4),(R (R Z4865 u78 78) u106 106),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1789,(R (R Z5603 u32 32) u96 96),Z1789,Z1789⟩,⟨Z2701,Z6972,Z2701,Z2701⟩⟩,⟨⟨Z249,Z3878,Z249,Z249⟩,⟨Z1129,Z5202,Z1129,Z1129⟩,⟨Z1968,(R (R Z5709 u106 106) u109 109),Z1968,Z1968⟩,⟨(R u117 Z2844 117),Z7108,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4309,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨(R u122 Z1327 122),Z5352,(R u122 Z1327 122),(R u122 Z1327 122)⟩,⟨(R u57 Z2089 57),Z6453,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z7253 u46 46),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z708 15),Z4610,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1505,Z5505,Z1505,Z1505⟩,⟨(R u111 (R (R Z2449 u79 79) u109 109) 111),(R Z6844 u46 46),(R u111 (R (R Z2449 u79 79) u109 109) 111),(R u111 (R (R Z2449 u79 79) u109 109) 111)⟩,⟨Z3472,Z7434,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3730,(R Z7701 u46 46),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1015 68),(R Z4895 u78 78),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u4 Z1833 4),(R (R Z5619 u32 32) u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2729 53),Z7007,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z304,(R (R (R Z4000 u32 32) u78 78) u96 96),Z304,Z304⟩,⟨Z1164,(R (R Z5243 u32 32) u96 96),Z1164,Z1164⟩,⟨Z2004,Z5749,Z2004,Z2004⟩,⟨Z2898,Z7138,Z2898,Z2898⟩⟩,⟨⟨Z546,(R (R Z4426 u32 32) u96 96),Z546,Z546⟩,⟨Z1366,(R Z5382 u109 109),Z1366,Z1366⟩,⟨(R Z2212 u47 47),Z6720,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R u64 Z3267 64),Z7297,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u15 Z765 15),(R Z4781 u78 78),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R (R Z1550 u78 78) u96 96),Z5526,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨Z2491,Z6890,Z2491,Z2491⟩,⟨Z3543,(R Z7470 u46 46),Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3786,(R Z7755 u46 46),(R u68 Z162 68)⟩,⟨(R u117 Z1069 117),Z5101,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1871,(R (R Z5635 u32 32) u96 96),Z1871,Z1871⟩,⟨(R u53 Z2757 53),Z7055,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u4 Z352 4),Z4132,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1205,Z5282,Z1205,Z1205⟩,⟨Z2032,(R Z5781 u106 106),Z2032,Z2032⟩,⟨(R (R u57 Z2929 57) u58 58),Z7177,(R (R u57 Z2929 57) u58 58),(R (R u57 Z2929 57) u58 58)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4452 u32 32) u96 96),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R Z1415 u32 32),Z5416,(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2264,(R Z6760 u46 46),Z2264,Z2264⟩,⟨Z3341,Z7344,Z3341,Z3341⟩⟩,⟨⟨Z864,(R (R (R Z4826 u32 32) u78 78) u96 96),Z864,Z864⟩,⟨Z1594,(R Z5551 u109 109),Z1594,Z1594⟩,⟨(R u122 Z2600 122),(R Z6913 u46 46),(R u122 Z2600 122),(R u122 Z2600 122)⟩,⟨Z3589,Z7517,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3674,Z7586,(R u1 Z16 1)⟩,⟨Z950,(R (R Z4849 u78 78) u106 106),Z950,Z950⟩,⟨Z1738,(R (R Z5591 u32 32) u96 96),Z1738,Z1738⟩,⟨Z2668,Z6940,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z207 65),Z3854,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1115,(R Z5157 u109 109),Z1115,Z1115⟩,⟨Z1952,Z5661,Z1952,Z1952⟩,⟨(R u53 Z2810 53),Z7083,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z424 65),Z4242,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1296,(R (R Z5340 u32 32) u96 96),Z1296,Z1296⟩,⟨Z2070,(R Z5837 u109 109),Z2070,Z2070⟩,⟨(R u64 Z3059 64),Z7220,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩,⟨⟨Z657,Z4504,Z657,Z657⟩,⟨Z1472,Z5455,Z1472,Z1472⟩,⟨(R Z2321 u47 47),(R Z6802 u46 46),(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨Z3427,Z7401,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3712,(R Z7663 u46 46),(R u65 Z34 65)⟩,⟨(R u4 Z986 4),(R Z4874 u78 78),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1808,(R (R Z5607 u32 32) u96 96),Z1808,Z1808⟩,⟨Z2713,Z6980,Z2713,Z2713⟩⟩,⟨⟨Z257,Z3882,Z257,Z257⟩,⟨Z1146,(R Z5227 u109 109),Z1146,Z1146⟩,⟨Z1972,(R Z5717 u109 109),Z1972,Z1972⟩,⟨(R u117 Z2848 117),Z7118,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z493,(R (R Z4320 u32 32) u96 96),Z493,Z493⟩,⟨(R u122 Z1334 122),Z5357,(R u122 Z1334 122),(R u122 Z1334 122)⟩,⟨Z2140,Z6497,Z2140,Z2140⟩,⟨Z3158,Z7265,Z3158,Z3158⟩⟩,⟨⟨(R u15 Z716 15),(R Z4644 u109 109),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1509,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1509,Z1509⟩,⟨(R u111 (R (R Z2453 u79 79) u109 109) 111),(R Z6852 u46 46),(R u111 (R (R Z2453 u79 79) u109 109) 111),(R u111 (R (R Z2453 u79 79) u109 109) 111)⟩,⟨Z3495,Z7444,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3737,Z7721,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R Z4902 u78 78),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1838 4),(R (R Z5623 u32 32) u96 96),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2736 53),(R Z7018 u46 46),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z330,(R (R Z4012 u78 78) u106 106),Z330,Z330⟩,⟨Z1169,(R Z5248 u106 106),Z1169,Z1169⟩,⟨Z2010,(R Z5757 u106 106),Z2010,Z2010⟩,⟨(R Z2907 u128 128),Z7147,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1375,Z5389,Z1375,Z1375⟩,⟨Z2224,Z6732,Z2224,Z2224⟩,⟨(R u64 Z3275 64),Z7301,(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩,⟨⟨(R (R (R Z807 u78 78) u79 79) u96 96),(R Z4795 u78 78),(R (R (R Z807 u78 78) u79 79) u96 96),(R (R (R Z807 u78 78) u79 79) u96 96)⟩,⟨Z1564,Z5533,Z1564,Z1564⟩,⟨(R Z2506 u128 128),(R Z6897 u46 46),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3563,(R Z7479 u46 46),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3799,(R Z7772 u46 46),(R u68 Z166 68)⟩,⟨Z1087,(R (R Z5115 u32 32) u96 96),Z1087,Z1087⟩,⟨(R u53 Z1888 53),(R (R Z5639 u32 32) u96 96),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2761 53),Z7059,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z366 68),Z4172,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1212,(R Z5289 u109 109),Z1212,Z1212⟩,⟨Z2038,(R Z5788 u106 106),Z2038,Z2038⟩,⟨(R u122 (R u121 Z2977 121) 122),Z7181,(R u122 (R u121 Z2977 121) 122),(R u122 (R u121 Z2977 121) 122)⟩⟩,⟨⟨(R u68 Z592 68),(R (R Z4456 u32 32) u96 96),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1423,Z5422,Z1423,Z1423⟩,⟨Z2274,Z6769,Z2274,Z2274⟩,⟨Z3355,Z7356,Z3355,Z3355⟩⟩,⟨⟨Z885,(R (R (R (R Z4830 u32 32) u78 78) u96 96) u109 109),Z885,Z885⟩,⟨(R (R Z1602 u79 79) u96 96),Z5558,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R Z2609 u113 113),Z6921,(R Z2609 u113 113),(R Z2609 u113 113)⟩,⟨Z3595,Z7523,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3683,Z7633,(R u65 Z21 65)⟩,⟨Z964,(R Z4855 u78 78),Z964,Z964⟩,⟨(R Z1763 u106 106),(R (R Z5595 u32 32) u96 96),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2690,Z6946,Z2690,Z2690⟩⟩,⟨⟨(R u65 Z214 65),Z3862,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1119,Z5188,Z1119,Z1119⟩,⟨Z1959,(R Z5671 u106 106),Z1959,Z1959⟩,⟨(R u53 Z2820 53),Z7089,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z447,(R (R Z4263 u32 32) u96 96),Z447,Z447⟩,⟨Z1305,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1305,Z1305⟩,⟨Z2076,Z5859,Z2076,Z2076⟩,⟨(R u64 Z3071 64),Z7232,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨Z664,(R (R Z4560 u106 106) u109 109),Z664,Z664⟩,⟨Z1481,Z5463,Z1481,Z1481⟩,⟨(R (R (R Z2397 u78 78) u106 106) u109 109),Z6823,(R (R (R Z2397 u78 78) u106 106) u109 109),(R (R (R Z2397 u78 78) u106 106) u109 109)⟩,⟨Z3456,(R Z7419 u46 46),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3719,(R Z7683 u46 46),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4882 u78 78) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1816,(R (R (R Z5611 u32 32) u96 96) u106 106),Z1816,Z1816⟩,⟨Z2717,Z6987,Z2717,Z2717⟩⟩,⟨⟨(R Z276 u78 78),Z3886,(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1154,(R (R Z5235 u32 32) u96 96),Z1154,Z1154⟩,⟨Z1976,(R Z5727 u109 109),Z1976,Z1976⟩,⟨(R u64 Z2876 64),(R Z7124 u46 46),(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨Z523,Z4360,Z523,Z523⟩,⟨Z1344,(R Z5365 u109 109),Z1344,Z1344⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6519 u46 46),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3204,Z7278,Z3204,Z3204⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),Z4704,(R (R u15 Z728 15) u47 47),(R (R u15 Z728 15) u47 47)⟩,⟨Z1519,(R (R Z5515 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u64 Z2473 64),Z6869,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3506,(R Z7449 u46 46),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3756,Z7736,(R u4 Z154 4)⟩,⟨(R u117 Z1053 117),Z5074,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u68 Z1854 68),(R (R (R Z5627 u32 32) u96 96) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2744 117),(R Z7032 u46 46),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z335 4),(R (R Z4020 u78 78) u109 109),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1177,Z5261,Z1177,Z1177⟩,⟨(R u111 Z2014 111),(R (R Z5763 u106 106) u109 109),(R u111 Z2014 111),(R u111 Z2014 111)⟩,⟨(R Z2911 u128 128),Z7158,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R (R Z4438 u32 32) u96 96) u109 109),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R (R Z1391 u89 89) u123 123),Z5402,(R (R Z1391 u89 89) u123 123),(R (R Z1391 u89 89) u123 123)⟩,⟨Z2243,Z6737,Z2243,Z2243⟩,⟨(R u64 Z3285 64),(R Z7316 u46 46),(R u64 Z3285 64),(R u64 Z3285 64)⟩⟩,⟨⟨(R u1 Z814 1),(R Z4802 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,Z5541,Z1568,Z1568⟩,⟨Z2560,Z6905,Z2560,Z2560⟩,⟨Z3570,Z7492,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3805,(R Z7799 u46 46),(R u68 Z170 68)⟩,⟨Z1097,(R (R (R Z5119 u32 32) u96 96) u109 109),Z1097,Z1097⟩,⟨(R u117 Z1909 117),(R (R Z5643 u32 32) u96 96),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2781 117),(R Z7064 u46 46),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u68 Z373 68),Z4190,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1229 u96 96),Z5310,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2052,(R Z5793 u109 109),Z2052,Z2052⟩,⟨(R u57 Z3001 57),Z7190,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z603 15),(R (R Z4460 u32 32) u96 96),(R u15 Z603 15),(R u15 Z603 15)⟩,⟨(R Z1441 u96 96),(R (R Z5432 u32 32) u96 96),(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2285,Z6779,Z2285,Z2285⟩,⟨Z3375,Z7364,Z3375,Z3375⟩⟩,⟨⟨Z908,(R (R (R Z4834 u32 32) u78 78) u96 96),Z908,Z908⟩,⟨(R u1 Z1663 1),(R Z5563 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2635,Z6925,Z2635,Z2635⟩,⟨Z3632,(R Z7542 u46 46),Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3689,Z7644,(R u65 Z25 65)⟩,⟨Z969,(R (R Z4859 u78 78) u106 106),Z969,Z969⟩,⟨Z1776,(R (R Z5599 u32 32) u96 96),Z1776,Z1776⟩,⟨Z2694,Z6960,Z2694,Z2694⟩⟩,⟨⟨Z228,Z3874,Z228,Z228⟩,⟨Z1125,(R (R Z5195 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1964,(R Z5685 u109 109),Z1964,Z1964⟩,⟨(R u117 Z2834 117),Z7096,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z461,(R Z4282 u109 109),Z461,Z461⟩,⟨(R Z1313 u58 58),(R (R Z5348 u32 32) u96 96),(R Z1313 u58 58),(R Z1313 u58 58)⟩,⟨Z2080,Z5871,Z2080,Z2080⟩,⟨(R u122 Z3093 122),Z7239,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨(R Z676 u46 46),(R Z4587 u106 106),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨(R Z1497 u125 125),(R Z5485 u109 109),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u111 Z2432 111),Z6830,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3464,Z7428,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3725,Z7692,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1008 68),(R Z4891 u78 78),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1825 4),(R (R (R Z5615 u32 32) u96 96) u106 106),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2724 53),(R Z6997 u46 46),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z281,(R Z3982 u78 78),Z281,Z281⟩,⟨Z1158,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1158,Z1158⟩,⟨(R Z1998 u47 47),(R Z5731 u109 109),(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨Z2891,Z7132,Z2891,Z2891⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4421 u32 32) u96 96),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1349,(R Z5375 u106 106),Z1349,Z1349⟩,⟨Z2198,Z6715,Z2198,Z2198⟩,⟨(R u111 Z3257 111),(R Z7288 u46 46),(R u111 Z3257 111),(R u111 Z3257 111)⟩⟩,⟨⟨Z758,(R (R (R Z4755 u32 32) u78 78) u96 96),Z758,Z758⟩,⟨Z1535,(R (R Z5519 u32 32) u96 96),Z1535,Z1535⟩,⟨(R u111 Z2484 111),(R Z6879 u46 46),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3534,Z7456,Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3778,(R Z7744 u46 46),(R u4 Z158 4)⟩,⟨(R u117 Z1062 117),Z5086,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u68 Z1862 68),(R (R (R Z5631 u32 32) u96 96) u109 109),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2753,Z7044,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z345 4),(R Z4047 u78 78),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1181,(R Z5271 u106 106),Z1181,Z1181⟩,⟨Z2022,(R Z5768 u106 106),Z2022,Z2022⟩,⟨(R u57 Z2922 57),Z7165,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4444 u32 32) u96 96),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1396,Z5407,Z1396,Z1396⟩,⟨Z2254,Z6743,Z2254,Z2254⟩,⟨Z3331,Z7337,Z3331,Z3331⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4816 u78 78) u106 106),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u15 Z1572 15),(R Z5547 u106 106),(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R Z2582 u58 58),Z6909,(R Z2582 u58 58),(R Z2582 u58 58)⟩,⟨Z3581,Z7510,Z3581,Z3581⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),Z3823,Z7810,(R u68 Z174 68)⟩,⟨Z1102,(R (R Z5124 u32 32) u96 96),Z1102,Z1102⟩,⟨Z1937,(R (R Z5647 u32 32) u96 96),Z1937,Z1937⟩,⟨(R u117 Z2786 117),Z7070,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z387,(R (R Z4204 u32 32) u96 96),Z387,Z387⟩,⟨(R Z1233 u96 96),(R Z5317 u106 106),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2058,(R Z5823 u109 109),Z2058,Z2058⟩,⟨(R u57 Z3011 57),Z7194,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4464 u32 32) u96 96),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R Z1445 u96 96),(R (R Z5436 u32 32) u96 96),(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨(R Z2291 u106 106),Z6783,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3412,(R Z7379 u46 46),Z3412,Z3412⟩⟩,⟨⟨Z915,(R Z4838 u78 78),Z915,Z915⟩,⟨Z1712,Z5571,Z1712,Z1712⟩,⟨Z2649,Z6932,Z2649,Z2649⟩,⟨Z3641,Z7567,Z3641,Z3641⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3649,Z7579,(R u1 Z8 1)⟩,⟨Z940,(R Z4846 u78 78),Z940,Z940⟩,⟨Z1734,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1734,Z1734⟩,⟨(R (R Z2665 u113 113) u123 123),Z6937,(R (R Z2665 u113 113) u123 123),(R (R Z2665 u113 113) u123 123)⟩⟩,⟨⟨(R u1 Z186 1),Z3839,(R Z7833 u46 46),(R u1 Z186 1)⟩,⟨Z1110,Z5147,Z1110,Z1110⟩,⟨(R Z1948 u46 46),(R (R Z5652 u32 32) u96 96),(R Z1948 u46 46),(R Z1948 u46 46)⟩,⟨(R u53 Z2807 53),Z7077,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u1 Z404 1),Z4226,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨(R u57 Z1250 57),Z5336,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2066,(R Z5833 u109 109),Z2066,Z2066⟩,⟨Z3052,Z7200,Z3052,Z3052⟩⟩,⟨⟨Z653,Z4478,Z653,Z653⟩,⟨Z1469,(R (R Z5441 u32 32) u96 96),Z1469,Z1469⟩,⟨(R (R Z2318 u46 46) u47 47),Z6796,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,⟨Z3420,(R Z7393 u46 46),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3707,Z7650,(R u65 Z31 65)⟩,⟨(R u4 Z980 4),(R (R Z4867 u78 78) u106 106),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1790,(R (R Z5604 u32 32) u96 96),Z1790,Z1790⟩,⟨Z2703,Z6973,Z2703,Z2703⟩⟩,⟨⟨Z250,Z3879,Z250,Z250⟩,⟨Z1134,(R (R Z5209 u32 32) u96 96),Z1134,Z1134⟩,⟨Z1969,(R Z5713 u106 106),Z1969,Z1969⟩,⟨(R u117 Z2845 117),Z7112,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z490 u106 106),Z4311,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u122 Z1329 122),(R Z5353 u106 106),(R u122 Z1329 122),(R u122 Z1329 122)⟩,⟨(R u57 Z2093 57),Z6455,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7259,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z710 15),Z4616,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1506,Z5508,Z1506,Z1506⟩,⟨(R u111 (R (R Z2450 u79 79) u109 109) 111),Z6846,(R u111 (R (R Z2450 u79 79) u109 109) 111),(R u111 (R (R Z2450 u79 79) u109 109) 111)⟩,⟨Z3489,Z7435,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3732,(R Z7708 u46 46),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1016 68),(R Z4896 u78 78),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u4 Z1834 4),(R (R Z5620 u32 32) u96 96),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2731 53),Z7009,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z310,(R Z4002 u78 78),Z310,Z310⟩,⟨Z1165,(R (R Z5244 u32 32) u96 96),Z1165,Z1165⟩,⟨(R u111 Z2005 111),Z5752,(R u111 Z2005 111),(R u111 Z2005 111)⟩,⟨Z2901,Z7139,Z2901,Z2901⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4428 u32 32) u96 96),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1367,Z5384,Z1367,Z1367⟩,⟨(R Z2215 u47 47),Z6725,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨(R u64 Z3269 64),Z7298,(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩,⟨⟨(R Z784 u32 32),(R (R (R Z4786 u32 32) u78 78) u96 96),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R Z1551 u78 78),Z5529,(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨Z2493,Z6892,Z2493,Z2493⟩,⟨Z3547,Z7472,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3787,Z7757,(R u68 Z163 68)⟩,⟨Z1070,(R (R Z5102 u32 32) u96 96),Z1070,Z1070⟩,⟨(R u53 Z1874 53),(R (R Z5636 u32 32) u96 96),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2758 53),Z7056,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u4 Z353 4),(R (R Z4138 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1207 u32 32),(R Z5286 u109 109),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2033,(R Z5784 u106 106),Z2033,Z2033⟩,⟨(R u122 (R u121 Z2973 121) 122),Z7178,(R u122 (R u121 Z2973 121) 122),(R u122 (R u121 Z2973 121) 122)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4453 u32 32) u96 96),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1418,Z5417,Z1418,Z1418⟩,⟨Z2266,Z6764,Z2266,Z2266⟩,⟨Z3351,(R Z7349 u46 46),Z3351,Z3351⟩⟩,⟨⟨Z869,(R (R (R Z4827 u32 32) u78 78) u96 96),Z869,Z869⟩,⟨Z1597,Z5555,Z1597,Z1597⟩,⟨(R u122 Z2601 122),Z6915,(R u122 Z2601 122),(R u122 Z2601 122)⟩,⟨Z3591,(R Z7518 u46 46),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3675,Z7588,(R u1 Z17 1)⟩,⟨Z952,(R Z4850 u78 78),Z952,Z952⟩,⟨(R Z1760 u106 106),(R (R Z5592 u32 32) u96 96),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2671,Z6941,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z208 65),Z3858,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1116,Z5164,Z1116,Z1116⟩,⟨Z1954,(R Z5666 u106 106),Z1954,Z1954⟩,⟨(R u53 Z2817 53),Z7085,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R Z436 u89 89) u105 105),Z4250,(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨Z1299,(R (R Z5341 u32 32) u96 96),Z1299,Z1299⟩,⟨Z2071,Z5849,Z2071,Z2071⟩,⟨Z3062,(R Z7223 u46 46),Z3062,Z3062⟩⟩,⟨⟨Z658,Z4512,Z658,Z658⟩,⟨Z1473,(R Z5456 u109 109),Z1473,Z1473⟩,⟨Z2388,(R Z6814 u46 46),Z2388,Z2388⟩,⟨Z3428,Z7402,Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z35,Z3713,(R Z7674 u46 46),Z35⟩,⟨(R u4 Z987 4),(R (R Z4876 u78 78) u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1813,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1813,Z1813⟩,⟨Z2714,Z6982,Z2714,Z2714⟩⟩,⟨⟨Z264,Z3883,Z264,Z264⟩,⟨Z1150,Z5229,Z1150,Z1150⟩,⟨Z1973,Z5720,Z1973,Z1973⟩,⟨Z2857,Z7120,Z2857,Z2857⟩⟩,⟨⟨(R u15 Z512 15),Z4324,(R u15 Z512 15),(R u15 Z512 15)⟩,⟨(R Z1335 u89 89),Z5360,(R Z1335 u89 89),(R Z1335 u89 89)⟩,⟨Z2145,Z6509,Z2145,Z2145⟩,⟨(R u64 Z3173 64),(R Z7268 u46 46),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4648 u109 109),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1510,(R (R Z5512 u32 32) u96 96),Z1510,Z1510⟩,⟨Z2454,Z6854,Z2454,Z2454⟩,⟨Z3498,Z7445,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3738,(R Z7723 u46 46),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R Z4903 u78 78),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1848 68),(R (R Z5624 u32 32) u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2737 117),Z7022,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z332 u79 79),(R Z4014 u78 78),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1172,(R Z5250 u109 109),Z1172,Z1172⟩,⟨(R u111 Z2011 111),(R Z5758 u106 106),(R u111 Z2011 111),(R u111 Z2011 111)⟩,⟨Z2908,(R Z7148 u46 46),Z2908,Z2908⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4434 u32 32) u96 96),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1384,(R Z5391 u109 109),Z1384,Z1384⟩,⟨(R u111 Z2233 111),Z6733,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨(R u64 Z3276 64),Z7302,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R (R (R Z808 u78 78) u79 79) u96 96),(R Z4798 u78 78),(R (R (R Z808 u78 78) u79 79) u96 96),(R (R (R Z808 u78 78) u79 79) u96 96)⟩,⟨(R u15 Z1565 15),(R Z5534 u109 109),(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6899,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3566,(R Z7484 u46 46),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3800,(R Z7783 u46 46),(R u68 Z167 68)⟩,⟨Z1088,(R (R Z5116 u32 32) u96 96),Z1088,Z1088⟩,⟨(R u117 Z1900 117),(R (R Z5640 u32 32) u96 96),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2762 53),Z7060,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u68 Z367 68),Z4178,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1218,(R Z5290 u109 109),Z1218,Z1218⟩,⟨Z2040,(R Z5789 u109 109),Z2040,Z2040⟩,⟨(R u122 (R u121 Z2979 121) 122),Z7182,(R u122 (R u121 Z2979 121) 122),(R u122 (R u121 Z2979 121) 122)⟩⟩,⟨⟨Z595,(R (R Z4457 u32 32) u96 96),Z595,Z595⟩,⟨Z1424,Z5428,Z1424,Z1424⟩,⟨Z2275,Z6773,Z2275,Z2275⟩,⟨Z3357,Z7357,Z3357,Z3357⟩⟩,⟨⟨Z888,(R (R (R Z4831 u32 32) u78 78) u96 96),Z888,Z888⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z5559 u109 109),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2613,Z6922,Z2613,Z2613⟩,⟨Z3596,Z7525,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3684,(R Z7639 u46 46),(R u65 Z22 65)⟩,⟨Z966,(R Z4856 u78 78),Z966,Z966⟩,⟨(R Z1764 u106 106),(R (R Z5596 u32 32) u96 96),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2691,Z6952,Z2691,Z2691⟩⟩,⟨⟨(R u65 Z218 65),Z3866,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1122,Z5189,Z1122,Z1122⟩,⟨Z1961,(R Z5681 u109 109),Z1961,Z1961⟩,⟨(R u53 Z2821 53),Z7090,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z452,(R (R Z4264 u32 32) u96 96),Z452,Z452⟩,⟨(R Z1310 u58 58),(R (R Z5345 u32 32) u96 96),(R Z1310 u58 58),(R Z1310 u58 58)⟩,⟨Z2077,Z5861,Z2077,Z2077⟩,⟨Z3072,(R Z7234 u46 46),Z3072,Z3072⟩⟩,⟨⟨Z666,(R Z4562 u106 106),Z666,Z666⟩,⟨Z1487,(R Z5471 u106 106),Z1487,Z1487⟩,⟨(R (R Z2398 u78 78) u109 109),(R Z6825 u46 46),(R (R Z2398 u78 78) u109 109),(R (R Z2398 u78 78) u109 109)⟩,⟨Z3458,Z7423,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3721,Z7688,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1002 68),(R Z4885 u78 78),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1817,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1817,Z1817⟩,⟨Z2718,(R Z6988 u46 46),Z2718,Z2718⟩⟩,⟨⟨Z277,Z3889,Z277,Z277⟩,⟨Z1155,(R (R Z5236 u32 32) u96 96),Z1155,Z1155⟩,⟨Z1977,(R Z5728 u109 109),Z1977,Z1977⟩,⟨(R u64 Z2877 64),Z7126,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨Z529,Z4368,Z529,Z529⟩,⟨Z1346,Z5372,Z1346,Z1346⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6615 u46 46),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z3208 u125 125) u128 128),(R Z7279 u46 46),(R (R Z3208 u125 125) u128 128),(R (R Z3208 u125 125) u128 128)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),Z4720,(R (R u15 Z729 15) u47 47),(R (R u15 Z729 15) u47 47)⟩,⟨Z1520,(R (R Z5516 u32 32) u96 96),Z1520,Z1520⟩,⟨(R u64 Z2474 64),(R Z6870 u46 46),(R u64 Z2474 64),(R u64 Z2474 64)⟩,⟨Z3527,Z7451,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3763,(R Z7737 u46 46),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),(R (R Z5075 u32 32) u96 96),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1857 68),(R (R (R Z5628 u32 32) u96 96) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2745 117),Z7037,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u4 Z339 4),(R Z4032 u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1178,Z5265,Z1178,Z1178⟩,⟨Z2016,(R (R Z5765 u106 106) u109 109),Z2016,Z2016⟩,⟨(R u57 Z2919 57),(R Z7159 u46 46),(R u57 Z2919 57),(R u57 Z2919 57)⟩⟩,⟨⟨(R u4 Z564 4),(R (R (R Z4439 u32 32) u96 96) u109 109),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1392 u123 123),Z5403,(R Z1392 u123 123),(R Z1392 u123 123)⟩,⟨Z2245,Z6738,Z2245,Z2245⟩,⟨(R u64 (R Z3289 u32 32) 64),(R Z7328 u46 46),(R u64 (R Z3289 u32 32) 64),(R u64 (R Z3289 u32 32) 64)⟩⟩,⟨⟨(R u1 Z817 1),(R Z4810 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u15 Z1569 15),(R Z5542 u106 106),(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2573,Z6906,Z2573,Z2573⟩,⟨Z3575,Z7501,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3806,Z7801,(R u68 Z171 68)⟩,⟨Z1098,(R (R Z5120 u32 32) u96 96),Z1098,Z1098⟩,⟨(R u117 Z1913 117),(R (R Z5644 u32 32) u96 96),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2782 117),Z7066,(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u68 Z377 68),Z4198,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1230 u96 96),Z5311,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2053,(R Z5794 u109 109),Z2053,Z2053⟩,⟨(R u57 Z3002 57),Z7191,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z609,(R (R Z4461 u32 32) u96 96),Z609,Z609⟩,⟨(R Z1442 u96 96),(R (R (R Z5433 u32 32) u96 96) u106 106),(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2287,Z6780,Z2287,Z2287⟩,⟨Z3376,Z7365,Z3376,Z3376⟩⟩,⟨⟨Z911,(R (R (R Z4835 u32 32) u78 78) u96 96),Z911,Z911⟩,⟨(R u65 Z1689 65),(R Z5564 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2639,Z6926,Z2639,Z2639⟩,⟨Z3633,Z7544,Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3690,Z7645,(R u65 Z27 65)⟩,⟨Z970,(R (R Z4862 u78 78) u106 106),Z970,Z970⟩,⟨Z1782,(R (R (R Z5600 u32 32) u96 96) u109 109),Z1782,Z1782⟩,⟨Z2697,Z6964,Z2697,Z2697⟩⟩,⟨⟨Z242,Z3875,Z242,Z242⟩,⟨Z1126,Z5196,Z1126,Z1126⟩,⟨Z1965,Z5700,Z1965,Z1965⟩,⟨(R u117 Z2835 117),Z7098,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z462,Z4290,Z462,Z462⟩,⟨(R Z1314 u58 58),(R (R Z5349 u32 32) u96 96),(R Z1314 u58 58),(R Z1314 u58 58)⟩,⟨Z2081,Z6057,Z2081,Z2081⟩,⟨(R u122 Z3094 122),(R Z7244 u46 46),(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨(R Z677 u46 46),(R Z4588 u106 106),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨(R (R Z1498 u89 89) u125 125),Z5492,(R (R Z1498 u89 89) u125 125),(R (R Z1498 u89 89) u125 125)⟩,⟨(R u111 Z2433 111),(R Z6835 u46 46),(R u111 Z2433 111),(R u111 Z2433 111)⟩,⟨Z3467,Z7429,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3726,(R Z7693 u46 46),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4892 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1827 4),(R (R (R Z5616 u32 32) u96 96) u106 106),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2725 53),Z7003,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u15 Z289 15),(R Z3984 u78 78),(R u15 Z289 15),(R u15 Z289 15)⟩,⟨Z1160,(R (R Z5240 u32 32) u96 96),Z1160,Z1160⟩,⟨(R Z2001 u47 47),Z5737,(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨Z2892,(R Z7133 u46 46),Z2892,Z2892⟩⟩,⟨⟨Z543,(R (R Z4422 u32 32) u96 96),Z543,Z543⟩,⟨Z1351,(R Z5378 u106 106),Z1351,Z1351⟩,⟨Z2204,Z6716,Z2204,Z2204⟩,⟨(R (R (R Z3259 u123 123) u125 125) u128 128),Z7294,(R (R (R Z3259 u123 123) u125 125) u128 128),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩⟩,⟨⟨(R u15 Z759 15),(R (R Z4758 u78 78) u106 106),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z1547 u78 78) u96 96),(R (R Z5520 u32 32) u96 96),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u111 Z2485 111),Z6884,(R u111 Z2485 111),(R u111 Z2485 111)⟩,⟨Z3538,(R Z7457 u46 46),Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3780,Z7746,(R u68 Z159 68)⟩,⟨(R u117 Z1064 117),Z5087,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u68 Z1863 68),(R (R Z5632 u32 32) u96 96),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u53 Z2754 53),Z7048,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z346 4),(R Z4048 u78 78),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1182,(R Z5274 u106 106),Z1182,Z1182⟩,⟨(R u111 Z2023 111),(R Z5770 u106 106),(R u111 Z2023 111),(R u111 Z2023 111)⟩,⟨(R u57 Z2926 57),(R Z7168 u46 46),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4445 u32 32) u96 96),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1398,Z5408,Z1398,Z1398⟩,⟨Z2256,(R Z6744 u46 46),Z2256,Z2256⟩,⟨Z3333,(R Z7339 u46 46),Z3333,Z3333⟩⟩,⟨⟨(R u65 Z843 65),(R Z4819 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u15 Z1573 15),(R Z5548 u106 106),(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨(R Z2585 u58 58),Z6910,(R Z2585 u58 58),(R Z2585 u58 58)⟩,⟨Z3583,Z7512,Z3583,Z3583⟩⟩⟩,⟨⟨⟨Z175,Z3830,(R Z7813 u46 46),Z175⟩,⟨Z1103,(R (R Z5125 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1940,(R (R Z5648 u32 32) u96 96),Z1940,Z1940⟩,⟨(R u117 Z2787 117),Z7071,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u1 Z389 1),Z4206,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1234 u96 96),(R Z5319 u109 109),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2059,(R Z5826 u109 109),Z2059,Z2059⟩,⟨(R u57 Z3012 57),Z7195,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),(R (R Z4466 u32 32) u96 96),(R (R (R Z647 u78 78) u79 79) u109 109),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R Z1446 u96 96),(R (R Z5437 u32 32) u96 96),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨(R Z2292 u106 106),Z6787,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨Z3413,Z7383,Z3413,Z3413⟩⟩,⟨⟨Z916,(R (R Z4839 u78 78) u106 106),Z916,Z916⟩,⟨Z1718,Z5574,Z1718,Z1718⟩,⟨Z2658,Z6933,Z2658,Z2658⟩,⟨Z3642,Z7568,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37741 ok37741)
