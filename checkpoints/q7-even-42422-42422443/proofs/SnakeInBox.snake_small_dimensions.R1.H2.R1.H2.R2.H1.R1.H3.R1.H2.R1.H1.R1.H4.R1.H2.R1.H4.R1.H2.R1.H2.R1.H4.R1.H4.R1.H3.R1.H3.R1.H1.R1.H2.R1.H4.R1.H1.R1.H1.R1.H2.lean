import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1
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
private def s17806 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 125355869110316) (lf 155655) (lf 155655)) (node (lf 129753983303844) (lf 124807723647008) (lf 129753983303844) (lf 129753983303844)) (lf 6107603021) (lf 3195157)) (node (node (lf 10403045515) (lf 16912449612) (lf 10403045515) (lf 10403045515)) (node (lf 68723570810925) (lf 5534689832924518449166) (lf 68723570810925) (lf 68723570810925)) (lf 9003074085041039229124) (lf 3408231)) (node (node (lf 954846693886673028) (lf 9371909846634584522782) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 14698504331) (lf 936831191234117654) (lf 14698504331) (lf 14698504331)) (lf 7449927759) (lf 1089656)) (node (node (lf 1297089471455625232) (lf 116554675683404) (lf 1297089471455625232) (lf 1297089471455625232)) (node (lf 5973385285) (lf 1044957170347261988) (lf 5973385285) (lf 5973385285)) (lf 2023543) (lf 102263507845178))) (node (node (node (lf 1335443) (lf 11677925422) (lf 1335443) (lf 1335443)) (node (lf 11216124826914795094032) (lf 15234203696) (lf 11216124826914795094032) (lf 11216124826914795094032)) (lf 69825498701855) (lf 3260709)) (node (node (lf 81605370651179753903570950) (lf 139652204838996) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 13624713411) (lf 747675606019473422) (lf 13624713411) (lf 13624713411)) (lf 1080992019110461640) (lf 3424627)) (node (node (lf 5972893719) (lf 837764093791649836) (lf 5972893719) (lf 5972893719)) (node (lf 100949364644900102929465414) (lf 936831191234347030) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13577312605488510795824) (lf 94566925910060)) (node (node (lf 99517413499043) (lf 963886874932985940) (lf 99517413499043) (lf 99517413499043)) (node (lf 52232641372183) (lf 1044943978355015748) (lf 52232641372183) (lf 52232641372183)) (lf 1693419988264583224) (lf 1026933973798649934))) (node (node (node (lf 1171591) (lf 12482723894) (lf 1171591) (lf 1171591)) (node (lf 33538661720085) (lf 1022435876628267088) (lf 33538661720085) (lf 33538661720085)) (lf 140202699612367) (lf 3522871)) (node (node (lf 3288473613) (lf 16107044960) (lf 3288473613) (lf 3288473613)) (node (lf 56630687948871) (lf 999877188910514190) (lf 56630687948871) (lf 56630687948871)) (lf 1958115) (lf 3441023)) (node (node (lf 837756402512576650) (lf 9298086850338686091310) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 8781650092566125265038) (lf 8191291202118238208026) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 811059) (lf 1080959577006932014)) (node (node (lf 1035923583082487942) (lf 1080989262411497568) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 9076798002144061571222) (lf 1720444884832141422) (lf 126452763508832))) (node (node (node (lf 1646725) (lf 12483035194) (lf 1646725) (lf 1646725)) (node (lf 66524279136309) (lf 972854491231813644) (lf 66524279136309) (lf 66524279136309)) (lf 1859683) (lf 3342673)) (node (node (lf 12013707411) (lf 139654889193596) (lf 12013707411) (lf 12013707411)) (node (lf 14027399367) (lf 81367618813972) (lf 14027399367) (lf 14027399367)) (lf 7315693613) (lf 12483354682)) (node (node (lf 10551960966121102983190) (lf 954862083492184116) (lf 10551960966121102983190) (lf 10551960966121102983190)) (node (lf 1080978823360086160) (lf 936856480001851424) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 9224480056518695862450) (lf 8926101558)) (node (node (lf 11611234467) (lf 1022408384810631188) (lf 11611234467) (lf 11611234467)) (lf 119311374549144) (lf 3211529) (lf 117658348077086)))) (node (node (node (node (lf 286739) (lf 138550008840236) (lf 286739) (lf 286739)) (node (lf 129753983254668) (lf 124805576097828) (lf 129753983254668) (lf 129753983254668)) (lf 8389402709) (lf 3326229)) (node (node (lf 13624369291) (lf 125358150811726) (lf 13624369291) (lf 13624369291)) (node (lf 1532063) (lf 8191020979543525720078) (lf 1532063) (lf 1532063)) (lf 13208400242012121219142) (lf 3359083)) (node (node (lf 47832447049751) (lf 981871588239163422) (lf 47832447049751) (lf 47832447049751)) (node (lf 42336231399437) (lf 738672806287671318) (lf 42336231399437) (lf 42336231399437)) (lf 7449731119) (lf 16912539772)) (node (node (lf 11208532131) (lf 119854821228620) (lf 11208532131) (lf 11208532131)) (node (lf 117112149942421) (lf 4026990640) (lf 117112149942421) (lf 117112149942421)) (lf 8121147447) (lf 8926265420))) (node (node (node (lf 106501) (lf 102266661453876) (lf 106501) (lf 106501)) (node (lf 3959857203) (lf 124807723647032) (lf 3959857203) (lf 3959857203)) (lf 69825364451407) (lf 3326247)) (node (node (lf 113811198697611) (lf 14362280022) (lf 113811198697611) (lf 113811198697611)) (node (lf 8338874188302428700867) (lf 936826793187606542) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1080992019110232232) (lf 3424633)) (node (node (lf 5972959257) (lf 7896161321232462676012) (lf 5972959257) (lf 5972959257)) (node (lf 122609573945543) (lf 7674728322658879438870) (lf 122609573945543) (lf 122609573945543)) (lf 132507057856721) (lf 954857687928700972)) (node (node (lf 6641602578041397330052) (lf 1080980466318442580) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 119311441748167) (lf 8191327260602071187536) (lf 119311441748167) (lf 119311441748167)) (lf 1007707) (lf 1135020364721520718))) (node (node (node (lf 598033) (lf 14630469686) (lf 598033) (lf 598033)) (node (lf 134702322458773) (lf 127558584303704) (lf 134702322458773) (lf 134702322458773)) (lf 122609976598687) (lf 3440955)) (node (node (lf 5436219409) (lf 15301804132) (lf 5436219409) (lf 5436219409)) (node (lf 7896134315035445444742) (lf 7969930266636251168782) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 1859787) (lf 10604306462)) (node (node (lf 981886983751221386) (lf 9298140893534214635566) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 62127843434573) (lf 972868784883023904) (lf 62127843434573) (lf 62127843434573)) (lf 2007267) (lf 98964972421172)) (node (node (lf 3288670247) (lf 124803965386764) (lf 3288670247) (lf 3288670247)) (lf 1777753) (lf 17114783967) (lf 125353252028516))) (node (node (node (lf 1384601) (lf 12483231802) (lf 1384601) (lf 1384601)) (node (lf 11511308765289616048152) (lf 7674584201973245181964) (lf 11511308765289616048152) (lf 11511308765289616048152)) (lf 1892579) (lf 3440987)) (node (node (lf 14161207443) (lf 86867861667870) (lf 14161207443) (lf 14161207443)) (node (lf 14564270277) (lf 7969732111551181389844) (lf 14564270277) (lf 14564270277)) (lf 16175177957) (lf 13825064965)) (node (node (lf 10671579279) (lf 125351037075510) (lf 10671579279) (lf 10671579279)) (node (lf 6107619411) (lf 999913472794427424) (lf 6107619411) (lf 6107619411)) (lf 8121131093) (lf 8926265398)) (node (node (lf 12550791339) (lf 137998776107030) (lf 12550791339) (lf 12550791339)) (lf 6107586587) (lf 3326217) (lf 126454441230366)))) (node (node (node (node (lf 1335429) (lf 11677564974) (lf 1335429) (lf 1335429)) (node (lf 11142328842871013457958) (lf 127558583877668) (lf 11142328842871013457958) (lf 11142328842871013457958)) (lf 53332690034775) (lf 3490079)) (node (node (lf 9887797121270329483268) (lf 139651802185806) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 2089119) (lf 675618013189423118) (lf 2089119) (lf 2089119)) (lf 135805324288199) (lf 3285391)) (node (node (lf 711652314142883974) (lf 1035914782559698974) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 5436448781) (lf 82467399008278) (lf 5436448781) (lf 5436448781)) (lf 17114718439) (lf 981871589245796382)) (node (node (lf 12013887651) (lf 1035953265466703948) (lf 12013887651) (lf 12013887651)) (node (lf 1098997070630109380) (lf 999917870841004080) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 7986798679) (lf 138547391594572))) (node (node (node (lf 1155205) (lf 117659824472116) (lf 1155205) (lf 1155205)) (node (lf 12148170899) (lf 15571116092) (lf 12148170899) (lf 12148170899)) (lf 52232641437727) (lf 3522863)) (node (node (lf 7600842263877932630150) (lf 125358956118106) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 55531042086981) (lf 747675607227482126) (lf 55531042086981) (lf 55531042086981)) (lf 909355) (lf 3219847)) (node (node (lf 14563877013) (lf 9371756733043346669614) (lf 14563877013) (lf 14563877013)) (node (lf 122609573945487) (lf 8191291199919214952470) (lf 122609573945487) (lf 122609573945487)) (lf 974965) (lf 1080958477495304236)) (node (node (lf 1368103) (lf 9371927891819419615318) (lf 1368103) (lf 1368103)) (lf 135804250415303) (lf 2056411) (lf 981902375571374166))) (node (node (node (lf 1106053) (lf 983094) (lf 1106053) (lf 1106053)) (node (lf 1098977826827436180) (lf 7674485122781442850828) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1144036915530023070) (lf 3244349)) (node (node (lf 1204243) (lf 15436021862) (lf 1204243) (lf 1204243)) (node (lf 1646665) (lf 1044957168870866958) (lf 1646665) (lf 1646665)) (lf 9224444023323630321834) (lf 12080685108)) (node (node (lf 52229017165851) (lf 9298194936729743179822) (lf 52229017165851) (lf 52229017165851)) (node (lf 62128917192777) (lf 122052099309600) (lf 62128917192777) (lf 62128917192777)) (lf 2023635) (lf 98964972765236)) (node (node (lf 11342766245) (lf 124804099604494) (lf 11342766245) (lf 11342766245)) (lf 66526963769429) (lf 2089213) (lf 138547391594616))) (node (node (node (lf 1138699) (lf 14227767372) (lf 1138699) (lf 1138699)) (node (lf 11585104750433446215706) (lf 999876089398820876) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 13134604257418382426180) (lf 3318163)) (node (node (lf 10182836929063844724740) (lf 9298086841542593069086) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1663051) (lf 693636808134836246) (lf 1663051) (lf 1663051)) (lf 15906676909) (lf 14630838362)) (node (node (lf 14966579351) (lf 126451891093558) (lf 14966579351) (lf 14966579351)) (node (lf 14295916691) (lf 127558247759904) (lf 14295916691) (lf 14295916691)) (lf 8389566517) (lf 138547391594550)) (node (node (lf 6862972516324592599178) (lf 127558583762966) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1126021967331868874) (lf 3293453) (lf 139648580960286)))) (node (node (node (node (lf 1597575) (lf 119858445107246) (lf 1597575) (lf 1597575)) (node (lf 131403384938639) (lf 1022424878693253158) (lf 131403384938639) (lf 131403384938639)) (lf 69825498701911) (lf 3277089)) (node (node (lf 94567664820356) (lf 125358553464916) (lf 94567664820356) (lf 94567664820356)) (node (lf 139650460401822) (lf 1044917586451677198) (lf 139650460401822) (lf 139650460401822)) (lf 9076870068535266394278) (lf 3457393)) (node (node (lf 963857191810515078) (lf 9298194927933650157598) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 1695823) (lf 972859988790149142) (lf 1695823) (lf 1695823)) (lf 1974385) (lf 1134993976576671774)) (node (node (lf 88253503491431971867082756) (lf 9371909873022863589454) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1098997070629994644) (lf 972891874627551292) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 17114783959) (lf 981897977390645326))) (node (node (node (lf 122887) (lf 131953475846196) (lf 122887) (lf 122887)) (node (lf 1482805) (lf 1022439174357893188) (lf 1482805) (lf 1482805)) (lf 105785658223678075989245982) (lf 3309873)) (node (node (lf 2214731791) (lf 138553095848026) (lf 2214731791) (lf 2214731791)) (node (lf 1026930679425286276) (lf 936826793187737614) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 1958125) (lf 3473789)) (node (node (lf 120407194820747) (lf 1026916379263598638) (lf 120407194820747) (lf 120407194820747)) (node (lf 8781650092566125297862) (lf 84665616826394) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 974947) (lf 95666437718062)) (node (node (lf 88859811120685952352403462) (lf 1135026961187078234) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 135804653068487) (lf 16980549869) (lf 119855693693018))) (node (node (node (lf 1646727) (lf 113262180548666) (lf 1646727) (lf 1646727)) (node (lf 11437512781245968695334) (lf 7674521151578461880332) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 6510338081) (lf 3342663)) (node (node (lf 5570207763) (lf 138554572243056) (lf 5570207763) (lf 5570207763)) (node (lf 5436416069) (lf 675621311992741908) (lf 5436416069) (lf 5436416069)) (lf 7584194637) (lf 1089590)) (node (node (lf 17044242358287) (lf 9371783757939645825076) (lf 17044242358287) (lf 17044242358287)) (node (lf 131955422773448) (lf 15569715232) (lf 131955422773448) (lf 131955422773448)) (lf 2056371) (lf 1135006071204577332)) (node (node (lf 3154485291) (lf 1022431474152505358) (lf 3154485291) (lf 3154485291)) (lf 119311441764553) (lf 3416479) (lf 10603642910))) (node (node (node (lf 9597722763) (lf 15301640268) (lf 9597722763) (lf 9597722763)) (node (lf 1126002723126591642) (lf 7969930265536739541004) (lf 1126002723126591642) (lf 1126002723126591642)) (lf 130307766132901) (lf 3391845)) (node (node (lf 99516071190675) (lf 8043744273325080887326) (lf 99516071190675) (lf 99516071190675)) (node (lf 13893198019) (lf 747680004065984534) (lf 13893198019) (lf 13893198019)) (lf 8523751535) (lf 15301927012)) (node (node (lf 53328528793617) (lf 954865382027067450) (lf 53328528793617) (lf 53328528793617)) (node (lf 14698569923) (lf 90163980468260) (lf 14698569923) (lf 14698569923)) (lf 16980549813) (lf 981886982274367546)) (node (node (lf 33538393350157) (lf 124805575901216) (lf 33538393350157) (lf 33538393350157)) (lf 9224371956382669815962) (lf 3244303) (lf 11543347244))))) (node (node (node (node (node (lf 155659) (lf 126455380754476) (lf 155659) (lf 155659)) (node (lf 1062944631225090188) (lf 124808529051680) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 8389353557) (lf 3227925)) (node (node (lf 11476787339) (lf 17046683724) (lf 11476787339) (lf 11476787339)) (node (lf 11658900734477227950124) (lf 5682263785514463297550) (lf 11658900734477227950124) (lf 11658900734477227950124)) (lf 9003074085041039229092) (lf 3424615)) (node (node (lf 954862087049461892) (lf 981871586628550686) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 981897982089117834) (lf 972859988789952534) (lf 981897982089117834) (lf 981897982089117834)) (lf 7449927727) (lf 983047)) (node (node (lf 1335331) (lf 116556286296140) (lf 1335331) (lf 1335331)) (node (lf 5704818709) (lf 127554489286694) (lf 5704818709) (lf 5704818709)) (lf 8523817079) (lf 1135009369739460666))) (node (node (node (lf 1597587) (lf 138550143057966) (lf 1597587) (lf 1597587)) (node (lf 11216124826914660876304) (lf 124807723647024) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 52232909938767) (lf 3309861)) (node (node (lf 81605370723237347941498886) (lf 119861129461846) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 14161584323) (lf 78068547059726) (lf 14161584323) (lf 14161584323)) (lf 1080992019110461608) (lf 3252619)) (node (node (lf 2214797333) (lf 981879282807177260) (lf 2214797333) (lf 2214797333)) (node (lf 100949364644900102929465358) (lf 972859988790181910) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16175194345) (lf 837764097616855084)) (node (node (lf 125905692565667) (lf 981901275053113428) (lf 125905692565667) (lf 125905692565667)) (node (lf 103367511432038939215151126) (lf 1044949475913236548) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 13872496543863466033208) (lf 1080977169192976462))) (node (node (node (lf 1237127) (lf 622646) (lf 1237127) (lf 1237127)) (node (lf 93091568025198314593337380) (lf 999913473130086480) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 122610245034143) (lf 3227961)) (node (node (lf 5435957261) (lf 983136) (lf 5435957261) (lf 5435957261)) (node (lf 98531217821732469624815622) (lf 999877188910546958) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 2056431) (lf 3473791)) (node (node (lf 981871590588432522) (lf 9298122879135705120814) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 8781650092016033906830) (lf 8191327230915257237530) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 679987) (lf 95666438078510)) (node (node (lf 1035923583015338118) (lf 124807724097604) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 9076770979996205891734) (lf 1720444884832141406) (lf 131950321729632))) (node (node (node (lf 1253521) (lf 125356808634426) (lf 1253521) (lf 1253521)) (node (lf 66524279136297) (lf 999876089398689804) (lf 66524279136297) (lf 66524279136297)) (lf 827491) (lf 3424599)) (node (node (lf 14161191059) (lf 963857187447685150) (lf 14161191059) (lf 14161191059)) (node (lf 14564270279) (lf 936830091722489876) (lf 14564270279) (lf 14564270279)) (lf 8389501005) (lf 1089612)) (node (node (lf 10551960965571011592206) (lf 1080962874132398132) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 131955422724240) (lf 999907975236206624) (lf 131955422724240) (lf 131955422724240)) (lf 2007157) (lf 113258757996598)) (node (node (lf 12550774955) (lf 124804502355988) (lf 12550774955) (lf 12550774955)) (lf 119311240331416) (lf 3227913) (lf 119857371365406)))) (node (node (node (node (lf 548883) (lf 139649520484396) (lf 548883) (lf 548883)) (node (lf 1433647) (lf 1022424878559035428) (lf 1433647) (lf 1433647)) (lf 8389402701) (lf 3162391)) (node (node (lf 7453250302387237781643) (lf 131955220676686) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2089147) (lf 675618011578810382) (lf 2089147) (lf 2089147)) (lf 13208400242012121219110) (lf 3391851)) (node (node (lf 84022336846697872777953286) (lf 9298140884738121613342) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5167996941) (lf 8191093041535610290198) (lf 5167996941) (lf 5167996941)) (lf 16175194343) (lf 17046741118)) (node (node (lf 11476967587) (lf 1135026961187029068) (lf 11476967587) (lf 11476967587)) (node (lf 134704738771141) (lf 15569715248) (lf 134704738771141) (lf 134704738771141)) (lf 8523800679) (lf 125353251864652))) (node (node (node (lf 172037) (lf 12080218164) (lf 172037) (lf 172037)) (node (lf 3959873587) (lf 124808529051704) (lf 3959873587) (lf 3959873587)) (lf 52232909873183) (lf 3457325)) (node (node (lf 113811198828687) (lf 138552827412566) (lf 113811198828687) (lf 113811198828687)) (node (lf 1613893) (lf 972855590743441422) (lf 1613893) (lf 1613893)) (lf 1080992018976014504) (lf 3449251)) (node (node (lf 5973155865) (lf 954857687056285740) (lf 5973155865) (lf 5973155865)) (node (lf 131405666967751) (lf 8191237156723686408214) (lf 131405666967751) (lf 131405666967751)) (lf 16175177937) (lf 94566926254124)) (node (node (lf 8412490009117514285188) (lf 1135023662652194900) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 122610110881991) (lf 1044953874765119568) (lf 122610110881991) (lf 122610110881991)) (lf 1007675) (lf 1135020364855738446))) (node (node (node (lf 598041) (lf 786486) (lf 598041) (lf 598041)) (node (lf 99517749035156) (lf 127558584352862) (lf 99517749035156) (lf 99517749035156)) (lf 1144036915530088654) (lf 3473723)) (node (node (lf 9731956877) (lf 138553766936676) (lf 9731956877) (lf 9731956877)) (node (lf 8486430125394151096454) (lf 8191291195521168441358) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 1859755) (lf 11543814188)) (node (node (lf 1302559) (lf 1026916379263762478) (lf 1302559) (lf 1302559)) (node (lf 53331750412361) (lf 3758489632) (lf 53331750412361) (lf 53331750412361)) (lf 2007251) (lf 98964972601396)) (node (node (lf 3825541159) (lf 1022424876948422668) (lf 3825541159) (lf 3825541159)) (lf 53332287348821) (lf 2089207) (lf 1135032459349426276))) (node (node (node (lf 1646745) (lf 138550948364346) (lf 1646745) (lf 1646745)) (node (lf 1531963) (lf 8191093036038052151308) (lf 1531963) (lf 1531963)) (lf 1859779) (lf 3473755)) (node (node (lf 12013756563) (lf 7896134291938117009438) (lf 12013756563) (lf 12013756563)) (node (lf 15638012101) (lf 7674728321559367811092) (lf 15638012101) (lf 15638012101)) (lf 16980517101) (lf 13825531982)) (node (node (lf 14966579355) (lf 8053686326) (lf 14966579355) (lf 14966579355)) (node (lf 14430150867) (lf 127557308121120) (lf 14430150867) (lf 14430150867)) (lf 8121131061) (lf 9060483126)) (node (node (lf 11745452171) (lf 1022424877619511318) (lf 11745452171) (lf 11745452171)) (lf 104576584825607806998102042) (lf 3195149) (lf 131951999451166)))) (node (node (node (node (lf 1597573) (lf 113261375242286) (lf 1597573) (lf 1597573)) (node (lf 11142328842871013457934) (lf 124805710217254) (lf 11142328842871013457934) (lf 11142328842871013457934)) (lf 53332690034767) (lf 3178785)) (node (node (lf 774698310208405636) (lf 117661971955796) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12550791327) (lf 675618013457858574) (lf 12550791327) (lf 12550791327)) (lf 128108608413863) (lf 3375473)) (node (node (lf 7895918115861830975622) (lf 1134993975838244894) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 7315497029) (lf 972859988790083606) (lf 7315497029) (lf 7315497029)) (lf 16040911055) (lf 86870479077406)) (node (node (lf 8338730055520019054755) (lf 1080989262411497548) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972894631594852500) (lf 999917870841004088) (lf 972894631594852500) (lf 972894631594852500)) (lf 7986798647) (lf 138547525812300))) (node (node (node (lf 1220741) (lf 119858847760436) (lf 1220741) (lf 1220741)) (node (lf 12550824099) (lf 1022425980218163268) (lf 12550824099) (lf 12550824099)) (lf 69825364418591) (lf 3211569)) (node (node (lf 7600842271574581174406) (lf 126458467762266) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 97926090784102505085681668) (lf 7674593210272011567118) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 811051) (lf 3375485)) (node (node (lf 1269787) (lf 927837185985052718) (lf 1269787) (lf 1269787)) (node (lf 113813078204559) (lf 1044949472826228758) (lf 113813078204559) (lf 113813078204559)) (lf 958563) (lf 94566926450732)) (node (node (lf 56628540203047) (lf 1144031961552781398) (lf 56628540203047) (lf 56628540203047)) (lf 119311441649815) (lf 2056379) (lf 117656804655190))) (node (node (node (lf 1187975) (lf 16912449590) (lf 1187975) (lf 1187975)) (node (lf 1098977826827436180) (lf 7674512144379207122956) (lf 1098977826827436180) (lf 1098977826827436180)) (lf 1144036915261587614) (lf 3350935)) (node (node (lf 1543675923) (lf 138553901154406) (lf 1543675923) (lf 1543675923)) (node (lf 4899528773) (lf 5682272796012252938260) (lf 4899528773) (lf 4899528773)) (lf 1941613) (lf 12080021511)) (node (node (lf 18144022421519) (lf 9298239972726016966702) (lf 18144022421519) (lf 18144022421519)) (node (lf 101553310987325458780586000) (lf 15569649696) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 2023603) (lf 1026919680013271092)) (node (node (lf 15637749927) (lf 124804099702798) (lf 15637749927) (lf 15637749927)) (lf 66526426865737) (lf 2089201) (lf 138547525812344))) (node (node (node (lf 1006739467) (lf 14362001484) (lf 1006739467) (lf 1006739467)) (node (lf 11585104749883086422042) (lf 127552744456204) (lf 11585104749883086422042) (lf 11585104749883086422042)) (lf 13134604257418382426148) (lf 3342687)) (node (node (lf 10182981044251920580612) (lf 9371873817837565493278) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 5302231115) (lf 693636809208578070) (lf 5302231115) (lf 5302231115)) (lf 16980484269) (lf 1089632)) (node (node (lf 14966579343) (lf 927843783054819386) (lf 14966579343) (lf 14966579343)) (node (lf 14698602707) (lf 90163711967268) (lf 14698602707) (lf 14698602707)) (lf 7852564533) (lf 138547525812278)) (node (node (lf 1417261) (lf 124804905009178) (lf 1417261) (lf 1417261)) (lf 1126021967331868826) (lf 3326221) (lf 98967589650476)))) (node (node (node (node (lf 1204363) (lf 11677728814) (lf 1204363) (lf 1204363)) (node (lf 1071952929991475342) (lf 1022425978204897318) (lf 1071952929991475342) (lf 1071952929991475342)) (lf 53332690001951) (lf 3326241)) (node (node (lf 1171471) (lf 131955623329876) (lf 1171471) (lf 1171471)) (node (lf 4765294659) (lf 693632410088325134) (lf 4765294659) (lf 4765294659)) (lf 8781695141208057757862) (lf 3482023)) (node (node (lf 1677910037) (lf 1144001175227400222) (lf 1677910037) (lf 1677910037)) (node (lf 44535523106831) (lf 999881586957025302) (lf 44535523106831) (lf 44535523106831)) (lf 62129722499121) (lf 783720902088310828)) (node (node (lf 88255274378863047984037892) (lf 981897974907617358) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1761367) (lf 999913472794427452) (lf 1761367) (lf 1761367)) (lf 16577781975) (lf 981897977524863054))) (node (node (node (lf 188423) (lf 12080578612) (lf 188423) (lf 188423)) (node (lf 33538930286629) (lf 127558584139844) (lf 33538930286629) (lf 33538930286629)) (lf 122610245099727) (lf 3424565)) (node (node (lf 3288473615) (lf 139652607492186) (lf 3288473615) (lf 3288473615)) (node (lf 1026937276495052932) (lf 972855590743572494) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 1941731) (lf 3359103)) (node (node (lf 120409073901723) (lf 1080959575597350958) (lf 120409073901723) (lf 120409073901723)) (node (lf 8191291231262545068174) (lf 972862187813208090) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 974931) (lf 954858787440328750)) (node (node (lf 783718705347707014) (lf 1144034160576036954) (lf 783718705347707014) (lf 783718705347707014)) (lf 122609976533143) (lf 139105000128748) (lf 119855827910746))) (node (node (node (lf 1187973) (lf 116560715481146) (lf 1187973) (lf 1187973)) (node (lf 11437512781245968695318) (lf 8191029985643268849676) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 6510288977) (lf 3408207)) (node (node (lf 1812127763) (lf 139654083887216) (lf 1812127763) (lf 1812127763)) (node (lf 5973286981) (lf 7674521155976508391444) (lf 5973286981) (lf 5973286981)) (lf 7584194605) (lf 442375)) (node (node (lf 52228882915351) (lf 927840484519936052) (lf 52228882915351) (lf 52228882915351)) (node (lf 114912791167120) (lf 114354578489376) (lf 114912791167120) (lf 114912791167120)) (lf 1859795) (lf 1144013269854748677)) (node (node (lf 3959791659) (lf 999877189246369806) (lf 3959791659) (lf 3959791659)) (lf 119311441764505) (lf 3514795) (lf 102265185058846))) (node (node (node (lf 10403029131) (lf 15435874380) (lf 10403029131) (lf 10403029131)) (node (lf 33539064504365) (lf 1044949472155140108) (lf 33539064504365) (lf 33539064504365)) (lf 134705812644005) (lf 3424613)) (node (node (lf 117110136283283) (lf 963857188119035934) (lf 117110136283283) (lf 117110136283283)) (node (lf 14698537163) (lf 82466593570838) (lf 14698537163) (lf 14698537163)) (lf 7584211023) (lf 16107217008)) (node (node (lf 1297054836638023696) (lf 1144016568389992506) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 14698569875) (lf 972867685371543588) (lf 14698569875) (lf 14698569875)) (lf 16443547861) (lf 102263507648570)) (node (node (lf 33538124849165) (lf 124805710135328) (lf 33538124849165) (lf 33538124849165)) (lf 6510305365) (lf 3260687) (lf 117659287601196))))) (node (node (node (node (node (lf 286731) (lf 131952938975276) (lf 286731) (lf 286731)) (node (lf 129753983303820) (lf 15571116064) (lf 129753983303820) (lf 129753983303820)) (lf 8389353549) (lf 3277077)) (node (node (lf 13624270987) (lf 119860592590926) (lf 13624270987) (lf 13624270987)) (node (lf 1423205656064114732) (lf 666610812324053006) (lf 1423205656064114732) (lf 1423205656064114732)) (lf 9003056068993060733092) (lf 3457383)) (node (node (lf 954862087250813060) (lf 8412697169198452523038) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 44535388921925) (lf 999881586956828694) (lf 44535388921925) (lf 44535388921925)) (lf 8523735119) (lf 1106040)) (node (node (lf 2617548835) (lf 1135023662652096588) (lf 2617548835) (lf 2617548835)) (node (lf 119311307530437) (lf 127554489352230) (lf 119311307530437) (lf 119311307530437)) (lf 8121147495) (lf 113258623778892))) (node (node (node (lf 1597603) (lf 139649654702126) (lf 1597603) (lf 1597603)) (node (lf 1466419) (lf 15571116080) (lf 1466419) (lf 1466419)) (lf 69825364451415) (lf 3227943)) (node (node (lf 113810124972175) (lf 14362083414) (lf 113810124972175) (lf 113810124972175)) (node (lf 13624729795) (lf 78069083930638) (lf 13624729795) (lf 13624729795)) (lf 8855486620552901755048) (lf 3375481)) (node (node (lf 3825410069) (lf 1135001672419475500) (lf 3825410069) (lf 3825410069)) (node (lf 114912858300615) (lf 999881586957058070) (lf 114912858300615) (lf 114912858300615)) (lf 16175194321) (lf 94566926090284)) (node (node (lf 125906229436579) (lf 9298140914424935563348) (lf 125906229436579) (lf 125906229436579)) (node (lf 103367511432038939215052822) (lf 1044949476047454278) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1024123) (lf 1080977169327194190))) (node (node (node (lf 1368199) (lf 13825065014) (lf 1368199) (lf 1368199)) (node (lf 93091568007182266614972436) (lf 1022439175163199568) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (lf 140202699612319) (lf 3359035)) (node (node (lf 3288604689) (lf 16912449632) (lf 3288604689) (lf 3288604689)) (node (lf 118211393151171) (lf 7674728318260832927758) (lf 118211393151171) (lf 118211393151171)) (lf 1958091) (lf 3506559)) (node (node (lf 981886983952621714) (lf 981880382721572910) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1712209) (lf 972867685371379744) (lf 1712209) (lf 1712209)) (lf 111830139851395718072385586) (lf 1135002772535476270)) (node (node (lf 1384489) (lf 124803965255692) (lf 1384489) (lf 1384489)) (lf 9076798002144061472918) (lf 1720444884832075870) (lf 138547391594592))) (node (node (node (lf 1384593) (lf 126456320278586) (lf 1384593) (lf 1384593)) (node (lf 66524279136281) (lf 127552744325132) (lf 66524279136281) (lf 66524279136281)) (lf 843875) (lf 3227993)) (node (node (lf 10403111059) (lf 7896044219945569435678) (lf 10403111059) (lf 10403111059)) (node (lf 15638012103) (lf 999880487445200916) (lf 15638012103) (lf 15638012103)) (lf 8389500973) (lf 622599)) (node (node (lf 87421577519247) (lf 9371972909123995729972) (lf 87421577519247) (lf 87421577519247)) (node (lf 1728595) (lf 127556636950560) (lf 1728595) (lf 1728595)) (lf 8389599349) (lf 116557158711350)) (node (node (lf 11611234443) (lf 1022424877485293588) (lf 11611234443) (lf 11611234443)) (lf 1794139) (lf 3260681) (lf 10603986974)))) (node (node (node (node (lf 1138821) (lf 11677384750) (lf 1138821) (lf 1138821)) (node (lf 26941189316623) (lf 1022425978070679588) (lf 26941189316623) (lf 26941189316623)) (lf 8389304397) (lf 3227927)) (node (node (lf 9887652990688889487364) (lf 13825409102) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1433759) (lf 6124994650483552600078) (lf 1433759) (lf 1433759)) (lf 108203214782563297027211302) (lf 3457387)) (node (node (lf 84023517438318590189256710) (lf 9371927861033094037534) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5436448837) (lf 747680005542428694) (lf 5436448837) (lf 5436448837)) (lf 16175194319) (lf 17046757502)) (node (node (lf 11476983971) (lf 138546787385420) (lf 11476983971) (lf 11476983971)) (node (lf 119311307415701) (lf 15569748016) (lf 119311307415701) (lf 119311307415701)) (lf 8523800663) (lf 131950321729612))) (node (node (node (lf 303109) (lf 113261777895476) (lf 303109) (lf 303109)) (node (lf 12550840499) (lf 124809065988152) (lf 12550840499) (lf 12550840499)) (lf 69825364451359) (lf 3359023)) (node (node (lf 6420178585566483398790) (lf 139652339056726) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 46734412161093) (lf 999877188910317582) (lf 46734412161093) (lf 46734412161093)) (lf 909421) (lf 3473785)) (node (node (lf 10268893333) (lf 963864886311043116) (lf 10268893333) (lf 10268893333)) (node (lf 114912858267791) (lf 8191246163922941165590) (lf 114912858267791) (lf 114912858267791)) (lf 16175145169) (lf 1026915281966759980)) (node (node (lf 8412526037914533249156) (lf 1144030862041153620) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 135804653084887) (lf 1044957173300052048) (lf 135804653084887) (lf 135804653084887)) (lf 2072827) (lf 116557293027412))) (node (node (node (lf 598057) (lf 15301640246) (lf 598057) (lf 598057)) (node (lf 134152566751396) (lf 639588115048153100) (lf 134152566751396) (lf 134152566751396)) (lf 1004422578034032798) (lf 3522875)) (node (node (lf 14026940559) (lf 139653278580836) (lf 14026940559) (lf 14026940559)) (node (lf 8486466154191170060422) (lf 1044949472289357838) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 2056395) (lf 11678031918)) (node (node (lf 18144022454295) (lf 1080959575597514798) (lf 18144022454295) (lf 18144022454295)) (node (lf 62128917192783) (lf 114354578391072) (lf 62128917192783) (lf 62128917192783)) (lf 2007219) (lf 927840488345157684)) (node (node (lf 3825541157) (lf 1022431474018287628) (lf 3825541157) (lf 3825541157)) (lf 66526426882133) (lf 17114718431) (lf 1080990363332509798))) (node (node (node (lf 1646761) (lf 139650460008506) (lf 1646761) (lf 1646761)) (node (lf 11585104750433446281258) (lf 76969572433932) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 1859747) (lf 3539291)) (node (node (lf 14161240211) (lf 8043708244528061857822) (lf 14161240211) (lf 14161240211)) (node (lf 14564335817) (lf 1044949472692011028) (lf 14564335817) (lf 14564335817)) (lf 16175177901) (lf 14228168788)) (node (node (lf 10671546511) (lf 116554675683382) (lf 10671546511) (lf 10671546511)) (node (lf 14698586323) (lf 999917870841004064) (lf 14698586323) (lf 14698586323)) (lf 8389566565) (lf 125353251864630)) (node (node (lf 12550758563) (lf 1022439171270885398) (lf 12550758563) (lf 12550758563)) (lf 122610245066907) (lf 3244301) (lf 10604183582)))) (node (node (node (node (lf 1138823) (lf 116559910174766) (lf 1138823) (lf 1138823)) (node (lf 11142328842320922066958) (lf 124805710282790) (lf 11142328842320922066958) (lf 11142328842320922066958)) (lf 69825498701915) (lf 3211553)) (node (node (lf 79174300680324) (lf 119860995244116) (lf 79174300680324) (lf 79174300680324)) (node (lf 17114292383) (lf 7674521152677973508110) (lf 17114292383) (lf 17114292383)) (lf 131407143297191) (lf 3408241)) (node (node (lf 963853893275631750) (lf 1144001175227203614) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 5167947789) (lf 999881586956959766) (lf 5167947789) (lf 5167947789)) (lf 17114718415) (lf 1080950780913909790)) (node (node (lf 1351717) (lf 126451891093580) (lf 1351717) (lf 1351717)) (node (lf 1098997070630109332) (lf 127558247759928) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 7986667575) (lf 954876379760590926))) (node (node (node (lf 1351813) (lf 12080382004) (lf 1351813) (lf 1351813)) (node (lf 12550824083) (lf 1022431477776384068) (lf 12550824083) (lf 12550824083)) (lf 69825364353055) (lf 3244337)) (node (node (lf 7600842271574514024582) (lf 131956025983066) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 125908377182403) (lf 8191102044336818536462) (lf 125908377182403) (lf 125908377182403)) (lf 614443) (lf 3391869)) (node (node (lf 50031738740763) (lf 981880382318805038) (lf 50031738740763) (lf 50031738740763)) (node (lf 122609439694991) (lf 8191327228716233981974) (lf 122609439694991) (lf 122609439694991)) (lf 958547) (lf 95666437537838)) (node (node (lf 88858040197222780681601030) (lf 1026940568519573594) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 135804250415255) (lf 2072701) (lf 1080981567239487574))) (node (node (node (lf 1253511) (lf 17046683702) (lf 1253511) (lf 1253511)) (node (lf 134152566636692) (lf 675616913140924428) (lf 134152566636692) (lf 134152566636692)) (lf 6510338137) (lf 3547567)) (node (node (lf 1812111379) (lf 139653412798566) (lf 1812111379) (lf 1812111379)) (node (lf 5436416071) (lf 675621310113693716) (lf 5436416071) (lf 5436416071)) (lf 7584194661) (lf 12080701492)) (node (node (lf 52229017165847) (lf 837768491838160948) (lf 52229017165847) (lf 52229017165847)) (node (lf 132505178595529) (lf 118753161838624) (lf 132505178595529) (lf 132505178595529)) (lf 2056419) (lf 1080962875541815348)) (node (node (lf 15637749925) (lf 1022424877082640398) (lf 15637749925) (lf 15637749925)) (lf 66526963769417) (lf 2072817) (lf 94568603549726))) (node (node (node (lf 1812045835) (lf 14630469708) (lf 1812045835) (lf 1812045835)) (node (lf 12550824091) (lf 999876089398919180) (lf 12550824091) (lf 12550824091)) (lf 107598678076771388835266596) (lf 3514795)) (node (node (lf 83418980840614172431630340) (lf 7896161313535881281566) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 6107537483) (lf 693636810013884438) (lf 6107537483) (lf 6107537483)) (lf 1957999) (lf 1106016)) (node (node (lf 999886538786652302) (lf 102261024456762) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 14430134467) (lf 999889283538354212) (lf 14430134467) (lf 14430134467)) (lf 16980549861) (lf 102263507484730)) (node (node (lf 33538393350181) (lf 1022424877887946778) (lf 33538393350181) (lf 33538393350181)) (lf 1126021967331803290) (lf 3162383) (lf 11543167020)))) (node (node (node (node (lf 1335435) (lf 125356003328046) (lf 1335435) (lf 1335435)) (node (lf 62125695688749) (lf 1022431475763118118) (lf 62125695688749) (lf 62125695688749)) (lf 69825498701903) (lf 3195173)) (node (node (lf 43433863667727) (lf 14228062292) (lf 43433863667727) (lf 43433863667727)) (node (lf 5570601027) (lf 693632411162066958) (lf 5570601027) (lf 5570601027)) (lf 9076870067985174806694) (lf 3359091)) (node (node (lf 2214797335) (lf 810742496027377708) (lf 2214797335) (lf 2214797335)) (node (lf 52232238784527) (lf 882787994900594710) (lf 52232238784527) (lf 52232238784527)) (lf 1657386792662171728) (lf 810742499852582956)) (node (node (lf 88255274414891845003001860) (lf 9371927887421373104206) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 52232775720983) (lf 999917870841004092) (lf 52232775720983) (lf 52232775720983)) (lf 139654554501334) (lf 113258623926350))) (node (node (node (lf 319495) (lf 138550545711156) (lf 319495) (lf 319495)) (node (lf 33538930286613) (lf 1022431477910601798) (lf 33538930286613) (lf 33538930286613)) (lf 140202699612375) (lf 3473717)) (node (node (lf 5435957263) (lf 15301640288) (lf 5435957263) (lf 5435957263)) (node (lf 1026937276696404100) (lf 999877188910448654) (lf 1026937276696404100) (lf 1026937276696404100)) (lf 1941707) (lf 3383707)) (node (node (lf 120409073868947) (lf 95665565302830) (lf 120409073868947) (lf 120409073868947)) (node (lf 8781587041621250719886) (lf 999883785980084250) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 974899) (lf 95666437881902)) (node (node (lf 8486285992611741450374) (lf 1144034160576233562) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9076798002144061571270) (lf 2089087) (lf 1026940570734198874))) (node (node (node (lf 1253509) (lf 117660227125306) (lf 1253509) (lf 1253509)) (node (lf 11437512780695877238806) (lf 76969035431948) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 6510288929) (lf 3457359)) (node (node (lf 10134659219) (lf 16912449656) (lf 10134659219) (lf 10134659219)) (node (lf 5973352521) (lf 8191029990041315360788) (lf 5973352521) (lf 5973352521)) (lf 8389501029) (lf 1105974)) (node (node (lf 52228882915343) (lf 98962489573428) (lf 52228882915343) (lf 52228882915343)) (node (lf 1080978823360086160) (lf 118753161871392) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 1859763) (lf 1144013269854748679)) (node (node (lf 3959808043) (lf 127558583697422) (lf 3959808043) (lf 3959808043)) (lf 119311374647496) (lf 3547567) (lf 10603823134))) (node (node (node (lf 11476770955) (lf 16107044940) (lf 11476770955) (lf 11476770955)) (node (lf 68723570860085) (lf 8191327223218675843084) (lf 68723570860085) (lf 68723570860085)) (lf 128108474179749) (lf 3457381)) (node (node (lf 117110136316053) (lf 963857189729648670) (lf 117110136316053) (lf 117110136316053)) (node (lf 13893197963) (lf 82467130441750) (lf 13893197963) (lf 13893197963)) (lf 7584210991) (lf 16107233392)) (node (node (lf 10625756950164884619280) (lf 9371972912422530613306) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1744981) (lf 972867685371576356) (lf 1744981) (lf 1744981)) (lf 16443547829) (lf 1026922978548154426)) (node (node (lf 90673421238057828838834188) (lf 15234105376) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 6510305357) (lf 3326223) (lf 119858310889516))))) (node (node (node (node (node (lf 548875) (lf 11543707692) (lf 548875) (lf 548875)) (node (lf 1062944631225090188) (lf 1022408385884373028) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 6510256205) (lf 3293461)) (node (node (lf 11476885643) (lf 13825212494) (lf 11476885643) (lf 11476885643)) (node (lf 1532079) (lf 7674512145478718750734) (lf 1532079) (lf 1532079)) (lf 9003074083391570215076) (lf 3539303)) (node (node (lf 1237015) (lf 8855419026968287068190) (lf 1237015) (lf 1237015)) (node (lf 5167996997) (lf 127553415413782) (lf 5167996997) (lf 5167996997)) (lf 8523735087) (lf 16912523388)) (node (node (lf 2886000675) (lf 117655797940300) (lf 2886000675) (lf 2886000675)) (node (lf 119311307530389) (lf 1044957170481479718) (lf 119311307530389) (lf 119311307530389)) (lf 8121147479) (lf 116557158711372))) (node (node (node (lf 7158066364012550996100) (lf 12080037940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3691421747) (lf 15234203704) (lf 3691421747) (lf 3691421747)) (lf 52232909938719) (lf 3260711)) (node (node (lf 113811198713999) (lf 131955757547606) (lf 113811198713999) (lf 113811198713999)) (node (lf 14161600707) (lf 78069352366094) (lf 14161600707) (lf 14161600707)) (lf 1049465172316979368) (lf 3408249)) (node (node (lf 3825475609) (lf 927836087681400876) (lf 3825475609) (lf 3825475609)) (node (lf 122609573945547) (lf 127553415643158) (lf 122609573945547) (lf 122609573945547)) (lf 16175177961) (lf 94563100622855)) (node (node (lf 125906229502117) (lf 1026937269984690260) (lf 125906229502117) (lf 125906229502117)) (node (lf 122610110882003) (lf 1044953874094030918) (lf 122610110882003) (lf 122610110882003)) (lf 1040507) (lf 113258758340686))) (node (node (node (lf 1630343) (lf 14362001462) (lf 1630343) (lf 1630343)) (node (lf 99517816152213) (lf 127558584238160) (lf 99517816152213) (lf 99517816152213)) (lf 140202699579599) (lf 3391803)) (node (node (lf 5436088337) (lf 17046683744) (lf 5436088337) (lf 5436088337)) (node (lf 127008023109831) (lf 7674737325460087685134) (lf 127008023109831) (lf 127008023109831)) (lf 1958059) (lf 3539327)) (node (node (lf 981886983952621706) (lf 8855419035764380090414) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 53331750412365) (lf 91263223513120) (lf 53331750412365) (lf 53331750412365)) (lf 2023669) (lf 1135002772669693998)) (node (node (lf 2751782949) (lf 1022408384273760268) (lf 2751782949) (lf 2751782949)) (lf 9076798001593970114710) (lf 14093884496544902529118) (lf 1080989263820882020))) (node (node (node (lf 1646737) (lf 131953878499386) (lf 1646737) (lf 1646737)) (node (lf 11511025036863824265240) (lf 738667308461096972) (lf 11511025036863824265240) (lf 11511025036863824265240)) (lf 1876195) (lf 3391835)) (node (node (lf 12013723795) (lf 927828389892030494) (lf 12013723795) (lf 12013723795)) (node (lf 14027399365) (lf 127553281196052) (lf 14027399365) (lf 14027399365)) (lf 7315497005) (lf 1105996)) (node (node (lf 10671579287) (lf 9372080995515052818484) (lf 10671579287) (lf 10671579287)) (node (lf 5839167571) (lf 972891874627551264) (lf 5839167571) (lf 5839167571)) (lf 8121131109) (lf 119855693643830)) (node (node (lf 11745452195) (lf 124804636573718) (lf 11745452195) (lf 11745452195)) (lf 6376087579) (lf 3293449) (lf 125354929586206)))) (node (node (node (node (lf 1204357) (lf 102266258800686) (lf 1204357) (lf 1204357)) (node (lf 61026184060967) (lf 1022431475628900388) (lf 61026184060967) (lf 61026184060967)) (lf 1826911) (lf 3277079)) (node (node (lf 9887797105876965343236) (lf 138552290541646) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 2089135) (lf 675618012652552206) (lf 2089135) (lf 2089135)) (lf 131407277777095) (lf 3539307)) (node (node (lf 84023517546404981246148614) (lf 1026907583170740254) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 44535388872717) (lf 8191102048734865047574) (lf 44535388872717) (lf 44535388872717)) (lf 16175194287) (lf 927828393717252126)) (node (node (lf 12013854883) (lf 139646433230924) (lf 12013854883) (lf 12013854883)) (node (lf 134704738771093) (lf 972891874627551280) (lf 134704738771093) (lf 134704738771093)) (lf 8523800631) (lf 8926462028))) (node (node (node (lf 565253) (lf 116560312827956) (lf 565253) (lf 565253)) (node (lf 12148170915) (lf 15571116088) (lf 12148170915) (lf 12148170915)) (lf 69825364418639) (lf 3457327)) (node (node (lf 7600770206283894702214) (lf 14630518874) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 55531042054213) (lf 127552878542862) (lf 55531042054213) (lf 55531042054213)) (lf 892971) (lf 3187075)) (node (node (lf 14563877015) (lf 981879283209945132) (lf 14563877015) (lf 14563877015)) (node (lf 131406606508239) (lf 7969930271034297679894) (lf 131406606508239) (lf 131406606508239)) (lf 1085498367919587536) (lf 1035922479140667399)) (node (node (lf 8412526040113556504708) (lf 981902372954128470) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 122610110881943) (lf 1044957173836922968) (lf 122610110881943) (lf 122610110881943)) (lf 2089211) (lf 116557159006292))) (node (node (node (lf 79791760605869320014184452) (lf 16107044918) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 134152566751380) (lf 639588116121894924) (lf 134152566751380) (lf 134152566751380)) (lf 1144036915530088606) (lf 3195197)) (node (node (lf 14026940557) (lf 131956831289446) (lf 14026940557) (lf 14026940557)) (node (lf 8486466157489772093574) (lf 8191327224318187470862) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 1663147) (lf 11678048302)) (node (node (lf 18144022454287) (lf 8855473078959908634670) (lf 18144022454287) (lf 18144022454287)) (node (lf 62128917192781) (lf 118753161773088) (lf 62128917192781) (lf 62128917192781)) (lf 2023651) (lf 954862085975212084)) (node (node (lf 3825606697) (lf 127558583681036) (lf 3825606697) (lf 3825606697)) (lf 66526963769431) (lf 2089183) (lf 1135039056419192944))) (node (node (node (lf 7379454317793767374980) (lf 13825065036) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 11585104750433446281242) (lf 936825693676109836) (lf 11585104750433446281242) (lf 11585104750433446281242)) (lf 1876069) (lf 3277151)) (node (node (lf 1220629) (lf 927828391100006430) (lf 1220629) (lf 1220629)) (node (lf 15638143177) (lf 8191327227616722354196) (lf 15638143177) (lf 15638143177)) (lf 16980484325) (lf 14228185172)) (node (node (lf 122606218043535) (lf 125351037239350) (lf 122606218043535) (lf 122606218043535)) (node (lf 14295916739) (lf 127557845057568) (lf 14295916739) (lf 14295916739)) (lf 8389566549) (lf 131950321729590)) (node (node (lf 12550758539) (lf 1130525562327777302) (lf 12550758539) (lf 12550758539)) (lf 122610245001371) (lf 3260685) (lf 138549069316126)))) (node (node (node (node (lf 1204359) (lf 117659421818926) (lf 1204359) (lf 1204359)) (node (lf 96218744414351) (lf 124805710315558) (lf 96218744414351) (lf 96218744414351)) (lf 53332690034719) (lf 3244321)) (node (node (lf 94567463469188) (lf 14227865684) (lf 94567463469188) (lf 94567463469188)) (node (lf 17114194079) (lf 8191029986742780477454) (lf 17114194079) (lf 17114194079)) (lf 9076870068535266394310) (lf 3441009)) (node (node (lf 963857191877664902) (lf 9298185920734395400222) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 7315496973) (lf 82467399073814) (lf 7315496973) (lf 7315496973)) (lf 16040714415) (lf 1134993976442454046)) (node (node (lf 55528894341157) (lf 963883576398102606) (lf 55528894341157) (lf 55528894341157)) (node (lf 1098995421161226388) (lf 127556502716476) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 17114783975) (lf 963883579015348302))) (node (node (node (lf 1613957) (lf 125356405981236) (lf 1613957) (lf 1613957)) (node (lf 837768498751226002) (lf 1022435875822960708) (lf 837768498751226002) (lf 837768498751226002)) (lf 105785658228184424664121374) (lf 3260721)) (node (node (lf 1140973581) (lf 14630715482) (lf 1140973581) (lf 1140973581)) (node (lf 954873085387358340) (lf 78069084061710) (lf 954873085387358340) (lf 954873085387358340)) (lf 109412288176133264657432618) (lf 3416479)) (node (node (lf 120407194820755) (lf 95663954690094) (lf 120407194820755) (lf 120407194820755)) (node (lf 131405532684431) (lf 1044957169407737878) (lf 131405532684431) (lf 131405532684431)) (lf 958515) (lf 837765197128482862)) (node (node (lf 88859811084653856798556166) (lf 1080983764853325914) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 122609976631495) (lf 14020088513050675347516) (lf 1135024762902249558))) (node (node (node (lf 1384583) (lf 12482871354) (lf 1384583) (lf 1384583)) (node (lf 31339772698647) (lf 675616913946230796) (lf 31339772698647) (lf 31339772698647)) (lf 6510338129) (lf 3342661)) (node (node (lf 3422724115) (lf 16107110512) (lf 3422724115) (lf 3422724115)) (node (lf 5973286983) (lf 675621311724306452) (lf 5973286983) (lf 5973286983)) (lf 8389533805) (lf 442373)) (node (node (lf 52229017165839) (lf 8855274923874838855732) (lf 52229017165839) (lf 52229017165839)) (node (lf 132505178595473) (lf 122052099375136) (lf 132505178595473) (lf 132505178595473)) (lf 2056403) (lf 1135006071070359604)) (node (node (lf 1400875) (lf 936826794463068174) (lf 1400875) (lf 1400875)) (lf 103971162662587912732344344) (lf 17047716080) (lf 95668115193886))) (node (node (node (lf 1812062219) (lf 786508) (lf 1812062219) (lf 1812062219)) (node (lf 12550758555) (lf 1044942875085275148) (lf 12550758555) (lf 12550758555)) (lf 130307766132933) (lf 3375461)) (node (node (lf 10182981059645284720644) (lf 954849988864278558) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 6107553867) (lf 7674539171474529533974) (lf 6107553867) (lf 6107553867)) (lf 7584211047) (lf 15301910628)) (node (node (lf 53328528793625) (lf 927843784262795322) (lf 53328528793625) (lf 53328528793625)) (node (lf 14430134419) (lf 127554355068964) (lf 14430134419) (lf 14430134419)) (lf 16980549845) (lf 954865384510095418)) (node (node (lf 26941055082509) (lf 127558583795738) (lf 26941055082509) (lf 26941055082509)) (lf 1126020317460381850) (lf 3211535) (lf 102266124582956)))) (node (node (node (node (lf 1597579) (lf 131953073193006) (lf 1597579) (lf 1597579)) (node (lf 11215841098488869093392) (lf 127558583894054) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 53332689936415) (lf 3227941)) (node (node (lf 81604190059559036492267526) (lf 138552693194836) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 13356277955) (lf 1044919785474965518) (lf 13356277955) (lf 13356277955)) (lf 132506789404901) (lf 3391859)) (node (node (lf 3825410071) (lf 9371756731943835041836) (lf 3825410071) (lf 3825410071)) (node (lf 52232104501263) (lf 891795194289553430) (lf 52232104501263) (lf 52232104501263)) (lf 1657386792662171696) (lf 810742494416699399)) (node (node (lf 99517145063587) (lf 1144027563506270286) (lf 99517145063587) (lf 99517145063587)) (node (lf 48934106488855) (lf 127558247759932) (lf 48934106488855) (lf 48934106488855)) (lf 1693419988264583256) (lf 113258758144078))) (node (node (node (lf 581639) (lf 139650057355316) (lf 581639) (lf 581639)) (node (lf 31339638464533) (lf 127558584156230) (lf 31339638464533) (lf 31339638464533)) (lf 122610245099679) (lf 3424567)) (node (node (lf 2214731789) (lf 15435874400) (lf 2214731789) (lf 2214731789)) (node (lf 1630279) (lf 78069352562702) (lf 1630279) (lf 1630279)) (lf 1941675) (lf 3408255)) (node (node (lf 120409073868939) (lf 927837187193028654) (lf 120409073868939) (lf 120409073868939)) (node (lf 8781650092566125297806) (lf 127553683849242) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 811091) (lf 1026916381478387758)) (node (node (lf 1035920284480454790) (lf 1035953265466703968) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 8191327264458147414166) (lf 14093884496544902529118) (lf 125353251864672))) (node (node (node (lf 1384581) (lf 119859250413626) (lf 1384581) (lf 1384581)) (node (lf 31339772813337) (lf 936825693675978764) (lf 31339772813337) (lf 31339772813337)) (lf 6510223393) (lf 3490127)) (node (node (lf 10403094675) (lf 17046683768) (lf 10403094675) (lf 10403094675)) (node (lf 13490512069) (lf 693635708623208468) (lf 13490512069) (lf 13490512069)) (lf 7315693645) (lf 12483338298)) (node (node (lf 52228882882575) (lf 927840485727911988) (lf 52228882882575) (lf 52228882882575)) (node (lf 131955422773392) (lf 122052099407904) (lf 131955422773392) (lf 131955422773392)) (lf 1728691) (lf 102263507337270)) (node (node (lf 11745468587) (lf 1022407285298987028) (lf 11745468587) (lf 11745468587)) (lf 119311374647448) (lf 3383707) (lf 113260301500446))) (node (node (node (lf 13624254603) (lf 983116) (lf 13624254603) (lf 13624254603)) (node (lf 68723570860077) (lf 1044957168736649228) (lf 68723570860077) (lf 68723570860077)) (lf 130307497435301) (lf 3359079)) (node (node (lf 810731505810817156) (lf 9298122870339612098590) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 14698504387) (lf 82467398877206) (lf 14698504387) (lf 14698504387)) (lf 8523735143) (lf 983045)) (node (node (lf 10625756950164884619280) (lf 1144016568390189114) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 48933972369477) (lf 7674728330355460833316) (lf 48933972369477) (lf 48933972369477)) (lf 16443416757) (lf 1080966174076698682)) (node (node (lf 95119165653132) (lf 15234203680) (lf 95119165653132) (lf 95119165653132)) (lf 8389402715) (lf 3178773) (lf 11543511084))))))
set_option maxRecDepth 524288 in
private def p17806 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x194c32b464f8ca6196231cc6710c71188e33886228bd31ac432745458d3a151225bc68f096d013e2f4804e8bcf179c02745e18bc2013a363c6c70b7d122e232848a9773169c616426d8b5609b2139c5ab04e509be2d5826e8b5316945dc43eb8b520faa239c46308e511d623184749373011c4dc4bf9808e2fe25f8c04317e126662348998976b16b45da4c1d88ce30725fac04717e930460f18c10981b010c6064c0b8a0a302a5f7c5b117dd2fa60e88be897c700cc5f141bb808a06ea0dec045037906fe02281be838701140e142cd808e0b32165c04705950b2602382c8859f011c16741c1808a07020d5c03503550fd62d883f487e716c41f943f98b620fe21f8c5b107e10fde2d883f68d6b16c435a40978062025a04ac0310129064e2368192855311ac15441038066040a080c033020103fe01980fe8163010405840b5808202d224ec4690939044e0218112822b010c08a41198086046208bc043022d02ce02080b2815b010405640af808202ba04cc031013104460218110820b00cc082448388ce120a242c4670909126e234849a893311a424c449788d2125a0d4c035035106b601a81ac835f00d40d742b9806e0ae215bc037056d0aee01b82ba857b00dc15e42798b6609e25e4c5a51791121e2338486980f13b46034bb38b622eca60dc04518352f9e01b8be698b702b4041808509a1197e26581ef03da15841ba8377004d176e27f848a8b8f169c28283230b8e176c32f4bf9864a26e615282ca9227141c21a809d17b22fe410a490b9226108420a890a922726e4216891298b311b426581ad0405315e17983470645254628384ff12a1315600a80170285314e5db8676989f11942818593189d31462b681dd1899313e0d9848a989b141c2e0c5a50b81312e2b684dd0b6f16942db4bfb83c6080a31fc1090d5618fc12d462b8d3618aa5e0c1dd178117062db8bfb0b81197634d865c989310942df4c4388b21f921d4c3a90ac119f611b85608c7b16ac0ee826c8487090c33e869b0c79301e018803503be080a4d2c62f0c9526160e38a1e8123013c4c280909333142c24c498d8d3619f2330c4ff0911178e35185e3009d186e330817d0ca6186a357c04f180e0662305c6af0c151a7e35b869f0a89262e0be8c430c1918063588600930b30fc2f0440387fe101420189808847108c2088413082a2662211c985133e108c4d94985884a10a44cb4401931626144c68401135526161fd83fd1309262e4dc898b080e26925f8c12f022117ae5f885ea988f1aac31f46a18d561a842a246658d461992622c6130beb1abc2fa4c438d46185a620c6850c9530fe35885ea980f18742f0461f8bf20e66351861e828f03340374145828e006c0a2427183b609fc13843938726152c1cc464d8c9a19543364bff8b5630aa331c6ab0cc51a2625b851d180e1a2235dc6550c991a1634d86848c8b16ac5ff45c18d7619142d385c10a7a09b261ecbd30d6530ee60784d0891b11942464c398b1613fc2df4bb38992156c1fb4bb18b662ec413c8bb3046608d460a45e58bca013a5d8c5b3099e07b40f78bb08c871a8c3214c37831a134261ac4f90b7d1a3634684b6984b13b417d8c2498670de401346b586da0fc22ecc5d90d6930c61e483948b8b169c2e24c2f8b6607bc09f8278985b14142e24c2b8b1e170a606c0e502310f7e2bb839487bb0f2c1d1437187ba01ac1ef436f86de0dc401343c58b6604ec60643bf878a15441df4c298a0e309e2d3858f0b81309628684d098470bf417c80269843169c2c584ff0b81307e2348513058e166c24e4c1d83a607442414c1b88d211b40de45df8bbe1a2425b4c19896e1acc35e86888ccf1adc3334c158602305260bc089027a305617f80269827008c0a14c1189e60802341c6830d81303e235846d004d30361b9843f07f1302e2c6842f0b7d302635a86b70d2930065db86928c5b136c600851f0c5a301e35e8692980b13e4601c5a70b8118c65fd86ba8bbb177431846838d561a0a600c1d9043a0842345c68b096d1236160848c97ff08ac1364bfd83ba08ac13945bf8b4e16fa5fdc6bd0d6518be34d862e97f318bc34d86c297ef02d4059801b00c6044a2f2c6910bc92fd614f82ca84ab00d40e881890359092e125854d04a92fce3008bf18d6218525f7c37307e52fb605f817a81c7038c070856097d7154c2af83bc874f0e9c1d6856096b32d4c0e78b58892b11a424a84d097d306240d54be788ce11ac15c4be58b66078c2684be381be03fa1dcc141028609dc1f784d0876f0ee41db856097c3011c172806e97bf11a42d785970ac1024e01880928c3b1ac430e4bdd83a201140c481be97b7078c1004bd98b4e163c2e34bd78a2e0d0a5eac1370272009a5e9c6bd0c890d7e2d3822b0b1e09cc5e285c086b30d64033835e8947128c1fc4bd189e608125dfc4630ae613845df4bcf845a094a240c46709012f3609a827282c304240b04bc38b622f0a5e5c5b106e610ec17d83f8979315c427282810b6d2f1e2d385c30b8a14c425685b6978b1afc323c6b70c8d2f0e1b982fb08760fc25e0c22904d916ee2d685ba977f065c23a4bbd8b4e141c0ec85c1177712dc35f868b8d6e1a2a5dcc56509c616da5dbc6bd0d752ed62bb85ba8bb7176c3624bb387ee157c13c4bb187ee128e1bc837b004d1286250806d0945) (ReplayFast.packedGroup 6 0xeac16646d18da21b5403746cf8d9a1b3c0374d4785ce0ae269ec0331a7935161738d43819e0d8a0bfc5e302fd35061708342885f10bc4774d3f827204dc6074997886a265a69ec0df00f6303a69dc46708d201ac03484a49a7313e42c18c02993b15f464e418f831e08da69bc4f1090134d606e80fe9a670bec19f417f8c2e05fa631c49d18c6125a698c48703aa1202499c34f069a24ca619c4cf03da30cc1f84d2f86d20faa64bcc970d81343e68786a49a5b05ac2284d1b89ba347a659c4690b363122618c0ef186131261b58cb2903f31bc2df45638ac6207c40d85d51891342e1638caf077a0f1c24e8bf103a600840dd4c5d90361744624cd0b1045206635c86730a39158e2b1881a902f068468d43bd858e166c1de48138b1a31223ebc3ed1761158e4108d0b1046206c2e888250b0613e440987d70b7e1b043388562902b15d42dd45638b06206c2b1859f07a22ed440a47d788321f5c40b48138ba2209440d84d310220d3c69047d7882a1074210881910261f5c1b98c5c9a571b04338859e98bb04ec66d44898b3e31742444d298462038c1294d278b4219c434b481d85d60ae22b1c81b0ac6342c41188210ace207427785ba9a4b13e426c834f0a39348e0ed826c9a4313e42c186411805347e361898d08e606541264d1d8aa60932689cd130d85346e116824c8d2b069c27882008ceb19d434a4cd799ae1b0268bc4731a2e168268cc36b07c1345e33a86a69a2b147422d859e996326346584d138ce6147a688cc5308e5343e5db85be9a1b15c413e85b69a17102c4084c9d89e23272320cc010a39097662781b30d0e190412e4d0986b20d8c06683428c9f02e40a7817a81d303a407385608c3701e4065809486a7031c30d83528c1308cc0f6827885670b4c14d80f30c120aca314c64f0c51341e24883b1059933b667685e0868315f4243433b86760d0232bc03f00762cb22f9c2b30cae17ca682c4a91a0701a41f0492d80c60f82495c10b001206d2494c5470aa20e521e5c3cb07a20f3c49443cb92560f2c49646098cae1822680c0e517e133fe25e84cf040133f62798cfb8af216ea1c5c3850716158267cc477057133de23e82b899eb03ac2b0462381a603ca23dc24701fd09260ea802101c6092423d81ac8c0f07440dd45f18096012402681990c46181c2f88cf381e2000c0464cf1809601240028009011a32e4079466f81aa03ca2fdc5fb0cdd0eee19483bb059133be03d809499db18040794ceb810e050a674c04b009a067407b86230c0d17de61f85f699cf14b41b04ce580e6028a671c079019602ba670cc0319bf2f141364cdd819e025266dc2fb08860fe266cc40510ed335e33885a099ab1514352453d8a7a09b2669c0bb01722d32668c0770141333e06380bd1545333616e8a468adf13942b785b69997162c61086830cc11aa616f86a8999307842684cc78ce21b02662c1850331330e0d98912820b04c40824cc18a9a09e265fc23504f132f603d81429977032c04c43cd86ce0f3265cc5ef0c0932de2c185c2996b089c12d4cb38afe1582658c19508e532be289859b058e125a656c2ef095532ae0cb857308e532a629e85be8d2309f43484ca78a0e171234cc1dd0d3132960ef84d09947308c2684bfb8afa2fea32fc65f04f131b62898c6c994315f4240494f8a0e253a5ecc50517b10f3608483cd0745255e1158956993f04b40884c9d834e120a64dc683189d32662cd84988d5714243554c978ce2168a64ac09d0a12084a649c06d00d20f8a648c09d0a12315a647c2570b450f76084859506ce0f724abc22712ad32362678204991704bc08b4c3b827e04f413b8c3a9913019c15c4c878af60b7c15c4c85872a0e4c2bd82b899070dac1ca4c8180c60d8a63fc22d049d31f60d384f1090d31ee03183e298f3145c2684c77845a158263ac1a1040131b61638338983b307463681ba98e70f242cf4c7186da0e42637c6310b6d31b60c4848298d70a7c164426f8b6e30f41374c698a22165c17182ef092d319e2888597093a125c0e984aa98cb0dac1c84c6383a606ea027c2b30cae013a630c56708e1317e2cf8c5d8caa1a9262dc081015931662b385a0985b020405a4c2b81c603fa5fdc1a704992fde04080ae979b03340594bc187560f8235ec0e5022118e62b483d10b3d179e2f3863904451ade1df83bd06ee0442358c3cf0b3d1aae0ec867a8677131419d46a9853e0b32351c3cd0b3d0ee60b583b8812300a4048469d8082316a34dc46718b118b610e862c894716c425146998b562f322edc4650bb51a462d58bc08cc31194330468f89da0822346c4ed17f509c62d582708cff010c5fb46798b4e30aa238c46308e103c601580f089131194244419b805a066a0cec02d033906660168198856700bc159408d80520232047c029011d043e01d810e821b00ec086410b8076042a07ac02b01e9027e01c809e814700e405140a1807202820dbc03d036d06d601e81b4837300f40dc40f7805603da079c02b01e50b0e01f82c28b87169c2e146758d6e19e22a2c6bd0a89195635e867e8c4f1a4431346218d2218822f7c6910bdd18de34886368bf71a442fd46258d461892306c6a30c19180e35186028c83195432046118cea184233dc69b0d1919ce34d86988ce31aac354463b8d5618ea32cc6ab0cf5194e32986728caf)) (q (ReplayFast.packedGroup 6 0x24b2104c0eb163a0b645908aff019a2a4c0a7813318862c92076c0ed01aa03ac58e82d91642012c02480cf019a2bfc52b8a93029e0ab430a817a830703ac58e82d3163e0b645908049065a060c03b8a9281db03ac58e80d505a62c7c59382d91642012c02482d1070603cc2ff85f501da2a4c03b818319cd03b60758b1d05a62c7c59382d916420b441968ce681d7012c15e837d04122bd40758b1f05ae2c8c1c68ad901aa03cc300861500922bfc0bd8209057a03ac58f8af515fe03b416a8b2105a2053c6d78a9281db2bd45928d7707ce03b2181c14f1ac108260758b1f164e0b5c59182bd071a2b641818b09041201940e98b17161a2c4411f81851b6a33bc52b4209857a0df40758b1f05ae2c8c1c68ad906062c2459382d516420824237852d01d62c7c16a8b21009601246a2839914ad08260758b1f164e0b5459082d104110c0e0758b1f164e0b5459082d108fa075410442bd81d62c7c16a8b2105ae2c8c16882bd1b46100463d835b17860dc2104c52d095503b622c88ae81d70b4414f8209164e0b4414f80eb19f20cac4f489e701da295c0cdc0cf00fa02520c1c31906520cb45928db1152503b60768af500ea03ac0258049086e060c18c8329065a2c94549815d014217e42fa86030c2619bc56c838d164611540be8afe83070a7c16882b901d62fd424f835881db03ac14f8047006e0b444f489e70bde295c0768ad901be187c593832b19f210dc1c48183004e0646044808709a1060e14f82d1057211bc21b857b01d62c9c67c832b1b662c244f489e7003a060c2b0819109a20c94635830307de0f020c1c18305a20cac4f489e70922066c5fc8c371619187e14f8d8281db03b4593448f8296055c549832d17ed03b62f780ef01da123c4f482d1053e03ac19589e719f2134401b8047010e009c0c68b0d03da06440c18a571b662c2421b82b908de15ec0cd8d6f0ac1066e024804d05a212441658319065a2c4454981f7041a066c30f8ce4891f03ac14f82d1064a10dc6358d7306d6321a195c48f06560b2a076c0ed01de0a7c16889e913ce10dc15c857b19ea341c1ca45ef81d60e2e03d8cdc81d736cc14f8047006e0b444f489e716420b745918b271a0e10dc15c838b08ee17bc075862114ae01ec01381910402025a310cb2105ba2c8c14f82d1086e0e3456c82b908de0df46d98b09009601241ccc399162117be59082dd164610dc1c68ad906fa012c0248af501aa03cc30285ef0c42295c1888bf28c4336cc5848b2105ba2c8c593843706fa27a414f82d113ce0ae4237838d15b22bd4674804b01aa03cc2ff85f508ee011c01b80490c42009c03e8079091e2a4c35482cb07560c64592815d19a133a60c18ce9198b08fc58b462180962b6457a80d501e618143108b090042006c6628d7f162e2c3411f8d62998b2b64025804d00ca074c5868b17047e03d43028621198936de11780269b6b07dc2f84db182ba02826b9ca57053e35cc59282d106b6033457f8a9302ae11646d84db3853e0b4467b8b269b6301cc025804902fa184c30a85f5187e023404f8b110416083458681f71612181e0c486069b5f0cc4066835a990f24a41ca8393190e0f0a6d6c4a31b5704f40134c778b6631da6d4c22f0462308a6d3c2e1059536961c983910afe2f8a496c0671259368e27788149b4315342dd44bf897e16ea6cfc3f507ee0dcc2294161886605826cec27f10c1366e26a84709b330dcc21e83f082c319e40b086110d89365e00f802306f205041fb409380f6024a6cac09d159d364e6c48d919b1a23126c7c565103d363644b840d10ed0d7e0ee835e9b1336246c5c409080e22026c4c89f1b0f102c43846238236188a150c2b7086e0a8419c4d8589d2120a6b8c2c91ae20b3267ac0ed19e9023e03980b7011d360e1c682b6998b33140f980929b030b8c0374d6980ee35a2621c175188508261be82b683ff07fc25f8208855b01cc0248c3f0c02023c15680f29aff124c0df45fb835234dc0d64437853e0b7c15b431d817a0c7422b83e7014217ec21b4bf380ea023a4c5c12302aa2fca086c11d029a262c0864d7d86da0fda6bdc0b701412fce0698bf2822b037408a4d7987ce05743f14d7786da0fca679c2ed07c1040607181008be730fc679400b8016000c18a85f3011d35d618a808e9ae70bb419483ab05910e6602681f719e2066c1cc86210bda1814046800301e535c628984989adf03b41b6814880fb01f403f84d09adb00ac0c086150c2e18042f1800101e535ae18e8157014135a618d80a099db00ac676440385da0d8a151c2a30575100620084031ad2103443a4d698806225219bc44307e10cce199833709a1359e06a823f01e126e617284931371359609783af0225358e0e38185033905fe062817e97e705f45f980f29ac301dc04f439f873e27c26afc081181d276605c89d89abb08f409280f0941328ec16c8a46930b26145084207806a00c410349df9412278c11d89de941308f411f8a0893c3285c11e89e08d5f06143574cf38c0233ca6adc01500a602526acc4f30a9216ea36ac2e30da9355e10689dc9a4313546904d5581fe0e526a9c0df020535465f180551a7934d60968d348bd717ac0be4d4f823a04326a6c0c50bcd352e17784a69483117c22e8a409a93119c23681d503591a6e02d8065019e1a6a36ac46908d6) (ReplayFast.packedGroup 6 0x170a6c8c8c1117a0dfe1bf8d3884b306cc3248c4704b1363e2ea8d26877b0dcc21d83bd1795360e074811898830e246208c4e9987076466145df83ba177a6bfc1df0d2935ce2e988c68adf076c13f856f187a09b257fc2f315fd35be5e28272877b166c16383bd1a020f1a6b6c1b319cd35ae2c18c348d4706440a443678ad20d9c3514d69832205026b3c21d0a3d0dfe23185830b4e15a436186c1131a19c41bf86a09877087427e8c3b0a3d177e28482f30bbd189e17b8626898f131c1024d638a0e1a6a5f4cbe117d20fc26a2c4ed0409313613f81db09ca31324afc42511f515be13f856e92bb257c4ae4d2786fa36424b1c4cf05fe0c04103802692bf258c1a4895e9a47025c61b807f07ed334e2cc856098fb16c42cc843d1b322fbc264830119a5110e17d844307e92f360ed8bcc8683310c1a043c5827631f41e24253806a00cc1294113825a044a68ec2c70b36144c631465f8b36197a4d7c433135d337624f8482932f141c60141d1976633741fb41bd83a206f2217c997086610ba4cbc99711f5345e2838d1c8703123c1c0859e9337345c6918435085a266a691c9bb0856267a68ec505127d345e48a8903085223ba689c37d0801341e09f813d181d341624f852e99bb0de41bd8cdd09a12e3e22f8b8e99ab173c0ba46a38b0e33543514ca589e635646524cf989de121a621c037006a121a1a0cc4306812fd61178bf499ef06dc2b046278a1219ea1bfc59f06fe123a307c045008e12720dac1b50c4e183a678c06d037933a62be8c7699cf13dc2c2848a99cb10344214ce181423116622817c836306c4316467d8046009433e4cdd83d6079c0134cd399ea0502667c30105fe06dc01381a10499332e1b985608d4715a4351466d89f619b2662c51705f61342351c5870d4532c6063810c994301ac03484aa8ceb135428e466d86921472334c6750a3912ce2d586690cda1a8435d84b304e5327e5b88aaf02be2c1a637c035006207fa592c13511710d061a08b2509052d5e00f802302812c9617582b696370ac463749998b36266257fc4e70cf52b0e5538aff02be2d7a549ca91164a055c5494a9182aa054c561420984122d5c57e815f154908261048b1b02ae2a42572cad515ca057c5424c9183c608b413c4c8787e60fd42af8c7d899e09e263ac4d51a2d31be26a848f18d719d428f44bf897e09e2621c1a5004d304e00f8c12819f033c0494c3b8cea32aa32ac6550d252fae5f58bf1078d30de03d80969867159c26a8d390d8632c41004c278a8e347260ac1e118e92ff64c6867308e607d428f40a5814a0cea5fccc2d016a020c13c411381ba044a08bc117025a093a5fbc4dd0ada11ca5fac55f046230541fc4bf385f620525f6c3f307ea0dec5f4c301004d2f861bc82ff07e12f6626a898d0ce6123c186851c979b16dc61e8644977713b45ed4609962e1822593ccd71a712c8e27c84d51a2634e258fc2e5059118c62db86310cf12c762b989aa962f007401081429623349c28f4b0d83c20802584c9ab15eb331c69c4ad998de300a560cd0d187a1a424f4c22904f6348a4d5c2610b1216824c5c1231ad9197e2d9865e902b16cc61d42ad8b4e0ab2407c1ef1865043606d810c863b01dc18e469b8b06363a337c4591315193e093864e8cc3037464f459385de341212ec59304b90f362ca83cc8c5b13f4316465389f2309a076c12501d918860928d668c3f02f46b445fd817a35aa2fbc2ff1b2d17be21086788bd70ffc66c45db883e3242051c331014512b61758cf6866f0bec19b449189761a6a247c4d518c10eee17083ba890b02f4669447d8192333a21cc43517b10e662c585da8717162c33043898b562ff21c1c563101d0cae2be8c7c86530b7c635432585c22fe216dc2df17e90af601a8be8855b11945dd8c208413054c0aa8ac0836f08c46db4183830606dc4d384d3102906de26a84dd135217544d54185895a12bc67041839356138c4c0416f85de0f8a079c0cf013103ae2bd8484814705bc5e6408f835232840d5404d88920efa025c4ed0a5d01260758b1d05a62c7c02382db16462c9c16c8b2100920b440c18a57009a03cc56c803302620c54588804b00de0d6c0e98319065a2c34549820d00e6023c2fb80a2809703ac58e82d3163e0b6c59182d1009a03cc56c813107c20eac592818314ae0c5416c8b21009601240668aff152611640ab85eb011d01360c18a57009a2bd40758b1d05b62c8c1698b1f05b22c8402582d107c60dc403183ab15fe2c942478bed0c2617d41ad80eb163a0b4c58f82d91642012418c832d152601cc05040f381d62c741698b1f05b62c8c59382d91642012c02482d1030a00d40ea80f30c2a06dc1f08be1075603345928aff1526055c0bd41b78096012457f817b01d62c7457f8063009a2bd41698b1f05b22c84168848f164a0ca41ad40f381d62c741be818314ae012c0248c3f0c0203cc0018d74830b0df45848b110306295c0fb8cf1198a17c20c1c04d15ea03ac58e82d907162c82076c23f01ed013616880eb163a0b645908b2705a62c7c16d8b2301da2b64098820917822c940198be103aa2c240e98b0d030a2c440268cf307360f9c1568319065a060c54985f90bfa08340ae86250ca606dc6658438855b0b440758b1d05b22c845938ce7041303ac58e82db16460b4c58f82090756))) (q (q (ReplayFast.packedGroup 6 0x74412281d704c6162411585ab0d861b0413284630ace1a841b2880909c23734411426583ae098c12281d10d7e191c2c486c3103616ac40481db1a52232c440857d04ca101c6c8889e84cb208c28388810cba223c6d9841d04ca0d1c17984e908ca0c8446982bf093e30746c742ad869e136429041d184c6075c0e8881b17fe10842d141d1848a075c131835f0b5608ac36081d108c616242b386bf0c8e19c4361824503ae206c1318273026620244408265111e2f2c35888aa83a309140eb826306be204413186bf0c8e09140eb858910361b043388639113e0db433186c3045616ac1398133101234a4465888109ce074424f88d308ca13fc57f82ad111e0bc45e58cdb07f222ac3f7840f079e04242cf8535074507460eb826309d215f4384870703a10d7e0ed880883a3120424182b5034a143c2d881d10602009c0db80fb049d09962828afe848b08ac2c482631036075c1328245119618ec4a486c1104616ac2b384630d420d7c1f488b884cb18ec0eb881b04c616242d887b71a72300c5ff899709ea18b44a8841912a60bec234894309da09923dbc6c10b1208ac2d588f108c6159c35083650f6d23c612281d704c6232a3dbc58904c6075c122863b11961b0c4118881164e375231dc1d704c623c43db863a91e3075c40d82630b121edc6018bff184214142108419051a246447883bd11fd1ede361898d03be09140eb881b04c6232c44089411b7623640ca84ed0401168e14687ee848b098c40d81d7048a0dfe45c829d87fa2202122c2450b461b0433881d71036098c2c4829d0c72227a14ec2450b462fdc36086710d86075c40d82630b120db441e8c9d053a14cc1bf882303ba36421bfc6851046313c440888f11a60bcc24f837f09b2236214ec32b056a069c278857b1886167c1e483cf17f6309c14e8043008e0f0c3db429d853a06da2d1c1d71036098c2c48d3918062ffc4cb89530c5a254420c849f195e250a122c1d704c635fc41e824509e2077c100819503ae206c1318589045609842d186c10c75168e2b586710b460f441e7889f115615ec48542459afe075c131883d09e2077c23385b1198a075c40d82630b1209842b58c310ce2168c1e8889f0af60912618c6c11b5e300a122c36d0ad609840ef8201032a16241158244964f12d46e1490b86d6091231dcbff051a242a122c63b0ce230c4122494997fe265c20a894883af206c59381d71a2b102c3fc4d058a1634124b1c4e309ba21e20ebc81b0816206c0eb840910e120461318db283af37446cb858906da20440d3869519fe075a408c6e30dce345443e8dd106da365c2c4826b10f2118c26e89631ade20424b1c4ed0afe0db40ef828d0bee258c07d8231049d374640d83ff10e9365e6cb827d1055328e2868ca29adf265c6e686c283af075c6b74d158aca206c2c484f91a72135c36186c10ce619c468a4dcf9a721b043388d2108b6371240dc2630b7a206c6dac5190bad2fde6db86c09037206c4604963840208140d0802712c601ec1fb481b9ba233646e78dd11b2e09f45938589115e1ffc41a84ed1bae206c0ef8d7f040222f40ca828d1b6a1b0c4c68bf69b6b1f945ff8c21087210cc6da88a49baf0db40ee89970d8621dc2718d6f1b9a133c23186951179375623184df06fd374e2b08cf5046d374613188c49b9f349c44b4dcd83ba0dfc6e1c2f11add2c9e13f8d9686ff16ac28381dd0cf5098e1bf837d164e34e4361898d1b8637346d18dcf1a42123c1a7802f0dca098a6e7c3fd10f137365938d390d8613e443b8da317b222f26e1cb271b8622bc43a834f1a4237226e5c4f317692c9e2ea8b27118233261fe887c964f17546e188b4853b079434a426599923472131cd390d8626343608589045616ac231856716462c9c690848f0d420324132826306a20a740274dc99b4622c26e1c5890baa0dfc1b68da3176a12f42798d6f03b6370c4024dc7891e371415583c90721370e3ff880112821fe21bfcda306fe17546e14dc58ace167a1bfc5d51b46349c6e3822b06fe37126e3cd27080e21f24adc34f12b537162038878896f16b425b4dc39136225c44c894110e12ff62b38bfc9b830ba41cb4dbf85fa0cfa6dec2ab072d36ee2b384df08e536e6402827b107136de33889ab8ad626aa6d7c505111d365e2c48565030936461b682fb1add30c661885a292830d3c6904645858e0f1a316c5071281061611581850b6e18b4322421b8c36086a4a0c5051281363e285849a9a5327a441e435f8a0e0d7a693c367109532d61308cb49a2713a41a0c57d068119160c28ad88c5b1acc2588bd30c89145e0d9862c86cf349c46385d11a260d9c6d185168adf0fbc40a45179a4e365c6c88d8f05220a3c1b385cf0b96119c2d888c510c21bd4379881b118208ac26b856f15821ffc41a81a70d2a33fc0f281e10afa34a40a084a2896f145c652436786ce349c6d743679a4e36446cb8d8f051e231443088c1103622f42d2822b08c60d9c25b88a49b2f0a2c4634d918ba6363e4638d279a4e368c6c78d270ad223046c888bd1a72089411384d51b2e20d26dac8bf077a221a6d9c5bd0bad36661158272870315a41c040e781ce046225bc4fd03ba135c21e83730b4a118c6cc83f305e204cc25b86bb071136c616282a89b5f17444634d978af2347a6b7c22b07e20fdc20781331ade) (ReplayFast.packedGroup 6 0x185c32186150c3a1804092802b039a08fc07680f104d2099c000800901b2035c2c485690bc606640ce854509c219dc157439d8192288a12fc4a11475094e1cd846908d60e741d08a37103628ca10dc3b3146506fe11c816d9a9228ea039c07308d211ac2fe8d7b146a0c6418f8da7146503d65178a11047628c206dc0b9018a2742050c51f18121262038c07110a9024e019846d08d6020406f802680ef11a423681d3037d01c603b84bb0a92024c2dd80db144e02842ae85490a06279c07a8253049e198406e814b02da303c4ff89d300e2049c05c821b013d03d651080f5018a27fa07aca2704be140c4f38a21039e259c233896509ba15b44ac80f50c6a2f3410f40f5944e24c451081cf051a19844f181250eba1d6c32186030bc609a451882d106ce129c07a806901a2122a281ca2708d211b412b850284bf11a4236825f0a07285c0df81d31461097e513825f0472119c236825713ce140c2458069025a06b44ef45038472289c06e89df1a9228c2245c1110296059c0b689f313fe274c05c8d61043717d4309817a8143010c02280a08127024c03b821b104a0a1c41f827391c209f4436425d850e158a10dc46708d211b46ac85d5035e128463c409380ee024c43680db850e2092049c09301b612ec2a485bb11c1036e13f880a812711a42a4855d049a2f7410d882480ef01dc234846d0416070c2338ca70a0606cc4fd809312fa25fc4bd845d0915024e50b8a130996157413c825d0126271c0fc880a8127285c50a855d08ce11b42a480db0126093c0d7891f03ea281a049cd3d00a6024a12ec55d099609e450a84bb040a036c2ae84cb04f2152441f8c7f0e1a34f206dc2391aa22782050c9e704ae285a03bcca703ba08ac135846908da082c0e18503036609746278a1f142a1a0434382990c8e177450989fb029609cc10a80c501b6193c03b86130bea182c0508d4f06320b0462f8a1a994f11a446a421b8982132c25d821a994b333452449fd85ae29224fcc46908d60b3421d82ca938b27144fe81f713f1326e17784a698f312ec265820118f2289263dc06700ca129a63cc5490aba09345178a11146208ec0fa891e876711a423583b30599317e234846b18f116160728d5e891716142b38c5f09150d866ab8a1e85db0bb41b049ad9186349c4d64c1985da0f8a0a3c2ed028d2fb669388c297d722ec1fd88c697d30a0436842a185d60a8258fc14502820db400e8be8961b16142cf46258a0a1892521c2e305da0ce24decbe117aa2fb20d1c4f103462c321e3c043008e0f1a40bc55317d50c5e60785b10af215841bc8817004d0c2e18b830b0cf526960398ce080fb025404c84ed00f925264618c1d11ed246e0238d809213246c48484211379246e20a8417123524ae0e78d4c877b196c521868a82cb0dcc17d81650779084628182108b83141c298459189e6078c66085ba891b1644246437b8af216c4264830119ed0d061bc837b06da12f41a0418f88d2166c16385130642158424e80e9031d14de23184dd1832312a253c46908ce129a298c5c10a6214dc66f4531980614c42e0449989ae16da152c49d09320a9458f421186ca06cc4d2821091cb15e4303824c91c707540d54501856a0e5a246c5010919040e0818d53197d1a6627985ba8cdb01ec013466b8b62332a129c57904a5192e472836711c50d0618083408c7b0af424e89490931189e2bc822d04a624aa2a1cc3d0c79071e01e81c688e316ac2a142af855e11c2138c27f04e230f462545438856150a2efc4630bbe1a4c3364543826a0bdc313864b0cd61a642a183ea8913161c1608501091124ae4958c9098f30b9416545df8b56177a4cec41f1339059628982c7064205941a14af58b062bd2621c1d110912bd657a8dc49863326c614497992f207444b64c1d87a2349a47fc4f90c810e061c08d6a8aff0b1419c457991fe15fc2bc8d2697f70744429457f8af215fc44b457997f615e4205857f10e115e65fd85790afe227a5ffc5831ad6331c6e24bfb8af2362a5fbc421194d061613f818497af051467781e3040914f64108c2910a112c62e285c3096214f2313c1dd0c4d12ce25983ea964f1b0c653490b8b4e1414179867b0c961b0c654826c91ff15fc44e88ff12152bfe27c85c492a711044a8c2fb07f1252617281d50955250e2898d0a925709dc40a82010342305a48cc42112090e0636186c1131a19c41c0490b8af2237247fc40d10fd23c62c18cd71ad50e062c183809047145419c481b85c60b32408c2fb08820fc23dbc43517711abe20c858d186918962c185be815702ac22482fb17aa0b145eb41c7838e1aba306c60d0c4a24aa358c097186e07bc13c41e983d231e219bc36d066d086e10d82048d43034c676431d82ba0c7233ac4e91a0919162338ce88c7716b4652463989c232aa316c56d1a35168e2b38d1e8afb0194255424389c232ac0cb824284b308ac12c83648a430bb41ad41f1804207c227ac5cf16690d9e0e884f506ce10242e88881080e0d9a27ac883080e349a0c6c18d0385127e2778c428903018c1ad446580ce31ea1f4c40711050e8e27d834d0a390dfe27b851c86cb08ac31e435f89f60d3433a43218b36191214fc6b504cb12f45da426383c206ea122c29f0571075e2bd8d3683a3098c40d81d706fe075c131858903a209144cb8822848b)) (q (ReplayFast.packedGroup 6 0x127a0a4c1df09e6081a085c10b085a10d43cd410b8e1e10a438840838106195c08584e9029205ec598803d161e05f4041810b09d20af4585816d031a296a0bdc083021614a459b410b80722a5c32b810b166e05ec0be816d14b6020c23b847916562c2c0c6c30f0e4e07dc58a417b807a2c3c0bd865682fb020c01e8b0f02fa195a0b6c083007a2c3c32b816d02fb13b4278817b966e074c1728493094905b601c8cbb152d0526595810d85be0912085cb31019a042a041c039152e00f4587865713de27b40418149042e0864053810c8293020c032803d161e195c0a481c08107195c01e8b0f010605262498b368107195c01e8b0f029227bc01c8a97010627b40c68332810702c400f801d0106021424a8cf10595052601c8a97007a2c3c32b89ef13da085c10c8333021b13444dc8b3682170b84196835c820b04142bc8100820f0e1c1c7856081bb2fb444b40db97f62372069c86100ef102c42b403f836a042a004c1bf0c36036a000c001007e0022038c46708d201da004c001001201c2049c1cf145d01c6000846708d60ae41758a49020e0374000846708d60ae416882bb06fa2904094807107ae199430b80c7030101c6083812901ba0004233846b01a60ae416f82eb05a201c45208469073628fc0a48093022621ec0a582c106a50376000846708d60ae41758a4681a7041c000800901a6186c0bd40d3800201c40698d5b1a79034e000800901a632940838a41006e11a4236846b033a043402180dd13ee009c03c89dd033205f41058a25037a0d82086c9f7020e000423489f102da04341cd86a8837f031405f89c88127024c523419d8252049c516417d8072041c0008469029e06640be820b0c2618642fa8cd106320b6c0ce85e5005a283c30f8a0c833b071460d89848333053c622830282f7031c4ec416d93ee291c4f88cb1029329241cf8a3e821f22a442381d110b9041e000846708d62074502403f88ce11ac01f40f1904e074441440ef8dc21c140e886dc81db138413f8c5081b30c6420e899a81a7034c00040d782361a82069c46708d62072038c55b08ce11ac2a482bb00e20ae2049c311139d01c61748394807f0ba415c402b8cc20f0a004c46708d6351a000c07111862804015803f0002279401984c90ab611b4235870507ee117406f800917aa28dc4ea8d650fda054c4f54071800227945008071007e00ac21f8093146e307451b800113ca00cc264855b08da11ac2a483f7072211743d68bd4812700cc264855b02620f8402c8d3f07ed01c60698a33007e00044f280710082024c5d940d3807e00ac4fc82e5147501c650089d5007e00ac00089e5098213242ad8549057e01c421d833d022627ac0a9808d146e0e4422e8948811b04c46794071857e0234015800113ca114c0698a3500e219844f54071811a01c4500802b081e153c2ad8467020e054c1e183c90fce2ffc51d852d0fd5034e500831b08be221a046c46908ce28ec2e984a0807f023401f85d50145034622f8876814717ac14e88c4811b119c234825e80ef14b4250403f915e00fc039c8b9081621d201fc4bb1ab233ec3fe8467116211b441981af032e282a015c4c90ab628e41f8802b13ea0f9c4578459140100ae264855b07e228e400089e50a9e130406f80090056272c69e807b0086011c62a83c7029227ac1a1829504a6108c3d8402b8002279400489d5016e28e4500815708b201cc2fa861302fa049c51440098082024a000c00101b228a2000c03f146a28a4092800113d6034c01580f1073a0022015c21f14510026069803b146a28a4092802b08d211ac2ff86050c1617941688a0905aa28cc166839b021e095c03b8a18800300fc51a8a29024a00ac021808d014618141ce800113aa00e42f0861d01ae282c11f862101e227d40688009033203b44e581f7144503b6236846b006219b206bc03f146a0e74015808d1452049400089d50072178461f80a30c0a010c233846d08d600d40b6823901e2034400180d5004e27d403d80ec8003028c3028043145204940008a0b006a16144fa80d5037e03c2000c0a30c0a288c01f8a35073a02340218a29024a00ac11f862101e227d400080090b0a1784018861d139607dc0cc40a3807e28d41ce802b007e28d40468a29024a179401e8a191452119c0518255141608fc36940a381de1574234854917ba0942046c2d105ba0b5410d8a36807f067406b89f501aa28a406c8125005611ac0e680f10c0a180431b86151402288c062817b029605440a6814f147227ac4ea83310776028c06680af1466082c00d803f044204445f885e50a3234ec4fe407580ea030404641cd839a28a206bca0101ae031451140d79452036406b821f8472073611f816d141503660e78a2281af28a409280d702f6052c0c080d90bda18d40e680ef0aba15241288a0b14520494511821f04ce033c4e54267805607dc04685f30e3e00142f885e0843f156c2a48d59072e20bc204883c839b119c2368a23033a06bc12a81f30922286410f820b041a316c4ea419d81de15742a4824e81db272c51d808d03e6238a06cca29024a190c301826901e203dc1e880d3146e34044f540d79452270c23080ed141605b411c8a2908c2270c51181cf0c2e190c30a8601024a00ac07880f704d2099c00080d901ae16242b485e30d3e0f4c353859e81db) (ReplayFast.packedGroup 6 0x2cc20cbc7bb0e26011c022804100862ad454b814d07d614d429d83690f660efc1e488c3191e1daa0c6c18d0216065c0cc81850082010c22f8acb02a62cc20ccc71107fe1c620cbc79b07fe1eaa0c6c10b0baa06346d187a70b061e946e787a0831b0614020804308be2b2c59881530d910616023804116d22ab418d8b6282fb116c5b44149801a07b46d541118af2094203ac1f900e9041e18c80d91336104c486410587ce0c4443a40ed814623144578d7d1b1902a609881070209022e2d9822d1965018616c8ba080bf04c41c3810480bb161c02dc3cf1b890146470840b118d00de2bc824c806b07ac054808a80670d3c1a4897680632a945a3820d1695003610d800c80270d9461e85a8802313f46b3400d802206143c680110f1e0034008805109ae1e42006c00d002206343c483a30d2e19c44d58760801b00343c28011801a014400887a908161e72008c011029201443a2840b0e79004600881850df5004600880510e0d00461a484d900b601840c2800d06ba06340198035006e15c400885b700260c545bf824115d5004e0198031006a294c1208a6880230d2426c850910310036009828b0019003e26b8ac0801b0144383800f031a00340a4805d00b6017c03086cf09ae00c401a821d158207fc391400f8522061446b80510f9e05243a08319031a1c543b7822704c21624145877f04fa1a4412c86490c7e0042006c319031a06140a4800d001e1d04148828b0e2a1dbc3bf895704fa1a4407686490022311c084859504b6098446b400f801a135c0c6814900ba016c02f8061001e1b3c26b8571158213f4145875f04c21624588400f82921d0c560828b0f010036028817d0522173c0288717001a052402d80ad00ba003c0888208831b1d44028875708161d2a0c2c5d3002505b626a85de81db077410840518ba2004e3858701043601440b680ed044200c401a801318de06143e3872d0ea608741308b8916e607ec536418581da08842b38185031a0874584871c831b00c401a87550e62065c1308b7903f2299a0c2c0ed044230a436086710b062c8c3aa826118b1004e028820b002613cc103401380a2004c11085070436160c02f80ed00c205b42558185037e063401880350ace13545bb8b1114e62e3411d8198837f03b43b7418581da1dbc6378221043a1c82076c5d500a31c1c009c0130a3216d46d94013802603b420587c2802703b427181c102920914009823f00a211bc0fb821f0f5e1cec39482810b06141c56c40518442091436580130382014410f8bc90d662edc614876c80a3017402d805f00c22fa40ec850701da169c02e805b00be018462585370d7226340288309177e1b42028cc4b0d662edc61486b90c5603b40ec84e303fa065c3a44013848a0524009821700a2061438d4051848a03b4009821709c6141c028872d0efa076413f853080a3085c0df856d189a1b7a009c051001e003400981f71a25091601880350d1d08fe2b68571043d08860a486cc81db070407682210f1a1d2c392878703ee1e2c26e81490e7200c401a8ac10d1a1dd2103c1e3040d088607681bf044108e60ee85c0837f00c401a868f037e1c82110c0ed037e1dba076c1c104421e343c381f70292085c07681858e7e1cdc39a856d030903b60fb878b01da1dd2110c74b17921acc5db81490f1e1ce42c18996843f1d3c0fb8752842f00cc01a8579179d070620686e28023052400887a30f6a34743e641bf8af200cc0188035037e07445e787230d1e1dfa0dfc031006a235c3478732836b2f4c5db8421096106162c7818482f713e428f40d78076035a0a4c1c102f61c040da8217037e052210bc1c10e02074414386de837f10343b04149843e085c0df81490e49085e10b821f837e1e4210bc1bf042e05b43c54217842e1d2c10dc033006a092a10bc17b0dda065c3c7817b00ba00cc01a806107c630745748b7d047a2dea105c6df03a21b620dfc70704161c040a481bf042e1c841b382870e45085e36c81bf056205b40e08031006e017c0308367050e17543bf84ab09f22c6c53b81f9172d082e383816d0ded06fe0bd81c10f5e06d63b281d1050e1dda0bdc6e30de605ec0e0820b0b06086c10b81b504321e640df840b0f5106d60bd820b038206d43b381d1050e1de20b2c43b02ca2f2a10bc567006600dc3608671042d05ee10d820b0ace07042c183e507fa087c1e4822102f61e74695862484430174030821b04160ff410f83e106d60f2426f85670382160c237805f0b3e1ab4352898d176e11cc20287c50aee08843e08469195e166c2558769180e0744395877b032e31dc3a842219842070210fc033006e0e4a105c8c30f1e082c20587d0841715dc105421b838216f410d821f0f91086e0e085bd0436087c3df421b838216f410d821f82da07dc2eb421b83821e2c10d878b0b7a1f1c27c84d9069e14742eb8693037e2edc3de84151ad5086e20585d50f95086620e8624842f167c1e4839284170174019803700c20e4c68c839683ef00d401b857b039b13a424341c1851e1c2a0dfc36d006600dc0dec577072d06d602e8033006e01841c98bc307c106760fc8b7482bb15340ce415982ba0564582415b955a056c545419d8abe0e5a0ccc1fb0e3906363b6816d0ee105f63b8875704c21f420bdc17b0f7210743cc417b882a10a43ce416d8aea)))) (q (q (q (ReplayFast.packedGroup 6 0x2a543378aca890b049c08e8ad6846f056411b447d890a11f455c448b88ba2e3a244caa315f6057c5a8447985de0f82050c4d70aca028223bcae315b6054c543446f95062b7c0a98ad28743146449983a1126d11b605d8aa888c30b545d3443995da2eb43378b32885f117c22e8baa854f0ca416482a7072d10a614b80b0884b055c0a98b368847055c0a98adc82cf059c60640d795ce035c58344118832104445d4413882e26720e5c1cb082607245c244139716072e0e581cf1705036e06d886a86672fb44d4432d8b360f0a15dcc011a490a4e144860880b7174445b88bb1092163c13588af0baa22d414986c30d821a14338832d10660a1c1c18d6d11660aec451805b1b910aee234826b050e0e0c1168579117616cc45786f101160aec2cd889505122c5c67a81430ac230743f182071a3a020402f8421110a34b46ca42938bde30a43f182930ac50cb658e8dc880070834001415982b605640a68151152d056e196815902b50cb654d8af102be2cf2123c1d111b502ae05585d5048e0cb442781d111ad0cb612385d5032a0ccc6d1832c866702ac12381d106661b0c461887f07d719cc6924333848e34e4329885086631054451432d909e21344288d390ace13546884247848e174442a4247865a368427784f30aa6175425c863d09a602ac1b382470ba2157c2a688db11420ccc46688d5072e159c27b82ab066102ae116841310d602ac2ea8866815708b44308841082621ac117855f0ba221b41f580aa882708b420988608157163c4cb86790bde0e0c20c87db01562172209c22d00ed02ae14b886d0dc2107420a885910be02ac66d43eb8d8619cc692885687cf336445743e5878e212a1ebc2e706c50f4e20587dc878f102c421404181be32f2006c04100190eee26484c1067905660a78158846f2a7459c815315e5007600e8236862301ac07f8310873b229421288ae86f70d3c1ce41fb86f607ec48a89b3084e26ea11bc01b046d011602281d300dd05fe093817e877305ac22743b383b636620fdc1fb135e240a0fdc42d12bd06760ce81f503f629c20cec19d14d50e8e04e85c6874325341a4893e868f0d3c1a3888a873f230443b8349110d0e761a4892686ff200413d8836806700cc4ba834d12e50dee1bd84210836105c4d8437b86f62434208890086f7106420a88f886eb10bc210841d083223aa06cc0d9082a108447643738af208b425f436f845e06aa1b4c2ff05c90d962b08391055600021b0ca5502a6293a1aec5670cb211cc0ca803686a7078c5e84333918e236c1a78882865b174446f418d8baa368c19685d1066630440ca88cd11b6237c42a82610b120632199c5d10baa0cb440582871b46233446d856309c230ea198c6691b350cb619685d111420c6c19685d1080e26b2196c31b0ba2372c2ea8bb509a620fc6d185d1050e08b401b81951016237c466882511b613f410e8c6b1b750c6e2e88882862f01ac640431389b20d3c1bf43119b820e52131c4ff09f2253a0efc1df04c50ade15b82b90af60e520c2c583082a16fa04fc27d030900fe27c8813000b2f643614003839218342fc809f0006001401f430f900e20ec4f4886883530ad407d8026804303fc01081a8861313fc409407b80f605020a3c4f103c6069c100400d801a051a181c00d062d0b96006837a85bf003448d42db801a2c7a165c00d137902ae00680aa8587003465142c1801a15ba15dc00d0cbd0ac60068cce855f00345fa42a5801a2fca14ec00d1b5106de00681b6853700346d64295801a203a136c00d0fad09a6006881484cf00345d8425f801a308a12dc00d182d0966006836e84a700342514027801a009a037c00d00dd090e0d9824284a307240e78ab0840b08140f281e30281093e2ad8dbd000109362d78cd2848b00342ac82350466078c6514243891a1a0c6054241925a100a11fc55b0aa2155c2a58d82844f13845fe42218622034210fc55f102d071e01681c68437159c24441499a4e25e2043c0870291017e2ab805e83d316cc0f440d98b7a036210bc4c50549035606a8d5c842308b401b403585fa00d2105c3751b61081e2bc8c7e83fb15e463b41f78af2093a041c03b010507ae2bc862c838315e42d141bf83220ee208bc579022d06e62cd8942833315cc121418d8ace31d20c3c56b161105fe0e7817e830b176432382291a1a12bc1364047801a341c5d940178dea005c37384070ddd005e0208047002e00640858bb50e11042e20586e6808735ac629848e803312e425e833c802f1c3436486e70dea1bac20e8505002e169c02380450032010402c834705e60ae40218c5715962b1c55989d7158a196c32e845306260a6c169868b0d860e6c0c3843917ee30e416186290371010e1a3804302162ca418a8d5b14b1042e1a381531ab6297c18a8b60802f1b9c37a840b08ce1bd40858041002e15e46d187ab0e3210740c2822d0f260d1c17982870e8e027456585c708a6160433541859b461e0c3b981d10fa5005e38286f50216015400b81850e1e1eac3a68575037e06641e78c1d0f2e06343ca419988421d8c2b58583033106fe2b584210b060f243b181998cf2065e1308c96831b0dcc6aa41858dea086436086711b461d644d5877282171144386810b031a1c4c3dd879f05ee06145dc86c10d7e19c43338197008e010c0a98b2d0636) (ReplayFast.packedGroup 6 0x113c22982fb1af9035e077870c819b01940d540c7980a30040bd40bf9246087449a40bd817a231c20888ac817b0e742088330816f22dc45d87e3051221240e8885e81671a6465d40ab849602ac0fb40af8c0e070c11780368153135426d88008147033462d409786da0fe2042c0af193d013e26b84d91101011e0238158807706dc088401b88fa013a005c519125a100c148892d0036145428c800b02620f84634803b1486132414780b28077002c09883e100b2006c1b880b1125a01b416f80bf071e174428a85af0b92028c054400b8522006c2e7800b007624b428a8d33051e316a01dc28b0289002e00d83710b9e002c1b689508017002c2e8829106e2006c2e78097125a0df41478c8b017a02dc01d80ad010a01ca01dc11b030211bc104815b046e073c22f803a81470cd4039c0a300e603b205fc01b01620e1c1c781310522145406f8be3018e315458b8c13028608b412f808117be206c19e40a9817e0cf408280a8819707f424840c781620512059c5150b5e10a434e80ad097a007c521881b018d02c61b68810812f32ec28a833f05fa025a057c42502462a6202acbe11825000e08f80028037006c1b8401d845a1ac200dc5cb0b9e015409883e118d2016423c892d0522044c00d80fb0af216bc1e4828f003a0a2c059849305b6032a02ac055003605740fb405580da24b428c82410522006c005838505d22f9c1f08c8b00aa17440eb8207049607dc17181df055211fc2a98231015e0a3c16d80b302a102be2bc85cd089a0d341728d7c80670474003401d871a119c00e80ea803700cc69a8387071e04c407f80e117be11e41c6808d0162006c49680af001601b401080eb17c6055c6bb848d0b5e0f242e5849101ae0124249415782622f8c2d785c9089a2ecc24840b1806604c45f1892d052e02c2019c5cf125a1464120800b0ba20a44147828b191602cc01981df041211dc0af83a1047a20f4414827f0fe500ce0ab803306c1077e3f783d30fc9075e0fb836f049506b60518073115d05d60db81f682af1254244834911dd000e12b8002824705545684115805e00a453b400b80160dc2065c0cb02b501b60368d02820b0a74248400b8a32002c28a81050b9e186c49682411b7e0252082c5cf00161454082813107c212145214105849e173c00585190b96090449685150b5e0a3c14881ff090a181c52180c7067e0f8434e80ad00d213c400f84ab1ae1031e28a8d09104502fe36a83ba816f1f8c3f283ff0fdd002e2e7800a816303fc69a801b01623352005c5af0a32002c1c7838d016e119c27881d71a62121c17784a90b2e007205bc00b071e1a640988115079224b4046847907c2016463480b70522096205bc5bd016e35dc66a831d01960dec23588c3122223ec10d88ee816f037c148828b05b5007609880e308f602a2005c00b0af613c400e8c690b2e14441f082a7051e01a424e81df0c0e080200ec519001615ec49682ed049e0df42d78593193a075c0d1838505d20f8409785cb08da0a2c2b08d77003a025405f400b8a3224b40058c6918ce0f8415382c900d215e400f8025035a02540ff400b8a3224b4176837d0b260b3c005812f016e186c05e8105018d02de05b8cef0b7a05d2082c2e30871002e16785190b2624b4176837d07c20b4417481050c3602f41718b6b14f62bb45d28ba30246002c18a82b2820b0b3c28c8593125a0bb40828519125a33bc2c985bd02ae05d60ba831d019611ac3f241578522322a082c51905da02da05fc2e3020a29ec05f8438816f02dc1718bad16d629ec5768ba5159a11ac0918157063e2692249c7e90fce1f843ef821b0fd9041659f8b7114ca04145b540c183ee0302242c4bd19190e7e25c84c68237121408d434d8b5e33d40c886a3088a0502171c519073e0d1c1a6886e81ef0ba407b42cf85c60b3a18ecb3f16d62abc18e8b70892304c4615448d955e2dc46bc8b3e855315ec2804259851e02ca07bc38501ee0ae207ac02704b20aa206bc0f501ad03062fd857b035902f605e80c080c301845d282d31745046e08d8ad5023e2b82244c49511d1035e28c895d069a256a05ec0c50179030605e80c90182297a063c51909422d645a980d70182031c52f446b88be11645d6415984ea1582065c159019510a619d82e309250e865488b2086c30d8424442d585c62f02030c2d500c10dee1bd890e849f1524127437b922e0ffc482418188ee057c23e848d02a6055c598415f82be2aa20a8c04902b5053622c8a448067146c01983a1043a0dec4928ac1123903de235867c8197109454f4079819601e42148ce2809312440a68151166100ee0c086150c02188c02480f6807300ec01c4499895212840ea8cf88927145419f833b05f20b32248cb4102aa2bda23ec0c508f9031e06480c6809f013c23e4049847a01244c54485824612121b0c3610922055c58a40d781ae2daa236c5af0516172c6e9404f819211b2003c02f0bc617b418a8d75000e013a06bc0d705aa2d9201cc03d00722a32092c03b02490d8654785cf0921049601c8a8a818f031c5a9411b824a048c08d8afc81870d8452e40bd817a02fc0638a6e817b29740618b4c816f124c05e80b6892b0d3c1a688e6817b030c05e8a4c816f297c05b8aa8892702fc06380b914a111be0ac846e82bf2c040af8b688923054c0aa8abc891b)) (q (ReplayFast.packedGroup 6 0x113c05b806a823b09641e883cf1125033e06788068203201c1e787fa819f20144058bff100102de0a585d51b460a2405b824707fa21e416d8d21110502e60958afc800702e45a78aab16aa2c0c0018b48818b049c08e8b1880d700840d6405d972211745a8404794c6117453e4021808e082c0f882670042075c0be840f063a08046d182670b6201742bc8cfb015604dc25c84bd07ee154415181010c7a01ac24c80ba80bb06fc06280cf09f21b0c36086bf0ce2191c02e830f044e0dfc431420184ca35f20ebc5b1068a0b3c1ac83171afa0fdc1fa84430a96157c2a8840f0b76040426981f7049609040eb41f1808e00841058da30d3213cc67e85470a960fdc26782fb059e080412a821703e1020617182c880bb1fec403805d1001011e010820b008e0a9404041d787d222820dfc86d101609ec41f40c59b72219a040c17d02d606fc143808104e20c7415480ed03f230dc062845b08ba297a0dfc17d02d6114c13883ed081e368c0eb818d04ea079c2b185070b8a1b0433181bf043a20041e58af5100d079e6d185b1176a15dc1ef8c7106ca079c25c810d0b3a316c031806717c6239424d408187da368c5da857707be020463842a5808e05f41f7820b004213cc0be8da302d6114c25b81d717ca144c0f841d782fa05ac14c41698d5e033c21087e0819f35ac35788a8808f0084167820b019e0cfc0b48287067e06341678345008e1ad41f8854b0b76134c0eb842108321f820ebc5630a0e1714360866303ad011e13a833f031a0b3c1a285b1081e0fb4152826909a616e402385810b861b0433180cd03af09040dfc8d7109e1fac44d83cd114d033618b8da307be31c41808be307ae0094066803682d31a64279854b17ca0a9419a40cf80420b3c1058da305d2033c0df816b02d22f8417686b507e20d642a585510b760aa425c834305c20b341b1863d00ce075c20c810e837f0d146d18b570602091c15480a9037e0902180cda30aee351c63842e98d3213cc2a5833502d60a9431d82988497092c3f54271891609c45a642e78b1a163c42342cf85f60d62152c32f08a509c622d8b4e8493102c43e424191fe2bfa105c0210bad019e033857c83e3128405d41e7976a15dc638810d003103160f381f90189079e53c845f14c103162458b4e817710bc5b5845b16dd02e605d80c501722aea05dcb4f01762aaa0ebc19d07962eba0dfc421083223d432588fc8323047c581416184c61712010c02104ce064419f85d5037e0ba4099816708161f7443f887310860f3c0b041bf91ba238445587ef079e22ac099816710a60586084816108be2cba0c8c1910042099c0df833f08a6099c286852b054906462ea8d88804300842ea82b71b16361a09bc037184e157c1b483f68043092401085d5026e0ada09cc4e90af635a406f8394826f0c74205885704fe1fe2010c36d026e0d2466d8d7d06020d4425e82490baa04e42bd8c71072a0b9c1ad806500420da40d4859d034a3372010c0210a5a120a09cc36d19b635f46bb840f05fe351c6388579056e0dec0eb82e912c609041054137849217542d88133037e0fbc0c8850f03e2114c09c8137048a079c013836105d20adc20580ed10ae09c443c42b790d60b3c46e41f186da16c419b835516ae321406f852b1ad106fe1b68be107e214b418082fb06a236941738d47056e15ec6c2834d17c506460c8816b08a506461f785b1066e14342958245037e06440f8437b88160dec4aa828112410dee13e827f1239092603e837a8337160c68785a080fb13b42d884c505fe33fc242807d0336018c02584ad18e20e4c2a38579049203fa1bdc37b06da13b419a845302d635f219ac5b107e205f4262833486f713b41b685b1066e14341a48b571ad2037c1c983950af60dbe40e8d470a5d0d862bd82b518e106fe229850d037d0cfe09d826682832ed42758359097a12e40598d411a85020622980df021a17dc0a08d470102006218fc3f707e60bec229417d867e05f2176c31f05d90d460358480869b06940d4431d863a117422f8b9883c30784013434986da03841f94335833612120bec33502fa2db21a3c5b118490cfe22a845908ae2d9a19ac45d08be2ea2198c56d103d0c7e22a845916b90c765ae845b16b50bb65af845d17390ba602888828497235c41c880511b6092c43342458a4a0912105c1d710fe03b441d820b10d10aa615488de848f235c4338247109d0b9641583fd10650b6e43f82d187fa22da167cbfb11c10b261a3887c8567231c158c84b03a22182154c8a110da0d9c42a42a787f622d214bc001062a0c344e6425984b2268c1fe898284b30fec2038988849710844f48bc5196d091629584d08483141434d42378a1a0d0a118c13105d20e341f1421b80020b4c51f41978b0615ac0cb85ee841b108420a89068417107428284e703b627a448586bb0a721b1a0ffc8c31a4e26020ebc891111a21640e88844831f2a2c1068af883030d442f1415f8fbe2244210888681cb039465e415b82b6231c21688ae82b7105c21088ba82b3230c69388f6820f1fb43f887db03a21f6206cc1071336036447941578aba09120a8ca93158502ce2bb80b28023136c008405f8aa2017a0a4c2f90415048e224818e823715e415841059336036420940ef898613341a140ed900e1fdc0e887f481d7230c0a489ac81c3) (ReplayFast.packedGroup 6 0x351c0328023004a06ac61380fe802317442bb84bf06e615dc2d685530466368c00886610202024200ccd43003102461b5811c802315dc2dd84eb0b220dcc1008451081e0dac1ef83c9031a0a1c68e8161016a06443618673012200444278839032e235a008c0111a4a1fe2048c7eb0fba0c4c3f4402b812200aa0e4c5d5048d02d605a81c90ba21f940ad88c71186368c43b85d5117a230427c80051ad507160e283b51915072606e829f0392175446041c9881e03741b685771186174446385831ad61b0c360898d0ce2371c6d188bc820b150c2db4059816a1f92029c05300b20d8c00b40ed81da202a06cc10501b102de27e80b71ad904a60848128838b03a45f8411981d204620dac3230cba2c9a04fc42104fa06d404f86b30d7e2f1a0dfc1d1104d068623186888327098442a419198ba20941c1880d03a22082073c22f01cd060e17388ad0b0e237a0c0c1e503c105f66238128812b13b404a417384be15fc01340e7834200da031c2c718da1adc19d84bd00c6039a094c5891969011e0238856803f2d5c00f4001800204a206ac00101a90406000810082e300046154091800202420b5c0010489059e000834682af0004248414f800207a20a6c0010499017e000805e827700041614117800207f2079c001189103a600080e881cf000434e40e38002038a068c001076d026600083a6812b00045f2409380021342039c0010ac101c62bc81a50399015e0e48d4c8097310c45b40479086074443f40458b06163c428401f803e009417f8252807f011c572403d81ce045a019c41b07b900562768156801308b418140078562230a000c00700ae014c00a8001012a273c18a86e6800f00fc0a7837d049e001c01e8a05001202340008045139e0c54372887708b2292c36a83af144a086c4f880930065011669e80f3176635640d6403d80e2001e01f814f049e001c502803f193607540008a03061a132c25d804b138a080c3fc40078002001c523830d01a1001e64d81c505de093c0988c7b008a00241be8001009601cc22f814d143a28ac4e686d5007a049c09d800680e70a5c43b404b98f611a423384a1099234f402580991ab201ca0a7c03f06e211946498c9b140a053c523852108062f0c0acc5d50801053e000830d08be07fa025cbb30982156c6918cef18f6012a0a0c865100609fc469413b80020b4c16c8a3c80af016402b84a68273095c4b741118cc2044209bc479093504a61938244818b0b74230402d805a03140c88b54824b0b1c19641218a0e084a03ec06300f904761e1810d072104061d6849081d7160c2c7858b12e103561d883a8805b04a401640cb82760802061c5650b3d02d614880b4817335b432a8010816f195428e40b5851201ea056c50b0b39025e09882d4812316cc065407f83da08cc0c9407d99de025403f8096805300a40e781f9019201f41a785e680eb2d0c5c88a7d15de2e745c980d5197201d203ec0c9039e024202ecacf029e2d0a023c4231511000e001803f8aba15242ad85550a9e0d9425d85bb1b25000e001804700ba00fc05e829f015a0cfc075403f80060174023807d016a063446185d51b4600fa05ac8c3031a349c2ea8da304ce04fc09e8be1053e009c0c189a9134e08cc6b5856712da23c40e0826112c101f646185d51b4603ac14f88c7007f229445e88c110ee00fc457405d835a011c05b805d00060cfc03e82fb0d6a364a02ec0b700060174462826707cd017605b8047000606b46c980b9067e04fc09e8be106da1ad42d38295097a0bc426282fb050e02d468b810100ba030c1b486270b0216fc43b87e5110e158c3ff86c309ce02744ed86aa818706b46c986b505f62f8c1a880c3023a01ae03588c4823b35142eb405d80ba30da080c3931252321419482eb092e22fc45288871096090c2b140cd83c63512061cb5f14ea08845cd405d80ba175a056c8c3135a05646938433134101f61ba89b3122a10c44cf405d80fa1ad2023c003008e02dc02e82670512113a02ec3b9118606342c18d270baa368c20783ed067e114c02e80ad0af233ec116828709a6170c06181c1134d030e06681e6815b037409f833f07da17546d18bb50aee31c41ef810d17c6018c18b8019050e02b202ec18d1186349c2ea8dcb19fa0ccc4b6818712c1011e0d68003008e099c03d4047816e011c19f81ac808f011c05b840f00ba059c227845307de175c001850d050e23143ff84e5026609a427488c5118e22943ff87e5109621dc2b188bd0b4a163408485070b860764231856d0d861b1433d898d06161844183847514ae058c0fa809b0185033e4628d9d0ffd01766c981ad00ba011c0b583ed0b62175c5ab839f09da04e4102836f01be0e4a023c047035902e6028898e816f000c03dc2b31185011e0238c3680d720d414087fe808f011c02ec33f08a6078c1a385d6808f364c0b583ed00f62d5c06f8393072a15ec010cc8919dd000e00182ed00d617546d18021016e02f4023805c816f05f42ea8da3028202f402ec259023a01741538beb07f60e04458405d913622645ff88a0808f372c023805d03f20404067402d824202e2001c02100d604dc2278171089e05cc138844b0632113c0a585d500360ee4144828d016e117c22d8003024a2aac5aa8b3b1606181c0e7811f19a22d1412385f9005a060209bc021068a))) (q (q (ReplayFast.packedGroup 6 0x4e08384d908162184425816d00462b0400988bd115e20d4067801f00ae1a52032c2f311ba230c43485a5083e176c02dc1dd0779012628c835900860b8c147828b0522064400e8107013a10c45658b690cfe30b4024402f8ba2001600288df005e016a030c4071139016e46f85b500560fac3618afe800b368c17180430b6a00ac0028dcb00b6233415d821880b70bcc27d84d917b21b0c10c818d101621b40ed85ab0341001620384fb1142226400282188087223402d88910086223c1718da31a42222202dc0430ba2223a021c40b110d00be461841d111900ae05a88c48053102c441401d914a043c456801d10e5008e17b842b026a11c429f85330a7215042594009985e0022010c87300421fec01184071b96224a010c1690d8619cc27c85bd055a08740108190804722ac205887280430a1c08788ac803b174420588aa8033029c564845f155500460c68011003a225406e80190042096420a84d509f206145ff86c30ce6116c28e4021802200746d18898803b004406e83fb00b5006600885d51136004406e85d5054d00461448021031a00440328da300b6006446188c909aa00741a7887e803b13e41fe8987132a19041844019831a13e400885d1051207ec6d18d6b0d8619cc00c8dcb0152147200cc293031a00442e88289089e07ec2ea8da300ca12842bb85b50b5a0064279828703c616740e18119170e30cc5ca8b37005204e200ccb9f1ad61b0433886c30ce6160c27c826b015205ec0648019100207d40fc8b8114fe00740d740198ce61a144c6856718c231646e2822708e600bc16c8019025608ec14181c70ca2339c39785e280230a24032818d01d6174401084f90022230c48485bf0d8619cc4618d2512d626546188287127900460c6802109f201940758da30022008c2df86c30d0a00a44df896f1ada0a1c4a54029831a03ac27c85bf0d8619cc6928969132230c41438938804702f401140118042063400880bd050e00a2008c021031a00442bb804305563192014c06f03190086032818d0baa233c427802118620a1c4a3402180ca063407585d50052233c14385d5031a13fc42785bf0d861a14627894d07fa24ea008c065031a03ac2ea8da3094215dc2d683c9038a00441d6828704c6008446b88cf109e00a42df86c30d821a14338802b00c2264c1fe89c080c3159c1cc8c8f166d00ae6278946805302f410689b68043063401080bd00b5008e48c89b4804316b42bb81c500220eb40418553050e0ec41ec8065031a03ac2ea8da3094200841188699176a12fc05484b9097a0104684806106722fe40638b9f022a2e545b88bad14fe021459b811f005205fa010c577097e008410380228043368c2ea84f317b60a4c0108352804717546d180650942063414981af186e2e7c0ce8067100100462d6857707b20dac6d18073046a008c10f80110056304c15c81bc80570dac01540238b5a15dc1b581170756008c6d1810d06d606f205ec415085a1f92032cda300ca2ed42d6857706d6166c03982350466022c2ea84b9062202f4034817102ba04341438c62817b12ac64c82870375019603285770d3206341738da30baa174405a80bd00b602fc61a8cc8817f1b0c4c683fd05ca21e431c87f880cf02d43fc880712822012032c22d1b4615dc2e88699000600dc03682930355008613a8c1317ae0104010806500ce0302037cd390d8626342c1846309aa159c5918d21091e11cc0ca8c11017e0d3c1828945177a24ba031c5110b5e166c22382c700de1adc18b806281c304fc070411b83ca0bf404940d7985e0de408d80d701c104961b38ce480df0b1c037412385ba2e92083c1df010f048c3ea84f3010e1fc42ea87eb0fda041c6d181e318661f9a091c0870fe217543f587ed09b6160c08382870322087406340878ba2077a00bc017010d015e00b8056803f005c00f4003802e000a01dc017007503d600b80f4823b005c0d44015802e0052004c0170011046e00b83408217005c1654101802e189a07fc017027503de00b82c081df005c08d40e9802e0aba071c0170539038600b829a81af005c13640bb802e097a059c01704b5009e00b8026814f117422d8aa8814b167408b40a38022038200bc0a501461c2438285d10e1a175400b8da30dfa0d1469086f8814b028c38485d10512035a051c10b0de9024627282390321021e5e5813f027a0bec21d85b10a1a13a4049814f010e07b41628173014608da037ccaf05de307c0e9859b0a26183c0598321025e01bc048833b014a029c0dc409181660c840978caf02de166c289860f05de307c0e9806f06ae00346568d0901de15ec17c82fd038a01cc0748091004e08cc09140b3995e0dac0b7836b06ee152c6578c1f0b36144c307816501660ce415084bd04be06242438159194102ce657852d062d02462bc81b700e5015e2bc81e50302038c0ba4053881621ea01ac4350a0a02740da4025813a142464a80570429008e3308157078100660e7851e802308042e8845100460eac1ec80110aee16ec27580b3003100462bb80230402174422885ad01320eb400885770b7613ac02980251b460e342bb85ad015603da012c3db06d615dc2d68397029205c40db80350531008e2bb85bb09d6368c34c82010ba211441b58c651906043433083c3024a008c6d184a1017602d2011c31707ae) (ReplayFast.packedGroup 6 0xa440838023016a01ac28c828f0322001c05b803b003a018c029403b873604241e7841b001600f427a40238126146403280bf0522041c05a806b0046025c14781910a2e087405e8047000e023c005803d02120f3c58940238a32019405f85150b5e02ec05a806b0046069c19584f103460ad408d811d0075008e05f8083009e01d4003834f00461a5c28e84fd005d008e04985890176013c05a802300d502ee05d808d01120d9c04940bb818e049405d8870818f031c42b40b5816a09f406940c7881a216a05dc40b000d02d628c808d017602d4148828f020e024c0c883671b6e077404486491b3204cc059836d12a60192062c0b1009a230a061c53d11bd01460628051175502de26b8d6d016e1a14356845b01850306003802900f1028e124808080af015c0034009845a0022002c005014501960028064817f001415b40bd800a050205dc00501b5013e002804e817300140d640b5800a09ca059c005164902c600288dc8157001445c4097800a2022049c00510a5023e00288aa811b00144354089800a227a043c00511a50216002888e810700144404081800a236203cc00511c101d600288ca80af052c02b402b800a00ac15b8073881601ca038c0051b69017659a8113181a08fc5b6805d12a201e403a4069800a1002033c6c102a605f2030c0051b25015e20f815e809b102c43f40478362307a01bc01310fd00861c4864d1a5d007e2bc8c7c802308b408840058baa015c030800510fa00440c88583003e1fe410e84db018d007e002887d09e6001403085bd00ae01cc0f18da3186621e2008c28700c2011c002cda300ce00442ea80610b7a001444582f300c20a24143804d003e021a008c0610b7a01c40108067002208b41b68dcb053e2ed45e180a5097202ac01b800301fa0af404b813680cf001c030805701022504034402180ae001c03880670042020c03080570baa0044065829f020e10ec45383cf032e213a041c021010301842de81c88043015c03080071282015c030800700e201a402b806700c20044065829f020e10ec01083cf032e2132038c06100ae175406e8071080e250444c4071880e226a034c86303a22132030c5d100d201842778bb480c306342e8886d00ae018403380711b96202a038c8cd045209ec0c9819880d3063415440618ba2175446d8da30ba2001c0c6886d0636001426c8057119a101c45083fd1176372c14f82010876202c099818303b6008c3248d9910a9015e2e888df00ae230c4038dcb113a101c43f405780c2175446b80570ba221fc5e1800480c322a403085d511ae230c35786bf0c8e1b0433186c30ce6214427c80570ba2041c019889d010a21fc09982ad0766087412e886880c3015c2ea88d71186174443f8005066e018202bc87f05a2230a026c081000d012643a80131169010e02480a7048d00362918527012500062e98001001a000a000c5d3045a010c13c8001001a16cc14382890d7a1494296852b02d600dc3038999064a0efc19380f71a59010e02185d504ee133c0d68bcb1b3d010e11683c50baa06b2000c52d001a08b42d98207006e04b407e80f906a232bc021818b02d6000419283be808714ac296852500d216cc05d80ff012a023c21b83bf009a10ec67583730801003611681f7051208b42bc85b3026202240068c19011a08c407d80990086035465980b104f201542ea81ad00ae01c46a580828163133c0f781ed01e9022611681310af216cc04484cf03de07b40588c1901f60e3407a4089845a09e406f82890b6600dc0b5819f011202cc0a140b181aa33ca054c131000501260248246814f004c44140a39a2a2022050c36b029902160518d7681070214083407b83c6351414583530bad00fe57284231502055401f4073808e220a037c4e10661019e03d882b00ce20cc202806e80d7019c035882900e601be008883c80d701bc41f81bf1075019e003806b107a019c037883f000e02845e18831083220ec1e78bff01050286039883d016a20ec039883d105a1754037883f04321b0c339883906be020e6d1883680f701bc078883e80e701ac003406f800e174441e806b881620aa033c5d510710196440801311b1016e2af80d680b3159c586405781660382028c2d702450126009804680870ed4079402f851e0642003c051000e00ac05880dc805700ac03d4007800e230400988768057212c46185890056001c46084d7005e1ffc021822d050e0a2c0a38191118e22f427e81c11805010e00388c101ba212c05a88350086231c43b8013016206b2021c0071182061c461402f84ba212c461802b000e230405c88bf005e0a2c0218876805f00ac00388c11186087427e81f3016a01ac05040079ae6230c02c85bd000e20d401787b7196e3084443815b086622fc0b288a4805f1b0433889ab1095001e0038861050e064402480dd005616f4017404980b216f44258c29045a03740a5802b117e01240f588af117a051c1b686450ffe16746618017110d001e135800680a322bc024ccd90055010e2da8051081a225c017c84b0b1e230c0038565050e022c0c88c290d8219c46398002804719c432c85791b8e157c1ae4013805e146400985d6803f00d40c840138b9e16bc017804305e613ec17184d90a320d6402485990522041c147828b03220194009802b10d6107c2ed85ab00b5)) (q (ReplayFast.packedGroup 5 0x64414885cf001a024c0998c41010e018c01e401d8b7a01c200dc02b001d0066004800a802b0514006c0b91aee0182004c1e3001200342078289020e01ec30d801500320074072801a803b0034145828903c601c408380b700ad006e01f806a802b0a2c038800d081e321c0f1827905120a2c00a80d88033040c5f1807d00810036145800d03c601c405b80b8801b0a2c03881e3001201ac1458289050e06440598607016a186c0838007001a006400d8aa3154e2a8411e8a851a6a063c12b83c70125006e0c8800900d607cc0bb801b04c21bfc06188df0e06223436180450c5e0074489802503660d2c4688065011a0bc404a401b8126211436d86d710a2215403b804517ee1b0c360862f0ce2006c090801d896a117c01a401b80ba0f542cf4019801201ac003828b0512041c0f18287032202cc30380b50c36003413581f3156e2a945588abf04a205e411186330bd20a140048077041e0134205819b1105003604e8845112222341308bf700ce00c2004cc91005204f40048551027e0a2408381e305160a1c11685790b6607cc103821101ce03bc3308607004e00ac040801d000202d4051800d0c36072c01c801b00aa034404c8191000e0144016801904e2179c04e86e880570a2c038402985120a2c6488207008201c405d400f801e00ec007806b0056041c011802f000e027c014402f807602fa007c0b9001e002c5e1803c801f002c05c8007004601ac0158107013e003c017843b014d00be0358023017209f426b8571001608a45f7813304dd003e0358023001e00ba015c2910055013e000828701560294057805b034a01fa00ec01d009d0006000804e801b003402740498a320122031c51900c5025604a804e802f005c02740bb819a013a05bc167009d02d66a2804e802b005402740b39776013a056cd8f009d02ae33a804e814703fc02740918a1a013a046c50b009d0206276804e80ef15942b8883a80cb10d41d1405d824e24aa029c27f0121013e0518006808f023c0848092807f0544104823d007d010e09882de803b045c05681008017007400580bf000e002c0394021800a001a005c0070016024c1e3800b8076008c115800b09ae0a3c0c880c50aca004c082400b851e0a44083810900460e6c01d800b03220084003841b007a110402e83cf016100f628c8064807700ec2e98080804302ac059842700420bd4041403b800e174c1244023800e01dc04640138076004c42185190086008c42b827f0ff202ec05a806b01720db4003835905c600f4222810b07e212f460a403d816a01ac083801f003a002c01e8109079e2cba01dc02b00760f94011403b8b12) (q (ReplayFast.packedGroup 4 0x1e40078107000e10840588cb70d82198c00080890066024a000c0b90736002c007836d063e04cc00180b10172003400383cf0736002c03c800f020e108465b86c50c221b043318c4705f602442c180050126011c09483a502c601ac15f809b00020cf2007c00b00060a2405f400b801a00ea004c00d0076000c00480be800b003401780038172001c00680150032004c007800b0b7a0014140806b009e081c10882bd000602a423c892d00da017c02180ad014900660078018802b003c0098015000e0b9c00d81070842139400585bd001a007403582870322013c2838d6300de232200ec0130036041c0038421002a13942b88631078d006e007828900150056007800b00120082007c5eb002a0a2400a80130b7a008c025800f01da0a34029400f887e003c0068081182a042a00ac007078e041c00a80230012006c0358287032210246c3808b0026102c05c802110f62f0c661886e8037004c08384210cf21afc2ec8bc91a29005600985bd04d601ca009c00d00760302006c0710516002c00d8579003a028400f800d088e038c35a8014801b006c038828b001615e400e80a1044a008c003800d09ae00dc2b2801307fe09bc0248133087a03a200fc29100e10076038829100e20a2c005801b003e01a2006c02b0016008c00e8079051e) (ReplayFast.packedGroup 2 0x414380048003001c005800300f202c42c1800f020e000404284350a0a16fc361865d0322176c0414001800602c405c8005001e041c00580790012025c0068007084232dc36186c1131a1a143388001011e005c21d816500ea021c27085670716016431c82bf08e60f2403583bf032a0042000c0030016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17806 : (runProg 6 (evenMask 217) (s17806,get4 s17806 0) p17806).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z743 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z750 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1587 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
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
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2848 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3991 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4127 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4171 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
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
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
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
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6089 := (m.poolC false [6, 46] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  intro h14 h46 h52 h64 h78 h91 h95 h96 h102 h112 h124 h128
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u31 := (R u95 Z1553 95)
  have u32 := (R u96 Z1606 96)
  have u94 := (R u128 (R u96 (R u95 Z1636 95) 96) 128)
  have u92 := (R u128 (R u96 (R u95 Z1639 95) 96) 128)
  have u88 := (R u128 (R u96 (R u95 Z1641 95) 96) 128)
  have u80 := (R u128 (R u96 (R u95 Z1642 95) 96) 128)
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s17806 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4762 u14 14) u78 78),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R (R Z1124 u88 88) u94 94),(R Z6318 u80 80),(R (R Z1124 u88 88) u94 94),(R (R Z1124 u88 88) u94 94)⟩,(R u46 Z2353 46),Z3413⟩,⟨⟨(R u65 Z212 65),(R (R (R Z4847 u14 14) u78 78) u102 102),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1518,Z6884,Z1518,Z1518⟩,Z2607,Z3786⟩,⟨⟨(R Z488 u78 78),Z5028,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R u117 Z1917 117),(R Z7196 u80 80),(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u53 Z2818 53),(R (R (R Z4038 u14 14) u78 78) u124 124)⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R (R Z5665 u102 102) u112 112),(R (R Z784 u14 14) u32 32),(R (R Z784 u14 14) u32 32)⟩,⟨(R u46 Z2147 46),(R Z7564 u52 52),(R u46 Z2147 46),(R u46 Z2147 46)⟩,Z2999,(R Z4410 u124 124)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z4781 u14 14) u78 78) u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1207 u32 32),(R (R Z6454 u88 88) u94 94),(R Z1207 u32 32),(R Z1207 u32 32)⟩,Z2411,Z3493⟩,⟨⟨Z303,(R (R Z4867 u14 14) u78 78),Z303,Z303⟩,⟨(R u65 Z1692 65),(R Z6933 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2713 u124 124),Z3837⟩,⟨⟨(R u4 Z555 4),(R Z5103 u102 102),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1998,(R Z7251 u94 94),Z1998,Z1998⟩,(R Z2883 u64 64),(R Z4130 u91 91)⟩,⟨⟨Z895,(R Z5754 u112 112),Z895,Z895⟩,⟨Z2207,(R Z7801 u52 52),Z2207,Z2207⟩,(R (R Z3074 u52 52) u64 64),Z4532⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R (R (R Z4799 u14 14) u78 78) u91 91),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1305,Z6654,Z1305,Z1305⟩,Z2441,Z3579⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4885 u14 14) u78 78) u112 112),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1782,(R Z6989 u92 92),Z1782,Z1782⟩,(R u117 Z2742 117),Z3883⟩,⟨⟨(R Z646 u78 78),Z5266,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨Z2028,Z7385,Z2028,Z2028⟩,(R u57 Z2927 57),Z4238⟩,⟨⟨(R Z968 u91 91),(R Z5839 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,Z2238,(R (R Z3233 u31 31) u64 64),(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R (R (R Z4819 u14 14) u78 78) u112 112),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1398,(R Z6788 u80 80),Z1398,Z1398⟩,Z2507,Z3696⟩,⟨⟨(R u65 Z421 65),(R (R Z4903 u14 14) u78 78),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u68 Z1851 68),(R (R Z7071 u80 80) u92 92),(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2760 53),(R (R Z3996 u14 14) u78 78)⟩,⟨⟨(R Z728 u31 31),(R Z5375 u112 112),(R Z728 u31 31),(R Z728 u31 31)⟩,⟨(R Z2081 u112 112),(R Z7462 u80 80),(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R u121 Z2945 121),(R (R Z4322 u91 91) u102 102)⟩,⟨⟨(R u117 Z1056 117),Z6118,(R u117 Z1056 117),(R u117 Z1056 117)⟩,(R (R Z2293 u112 112) u124 124),Z3352,(R (R Z4742 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4766 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z1128 u88 88) u94 94),(R Z6362 u94 94),(R (R Z1128 u88 88) u94 94),(R (R Z1128 u88 88) u94 94)⟩,(R u46 Z2360 46),Z3420⟩,⟨⟨(R u65 Z219 65),(R (R Z4853 u14 14) u78 78),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u96 (R u95 Z1582 95) 96),Z6898,(R u96 (R u95 Z1582 95) 96),(R u96 (R u95 Z1582 95) 96)⟩,(R Z2634 u52 52),Z3801⟩,⟨⟨Z512,(R Z5033 u124 124),Z512,Z512⟩,⟨Z1931,(R Z7205 u94 94),Z1931,Z1931⟩,(R u53 Z2822 53),(R (R Z4044 u14 14) u78 78)⟩,⟨⟨(R u65 Z840 65),(R (R Z5684 u102 102) u124 124),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z2171,(R (R (R Z7633 u88 88) u92 92) u94 94),Z2171,Z2171⟩,(R u57 Z3003 57),(R (R Z4486 u102 102) u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R (R Z4785 u14 14) u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1242 57),(R Z6502 u92 92),(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2415,Z3506⟩,⟨⟨Z323,(R (R (R Z4873 u14 14) u78 78) u124 124),Z323,Z323⟩,⟨Z1706,(R Z6940 u80 80),Z1706,Z1706⟩,(R Z2717 u124 124),Z3860⟩,⟨⟨(R u4 Z564 4),Z5148,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨Z2008,Z7266,Z2008,Z2008⟩,Z2897,Z4150⟩,⟨⟨Z911,(R Z5770 u112 112),Z911,Z911⟩,⟨Z2217,Z7834,Z2217,Z2217⟩,(R u57 (R u53 Z3122 53) 57),Z4546⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z4805 u14 14) u78 78) u91 91),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1334,(R Z6682 u52 52),Z1334,Z1334⟩,Z2445,Z3593⟩,⟨⟨(R u4 Z353 4),(R (R (R Z4891 u14 14) u78 78) u124 124),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1813,Z7022,Z1813,Z1813⟩,(R u117 Z2747 117),(R (R Z3976 u14 14) u78 78)⟩,⟨⟨(R Z650 u78 78),Z5290,(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z2033,(R Z7418 u80 80),Z2033,Z2033⟩,(R u121 Z2932 121),(R Z4254 u91 91)⟩,⟨⟨(R u4 Z976 4),(R Z5982 u88 88),(R u4 Z976 4),(R u4 Z976 4)⟩,Z2242,(R u128 Z3243 128),(R Z4682 u124 124)⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R (R Z4823 u14 14) u78 78) u124 124),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z1420 u32 32),Z6800,(R Z1420 u32 32),(R Z1420 u32 32)⟩,(R u121 (R u117 Z2544 117) 121),Z3737⟩,⟨⟨(R u65 Z428 65),(R (R Z4995 u102 102) u112 112),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u68 Z1859 68),Z7090,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2780 117),(R (R Z4005 u14 14) u78 78)⟩,⟨⟨(R u95 Z745 95),(R (R Z5448 u91 91) u102 102),(R u95 Z745 95),(R u95 Z745 95)⟩,⟨(R u57 Z2095 57),(R Z7476 u80 80),(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u57 Z2949 57),(R (R Z4342 u91 91) u112 112)⟩,⟨⟨(R u117 Z1064 117),(R Z6196 u94 94),(R u117 Z1064 117),(R u117 Z1064 117)⟩,(R u46 Z2302 46),Z3359,(R (R Z4746 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z4772 u14 14) u78 78) u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1151 u31 31),(R Z6394 u52 52),(R Z1151 u31 31),(R Z1151 u31 31)⟩,Z2402,Z3465⟩,⟨⟨(R Z254 u14 14),(R (R Z4858 u14 14) u78 78),(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u96 (R u95 Z1589 95) 96),(R Z6906 u92 92),(R u96 (R u95 Z1589 95) 96),(R u96 (R u95 Z1589 95) 96)⟩,Z2647,Z3823⟩,⟨⟨(R Z540 u91 91),(R Z5037 u112 112),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨(R u46 Z1939 46),(R (R Z7228 u88 88) u94 94),(R u46 Z1939 46),(R u46 Z1939 46)⟩,(R u117 Z2843 117),Z4092⟩,⟨⟨(R u65 Z854 65),(R Z5693 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z2183 u110 110),(R Z7679 u88 88),(R Z2183 u110 110),(R Z2183 u110 110)⟩,(R u57 Z3013 57),(R Z4506 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R Z4790 u14 14) u78 78),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1271 121),(R (R Z6562 u52 52) u94 94),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2419,Z3543⟩,⟨⟨Z330,(R (R Z4877 u14 14) u78 78),Z330,Z330⟩,⟨Z1729,(R Z6960 u92 92),Z1729,Z1729⟩,(R u53 Z2729 53),Z3868⟩,⟨⟨(R u68 Z587 68),Z5207,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z2012,Z7280,Z2012,Z2012⟩,(R u57 Z2914 57),Z4174⟩,⟨⟨Z917,Z5795,Z917,Z917⟩,Z2223,(R u121 (R u117 Z3148 117) 121),Z4592⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R (R Z4810 u14 14) u78 78) u91 91) u124 124),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨(R Z1338 u92 92),Z6725,(R Z1338 u92 92),(R Z1338 u92 92)⟩,(R Z2451 u112 112),Z3601⟩,⟨⟨Z387,(R (R (R Z4895 u14 14) u78 78) u124 124),Z387,Z387⟩,⟨Z1818,(R Z7034 u52 52),Z1818,Z1818⟩,(R u117 Z2752 117),(R (R Z3986 u14 14) u78 78)⟩,⟨⟨Z709,Z5305,Z709,Z709⟩,⟨Z2047,(R (R Z7431 u80 80) u88 88),Z2047,Z2047⟩,(R u121 Z2937 121),(R Z4286 u112 112)⟩,⟨⟨(R u68 Z999 68),(R Z6054 u88 88),(R u68 Z999 68),(R u68 Z999 68)⟩,Z2254,(R u128 (R u96 Z3294 96) 128),(R Z4722 u124 124)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4839 u14 14) u78 78) u102 102),Z175,Z175⟩,⟨(R Z1471 u31 31),(R Z6826 u88 88),(R Z1471 u31 31),(R Z1471 u31 31)⟩,(R Z2581 u52 52),Z3756⟩,⟨⟨(R Z461 u14 14),Z5010,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1871,(R Z7173 u80 80),Z1871,Z1871⟩,(R u117 Z2786 117),(R (R Z4020 u14 14) u78 78)⟩,⟨⟨(R u95 Z750 95),(R (R Z5500 u91 91) u124 124),(R u95 Z750 95),(R u95 Z750 95)⟩,⟨(R u121 Z2119 121),(R (R Z7486 u52 52) u80 80),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u57 Z2953 57),(R Z4362 u91 91)⟩,⟨⟨Z1070,(R Z6226 u52 52),Z1070,Z1070⟩,(R Z2342 u110 110),Z3378,(R (R Z4750 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4776 u14 14) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1174,Z6418,Z1174,Z1174⟩,Z2407,Z3472⟩,⟨⟨(R (R Z280 u78 78) u102 102),(R (R Z4862 u14 14) u78 78),(R (R Z280 u78 78) u102 102),(R (R Z280 u78 78) u102 102)⟩,⟨(R u95 (R Z1605 u91 91) 95),(R Z6915 u52 52),(R u95 (R Z1605 u91 91) 95),(R u95 (R Z1605 u91 91) 95)⟩,Z2661,Z3829⟩,⟨⟨(R Z545 u91 91),Z5049,(R Z545 u91 91),(R Z545 u91 91)⟩,⟨Z1977,(R Z7243 u92 92),Z1977,Z1977⟩,Z2859,Z4116⟩,⟨⟨Z885,Z5724,Z885,Z885⟩,⟨(R Z2188 u110 110),(R Z7754 u94 94),(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R u121 Z3037 121),Z4522⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4795 u14 14) u78 78),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1288,Z6618,Z1288,Z1288⟩,Z2427,Z3550⟩,⟨⟨(R u4 Z339 4),(R (R Z4881 u14 14) u78 78),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1761 u102 102),(R Z6976 u88 88),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u117 Z2737 117),Z3877⟩,⟨⟨Z640,(R Z5252 u102 102),Z640,Z640⟩,⟨Z2024,(R (R Z7295 u80 80) u88 88),Z2024,Z2024⟩,(R u57 Z2920 57),(R Z4206 u102 102)⟩,⟨⟨Z943,(R Z5821 u112 112),Z943,Z943⟩,Z2232,(R u128 Z3195 128),(R Z4622 u112 112)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R Z4815 u14 14) u78 78),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨(R Z1363 u31 31),Z6758,(R Z1363 u31 31),(R Z1363 u31 31)⟩,(R u46 Z2458 46),Z3651⟩,⟨⟨(R u1 Z396 1),(R (R Z4899 u14 14) u78 78),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u4 Z1831 4),(R Z7043 u94 94),(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2756 53),(R (R (R Z3990 u14 14) u78 78) u91 91)⟩,⟨⟨Z716,Z5339,Z716,Z716⟩,⟨(R (R Z2077 u102 102) u112 112),(R (R (R Z7442 u52 52) u80 80) u92 92),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,(R u121 Z2941 121),Z4308⟩,⟨⟨(R u53 Z1027 53),Z6078,(R u53 Z1027 53),(R u53 Z1027 53)⟩,Z2270,Z3331,(R (R (R Z4736 u14 14) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R (R Z4843 u14 14) u78 78) u102 102),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R Z1498 u94 94),Z6869,(R Z1498 u94 94),(R Z1498 u94 94)⟩,Z2599,Z3776⟩,⟨⟨Z469,Z5021,Z469,Z469⟩,⟨(R u117 Z1909 117),(R Z7189 u80 80),(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R u53 Z2808 53),(R (R Z4028 u14 14) u78 78)⟩,⟨⟨Z767,(R Z5544 u112 112),Z767,Z767⟩,⟨(R u121 Z2126 121),(R (R Z7512 u92 92) u94 94),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z2979 121),Z4390⟩,⟨⟨Z1090,(R Z6294 u80 80),Z1090,Z1090⟩,Z2347,Z3385,(R (R (R Z4756 u14 14) u78 78) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4763 u14 14) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1125 u88 88),(R Z6326 u80 80),(R Z1125 u88 88),(R Z1125 u88 88)⟩,(R u46 Z2354 46),Z3415⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4848 u14 14) u78 78) u102 102),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R Z1522 u32 32),Z6885,(R Z1522 u32 32),(R Z1522 u32 32)⟩,Z2608,Z3787⟩,⟨⟨(R Z491 u78 78),(R Z5029 u112 112),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨(R Z1919 u102 102),(R Z7197 u80 80),(R Z1919 u102 102),(R Z1919 u102 102)⟩,(R u53 Z2819 53),(R (R (R Z4039 u14 14) u78 78) u124 124)⟩,⟨⟨Z811,(R (R Z5669 u102 102) u124 124),Z811,Z811⟩,⟨(R u46 Z2154 46),(R (R Z7576 u52 52) u88 88),(R u46 Z2154 46),(R u46 Z2154 46)⟩,(R u57 Z3000 57),Z4416⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4782 u14 14) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1208 u32 32),(R Z6462 u88 88),(R Z1208 u32 32),(R Z1208 u32 32)⟩,Z2412,Z3495⟩,⟨⟨Z304,(R (R Z4868 u14 14) u78 78),Z304,Z304⟩,⟨(R u65 Z1694 65),(R (R Z6934 u80 80) u88 88),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R Z2714 u124 124),Z3854⟩,⟨⟨(R u4 Z557 4),(R Z5130 u102 102),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z2001,(R Z7252 u94 94),Z2001,Z2001⟩,(R u128 Z2890 128),Z4134⟩,⟨⟨Z897,(R Z5765 u124 124),Z897,Z897⟩,⟨Z2212,(R Z7806 u52 52),Z2212,Z2212⟩,(R Z3075 u64 64),Z4538⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R (R (R (R Z4801 u14 14) u78 78) u91 91) u102 102),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1310,Z6661,Z1310,Z1310⟩,Z2442,Z3583⟩,⟨⟨(R u4 Z347 4),(R (R (R (R Z4886 u14 14) u78 78) u112 112) u124 124),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1789,(R Z6998 u94 94),Z1789,Z1789⟩,(R u117 Z2743 117),Z3884⟩,⟨⟨(R Z647 u78 78),Z5283,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z2029,Z7389,Z2029,Z2029⟩,(R u57 Z2928 57),(R Z4242 u124 124)⟩,⟨⟨(R Z969 u91 91),Z5923,(R Z969 u91 91),(R Z969 u91 91)⟩,Z2239,(R (R Z3234 u31 31) u64 64),(R Z4658 u112 112)⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4820 u14 14) u78 78),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1403,(R Z6790 u80 80),Z1403,Z1403⟩,(R u57 (R u53 Z2512 53) 57),Z3719⟩,⟨⟨(R u65 Z422 65),(R Z4957 u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u68 Z1853 68),(R Z7076 u80 80),(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2761 53),(R (R (R Z4002 u14 14) u78 78) u102 102)⟩,⟨⟨(R Z731 u31 31),(R Z5399 u112 112),(R Z731 u31 31),(R Z731 u31 31)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z7471 u80 80),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,Z2946,(R Z4328 u91 91)⟩,⟨⟨(R u117 Z1058 117),(R Z6130 u94 94),(R u117 Z1058 117),(R u117 Z1058 117)⟩,(R (R Z2294 u112 112) u124 124),Z3353,(R (R Z4743 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4767 u14 14) u78 78),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1129,Z6370,Z1129,Z1129⟩,(R u46 Z2362 46),Z3422⟩,⟨⟨Z225,(R (R Z4855 u14 14) u78 78),Z225,Z225⟩,⟨(R u96 (R u95 Z1583 95) 96),(R Z6902 u80 80),(R u96 (R u95 Z1583 95) 96),(R u96 (R u95 Z1583 95) 96)⟩,(R Z2635 u52 52),Z3803⟩,⟨⟨Z514,Z5034,Z514,Z514⟩,⟨(R u46 Z1933 46),Z7212,(R u46 Z1933 46),(R u46 Z1933 46)⟩,(R u117 Z2833 117),(R (R Z4046 u14 14) u78 78)⟩,⟨⟨(R u65 Z843 65),(R Z5685 u102 102),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z2176,(R (R (R Z7641 u52 52) u88 88) u92 92),Z2176,Z2176⟩,(R u57 Z3010 57),(R Z4490 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R (R (R Z4787 u14 14) u78 78) u102 102),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 Z1248 57),(R Z6510 u92 92),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2416,Z3531⟩,⟨⟨Z327,(R (R Z4874 u14 14) u78 78),Z327,Z327⟩,⟨Z1712,(R Z6941 u80 80),Z1712,Z1712⟩,(R Z2718 u124 124),Z3861⟩,⟨⟨(R u4 Z566 4),(R Z5154 u124 124),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z2009,Z7269,Z2009,Z2009⟩,(R u128 Z2899 128),(R Z4162 u112 112)⟩,⟨⟨Z913,(R Z5772 u112 112),Z913,Z913⟩,⟨Z2220,(R Z7835 u52 52),Z2220,Z2220⟩,(R u57 (R u53 Z3123 53) 57),Z4548⟩⟩,⟨⟨⟨(R u4 Z156 4),(R (R (R (R Z4806 u14 14) u78 78) u91 91) u112 112),(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R (R Z1335 u92 92) u94 94),(R Z6702 u52 52),(R (R Z1335 u92 92) u94 94),(R (R Z1335 u92 92) u94 94)⟩,(R Z2448 u112 112),Z3594⟩,⟨⟨(R u68 Z361 68),(R (R Z4892 u14 14) u78 78),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1814,Z7024,Z1814,Z1814⟩,(R u117 Z2748 117),(R (R Z3978 u14 14) u78 78)⟩,⟨⟨Z705,(R Z5292 u112 112),Z705,Z705⟩,⟨Z2035,(R (R (R Z7423 u80 80) u88 88) u92 92),Z2035,Z2035⟩,(R u121 Z2933 121),(R Z4266 u102 102)⟩,⟨⟨(R u4 Z978 4),Z5998,(R u4 Z978 4),(R u4 Z978 4)⟩,Z2243,(R u128 (R u95 Z3244 95) 128),Z4686⟩⟩,⟨⟨⟨(R u68 Z172 68),(R (R Z4824 u14 14) u78 78),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1447,Z6803,Z1447,Z1447⟩,(R u121 (R u117 Z2550 117) 121),Z3738⟩,⟨⟨(R u65 Z430 65),Z5003,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u68 Z1860 68),Z7146,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2781 117),(R (R Z4008 u14 14) u78 78)⟩,⟨⟨(R u95 Z747 95),(R (R (R Z5451 u91 91) u102 102) u124 124),(R u95 Z747 95),(R u95 Z747 95)⟩,⟨(R u121 Z2112 121),(R (R Z7477 u52 52) u80 80),(R u121 Z2112 121),(R u121 Z2112 121)⟩,(R u57 Z2950 57),(R (R Z4344 u91 91) u112 112)⟩,⟨⟨(R u117 Z1065 117),Z6202,(R u117 Z1065 117),(R u117 Z1065 117)⟩,Z2321,Z3373,(R (R Z4747 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4773 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1153 u31 31),(R Z6402 u88 88),(R Z1153 u31 31),(R Z1153 u31 31)⟩,Z2403,Z3469⟩,⟨⟨(R Z275 u78 78),(R (R Z4859 u14 14) u78 78),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨(R u95 Z1593 95),(R Z6907 u94 94),(R u95 Z1593 95),(R u95 Z1593 95)⟩,Z2649,Z3826⟩,⟨⟨Z541,(R Z5040 u112 112),Z541,Z541⟩,⟨(R u46 Z1941 46),(R Z7233 u88 88),(R u46 Z1941 46),(R u46 Z1941 46)⟩,(R u117 Z2844 117),(R Z4096 u112 112)⟩,⟨⟨Z859,(R Z5694 u102 102),Z859,Z859⟩,⟨(R Z2184 u110 110),(R Z7724 u92 92),(R Z2184 u110 110),(R Z2184 u110 110)⟩,(R u57 Z3014 57),(R Z4508 u102 102)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4791 u14 14) u78 78),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u121 Z1279 121),Z6602,(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2420,Z3546⟩,⟨⟨Z332,(R (R Z4878 u14 14) u78 78),Z332,Z332⟩,⟨Z1734,Z6965,Z1734,Z1734⟩,(R u53 Z2732 53),Z3873⟩,⟨⟨Z599,(R Z5247 u102 102),Z599,Z599⟩,⟨Z2016,(R Z7281 u52 52),Z2016,Z2016⟩,(R u57 Z2916 57),(R Z4178 u124 124)⟩,⟨⟨Z935,(R Z5801 u112 112),Z935,Z935⟩,Z2224,(R u121 (R u117 Z3149 117) 121),(R Z4596 u112 112)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z4811 u14 14) u78 78) u91 91),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R Z1339 u94 94),Z6742,(R Z1339 u94 94),(R Z1339 u94 94)⟩,(R Z2452 u112 112),Z3613⟩,⟨⟨(R u1 Z389 1),(R (R Z4896 u14 14) u78 78),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u4 Z1822 4),Z7037,(R u4 Z1822 4),(R u4 Z1822 4)⟩,Z2753,(R (R Z3987 u14 14) u78 78)⟩,⟨⟨Z710,Z5308,Z710,Z710⟩,⟨Z2052,(R (R (R Z7432 u52 52) u80 80) u88 88),Z2052,Z2052⟩,(R u121 Z2938 121),Z4290⟩,⟨⟨(R u68 Z1006 68),(R Z6062 u94 94),(R u68 Z1006 68),(R u68 Z1006 68)⟩,Z2256,(R u128 (R u96 Z3299 96) 128),(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R (R Z4840 u14 14) u78 78) u102 102),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1473 u31 31),(R (R Z6827 u52 52) u88 88),(R Z1473 u31 31),(R Z1473 u31 31)⟩,(R Z2582 u52 52),Z3757⟩,⟨⟨(R Z462 u14 14),Z5011,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u53 Z1874 53),(R Z7176 u88 88),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2788 117),(R (R (R Z4022 u14 14) u78 78) u112 112)⟩,⟨⟨(R u95 Z751 95),(R Z5521 u102 102),(R u95 Z751 95),(R u95 Z751 95)⟩,⟨(R u121 Z2121 121),(R (R Z7501 u88 88) u92 92),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u57 Z2955 57),(R Z4364 u91 91)⟩,⟨⟨Z1076,(R Z6254 u94 94),Z1076,Z1076⟩,(R Z2344 u110 110),Z3380,(R (R Z4752 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R (R Z4777 u14 14) u78 78) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1178 u88 88),Z6422,(R Z1178 u88 88),(R Z1178 u88 88)⟩,Z2408,Z3475⟩,⟨⟨Z281,(R (R Z4864 u14 14) u78 78),Z281,Z281⟩,⟨(R u1 Z1663 1),(R Z6917 u80 80),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2662,Z3830⟩,⟨⟨(R u4 Z548 4),(R Z5055 u124 124),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1984,(R Z7245 u92 92),Z1984,Z1984⟩,Z2875,Z4122⟩,⟨⟨Z887,(R Z5725 u112 112),Z887,Z887⟩,⟨Z2189,(R Z7756 u94 94),Z2189,Z2189⟩,(R u121 Z3039 121),Z4524⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R (R Z4796 u14 14) u78 78) u124 124),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1299,(R Z6622 u52 52),Z1299,Z1299⟩,Z2438,Z3566⟩,⟨⟨(R u4 Z340 4),(R (R Z4882 u14 14) u78 78),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1763 u102 102),(R Z6977 u88 88),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u117 Z2738 117),Z3880⟩,⟨⟨Z641,(R Z5254 u102 102),Z641,Z641⟩,⟨Z2025,(R Z7302 u80 80),Z2025,Z2025⟩,(R u57 Z2921 57),Z4214⟩,⟨⟨(R Z964 u91 91),(R Z5822 u112 112),(R Z964 u91 91),(R Z964 u91 91)⟩,Z2233,(R (R Z3209 u94 94) u110 110),(R Z4624 u112 112)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R Z4816 u14 14) u78 78),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R Z1364 u31 31),Z6761,(R Z1364 u31 31),(R Z1364 u31 31)⟩,(R u46 Z2465 46),Z3682⟩,⟨⟨(R u1 Z398 1),(R (R Z4900 u14 14) u78 78),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u4 Z1833 4),Z7047,(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2757 53),(R (R (R Z3991 u14 14) u78 78) u91 91)⟩,⟨⟨Z718,(R Z5352 u102 102),Z718,Z718⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z7447 u80 80) u94 94),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,(R u121 Z2942 121),Z4309⟩,⟨⟨(R u53 Z1032 53),Z6089,(R u53 Z1032 53),(R u53 Z1032 53)⟩,Z2272,Z3337,(R (R Z4737 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R (R Z4844 u14 14) u78 78) u102 102),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1505,(R Z6872 u52 52),Z1505,Z1505⟩,Z2601,Z3778⟩,⟨⟨Z476,(R Z5022 u112 112),Z476,Z476⟩,⟨(R u117 Z1911 117),(R (R Z7190 u80 80) u88 88),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R u53 Z2809 53),(R (R Z4034 u14 14) u78 78)⟩,⟨⟨(R (R Z779 u14 14) u32 32),(R Z5571 u112 112),(R (R Z779 u14 14) u32 32),(R (R Z779 u14 14) u32 32)⟩,⟨(R u121 Z2128 121),(R Z7517 u92 92),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u121 Z2980 121),(R Z4394 u112 112)⟩,⟨⟨Z1093,(R Z6298 u80 80),Z1093,Z1093⟩,(R u46 Z2349 46),Z3386,(R (R Z4759 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4764 u14 14) u78 78),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R (R Z1126 u88 88) u94 94),(R (R Z6342 u52 52) u80 80),(R (R Z1126 u88 88) u94 94),(R (R Z1126 u88 88) u94 94)⟩,(R u46 Z2356 46),Z3417⟩,⟨⟨(R u65 Z214 65),(R (R Z4851 u14 14) u78 78),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z6886 u80 80),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,Z2610,Z3789⟩,⟨⟨(R Z492 u78 78),Z5030,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨Z1925,(R Z7199 u80 80),Z1925,Z1925⟩,(R u53 Z2820 53),(R (R (R Z4040 u14 14) u78 78) u124 124)⟩,⟨⟨(R u1 Z814 1),(R Z5670 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2164,(R (R Z7586 u52 52) u92 92),Z2164,Z2164⟩,(R u57 Z3001 57),(R Z4470 u102 102)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4783 u14 14) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1235,(R (R Z6486 u52 52) u88 88),Z1235,Z1235⟩,Z2413,Z3501⟩,⟨⟨Z316,(R (R (R Z4869 u14 14) u78 78) u112 112),Z316,Z316⟩,⟨(R u65 Z1698 65),(R (R Z6935 u80 80) u92 92),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2715,Z3858⟩,⟨⟨(R u4 Z560 4),(R Z5136 u102 102),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z2004,(R Z7254 u94 94),Z2004,Z2004⟩,(R u128 Z2893 128),(R Z4142 u102 102)⟩,⟨⟨Z899,Z5766,Z899,Z899⟩,⟨Z2214,(R Z7821 u52 52),Z2214,Z2214⟩,(R u57 (R u53 Z3110 53) 57),Z4540⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R (R Z4802 u14 14) u78 78) u91 91),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1312,Z6662,Z1312,Z1312⟩,Z2443,Z3589⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4887 u14 14) u78 78) u112 112),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1802,Z7010,Z1802,Z1802⟩,(R u117 Z2744 117),Z3885⟩,⟨⟨(R Z648 u78 78),(R Z5285 u112 112),(R Z648 u78 78),(R Z648 u78 78)⟩,⟨Z2030,(R Z7406 u80 80),Z2030,Z2030⟩,(R u57 Z2929 57),Z4246⟩,⟨⟨Z970,(R Z5970 u80 80),Z970,Z970⟩,Z2240,(R (R Z3235 u31 31) u64 64),(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4821 u14 14) u78 78),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1404,(R (R Z6791 u52 52) u80 80),Z1404,Z1404⟩,(R u57 (R u53 Z2518 53) 57),Z3727⟩,⟨⟨(R u65 Z424 65),Z4970,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u68 Z1854 68),(R Z7079 u80 80),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2762 53),(R (R (R Z4003 u14 14) u78 78) u102 102)⟩,⟨⟨Z742,Z5407,Z742,Z742⟩,⟨Z2083,(R (R Z7472 u52 52) u80 80),Z2083,Z2083⟩,(R u57 Z2947 57),(R Z4330 u91 91)⟩,⟨⟨(R u117 Z1059 117),Z6138,(R u117 Z1059 117),(R u117 Z1059 117)⟩,Z2295,Z3355,(R (R (R Z4744 u14 14) u78 78) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4769 u14 14) u78 78) u91 91),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1135,Z6374,Z1135,Z1135⟩,(R u46 Z2365 46),Z3425⟩,⟨⟨(R Z249 u14 14),(R (R (R Z4856 u14 14) u78 78) u124 124),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u96 (R u95 Z1587 95) 96),Z6904,(R u96 (R u95 Z1587 95) 96),(R u96 (R u95 Z1587 95) 96)⟩,Z2639,Z3806⟩,⟨⟨Z515,Z5035,Z515,Z515⟩,⟨(R u46 Z1935 46),(R Z7217 u94 94),(R u46 Z1935 46),(R u46 Z1935 46)⟩,(R u117 Z2835 117),(R (R Z4048 u14 14) u78 78)⟩,⟨⟨(R u65 Z849 65),(R (R Z5691 u102 102) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z2177,(R (R (R Z7650 u52 52) u88 88) u94 94),Z2177,Z2177⟩,(R u57 Z3011 57),(R Z4498 u102 102)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R (R Z4788 u14 14) u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u121 Z1268 121),(R Z6514 u92 92),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2417,Z3536⟩,⟨⟨Z328,(R (R Z4875 u14 14) u78 78),Z328,Z328⟩,⟨Z1723,(R Z6943 u80 80),Z1723,Z1723⟩,(R u53 Z2721 53),Z3862⟩,⟨⟨(R u68 Z574 68),(R Z5162 u124 124),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z2010,Z7275,Z2010,Z2010⟩,(R u128 Z2902 128),Z4166⟩,⟨⟨Z914,(R Z5773 u112 112),Z914,Z914⟩,⟨Z2221,(R Z7840 u52 52),Z2221,Z2221⟩,(R u121 (R u117 Z3136 117) 121),(R Z4564 u112 112)⟩⟩,⟨⟨⟨(R u4 Z157 4),(R (R (R Z4807 u14 14) u78 78) u91 91),(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R (R Z1336 u92 92) u94 94),(R Z6716 u80 80),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,(R Z2449 u112 112),Z3596⟩,⟨⟨(R u68 Z367 68),(R (R Z4893 u14 14) u78 78),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1815,(R Z7025 u52 52),Z1815,Z1815⟩,(R u117 Z2749 117),(R (R Z3982 u14 14) u78 78)⟩,⟨⟨Z706,(R Z5294 u112 112),Z706,Z706⟩,⟨Z2038,(R (R Z7428 u80 80) u88 88),Z2038,Z2038⟩,(R u121 Z2934 121),Z4272⟩,⟨⟨(R u4 Z984 4),Z6006,(R u4 Z984 4),(R u4 Z984 4)⟩,Z2245,(R u128 Z3245 128),Z4694⟩⟩,⟨⟨⟨(R u68 Z173 68),(R (R Z4825 u14 14) u78 78),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R Z1469 u31 31),(R (R Z6818 u88 88) u92 92),(R Z1469 u31 31),(R Z1469 u31 31)⟩,(R u121 (R u117 Z2551 117) 121),Z3741⟩,⟨⟨(R u65 Z431 65),Z5004,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u68 Z1862 68),(R Z7161 u52 52),(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2783 117),(R (R Z4010 u14 14) u78 78)⟩,⟨⟨(R u95 Z748 95),(R (R Z5466 u91 91) u112 112),(R u95 Z748 95),(R u95 Z748 95)⟩,⟨(R u121 Z2115 121),(R Z7480 u80 80),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u57 Z2951 57),(R Z4346 u91 91)⟩,⟨⟨(R u117 Z1067 117),Z6222,(R u117 Z1067 117),(R u117 Z1067 117)⟩,Z2334,Z3375,(R (R (R Z4748 u14 14) u78 78) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4774 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z1155 u31 31),(R Z6406 u92 92),(R Z1155 u31 31),(R Z1155 u31 31)⟩,Z2404,Z3470⟩,⟨⟨(R (R Z276 u78 78) u102 102),(R (R Z4860 u14 14) u78 78),(R (R Z276 u78 78) u102 102),(R (R Z276 u78 78) u102 102)⟩,⟨(R u95 Z1595 95),Z6911,(R u95 Z1595 95),(R u95 Z1595 95)⟩,Z2658,Z3827⟩,⟨⟨(R Z543 u91 91),(R Z5041 u112 112),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R u46 Z1942 46),(R Z7235 u88 88),(R u46 Z1942 46),(R u46 Z1942 46)⟩,(R u117 Z2846 117),Z4106⟩,⟨⟨Z864,(R (R Z5699 u102 102) u124 124),Z864,Z864⟩,⟨(R Z2185 u110 110),(R (R Z7730 u52 52) u92 92),(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R u57 Z3015 57),Z4516⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4792 u14 14) u78 78) u112 112),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u121 Z1280 121),Z6606,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2421,Z3547⟩,⟨⟨Z333,(R (R Z4879 u14 14) u78 78),Z333,Z333⟩,⟨Z1746,Z6968,Z1746,Z1746⟩,(R u53 Z2735 53),Z3874⟩,⟨⟨Z615,(R Z5250 u102 102),Z615,Z615⟩,⟨Z2018,Z7284,Z2018,Z2018⟩,(R u57 Z2917 57),(R Z4194 u91 91)⟩,⟨⟨Z938,(R Z5817 u112 112),Z938,Z938⟩,Z2225,Z3158,Z4606⟩⟩,⟨⟨⟨(R u68 Z161 68),(R (R (R Z4812 u14 14) u78 78) u91 91),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z6752 u88 88),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,(R u46 Z2455 46),Z3620⟩,⟨⟨(R u1 Z392 1),(R (R Z4897 u14 14) u78 78),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u4 Z1825 4),(R Z7038 u80 80),(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u53 Z2754 53),(R (R Z3988 u14 14) u78 78)⟩,⟨⟨Z712,(R Z5328 u102 102),Z712,Z712⟩,⟨Z2062,(R (R Z7439 u80 80) u92 92),Z2062,Z2062⟩,(R u121 Z2939 121),Z4298⟩,⟨⟨(R u68 Z1012 68),Z6070,(R u68 Z1012 68),(R u68 Z1012 68)⟩,Z2259,(R u128 (R u96 Z3305 96) 128),(R (R Z4733 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R (R Z4841 u14 14) u78 78) u102 102),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u95 Z1485 95),(R Z6845 u94 94),(R u95 Z1485 95),(R u95 Z1485 95)⟩,Z2585,Z3763⟩,⟨⟨Z464,Z5012,Z464,Z464⟩,⟨(R u53 Z1879 53),(R Z7178 u94 94),(R u53 Z1879 53),(R u53 Z1879 53)⟩,Z2806,(R (R (R Z4024 u14 14) u78 78) u112 112)⟩,⟨⟨(R Z753 u80 80),(R (R Z5525 u102 102) u112 112),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨(R u121 Z2123 121),(R Z7509 u88 88),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u121 Z2977 121),(R Z4374 u102 102)⟩,⟨⟨Z1087,Z6262,Z1087,Z1087⟩,(R Z2345 u110 110),Z3382,(R (R (R Z4753 u14 14) u78 78) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4778 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1186,Z6426,Z1186,Z1186⟩,Z2409,Z3489⟩,⟨⟨Z301,(R (R (R Z4865 u14 14) u78 78) u124 124),Z301,Z301⟩,⟨(R u1 Z1668 1),(R Z6920 u88 88),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2665,Z3833⟩,⟨⟨(R u4 Z551 4),(R Z5076 u102 102),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1986,(R Z7249 u94 94),Z1986,Z1986⟩,(R (R Z2880 u52 52) u64 64),Z4126⟩,⟨⟨Z888,Z5731,Z888,Z888⟩,⟨Z2196,(R Z7760 u94 94),Z2196,Z2196⟩,(R (R Z3050 u91 91) u124 124),(R Z4526 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4797 u14 14) u78 78),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1300,Z6630,Z1300,Z1300⟩,Z2439,Z3568⟩,⟨⟨(R u4 Z341 4),(R (R (R Z4883 u14 14) u78 78) u112 112),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R Z1764 u102 102),(R Z6979 u88 88),(R Z1764 u102 102),(R Z1764 u102 102)⟩,(R u117 Z2740 117),Z3881⟩,⟨⟨Z644,(R (R Z5255 u102 102) u124 124),Z644,Z644⟩,⟨Z2026,(R Z7304 u80 80),Z2026,Z2026⟩,(R u57 Z2922 57),(R Z4226 u112 112)⟩,⟨⟨Z966,(R Z5836 u124 124),Z966,Z966⟩,Z2236,Z3211,Z4626⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R Z4817 u14 14) u78 78),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z1367 u31 31),(R (R Z6781 u80 80) u88 88),(R Z1367 u31 31),(R Z1367 u31 31)⟩,(R u46 Z2467 46),Z3684⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4901 u14 14) u78 78) u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u4 Z1836 4),Z7050,(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2758 53),(R (R (R Z3992 u14 14) u78 78) u91 91)⟩,⟨⟨Z720,(R (R Z5356 u102 102) u112 112),Z720,Z720⟩,⟨(R Z2079 u102 102),(R (R Z7448 u80 80) u94 94),(R Z2079 u102 102),(R Z2079 u102 102)⟩,(R u121 Z2943 121),Z4311⟩,⟨⟨(R u53 Z1038 53),(R Z6094 u52 52),(R u53 Z1038 53),(R u53 Z1038 53)⟩,(R (R Z2289 u112 112) u124 124),Z3339,(R (R (R Z4739 u14 14) u78 78) u102 102)⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R (R Z4845 u14 14) u78 78) u102 102),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1507,Z6875,Z1507,Z1507⟩,Z2602,Z3780⟩,⟨⟨Z482,(R Z5026 u124 124),Z482,Z482⟩,⟨(R u117 Z1913 117),(R (R Z7191 u80 80) u92 92),(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u53 Z2810 53),(R (R Z4036 u14 14) u78 78)⟩,⟨⟨(R Z780 u14 14),Z5576,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z2136,(R Z7526 u94 94),Z2136,Z2136⟩,(R u121 Z2981 121),Z4398⟩,⟨⟨Z1101,(R (R Z6302 u80 80) u88 88),Z1101,Z1101⟩,(R u46 Z2350 46),Z3390,(R (R Z4760 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1127 u94 94),Z6350,(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R u46 Z2359 46),Z3418⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4852 u14 14) u78 78) u112 112),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u96 (R u95 Z1581 95) 96),Z6895,(R u96 (R u95 Z1581 95) 96),(R u96 (R u95 Z1581 95) 96)⟩,Z2611,Z3792⟩,⟨⟨Z493,Z5032,Z493,Z493⟩,⟨(R u46 Z1929 46),(R (R Z7200 u52 52) u80 80),(R u46 Z1929 46),(R u46 Z1929 46)⟩,(R u53 Z2821 53),(R (R Z4042 u14 14) u78 78)⟩,⟨⟨(R u1 Z823 1),(R (R Z5677 u102 102) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2166,(R Z7630 u52 52),Z2166,Z2166⟩,(R u57 Z3002 57),(R Z4474 u102 102)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z4784 u14 14) u78 78) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u57 Z1239 57),(R (R Z6494 u92 92) u94 94),(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2414,Z3503⟩,⟨⟨Z317,(R (R Z4872 u14 14) u78 78),Z317,Z317⟩,⟨(R u65 Z1700 65),(R (R Z6936 u80 80) u94 94),(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R Z2716 u124 124),Z3859⟩,⟨⟨(R u4 Z563 4),(R Z5141 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z2005,(R (R Z7255 u52 52) u94 94),Z2005,Z2005⟩,(R u128 Z2896 128),(R Z4143 u102 102)⟩,⟨⟨Z908,(R Z5768 u112 112),Z908,Z908⟩,⟨Z2216,(R Z7825 u52 52),Z2216,Z2216⟩,(R u57 (R u53 Z3116 53) 57),(R Z4544 u124 124)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R (R Z4804 u14 14) u78 78) u91 91),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1322,(R Z6666 u52 52),Z1322,Z1322⟩,Z2444,Z3591⟩,⟨⟨(R u4 Z352 4),(R (R (R Z4888 u14 14) u78 78) u112 112),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1808,Z7016,Z1808,Z1808⟩,(R u117 Z2745 117),Z3886⟩,⟨⟨(R Z649 u78 78),Z5288,(R Z649 u78 78),(R Z649 u78 78)⟩,⟨Z2032,(R (R Z7412 u80 80) u92 92),Z2032,Z2032⟩,(R u121 Z2930 121),Z4248⟩,⟨⟨(R u4 Z973 4),Z5978,(R u4 Z973 4),(R u4 Z973 4)⟩,Z2241,(R Z3237 u31 31),Z4678⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4822 u14 14) u78 78),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨(R Z1415 u32 32),(R Z6795 u92 92),(R Z1415 u32 32),(R Z1415 u32 32)⟩,(R u121 (R u117 Z2538 117) 121),Z3735⟩,⟨⟨(R u65 Z427 65),(R Z4991 u102 102),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u68 Z1857 68),(R (R Z7080 u52 52) u80 80),(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u53 Z2763 53),(R (R (R Z4004 u14 14) u78 78) u102 102)⟩,⟨⟨(R u95 Z743 95),Z5417,(R u95 Z743 95),(R u95 Z743 95)⟩,⟨(R u57 Z2086 57),(R Z7474 u80 80),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z2948 57),(R Z4338 u91 91)⟩,⟨⟨(R u117 Z1062 117),(R Z6194 u94 94),(R u117 Z1062 117),(R u117 Z1062 117)⟩,(R u46 Z2299 46),Z3357,(R (R Z4745 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4770 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1136,Z6378,Z1136,Z1136⟩,Z2401,Z3427⟩,⟨⟨(R Z250 u14 14),(R (R Z4857 u14 14) u78 78),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u96 (R u95 Z1588 95) 96),(R Z6905 u88 88),(R u96 (R u95 Z1588 95) 96),(R u96 (R u95 Z1588 95) 96)⟩,Z2645,Z3809⟩,⟨⟨Z517,(R Z5036 u112 112),Z517,Z517⟩,⟨Z1937,Z7224,Z1937,Z1937⟩,(R u117 Z2836 117),Z4080⟩,⟨⟨(R u65 Z851 65),(R (R Z5692 u102 102) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z2178,(R Z7673 u88 88),Z2178,Z2178⟩,(R u57 Z3012 57),(R (R Z4502 u102 102) u124 124)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R Z4789 u14 14) u78 78),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1270 121),(R (R Z6526 u52 52) u92 92),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2418,Z3540⟩,⟨⟨Z329,(R (R (R Z4876 u14 14) u78 78) u112 112),Z329,Z329⟩,⟨Z1726,(R (R Z6944 u52 52) u80 80),Z1726,Z1726⟩,(R u53 Z2725 53),Z3866⟩,⟨⟨(R u68 Z581 68),(R Z5165 u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z2011,Z7278,Z2011,Z2011⟩,(R Z2908 u88 88),Z4171⟩,⟨⟨Z915,(R Z5789 u112 112),Z915,Z915⟩,⟨Z2222,(R Z7846 u52 52),Z2222,Z2222⟩,(R u121 (R u117 Z3142 117) 121),(R Z4578 u124 124)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z4809 u14 14) u78 78) u91 91),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z6719 u88 88),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,(R Z2450 u112 112),Z3599⟩,⟨⟨(R u68 Z373 68),(R (R Z4894 u14 14) u78 78),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1816,Z7028,Z1816,Z1816⟩,(R u117 Z2751 117),(R (R Z3984 u14 14) u78 78)⟩,⟨⟨Z707,Z5303,Z707,Z707⟩,⟨Z2044,(R (R Z7429 u80 80) u88 88),Z2044,Z2044⟩,(R u121 Z2936 121),Z4274⟩,⟨⟨(R u4 Z987 4),(R Z6022 u52 52),(R u4 Z987 4),(R u4 Z987 4)⟩,Z2248,(R u128 (R u95 Z3247 95) 128),Z4714⟩⟩,⟨⟨⟨(R u68 Z174 68),(R (R (R Z4838 u14 14) u78 78) u102 102),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R Z1470 u31 31),(R Z6823 u88 88),(R Z1470 u31 31),(R Z1470 u31 31)⟩,Z2560,Z3754⟩,⟨⟨Z440,(R Z5005 u112 112),Z440,Z440⟩,⟨(R u68 Z1864 68),Z7164,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2784 117),(R (R Z4012 u14 14) u78 78)⟩,⟨⟨Z749,(R (R Z5488 u91 91) u112 112),Z749,Z749⟩,⟨(R u121 Z2117 121),(R (R Z7481 u52 52) u80 80),(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u57 Z2952 57),(R Z4354 u91 91)⟩,⟨⟨(R u117 Z1069 117),Z6224,(R u117 Z1069 117),(R u117 Z1069 117)⟩,Z2336,Z3376,(R (R Z4749 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4775 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1167,(R Z6410 u94 94),Z1167,Z1167⟩,Z2405,Z3471⟩,⟨⟨(R (R Z279 u78 78) u102 102),(R (R (R Z4861 u14 14) u78 78) u112 112),(R (R Z279 u78 78) u102 102),(R (R Z279 u78 78) u102 102)⟩,⟨(R u95 Z1599 95),Z6914,(R u95 Z1599 95),(R u95 Z1599 95)⟩,Z2660,Z3828⟩,⟨⟨(R Z544 u91 91),Z5045,(R Z544 u91 91),(R Z544 u91 91)⟩,⟨(R u46 Z1944 46),(R (R Z7238 u92 92) u94 94),(R u46 Z1944 46),(R u46 Z1944 46)⟩,(R u117 Z2848 117),Z4114⟩,⟨⟨Z882,(R Z5718 u112 112),Z882,Z882⟩,⟨(R Z2187 u110 110),(R (R Z7746 u52 52) u94 94),(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R u121 Z3036 121),Z4520⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z4793 u14 14) u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R Z1282 u91 91),Z6610,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2425,Z3548⟩,⟨⟨(R u4 Z335 4),(R (R (R Z4880 u14 14) u78 78) u124 124),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R Z1760 u102 102),(R (R Z6971 u88 88) u92 92),(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u53 Z2736 53),Z3875⟩,⟨⟨Z638,(R (R Z5251 u102 102) u112 112),Z638,Z638⟩,⟨Z2022,(R Z7290 u52 52),Z2022,Z2022⟩,(R u57 Z2918 57),Z4198⟩,⟨⟨Z940,(R Z5819 u112 112),Z940,Z940⟩,Z2226,(R Z3180 u64 64),Z4616⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4814 u14 14) u78 78) u102 102),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1349,(R Z6754 u94 94),Z1349,Z1349⟩,(R u46 Z2456 46),Z3641⟩,⟨⟨(R u1 Z395 1),(R (R (R Z4898 u14 14) u78 78) u124 124),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u4 Z1827 4),(R Z7042 u92 92),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u53 Z2755 53),(R (R (R Z3989 u14 14) u78 78) u91 91)⟩,⟨⟨Z714,Z5336,Z714,Z714⟩,⟨Z2066,(R (R Z7441 u80 80) u92 92),Z2066,Z2066⟩,(R u121 Z2940 121),Z4306⟩,⟨⟨Z1023,Z6077,Z1023,Z1023⟩,Z2264,(R u128 (R (R Z3311 u112 112) u124 124) 128),(R (R Z4734 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u1 Z186 1),(R (R (R (R Z4842 u14 14) u78 78) u102 102) u112 112),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u95 Z1487 95),(R Z6861 u52 52),(R u95 Z1487 95),(R u95 Z1487 95)⟩,Z2598,Z3775⟩,⟨⟨(R Z466 u14 14),(R Z5014 u112 112),(R Z466 u14 14),(R Z466 u14 14)⟩,⟨(R u53 Z1885 53),Z7182,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u53 Z2807 53),(R (R Z4026 u14 14) u78 78)⟩,⟨⟨Z765,(R Z5535 u112 112),Z765,Z765⟩,⟨(R u121 Z2125 121),(R (R Z7510 u52 52) u88 88),(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u121 Z2978 121),Z4382⟩,⟨⟨Z1088,(R Z6286 u52 52),Z1088,Z1088⟩,(R Z2346 u110 110),Z3384,(R (R Z4754 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4780 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1203 u32 32),(R Z6442 u52 52),(R Z1203 u32 32),(R Z1203 u32 32)⟩,Z2410,Z3491⟩,⟨⟨Z302,(R (R Z4866 u14 14) u78 78),Z302,Z302⟩,⟨(R u65 Z1689 65),(R Z6930 u52 52),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2693,Z3835⟩,⟨⟨(R u4 Z554 4),Z5087,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1995,(R Z7250 u94 94),Z1995,Z1995⟩,(R (R Z2881 u52 52) u64 64),Z4127⟩,⟨⟨Z892,(R Z5737 u112 112),Z892,Z892⟩,⟨Z2198,(R (R Z7766 u52 52) u94 94),Z2198,Z2198⟩,(R (R Z3073 u52 52) u64 64),(R Z4528 u112 112)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R (R Z4798 u14 14) u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1302,(R Z6646 u52 52),Z1302,Z1302⟩,Z2440,Z3575⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4884 u14 14) u78 78) u112 112),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1765,(R (R Z6982 u92 92) u94 94),Z1765,Z1765⟩,(R u117 Z2741 117),Z3882⟩,⟨⟨Z645,(R Z5261 u112 112),Z645,Z645⟩,⟨Z2027,(R (R Z7305 u52 52) u80 80),Z2027,Z2027⟩,(R u57 Z2926 57),Z4230⟩,⟨⟨(R Z967 u91 91),(R Z5838 u112 112),(R Z967 u91 91),(R Z967 u91 91)⟩,Z2237,(R Z3232 u64 64),(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u68 Z166 68),(R (R Z4818 u14 14) u78 78),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1397,(R Z6787 u80 80),Z1397,Z1397⟩,(R u46 Z2469 46),Z3686⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4902 u14 14) u78 78) u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u68 Z1848 68),(R Z7053 u80 80),(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2759 53),(R (R Z3994 u14 14) u78 78)⟩,⟨⟨Z723,(R Z5366 u112 112),Z723,Z723⟩,⟨(R (R Z2080 u102 102) u112 112),(R (R Z7450 u80 80) u94 94),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,(R u121 Z2944 121),(R Z4314 u91 91)⟩,⟨⟨(R u117 Z1053 117),Z6114,(R u117 Z1053 117),(R u117 Z1053 117)⟩,(R (R Z2291 u112 112) u124 124),Z3341,(R (R Z4740 u14 14) u78 78)⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R (R (R Z4846 u14 14) u78 78) u102 102) u124 124),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1509,(R Z6881 u52 52),Z1509,Z1509⟩,Z2605,Z3784⟩,⟨⟨(R Z487 u78 78),Z5027,(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R u117 Z1914 117),(R (R Z7192 u80 80) u94 94),(R u117 Z1914 117),(R u117 Z1914 117)⟩,(R u53 Z2817 53),(R (R (R Z4037 u14 14) u78 78) u124 124)⟩,⟨⟨(R Z783 u32 32),(R Z5585 u124 124),(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z2138,Z7540,Z2138,Z2138⟩,(R u121 Z2982 121),Z4406⟩,⟨⟨(R (R Z1123 u88 88) u94 94),(R (R Z6310 u80 80) u94 94),(R (R Z1123 u88 88) u94 94),(R (R Z1123 u88 88) u94 94)⟩,(R u46 Z2351 46),Z3412,(R (R (R Z4761 u14 14) u78 78) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17806 ok17806)
