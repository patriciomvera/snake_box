import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1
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
private def s38313 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3457325) (lf 846764697050382368) (lf 155653)) (node (lf 56628003266595) (lf 126450682937349) (lf 56628003266595) (lf 56628003266595)) (node (lf 104466222612640) (lf 9372026952319524274228) (lf 104466222612640) (lf 104466222612640)) (node (lf 9003074085041039229092) (lf 81373255860236) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1646745) (lf 3375457) (lf 7010591507102250238000) (lf 1646745)) (node (lf 130304007577765) (lf 1008900880973791262) (lf 130304007577765) (lf 130304007577765)) (node (lf 1679437) (lf 1144039658134208590) (lf 1679437) (lf 1679437)) (node (lf 1958125) (lf 5903651735997144842254) (lf 1958125) (lf 1958125))) (node (node (lf 12013723795) (lf 95666571690014) (lf 972886377337913414) (lf 12013723795)) (node (lf 12550840499) (lf 1117018059967332382) (lf 12550840499) (lf 12550840499)) (node (lf 16443449493) (lf 1022418280415428628) (lf 16443449493) (lf 16443449493)) (node (lf 974965) (lf 127552879132686) (lf 974965) (lf 974965))) (node (node (lf 4093812749) (lf 1026916381478387758) (lf 4093812749) (lf 4093812749)) (node (lf 16711622809) (lf 8855247898978539700270) (lf 16711622809) (lf 16711622809)) (node (lf 1826911) (lf 1044959919931719728) (lf 1826911) (lf 1826911)) (node (lf 1711431637323710524) (lf 7674674279463350894614) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1204359) (lf 3211577) (lf 8191291205416773091360) (lf 1204359)) (node (lf 3288670245) (lf 1080981567373705302) (lf 3288670245) (lf 3288670245)) (node (lf 13758963909) (lf 8486466146488078221370) (lf 13758963909) (lf 13758963909)) (node (lf 9076870068535266394278) (lf 6936714439023520940044) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5167751181) (lf 3506535) (lf 11811913776) (lf 5167751181)) (node (lf 26941189316623) (lf 1144009971319816222) (lf 26941189316623) (lf 26941189316623)) (node (lf 1062963875027697860) (lf 9371972933313251541088) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 893029) (lf 7305649321597894688782) (lf 893029) (lf 893029))) (node (node (lf 10256777031044749778950) (lf 123154228576286) (lf 14496268376) (lf 10256777031044749778950)) (node (lf 103915996995749) (lf 7527082324569524437036) (lf 103915996995749) (lf 103915996995749)) (node (lf 103367511432038939215151126) (lf 1022439171270885398) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2007157) (lf 6936696429023057936404) (lf 2007157) (lf 2007157))) (node (node (lf 17044242358287) (lf 963869285364187188) (lf 17044242358287) (lf 17044242358287)) (node (lf 855787295844155546) (lf 8486421103894734667822) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 17114587351) (lf 1044959920737026108) (lf 17114587351) (lf 17114587351)) (node (lf 3187075) (lf 118757322850326) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1220741) (lf 3260741) (lf 7010591500505180471332) (lf 1220741)) (node (lf 8560118009301034123428) (lf 1035953265466703877) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1035945575462789254) (lf 9372026955618059157562) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 66528037642281) (lf 8191237151226128269324) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 783705509597364358) (lf 3424627) (lf 936852082760745020) (lf 783705509597364358)) (node (lf 131404458746023) (lf 1035930175722176542) (lf 131404458746023) (lf 131404458746023)) (node (lf 1712209) (lf 1022398488668962828) (lf 1712209) (lf 1712209)) (node (lf 7584211023) (lf 7674674275065304383502) (lf 7584211023) (lf 7584211023))) (node (node (lf 10805780631) (lf 139646903238686) (lf 10805780631) (lf 10805780631)) (node (lf 16577454265) (lf 8265060173910305767468) (lf 16577454265) (lf 16577454265)) (node (lf 1777753) (lf 1022424878290599968) (lf 1777753) (lf 1777753)) (node (lf 8523800679) (lf 103364025614356) (lf 8523800679) (lf 8523800679))) (node (node (lf 6509830161) (lf 1026922978548154426) (lf 6509830161) (lf 6509830161)) (node (lf 103916399665325) (lf 9150611976940543574062) (lf 103916399665325) (lf 103916399665325)) (node (lf 12986944728738332016672) (lf 999913473130086480) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3195149) (lf 846761398515499034) (lf 3195149) (lf 3195149)))) (node (node (node (lf 598033) (lf 3490127) (lf 8191147093527231856678) (lf 598033)) (node (lf 1417261) (lf 1144040758250029158) (lf 1417261) (lf 1417261)) (node (lf 15638012103) (lf 9371954907919625748556) (lf 15638012103) (lf 15638012103)) (node (lf 136905372803241) (lf 6493920524759159963662) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 10805715087) (lf 3359103) (lf 122058542137406) (lf 10805715087)) (node (lf 11879702697) (lf 131948912164894) (lf 11879702697) (lf 11879702697)) (node (lf 132505178579145) (lf 1044959917515800588) (lf 132505178579145) (lf 132505178579145)) (node (lf 62129454063665) (lf 7305793436785970806798) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2214813717) (lf 1080958477495304236) (lf 2214813717) (lf 2214813717)) (node (lf 1515577) (lf 9371954890327439704108) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 1022439172210409508) (lf 15101272217) (lf 15101272217)) (node (lf 13872496543863466164312) (lf 7010456384819777716246) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 55528894341157) (lf 1026932874287022156) (lf 55528894341157) (lf 55528894341157)) (node (lf 12819325103) (lf 1008905279020580916) (lf 12819325103) (lf 12819325103)) (node (lf 1876195) (lf 5903597691702104670220) (lf 1876195) (lf 1876195)) (node (lf 3293463) (lf 6493992592248802672672) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 548871) (lf 3440943) (lf 8191210140623480274976) (lf 548871)) (node (lf 11745435815) (lf 131950455947342) (lf 11745435815) (lf 11745435815)) (node (lf 1597507) (lf 8265060181606887161914) (lf 1597507) (lf 1597507)) (node (lf 1892455) (lf 82472767504396) (lf 1892455) (lf 1892455))) (node (node (lf 1812062219) (lf 3490145) (lf 7010609521500759752752) (lf 1812062219)) (node (lf 130303739076749) (lf 1116987273641295902) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132727140421) (lf 8855446079352376918102) (lf 51132727140421) (lf 51132727140421)) (node (lf 1958115) (lf 84671925010446) (lf 1958115) (lf 1958115))) (node (node (lf 10182836929063844724740) (lf 102263507337246) (lf 13288308806) (lf 10182836929063844724740)) (node (lf 1466531) (lf 1144040757645852702) (lf 1466531) (lf 1466531)) (node (lf 16376332436) (lf 1022431474555158548) (lf 16376332436) (lf 16376332436)) (node (lf 974947) (lf 7969669061156398088212) (lf 974947) (lf 974947))) (node (node (lf 10478164998020239933452) (lf 1080959577006932014) (lf 10478164998020239933452) (lf 10478164998020239933452)) (node (lf 11584834534455804051482) (lf 837765193437495342) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 69825498701903) (lf 1022431476971077688) (lf 69825498701903) (lf 69825498701903)) (node (lf 1720444884563640382) (lf 8191201127926667378710) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1335435) (lf 3359035) (lf 118757993938976) (lf 1335435)) (node (lf 7046832169) (lf 1144031962157006934) (lf 7046832169) (lf 7046832169)) (node (lf 1630279) (lf 8486511182484352008250) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 90169349013516) (lf 1908841) (lf 1908841))) (node (node (lf 112711552868493) (lf 3457387) (lf 103366441533496) (lf 112711552868493)) (node (lf 91277957943850287122169894) (lf 963869282075574302) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1062962225558880396) (lf 9372026976508780085344) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 892973) (lf 747675609643401230) (lf 892973) (lf 892973))) (node (node (lf 1253401) (lf 125353251864606) (lf 127558247841886) (lf 1253401)) (node (lf 101716973625493) (lf 8855247897879028072492) (lf 101716973625493) (lf 101716973625493)) (node (lf 135804653084887) (lf 1022420479841370138) (lf 135804653084887) (lf 135804653084887)) (node (lf 958517) (lf 7969714097152671875092) (lf 958517) (lf 958517))) (node (node (lf 52228882915343) (lf 1035926877187244037) (lf 52228882915343) (lf 52228882915343)) (node (lf 33539064504365) (lf 1008901980485697582) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332690051153) (lf 1022425980218163268) (lf 53332690051153) (lf 53332690051153)) (node (lf 3416479) (lf 122055857782806) (lf 3416479) (lf 3416479)))) (node (node (node (lf 122887) (lf 3211591) (lf 103365099356196) (lf 122887)) (node (lf 3959808043) (lf 1080989263955099748) (lf 3959808043) (lf 3959808043)) (node (lf 5436416071) (lf 1026932871938031692) (lf 5436416071) (lf 5436416071)) (node (lf 128108608659657) (lf 108861046964236) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 1187857) (lf 3424633) (lf 122058407919676) (lf 1187857)) (node (lf 8781442908838841073806) (lf 112155421147166) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 53331750412361) (lf 1022407284762116108) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449927727) (lf 846754801445732366) (lf 7449927727) (lf 7449927727))) (node (node (lf 12416393365) (lf 783720902222528556) (lf 12416393365) (lf 12416393365)) (node (lf 12819259543) (lf 9150503889449974857772) (lf 12819259543) (lf 12819259543)) (node (lf 12691792317210438467608) (lf 124805307924512) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 16712130791) (lf 8191210134026410508308) (lf 16712130791) (lf 16712130791))) (node (node (lf 123156108083344) (lf 1116994971095728186) (lf 123156108083344) (lf 123156108083344)) (node (lf 34638576082975) (lf 9372062977818008420398) (lf 34638576082975) (lf 34638576082975)) (node (lf 123710025113761) (lf 124809066020952) (lf 123710025113761) (lf 123710025113761)) (node (lf 3260687) (lf 891797394789285914) (lf 3260687) (lf 3260687)))) (node (node (node (lf 1187975) (lf 3260753) (lf 101166210285606) (lf 1187975)) (node (lf 33538393350157) (lf 1117024658043895920) (lf 33538393350157) (lf 33538393350157)) (node (lf 14564335817) (lf 9371972922318135263308) (lf 14564335817) (lf 14564335817)) (node (lf 9150634525732254580904) (lf 8191020979543525720078) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11879456909) (lf 3473791) (lf 108864805060676) (lf 11879456909)) (node (lf 132503030849681) (lf 1026938369496236062) (lf 132503030849681) (lf 132503030849681)) (node (lf 132506252353737) (lf 1022420479036063758) (lf 132506252353737) (lf 132506252353737)) (node (lf 132507192074449) (lf 891790797719519246) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1812111373) (lf 810743599364210734) (lf 1812111373) (lf 1812111373)) (node (lf 1405189058262794264) (lf 9371972904725949218860) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 136904298930329) (lf 1022420480646676518) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238745) (lf 84672461881366) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 99517413499043) (lf 1080976069681348684) (lf 99517413499043) (lf 99517413499043)) (node (lf 12819341497) (lf 9150548929844295155764) (lf 12819341497) (lf 12819341497)) (node (lf 1876069) (lf 639588119074684940) (lf 1876069) (lf 1876069)) (node (lf 3408159) (lf 738678305993293856) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 286739) (lf 3211569) (lf 107762877497376) (lf 286739)) (node (lf 15503515811) (lf 139647037456462) (lf 15503515811) (lf 15503515811)) (node (lf 1017924579749298371) (lf 9150503897146556252218) (lf 1017924579749298371) (lf 1017924579749298371)) (node (lf 108203214782563297027211302) (lf 84671790792716) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 13624254603) (lf 3424613) (lf 8560145030894435418160) (lf 13624254603)) (node (lf 8707655931444491223180) (lf 918829986595848222) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 100344827939109294114947140) (lf 9371972927815693402198) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1859755) (lf 7010483402019495477262) (lf 1859755) (lf 1859755))) (node (node (lf 12147957909) (lf 112159246352414) (lf 8191327260602071187536) (lf 12147957909)) (node (lf 1482805) (lf 6641611587432091074604) (lf 1482805) (lf 1482805)) (node (lf 48934106587207) (lf 15234924564) (lf 48934106587207) (lf 48934106587207)) (node (lf 13651122103079349665842) (lf 82473304375316) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 34636831121435) (lf 1144009971790233646) (lf 34636831121435) (lf 34636831121435)) (node (lf 105016045559979) (lf 8486340039101441851438) (lf 105016045559979) (lf 105016045559979)) (node (lf 52232641437727) (lf 1044959920468590648) (lf 52232641437727) (lf 52232641437727)) (node (lf 140204310257855) (lf 104463671476246) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1597603) (lf 3506491) (lf 127554087092256) (lf 1597603)) (node (lf 12416524455) (lf 1035951068523839584) (lf 12416524455) (lf 12416524455)) (node (lf 56630687948871) (lf 8486529196882861523002) (lf 56630687948871) (lf 56630687948871)) (node (lf 66528037642343) (lf 7010591487311040937996) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 918828891648401540) (lf 3375473) (lf 118759604551736) (lf 918828891648401540)) (node (lf 91277957943849737030778894) (lf 1080962874132037662) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 44535523106831) (lf 9150666049822886068324) (lf 44535523106831) (lf 44535523106831)) (node (lf 16175177901) (lf 6789194530728616263694) (lf 16175177901) (lf 16175177901))) (node (node (lf 5972893719) (lf 126450682544135) (lf 5972893719) (lf 5972893719)) (node (lf 9002857885867424759972) (lf 8264979109117012951084) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 135804653068487) (lf 124804905271322) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712114357) (lf 7010501419716539875348) (lf 16712114357) (lf 16712114357))) (node (node (lf 52231030431767) (lf 1116991672560844852) (lf 52231030431767) (lf 52231030431767)) (node (lf 4094124077) (lf 1144009971320078382) (lf 4094124077) (lf 4094124077)) (node (lf 53332689952801) (lf 1022431477910601798) (lf 53332689952801) (lf 53332689952801)) (node (lf 3547567) (lf 720660608948895770) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1171591) (lf 3375437) (lf 107763145932836) (lf 1171591)) (node (lf 11611234467) (lf 1144039658738401380) (lf 11611234467) (lf 11611234467)) (node (lf 5973286981) (lf 8486466156383682871372) (lf 5973286981) (lf 5973286981)) (node (lf 132506789404841) (lf 114358605185036) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 5435957263) (lf 3219847) (lf 108864402407486) (lf 5435957263)) (node (lf 1450033) (lf 1035940071326973982) (lf 1450033) (lf 1450033)) (node (lf 62128917192781) (lf 1022420478901846028) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194343) (lf 7231979438893234110478) (lf 16175194343) (lf 16175194343))) (node (node (lf 14564139161) (lf 94566926106668) (lf 14564139161) (lf 14564139161)) (node (lf 16577454231) (lf 1080958476085739564) (lf 16577454231) (lf 16577454231)) (node (lf 14564384969) (lf 1022408385884373028) (lf 14564384969) (lf 14564384969)) (node (lf 17114783959) (lf 108861583835156) (lf 17114783959) (lf 17114783959))) (node (node (lf 11476967587) (lf 963882476215304197) (lf 11476967587) (lf 11476967587)) (node (lf 1432179320012783646) (lf 8486340042399976734772) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 123709958062240) (lf 124809468690524) (lf 123709958062240) (lf 123709958062240)) (node (lf 3195157) (lf 972862188082102298) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1187973) (lf 3178841) (lf 8191210143922015158310) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 1144046255808168048) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5302231115) (lf 9372026965513663807564) (lf 5302231115) (lf 5302231115)) (node (lf 893027) (lf 5903633721598635327502) (lf 893027) (lf 893027))) (node (node (lf 14027202705) (lf 9060335621) (lf 999906875724759108) (lf 14027202705)) (node (lf 16174686381) (lf 1144031961552699422) (lf 16174686381) (lf 16174686381)) (node (lf 1080978823225868432) (lf 1022435872199081998) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 132507057660081) (lf 8191291195521168441358) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 6241345549) (lf 837765192095219719) (lf 6241345549) (lf 6241345549)) (node (lf 1515689) (lf 9372026947921477763116) (lf 1515689) (lf 1515689)) (node (lf 1818778) (lf 124805710577702) (lf 1818778) (lf 1818778)) (node (lf 1121531563521802424) (lf 7305631311597431685142) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 125905692598437) (lf 1144026464464650316) (lf 125905692598437) (lf 125905692598437)) (node (lf 12819308705) (lf 8486529193584326639668) (lf 12819308705) (lf 12819308705)) (node (lf 107598678058756990325784612) (lf 5903624713299868942348) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3244321) (lf 7674638256163890004000) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 1204357) (lf 3424565) (lf 8191246169420499304480) (lf 1204357)) (node (lf 2751782949) (lf 1035945568885194757) (lf 2751782949) (lf 2751782949)) (node (lf 11953940559313576148996) (lf 1035930175722340410) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 128108608413863) (lf 7674566187574735667212) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 11476885643) (lf 3359079) (lf 8560181059691454447664) (lf 11476885643)) (node (lf 1433647) (lf 1026916379263352862) (lf 1433647) (lf 1433647)) (node (lf 112713566560397) (lf 9372062999808240975958) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584194661) (lf 720654011879129102) (lf 7584194661) (lf 7584194661))) (node (node (lf 47830836371475) (lf 117656670355486) (lf 13959397456) (lf 47830836371475)) (node (lf 33538661720085) (lf 8412499018511429255212) (lf 33538661720085) (lf 33538661720085)) (node (lf 65426915254295) (lf 1022425977131155478) (lf 65426915254295) (lf 65426915254295)) (node (lf 2023651) (lf 8191048004439824875540) (lf 2023651) (lf 2023651))) (node (node (lf 52229017165847) (lf 918833289090400308) (lf 52229017165847) (lf 52229017165847)) (node (lf 105015911276699) (lf 918829986730311726) (lf 105015911276699) (lf 105015911276699)) (node (lf 12913288357932668928030) (lf 1022431477239513148) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 140204243140798) (lf 108861718052886) (lf 140204243140798) (lf 140204243140798)))) (node (node (node (lf 172037) (lf 3547567) (lf 7010555471708161441828) (lf 172037)) (node (lf 15637749925) (lf 1117015861816655968) (lf 15637749925) (lf 15637749925)) (node (lf 127008023044291) (lf 8855473085556978401338) (lf 127008023044291) (lf 127008023044291)) (node (lf 62129454227529) (lf 103363488743436) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 81604190059559036492267526) (lf 3482023) (lf 8191210156016643063868) (lf 81604190059559036492267526)) (node (lf 131403519221927) (lf 102259816349726) (lf 131403519221927) (lf 131403519221927)) (node (lf 100949364581849158054887438) (lf 9372026979807314968678) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 1080994217999302828) (lf 8560081961807954444302) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 3825475609) (lf 131948911771655) (lf 3825475609) (lf 3825475609)) (node (lf 9002857885867424645268) (lf 9150422824656682041388) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 999917878962077846) (lf 1022408385615937568) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 2023543) (lf 7010591491709087449108) (lf 2023543) (lf 2023543))) (node (node (lf 1318945) (lf 918836587491065914) (lf 1318945) (lf 1318945)) (node (lf 499765) (lf 9371909855430677545006) (lf 499765) (lf 499765)) (node (lf 53332287299617) (lf 1044959921408114758) (lf 53332287299617) (lf 53332287299617)) (node (lf 3227913) (lf 8191147086930162090010) (lf 3227913) (lf 3227913)))) (node (node (node (lf 139269) (lf 3359055) (lf 122056797306916) (lf 139269)) (node (lf 12550791339) (lf 1117019159478976517) (lf 12550791339) (lf 12550791339)) (node (lf 7047159881) (lf 8412724216084984234060) (lf 7047159881) (lf 7047159881)) (node (lf 132506789388457) (lf 122055186694156) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 3288604689) (lf 3441021) (lf 8191327250706466537534) (lf 3288604689)) (node (lf 11216124826914795094032) (lf 117653516173342) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 101553901283135817486237712) (lf 1022431474018287628) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16040911023) (lf 855762000700489742) (lf 16040911023) (lf 16040911023))) (node (node (lf 10404224882845061103626) (lf 1026915281966759980) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 1107989974287270038) (lf 9371909854331165917228) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 136904298930391) (lf 1022424878559035428) (lf 136904298930391) (lf 136904298930391)) (node (lf 2023639) (lf 9932865556) (lf 2023639) (lf 2023639))) (node (node (lf 8338730055520019054755) (lf 1008918475643289676) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 17114325179) (lf 7896125296833490157620) (lf 17114325179) (lf 17114325179)) (node (lf 1859683) (lf 1044959923018727518) (lf 1859683) (lf 1859683)) (node (lf 3162391) (lf 10335518746) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1253521) (lf 3342681) (lf 118758396592166) (lf 1253521)) (node (lf 95119232770189) (lf 837764092583575582) (lf 95119232770189) (lf 95119232770189)) (node (lf 1679563) (lf 1144031961552699470) (lf 1679563) (lf 1679563)) (node (lf 909355) (lf 7305586271203111387150) (lf 909355) (lf 909355))) (node (node (lf 10134659219) (lf 94566925828126) (lf 7969930297422576746566) (lf 10134659219)) (node (lf 8855234388183685070992) (lf 1117015860944044062) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 5839151171) (lf 15234875406) (lf 5839151171) (lf 5839151171)) (node (lf 8892402629997261095088) (lf 118756785979406) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 6241394709) (lf 95666571952174) (lf 6241394709) (lf 6241394709)) (node (lf 12416622761) (lf 810743595673223214) (lf 12416622761) (lf 12416622761)) (node (lf 6510321741) (lf 1022425978875985968) (lf 6510321741) (lf 6510321741)) (node (lf 208914994790492) (lf 8191075027137100775446) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 8412526037914533249156) (lf 123154228576334) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12685025441) (lf 8855473082258443518004) (lf 12685025441) (lf 12685025441)) (node (lf 134705812644037) (lf 7674512144379207122956) (lf 134705812644037) (lf 134705812644037)) (node (lf 3227943) (lf 7674674284960909033504) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 286725) (lf 3522861) (lf 8191201133424225517600) (lf 286725)) (node (lf 10846892702916925472774) (lf 126452763508814) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 104466222547104) (lf 9372062981116543303732) (lf 104466222547104) (lf 104466222547104)) (node (lf 8707908163813707907236) (lf 5903633720499123699724) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 1646761) (lf 3408225) (lf 828759094633889840) (lf 1646761)) (node (lf 103915728511117) (lf 1026915279751708702) (lf 103915728511117) (lf 103915728511117)) (node (lf 51132458688581) (lf 1080990361923141710) (lf 51132458688581) (lf 51132458688581)) (node (lf 1941731) (lf 7010456380421731205134) (lf 1941731) (lf 1941731))) (node (node (lf 12013756563) (lf 98964972404766) (lf 8191327255104513048646) (lf 12013756563)) (node (lf 12148170915) (lf 1144039658134208542) (lf 12148170915) (lf 12148170915)) (node (lf 16443285653) (lf 1022420479438716948) (lf 16443285653) (lf 16443285653)) (node (lf 958563) (lf 5903633724897170210836) (lf 958563) (lf 958563))) (node (node (lf 6241296397) (lf 1026916381612605486) (lf 6241296397) (lf 6241296397)) (node (lf 1531963) (lf 9150395804158429397038) (lf 1531963) (lf 1531963)) (node (lf 53332690001999) (lf 15235153968) (lf 53332690001999) (lf 53332690001999)) (node (lf 2089087) (lf 7969822184643240591382) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335431) (lf 3227961) (lf 114359947362336) (lf 1335431)) (node (lf 3825541157) (lf 1117010364258517078) (lf 3825541157) (lf 3825541157)) (node (lf 15369576645) (lf 8855401027962940342330) (lf 15369576645) (lf 15369576645)) (node (lf 8781695141208057757862) (lf 7010501415318493364236) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 81000834017446539126980612) (lf 3211625) (lf 122057602613296) (lf 81000834017446539126980612)) (node (lf 34637904994319) (lf 837768490630152222) (lf 34637904994319) (lf 34637904994319)) (node (lf 936861435992506508) (lf 8855473106447699329120) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 7315693645) (lf 8560027918612425900046) (lf 7315693645) (lf 7315693645))) (node (node (lf 14429659287) (lf 123151745007623) (lf 122060286967896) (lf 14429659287)) (node (lf 103915996995733) (lf 7896017206044386557996) (lf 103915996995733) (lf 103915996995733)) (node (lf 103367511432038939215052822) (lf 1044959918186889238) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 991349) (lf 7010483405318030360596) (lf 991349) (lf 991349))) (node (node (lf 34636696870935) (lf 1008905281503756340) (lf 34636696870935) (lf 34636696870935)) (node (lf 846779546229620890) (lf 9150503890549486485550) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 139653010940118) (lf 15235252284) (lf 139653010940118) (lf 139653010940118)) (node (lf 3195139) (lf 999881586957320214) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1351813) (lf 3293509) (lf 828752497564123172) (lf 1351813)) (node (lf 1400875) (lf 1035953267547095140) (lf 1400875) (lf 1400875)) (node (lf 1035945575395639430) (lf 9372062984415078187066) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 108807751456828358694338600) (lf 107761535320076) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79174434898054) (lf 3252619) (lf 114361826410556) (lf 79174434898054)) (node (lf 131404458745999) (lf 1080966172666970142) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412365) (lf 1022399588180606988) (lf 53331750412365) (lf 53331750412365)) (node (lf 7584210991) (lf 8560117990604973473806) (lf 7584210991) (lf 7584210991))) (node (node (lf 12416393367) (lf 139646432690183) (lf 12416393367) (lf 12416393367)) (node (lf 12416508055) (lf 8412634126500250615852) (lf 12416508055) (lf 12416508055)) (node (lf 53332287348809) (lf 1022425977802244128) (lf 53332287348809) (lf 53332287348809)) (node (lf 8523800663) (lf 7305766418486741418004) (lf 8523800663) (lf 8523800663))) (node (node (lf 10625756950164884619280) (lf 1035930177802911802) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12685058221) (lf 8855473078959908634670) (lf 12685058221) (lf 12685058221)) (node (lf 12986944727638820388896) (lf 1044959922079203408) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3244301) (lf 103364428267546) (lf 3244301) (lf 3244301)))) (node (node (node (lf 598041) (lf 3178833) (lf 8560081975002093977638) (lf 598041)) (node (lf 24741897609229) (lf 1117024657037197317) (lf 24741897609229) (lf 24741897609229)) (node (lf 14027399365) (lf 8486529206778466173004) (lf 14027399365) (lf 14027399365)) (node (lf 9150666052579048063176) (lf 7010429358823966933006) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 11879456911) (lf 3383707) (lf 127556100358206) (lf 11879456911)) (node (lf 132503030849705) (lf 136347495546910) (lf 132503030849705) (lf 132503030849705)) (node (lf 132506252353741) (lf 15234859020) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488510992464) (lf 7674728318260832927758) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2214813709) (lf 1116987274514333740) (lf 2214813709) (lf 2214813709)) (node (lf 1405154423310975000) (lf 8486529189186280128556) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16711885001) (lf 1044959919126413348) (lf 16711885001) (lf 16711885001)) (node (lf 13872496543863466164280) (lf 7305604289999667413014) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88253503491431971867082756) (lf 1035940071326973957) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325179) (lf 1080962874132250676) (lf 17114325179) (lf 17114325179)) (node (lf 1892579) (lf 6493893502061884063756) (lf 1892579) (lf 1892579)) (node (lf 3326231) (lf 6789140497428692369440) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 155659) (lf 3457327) (lf 104464342564896) (lf 155659)) (node (lf 15503532199) (lf 136348368306254) (lf 15503532199) (lf 15503532199)) (node (lf 4765294659) (lf 8412634134196832010298) (lf 4765294659) (lf 4765294659)) (node (lf 57731273252903) (lf 6936669403027247153164) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 9597722763) (lf 3514795) (lf 103365904662576) (lf 9597722763)) (node (lf 130304812884109) (lf 1144008871808172062) (lf 130304812884109) (lf 130304812884109)) (node (lf 44535388872717) (lf 9150593984532266614870) (lf 44535388872717) (lf 44535388872717)) (node (lf 1958091) (lf 6051252710184853962766) (lf 1958091) (lf 1958091))) (node (node (lf 99516071190675) (lf 102258473943047) (lf 122059079008326) (lf 99516071190675)) (node (lf 1466515) (lf 1117024657037197342) (lf 1466515) (lf 1466515)) (node (lf 134154915709076) (lf 124804502618132) (lf 134154915709076) (lf 134154915709076)) (node (lf 974899) (lf 675621314140225556) (lf 974899) (lf 974899))) (node (node (lf 10478164998019837231116) (lf 1080959577141149742) (lf 10478164998019837231116) (lf 10478164998019837231116)) (node (lf 11584834534455803985946) (lf 7896044228741662457902) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332689936415) (lf 1022435875017654328) (lf 53332689936415) (lf 53332689936415)) (node (lf 1720444884563509310) (lf 103364159832086) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 1597579) (lf 3391803) (lf 999887084515459104) (lf 1597579)) (node (lf 7046897705) (lf 1026943869269082208) (lf 7046897705) (lf 7046897705)) (node (lf 47834058006599) (lf 8855446063959214129210) (lf 47834058006599) (lf 47834058006599)) (node (lf 62129454243941) (lf 7010555458514021908492) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 774698310208405636) (lf 3506539) (lf 104465953177656) (lf 774698310208405636)) (node (lf 91277957880799342247591950) (lf 1008905279020367902) (lf 91277957880799342247591950) (lf 91277957880799342247591950)) (node (lf 1062963875027648652) (lf 9372063005305799114848) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 7315497005) (lf 8191102044336818536462) (lf 7315497005) (lf 7315497005))) (node (node (lf 1677910037) (lf 125353386082334) (lf 1677910037) (lf 1677910037)) (node (lf 103915996881045) (lf 9150395803058917769260) (lf 103915996881045) (lf 103915996881045)) (node (lf 122610110881943) (lf 1022424877887946778) (lf 122610110881943) (lf 122610110881943)) (node (lf 7852564533) (lf 720657310414012436) (lf 7852564533) (lf 7852564533))) (node (node (lf 52231030431771) (lf 1035926879268028468) (lf 52231030431771) (lf 52231030431771)) (node (lf 4094124085) (lf 1026916379263615022) (lf 4094124085) (lf 4094124085)) (node (lf 53332690051105) (lf 1022431477776384068) (lf 53332690051105) (lf 53332690051105)) (node (lf 3449251) (lf 127553416003606) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 3260743) (lf 855774095328395300) (lf 188423)) (node (lf 3959775267) (lf 1117018060839911524) (lf 3959775267) (lf 3959775267)) (node (lf 5973286983) (lf 1117004865827618892) (lf 5973286983) (lf 5973286983)) (node (lf 128108608659625) (lf 936825694481678348) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 1140973581) (lf 3449251) (lf 127555966140476) (lf 1140973581)) (node (lf 8781505959783715651726) (lf 963882476215304222) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192783) (lf 1022408384273760268) (lf 62128917192783) (lf 62128917192783)) (node (lf 8523735119) (lf 8191201123528620867598) (lf 8523735119) (lf 8523735119))) (node (node (lf 14563877013) (lf 810742499852582956) (lf 14563877013) (lf 14563877013)) (node (lf 12013854871) (lf 9371864818334892130348) (lf 12013854871) (lf 12013854871)) (node (lf 12691900403601495359512) (lf 1022439171941974048) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16712130775) (lf 104463537258516) (lf 16712130775) (lf 16712130775))) (node (node (lf 2617548835) (lf 1144016568860000314) (lf 2617548835) (lf 2617548835)) (node (lf 69823216705583) (lf 7527109350565335220276) (lf 69823216705583) (lf 69823216705583)) (node (lf 123709622460577) (lf 1022439175700070488) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293455) (lf 8191246166121964421146) (lf 3293455) (lf 3293455)))) (node (node (node (lf 1253511) (lf 3342673) (lf 846767995585265702) (lf 1253511)) (node (lf 33538124849165) (lf 1144046255204073477) (lf 33538124849165) (lf 33538124849165)) (node (lf 15638077641) (lf 8855473095452583051340) (lf 15638077641) (lf 15638077641)) (node (lf 9150666052579047833768) (lf 8559955861018387841038) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 14026940557) (lf 3506559) (lf 8191291225207982391364) (lf 14026940557)) (node (lf 11879686313) (lf 1035945568885194782) (lf 11879686313) (lf 11879686313)) (node (lf 132506252353681) (lf 1022424877082640398) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507192074417) (lf 8191246159524894654478) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 4093861909) (lf 810743599498428462) (lf 4093861909) (lf 4093861909)) (node (lf 11511308765289616048152) (lf 8855473077860397006892) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 9150593986187843141784) (lf 1022425978204897318) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 136904835801273) (lf 6789122477532624715798) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 125905692565667) (lf 1080976069815566412) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819341489) (lf 8855446060660679245876) (lf 12819341489) (lf 12819341489)) (node (lf 57731139018789) (lf 8190993956846249820172) (lf 57731139018789) (lf 57731139018789)) (node (lf 3490079) (lf 90170691190816) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 548883) (lf 3244337) (lf 7674737335355692335136) (lf 548883)) (node (lf 15503581351) (lf 1008923973335646294) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 9371864826031473524794) (lf 1613893) (lf 1613893)) (node (lf 131407277777095) (lf 6493974566855176880140) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 10403045515) (lf 3457381) (lf 104465416306736) (lf 10403045515)) (node (lf 8707709976289488486540) (lf 95662746484766) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 100344827885064449117683724) (lf 9150621006130030886998) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1663147) (lf 7305631307199385174030) (lf 1663147) (lf 1663147))) (node (node (lf 810731505810817156) (lf 8926117918) (lf 8560262142076933308496) (lf 810731505810817156)) (node (lf 33538930286629) (lf 6862972516317008347180) (lf 33538930286629) (lf 33538930286629)) (node (lf 52232775721031) (lf 1022401787874983958) (lf 52232775721031) (lf 52232775721031)) (node (lf 2023669) (lf 5903651739295679725588) (lf 2023669) (lf 2023669))) (node (node (lf 52229017165851) (lf 1144009971924451374) (lf 52229017165851) (lf 52229017165851)) (node (lf 105016045559963) (lf 8855274920576303972398) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 15235219512) (lf 69825364418591) (lf 69825364418591)) (node (lf 140203773386943) (lf 7674737329858134196246) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 7674593222366639472676) (lf 7158066364012550996100)) (node (lf 15637749927) (lf 1035951068658057312) (lf 15637749927) (lf 15637749927)) (node (lf 98530627489893313900199942) (lf 8855464078357723643962) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454243913) (lf 101164465455116) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1171471) (lf 3408241) (lf 12348784696) (lf 1171471)) (node (lf 97318524510351) (lf 1116991671687872542) (lf 97318524510351) (lf 97318524510351)) (node (lf 52232238784527) (lf 9372026978707803340900) (lf 52232238784527) (lf 52232238784527)) (node (lf 15906676941) (lf 7674638246268285353998) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214797333) (lf 126452897726494) (lf 2214797333) (lf 2214797333)) (node (lf 9002857885867424759956) (lf 8412553061706957799468) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609976533143) (lf 1044959918455324698) (lf 122609976533143) (lf 122609976533143)) (node (lf 2007269) (lf 7231862348601457147924) (lf 2007269) (lf 2007269))) (node (node (lf 52231030431759) (lf 1116991671687872519) (lf 52231030431759) (lf 52231030431759)) (node (lf 499771) (lf 8265105211006091182126) (lf 499771) (lf 499771)) (node (lf 53332555800657) (lf 1022435875957178438) (lf 53332555800657) (lf 53332555800657)) (node (lf 3383707) (lf 8191075029336124031002) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1237127) (lf 3391821) (lf 8560181053094384680996) (lf 1237127)) (node (lf 12550774955) (lf 1080990361923141637) (lf 12550774955) (lf 12550774955)) (node (lf 7047028805) (lf 8855401037858544992332) (lf 7047028805) (lf 7047028805)) (node (lf 136904835915977) (lf 118756651761676) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 2214731789) (lf 3375485) (lf 936853182272372798) (lf 2214731789)) (node (lf 62125695688749) (lf 1080976068271767582) (lf 62125695688749) (lf 62125695688749)) (node (lf 62127843418129) (lf 1022421578413490188) (lf 62127843418129) (lf 62127843418129)) (node (lf 17114734831) (lf 7305766415188206534670) (lf 17114734831) (lf 17114734831))) (node (node (lf 7969822190145161576596) (lf 94567060324396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16577257623) (lf 1116987273641574444) (lf 16577257623) (lf 16577257623)) (node (lf 16711885015) (lf 1022413883442593828) (lf 16711885015) (lf 16711885015)) (node (lf 2089207) (lf 114359142055956) (lf 2089207) (lf 2089207))) (node (node (lf 12013838499) (lf 963882479369502796) (lf 12013838499) (lf 12013838499)) (node (lf 1432213954964701214) (lf 8855274923874838855732) (lf 1432213954964701214) (lf 1432213954964701214)) (node (lf 123709957996704) (lf 127558583386204) (lf 123709957996704) (lf 123709957996704)) (node (lf 3227925) (lf 8191327230915257237530) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1253509) (lf 3211609) (lf 104464745218086) (lf 1253509)) (node (lf 97318390292645) (lf 1144050653720461432) (lf 97318390292645) (lf 97318390292645)) (node (lf 5302214723) (lf 1008923970718318670) (lf 5302214723) (lf 5302214723)) (node (lf 893003) (lf 6051207674188580175886) (lf 893003) (lf 893003))) (node (node (lf 1204243) (lf 125353386082309) (lf 13154091076) (lf 1204243)) (node (lf 132503030833297) (lf 1026943867054456862) (lf 132503030833297) (lf 132503030833297)) (node (lf 1080987069898653840) (lf 124804099964942) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 132506789224625) (lf 114358739402766) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 6241624091) (lf 837765197262700590) (lf 6241624091) (lf 6241624091)) (node (lf 1515673) (lf 9372062976718496792620) (lf 1515673) (lf 1515673)) (node (lf 14899822746) (lf 1044959919260631078) (lf 14899822746) (lf 14899822746)) (node (lf 9187586568371679461560) (lf 7674566193072293806102) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 125906229502117) (lf 1144026464598868044) (lf 125906229502117) (lf 125906229502117)) (node (lf 12819243169) (lf 8855464075059188760628) (lf 12819243169) (lf 12819243169)) (node (lf 107598678076771388835266596) (lf 6051198665889813790732) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195173) (lf 792721501521838112) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 108862389141536) (lf 1335429)) (node (lf 3288670247) (lf 1035945570965700694) (lf 3288670247) (lf 3288670247)) (node (lf 11953940561512800755716) (lf 1080966172667134010) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 131407143297191) (lf 720652912367501324) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 13624369291) (lf 3408231) (lf 108863462883376) (lf 13624369291)) (node (lf 26941189349415) (lf 1035923578652311582) (lf 26941189349415) (lf 26941189349415)) (node (lf 114912724033677) (lf 8486529217773582450784) (lf 114912724033677) (lf 114912724033677)) (node (lf 925805) (lf 8191075022739054264334) (lf 925805) (lf 925805))) (node (node (lf 10256524826167014998022) (lf 117653515780103) (lf 122059750096976) (lf 10256524826167014998022)) (node (lf 93091568025198314593337380) (lf 9150368781461153497132) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641470535) (lf 1022431474689376278) (lf 52232641470535) (lf 52232641470535)) (node (lf 2023603) (lf 84672327663636) (lf 2023603) (lf 2023603))) (node (node (lf 34636831121423) (lf 98964972617780) (lf 34636831121423) (lf 34636831121423)) (node (lf 105015911211163) (lf 7896125293534955274286) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101321431) (lf 1022435875286089788) (lf 15101321431) (lf 15101321431)) (node (lf 140203706269886) (lf 936831192039817238) (lf 140203706269886) (lf 140203706269886)))) (node (node (node (lf 303109) (lf 3178821) (lf 792723700545093668) (lf 303109)) (node (lf 12416589993) (lf 1117015861950873696) (lf 12416589993) (lf 12416589993)) (node (lf 963880284776317062) (lf 9150620990736868098106) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 62129454227497) (lf 855760901188861964) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 81605370651179753903570950) (lf 3506545) (lf 104466221613116) (lf 81605370651179753903570950)) (node (lf 105015240155279) (lf 963872580610506782) (lf 105015240155279) (lf 105015240155279)) (node (lf 100949364644900102929465358) (lf 9372063008604333998182) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1957999) (lf 96766553096206) (lf 1957999) (lf 1957999))) (node (node (lf 5972959257) (lf 131950455947294) (lf 5972959257) (lf 5972959257)) (node (lf 12819308723) (lf 9371783753541599313964) (lf 12819308723) (lf 12819308723)) (node (lf 1108007568621101206) (lf 1022413883174158368) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 8523817079) (lf 101165002326036) (lf 8523817079) (lf 8523817079))) (node (node (lf 6509830175) (lf 102263641718842) (lf 6509830175) (lf 6509830175)) (node (lf 499757) (lf 8855446057362144362542) (lf 499757) (lf 499757)) (node (lf 12986944728738600517712) (lf 15235334214) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3260681) (lf 96767358402586) (lf 3260681) (lf 3260681)))) (node (node (node (lf 335877) (lf 3408207) (lf 127554355527716) (lf 335877)) (node (lf 11745452171) (lf 1117019160351539302) (lf 11745452171) (lf 11745452171)) (node (lf 13490512069) (lf 8486511192379956658252) (lf 13490512069) (lf 13490512069)) (node (lf 136904835899593) (lf 127552744914956) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 5436088337) (lf 3473789) (lf 118760007204926) (lf 5436088337)) (node (lf 11216124826914660876304) (lf 123151745400862) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 101553901350691461298454544) (lf 1022435872064864268) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 17114718383) (lf 8191210130727875624974) (lf 17114718383) (lf 17114718383))) (node (node (lf 12550627475) (lf 1026915282100977708) (lf 12550627475) (lf 12550627475)) (node (lf 1107986675349635222) (lf 8412724198492798189612) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 123709622509721) (lf 936838889090973732) (lf 123709622509721) (lf 123709622509721)) (node (lf 2039929) (lf 122055723565076) (lf 2039929) (lf 2039929))) (node (node (lf 1351717) (lf 1008918473160097799) (lf 1351717) (lf 1351717)) (node (lf 1564847) (lf 8265060178308352278580) (lf 1564847) (lf 1564847)) (node (lf 827491) (lf 15235530846) (lf 827491) (lf 827491)) (node (lf 3211543) (lf 8560289133987883630618) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1384593) (lf 3244383) (lf 11140825126) (lf 1384593)) (node (lf 103915460059277) (lf 918828887084204062) (lf 103915460059277) (lf 103915460059277)) (node (lf 13758980235) (lf 1080987063388209230) (lf 13758980235) (lf 13758980235)) (node (lf 811051) (lf 675618015605342222) (lf 811051) (lf 811051))) (node (node (lf 10403094675) (lf 94567060045854) (lf 936857580318883910) (lf 10403094675)) (node (lf 1466419) (lf 1144037459110920222) (lf 1466419) (lf 1466419)) (node (lf 5839151123) (lf 1022401787740766228) (lf 5839151123) (lf 5839151123)) (node (lf 1085498367919390896) (lf 999877188910809102) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 4093911053) (lf 963865986829303854) (lf 4093911053) (lf 4093911053)) (node (lf 12416622745) (lf 7896017207143898185774) (lf 12416622745) (lf 12416622745)) (node (lf 6510321741) (lf 1022431476434206768) (lf 6510321741) (lf 6510321741)) (node (lf 208914994790460) (lf 87970996813846) (lf 208914994790460) (lf 208914994790460))) (node (node (lf 8412526040113757855876) (lf 123154362794062) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12416589985) (lf 9150620987438333214772) (lf 12416589985) (lf 12416589985)) (node (lf 134705812644005) (lf 666609716838957068) (lf 134705812644005) (lf 134705812644005)) (node (lf 3260711) (lf 7969822190140798730272) (lf 3260711) (lf 3260711)))))) (node (node (node (node (node (lf 548869) (lf 3359023) (lf 103364830920736) (lf 548869)) (node (lf 10847144904496058220550) (lf 126452897726542) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 104465954111648) (lf 918836583800078394) (lf 104465954111648) (lf 104465954111648)) (node (lf 9003056068993060733092) (lf 7010438364923710062604) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 7379454317793767374980) (lf 3440993) (lf 8560118009296671146032) (lf 7379454317793767374980)) (node (lf 130304812916909) (lf 1035922479140667422) (lf 130304812916909) (lf 130304812916909)) (node (lf 42336231399437) (lf 1117024657037197390) (lf 42336231399437) (lf 42336231399437)) (node (lf 1941707) (lf 693632414114856974) (lf 1941707) (lf 1941707))) (node (node (lf 801725406134829203) (lf 98965106622494) (lf 8560262136579375169606) (lf 801725406134829203)) (node (lf 12148170899) (lf 1080990361923141662) (lf 12148170899) (lf 12148170899)) (node (lf 16376332484) (lf 1022424877485293588) (lf 16376332484) (lf 16376332484)) (node (lf 958547) (lf 6789077440436839301140) (lf 958547) (lf 958547))) (node (node (lf 6241624085) (lf 1035923578652311557) (lf 6241624085) (lf 6241624085)) (node (lf 34638710399003) (lf 9371756733043346669614) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825498701911) (lf 1022420481854636088) (lf 69825498701911) (lf 69825498701911)) (node (lf 69826438225983) (lf 101165136543766) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 1597575) (lf 3277113) (lf 972865486616985632) (lf 1597575)) (node (lf 7046766629) (lf 1117010364392734806) (lf 7046766629) (lf 7046766629)) (node (lf 15369609413) (lf 9150548933142830039098) (lf 15369609413) (lf 15369609413)) (node (lf 9076843046387410583718) (lf 7674584201973245181964) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 95117487743115) (lf 3359083) (lf 127555160834096) (lf 95117487743115)) (node (lf 34637770743823) (lf 918833285130780702) (lf 34637770743823) (lf 34637770743823)) (node (lf 8707800064226900869260) (lf 9150621011627589025888) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315693613) (lf 90169483231246) (lf 7315693613) (lf 7315693613))) (node (node (lf 14429642899) (lf 123154362794014) (lf 14898937948) (lf 14429642899)) (node (lf 99517816152213) (lf 8264952087519248678956) (lf 99517816152213) (lf 99517816152213)) (node (lf 103367511432038389123694614) (lf 1022405086678351898) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 8121131109) (lf 7305631310497920057364) (lf 8121131109) (lf 8121131109))) (node (node (lf 52228882915351) (lf 1026919680013271092) (lf 52228882915351) (lf 52228882915351)) (node (lf 855786745484361882) (lf 9371864819434403758126) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843297) (lf 936853182742134846) (lf 1843297) (lf 1843297)) (node (lf 3219847) (lf 1044917583902113814) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1613957) (lf 3342661) (lf 8560118002699601379364) (lf 1613957)) (node (lf 3154485291) (lf 1035953267681312868) (lf 3154485291) (lf 3154485291)) (node (lf 1646665) (lf 963882476215320652) (lf 1646665) (lf 1646665)) (node (lf 132506789404901) (lf 891789698207891468) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 95667176464518) (lf 3375481) (lf 118759872987196) (lf 95667176464518)) (node (lf 7010555477762724118670) (lf 1116994970222805022) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62127843434573) (lf 1022401787203895308) (lf 62127843434573) (lf 62127843434573)) (node (lf 8523735143) (lf 101164599672846) (lf 8523735143) (lf 8523735143))) (node (node (lf 14563877015) (lf 139647037456414) (lf 14563877015) (lf 14563877015)) (node (lf 16577405095) (lf 8486421102795223040044) (lf 16577405095) (lf 16577405095)) (node (lf 66526963769431) (lf 1022431475360464928) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986798679) (lf 7674701299961603538964) (lf 7986798679) (lf 7986798679))) (node (node (lf 15100813465) (lf 1035930177937129530) (lf 15100813465) (lf 15100813465)) (node (lf 103916332548268) (lf 9150666020136072118318) (lf 103916332548268) (lf 103916332548268)) (node (lf 123710025179345) (lf 13959454800) (lf 123710025179345) (lf 123710025179345)) (node (lf 3162383) (lf 8191210137324945391642) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605869320014184452) (lf 3211601) (lf 96768163708966) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 1117024657909678192) (lf 33538393350181) (lf 33538393350181)) (node (lf 14564270277) (lf 8855464088253328293964) (lf 14564270277) (lf 14564270277)) (node (lf 9150666052579048063144) (lf 7305577264003856629774) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 14026940559) (lf 3408255) (lf 7674737355146901635140) (lf 14026940559)) (node (lf 11879702673) (lf 139646433083422) (lf 11879702673) (lf 11879702673)) (node (lf 123709085556881) (lf 1022405085873045518) (lf 123709085556881) (lf 123709085556881)) (node (lf 13577312605488510992432) (lf 8191237152325639897102) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 4093911067) (lf 1144008872278605868) (lf 4093911067) (lf 4093911067)) (node (lf 1405189058262892584) (lf 8855464070661142249516) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 16711884953) (lf 15235055652) (lf 16711884953) (lf 16711884953)) (node (lf 13872496543863466033208) (lf 693636812161368086) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 88255274414891845003001860) (lf 1035940073407561804) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 140200551866543) (lf 1116991671688085556) (lf 140200551866543) (lf 140200551866543)) (node (lf 1859779) (lf 7010402336126691033100) (lf 1859779) (lf 1859779)) (node (lf 3195163) (lf 7305649331493499338784) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286731) (lf 3506479) (lf 7305793446681575456800) (lf 286731)) (node (lf 11745419427) (lf 136348502523982) (lf 11745419427) (lf 11745419427)) (node (lf 13356277955) (lf 8486421110491804434490) (lf 13356277955) (lf 13356277955)) (node (lf 108203214782563847118798918) (lf 693631314603229196) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10403029131) (lf 3375461) (lf 855780692398161968) (lf 10403029131)) (node (lf 6936768500368374268044) (lf 810743593928343582) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 51132727140365) (lf 9371954913417183887446) (lf 51132727140365) (lf 51132727140365)) (node (lf 1958059) (lf 6493974567954688507918) (lf 1958059) (lf 1958059))) (node (node (lf 10268876947) (lf 102263641554974) (lf 127556637229126) (lf 10268876947)) (node (lf 12550824099) (lf 1144046255204073502) (lf 12550824099) (lf 12550824099)) (node (lf 16376168596) (lf 1044959918052671508) (lf 16376168596) (lf 16376168596)) (node (lf 811091) (lf 8191029990041315360788) (lf 811091) (lf 811091))) (node (node (lf 18144022454295) (lf 1116988374025961518) (lf 18144022454295) (lf 18144022454295)) (node (lf 11584825526706189451290) (lf 8264979110216524578862) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 69825498701855) (lf 124806918537272) (lf 69825498701855) (lf 69825498701855)) (node (lf 1720444884026638398) (lf 855766398747000854) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1335443) (lf 3440955) (lf 10738171936) (lf 1335443)) (node (lf 11342766245) (lf 1026943869403299936) (lf 11342766245) (lf 11342766245)) (node (lf 56630151028807) (lf 9150593969139103825978) (lf 56630151028807) (lf 56630151028807)) (node (lf 66527500755045) (lf 7674638245168773726220) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 918813498284261508) (lf 3539307) (lf 8191291218610912624696) (lf 918813498284261508)) (node (lf 91277957943850287122169870) (lf 1026919677798285342) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 44535523139655) (lf 8855473108646722584676) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175177957) (lf 8560036925811680657422) (lf 16175177957) (lf 16175177957))) (node (node (lf 2214797335) (lf 126450682544133) (lf 2214797335) (lf 2214797335)) (node (lf 134702322458773) (lf 9371756731943835041836) (lf 134702322458773) (lf 134702322458773)) (node (lf 135804250415303) (lf 1022425977399590938) (lf 135804250415303) (lf 135804250415303)) (node (lf 16712114405) (lf 8191075026037589147668) (lf 16712114405) (lf 16712114405))) (node (node (lf 34636696838159) (lf 1080962875541815348) (lf 34636696838159) (lf 34636696838159)) (node (lf 4094124085) (lf 1080959575597367342) (lf 4094124085) (lf 4094124085)) (node (lf 53332690018385) (lf 124807723843652) (lf 53332690018385) (lf 53332690018385)) (node (lf 3482023) (lf 6936696432321592819738) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 3293511) (lf 104464611000356) (lf 319495)) (node (lf 3959775243) (lf 1117018059967332359) (lf 3959775243) (lf 3959775243)) (node (lf 7047028807) (lf 1144026463994495052) (lf 7047028807) (lf 7047028807)) (node (lf 136905372803303) (lf 8191291194421656813580) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 2214731791) (lf 3473785) (lf 891817185998585918) (lf 2214731791)) (node (lf 8781505959783715618958) (lf 1008918473160097822) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 53331750412305) (lf 1022413881831981068) (lf 53331750412305) (lf 53331750412305)) (node (lf 8523735087) (lf 8560136005003482988558) (lf 8523735087) (lf 8523735087))) (node (node (lf 12416458905) (lf 837764097616855084) (lf 12416458905) (lf 12416458905)) (node (lf 12819161239) (lf 1008900880974069804) (lf 12819161239) (lf 12819161239)) (node (lf 12691900407449987383320) (lf 1044959918857977888) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 2040055) (lf 7674728321559367811092) (lf 2040055) (lf 2040055))) (node (node (lf 3422855203) (lf 112159112151116) (lf 3422855203) (lf 3422855203)) (node (lf 69823216705567) (lf 837768491972378676) (lf 69823216705567) (lf 69823216705567)) (node (lf 123709958062288) (lf 1044959922616074328) (lf 123709958062288) (lf 123709958062288)) (node (lf 3326223) (lf 8191291202118238208026) (lf 3326223) (lf 3326223)))) (node (node (node (lf 1384583) (lf 3424599) (lf 103365233573926) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 1144046255673950320) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 15638143177) (lf 9150621000632472748108) (lf 15638143177) (lf 15638143177)) (node (lf 9150666052578913616040) (lf 81373390077966) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 11879587985) (lf 3539327) (lf 8560226106682844512324) (lf 11879587985)) (node (lf 132503030833321) (lf 1080981565829988382) (lf 132503030833321) (lf 132503030833321)) (node (lf 1080987069898653896) (lf 936826794463068174) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 132507191877809) (lf 108861181181966) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 6241345557) (lf 837765192095219717) (lf 6241345557) (lf 6241345557)) (node (lf 1515701) (lf 9371981911925203976236) (lf 1515701) (lf 1515701)) (node (lf 14966939803) (lf 936839988602601510) (lf 14966939803) (lf 14966939803)) (node (lf 1121531563521933528) (lf 6936696430122569564182) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 125906229436579) (lf 1117004866700378188) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819341473) (lf 9150593965840568942644) (lf 12819341473) (lf 12819341473)) (node (lf 107598678076773038304280644) (lf 78074720927756) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178785) (lf 91270202834976) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309873) (lf 7969885240535582031904) (lf 77978150488493595035746308)) (node (lf 8486285992611741450374) (lf 1026938371710943318) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 11953832472922519257092) (lf 963872580610670650) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407277777063) (lf 6936696424625011425292) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 11476787339) (lf 3506533) (lf 107763951239216) (lf 11476787339)) (node (lf 8707709974640019669132) (lf 963865983540641822) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100344827939109294114947084) (lf 9150666042126304673878) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1071986468854513834) (lf 7674566188674247294990) (lf 1071986468854513834) (lf 1071986468854513834))) (node (node (lf 1237015) (lf 9060335646) (lf 118761215164496) (lf 1237015)) (node (lf 33538930286613) (lf 7527055302971760164908) (lf 33538930286613) (lf 33538930286613)) (node (lf 52232775720983) (lf 1022405086409916438) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007267) (lf 6936669407425293664276) (lf 2007267) (lf 2007267))) (node (node (lf 18144022421519) (lf 837768495663366196) (lf 18144022421519) (lf 18144022421519)) (node (lf 103916399648923) (lf 9150422825756193669166) (lf 103916399648923) (lf 103916399648923)) (node (lf 69825364353055) (lf 1022424880169648188) (lf 69825364353055) (lf 69825364353055)) (node (lf 140204243271902) (lf 891795195766030358) (lf 140204243271902) (lf 140204243271902)))) (node (node (node (lf 1089541) (lf 3162431) (lf 91270471270436) (lf 1089541)) (node (lf 11879653541) (lf 1080987064797626464) (lf 11879653541) (lf 11879653541)) (node (lf 98531217821732469624815622) (lf 9150611983537613340730) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500754985) (lf 7010609501709550452748) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 43432789811215) (lf 3441009) (lf 122058139484216) (lf 43432789811215)) (node (lf 105015240155303) (lf 1144013269854748702) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232104501263) (lf 9372063007504822370404) (lf 52232104501263) (lf 52232104501263)) (node (lf 15906676909) (lf 792711605917188110) (lf 15906676909) (lf 15906676909))) (node (node (lf 3825410069) (lf 131948911771653) (lf 3825410069) (lf 3825410069)) (node (lf 9002839869819446395028) (lf 8486340038001930223660) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 135804116066455) (lf 15234973722) (lf 135804116066455) (lf 135804116066455)) (node (lf 16443547829) (lf 7010555462912068419604) (lf 16443547829) (lf 16443547829))) (node (node (lf 86441664369572614550798350) (lf 1116991672695062580) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 4094074925) (lf 8855401021365870575662) (lf 4094074925) (lf 4094074925)) (node (lf 53332555800609) (lf 124807858061382) (lf 53332555800609) (lf 53332555800609)) (node (lf 3178761) (lf 87971265249306) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3457357) (lf 114360215797796) (lf 1368199)) (node (lf 11611234443) (lf 1080990363332509798) (lf 11611234443) (lf 11611234443)) (node (lf 5973352521) (lf 9150548943038434689100) (lf 5973352521) (lf 5973352521)) (node (lf 136905372803301) (lf 999876089399181324) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3288473613) (lf 3391869) (lf 8191291221909447508030) (lf 3288473613)) (node (lf 11215841098488869093392) (lf 1117004865827602462) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 62128917192777) (lf 1022424876948422668) (lf 62128917192777) (lf 62128917192777)) (node (lf 16175194287) (lf 7674701296663068655630) (lf 16175194287) (lf 16175194287))) (node (node (lf 1269787) (lf 963864887183458348) (lf 1269787) (lf 1269787)) (node (lf 855785096216887446) (lf 8412679162496524402732) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14564384921) (lf 1022418281489170468) (lf 14564384921) (lf 14564384921)) (node (lf 16577781975) (lf 118757188632596) (lf 16577781975) (lf 16577781975))) (node (node (lf 11476983971) (lf 963882476215304199) (lf 11476983971) (lf 11476983971)) (node (lf 1564859) (lf 9150422829054728552500) (lf 1564859) (lf 1564859)) (node (lf 1013431976446263456) (lf 811100) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3277077) (lf 118757591285786) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1384581) (lf 3227993) (lf 108862791794726) (lf 1384581)) (node (lf 103915728511147) (lf 783720896249823262) (lf 103915728511147) (lf 103915728511147)) (node (lf 5302214667) (lf 1080981565829988430) (lf 5302214667) (lf 5302214667)) (node (lf 892971) (lf 6936651389728249266190) (lf 892971) (lf 892971))) (node (node (lf 1543675923) (lf 126452897726469) (lf 122058944790596) (lf 1543675923)) (node (lf 16174686377) (lf 1035951066443415582) (lf 16174686377) (lf 16174686377)) (node (lf 1080987069898621072) (lf 1022439170734014478) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1085498367919587536) (lf 972855591012335630) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 2214764557) (lf 918829990421299246) (lf 2214764557) (lf 2214764557)) (node (lf 2039993) (lf 6862999539014284247086) (lf 2039993) (lf 2039993)) (node (lf 1654938) (lf 15235072038) (lf 1654938) (lf 1654938)) (node (lf 1121531562716496056) (lf 7969714098252183502870) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 6641602578041397330052) (lf 117656670355534) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 12685090993) (lf 9150611980239078457396) (lf 12685090993) (lf 12685090993)) (node (lf 130307766132933) (lf 6936642381429482881036) (lf 130307766132933) (lf 130307766132933)) (node (lf 3227941) (lf 96767761055776) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1597573) (lf 3522869) (lf 7969930276531855818784) (lf 1597573)) (node (lf 3825541159) (lf 1035945571099918422) (lf 3825541159) (lf 3825541159)) (node (lf 13758931139) (lf 1116994970222968890) (lf 13758931139) (lf 13758931139)) (node (lf 135805189808295) (lf 8191075021639542636556) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1155085) (lf 3424615) (lf 114361021104176) (lf 1155085)) (node (lf 26941189349391) (lf 1080959575597105182) (lf 26941189349391) (lf 26941189349391)) (node (lf 130306155323533) (lf 8855464099248444571744) (lf 130306155323533) (lf 130306155323533)) (node (lf 7584194637) (lf 87970459942926) (lf 7584194637) (lf 7584194637))) (node (node (lf 84023517438318590189256710) (lf 117656804573214) (lf 127557308317776) (lf 84023517438318590189256710)) (node (lf 93091568025196665124454420) (lf 9371729710346070769708) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 52232641372183) (lf 1022435872735952918) (lf 52232641372183) (lf 52232641372183)) (node (lf 1859763) (lf 6051252713483388846100) (lf 1859763) (lf 1859763))) (node (node (lf 52229017165839) (lf 98965106835508) (lf 52229017165839) (lf 52229017165839)) (node (lf 855787295844221098) (lf 8265060175009817395246) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 17114603743) (lf 124807186972732) (lf 17114603743) (lf 17114603743)) (node (lf 1148553160883421374) (lf 8191291199919214952470) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 565253) (lf 3195205) (lf 8560081973902582349860) (lf 565253)) (node (lf 15637815465) (lf 1144037459580928096) (lf 15637815465) (lf 15637815465)) (node (lf 1035937878814244998) (lf 9371981919621785370682) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 66527500738633) (lf 8191210129628363997196) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 81605370723237347941498886) (lf 3359091) (lf 107764756545596) (lf 81605370723237347941498886)) (node (lf 131403519221903) (lf 1008908577555300382) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929432590) (lf 9372063014101892137072) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7584211047) (lf 7010591488410552565774) (lf 7584211047) (lf 7584211047))) (node (node (lf 5973155865) (lf 136348368306206) (lf 5973155865) (lf 5973155865)) (node (lf 12416606359) (lf 918828887218683948) (lf 12416606359) (lf 12416606359)) (node (lf 1108004270018969750) (lf 1022418281220735008) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 8121147495) (lf 7010609506107596963860) (lf 8121147495) (lf 8121147495))) (node (node (lf 53328528793625) (lf 963872583764852794) (lf 53328528793625) (lf 53328528793625)) (node (lf 12685107381) (lf 9150593962542034059310) (lf 12685107381) (lf 12685107381)) (node (lf 12986944728738600517664) (lf 1022435876628267088) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3293449) (lf 8191183115727181119514) (lf 3293449) (lf 3293449)))) (node (node (node (lf 204817) (lf 3440975) (lf 6789194543922755797030) (lf 204817)) (node (lf 12550758563) (lf 1144040757645852677) (lf 12550758563) (lf 12550758563)) (node (lf 14027399367) (lf 8855446073854818779212) (lf 14027399367) (lf 14027399367)) (node (lf 136904835899561) (lf 5534689832924518449166) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5436219409) (lf 3506557) (lf 999903577189875774) (lf 5436219409)) (node (lf 11879702701) (lf 125351037091870) (lf 11879702701) (lf 11879702701)) (node (lf 101553901350691461164236816) (lf 124803965747212) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1144046262788341934) (lf 8560145012202737745934) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 12550627467) (lf 1035922479140667397) (lf 12550627467) (lf 12550627467)) (node (lf 1107989974287171734) (lf 8486511174787770613804) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 15101272265) (lf 1022431475628900388) (lf 15101272265) (lf 15101272265)) (node (lf 66528440295481) (lf 127553281785876) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 55528894275619) (lf 1008918475777507404) (lf 55528894275619) (lf 55528894275619)) (node (lf 2089151) (lf 8855355988668131672116) (lf 2089151) (lf 2089151)) (node (lf 843875) (lf 15571116136) (lf 843875) (lf 843875)) (node (lf 3227927) (lf 122056126218266) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1646737) (lf 3277151) (lf 122056931524646) (lf 1646737)) (node (lf 103915728511141) (lf 94563234840606) (lf 103915728511141) (lf 103915728511141)) (node (lf 1663171) (lf 1117015860944044110) (lf 1663171) (lf 1663171)) (node (lf 614443) (lf 8191029986742780477454) (lf 614443) (lf 614443))) (node (node (lf 12013707411) (lf 95666437472286) (lf 8560226107782356140102) (lf 12013707411)) (node (lf 3959857203) (lf 1035953265466703902) (lf 3959857203) (lf 3959857203)) (node (lf 16443449541) (lf 1022405086275698708) (lf 16443449541) (lf 16443449541)) (node (lf 1085498367650955440) (lf 9530212366) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 6241394701) (lf 1008901982968873006) (lf 6241394701) (lf 6241394701)) (node (lf 16711622837) (lf 8264952088618760306734) (lf 16711622837) (lf 16711622837)) (node (lf 794717) (lf 124806381666352) (lf 794717) (lf 794717)) (node (lf 208914994659388) (lf 91269531746326) (lf 208914994659388) (lf 208914994659388))) (node (node (lf 1368103) (lf 125353251864654) (lf 1368103) (lf 1368103)) (node (lf 855787295642878112) (lf 9371981916323250487348) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 128108474179749) (lf 8191020978444014092300) (lf 128108474179749) (lf 128108474179749)) (node (lf 3309863) (lf 101165807632416) (lf 3309863) (lf 3309863)))))) (node (node (node (node (node (lf 286727) (lf 3408175) (lf 855771896305139744) (lf 286727)) (node (lf 11342766243) (lf 131950321729614) (lf 11342766243) (lf 11342766243)) (node (lf 103366442483872) (lf 7896125300132025040954) (lf 103366442483872) (lf 103366442483872)) (node (lf 9003074083391570215076) (lf 675616916093714444) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1006739467) (lf 3473761) (lf 101166881374256) (lf 1006739467)) (node (lf 103915460010125) (lf 1080958476085461022) (lf 103915460010125) (lf 103915460010125)) (node (lf 51132458688525) (lf 1144046255204073550) (lf 51132458688525) (lf 51132458688525)) (node (lf 1941675) (lf 8191048001141289992206) (lf 1941675) (lf 1941675))) (node (node (lf 1220629) (lf 102258473943045) (lf 999907975236386886) (lf 1220629)) (node (lf 1532083) (lf 1117019159478976542) (lf 1532083) (lf 1532083)) (node (lf 14497120404) (lf 936830092997951508) (lf 14497120404) (lf 14497120404)) (node (lf 958515) (lf 7010438369321756573716) (lf 958515) (lf 958515))) (node (node (lf 6241624077) (lf 1035923580733145134) (lf 6241624077) (lf 6241624077)) (node (lf 11584834534455804051498) (lf 7527109347266800336942) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 53332690001951) (lf 936849884207251512) (lf 53332690001951) (lf 53332690001951)) (node (lf 1720444884563640414) (lf 7010609507207108591638) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1204363) (lf 3309881) (lf 8191327234213792120864) (lf 1204363)) (node (lf 3825606697) (lf 1144031962022789206) (lf 3825606697) (lf 3825606697)) (node (lf 8412634141899923931268) (lf 9371909862027747311674) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9076870067985174806694) (lf 738667310877016076) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112711552835723) (lf 3391851) (lf 7010609525898806263864) (lf 112711552835723)) (node (lf 34637770711055) (lf 98961281417246) (lf 34637770711055) (lf 34637770711055)) (node (lf 1062963875027697804) (lf 9150666047623862812768) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 893005) (lf 7674593210272011567118) (lf 893005) (lf 893005))) (node (node (lf 963853893275631750) (lf 125351036698629) (lf 15570108508) (lf 963853893275631750)) (node (lf 103916265447573) (lf 8412526040109193527340) (lf 103916265447573) (lf 103916265447573)) (node (lf 122610110881991) (lf 1022407285701640218) (lf 122610110881991) (lf 122610110881991)) (node (lf 958565) (lf 7674566191972782178324) (lf 958565) (lf 958565))) (node (node (lf 34636696870927) (lf 1026919677798285319) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548349) (lf 963865983540903982) (lf 1548349) (lf 1548349)) (node (lf 53332690051161) (lf 1044959920871243838) (lf 53332690051161) (lf 53332690051161)) (node (lf 3285391) (lf 10067083286) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1105927) (lf 3162439) (lf 7010609514903689986084) (lf 1105927)) (node (lf 3959791659) (lf 1080989263820882020) (lf 3959791659) (lf 3959791659)) (node (lf 4899528773) (lf 1008918473160114252) (lf 4899528773) (lf 4899528773)) (node (lf 136904835916005) (lf 8560181039900245147660) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 95667109314694) (lf 3408249) (lf 12617220156) (lf 95667109314694)) (node (lf 8781505959783715651750) (lf 1144016568389681182) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 44535523155985) (lf 1022405085738827788) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449927759) (lf 7010609502809062080526) (lf 7449927759) (lf 7449927759))) (node (node (lf 10805780629) (lf 783720902088310828) (lf 10805780629) (lf 10805780629)) (node (lf 16577405079) (lf 8855355984270085161004) (lf 16577405079) (lf 16577405079)) (node (lf 53332287348761) (lf 1022435873407041568) (lf 53332287348761) (lf 53332287348761)) (node (lf 17114800375) (lf 855765299235373076) (lf 17114800375) (lf 17114800375))) (node (node (lf 15100813457) (lf 1080966174076698682) (lf 15100813457) (lf 15100813457)) (node (lf 1564735) (lf 9372026949020989390894) (lf 1564735) (lf 1564735)) (node (lf 123710025179297) (lf 15235416144) (lf 123710025179297) (lf 123710025179297)) (node (lf 3244303) (lf 104463939911706) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1106053) (lf 3244369) (lf 8560118003799113007142) (lf 1106053)) (node (lf 26941055082509) (lf 1117024657037197319) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012101) (lf 9150611993433217990732) (lf 15638012101) (lf 15638012101)) (node (lf 8855486620552901755048) (lf 666610816350584846) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10805715085) (lf 3441023) (lf 8191246189211708604484) (lf 10805715085)) (node (lf 16174686383) (lf 1008923970718318622) (lf 16174686383) (lf 16174686383)) (node (lf 132505178579089) (lf 1022413881966198798) (lf 132505178579089) (lf 132505178579089)) (node (lf 13577312605488510795824) (lf 107761669537806) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 6241394715) (lf 1144008872412823596) (lf 6241394715) (lf 6241394715)) (node (lf 11511308765289616048152) (lf 9150611975841031946284) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 136904298930377) (lf 1022413883576811558) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456473) (lf 8191048005539336503318) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 88255274414894044227608580) (lf 1035940073541779532) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 17114325167) (lf 8855401024664405458996) (lf 17114325167) (lf 17114325167)) (node (lf 1859747) (lf 7305550241306580729868) (lf 1859747) (lf 1859747)) (node (lf 3490077) (lf 7674584212968361459744) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 548875) (lf 3522863) (lf 7674728328156437577760) (lf 548875)) (node (lf 127005338427555) (lf 139646903238734) (lf 127005338427555) (lf 127005338427555)) (node (lf 13624729795) (lf 8855355991966666555450) (lf 13624729795) (lf 13624729795)) (node (lf 108203214782563847118798886) (lf 8191048000041778364428) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11476770955) (lf 3391845) (lf 8191210149419573297200) (lf 11476770955)) (node (lf 8707709976289488486564) (lf 837765192095219742) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 51132458639373) (lf 9150611998930776129622) (lf 51132458639373) (lf 51132458639373)) (node (lf 1859787) (lf 6936696425724523053070) (lf 1859787) (lf 1859787))) (node (node (lf 12147925139) (lf 112159112134686) (lf 972891874896052304) (lf 12147925139)) (node (lf 12550824083) (lf 1144050653250650142) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 9932922900) (lf 1761367) (lf 1761367)) (node (lf 811059) (lf 8559964871516177481748) (lf 811059) (lf 811059))) (node (node (lf 18144022454287) (lf 1116988374160179246) (lf 18144022454287) (lf 18144022454287)) (node (lf 11584834533905444192282) (lf 8412553062806469427246) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 69825364418639) (lf 1022439173552586808) (lf 69825364418639) (lf 69825364418639)) (node (lf 14093884494345342271550) (lf 8191210135125922136086) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 1597587) (lf 3473723) (lf 122056528871456) (lf 1597587)) (node (lf 11879653543) (lf 1035951066443415557) (lf 11879653543) (lf 11879653543)) (node (lf 47834057990211) (lf 9371954898024021098554) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273498665) (lf 96766418878476) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 918828891447050372) (lf 3285391) (lf 114361557975096) (lf 918828891447050372)) (node (lf 91277957943850287122137102) (lf 1035926877187244062) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 52232238784583) (lf 9371981942711529554020) (lf 52232238784583) (lf 52232238784583)) (node (lf 16175177933) (lf 91268994875406) (lf 16175177933) (lf 16175177933))) (node (node (lf 3825410071) (lf 126452763508766) (lf 3825410071) (lf 3825410071)) (node (lf 6936804533563976614036) (lf 7527109346167288709164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 119311441649815) (lf 1022431474957811738) (lf 119311441649815) (lf 119311441649815)) (node (lf 2040053) (lf 87970862596116) (lf 2040053) (lf 2040053))) (node (node (lf 52228882882575) (lf 1116991671687872517) (lf 52228882882575) (lf 52228882882575)) (node (lf 4094124077) (lf 1116988373153202222) (lf 4094124077) (lf 4094124077)) (node (lf 53332690018337) (lf 1044959921273897028) (lf 53332690018337) (lf 53332690018337)) (node (lf 3514795) (lf 7010483408616565243930) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3342663) (lf 7674728330355460833316) (lf 581639)) (node (lf 11745468587) (lf 1144039658604183652) (lf 11745468587) (lf 11745468587)) (node (lf 5436416069) (lf 8265105227498765598796) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404873) (lf 8560226075896518934540) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288473615) (lf 3187075) (lf 8191246185913173721150) (lf 3288473615)) (node (lf 8781505959233624260750) (lf 1026932871938015262) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 62127843434513) (lf 1022418279878557708) (lf 62127843434513) (lf 62127843434513)) (node (lf 7449731119) (lf 103363622961166) (lf 7449731119) (lf 7449731119))) (node (node (lf 14563942553) (lf 918828890909671468) (lf 14563942553) (lf 14563942553)) (node (lf 16577454247) (lf 1026915279751987244) (lf 16577454247) (lf 16577454247)) (node (lf 15101272279) (lf 15235022880) (lf 15101272279) (lf 15101272279)) (node (lf 17114783975) (lf 8560181044298291658772) (lf 17114783975) (lf 17114783975))) (node (node (lf 11208532131) (lf 112159246368844) (lf 11208532131) (lf 11208532131)) (node (lf 69823216607263) (lf 8264979113515059462196) (lf 69823216607263) (lf 69823216607263)) (node (lf 1013431976446263456) (lf 15235481688) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178773) (lf 114359544709146) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1646727) (lf 3473751) (lf 855775194840023078) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 1144046255204073479) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 1663051) (lf 9150666036628746534988) (lf 1663051) (lf 1663051)) (node (lf 909421) (lf 5682272792713718054926) (lf 909421) (lf 909421))) (node (node (lf 14027071633) (lf 98965106622469) (lf 114362363281476) (lf 14027071633)) (node (lf 11879686289) (lf 1117010363385823262) (lf 11879686289) (lf 11879686289)) (node (lf 1008921229187940496) (lf 1022431474152505358) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 132507057856689) (lf 936826793993306126) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 4093861901) (lf 837765197128482862) (lf 4093861901) (lf 4093861901)) (node (lf 16711622837) (lf 9150666019036560490540) (lf 16711622837) (lf 16711622837)) (node (lf 1818826) (lf 1022431475763118118) (lf 1818826) (lf 1818826)) (node (lf 1121531563521933496) (lf 7010483406417541988374) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 99517413531813) (lf 1117004866834595916) (lf 99517413531813) (lf 99517413531813)) (node (lf 12819308721) (lf 9371954894725486215220) (lf 12819308721) (lf 12819308721)) (node (lf 107598678076773038304280612) (lf 5682263784414951669772) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3211553) (lf 6789194540624220913696) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 891800693324169248) (lf 1138821)) (node (lf 1384489) (lf 1026938371845161046) (lf 1384489) (lf 1384489)) (node (lf 97926681079912863791333380) (lf 1008908577555464250) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 135805324288167) (lf 7010483400919983849484) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 13624270987) (lf 3539301) (lf 891809489417191472) (lf 13624270987)) (node (lf 8707709976289488437388) (lf 1008901980485435422) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 114912724082829) (lf 9372026971011221946454) (lf 114912724082829) (lf 114912724082829)) (node (lf 1941613) (lf 7969714093854136991758) (lf 1941613) (lf 1941613))) (node (node (lf 47830836387863) (lf 117653515780101) (lf 999913472794525776) (lf 47830836387863)) (node (lf 31339638464533) (lf 8264925065921484406828) (lf 31339638464533) (lf 31339638464533)) (node (lf 48934106488855) (lf 1022418280549646358) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 693635712649740308) (lf 2007219) (lf 2007219))) (node (node (lf 34636831121431) (lf 918833288956182580) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399583387) (lf 9371783754641110941742) (lf 103916399583387) (lf 103916399583387)) (node (lf 12913153249393488019486) (lf 1022425979681292348) (lf 12913153249393488019486) (lf 12913153249393488019486)) (node (lf 140204243271870) (lf 8191246163922941165590) (lf 140204243271870) (lf 140204243271870)))) (node (node (node (lf 106501) (lf 3350935) (lf 6789194542823244169252) (lf 106501)) (node (lf 12416524453) (lf 1080987064931844192) (lf 12416524453) (lf 12416524453)) (node (lf 127008023060679) (lf 9371972912422530613306) (lf 127008023060679) (lf 127008023060679)) (node (lf 66528037642341) (lf 846753701934104588) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 43433863667727) (lf 3457393) (lf 855787289467928636) (lf 43433863667727)) (node (lf 97318524477583) (lf 918836583665713182) (lf 97318524477583) (lf 97318524477583)) (node (lf 100949364644900102929465414) (lf 9150666050922397696102) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906480301) (lf 8191147080333092323342) (lf 15906480301) (lf 15906480301))) (node (node (lf 5972893717) (lf 131950321729566) (lf 5972893717) (lf 5972893717)) (node (lf 9002857884217955877012) (lf 8855274919476792344620) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1108007568621101254) (lf 1022407286104293408) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 2007221) (lf 96766955749396) (lf 2007221) (lf 2007221))) (node (node (lf 86441664369572614550765582) (lf 1144013270325116980) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 4094074925) (lf 9150548926545760272430) (lf 4094074925) (lf 4094074925)) (node (lf 53332555735073) (lf 1022439174492110918) (lf 53332555735073) (lf 53332555735073)) (node (lf 3211529) (lf 90170288537626) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3490125) (lf 11006607396) (lf 1630343)) (node (lf 11745452195) (lf 1080990363466727526) (lf 11745452195) (lf 11745452195)) (node (lf 7047094345) (lf 9371909871923351961676) (lf 7047094345) (lf 7047094345)) (node (lf 132506789388489) (lf 9395994636) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 5435957261) (lf 3416479) (lf 114361960628286) (lf 5435957261)) (node (lf 11216124826914795126824) (lf 1144026463994478622) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 101553310987325458780586000) (lf 1022425976460066828) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 17114718439) (lf 7969849201842958352398) (lf 17114718439) (lf 17114718439))) (node (node (lf 3959676955) (lf 963864887317676076) (lf 3959676955) (lf 3959676955)) (node (lf 1107989974287270054) (lf 9150548925446248644652) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 123709622509769) (lf 1022420480512458788) (lf 123709622509769) (lf 123709622509769)) (node (lf 2023655) (lf 999880487445692436) (lf 2023655) (lf 2023655))) (node (node (lf 12013854883) (lf 963882479503720524) (lf 12013854883) (lf 12013854883)) (node (lf 12819325103) (lf 9371783757939645825076) (lf 12819325103) (lf 12819325103)) (node (lf 123709555343520) (lf 1859676) (lf 123709555343520) (lf 123709555343520)) (node (lf 3326229) (lf 999883785980575770) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1646725) (lf 3277145) (lf 114360350015526) (lf 1646725)) (node (lf 97318390292621) (lf 810742494416699422) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980291) (lf 1117010363385823310) (lf 13758980291) (lf 13758980291)) (node (lf 909387) (lf 7010438366023221690382) (lf 909387) (lf 909387))) (node (node (lf 1812127763) (lf 131950455947269) (lf 127556503011396) (lf 1812127763)) (node (lf 16174686353) (lf 1080987063388209182) (lf 16174686353) (lf 16174686353)) (node (lf 8855446076609772716176) (lf 1044959917650018318) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 1085498367919587504) (lf 8191327224318187470862) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 4093911061) (lf 918829990555516974) (lf 4093911061) (lf 4093911061)) (node (lf 16711622825) (lf 7527082325669036064814) (lf 16711622825) (lf 16711622825)) (node (lf 14899822746) (lf 1022418282294476848) (lf 14899822746) (lf 14899822746)) (node (lf 1121530463204868280) (lf 720658409925640214) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 8412490009117514285188) (lf 117656804573262) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12685090977) (lf 9371972909123995729972) (lf 12685090977) (lf 12685090977)) (node (lf 130307766132901) (lf 7231790286609372577804) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162407) (lf 7305739403486046912544) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 1138823) (lf 3178809) (lf 936836689597956128) (lf 1138823)) (node (lf 7046766631) (lf 1080981567239487574) (lf 7046766631) (lf 7046766631)) (node (lf 15369543875) (lf 8265105217603160948794) (lf 15369543875) (lf 15369543875)) (node (lf 9076870068535266394310) (lf 87970325725196) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3020038157) (lf 3457383) (lf 118759067680816) (lf 3020038157)) (node (lf 34637904994343) (lf 1116988373152940062) (lf 34637904994343) (lf 34637904994343)) (node (lf 130305886822541) (lf 9150612004428334268512) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194605) (lf 6936714440123032567822) (lf 7584194605) (lf 7584194605))) (node (node (lf 10256777027746147745798) (lf 123151745007621) (lf 999917870841036888) (lf 10256777027746147745798)) (node (lf 101716973740181) (lf 6862999537914772619308) (lf 101716973740181) (lf 101716973740181)) (node (lf 103367511432038939215151174) (lf 124804636835862) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 135256306630834) (lf 6789122476433113088020) (lf 135256306630834) (lf 135256306630834))) (node (node (lf 52231030448159) (lf 963869285229969460) (lf 52231030448159) (lf 52231030448159)) (node (lf 855787295844221082) (lf 8412634127599762243630) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 140202833862871) (lf 1022439173821022268) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162371) (lf 114359276273686) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1155205) (lf 3227973) (lf 96768029491236) (lf 1155205)) (node (lf 15637881001) (lf 1144037459715145824) (lf 15637881001) (lf 15637881001)) (node (lf 8486466154191170060422) (lf 9150666026733141884986) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 66527500738601) (lf 104463000387596) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 81605370723245044590043142) (lf 3391859) (lf 108864268189756) (lf 81605370723245044590043142)) (node (lf 105015105904783) (lf 1026922976333217822) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364644899552838074382) (lf 1022395190134030348) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8523751535) (lf 7305739393590442262542) (lf 8523751535) (lf 8523751535))) (node (node (lf 10268893333) (lf 136348502523934) (lf 10268893333) (lf 10268893333)) (node (lf 12819308711) (lf 7896125292435443646508) (lf 12819308711) (lf 12819308711)) (node (lf 1108007568553853078) (lf 1022420480244023328) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 8121147479) (lf 846758099980615700) (lf 8121147479) (lf 8121147479))) (node (node (lf 6509830169) (lf 963872583899070522) (lf 6509830169) (lf 6509830169)) (node (lf 12685107373) (lf 9371954891426951331886) (lf 12685107373) (lf 12685107373)) (node (lf 12986944728738600452128) (lf 124808529150032) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326217) (lf 101165404979226) (lf 3326217) (lf 3326217)))) (node (node (node (lf 335889) (lf 3457359) (lf 792724800056721446) (lf 335889)) (node (lf 12550758539) (lf 1144040758115811430) (lf 12550758539) (lf 12550758539)) (node (lf 14564270279) (lf 9150593979034708475980) (lf 14564270279) (lf 14564270279)) (node (lf 136905372803273) (lf 5903624714399380570126) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9731956877) (lf 3539325) (lf 12751437886) (lf 9731956877)) (node (lf 132503030849709) (lf 126450682937374) (lf 132503030849709) (lf 132503030849709)) (node (lf 123709085556937) (lf 1022439170599796748) (lf 123709085556937) (lf 123709085556937)) (node (lf 1974385) (lf 104463134605326) (lf 1974385) (lf 1974385))) (node (node (lf 102264984453258) (lf 1035922481221517356) (lf 102264984453258) (lf 102264984453258)) (node (lf 1107989973884518550) (lf 9150593961442522431532) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 16711950553) (lf 124805576359972) (lf 16711950553) (lf 16711950553)) (node (lf 66527500640313) (lf 5903651740395191353366) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 55528894308389) (lf 1026932874152804428) (lf 55528894308389) (lf 55528894308389)) (node (lf 17114325167) (lf 9150503893848021368884) (lf 17114325167) (lf 17114325167)) (node (lf 811075) (lf 5460875833932270125068) (lf 811075) (lf 811075)) (node (lf 3277079) (lf 127553684439066) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1384601) (lf 3318163) (lf 127554489745446) (lf 1384601)) (node (lf 97318390243469) (lf 963864884028997662) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663115) (lf 1144037459110920270) (lf 1663115) (lf 1663115)) (node (lf 13355938164704931299370) (lf 82472901722126) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 10403111059) (lf 95660598870023) (lf 114362497499206) (lf 10403111059)) (node (lf 1482931) (lf 1080989262411497502) (lf 1482931) (lf 1482931)) (node (lf 14564237461) (lf 1022407285298987028) (lf 14564237461) (lf 14564237461)) (node (lf 1085497268139327664) (lf 122055320911886) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 6241624097) (lf 1008901983103090734) (lf 6241624097) (lf 6241624097)) (node (lf 16711622825) (lf 8412526041208705155118) (lf 16711622825) (lf 16711622825)) (node (lf 761933) (lf 1022439173015715888) (lf 761933) (lf 761933)) (node (lf 208914457788476) (lf 96767089967126) (lf 208914457788476) (lf 208914457788476))) (node (node (lf 56628003282983) (lf 125353386082382) (lf 56628003282983) (lf 56628003282983)) (node (lf 104466222612656) (lf 9150666023434607001652) (lf 104466222612656) (lf 104466222612656)) (node (lf 9003074085041039229124) (lf 8559955859918876213260) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375405) (lf 7010609512704666730528) (lf 3375405) (lf 3375405)))))))
set_option maxRecDepth 524288 in
private def p38313 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d043a28c0317d217062d0856e83af17040eb51f18d1615ba0ebc609055e073c344868103ae47ec5fa91f10cd6119c3998606a3f7075c5ff869b0bba0abc0e786bb03fa18ac393860f11321ecc44688b111a617bc34d86bb0d1a1a043bd86e5074e099416891f9851e2caa8f8c2af039e1a2434087a78e6618020ebc5dd055e075c0e786bb0d1a1a2434081fd0daa1b4c5c18c0317ca47cc3c788e111ce23a43d987ab0f5a234c44e880b0c2210c45f487590e3e2acc39080b723e20ac41688675048a2cac14783a70ef5170634585810add0abe8fc8be90eb217041a587a7055e1b645fd86db18061d042ee86d517fe1aec34481fd0e3e1e1c47387ab113a183c315873317e947e63d382af0db22fec36d8c030e8217745f286bb03fa10c48fc45c18f4e0abc36c8bfb0db6300c3a085dd0daa2ffc5f286bb03fa47ec2cd8ab317da132c3c388e111ce1ecc3d58881113a1844214853d0a8206ec2e051fb8f4e0abc36c8bfb0db6300c35d81fd0e82177429f842923f318443ddc89d0f56239c3c347a7855e1b6c601861b97ca0d362ca8ab2855f26d410a861b0eae1b5c5f28c03069a0abc2c0858f0a7e2fa2157c6d718062f943688bff17061aec0fe87bb156602dc1e787a70d760ac4157824917aa1e8634683070f4147b63468249048a2f545958307077e0e723ddc1fd156602dc1e386bb07aa1eea76ac3d517a91e868f6839c869b1b5c6018be50da22ffc30d86150c122e0c0fe8343069a0d2c3d08be90e86163c76a91f7816e2aca8fac8e311a53b5635d868d1daa2f541ce91ed23e247ce1e78ab2a3e31e3c75e82aea3df22e440551ed85a63b5e1df8b2a9dab09241e582b10f1e3af640588b911d1211e06380c5004e01e409347a197ca2e0c35d868d136a26c44d989af02462acc05b83cf0b2a1e840638093074a1eee5ea824905621e9e40587ad11d21e323d0c50f1da63af476e8edb089a08ac2958ed7027a0d9c40f88250f421e9c42387bb086a019420580c9099e3b4404284631da947ae3a691e986ea1dca8f3c36900ca20948f2c8af0f75478e206843c8573015430a82b904290ce6021822d039e07e2197c32f0e2e0ce2055c03f050602aa8f0c0fd0e3d477e180839ca3bb1d6409351db85fe0d628ecc04105fe0c2c089512f8eae44ba8ebc45d09e147562e486faa3a714a438f51d1a3a24054224901ca3a3112c22a9012a39f01040a48084a39b073c0fb51cb8e6e0cca8e1c057238547262e284eea38f0154127825104294716117822d051d40368068449088e403a806d013089e40328e1c40f08754706896844108b6117425051bf84a61a528dec0fb022546ee1138362a373057c1cd91b78ada1a528dac0fb0292044a8d9c24f0d6e46c623c86948a6314c438f51af88ba13d28d6c05708c202128d5d0310dc2408a8d4c287233d469e07d8329022546968cf80ad23471adc14751a18726057a8cfc03f0155467646887f2a337233c42351998e8e465226fc4df0109465e41588d70fd1465636d83df0f2d464e1e49191816e06d28c7c37f0702021245ec46b010919c6338878111a61ecc41488bd070e19ec38846718ce219d438883871182232c416518d8abe17425b5cb6b1609462e23e843ca313238c414420786120dc4103835689e745042dd44ed89da01f42795187898646162388494a3070c1c1d291818d2615da8bfc253077e0e828adc6ab22b5453e2ed872b0d4a453a19bc301066d45f62f085fea2f71f7446187c6a2f31d6438f516f88e219fa8abc37d066544fe232876c96d732e489f8b6aa29b0c1c38f5141a26e2202656c3d507392dae5b58c3917870f341d9916496d716348ab8bc316d6234c3d988e10f1a1b348a64b6b978645bc2be913516d645043be877f0e421ca439386970d4e2fe46568c6b22ef07cc8b8c5e1084a181a8a0d1750afa44d45b591710e4e32b435a9140a2eb0e8c8b9c6930ae945c62be91350ef22dac34b86a1228232b28b7c30107322fe4394916f07721df28b7c57918d645b623c8574a2d71ca4354916c9787451c12c825317862dac366878d11c21ecc469916aa2db0edc3bd516b8afa44d28a3c307073944fe89f8cb7197216348a383cd18721d341ba81bb0afa45ac46a87a9110616f42a0915d8e5e1dc28a3ccb922ba30e48a387b311a615f48b5c3a70efa1dfc39486a917f20f045b5514791c232e42c691470f1945761d39164a29345743d988d3229220ac3d4916991ca459e3c5878d0e0219bc3bd514987121c1c8a451658b1a055c2be915d0f66234c3be87010e0e1e2c8b1c38922c323948afc8d71055457641488e107121c2c3c5515b814209c28acc2fd070d455e1e383cf17864556183915384b20e728a8c0a11cad453e0f085f2a29b0f845e1514b898616ea89fc57d227d45261c586750ef544fe65c873b0b1a44fc46987b311c21e1c8a3c6cb190544fe39187790efa1a5c35086a9195a2dac89f83b318714516233866aa27f0e9c1299141227e0e8a8a0c25322820e9c1cc83b917f21cd40f99143851e0fbc1985141874e0e7489fc30107722fe289ec7c5119e218a89dc67f11ca229e46b88a6a2731c8c353877aa26f238c47051358d520eec3bf51338f5e23aa898c0a1031144be2f186d90426189a896c40f088544ae3a9879c8ccb160c2388431096d198e33180830cc9) (ReplayFast.packedGroup 6 0x1b1c5c18bfb07ca1d3c3cb51fd8d2a15b423f847d23fa0e928f6c8d30f5f238c42c47a78bba47b204fd2650f4e1a043d78b8304b20f5c92a83bb16560b7435882c7013e2ffa92ac7af17060f5c30d92710f4e1a5c34082590efe234c3d988e1060e0e7493a8bfb04261d5c92a82c6a4eb1d04939c6c50f0d49c63d386810f5e2e0c12c89b507ae15fc5ef86af02ba2ffc04f82cf058e49be07180c2a4db065c70347a78f4e49928fec30d23f949ae3478574a4cb1ebc5c1926184b2483276bc4310c191e9e3d383a71dae49843d78b8304b248a430d89b5136215b40ae815b0b36483c5f28be90afe1a54365874317be1b5436c8bff17f61a6c92885dd0862238447387b30f56234c44e877b0c1a1c84393862917ea10942ff52619dae1e9c1d387af17060964914861b136a26c42b6815d02b6166c9078be90d2a1d0c36a8bff0d3648449284ed78f4e0e9c3d78b8304b248a430d89b513622fb42be856d02ba056c90786950d761b645fd874124423b5a3d3c7af170609648a387af0f4d47fe38b830d0a0a107401951f38af61aac0509186a37f14cc1af47af8f5e47cc5598be5016e0a644da9191072605740638edea32345cc9064eb187aa0e923d7d1f30d9a186c9308eb10f5246fc3d78ab302aa057414c861b136a2f9406380b7036a05fc1ea8ec69d6349840aa8ab323e61b3430d87e911ca4644758878ea37f49840ae89b111aa46fc932872717ea1acc35a8bdf015e2cac05083bb1c6d46fe930815b02ba48a42b691f323fe46fa3d7c7eb0f5e23ac3c652699e8e05dc80351ffa4c21a348a3839923fd46fe4d889b5241e48a48df91b916560eec85b5267860e47fa932c6970ef14646914861b0b362fb45f281bb2321498e2338084a4c326d44d887ffa2e60e8c2ba830d061e1ffa92fd1e500c9208e4618822a4bb08e4335525b816e3bfa413c87f104d49662a7853aa4af0f943cd525587ea0d5a929c71b0739494635f8786a49f1b5437d524d915219fa925c6d30f2948a630d9229224949263a88794a48f0e94922c30d061e490e3ff8576a4831a4c2b752298afe48a291fc7a911a948f626286e6a4771ecc469877aa47309641eb83a0a46f096434a5235884a1282919c7170a1148c612f815d074548be03e8081039148b6365878ca45715ec914cbdf244f11e42b748898f5e2222912c253228d32b61068caca44715e423c8bdea4431aa49088786a43f1aa43bf521d8eb214fa90dc3e32255186e30d8be917ca1644559461b8c36300c2c0875107c61e6290cc779242f1e9490ac7410d8a1e22308c5dd0c21484e2ca8be4a4231e943bf52038bc6179c10a50818f66229433f4ebd8f021eee33f88d311c6229204fc09f039e26c411681f5077e1eec04f47ff88fe1ffa656c09b02b61ffe23e80328f77073c4d8822d03ea1766129834d860e32b20e6c47b08ee00ca04fc1fd17ca027c129825916562e0c35f834d23e61e3475e9202813f2f941a6921117be1a743dd8b2b0d7e027c0e681d717ea1c9c1df908111c21ecc469857f0ef107360fe85d924222f7c34e8be5098a1eec59586bf0d0a11fc23e87ff11c21ecc45888d30dc61b9c31482d1051e0e9c0e652118f762cac5f2809f03fa1adc1a685d9236147f618780328fff26d44d887870f1a47f41e383bf00660c3c1ce47bb8ffe2f922ecc6bf0bb217842f18bf517f61d0431587ba9e6b481c47347ff9e6a2f7c1a6869f0d7e027c4da89b108f22acc906815b02ba483c34a83bb1cc2234c3d988e10f0e1e343a083cf0ffd483e2f285e7006539863598e6117e948361ea9209860e0e923ffc7ff17f547e63a1858f0f0d3cd634f8f35074e15fc3bf8ed59daa47de46d90919172215279ac34d098a1a7c35f8f350dce22c43d988e121031e341e391469e6b0b4c5c183d7228d3b5634f84c508e2028424a4eb18e862fa2730c7270ef507360e6877a90571b94407c8d511ae22ca403d1371161201635b91be8fff084c5c147f38d7e1e223d3c3d7170518ce8058f4b02ea38fa0f3c2590595075e2f086b5237d027e04f8c0303ce075c8f98b8283af08240eb41e78d021a240eb8233045a18cc35081e68f4b47d447046338d021a240eb8233045a073404f8c03241208bc35d868d0f1223843d988d30ef60e9c147836587762caa0e6c7210e4e18045fa409f83ae08b41198231045e085c03f807b03fa07341e386d317fe1a6c36b8bfb0db62e0c5f286bb0d1a26d44d889b3135e3b5455980c5016e0f245ea830723fe1e841d283a7077e0aac7588eb9237a2cac4028633013e39820f3c7a717e9073636b8bfb0da62ffc34d86db17062f9435d89af07ba3b543ff8bd5039a47e41d381e723ee0ac20f3c69b24190736848908120720aa43158365100e20843d487a510561fcc0f381e5076207341c347ff9daa1aec34689b1136626bc18391ff0f420e941d383bf212242041548b2b237a18cc4028f35013f1ecc09a87ff23ce027c13747b18f62203a906c805100e1ecc3d488d31056482e3bd8707070d48263a0820b17f5481e465889ca40b09241545203848a0b4c15447bb8f76183a453c8a70cfd47b621886109dab092476a91eca3f31a3434082d105a647e28fec74123f9480645c88a8a3ff1a3465642af85e20a3a0ebc2af03ae47f61088bfaa3f719d433e86e7053a12ea0ebc68b03ae)) (q (ReplayFast.packedGroup 6 0x26dc81ac6cd23e920a609a91e6902f0f1c022889d102e26044e088331052238c469916a902f1d3439486a9078e078481a896f05fa091c1c3882911c61cbc40b516580820114973503583c2005c038806701820dd400d804300ea40d4824821507d64b8a81ac0431d4a4bac1f59035054240fa454c3c725de011444e803f008648048b78969134a252c4ca86a10e4e0bc4124829112061a3437d916502ae268c1c584e31052265c47188a8a2df0f1c977892f078e0aa2497c729008a22744a3894d12b220cc350923a85531ca49778045113a00fc02182f105224b8c121868d0d221bec154898111fa25bc350916505fa0e1c4be882909c6238c4ba88a991a615fc3c042a98e9a011444e88a905522702454c6cd0bb61a8497a89c3125e20cc8b2882f146222e427188a913ca45bc50152f58d421ca490b5201a4020f744db5201878e0f746ffc045113a293c4b282f11bfe4b8c314920114bd4bbe033807500364bba40bc5db111a205c2f7831b0c520d843b752f38e4e1a843bd480b8bc6202a978c2f104a60a42977c74d060e4b5c10a864d25a54bb63a392d49037206c400c8b910014bae020804325d341247a0831721514b9e2af8506a5cb00fc02284e30955456602080430e620cda419c24922b1202e326874925a109d613a869485531b34022889d04920bf41c3882f106622e441c880b11da4854521864d25a24b8c0fe82d105514b8e32692298da21bda8fac77b23ea48a242fc8b910bd480635085db0e5200fc02289cb2402264412482fd070e11bc41488e3111a234c2f68781090612a44f8523ba47620a290bd2170ef548064e5899104920bf41c386c92401224e44988b910354b8601f804305be093c14852c58e624b1296fc68d0df54b16020804305fe4b1296ec1e11aad4b6e10c8d72a5b31b5412c83e1059d4b5e1ba83d506ad4b5636987969bff00fc02186f70d1a0a426fbc041007e01146ff85eb1bed4b4e39792caa5a31b4431052cf8082011428652cd8daa0b9c37b52cb86ea1d343b7489d8bc24b2a42ec89d11962172965c72d0caa17fa964c5530a6d4b1e45c8892a58b0dd419a52c38d8a18323dcc8c30f72019226dc4db251f4a3c032529580ca4a540f152c18e4e1a842ed83350666076c1d385ef0ef64afe44888cb11b14af60a18084856b0ad410a52bb90e21f6646787d8a54715a404248bf829a4a8a388c8d7117e1c4295cc4b1256f145c4fb47d191a21f4295ac47109254ace1d68b30a5632cb41d68b3a8f97205443f87caa55f03d408e52ad8ad24aae2758084a553014c02a835e9183232c46087108f8b233c3e252a786ea1dc23e0c8d10f814a960a792a381da0212950c05300aa0d6a94fc3b1075a252a94ec0ef01094a6e21889fea53315943b85297945628b40425295a33a1eda949c54d23cb01948f28876a51f4a3c3dc529188aa04ec2dc854d09ba21d643a928f9186219a3fac8c30fe929465278a51010905460a88084a51b154c29d528b85ee0bd40425289848e0ec41c5528785be4a1636a82caa5070d7c1ab80ff0286049a42ac57d10a94a062068504a4a71d3c36b879690db494c3cb4665919621b204fc665013e2f5293fd0ef0bd6415293ec88b10c149ee0a8823b11c303c404248a5907220ca332c7ad114a2cac35b8bdf0d62199460188e117be16745f684ed17ca130c88c48e18af216745f646658f5a16044528b2b0d6a2fd439386b117fe1a5c35f86650f0e238447188d324f30ecc3bd4665914a2cac3588bff0d7e1eb42c086b717be1d0c5f492790f1a238447188d30b3619942bc8beca4f31d045fd86870d020f1c1e58b830426484e16e82c69cc30b74165489f9172227a452c6970d0a0ec490988e311a6229460186651cc22f7c2bc8bed24ef16742b748a5914a484c47188d3048e0ec434b877b0e021c1c393838717ea20cc356883917fe23b43f952018cfe48044175213848e0ec441488e124ee300c55983cd070e1c2c909878aa4ef1a04938c75324cb0f743cb52558b3615ba914c8e11052488e3c491fd8e160e1a452c3cd156521661e687b3876645223d6c6850add1eae8c488d28f431b9416882c68ccb1a5c3bc877f0e4e0ec45fa86b51655027e343809e8c37235c441409f813e300c914859d17da49548fe87a10afa027c60192290b3a2fb45f292230d2e1a04559861b0f562ffc3328bdf0d662fd439387a98ef223543d4888310a9199604f8c03245216845f48be50b3a2fb4559861b08e222943d98859096e19942148bfb0e9e1eb2452d229013e300c2ce8bed1566186c4408855837616fa3d6c61f0c521b8c45887b310b212ec05b912f17051eae04f8c03245216745f68be524461a5c34085a117d2186c35886af0d5a2cac5ef8bf508e2176c393877911a6236446d87b30f561eb442c88a51122215425b86650cfe12542148bfb04c61d3c2f786290c3d488e26584c317fe1abc5ef51fd813e300c91485a117d22f942ce8bed136a178c2f28bfb088610c42be8db48f43495404f8c03245216845f48be50b3a2fb4559861b136a26c48fe8b83016e488c34a86d30dae1e4c5ff8bfb0d36132c21884bd10b21ecc45887a10dcd488e914809f18062f942ce8bed0c3626d44d8846f244615b423c87ff17be0e9c35384c30efe47b425d51fd87ca1b6c8fe5255813e300c5f286bb0d9e) (q (ReplayFast.packedGroup 6 0x48fc89b93638ef219bc3c353618c5210a430f535f88f21acc21293210b8a12829aec5410ec14d6e3d2877aa6b31b6430f535783a607d29aac40d08754d4e990930f084a11b42b5814b0a194c1e2bc931509864c1c46e53518ef61eac1c4534f8dae1d3c22f846d0c3d4d3636b874f0c4e187c119866ca69706347c85349a046406c2588e9c882f20d420b534781fe47729a2c3b90f014d0e0dd902ea683105441b8064a67f1c942f6533d919e1d8499dc86911894ce62108504a66f40a480d85171ef517fe32d85fea66b0d84198533381260302998c72f0ac61dc2997d23f118d3af62388ebca65b071c8c7532b847e199a994c7250c5a1d8a40ac8150f6d05260a48112a64f024c063530f8d664c3a992d1e102250b663db881505b14c8e0f98330a39347248945321884a141298fc11f0fb21e8a94cc77525321dc298ec4250a9e1ccc28252358d6648d298dc09301854c6607f815ea62f1d1c3ca451f8e8a23a428f88e685cb0b9417080848a3f227c33288b90a3e18a42a087748f370f7c36d879aa26306ec89853158af24c4e3538778a6231acc399930f884a45f2986c24907661e043d5838aa6170394062530981de0722983c8890b753af612483b31d794c0674e81971cfd4bc611a81faa5af08f433352c385de0bac04252af8f6e205416d52ad81c2021294cc72d0ccd4a463508780a50715143b0524d84920e3a8ffc0e3018947ee1228890a39342d43af9122a383103421f41198c5a1d8208bc11702321e7c3d151a7861e47fa8d2c04f260145be36791fa812f014404b51338bc24a627a2c30b1e893b5e27492ac91c74aa494148d7807e46922ffc5e10bfd234606d9290919f1d1476b48cb80ae4702464c5dd2265230e0bc916e917f012c95748b98bba4b0a454c6b1115122de35892f0856b015415a48af847622fa456c30725ad211e0298846915711a48e448998292469a447c08d234117b62ed85ec8c1b177430641e5807607920f1c03b03c5105e01e8416882b00f420a4419807a1062051c0370145047e025811e823b012c08e41218096048208dc04b0235042601c81088173012405c40bd809202f205dc049017502fe02480be840b01341024203809a080a20dc03d083510d602784348867013c219460f8bba183a429c8d710a5222e46b888e90d3238c44c4841915e21023fdc8af0ff51f2645787c8909722bc434483f915e212a41cc8c3107d1fe646187f88fbb230c3ee47d391861f4a40ec8391039200e41c880290af222c42b47eb91161faa3f3c88b0fcd224645c924c90ff22e445b48799196232240cc8cb103121164658890906f20dc422486b906e21e2427c83710d520f641b884e902b21fc40a47fd90fe1ff200ac8d1002920d6468883c8fcb23443f2479f919e1e7a3fbc8cf10691efe46787f68cff22b433f47bd915619fa032c7bf00c91ede3de80648f6b1edc03247a38f6a019200ac7a3002917be2ed85ee8be3176c2f845f38bb617ca8c5c05723154be602892f8a4df014493752d18bc64b42972c6af25c94a1e1279286a4af1b6c92b51dd80a6477215cc22f057102ae07480aaa3c7015c8f151f98d9647e28e6c22d239946d602091b4a37b01048de5305811a46a210ac055042910fe02b843e8887015c221443d80ae10f221dc0570875110602b8440a25b015c89641f7808607da057c03f015d02b601f80ac83b3179c0ec44118bca1042089c0410225031e02880c68c4f178c313412780a6049a062c0510189030602880c08187014406140b1807e02c2300c5e10c0118162f086048c4b178c31246238bc6188a310c5e30c41187e2f1861e83eb010c0fa41fb808607ea0fcc04303f1109e02284268c07178430146078bc2181a97dc05125f52276356889ca5c31ac4970520380aa480a714c26904ca38a2981c0b708623bb23cfc79f00294c0606e844909b5025e0608095012e1a5297fc43f0bca1c7a97ec6910e3d44ce362860e90c31b2c25d878f2266218297dc0e525f3025c06152f784b20f8416552f580a2015416452ef8e5a19543b652eb8d4a078413652e780ae14e2962c6c925471d043c752998bce1a440fc8290a40311c426184baa27f1cbc94c50739dbe0a8483945ff8e5a44fc2ff47778e961cbc2a987708eeb1dd43898776a38f175c2b392a2a2df05840ba8e0ca1ab05140a18770a06b1cbc38f4f45a55200b407f821506bd3d0e7a1817902fa37f27a1cf5702ea39521bbc74d0cc20ddc3b74dff9cc63d142588f42925f3b6c86a84b1219d205e39785630ed9019e9628066855344dc446406780ce005c03882a905ce205c970837507b624ba40bc2e70daa09641eb80c305950aa696292ef008a22744a6881725da0aa44b489a5132a26dc35087271383092446ac3cb20690aa6977894d102e2354154492f878a0ffa46ac37504c20f1497545c383c24132154d2ed25de011444e85c3130227044ac8a4f07960aa22e1c6a10e5200fc0218075125e251c17882910e9a0dd4971868d238e101437d83570372130438b87710a82172c4be857d0ef6170c30dc61b11a924be97692ef125e37fc1e583c9128137fe97689cb079e2422497d2ed25de37fc154892e902f4bbc40b894d807e010c1d388a9253e26541db894c91530bc414b4817878e4bbc022889d11521aa440b8969134a2654122872707ba) (ReplayFast.packedGroup 6 0x2e7c0f98b148a43455c2a985410d361afc5bc8bab0a42534498794d6a9ab178481a54d38e9a0dbc8ed530f8e4e1ca41d9872f078e2dd45c7936d084a4c3c35986070ed619740f6821528cd534634d94dca88f44dc3c34521878e2e1c5cd87430b0a1e1c1ba88e70cca14845bb91c58e520eb43bd45218e9a0bfca3391db022a148438290350ef61a0c3489203074e4714a684bab8d3615e498a877f0e02535435f8baa96f3455c2a985410d3653845bc94d3288e535e2be877ea9a71afc5bd8b770e8616145d5d4d722821e1a5bcd4e10aa6150434d86bf0afa1de4380872729a61e1c47488eb10fe22242dd84cb16f22eaa403c8070f0d511e18083c7074e511c8ef54e18d361ca4a6ec57d0ef1455e2be9156a9b346f48b65177a462483ca6c4b798e5e178498786290ed21b8c18084cb16f1455e2a0855329a61afc3c688eb1112535c8bb869b0efe1de42dd87270e52130426594dd22ae13fc5d586b329bf11e42505157874e1cbc286842522ae2dfaa6ecb7706022e7ca6dc5e1289553663a6871ea9af13442bc85baa2af1cbc1809156a2ef154c34d857d0efe1de438087270e5245daa6ac58507662e2a8bbc6bf0f1223ac444872f0a82534c2dd84d107660eec5c38b8f16ea2c4c35b9176a9a716142c48ba6a9a32c541d88b86a99f45b458a53b98d6a4ee2a66cb6b1945532e33080670109532627a864d0881531e08087698ed21d9c38f41e3862e078a41ec1010e3d1f3641e87cca98b04fc089873723ba476438f54c384ae083ca60c6d9058d52fe0af93ab01814f1e07a81088957199c9e3866c894712ac34284a2a97b1ad430054bb8d0e1a4c25354b9805a00a40af54b78f8220d4051841b04c217a40fd54b58ed611b4334860729271daca4994b38d5a19a2a58c4610c3210f2a57c83d0fc552b62058414a9571b5c3ce54a980fe15aaa53c0f109ed529603c856aa94703ac27a54a182360044101549f8ea61e62a4ec4610881526e3898508a93320dc3eb5497829e15aaa4ac6e12251524e3b5866a90571a6c415546785fe519aa48c7570db2084c310548f8d0a1a4c147449d892e127434a435d844600ec025812f24bd0d561ae871b06a9523627e871ea917040c38f548985fe1c7a0e9c1d303f1521e1928112865b08e401691e1065a52162fd81f8868f17f4336433d868e0cf438f548386961c7aa40c7590a7551fe3e4887ca8fb1094333547b811a02b2a3cc42528ef1ccc2865475861600ca05ec08701795166a2c87c6a8e7022c06f80c2a44744dc8c49222a8e31c7438c835aa8df1e24a36d161070d51ae04780eb015951a611a81f8905720ac3bc54678e9a0d5a931c04524c5519692f80650fbe20f408f80130865136e22a85b901b6136aa31c8790ec5518639b850aa8bf033c0668ff0a8bb022405d545b81b6034474654598fba046a799c039007a00ec79954578eae189aa2ac6cd049247d2a29c4551b85470622d91c0a8a321e4473519784fe07da252c045007e12928c9c3c90492464c8cb838aa89f1e348a085bea89b0c1c8bc544b8e9a40d2a24c7a50ef9511e3a6869120694ab695682caa88b039c058544381c20312a20c7d10fb550fe0ed915aa87b037c058543b8d9a1e3aa1cc1a11d2150de2618c52a86b089492f54338e8a1e9aa18c7230ef945d61839174a82b0c1c1f19415283150be3468796a85b0c1c1f1839ea8574aec08f5427a4be509aa14c73b0f15509e43b854aa84b1d349de54238e861e2aa10c21306bd507e353877ea83b03fc093541b9836130c60754198ea6505e1f18796a82b1a341d253d78e764f5aa09c7370e3d5046236866ca81f078439585eea81b0f3c3c5438f879a1e343c586790e160e3aa05c3cf280150261b6940785fe472aa02c70b0f1d500e1d68832a8031b343c653ff87aa0db41de8400a7c31d349f053fd877e4e029fdc6290bdd4fe63b2836106b14fde3a99194a7eb1cf446053f381da07229f8c30904294fbe33a838ca7db0dd43bb53eb8cea1e029f4c2ff06de0cc29f3c24f05254f9612782caa7c71cd438f53b78d4e4eda9f0c72f254d4f7e35086a916c94f763a3855f0ed94f6e36d83e50f394f661ca871ea6471cd499153d78ef21e943c553d5a5fa0e8a9e9c55927854f463aa871ea76b1ca435493b4a79f1a9c62e53cd8e8e1e629e5c08b00654f263548778a78f1d2431353c58e924ef29d5c3d727554f0e3a593bca68b1ca49a253c183e6450c1ce53bf8e8e4ef6398837d0ee14eee346936ea77307cc30053b78d522d1a9dac3b70f014ece1dc8c00a3f71b3c8fd53b18e6645da9d7c1f30c0d4eb616893a4a75709649b753a987724e9e394877ca74b02dc36782aca74702dc3679200a7431c8c98a539f8e62455a9cec69305254e6e1dc83b317a54e6603d807f03914e5e1dc83bb16514e56399845b084d4e4e28485070e66109a9c8c41d0a094e3e03c84f6a71b055c1c4538b86020cca9bfc58d0d9648b4261937f24014e260f993878d6a181a9c2c3d926f14e0e1dd9220a34f45b40ae91a6a703094c1ce537f833616fa26cc45704564a3c26c537d8d421c9c3bc537b812a031a9bcc25326dd4dde047919ea6eb07a4147537391ba06263f38188a6e34d942de536f877a477a9b6c647261d4dae3a786d70f294da6314861ea2a70f5c8a953678a8a16f29b2c8831102)))) (q (q (ReplayFast.packedGroup 6 0xc5c67e4d219b6e372c28b8d20aa6f0b7c37b51a589624692a99cd331ba605e40be8d0d19c254c607d952b811a483aa94c5e10bc6020403f8666a90711ac37980f109e94ee635f873b0f114bfe39a93b88697012c1a58e7ea3cb47942a44a4d8f6e209c8dd49a78d021a1c165461d862e14d60898e6c869701347578cf9009e3bb41a5861d2906013c776804d1d5e0d2c30c8f010c3a54a467c87170e660d0c19c8ec51d4a54c477c948d0a023b9ca958e6c869754a40268eaf009e3bb40298cf906a60d2c1a18ec5134e14bc29a87771df21ccc19c92ff1d4a54c478049a79d8a0134757804f1dda47047738a4d0e5e1ccc19c8ea525fe3c04a9885eb1df2269c280952ea5ff08cca994a4d809e3bb48e08ec5009a3abc97f808308be11849988ef9149a0ce4a9295358d6a45f2526cf011dce3a943028a4caa67118433455318e661cbc526875f1dce26cc281952f862e39b2a96c0f9022554a639b804d1d5e33e4a944a4d8ebe17ac5264841908221daa95c3170bd6269a29ac5350e3d1fc63f881c2aa530d4ca415527a3ba520aa92c1cf03e9548e183875706b154860fc8339047218821cec30d04ba0e72a8fc607047245f25ccc4d109962e628d3d1a722d9547635b8294a34f00741808717234e1074286951b829646f2a70c72529c1505e3a39416aa331abc273951781ce129aa8ac0e12665544e37886ed0d295446a8885950b122a5aa88ca930b1a2ea2a76c72f29d9543e369921aaa1b1bf41fd8774aa17463c04286610ee9511ea2388c4aa130c04a0953c38aa64f0a9fdc6fd03b64feaa83c42523a61412a82d35b0f0d15a6a8287750ace15a437fd28b0dfb1bfc34086fcaa0b13ac2e284e9231e1dd2a81c6af09c61bd2467c5dd119d54063699418a9ff050409354fd8ef253ee9978760a9f318343b084290a8214da3cec5a10f3953de907914ca67b1b042ee8631267953d62ce94f3a25616748f854f190d2234aa77c8db10fe1b8aa76c74d229953ae31b8760a9cf1cbca2654db842200ca9fec3dd24a54f4e20985eca78b193496553c191ce21e43b051718e6645c29d8c253077e0d329d7c73503e64d7e1e18330a677166c2b85335842a0d5a987c59b244d1f063e08810a2b345643b051778ec24cec30651498f1219e41c3514390f222d25e0c6d324912eae0aa85748f2b16743ca4ba3847207ea5d0c467084d2dfe323877296fb10c48fc858f11d2217c25b4b778ea6522258bc6bf0d3a13443714b15848e0e1a588c62905a21b9244ec4251139260e3ab871e92fb0a3c14a82ef0159232e35b93b08ed311e428fc47d084d0e6e1cd869b0a3e4bcc39383a707760ee41d987790afe1da45ba8b8d16262e1c39b916d08f2489c35b8b890b362e2c8fc88e9258e50241b682ff021e0cc40af81db014e17cc20984a88ed31b7c3c1876913060c049878737060248c40ad8b1112fa25fc58b8bbd173a0df490784790d6e0cc481a81e90e921d2c01988cb083a1042588c737060217a436f85d9162a2c6c1be855f278a0cc43ba93390472199a4c1cb7d12d625a45888b7717061ffc12984790d6e157c0ad815d234e483c34a90350e921b723b4c7270d361afc31b94db0e760c0439b87690f121e1c1e385812482477a3b4c8e911ce4b1c43c85ef0ec6076c99a451f93060e6c34d851f074e0eec1dc83b316ea2e345c78b130e6e07cc35a8607084a2e1c2bf87790e462e542af837d277a1c1638d83308a3f260c1cd869b0efe1dec2bf87210e0a1c8c3948b7f0a3e45b423c876902aa15bc5c7858122920f3454c451f973a2e8c2af837d17324f4c9e28b9b174247e4218858f0a3d1da62f0842526221acc23c93210c0e14342b7832526be1da45de4b9f975623a25bcc59b0a6d260e1cd869b13060e9c3bf877b0afe1ca41de8b7e93070e6c34d93c10afe2de43bd87210e461ca45bf8301130617841808b9f28962e8a5cfc301084a1acc9d78479246212a425080eb233d260e4c18981173e2f048b6815b22ed2de62bf83bb07722dfc5bc85d916312de65bc86b30e6a1094a7393af162d2de639a8301162a2de49fe82530d6a450aa73c73529cd2dfe5be8b7f16ee53a639994e7a6be489a9e0c39b0d361dfc3bc93a907761c8439194db06024f042ec8b171632157c1be83310eea17f428254dd83e61ad414753c186022c6c9e08bc087371a6c1cd857d22ae1dfc3bc83a707761c84391872729ba2c6c5ca8bc106024f0612986b52781539644588b2a9c718dc2f791590ec5538631b85eca9bb1c8c3948b82a2b3222c463439b87364c54380869b0af21dfc1d387290e4e1c8426886bf22ae0eec8ac896f12e62dd45c78b1306fa07cc35a832f0c0e0cc4088810f083e108c181803325860954147515987760e9c8ac94db8bb22c428acc3bb0602456458c93fd078e2a643c4858d11d6222442a51598602536a290c6b3094212a48be80eb0cba196c042439b8736148434d872f22b215f48ab87790e4e4c845c754cf852e0a4c0f48255006545665c391578afa0ecc3bf439b8a421a6c397839b0afa1de4393872916fe4c845bb4bab90fe1b921cdc69b29ae148434d83a70afa0eec3bc872722b20c04397837d06660cc40888b7922ae2de4180930f07362eac35b81f303de260c99c8085258602a4149530f8746094ca675157a7fa2eae9908b1896f3) (q (ReplayFast.packedGroup 6 0x5a0e337867528dd4ebe17f836d275d5a0632a967f8e5a4b2ab3ec0b70d9e0f3c2ca878f11d247bc42f82b10cfa12fa8dfd12f042646fa0a8c23b02a159ee11a81f4908304c42058517083221042a5567988aa03743d1567781d602c2b3ac7330c09228e41a88a2ace7117422055f188ce57c2b38c5030e3d583e3af8368a8cb1d543124005809e145ca3280050002583ab37c04b02621ee2b36c72d0c01536e02a94daacd7039498d56698bfa07e2b33c6b10df100260048414accb03a4b12566381c64ccab30c6f3294e45c433654c98a4e53242b5565f8faa04229a6d34d0cc556460c79590acbb1a04346828eacb71d2c29f48bd847a22f2b2cc09b01321a52b2bc0ef09ed580e0759602acab0c0c01956538d5e1a529cad49b0a12141c9ca853caca3056c019529d82824a72af7d5ef0829593e0718096892311c4248564d901e1b9a9afc2ff26bd592e22e843ca94b141c282873723795166a2e80f728b10b3603e94a4858b0b3434682c4ac931c2433f56478bba1af48405645849e0b744d3829291db23b43c656438e525412b20c6db07be096416583f910d9398e1e780b71cc558fe046926b011d586eb0d84a0ac7b0f7496a563b8eb214f2b1cc8db258e17cab0fc3d52c3d58ceb1981b4ac6f038498d5635828250742ba56338fd623aab18c36d23b558be015802f2c5b057c2ba562b8996588ab14c71706b1589e0739625811a467ab11c0b71de55886357823d0de6498c250561f86ea0d62b0ec69b2389440e39195049def3bdc88884b12205586e35b919f09455866368861e8a6314c49aa5617a3ba1c7a299c533024d58563568600ac27198c8b8c6b322e1584613c86948b2f16a42cb560f8fbe047ab06c49d0159582e01e844f24bd582620584470829581e22f8084ac0b120426b5603893602b2b00c75f0a9557fe2e38570abfb139c2135599862e5662afdc82706cd0a5e23695f4851b0a343438296abf3047ca578434abef0c4408455f5829e56924c1c02d042a0c2c4c155f38c2a085436a866aabe317f433455ef90821522af6c45d087557ae39981f8abd307d4a9a81f8abcf039c05655e581ce467a9f1c2ff27c551fe24d84ee8b33034425985a9017651fc2cc55e3847e0212af0c12f0456046c1b495df904e1f82aeec087019602eaaedc6550d5a1bda41ec83d024d57661a483510e3d575e22f843aabab122420a40df8116037c05655d381f2049a19dc34106761c7aae8d22728f5573e11c91acab9b135c433886310721f1420a800f0175572e280833cab9315bc04d815e928325144a08084ab8f11a42e5856aab8b023446b55c38032008404255c1802e007c04255bf907a5682adec4690a4e10eaaddc1130e5e4782adcc04f08164d02adbc23f0cd156d61938148ab670c9c8da408f811e024434a55b18a5656a2ad7c5fd084d56b615380b8aa4b08b4a9255ab896202eaa2ec1a128b955563589554ab530514a0e55a781be467aad2c03f01ce0212424c447081610cc20a883510910af6391877a85670acc15e86948147099c05155a380fe020430c866aa317118430c918a868f119c1a355a1828a14ac093559f8f6e56764138362ab371ff41025435807604c4025845928695666111836283cb08640e581e4ab2f154c397850a800b20fc92f800508651fc606c87f0ab2b13d427786af095122f607888bcab270adc10a80290181564604480b8ab1f1a442f085e71b0a02b403d80e903f20a3aac6c5171a45562e445889a9bb337342d78dd8ab03024c907552baafa54aa6c2c6912b01340635f84c516f933fe67f8d551b0a0c646804cef819a33baac0c29528d20a4a96dc29f05a931b609580f502352fce3158c6c97e317842f18bf117ea18c45f94dafab0236bc2278dc29aa3354496d8d629ae7037c6b95589808600fc14a55858d221c742f085e70e2a0a4c14795312b09560e92f875f2b0551a62f085e728d1561e06e80cf19dd561619981f8aae755cc5fd4cffab0a340c1898cfeab0b0c5418b8d56ab0720941b34d51844a087c6a84d59807a00ec6ac558188ae114c6d5529583964a52abfc0d301b63362abec01f00d202b2abdc3292a7535ce04580c09acf359c6c0821b1ae5359e114821f1acd554e22f9552aaf31f7c08e5577912220bc1c655758dc235f295dc11d25761522ab9c62b17fd55c6065925eaadf21dc2a6556da37a01aca98552d827e54b2a9dc5e10bce54ea64ecc9d193618dc6514c9d8c5a18c464e556b8bd63502ab4c12d0239559e027804b1a3155960569563804e044aab0d53124d5557e38c85e30bca10f429e4dcf9bba373c3af8d92aabb11b4334555baab616e42db8dc8aab736fc2da8dbcaab317842f3823903f1555e11c8290aaab0bcc37d55538bc61794293843eaaa3118c21352a18e321c749505531808254c2aa7cd631a1a0c5c6c8554d80ca20dc20d554b88c603ac24d84f69a67126c28248119ba635340b381792a6634cc686806b2379005600a88109983330466e81751a1533060bc817d19815526aa48d4919ba05d40b18d0b2a3634c2aa4d549198e059c0bc8cc52a363302aa4c17d02e2060c692951b19f954ce6e981672a651fc63dc87f0aa8f04ec40ac81505a9551619c82c6aa8703ac2775541842a0d6aa9fc65f0de954f62c78ada98e71654639553b846e07e2a9ccd3d1a6e) (ReplayFast.packedGroup 6 0x1ad419c57958d1a0a4abc9c4c109755e463669102a2fb1ab48be578f8d620a42bc6d4752f1711f42bb57898d965e1e3549102af0b0b7414856b3ad625acc2b757838d9616543c357818c5a2322bbfc6b105255df616e829328e64f92b7ec5dd2df95dee316940eaef31b1430848d58762091c35488d485570b4c05b82aaaeef45541ce8214aeeb09241c64c9b8c6e326a526c22714995dce23c85c0ad1b0eb4b465771849e0b74a60576f8d322242ac9c22f2b255db61e49696aed70384061576981da5d9e11782f8ac7b4f7c3bc4be18ea658f25edcbe117b55d962d0879aa8eb0c24a3a57638b825d863459248aebf4314865875f21515626349847d08fe5624019575d8d1650b25f0cbeb098a2f82badc0af2d8e02460488574aeb359dcb6f86faaeaf1d442d085c10ae21a3c23f9702a85b16842bb5231860e48c4a16875329ed5d5636d879d8ea21e72ba9c6cd0f115d463ab92d0aa7b08b410a4c7398e6164ca9e4c7398e62b9aba7c6bf0d365a62ba6c6d523655d2e35f9102ad1b5a344195449a8921e2291bc6d5246d5aa636a96a8ae931b6c91b574782ba056c9075745acb25c0aba1c7510b421e62ba0c6db23655cfe8148ef9032a3e82b9ed02d1eb205d472b519382ae464a924c5a124915cee8648ecf035e3e2ab9cc3970d295cde32286f8894b01dc022803f00e2565425250079db23e340ca9006ae6b1b5c30f5733808a010c303409781c2025ab98c24f27ca5b34a399730995b32b4b665731839e0a42b97c4e32e5b1abcb95c479094d5ca60928104ae4f1d5c1ab57258c8a52429fac5dd27e9207640e88dea5fb1d6497e57238d1e1c7a921c30324855adeb2a871e8cf719ec3878386841b00a418496b7041a074434596cc9623083c58847318e9a1cc41b78772ae431cb4b6454f782b653dab8fd2ff186d5c763a4861eae3711c444857198ff2081275ec6a70d9e3af2b8bc62929215c5602a80570c4d5c4e34982908cef19dc4c047fb84061fec3ef571182aa4982b87c1cf06b55c360e782148c1f1af4318873d0c1d5c2e3a885368cef1ad430144d389a6034c373867709295c26318873d0ec55c1e3598602a4370c1c90d569184a65a42b82c3092d6d5c0ea45815ea7d31cc49f457018d4a17b2b7fc5dd0d8e2242b7ec6c721015bee36096f4adf3084c1ab56c3a9225b0c89756f78d3218dc37156f5898a1b8aa72d4e129ca1b8ab79c043007e0a32b78c02b005e057a8d8c6af23615bbe3aa92d0addb1f9c0c5426f81421aac13756eb9e7e38dc0ba9000a0071aac4484f6d9d1e3db40d79002add306040c190009f133a647bb81af205539d6b748f89033a39d2b74c199032a3b2ab73cf031e5a06bc72f56e59c3a37840d78e02adc7094c18083c1074548f6360923ca48b460492283a2a4370f8c1d2868d2435126624c849f0d29538e34c94e2adc3023c056497d92fa023414a56df81d202c2b6ec6810d161282b6dc41329c145561f09154adb3019442784d6adaf015c21c8032846308c410a56d581d65892434c86911615b4e0a28126a983084ca6054218eae5082b68c631195d5b3e04d808d094d5b36163926f059d547ea8f866b22f95b2e10a8354a48f460492356c98c0e547c0fa56c7811a02bab62d08111615b0e11f84610cd95b0617896bf8d621bea382c7130e094dd61289374ad7b4b1c43f85ef04ca1b92b5dc2132d4e0d7c1ab802f0286049ab5cc2130eae52441ab862906c21d8a588c6d9058e2c4431051df84b2477ab5bc257041a0762b5ac6a10e4e17ba921c30524855ace23f8032ad6311f42b7480588f2201226fc4e509bd5abe35896ad84a60a3a5cfc6bf0d324ee431b8b9ead57506434696908f431b64a4882130c521e82b44c8d30cf25a22b54c24f0d621a52b53d12f29225a96230843aad4745ac3d2940aac671b342ca80b72c661e3ab50c6810e261e5ab4fc02904a225f2710c0a1076a3882b4ec3b7048a0b4c8b592eb2d37200c46f5699a6b61e22955c4e925555a5e8e287ab28054e3617e83ab27195a5617e83a91629045e0258116a997197ca6545218e5a1482002c44b0009598611e9660a9931714a6455ef88a257ba298c45b0a6156e622395b8ab0b1a0cac2533d8e8a4cf226dc13b09b544c62bd91309083112c420560f827a583aa2cc1a128b1166604485989307480c4c151038e76440aac7c6832b1d531607c94c496fb1b2c5be54b5847e52d29a9c73326a544ce3419132a53b014c94e535f86da4d7a051c0d5014556ae06895aaa7c717849f155f3846657cab17c47d2c5d54ae01f952aab27038cac95693889652b2b34c131278d078e11181e2a92711b4a4953298e7a4ca29d1c58b274557c611c95f0aba708e4b34548584725212ae3c14f2b8d51860879460ab5f04fcae9434784720d1aad3c4672b5d538634c94e09b0b1a0c6c2546786de519a467c6c7119d02f606580bca32f08d48cb545f81a2517aa2dc0dd28b54ede34d93b6a6db1cb49b653df8d364f7a990c733264123263a088c8917f04ac45f48b98e8222e215ac22f056922b63a688ac9133010444c54ab8116569a1a5c04906954e263a794aa8e6b1cd49c4535588b64d528f1c45b23c5473602191ccad230f8c8a35655860a5952b47c2df27cd5a3645288df0ef95a2e3a3924aad1346241c3568787c64bb2b42c7530f2d))) (q (ReplayFast.packedGroup 6 0x1282c3ec73b2f5a5144a75567d885259f2c3dc58d281561e63d2878cb0ef0f241c5587587961e32c39c20b06b561c62378576a7f70f0c17893fb30d147f63c6878b0cf247f2c37c3e325a961b633486fcb0d723a4a0558698d62597437d54058d9611c4448882f11d250141c3586787b60ffa9a8c3b302ae5a643859350b0cb18ac583585f86da0ffac2cc6bf0f19612631588ce9d7b15fc75e58478b16132c42a53eba2be48fc9f5838aaf6f1b548d8577f8e2e1c4cb7c46ef8dde1a52bbcc04f009a5de2902c2d12409562644f860caa330ef41cf54f18da61e5298cc6af246d30e60fe97a098531b5417386f898331cf434d863129f9303634d860f29e21de25e8c4572b3d2e462af915c8bff1cb436987470bfd2cd6049931895831afc2c987430f0d271622f843e93871674c30488798322f4461489c318721a6c2be8ac10376162c26595890b7e3034443888310fe48fcc0f937d0c5261224e1cc192efe3034357847922da489cbdb962f17a230a42be8ac10376270c4e28be10b462e44a8c90011a923a641dd80b730b22cd2a8cd399245e5464042843d028e053c0a0949b0a792e465f08bd12efe303491385a30d5e11e4614857d13862714c239399245e54645c883f7010a4b343bb814f264219a2c23cbd1185215f456081bb20595dfe5e88c29158230642c5958997a230a426186a715822154c238882a5df03ec93dc09302bd49963a58772987b0bc4bbf4c3ba88a3842618c68124c917fe35686552bb64bbc2ff86f524f61dba5c8cc1915822e4405b94431df930862ca922c97a3617c4e189c50b3616746108c3d183247e4472923f30ca0e9c1dc83bb17a22cd439b8c31181a45b435b940926be044407d81ef02be137cb674c31938627142bf931326fa1c8c6188c3b06fa5622c32d2f3186253a460686a70afe1dfac31c4b11f3d617ec2f8c3d30c30f74a4f55e388d6578ac2fcc19158216549138c0d30bb15fc892585b9dfe06547d45859ad522e42c2bc58530ab1d0c92858538e9a1dcac28c4cb0d3616ec30d8778b09f0dd43a68770b09b1cec3c3584b8c52503a300c7330c01611e2bc8853247e12448f993a926fa104cc235849a62230c2c23cb3518621cd45e854a190be12fa94ac21925291fe63ee87f92941611604380b8b0870a0cb3245cf8ae2173cc20c147237960fe9878b58894b11e42525507a44e1784a839352b07b009cc1dc07902255f269da83b703c25f2446c5839ad6a4afc9be582f8d5e60babbdc6a52ef55eae2f097aaadd305d4b74560f8456583a2ccc1a90b31469e01291a6a6a753a49a957378d5a5cdab3cc3c32cf15fb63a197ec894b4b94252577187b65dc2bbcc7412ef1503e352940ea7bb1cbc9ee583780f619b2c1ac64526215b6e96396dab0673d0c8158f2d030638723d6c59d0f5960c63a79194ae6b1d3cb9a582f89c61beab10c6af0dea588437d582d8b3a489ac10c081304160ae11a840689a70364269582985e20f0c39a81f329ba597445482552c065b02c13c07909dd60962c59306b04721fcc0f51438d3218dca759143303d608603c84f0b03f1b0426586e2b03b1af43714bc18b3e2f02c0dc249070d48f634e923cadef1b0426596f6b0334afc3bc569f85be599aac4c1f30e6a1ad4465841f26465a7c18296552b1209544be8574b02f103421355358e6654d2a9bc6b10daa54dac0ac4cb0dcd5fce2c097f2b0271afc37147c18f820b528d9c5e30db246cab9bc6d12e6d60463999311084a18a49ae8504a57704c495d57fb8e6e141428484212ff5603e284850d0aba109ac06c1cf2ba55c6e353971ab01757c4b2e580982aa45b2c03c68b0951601636682491121600ea7094eb0826150428254eb8e4a53aa624c4cb09a23122c00c58924595af639296bcafff119428657fd847e1bf2a49c23f29255fee0888084aff3104c28657f58d625fd2bfbc3af07562ca2bfac2f1051a5974147946b2d815fce2a285baafcf138cbf3518581421aac8c257f18c62233a8a5c58922955fbe2c484cb0b755fb6365858f0f1d5fae12782c8afd31a1434586f68313062441857e78d5e493a140c27305021a52bf2c47f01595f8e12796f30d621b5492792cd051e4bd411c92aaafc3138c37e57df8da2188a21bc64f0eaa1b4421b861eafbb138c2e957db8d7e1b2c5704f239e4605fc79e57d9816e165476d426f848a0b4c137575daeba4922bebd6832d315f5612497caa7a3178c9e857d3a64e3bf2be8c6d10eaa191430f57cf8d621bdabe6c2932d821bdc2359542af970e1c3d58780af3b1b44bce54e58c6e5392b5ec6372d795f2640c831a894b1abc25257c7966245ac5e757c5adae189a730c6db1cc15f0e34d8778af8308ec8e757bf80f20be2bdec14d03915eee05b8ec6af63011401f84a8acf30b74bd8536188e21b8c9b084b69623095c588479f8f3e59e2bdcc5a127115edea39966b094d5e76356979caf6b11ac27757b384925e6abd8c24f29b95c2e2d0970aa2b318dc8ac94e0a007091c2389002af5f18c430657ad8e764942bd5c5e30cc63772af3c08d2bcd5ea617e831c91270784a07889306395e9e1e78788a49f0b9c927546f87961b34124946eaf4b59640af516382ae0f348b18788af4747341aa57a185fe0db41ab579f8fda070abcec6450ded5e6e367847121015e6617382c4af2f) (q (ReplayFast.packedGroup 6 0x176c35087bb25e51c0e91d838c8ce31c3438187090e1e19c290ac24930ed32ae2f185e10cd1270690a86a718be1a8464f86a916be232c5f685e11382329c655974d177932ae1558c2d075a0bf490a86a1193e1a9c62f89c1194e32aca378741306a329290ac2ab185a0ecc65582ab185a5bb465592150d9631f290accab055630b48fa8249048e2ef45af92c511a644dc90a977119494b161558c2d048e2d7c8e292c517d9270665589c128662d7a8fad1f52d121c1ca365433855630b41d882470d3650cc472915f247e1dec38396ed070d50ce1558c2d0762091c35f869b28665a263c4870123e950ce15596ed18592706655869b055630b4a198bed2c3a0eb439488d3138244dcbba8bbca8674ebc34d8cab055630b464f8727076627045de93fb87860db416e9866a58b0aac61683b30f791e3e1558c2d07661e3a418d25304291e3e4188b5f0f1e329c46e82ab185a4bccb0e8c9f275e2fb2926d35318bd20c692682ab185a20c41238387258a1e3c653869b11ba1d4c979877b2866327a926c2ab185a0ecc3c7924d0e0e23743bd524d855630b417e8bed194e1a7c34c8b5f275e327a8a4c69b0ef5228617e91488f7b4bcc3bf8c9f0afe232c62f478f8f1e22543de8b5f249a317c3578479249e4b3427084e70c52228464f87272e02104c2ba96252b2922863c7924d18be1abc966862918fa4fec17386d511d622841558c2d2f3a32944678c8b249232ac3a0968915f14fee36586c7195660c4652524d8f7a49345af52c5adda32aa926c6ab055630b4123883111ba0ec457c98970afe1c1c3c047bd8f1e1b54b60953708d6093c35882e711ba1ef4ba691b30bc219a411c8233052251cc16447bd98be550c14983c3268a2fb23c7cbbd055630b45f08cab07961b3412488eb106249345af98af0e1e1c2c3c785810d524a243de815530e149361558c2d112a0bc4926870705f60bf45f6873706da4ebc1e18333080e327c350814726124fea926c2f10d620aac6168be119560f2c366824911d620c4926981b02aa0e9cbdd8ca5258a16042bb86930d1611e4be657bb85e25e7464f8c7d2f7645b462f57bb8bb61a8c23887bcaeeb5dc465292152ddb0f3457c46278c4e188420796a4a8671ca49f18beca3030554bba4a3b849e484a155c2ab147645d2825c23903ed38c6186825d074928ee1de8bed27622d7c8b588d3226e0aac51d9415195528ee15594333172160451cd1812419170e04780aa85570f5451c935b055646d45f685c328664ec45af8a3b22e2327c0f0904b02f23cc251dca3926b60aac8da85c3037250cc9d88a3a85574ec45af8a3926b62fb41da815528660aac62f96c7014215fc9a28e311c46237418b96ec855728e49ad8bed0e524ec45af86a9076a0aaa9adc3070e6e0db41de83309473170c0dc93b114720db49b783bd04ba5eec1fe8235317928e62e181b9060e50cc9d88a39236a0dc40fd87332a0e28eeb63863294734ec4a9285c303720c1c0ad943306ae0d54a9691dd00f2589431945c3860e056c9d8935b14720ef41fb85c32a4a0d5c1aa814123b9170e2e191711475170e51c83bd17da4d6c9cc943327622d7c64f81fb0b8528e69d88b5f077650cc8aa8a38b17b0c1c39b836d2a0e07dc1985373a6e64ed251dc15527622d7c62f80a12f760e9c1de8bed0afe28eabddd3b116be317c05096c728660eec71a535ba8664ec45af97bb28664ec45af935b07763ffa9adc3bd17da1ca49d88b5f0d520e9c155c2ab195650cc913858126b55eee62f96c70142385a51dd373268928e65de8af918fa4c9cbdd42ab97c22be4a1993b116be329cc5e8bbd077628e45f68c7d264e0aac05b83971d8d28e651d8a390e6e0ef491858bda756329c5f68259055631f2c5dcf8b032a3b3a20fc41f0a194d6e9ad98b9a45a31f2c5bc6c70f4d50ce1e3943317da1cdc180936f077a4eac5de8af9079e32ac3a9836d25fa58c4ad7938aa8674ec45af86a9078e0edc3948af9286632ac1e78bbd04b231f43658595316e0b9ca608ca50e825412c5bc729076e1aa4653916b2a0a236c3a0887f0f423292baac6bf2a0950ce63e8be1316e0f1c65382aba7622d7c183920d22d61b0457c88db23de227cc5c81fd05562ef4baa8213191650cc65242ab8d82091415558b98ea65d0c47158b78d1a5062c5ac5812a0962ce119835490db1b4c1ec886ca68b15fc3539344a4271b6c90958b1811a00cac57c24707620e1ab44c3cd0b2a1e3ab41d6832fae5a243bd58ad878e5d5464586db17c244ac653858118fa11c436084c5096e10a4218912f194962ae39b804300820cd2c54c7532495629e1ee9630a347094c1e091a2b14b3b147c281951ff9628e31688ceb1434b1cb5a589f87624a243d592f2a2ef1cfc21886c722ed4a0e39f9282adeb1b04b7a589d89c60bc4c3496c1014e02a437e868b0da257c4b0d568f8d625a3ac4dc24502ae0ebcc3b589988f2537c25484e52c49625e0ab838ca9f31cf4a7c58958d5e138ca6f58938afa624442a42bda65e0af2c48c61b26f94d9e0dd9366b11f18b445c588d874e4bca8bbc62d22ed48160fe9204af4f1b34bd356f58c6e5bd2c45c27101aa09b2c44d59d0fc1621e88d85cb205d540e3689502b10b2ae49d58a92addf1b44b77861f2cfb07f4b3e4b798e262de2c41c36d080d6206a47987f8d6e) (ReplayFast.packedGroup 6 0x2dc482586a527d230043958cff05fa0ea40838892a49b06e46b1923b022e1c6438a876ea4771a441a68c410bc232cc2f18cb90eb618b433183b31b41358e2f08cb30bc632e4348868306ea0db433181172a7630043168d631a9a07841fb83fb051e2dc2909ccf71b4e0a8c6c0479d8daa1e7282cc5e120b1475e1b883750d061a44344834d07ea1bdc37d91bf88d632aa8bcd16d08f21abc25084a909ce58925fecc0317ee18b45fe512b8d0e1a3437b459f8b3e1e6288ac6d525ed441e8838fb502e2387a883c16702fa384265eccbd1e5e05f47004cbd82f232f282cc73328993fce82c90a304ce39627f4d46311b13d1e7f48ff304ce386a730cfeb1c3e099c7fa4cbd8306387a65bd02d223216c48924cb1a05a44842dc9118994f427482a82671ca132962db85b52229327e2a9876c992b51d48bc4c8b8d4e1c8c31894ef2625321632f8661010931be88b8efb0962441a62fcef3187f12d487f4c198e4630625ffd11b221612c477f4bc58eb2298a5dec75114c52de62388b7c96df39447e781691ea5046639e811896171b2cc264a6991ca48fc533c57d26f9299635092750c56608c47449c18dae1d3cb8a486f896239ea40ec64d2e391eee1dc91488f3f0ee49d4881d06391e7635882df250e1bec05997928f1f010cae7470f8f3a1e3c2c0879f10de270438785950eb2298c2b796b1140e1eec2e74a6380a6015c29f482d9412281c019470f926e24ec437879d0b020c1c3ac882d289a5d1c387482d8f1e1e742c0886f105a270251dd3b1150d27063cf89c115ee162457049c18f3e16342ca8c7a90df1e743c7879f10b7216c2c9858f15c1216e576859518e91e7e3cf880d961a203464b479f961a1e7c654858b190d1e7e2c0879f105b1cdc2e7479f94da29c42c083d5289a5d1c92345cf8ae215bc2a785cf0a12141c399879e901b164464347ff814231c23cec78f0f3a31022e7c54f261e54b48de85cf0a7201e48eb479f8a9e4cec987851f0102116c8de8b790a111e7660d859515851e3e1ee97430b021e3c3ce879f0b2253cc644479f8f1e1e742c094f315ed1e762c5858315d91e3e3c78ae10b0e31d23c7cc7b0b0253ca332c3cf2c65151e28985171f51149605680b10d62023a291c0572c0d11ce34986872f6106de1809518822f1ffc58581bb022e11d451d4117961611d46378479022e30fc0db854708e60f642d08c850a462f1499380b71d3258d4183875313820d641fb8ec88a4711cc08b8c3f07b229945348547036e05740ad920f08ea31bc23c86db27560964ba497412d9a2ffc3598b6f239a32c40f08fe92c6e5902239c117187e2c2c2a38473197a148c29283cf178a4ec48aa93ab04b22dbc5ff93b5205a234c1fc9137298249d465b4525822e30fc2a384730a4a2f149d58bff07721e3a2a3c57d0ffd14965858523036e1ffc14c8c85264e02dc2be8ed88a47045c1ea8c3e836f06dc23acb0b0ffe06ec23a8b6f01421ffc2bd84810b4a321427684c31c96511480f44cd84be4822264d0b71c7606047a34475822e2ef2239c7ff1616162c6424189875e02840c49288822f045c65e87ff17862c2a199c5a50b06130c2769110840350b4345879c83ff0f7489541b7a2da31ba08bcc5f2ec606dc4168665105e217c8f78b0b079209243ff8a6714c6325464286cf016e4e9415881ff043602dc36787450862080408b41b7836e07fe9fe8cb6836f2c2c3ff8c852ec606dc437885f27460ccc63741b79616321412483c9191607fc10081b7101a4e9405b87ff0d9217745338a63192a1d14218811710b60ccc63784710d4e229a199cb0b079209248b6815507160e9c19941178b1612f425f84c9099a11d423981170a4a148c27d85470f3d06de5858c85016e1ffc2c586c914c61fac93e9763192a1d1421884bd097e1324266847508e6045c0db85b90a45322e5858c85016e1b241588809240e0f7cbb18c9498fb0c1c1099261284246fc1ab87a7828650723c7ccbd0f1e1e943d34c5fa7ee2f123ffc7ff055530b61d8824707962be636691f48fff270c65e8af9161616043ff8c3f17db0f340ab87b28fff4ec45348a6516de0eec5f687270e5232c45ff94e918de15fc61683bd0ffd30b65b78c6f01425b1c1de8e3697db2dbc1dd86a9138632f457c8c850d96166c64a874331692ef69d88c3e96bf0edca824af99616270c65e8af9244e61746374af98b2a321251dd22718dd27061d383b3077630fcb488b6e86671d4c1d68bff0e6e0bfcc53836d2b5e0cca3d3c77f0f4e1df23dec18f1db51e9e3948bff0e4e32c435486a716de232c637478fa45a3212385c5890b1a2b8a21fc45d087d19e617e87292f950e261e1985e85570aac61683b313820e245af86a90cf22ef457c815731360f24bb688a5313e2fb446f8c9f0e6e1dfc2bf9757249919e69fb89c087cf0ecc41788db312e1c1c3bd43df8e8a62da1c4c9c1055630b41d9878f24fa329c1ef8c5f0afe1dfc46d88d3113e46243de8bbd15f2055cc56838b07125d941f386790e1628ec64581fd042631f43d38ca487bf27041ef86db0f7a2ef21efc6b713821ef45de9741049e0f7c16e85e11cc2484ca39977d05220f0c19c47bd95f2329c1558c2d0766055cbb6921517da229446f87bc994f270434d8be1194d1eee39b868f08fe5ada387d7230aed1c362ed976e8e13))))) (q (q (q (ReplayFast.packedGroup 6 0x72c37d826119224baa634cd7718d23552648c6890d061c54699975898d3099c6674b858446089c6a94b1d871609845fe92a10636072c38c86890d221c744db83c507aa48341ac835701fe483c049881105962e149018233242520462f185e718d10e2e5fe865f063620440e5871d0bc21c541c58b69165a1a84393935b066a2cec64083c707d60f6c5388b1d151651b40ab95af261a143c2be857f16c260fc5a54c818bc6072c38c871d0bce32041ab4bf7a33610ca1c5c1cb0e2a4d7c17893b117ae10142f08bf70e4e1a841d381cb0e2a0f1c1ed8a71170a2ad4a36824902ae54b41c5882f258e4f4c28648118cbe0c6c40883112542072c38c86910e3a178c2f383d5241a4ec41ac835701fe2594a96920f2a9e024c1198215174b0b9c88a4811974a2042640c40518d30bd41738214974b0f1c1888bfd03960f1417884049023197c0e5868919fe0bc453896c11022072c65a8b970622072ca36952d2a722a840dd938d177e229427188df268a2e92408c6910d06197c0e582f1052200fc18d8c690bc20c440e585e50e2a2044a36952d2a722b1c0dd8c2f09c6603a634c6910d06197c0e582f1052200fc18892a1063617842f185e70bca500c41788a5113e237c6b28caf268a31a4053881100663204a368125119e32426b2d88d17f933fe18883c517f932d61ed82e708092ff632f92a10636072c348871d0e2a0cc41a68bfd056a0bd417882f71aca25945968b3b19fe0eb409f8da12516498c65a4d658e3a1c640e58bfd05ce0bd49018357078e1a441a6865f1aca1c5432f871d06622f5c1d88da297fb1a441a687150cbe1c7419885e10d060a3c1fe83c707b62ff46b28bf717ae2ad40ab989e9acb17848b583b711a6355c8c481e12d2a30da5fecb69165a2c7459d86a12d2d197e0e585e10bce2ff40e586890d061bdc38a865f0bc657c411c8cab196b11b4282465f996a072c38a92cb00864a8438c86890bc21a0c2f387150cbe198482595550df6021486a82b4996b010c95081cb0e2a343465a80ef029e32149654d0d8e321c543b84cb5839617842f3871525965564379904b19430f0c203482ba40651c218dc7150c524b2c18d481f8936109a2abc6a70af21dfa18dc62903961a2434186f70bc2155c65a8a4f063618a465081ca8aaf0c6c31481cb0bc620ac2ab881f197632866508dce97fb08d417881f6903f0c6c2ab862d03961c6438e85e10bc6179c38a82f505ce0bc40fb9203103e0d5c1ea83eb18860cc41d892dd17f9328615a814525421a24341928b08d21bd2538c6890d061bda415ca5f0c5a29ca40fcb730c5a2db23dfc0450bc2179423195fd231d0c6e18d85578c521a0c0e586890ded0c6e1b081cb0bc2178c168855706da0fd41788bfd23ae0c6c5b483b71b450c6e3df862d110e0c6c5b647bf96e6310c18dc3b70635155e3149462856b1c6438e85e30bce0d6415a947089ab55ac69b420584721e3c23684aa8397072ca1994d928da369c92688ad0e321c543b88b910aa630bc57d95a902ae34d20e5cca129b218a46d3875b2866155c34d85e10bc61694415846d249a364c33392d71aea085c11c93991b0601346b28d4f14e2036401d81cb02720e9c8f3836925e6135440f88db0f7e21fcc0e82049057155c650943329b24ab4a9486291b4e1d6c6868d8b0b4a07246a387270d36178c2be81bb26fa2c2446d86bd258e21fc41585ed044e16942f181c91a8e06fc0dd81c106d2250c58488250d7a582c3714ca1a9b24ab4a9485e129e6328458181c90376353aa79cda728661c645c854d99b4e518e38a92ca9b4f155c6d397aaa867155c2f085e306ea198c6d38ddc9a1b17842f1854128c650cc1ba836d0cc61a3ca6c8d0d236a15d2a6cc715020e1422a19d4f32866150438a85090e321c742f085e52a5a0d64a3883db2406020c03f94d9084d5466c0c85eca9e71504a1285e30bc2198c2a094631bb951b638c871d06b251c41ed92c4a8c7155c38a862923d6369aa19c541285b1c5428252f7aaea374a975cd651b06099c67152c58466480a956c5e10bc64a2603e807b0ccd369e2f18da70c6e18ac65d4da78bc2178cb688cb49b231b846c14d818bc2179c13e823503ed206e0f08b7086370bf4395824703c24bac40d831a99eb11942844a718bc6178433187190e2a101c2acc77108da4b5a2abc5e30e321c742f087150aae198ca94837514e20f6c5e3924d0ee20d6c236866700f603142ac80ff24d5156658681272b4215646548c87016e162c67a4a718bc617842ab866306ea1c6438e924d06ad155e2ab85e1196629b42f18cb914e20dd41b681170c5a20426b1c0ff2b0129c62f08cb30bc632e438c87150ede045c3168ddc8bdf08bc20245578bc232cc5388a6d0bc632e438c86910e3a1c540dc8d630bde0fb41fc835906ae0504926876f022e18b46e78d911b4e155c6c0807b04122f1c9099333161a0e941e48c409b031a2434892ad2405155e1fc85e319721784659862d1b02089c5358a6f0106111423492031b860a6406e82d9026a3434ad78557245d493638c85e10bc61c54331823324771dc4449c46d0ccd17be0dc8d630bc232cc348871d0e2a0d3491d8c41022e493431488930d421c9c944833103b617bc42288d907664bca944c7190d22178434185e32ab20a3c99892d6912718a42f08cb30bce) (ReplayFast.packedGroup 6 0x284a689c44b009e04ec0368217047254c4693803b23ca143c28b95af1a2536466e7844b009e04fc09d85e10bca0864233842709021ee440f955b02ce05946df8d9d1a6a357c01d88d1042e479428795af1b2123462f085e31956199c3ad86df11a1373e10c87b9027e207caad81b90d1e373c6e8d5310ae9373e6de805100ae33c46d984b10bae27ea3dfc4670bc2178c99587bf190136b66d68ce119b63374664813b0b6a08948f24ccd81b2034c6664dcd99b616d466e4d1d827604b468e4d798a2e47926b5c6e119ce12c46bc404d809e01346b54dcb9b2236d26d6c03b006e3322677c0db19dd2fe66e6958d1b712fc62f18bf11b5a35d431b8bf899f3480c38c871d06bd04fe09f8cf91a9d350611f91ce9a6b0cacaac4cf98432372c2f085e519f248bc6a08dcf084d33e667c94730d061c5434785e10bca129c69a980e9b9708646e587150a12207c67c8d359aca375c67181711a69373e347868301de545a6e5cdcb1757172c5d54dcb89fe33d434786831b56129a6dbc0e7131d36b62f1957317e1327664e82aa9b5751cc67c42af8d12178434185e30cc60abc37d4da98d3253926d3cdc3096236e26cfc5c9258935066a081c89b2b17842f186f325ad36466e485171a3d33d62f085e50e2a33d42134d8f8dbe199a6bfcd25198e05c46a44d619bba36446e34d598d121a0c37a4d41808a17842f2808100fe01ac03c814f1a82109a09fc13f24d53506bfd8715084214240a395c30225207e2f085e508c6207a690c7270d42546268ccd211a82144c28a8d189a8336cc28e8d1c9a6f0504a0e413f827e4f4a3e1c05301fe493209fc13f043217842f287150f86118c2138509093634ac67eccfd1a92060c6634d2b8b8a2eae077898f829e07223e1c13f0432353c2f085e50e2a1f0c21385090d1e1a0c2e3814f188e129a3e1c71519e91ee638a8508827f086402287190bc21a0c2f2871509fe03ec5d5813f27a61ee46a38d491a8a1f0c90795312d9e331c2138187091a119c22d8d3f1a9a350cad984b11a7a1dcc3af8c4a8f8735146a3805300ae341468a92b91a851ee607d84ff0e321a3c2f086830bc617940a391bd0f72109c25396cf1ab254c4073815f26f20f040e493ab07e24ef4c4e86631b9e28344c780b7127d1ee60a391bd0e321c742f185e7010648bc2cd941d2c620f6c1b69540827f13fc02485e10bc6179423184270902126c8f1813f1b96374466f8d4b1b6e00dc04380cb030e051c2258d9f237a56cc1958d8f1ac204f411187b90f86028c1fc8d7e827f120402487191a564b1409f8d47198e35246a1850f0a7a00dc04380cb030e112ca968d3f065656cc69b8d3d044604f43dc80650f8621ac051854b1a761d7ca418d4c9a5717246a7413f809217842f392c51a8e331c6a48d43010e032c0c3844b1a7e56cc69e813d1a5601fc09f811103f2345469b8d0d0a2e0d7465588772c023532695d2c52b6634f409e844b006e46f4a0e832b1a2a34dc28b822306ba1ee443b87c30a96028c3ad875f1a7659846a64cd5828e07225d5c58127a50866347856f175634aca168dad0432171c66a8d4097571a3c5d54d058e32014c02b853c99d701449e54367843a0d9a10ccda71a0a1a3c10c8dad0aea4b7466acda71a0a05fc0be8d9519aa56cc9509530988f039c0e442199b4e34146d593d30d1e1a0c38a8dad0aea128428280fb1aca54acaa98ceb043236a4258857d188d50d6a1a956ea8c7052ca29c4690ad550ce1e18d58993b17842f18c9c81f303e4ad053d38d1e15ba96ecd41258b051c9844d6580a2359221fc5e30bca10fa958c0e1039149362f385e5007e62c2901c22f056e480a909c1352b31475e18b8362a22b0aec9994da7820e368638a850c9b37033406c8ce69b2708cc8df4d8b8e321c54926876e9aeb18b4315811694cb16245324d6f80a201541674d698dca203c8a445598e3217842f187150ab21dba6b2c0410bce179404980fb00652f5e1dc83b317ad3566a9880692c49354e6a98db09a6734cc6a14d559aaa116422b8dbc9aab514c6e64d539b86182c6b74d339a72182c6a64ce98d421c9cb1c937c89ab13546a6481b9966206c6004b3b87760ecc59d4c91900609c226dd5c1233d0e2e23682ae863708fc8df42af847a32aa10cccd5091a36aa0e5c38b063608fc0e586df0d121a442f086830bc60dd41b68669237e3204a9d807d08c211b46ac8cff055e0d346488d571b32366c6cb804f249e1bec96283fb1ad234fc10c84db096203146744cff8d121a0c1fa86fa86370e2c18d81cb0d2233fc1b68caf1b420d346484cff8716072c348868306da0bc4657953b051d32be344868307ea1bda648cc9125610abe3488683055d32461db83b117ad32062f085e3047e119c3344bfda5c2259258eccc71a76099c69b42bd857a1d8a538c233042920462368caa8cbf01f403d8caa8717072c1c5865f0e321c7440883f306ad197e1c5865f03961a2438e85e10d06179438a8a7107da1bec37b833101de51b4a968141039260bcc074a7187164a840e587190e3a0d641ab81410d12178434185e30df61bdc23580ef0466532c334438b83962ff41c58261163a29c418883c507aa101258ec7190e3a0fac408835694e30e2c5fe865f03961a3c38e8715163a0cd464083eb14e251b407c8c912b4215ba648c6890d06)) (q (ReplayFast.packedGroup 6 0xfcc1aa47b98a021c7a3cac6d32d81167e38984d58b3a47c43ca438591d20c4cc5042b587ba167a02fc05f21d612c4873405f896a12cc8724011809a104c38a82b50022017c1c2443f8042044a1c2c2b5198603244c7405f8b961412008c8f3056a00441c286830d1e013420980c900be009c25080ac80bf051c38e85e10bce1c5402f8113087e465c1fc8330870b0ad4008838500be0fec21fd58719ce03446bd4385aaf60ad400880c90d22009c1fb83fb11ad0ad69358011027e013420985e10bc6179c15a8d45070a493402f805500ae33940678d3b232e1fec26a8d3314890e1602680fb11a10ad609f80c901a203746728d3b222a33e202fc03f0bce1794675401199c6213c665801101aa04fc69d80c919aa1ee2008c2b519c6032c09f801124060fec6724011856a0e143fd8ccb190210fc09f805d00c2017c0268ccd07f6351c69c8d331a86102c28b84352bf22134008959a999b0ad409f83fb1a29320638c8c810a790e1667180d501ae04fc6a283851af5332e42780c9131e04fc6a7484f99c6035406580d7027e0134209868f0d06178c661884f1996172c21f85c51a2a339469d8d431a92352c3fd92030a3a123c69984a918a1332e06b8dc6909f371c38c85c5109e14fa664c68f0d0612a2661c04d082650b265fc51501ee069495d4c8188ba557a479c04d11a3104c6d0438587f60ad209fc0610192013406980cd027e2344abf8cbf0ff6480c6708ccb109e335c205860b070a330cb358cc501ee06344798435295e55a2479c84f19ae0134209868f0a3a145c66f8cdb0b8a11a4aca438581a6234409f957f0ff633840668cbf2406332c4278cd70c1623cc0288d63070923ce02685e10bc6010c6408a42870b2344069813f019a32fc9018ccb2afe1fec670884f19ae182c348871d0bc633144798cd10746221c1c28cd305764c2a640c5eb199123ce46880d3027e033465f9203199655fc3fd8ce1109e335c305804d1b0233242f583eb198a17842f18cd303222bf2468c0cd1b55213e2f185e52c95207e15d80c08ff711ac6ca42198ff6046a09fcccd1b360144051c04d08261a3c38a8dd10a19013609f8219014613fc6608dd70432207c026813f0b6e371a026c13f0432028c27f8cf7009a32040268d030d06086405184ff19ea1a3c253813f19f604cc01c88f30902213c46881790f86115c6be92f71a3e08a426e804b251d320667d813f02f2374a026c0a3043201343b58c80809b340c3418219014613fc67a868f094e04fc67d8133007211942f085e31a12198c95686670aa6362c11c91c1009a341442781792c4a36346af8d711b6a098418b84492529342647986890d061bea682c13f0432028c27f88d09a0723cc09f80db01b235ea67dc219014613fc6884cf7903e3302678c44924bd23de226925e91e7086405184ff027e3304427984311e6342c0bf8d0291e704fc0bc81771b39213e10c80a309fe23cc09f47c18bc2179c6b391971aa11efe8bd8c6c814704fc38a884f0a121efc6e6817d02c605ec6988d9d2b66028c09f87bf037e070438a82190a12178c01b817d02c637246e98d8d1a6211643af822b1aca33cc024806524be21ac412854b06d60c448f1952d1b951efe38a8509027e33c401b80d302fa058c0bd8dc91a62367409d8d652b6633cc6c680490146374c22c875f04564a4a051c13f02fa1c5410c88f708c614240b18d311aca33cc043817b1b3a56cc6c680d30bc2179421384811b2a1efc69a8d7d1ae22e146af82a104ce1f040514cf1909e338a3dfc0550f7d2fe611f92628f7f364c3df8d0c91ef213c09f88f71b9205f466d48f7827e23dc06d82190bc21794341884f0d1e129c213845b08ce11140408cf52ab604ec5fc854910ee33c467b817d02ce05fc66b8cc519a2013c8de832b1b5933de66e8db5006e058c0bd804f1a62367492f95b304563632678c13f043217842f286830d1e129c213846700de0114a994bf9827e08642f085e50d06213c34784a7084e116c040868f0aea2fe4677cdb502fa335a5fcc50f0a2e5074661817d1a3d23de10c85e10bca1a0c427868f094e109c22d8467088a33d409f955b1b7a33646e18db1027600dc069804f17f223dc8f24bf9845608946c4957b1ab923de28785172b5e346a427c13f0432207c42780db01b233bc6df8d7b011602ac0bf8d98909f1c54427850891e723cc69881611a1523ce0b3817919f523466df81791a11213e4688219103e04fc9358d650f8654c402b8d052afa12044278cf717f2369c4fb484f80ae1f0c68e8d552ab623dc67888f3109e21ac26e8dbd1b62346c28b854891e7011c2f08d130c5a18d447980649a27011c2f085e3148a23d431f806499e317842f186370c62291247bc0570f8634746aa955b11ee213c435854d1b7a33c46d984b109ad23de344805700aa011c3e18d1d1aaa556c34185e31a261be46b3806511e223dc47a8d6b1aa5344e3e18d1d0bc2179c8cb98431aa2344c032817f0076355a693cd2702ce05946ce4d279a6205fc6944d139b92357ca1a8d1e91a308642f191e311a121d622a84d710ea1522468c13f1b9e17842f2821908ce109c24087b9103e344c6d88db511a201b4a9881671a59344e6e785e10bca0864233842709021ee409f881f2ab606e438c8d911a26234469787c32a6214f468d85170bae) (q (ReplayFast.packedGroup 6 0x243e4f689750e765e9c48749b18d5200d44b489b1132e1b345fe83bb2205265639187291361019e03387270e522654675cd471349019e01a8041008a019c4c48ceb2b2e1b343a6837511a6287c5c891370e8628d46aac5850f0d019e01a801b00ea019c35789750e5e23549e289b9042a22b269dcdf71be5342e1e594029a0700d44c486cd007e01149d886b7138e09241e59403105e224423784a899d700d44c4804311aa45ac4e3935b13592d7e9288a5f8f4a5f0a521c3750ee9265652389e90e5a2652518d189226e16341e691fc93eb171425149d38e6e0df43b7499580860114359860692bf1afc372493d84b20f84a6046ab808601146814641a76a4afc8a740359a6a00d223ac9f51429098e35f869b2a0900d632080350d564b3c390873708ea257c46991370e66098c673893c92bf45ac3bd83b1132924f652f8261127a1b2c23891f9137a2854123929f0e1124f652f807300e2007403a807712265a9c93a8a0288eb297c23a92cf0e421c5c38980350c821aac39d826300e6010400c804507ae454c1d3877b11b221e42838ce7024e15049fc4919a3f2239491f92cf0e421a8e2bf93128c83297c23a873b04c6010400e804500ee190436a92e11a8e256439189510a0e342c673854112aa10ec8fc917714864da44af46419ad6297c23a873b04c619044b089590c6e290c4a88ce723f22552320c03f0086093c67582dd05221a1400c80172c5911d6020804508ea51dc5254475806a1a8c2f482630902297c393847525c2258c6738a230e86010400e980f14161cdc365858f16be26c223ac26319ce288c685803514be007403a807708ea19b4505843b08e213145be935914b500d61318041007e011401a8d5513d900d61318a5f123200d46b589de806b1e0c0398071008200fc01a801d0086011403a807722e2141c25192e519ce13042e2866d148e285421d89f51cb2621c8948f5b21ea442c09980d30c8256e248cc263008200fc0228d5514be1cec48c85410a9e24f446288d329d627a4970894f22d6338c4cb493d93a6297c89b91f91399246602080450a0d098e52f8d3b04c624f439d891913b228c43148a431aa22732518cd3b1232098c49e8a5f0e7601cc038807500ee244ca4889e50c5a28c24fcc1e1076e456a48cc263127a24644fc862d0c52297c9d088d3226e35446af4d7d9aa21e949d0491993f2297c49e873b04c617a469d8d7d148635444a88579123260e439b8d8183c2266a6bec07100ea01dc970866d09ee35ee01f80451cb643dc245911c9acb0784c1c4a31948649d24fcc263127a27e46bd8a312e2e297c39d807300e201d403b8d649af7297c39d807300e201d403b862d1acb290c4898b0a94871c94020804511ce21e43b085410a0d28ae8a59141161524f669d89ed14be0aac1318a2b25c2258c2bc937d11ba1f9c49e8bc307762724b889130945727b42f480710086011403a807708ea19b427b84d124fe4472131ca431a76297c038803f0086011403b8a2b0556292c4f687330c0e351c34b86b508ea13dc1318962945735946b58a2a9acb35946b5c733259d098e35f84d11ca241548778dc50dc6121413196c492331cec02080450e464e8448c88d89acf1344a774d659a76277c52f93a111a644dc6a889fc948718a402280432cea28ac5258d3b13be4e84469913700e601c403a80771226297c93a9491148535462c48b0a9a7734ec3148d510d5e4b326b1c5890d9654126afd491140535763188a429aaf01c401f804500ee11e4aca84a29a7701d403b8d510daa34ec6558ddc9aa301dc0388d1b807e011427a84a297fb160491342bd8e460c6418b82bc94bf0104021807500ee346c69a8a7317fa29b46a98d5113e245c4527866d0e4a297c9678737136e3d7482d8319062e3fa49794d558a0e128c2e2922694bf346c69a8a730e7a524452f4d5380e601c4021804500ea01dc31486372cea29426a8cd1b17fa34d4020804528ee29cc3918a6d1aa25f0c46d887f0d3a293cb7a8a0e9aa312045368a7300e2010401f804500ea01dc2868733149e19b450784f10c6e1314876848f1c9d2ff668d86d503962ff469d89f097fb346c6a38bfd149d351e02180450e661ab43034d3b88e646c25fecd1b17fa0104022850d0e6e26dc0f08d39807e010c2bf80a11c4d34d602280411a5934be2a2873f0ec934b6397850c9a531c5c2864ceb877e33aa68ec69b0efd346e68591949a2706a40d08f789a233a6c0d28e709a1b1cdc2864d0b80820114684c7130a1934167d794391edd340e396938699f71adc1484cd3934e493a490c043008a1acc49049f594a2163c4fe4921ae66180c396866a9227334c04285810f3627d44898940923321e49ae850a9227244c2c4858f1242339c48c4cf98eb233de39b948899eb0f840af4ceb85ba5bca4faccd3010a16043cd89f519d616542c689f899d7283c2c58a3c93eb334c04285810f3627d4507859119ce289a4fac5930b2a27d4673c041008a153c2834ce385fe0db4c554cd7879a0bf41d697d699a716043cd8cd7142216043cd8cd719a62502670c05500a21a4c34582ce99af335c66dccdb123a163c48a4cdb8b2616544fb4cd780ae014c2c0921c99a7015c02985810b2248745144ccd81c65d9a665c45b302d320601b80492ae1234603d807f2ac6467a427c22f109b) (ReplayFast.packedGroup 6 0x19e43948041007e010c46784311136391c7a79053247e0c640c1878080e711cc038807709ea01ca19fc3ad2fa90a7602f847313d2019c03a807727fa2482039c045007e017c23984a313d1017e02f8473140e01c403b848109e2019c03a93fd140601cc14e8a0b0cd618c46bd429d88e6019c9fe829b003601143a38c312e410a6e021804500ea01dc35586b50cd6180a039c05f140611cc503807100ee120427880750cce27f43158d7a80bf01c403b8473090213c401a803f008601d402f8989098a01cc17c8ca7128d01ce01a847300be262426286c10d4e11c40388077090213c403386790036010c03a80730b020cfc14d88db10be21fc25b86e3085218a414e9735042a261c3059032867f0114877429b8d4e1ca43bd8779091e0a6a14ec0350086011431485eb0ced01ce01a847300be2624262807100ee12042788067003a4dac21e8073187e446a039c035002e01c40608ef280bf019c239807308ea130c51a829d078e0cfc2ce807100ee11cc24084f100ce005c01a80c1007e00740229389087a017c2458deb095e379a14ec07308e611d435386792d2e271c14e8067002e01c401a80c107b200fc0228ed10916379223ac47300e201dc24084f1002e00d40608ef300e60cfe239829d816e24da039c4c50d3a01c403b8473090213c433c80410086011439480730ef61de414d848f209e0c647a6429b808200fc0218df906323892039c4c50d3a1b3c238807100ee11cc24084f100ce005c01a80c10cf2006c03a88db11a6217c43f86e70dc618a403984b919da10a4bcd9735053608547534073898a1a74020804305460a74150979b1ada36946838d5b067e0c5c6c340678cf211cc033803500e601c403a8077132229b450786c30e521a6c4948a3d09ea132c4a589f108e24c5446d887f303e1b9c24382d308ea29cc4b289cb0d5609243868a50929700fc02284a29253019c2398a6d0cf224a446c88791295121e03380351322010c02286290c6e293c243860313e21ad491e82d312c9252e3948067008201148b28ce70a0e29cc51385411aa61cfc3b0492980ce11cc53686790f771ca43dd49198e525f0a23ac067006a264416882d312ca00fc021847492071a6cbb648d58e8e1e5a454c4cb086243fa33cc6791206005c01a80710182268c23989ad12d201dc27a962b133519e64548067136e0ad433c48a980ce1d4c4db4679933e00d44b48067136e01c400b801d00ee03044cd93fd0876240c98189aa88e722a423983bf12320e9c033807300e201d403b8be1125225941228d4714a2078446a89f1268a5a6c8ad447380ce11cc5f08d47149d11ce5f08929123222a403389cb078a092403386a1074e01cc038803f008601d403b86b105e20a44239867907922502239c0670afe11cc4f8492980ce00d45f08990915324645f08067007e010c4548965008a351c52781e11c4245e44f8491980ce2f844db4909a11638bc135903e91fb225c6ae48f9848a27e202fc05f1dc63b942578ee0916f1cdc5bb48978c6e18b452a480382d23eea19bc737066d1c2617e946e890f010c0229706890b0f2c4ca4475877e0a32033c47500ce1b7c039807100ea01dc242848109ee34d496787330cda35ec384848705551c262bc84d12231121602080451a5a11d424289d900820114283854100ce4b3c4f687330e76277c8a189cc890f18dc94b448580e201dc03386df1a3611d696787330e5e019c02080450a0e339c2a0848711a611d489b8484890f01d436f80770e5e1ccc33687370e42010401f804322925f0c3dd8187030a34ec4d24485944647e4505447591a644dc46c887900ce1e0c039807100ea01dc39d97ad29d611d2033c70919c626b4394803513121b340338485146a4c544699137090e287c33fc7431aa9121e01a898900820114acb811711fa24da242c709090a339c50f44858e12019c48c8a0689070edc35385db03c2121c8a78483276a236c40084851121120e241848f192219fa243c3b70d4e223444b88452102200c46c8271090e4ed2384cd4719c622dc03380350e1225a44a3898103c200d469c89468e1322dc671870912b2252c1dc92f311a644dc47c895523f2254247cc041008a565c4b188f911fb1cecbd3470999c60104022870919d645ac469913711fa1cec3a18a4b2b2e285247ed7a712511c261dd806701424bcc46d880100ce0914366870908e21a9c6c08270890b121413848b799c61ac403386a711fa24244a788b707062534a2a48b7807e010c45b83a7115122de4a789090d9a23f403386a72d321cec3a18741116e26f45118a1b060e178ca2548b7808200fc0218045116e565c4e4494f8e4e1ca4675490991fa019c01a89690e521ac4353803f008622dc178894d12de0a4417e82430afe5f2a47ec03512120f2c1e688fc921300d401f8043121222dc4b74909879e26c448444a58e861614a824067806a00fc021806719c625842528975132e253c57c83cb13712be66a389df0d4200d44ba803f00865a5c4dcc8b7137126c601f8043116d2076368881c92c3338c03389e9135a25840219171148e1a842ed8d02932b092457c406799c6019a487c3b123e92356022917880cf019c4ca86a9006a243c4c489ad022e1b3446a83b70e1e440a487c9b122d6234c89b80351aae4b944874d57a2d6234c89b80351aae)))) (q (q (ReplayFast.packedGroup 6 0x5aba4f2c0292e61277eb2c91b893b30b7cbf149cd8eae5aea4e5c737258127261e797d8938f1c948ac49bd8e525a324dcc72529c500160988004936f11aca6449b1807a56e24d6c01708da08f495249ab844e1fc24d2c147237a4eac0af49a384fe59924cfc0db19e126760d7812b01ea147421995789337266c805902f03663a724cdc99b21c2066c77f499b833e067476f4675a29a5c0a1c3d23f22be0bf48e28675070d26563a594129323005c0ae868b1959263600b974724d526260ab9214930f47643dc49659f4e3bf40ca902c92c33e9c0d08efc85535eb415494e09297154c25c49458daa493c173868725e921be4378a3f128a28440358069039206ec2be898c90df26244b0802500de26542c4886f130e244421389911296168c4b289750a8228ac49f49918af624424c3c98910de24ac4ca8961130e24ec53289331322265e2d192269323015c02a806d00de51944ba866c930f2624437892b0d421c9c23c8961132a162402b80550d5e128420992270b4625d449f8b0b11d24b1c2f686290c5a5f7c499486f92c226542c48057130e264423c8575133221bc4a785a3131a16cc4cd84b1202a350c4cb499b80a2339474b899788f201a4010801f2c36057c27e944c931b01444c6486f92c226544c389890996264423c8575133221bc2c480570042007c02885b7032a065c2dc894b19e63bd491686030b4614a4472923f132e1abc250948d0732057a4cbd37d149121be43785b7132d266603580690391265e02b805100a639c42588f7090df015c028805310de3e524c8c99112c226544c384cb13d601bc4c48025084e27842c4806b00d207240dd894f132e168a4c6c98d1d31265e02b805512ea25944f785410e4a25a4314862d2fbe279a4c3c99700d601a402981c9130e3e7a4cbc0511de526464b08995131200940378481084e130c4c884812afa394424790ee932301444c849959312258448a89ff14d2265a4c4c9611312265448a899d0e52265c472923f262a258c4e749978b1a015cc3d9275140a44bc4bc499592c215f44ca89610b122624028894b0b4626444cb89631331265e265858900ae258c4f597d113ce49d4472923f275126564b080510af2130c4c8c98d1ddd26264c48961132224545e189ba932325842c4805700a226442d18bfe9323178467c498d80ae4464258910893132584035806900ae01444c4898d139e24440e4857d0376264480b84b11d3126364b085e100a2014c2bc898d122a163467c85a31df63e8c0d683d521b92646035806900a2014c7cd8eef032a072480f498d92c215e44c4806b00d2130c0e4957d077a407c725817b21812626034801f0d665cac465919e930f06548114981ac76168a4b1c4792469258649289fb12c2168c4b189dd12ea0aac39d978311ca48fc4bfc7230d4525d602b80530aa625be3a5853c898f04ec09c8764816b11c426380b5097525a639d93c12f05259602b80530a0a1c4c29e496393f6015c029963b00d601b4034806f08f248d494b89250b2a15042a98963055661f451b496388f245b44b089250042007c02886af2e56128420984ff09fa01348e989632e9a057c4bf8399072a02dc1e78e631db20614763496380d2007c8cf4961924a165402b805117fd256602b80532cb525567cb84b11f3925460cd81971cf9253e02b805120423a6c2589018929b16cc810494b80ae01446374947802e0974b2848bb85fe512a19ac7370669031693e88ba818719449144095a5f6031406184f509de025436a9652926f005caf14929a45e15aa490c18d023920fe7198e5b0ebe394a219c7c9107e02ec007843291fb102c2238418912f113c01e80db02721ed242ec03701961e8a416d6030a0d1cae8e0844108be1412386c0ff111d1aae3a592c88d3f01f403d866a896f183442e84b68cf315c4c2085088cef0d549f883588c07433476c84b121a512e63978508890f005cba3871e88eb1cfc2a294ea88e71b0443f885f098a4d821d4c4710d8212da19fc2a3054241ba15eceb51d520a7c76c42b5ab16233a14ec74b0e5e327a136c69f048a0b4c136429b8752091c17e81e10e561a9446d88d911a6200440c918904e20c740b4838c82a33d040ba8e3880ef1cdc1e0833080eb1adc12a80a7052101ce987947a80e304c408e406789a2131460b405f84b20b1a022c017010a054411e876e80871ab432a966c8083005c02992bc806b193c37a401d807a122c2279340802f338c00b401b8d021a3414a40199002236c3bf401780be019c33c80350082010c00c807324a601dc00d8071002e25d44c3869b003a263439e8f5d057a416a00dc043008a1814b508602802f01dc00d8075006a019c0399253042a0a7400b407780ce01cc92984730036011403a80770cce19ac14d88d50d025c8214ed0e3054e41fa038c06700e6494c00c805f08e623f4038801d14b618ac525401d80e60074033407193ca18ac4ef401780e6005c038803501823b7400d8075006a019c0399253042a005c03880c10cf201040218ead1d4639ac14f8319062e3ae476683f51d8501ce1ee8066807f1ca419f401980ce0f742398019053a291c03393fd112e045c02f89e9003b00fc02288d50d02601a00cc473053a291c350801b002e006400e882d00ce01d403b807327fa10f43338a5508ea287c3a882b488eb) (q (ReplayFast.packedGroup 6 0x36c3b28761098e13620dbc25924c20f84670899081731cec3a08b0707aa02e43a087390e762c1c18389330e5e121a05cd3b1115a0c1c9308e31074a06dc10a8687155e5494119822f2cda2bf48958b05150a5a7454d400d85fe0cc2005c21b0ff21f1c05c800b001a086247ac4b3017d1d9e38d8a2b26221d9c9904817879650ea329c7490ca6205a458c6c52545225609e959e911b08b4b864857a2f65772428c20b0ca25d4227bc46b09ed006635383bb0afe00648ad447781f602348de806b00f200cca3d8477082121161ec93bb282d1ebe34d921130ad09c639482708be700ec01e86a10be51ea63a387708ed307b43b4479f9c12394c28b8e488f2b02340af46cf8b3a19e6397855f0cf2463202cc6a100b2296a2f8c8cf1e6a47e2249c0e905f10e0621885911dd50dfe1c0837f19ca137c2eb43c187662622156c55f27c109c601d8039075a5ea202dc59b0b99000e001895d0d520eec01b803b055a1dec46d880104e209144c28247110e23743f3803900b65c440c5405b800625741dd805b07822902156c00312ba0eec02d8a410d5200dc01d8493110e091c138880111b61dfc8ab82ac89271ca44d4872314b2000c4ae83bb00b629043548a01007a01341808995143240d43a38a5d23f2239491f877f078315f4156c57f111a28ba0ebc6b504a60f04b7181f3119625f202dc6a125e6016695f8d6c800732b402c8a2f000600ec01c805b13521ca41d682fd063a206446c91c52c3a1a9c52997e713c5016e001967914821a843938d6d108a236493c4059a762221c001803b007a00e42be8ce9148259e44d4872905fa1e7a001c985140200ec01e892d016e215c52c872303ae0bc4249879514ba000c2ca8b0b145e23a427192c70dfa18a44b485f10a824c845204003879e1b7c50080b70d9e0984001805900b6354447491ef0f52090c15682b105b65c6440947a98e4600ec01e8bc30afa221c6748a55077e357c52047958da61ebcb60449390ae296449689851402278c2498a2f274247b49d1449393c61a9c500847103ae0bc442b8a590e46261449680b70d9e00f42498a5d0e7616541e7969910c20e9c26098692d821bf4af8868b0aea4c9c773449393c61a9c5008795112a35ec8fb877883af24b442b8a5903ae294c34d8985140202dc47a849313c61ea43d7d30b006e00f4773849b1bd9124e50080b70d9e00dc01e8471092621443d784bb0b225d8c50c47a9940226143678a5310ae296401e892d03ae23d46d48a410d6a1a6c39188b1145e162c2be87a891eb280426084c50996278c6bc8a2e83af294c34d89851402297436e873b1ad623a49638d6d1482075c26588f5145d075e34d8a011ad623a49638d6d148221fc1e78595016e1b3c43086e308de18a40eb92ff110e5db44d448f594021314446d4e913c5215e4c28a01125a215c529869b11ea223426084c513c635e452e8d6b11d24b1c6b694e9148135e635b88b1930a280405b972b261e16746b98a190b223bfa446ca530d3628044c286cf116229046b6888d108a44dc45a86e30c5235ac9ee8a5c9163294c34d8a01130a1b3cb3f86290dc622c489b84d514ba35ae2ca83cf30b113563a384d491eb294c4c28a01125a02dc51784cb006e23d47288d731de523d601b803d26163b9caa58dec90af215c35096811481215e1788a01006e00f442b8d87111a21446b68a410caa22746c086fc90af23d401d803d1af2215c6b54d87a26e24b4517987b17c22972656d3b1110d22562bf89e290af280447a86b105e235e45208d6d112a215c6c386611af65b04345857f13c6129c0548017038a32b26bdc037007a13042718d7a9b0f00dc01e86fd2fc236062608d7ba56a278a6bcc2f1008619540f886fd194e341c1c087749adb00ec01e85f38e4e17ca6b5cce91481357e17894dd077226a2642c1a3025e046caef91ba802f005c6424523802e148a64ac0171929357600b92468bff005c2ff46ff802e1bfa6adc0172ff5355e00b97c49aab005c9224d53802e51d26a3c0172d6534ee00b978c9a73005c9184d35802e53da696c0172dad137e00b84de9a37005c9214d07802e4aaa681c017253933ce00b94da99e3005cb2a48bd802e22f2676c0172a1533ae00b95328ad3005c2b44ce7802e533a290c0170a410b9600b82e499cb005c9964ce3802e44ca666c017258532b600b91c6915f005c4574ca7802e3b5a64fc0172515073600b81cc9923005c8d64033802e00ca042c017010930fe00b918e986304c46bc4c0d802e1ac4a674bbd87aa057a5bbc269255d2be609789b094e70a4c12a825302bd29b671c8267209129a6bfc804c94b71c9c9484a558e765122528d8792291293e36d86d7042920c69fb883091c3005c23488e094974c040d6819b1ef5046e097811a949304c428b84b110e9291e25985a9035e135c89e95dc947b0ee49b9433389020cca51bc6a52d79134e34e84d2934b03ec4d2499f809e267a494c14f125100fe17e803e8b9f166c2e74a358e4a45da515c7332a0d289e39497c8928f02644a343a9898a0ea2511c1410391189e3458626943f1c8c6064077860201da40fc0e3103d286e15b8ccc942b0334ac84a0f8ea6629a505c0cb3089281e185972894071cdc9c549fd8e6e4d7a198c737066127e60258fa893e316845de49ed8e6e52124f4c2f1077e) (ReplayFast.packedGroup 6 0x32c7794dcb8456372a624c6df1892312e62582aa9cd746548ff40db81b639aa756c135026604ac7b54da19b3a36840cd81971cdd3aa60f78379065d3a36746911d089a43fa746c45708924432716c23504760cba709ce1301a6036c7164e139c26035c7f84e4b9c963a340658e129d4f13442658ac89d473ed474e81a11ef5274e3a689d29d2f3bcc0ca8f9e9d2b04e40968f049cd703347794c9ba8be516c7594c4b8c62326a624cc4b0c6e3122727c4210109392e06980cd1bc53926236856a9ad31a6c3918d688c8f119c2068ccb0c8e10f2723c12f1e2137467e79023031a3e7a5ccc1331ba12d0e36f8b9916862e72721c0cf1d2938a624d95a69c4f11248824e2580ae116c0424e21809239e26fec0cf01aa37826fcc0f5023d37de9aa850c9863012c6184dcd81b237326f5cfab032a3c026f2c19d032a3c326e8c13702563dd26e7c12d02763c226e6c0cf1d3923de02788f6801300f41b58821104a20d4004925e9b971164ac14c8581ee32126e4d2cd05ce269a6e2c03d2681370e2a998529b7b012c06e931e9b670c8c3dc4db18e6e0c9438f4dad9b5a420c11090429b5b088c113903a9b5736ac6d682290436419a6d6cdab20ba087c8424dab843a08ac11390629b5341a410d908686330c5418c90409b4f02845444c4b822e13442658c4a9b4b1d5429e4da19ec23ebc0ca8e829b3b36740d38191034639c26cecd05031e063473b400b8542002a674cd1119d206340c98e7c933b12d44ce4d119b3a33a46884d9d9d023d7c0d78fb29b371124257899c9b3336646cd8e570912390a6cdc48b091a43ca6ccd0ef1ca2123c88c4d959d7612c484d4d9397fe12cc2578eec94db088c113903e921324247148a6c9007200c7174d9186fa2e426c6c41d0065104620880329b1340b40c38e1e994f40b40b68f2e987f0ec412386a92415297652e84e909d6329c61f82f50809361e39b85e30eae52226c0c14d01de24da6bdc24f1af3178435a8694921f091c4874d6faee22a7a616c6a9185935b634992769ad704bc07a8315021107460e881f49abf1c5c2824d13881657522fec02701810ae6075846328fd0a060e782b900aa119c2fe91cd0502073428f4cedac4e03ec0a391bd26f21e52674c18f1a25339603f97be995b0f742024c7984660762639c16702c23d5a59ec4d11679153622a854c96d31594a63812696cf2d9c72a8dfd02da383a5b3cb671fae060c78c4b6782d205c47ab4b6581c2038c2024b5b80a601541aa4b5580aa08cc04249ab827226aa5a6cf492172060471e4b45816e21825a1cbbb098a2ea259ec4c516992cce2f581f6964f01f404182f896331d2c9464a8380ce506c615406780ce30242658c0494bf3eec7e786e11fbd29060d88f68945f1a1c3408d6e94332cf45a288cf167d28062c5858718f1278e4bf8ae515f6160c578497f98e616342c4858515b1256e7b381951d0d0afe15f92fb0d2921465ba83cf1545121e1e384028563138c2eb41f785622ccc1ea81f685632a0c158848716d11c261d587088b87411c85383171e7907de54182b116d207dc599848782ae0f3451787b283ef07dc243872316cd121e0fb8729164e519c8e6935a83ef07dc4699137090d07de0fb8b67115a47349ad8b2707724ea48a4857d16ca297c5ad448785622da45208a8283ef0ac45b4848716b615f450088e5143248fc9d4877d2c7a2c9c1d3885126b60e740fb448785622da44ad83a7077a2c9c2438b551506164c4f188e5143248fc2f1897f0f761dec5a18b650d2e138c368982f0b865caa4add1470d0e455458c8307073e0ac45b4873b12b6251c54197a711ca48fc4bf8b43083a62625b1d467239a26a25a7c3cb1379159e23e847f00650c0e18181f6802f071c0e28b4f002e159c2e586fe94bf256c2af8a5f169f071c0e28ced002e13a4a864a5f8abe256c2eb8a5d89d613a461f87750de61012404d1cd06690ac69fb8b190ea60f745f092530f2e2d945b1868d0d761a245a782b11666499c9b79415060e0e9c59393df0e52452446d889f10fe20245b383752c3e22b4a6291cd15064c9c05b8ec514b754bc75248098eb618c4307866321c60a7c37242b187ba494c5b18be116ca4fdc1588b670cc618c458c8a830792438a158c75307ba1e5c344986106ea0ac40fe835706aa1c5cadf877085630dd43a983dd0f2e2d3c35d925316c64fdc58c8a8304920f2405b82b11012481c1ef877716a929662df861b0efd28665418b6311ca48fc474889f14322d6c2438b5512fe2d0c52c8b652fe22d3a52cc95b131a28645ad848716aa2d8c23c98950d5e138c253931923822c646b983cf169e10c405b8a5587aa3b4a243c3070eb22a0c52088e5247e121a529c50508260132243c95b261e2d0c2bf86a726261dfc39083a7090e4f52520c9e3145f16545a74a0194022a0a50cca0111d62224472923f0b1a1c8c183857d0efa0e9c0dd83b90b7a2c9c2a2834d0e6e4bf45aa4a018b1a278ea05927516320b3c5b149a985fe0dbc19a45118e7e481c43c93f50c1a14443b042cf8db209641f0821324c25b3404982ce932b1d1c96a925324761dba4c8c081271d261611c823f066925f652f985692d318a40fe88c892bb5ffc284492d8aa6153c15547f9847608dc14647c781d609e426cc08f2c19131e01b80d524bd0e1e1d683868433))) (q (ReplayFast.packedGroup 6 0xc942af82950e9e158c36f866700da0e6411c8fe925ae13b4314820509fe56c41d383ed1b6646640338e1319b205f46df40679bf6019c5a18989105e227c9758a18873326341cc42958e8e4f8c14a4607b1764012192c74f0ed608142b184110a0213fc3a386df24a61e5c34086890e3e36cc19292d707fd0c9632e8607064a4d5a3a7c9d3052b1044a8d8ff0840b10440a58ff10dbe0a543b5874f0f261fe44ca86830d224ab42ac8d8b040a0a424cacff108220a5436f874f0ff2158c280874702961c7c4ca8db3051a4b5c4e08ccc9b67052c6d94995864a08e40e947f98f263fc420880fb0bc21ad44ef474f852a1dac2b185010e8e494c3cb86810d1a40cc4ca92d72aad0a5628084ff0e8e54d43b795b30e9e1e5c772957b05291d3e3fc868900361c7c19481d288234564a3986df1fe2451c208915911e637ac87a92530dae1d3c81890a721cd07460e88694a1cf02344e3919ea14f1adc4ef503188da00bca458733087645da6f5d1471fe24564a3d89c78b3a0b32208c59d22b21b7c2088469294510466f58479228e23cc16691591fe2271c3c887932262589435b84a109fa10424e3d1471bd64c447f895b10a82494c873841308ca429c5258da1138e449c81885b7223937ae8a391aa989345946f58da118923a5a6f5cdeb1bf644728d5cff1059a51ec8ac5197aa4a45c28cad3f70429463e6f59030a2ef11b49a65165a062312481151598b3a451c4948cbd997a5cf28a7c17f1e8145360c29004a29703340698deca26744cc2005147a5a63fc41ee876b228d378e06b80dd01a2378a8a3d5b12283494cc598ee0a27b0c340195133b0861012898c8052c4944a6046839502bd3a5e74b9022a22b408c886ce5102ea3d4a87ac46d0cd608e4b094fad830a41bc0b68fac994f43d46538f5902ce3c6a882c6b704f61a5209ac12b026a3e1287fd46321ef13fc2514dfd81b237f27f8d16d1fe143d6653816102f23f62653cca71f69382e0c181851c1543be0b4816b1c71439eb6e8d090f2d3eae9298ee09c873eac7bf86e11f3d326e64d8e42a15f2d541aa5077a13a41dc8578f9f1de6002e067800aa0bb0df41984ff18b3a41747f882cd0aea49ac49490e692c325847ec42bb857647fa534c71d14d20cc408950eda106297c0b38e18a1cf1a1434596e11e173c2c6c49004a18340b486381651fb14236add831f0f71011607480449fe316747f85053a1823ed47bd81a320153fc67f8905d029615ac9a790532b5e42341f583f51dc142362ce908ca1cb140482150d39c5e396c3708e50a11b3fc436f905d1322414c84685010ea6410a770d3f71dc143068608fc7032e3da2860c191269542e6037806b0ad53d767ae8f36a14f171ca4b499188d217144c8856a9ebb3d743708f52831f063c76f4ff18b3a41741668575125211fc05688c29e0b1cdc193876e9c33446485086e1224d384e70990831fe238643b580371e093a8e14196de967b3a8c59e8e89032a3da2846c6df0bc617844498d60967b063c0c68e7e918732f44614a19967a286282ec3dd20b9230e461902ca0bb1d1c3cb833f8d1615d215ec33f057a41748465083a3563fd2837c17902fe059c78a5069856e0d52190c32126ad419ea848fe2a0c718641ad505f9eee06b474c504f8f56455a005c12f00153c2e785904f1c6e058c7e04f0b82ca05fc7854c4b8afa312a404c8092f413e4e98d8ef49b1b3e4c733449f8d061a3c25043038606472a208ca690a1a127cba241cd839a3634208430386060cba82ec2a720bd4156a92935706ad3c260b58fb09c4333c48e54dfb9d4e3c242628ada949f012c7104285839e293a13ac28504e9230e4618f1702c637ea829c0832951413e0be81671c15410e3dc83231fc53c2e0bd8e0c9c0f381c0ba8f0a9a4b352469f81731a490cfe19f82bca0831e542ba503d851a404c80742958d061a4414a503b9d860d526d9cdb32b7540ce39985e109fe403c3035021a2da4056bf28574a0271a0c3488292a01f052c8f094870f714036b0d80ac9c371a149ce4e158d025e526f8d00d1c2a386c6f881871e554036806817b02ee05fc6fd500dadd605e40be8df49c370614b748e1a9c2b3854b748f2098c718dc3188c629d5b11e40564e959d2a3ab27f4c45f08813f8e0a593249fbf57442b84f97891226c27cac6b7094d3e4e0ba81791bd13dce17f8334883f1ccc20f4f7186b2354c20e8d289e9f1ccca5e4f4d861e00ca144c2892c213cf634297129e6b57acaf44f1f8d3653bc39491489e1b51a411a827d26ae1c7a771c46d24b9384e7098ee29c43013c7104ead9d5a3c0c0978f1e9e0b3c148069013201e407c70c8ff91ee6102c2478227025e4d02784cea715993c16027804b1f253bd697c85749dcb140419d4e1381b2384a771ce1301ba035470c4df3807200ec01b8df287330e6438f4da19dc62c043188afc9a0b36846824ee38c6e6192770c7530ced3b76a929535067136760ce8e6e9937036464d4d059a0a367474081ad1ebd3b5e0368d529c87390c64d49c785562b9c39f82ab138e2bca768c18d032e06647e24e9582663a52766c221044e3f8a721c0dd1c852176111822b207917ae01d85eb08a6553205ec85d0f8a02f275ac04b1d693b0e02a822f01093ae675d8fbb03423dfa525ca4b1dbe402c0ca8f909d6b01247384eb381ae) (q (ReplayFast.packedGroup 6 0x6f66208b0d07922f1a078c1bd01e217842f186df07ea1564bd58c4b1bad0ace97c82b28aa3360c76684cb18990b867a1910c81e306f41f583f501e22d9493791ff05c21542078c1bd1ea63a8c1f583f901e23e8c2958529149643946fd91149f47266c6fd90231ca205f488c45518aa21554ae048579dfa442488c84b110ad3d0e2d88f429f1306448704cb7996e3e2481185ab22353e262d485b7205d3d4e0de83f901e245b4c2184a309fe32f272fc7510f3133767c48cdd1f46065477d4e558d36593468e40f18aaa06f42348e5507d60fd4078903a9cab06f4234852b0dbe36ee91394a69b6f1c5c1ab4dab8d7e1af45844d9d83523a426c1c4d11d993586839829f05463aba6a7c1b1036639fa69dcf4b1c7e05a47e3480390063cda688cd111a76068c0d38e7e9a773a240d68f689a233b7c7c881a11f8d10d6205844708690c8611c8287064133a62bb847f1a7526562688a7a931b466c21a495b99d234444ad81991b39250e0b48a5e924322fc21987de8f9708941158dab067240da2fac0f71241107e4a19779126106f636f841f0bc617840de8d610aa6198a0dec41f009a104c36f84690aa606f46db8cc92cad06f602685e10bc61b7c6c18dd71a9e5eac114813f193a36842d581bd0af2376c4d885271b75107e36f85530f9626346db841f131e4e6434f94110eaa1ccc87293d90a1a1c7ca4583470bea057c04c82911cbd20a672881831ea5107e2b885290dbe154c3e5898d1b6e0fb44c7939900d2504487287330dbe107c28683470aea1c7c79e847f105126363e585530dbe26544c68e551e42489ca3d807b0d3e504439993d09cab15c44c6c529132a1f2c23685530dbe528c4c68f21011a3954a4687330ada19b403d900c931b14a48728ca68ccf263433349958aa61f2c7d686df0ade1a1465e850113291f2e7eb8db71fae1f2c70c908302f243b47ae888fab6603ec44784048f971f2c7eb85510a523fbc70c908321da3c843dc81791eb93fbe36f94a29fdb531465e47cb8dbe1f2a7ebcfd70aaa264470591bd01f643941de85292b913f5e7eb855526113f867088e09034638fa7ebcfd71c32434c0be9082931b2634c2d4fd78dbe1f2c7d6c52921ca32f27b6c7d91bf13d5e86f8fa7035a3bf27a7cd5306b1265627f90430eaa2652528c6bf14a139d673a8f6c98c70bfc6314ce982aa33a2500c58d140123d606888f49e9b05049584921825a2482796c69b303d213e1b8884e98fb0f8463e4f2b82564f1a790c103225137e60958df890bb089c42e4ea987863aa2789c147188d373e0998dce850b08b41424f09849e5e12772c7552ddd3b5e1e69350896f1b1c25b401d81ae007266bc72919ad322e35e8c8a9a6b057469a4d578eaa355a766cc7f098a3182742c3930809399e7f68f7d032a3aba72fc2ff078933760cc819d1cf5058e0b3816319b9395638f948b225138760428cf11309023e0478e1c8f97489c27641d98472076216ac0ef09e902fe06780bf0f960b5242bce571eb23bf47d38857117d393629f845f0879380e70181831e0537866f081831cbd392e397876e95f33ff47fa8f7b203640441138af89c9358dc2b84e418e323876882919e9c27446ca4a90a29c1738647ae818321a537ae7ad81831cb136ce6d991171caa122c8784dbf9d9a3f841118fee98c73b5c9ab49c798c6271a325cccb0c9647020b2d47302c936ce6d98e41091239326d9c48d091e43aa6c9c6810d0e0b1a62fcd532e4d07c60f88f4e82cb317c0b2816702fa383a0b2cfb302e238720b0c1611b2636cc79581651e2d36ce83781731e25364e0b08fad02ee3c220b0c1611e4241bc79f41619f5a40040b08fc098e7364c6398fb302da3cb2639cc7302f23c626c9cfd71eae05848154c678d365d2a62fce551fae058c8154c49a2fe4ddc1d24bffacca37c22b3c5670ae92fce88296d4905333c41e28e311e99201e01c88288dcf201c3734b43a3b20d62181c30303f529a67338de902d23a1250cc16d1c15075601481d511ad0e868bf937707410a5614a8fb51ef606948174295852a06340c98fa893eb441c8168e5702c63f624e3cbf318cd2656236951f0cc5264670c90d302e2297a192c32521f526360ce81991cfd1046208902a9313364c62f8bfe905f1c5c1ad47f98ff2453c79747f982f245323a7c0d101ba3aea35ccf5d1c3205b452f46679ef640bc0d78e9c80cf019cc30415182a2401232ecdfd1c951816c1986051f12066470346058c0a06740cc81791cb91816b7281832dcd104680b84b51d310e66229844d21d10c9625a8eee852b3da40cc8fdc840b3f647ac81691cad019e36f8ff10822052c07d8067040a044c27f82950b3a13fc04682cd28c615b480642958e8e157c2b194a3093e54243ca420580ce10448a384ff13ea43fa033c0671fe208144e3931a840b104436f806713223fc40a595b10b3a15ac724934f125208142f08c48840b3fc420880670b3a24a40a5856b269e392428084ff0dbe2644ad882050c0a3122102c4110ea6140480740679fe2104407d814b0e8e019c39781132afa54acb638563008a36cc846900f00ee523c82040678dbe08147f88411052a1ae4192879301f6019c2f189de80cf10447f883250e9e0a542b186df0cce08e43c9876b040a140407d814b0d72019c53489de80cf3fc420887470a02) (ReplayFast.packedGroup 6 0x47de12c87a085971b6416550df997a546c4fa4257a3ee437a107c257041d49fe72b90c703023d6293ece3f21be060c7a54d698e461d823fec73b0e8630923d2c73b0e11133e3509102895b2c2c3d29430885b1cecba940c3810a327c06142038bba1a6c39186310e7a45246b488db11b2227c43f88790c1e183437197090ec2086c21684cf095a04f43db88910ffa09241258202a4f3234c89b927511b621fc44f87410c1a12bcc0952778e9236423f9c3b30d361fcc242926f91ca48fc1cd525d8756205a5e6c3b907662f328bec73322f923061698d68850b0a1419a45df8bbe13e44604105821e0412434c8690dc51dc638d8770846308c41af524d8c6e503a923c47f08fa33840195245a18a3e2c28a90c888e71a7423944b7886212da921c1db22e13b863a192f30d42236c46c9505113e21e477052418eae084cbd0523b8da21d5c327966708ba5862918c6d505ce576a914c1fd07bd4876979877b0d5207da770c62d1dc2623a908c6311ad122e634d87230d7e4524a8288db11b2227c43c863111723b86289876096ff1d243968b7e8a4b1b6c02f408f8a4a1ac4141808f1dc23ff2907c72329f650c26ffc1791bfd482e4c18354a4074ec4b1251f7a01642ec0b3817902fa3f1c7a58e3f2b6644ca419c6d505be5afa40bc3cb102e20ca290c4250a4144a671c9129218d1fe61ba8b5a82ef1fe40bb90c6a3eb3f0c8028167218d36ee2348dbaa0c30a8c1539060a10b1a1434586f4a08b1c6c3b7485da2da595a3e5c85d0f964114110908492873d744a190d2a3e315fc62e51eda1be3e9c85990a1190a3f628e3c0270786044a886c6850d1611e4b70418da21a06348044f5fa0863ebc0d88f5ea3832d6c7a751bb81965162794cdcf17323ca28dcc21d044e41928d6d14b01963a728d5c2f12f9d404e23095a316a91f2e11487ca9b63404c6d8828ca2ff08dc1aa41f1999607c47125177846e07d2753c08100f213d22accea70ab145962f087332915068e8b28fc5034639f26bdcd7b049e55125bbc22716ed195e32c865701093e267c4902ea2cb069c7e251618d0a1a2c37c510d831a44327e2cedb1f8a06847c7511d8a0e118c9c950e9a1ae16cc86f482f8e9a20bc3b8506f88ce2d523ded06f03221ef2837cfc503363a1a0c6c18d1da23d9c0cf8f60a0bf1a6c9e75043834a06ac7b750419f6a3a740d3900a831b06440c68f8ea02f43840cb8fa89fe33794734451f9986147a68dd3910065147e28f85a321d12f6e1298c3c96c33b6c7c781952011147e28f90408f8f346c8e5451fa086168c28f856f244e3fc48828c3f2192446c54183ad17b5147e0aa85a3208615bc34587c71fe241bc2b78c3f244e5ac428f8b6105553fc639b8c8d8a1231fe07d95c8987f25fc6468afb0b2231fa28fc68b0d0a407428f95512a7d2d8688e8b61223a405c61f8ff08f8f15bc91387c6a00f239c43c88e9258e600a598c3bb07662cc273dce7b20be401a8acc79502f52f3e1d983b9179d1f1e17887c6a29f0db48a6c1e90019451e1b697a3001931865288c60a2630ecc242512982fa4012617c57f18c12d865b08c2e987f0f3461f511f957a2bec5408c2d152d447688e83b7256544765e783b116490ff613f83fc987f1cec61f51178e520bf43814f6b826204f47b54f83827204b47c15115a2423e9c28b9108a21b3ecc0d18f789b1345b4bad417b9b1205ec0bf8e5682ef1fe481681771eb1441e3899628876b5fdc59b83b517a5441623c84eca1ff16dc0da50f981f64ec43ca50f581d651ea878d48f0ae93d0e03e98368aa315447a146278e92189a875c3b1158d2d961098354837b2d940de44ab889a43e20ecc1d90955372e09e8dca9eeb04bc7ba50e9a4820d32873d3bd0e364e7a625c6a91895083e10782c8a14f0dcc1b88084963f0eec58f506f8d5a1cccbd280fb0a11410e2d1901ea0631c8c9eb502b8d0e0b22812c73b288e1d8a3e3c6b10d1611f4a478e1b0a4a1f1c03c96672b4e141428387130e6e0cb408945b18e6e1422273c4e70b6113de94484f6996315446544ca5994a32c280fd031208540763978504929b1a9c88145b1929a41bc2d785b1221d2536812902b0b5a407a273d01d1299138627384e1010942360409826a0e70944019506fa22e16e488f5043a05a44842d79124a083168c2b8503b867a614a81bc0fb2f49329665290290b66408a4a6d03b129a409a818d031206d40762d385ab0b52407281dc5b50b6e444281bd02f0b6a448a818c5a70b5640a280bca812f122b6a808ce9b035a3de2800cae523e62a2a7fec6850d161bea7bbc7232619381e7038f7685770aec98586fa9dc309ecaa184970d2936366c68e988bdf0f749298ee10bde0d527a1cc710986321a5b2cf43079a2d92590c31704ce2c827f7cf5330d92fbe026848f09123362157c6890d060abc37a409581ca02525b0cbef1fde2d827ebc6a91fad3fc65989789182d30fe3c588e522be48fcbe38387187e2c927f7c7230d520bf47ebc2470e0539ee73d8197032a3b6273dcf8d033639ea7d6ce7f05423df27d1c2170ced3d4e23684690df923b60268453088e36e2179c3c913790ba645288ec85c70b8c174808485db0bb417980849e872b0c1e58a9c9d9b15f49d44d838afa16f430d93a8902f458440b4c4b8d4207da5b2c3cf1725156656984c315c1)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c220f1c1e30f2a040c01080072c4e039c4c78a232bce52e42b696f1245e4e642339585092e0a2436892f8892f001c0f196270f2a4e64233810301ce263c51195e729725bc4917965d092d1c36a4d8f70892f46ac2d192f90eb2418c6d244678f2a00840738a23011a5bc41f6930083c7078c384927e83c7078c1e243998dfa1b4433442c1a45e4e64681835883c7001c38481e30d6248bc9cc96bf221a1bf436882912be219a42fd850c83c71c240f1927e848332542d141e3800e48bc9cc8d030ada338cb5483ed0b463cec1f6930900d648bc9cc8d0319c61ac4b7896591e9d04869c984670a0d023e8b680de800f1c2465e87f50e1202340478007294611a44164007811e1fd420284070e1251cc64d870d1d2a1e540108f21011a15b4b7885a311e628541e28261050e3ca495e812128f64e5407885290a4e52348b28f331e861f2c746800682430a1c054896303c6048436e8e4130e5048636c82c10481023e3fa8405080e168c3848b332daa0984075930521ea1abc24082b90dbe1e54010870d28e65bc428788f3142a023c24b84e10dd2085c95e8dcd257a3ccc74a82db15f2001c40983990fba3c3c8c7812096671e54016870d1e425bc42d186fd078a2cccb608f530a5257cc1ad47f58e12329a0f1d6dd0152393a024c7d11ad5001e16d92af10261fd40278049000e3afc0f18e649c4f14ac8094c6188ae11547134a158aaa054a384d52d142a3e7c38481553082546c8de96f101f6057c0498099080e101404083c70b02168c8468b33194a0e9c1e28c61084e1ad41488f752b4e2bdc566857f1c313dd64b28e97185e1ecc5414c618a0a36643908c6118b92cce1e286b125ae58ea384cf75028e044c013802f19aa01a450a952d0b461c241ed8f4e8e13051c08980fd004e00b40178cd500d24e64a968f4f10561d6464a83ed130e59c41ad853d0e661c24a9285eb163e412448490cb166642f27baca1513e904ee09d8f831eea3fea8bdc3c51e15016602c89269f3f45b4c20951b237a03ec9908f9e8d572cf408b8b0d0e761aaa7cfc40700fe057c1e2802903f201d250acf131e3a101c1d3923b25fa3f3c9818a150bc6168c3aa90e51f3d3f3e014802d307602b27cfcf1301be55f4a9684ed0bc62cf42c08567194a47841558afb20be2bdc390873b2ea93a866fd8af6942b3c4c97e840507b63a822facb3d09da168c6fd850f1f9e408c7cf8ef30bea45ec50a530d8a1e168a91dcf13080a4bf41ed93031e3a4bac750923b0da2550cb5f4ea19e3a3a82981c07b00fe5592980cf4f0b454bf678e916ca5d745b494e4f1d81f61e52750c5a32a5a1d64750853d029649ac4c34ea1aa5a3a8497591d9010201e478e52f9887a168c29e92eb0e325d3297bc0f100cd250e0768cd485070a0c1e243b59c2a0ed21afc83106bd0ed64a183b51745369e6d38ad4a5d708543ac835aa5cb0fb47d552e1a732101a96fc0e72f7936161ee83fe8d572cf4355470981fa00b46c2828d2ce20cb479a4101824e00b408093348d572c3454e8ab10e122b0a020cb19053a1aac23080408c8f565c32386aaa5bb0fa46f851d1a3a23cbc74e8f7b2692248480d52d3acca0f1420150678a02419a6dec2291b79391e01083710eb24a1c7a286d1086e5b0407590a6826b04d4723505b844608ac82d408fa5ae03ac22e92d3011d4b5e37e86fb08c24b4e368843c9e9f1d647a74f3b8da2404a719d0b31e76060c71952cfb08249fe93f92d3030e0614700416ba59e05ac0b981851e354b561299376a5a738e40c18f40a59f3f0c7a0816d218d4b26af886fca297452c8d68e1ea5870aac5e7975e9fb305d47aa4425884a1ccc2854fa5a13a0a8c779416b9eb23f640b590c68483198c1204f0f9f4a05e478752c182f23e9a95ecf3725733fd40bc90a09c831d5436e8e40a4d32c7c5d1510d8d0e4b7a83dcfa720f642cc850800b1df917ae30c8a70844b08942f550b7a4d242da7f1c5291fc538de71b85089bbf05f40bc8dde89b303ac26c5101aa5a2c626f7c18702e637ba835c75f2bc1404e3ac86769f83012416c4dcf8a7214ec3aa843c9733373c5cc42d985460b627b5c68f22193ce60738fde9e5309ec14586949c6f1c4c29d4bf39c6e2fcc7e04f1d815a00ac21e4ee988aa112488043259dd20c926dec4571b793c0e01c803b1e393ba625784b31dd12e665cc8f2902623c0a798d0130c321a7a58fc3b9163d04ee09d8f6a9d4300c4016843d0102044a0f1c1e31d410c6618c8f3106263ce20eac1cf03a932c630986dc8aa315446584ec9a0d642dc1538ec89d7f013c0248ebea56b11548f252b3ab2e478c3554f3f8c52233c5fd4bf382d23cfa24bc49717e52e8e9598fc283a32e8c11c86b303a14ace8778f4098eb4acc62284d118e94ace2659436a1f7091cb7e4f9ba1f6145c7cd480f8c625f0c4078f2ca5634d4c5fa42e987960ba4c0d52ad89862de272ac2d31ca94aae2be84aca3030bf48c052a58e761c8c5af4b1f87662c7a951c6cd24414a861dc83b316e941f683e90b51dfe002c7d447738a821dca94fc4230a154a76057983d01614a5ea4d8358a52b4d54250847b238601f48cf529191860e4c319528d8c52614a65dc7450e7e32ea945c7230e522fa2591c3b907762c8a8fdc6a923f531f63ab8c7c894f138c35784a6a43f487ca18941f1691) (ReplayFast.packedGroup 6 0xfe49cc922f3082001c1c983bf017a494cb20866b05b22ccc1e8949b0a0e478cb8585091a6e1ccc7d18a4f03f637cc7198e8d15f220a442b813509fa378c8f243d19c32045c7198af90ebe449a16cd22f000e0e4c1ca83d0817b078c14183f707f24e649179841000e0e4c1ca83bf24fa38cc1a5846515f204f416a80bd1052215c22a82ab0ebe168c284850f0e66152433681fb10ee1f2c85284c71cb502f609e834b1eb2395c8508efd223200e475982270546115492f80bd05b221dc265930d0a91119691783d1ab62525c294835883c72f841419637000e2e9414183f707f20efc9cc922f3082001c1ca81e30da2168c1e8949b0a0e14248f187330a7a19a468186fc87a334ac8e987331fdd078e2b69841000e0e4c1ca83972e721194a4d81e30a0d0b062be83d083c71ab48d88ccb08ca61049cc81fb1be61b7c91782c1105a078c2d18a230a1e032493e8e3315f20d2c536813d0b6620a442b92b48b675f4c85091191dd20b6227ec79f03063d4428b8f1088cb4e6491780072b6234aca91882c8507001c1418393077e160465e952d237a46d4a8d807f00f2101417c846520d232941d385ef0556292c270caf718ce2bea232c07f00f20be40358081000e056c0ae94a7235e4c840e692f12e090dce3d38127080a4fdc67242838ada32f4a8d91b52a5a001c1c98397077e101417396632a265cb4652828330de1b4c38997390a0a1ab4209837314960f462bf8acc86e739ec5558a810c822bca141c00707260e5c2b691b5080a544cb9682e72cc654b4a8d8ca505060aac1df83a70b020dcc1e88c2f079e1b344a68acc87a339ec566915115010dce1d3825686bf1fdc1e8433f84ea18cc0cd81ad1c0639ea141cb9d152e15fc73d42759b1a377c6f040fda66e4742048c9b11b2d001e048828301fa09d4975800712863c2a141c27501fa0244c208f1d163e44a213ac091000e0bbc141827522da02b4abe8fcf004e159a141c09101fa001c1778cd504ea3c2a13bd0211e1509d6048800705de335417880fd237a546c78e808109ea32945e7912881fb001c14183f913ea0f14003809101fa546c66191bd00f201fc040856d25de0fe41f583f5074e54b416e82750d7613d47d58ca5055616045258257037a2bec34d910281fb0bc41e240918122001c0768277204203f213bc091000e03b451183fb07e64e647d5800701fa599416e809101da0bc413b83f90ada263c51183fb07e64e6491782d50e1a4b0c67184670483431c86285b3218503f6003809107f249fa048c177000e32f4c2180910155001e003833f25be0dcc2328149004e46d48b692eb2b1e02b4075930301fa0084016802f2a5a4b7c201835f06820cec12096710e663d0c79a90f0899f5b0437e86d12b6d119619f800725be0dcc8da916d01be54b41f48d05029200b407e835f074e009c05680eb25d615d43458ffd27ca1aac12b8dfb1f4a17d21b9c373194d0ed6a3982c486e70cfc3ca80ff020652e4003837306bf0f741af437382ee001c19f83b507d24b4c1f48795004203fc270837306e215b4b7885810516168ca3987591496133c05484a1214e1194712853c899f0e9c07f88f3272a459479480f115fe1aec08b84cf1619138607591af214e11a44c043b5867e1e5407f8021297215b4b788007076a100c046837106e60d0427082412c4a5b1c03e86af09420abc96b85a3192a13f429e42418dfa61a4a9d89ed0481138627090f4876b0cfc3ca800707d20f142d194731c8d0cfe0038709067e54b40a4802d01fa2dbc1f8835f86e21d4c1af433f90a21c24003833f11864e6491783f107ee0b5492987530cd60ed43cb433f8e12168400394b9067e494c65e9399245e525c8ca87532466238a428cbe10e13001c384885116de5ef41f883f701de0384656952d029245b40168d111af22c7c8bb90c312122a1c4ca8a809af3386c2ba4cada4d22e8c69d964508cf2f5c23392a096df1c244fa48518e12001c5b797bd01de21425b7c70922f61c240038b6f029249ac2ba97e91e7a168c3ac832c96df230c384c007236a1c244c1c3f724fd1c2600391b519790cfe1f892dc800f1c2419f80072d0a0f74003404f809e012c7b14709800e1c246c2485da1a6061c70c482d8dfa52cc37d4709800e16843848d3727324b92384ccad000d0b2e4c19526800f001c165870902d51c36335866d03c6184c6bc41e39b4a168a003c2cb22da001c16583ed0e12078c386882d245e58bc9c9482da45e525c4c7852b01e2039c0708b6f1a2245b46e6470da45e2172165c1e3000e1c2416580e72bce263c386882d245e4e64a3c866d258615f48638e19273520b6165800701ce263c046870910591c3600382cb0f2a0084073898f1446579c046870907da1c32671d0e921b50b2e384927f000e1c240f18ce305960f12590cb2120ad215e2d98828859749fc2b68f952de248bc42b82cb2b624e4a42bcf95245e03844c7939285970fb42b68f952de248bc9c9927d074e48bca4b80f10a4e14a42878117037a0d6412793e505960bec35d94cd0e7a215c41485511506458c6e6c55915ed215e7ab885699c7078c0038b33a45e0b5257cd1211ca6060c7aa4a1581ce40824b1c3b907662a8a428cffd0ae91fd601481f4892f28646fa81711e29119e1e583b910a1078e0f180070aea45b47fe8289a11a)) (q (ReplayFast.packedGroup 6 0xc6c2f2404781f2178c2f086630022172c23682ae802303e42f1836b0146015402b85b900223524699857d14650046051805501f216e4026841306d6330c85c850f008e04fc2f185e105b20e2c66487c10902014c00884a900ae05fc0df825701210e2e2bd865e827f028c029801101f216e402b8055009a104c6918db9025a04fc2408cc90f8226c209fc0a301f20dac66190b90a1e011c254858100d2007c05684f6808f03e42dc805711da014c0088055008e013401e8d1f1ae236d46e9812d043e102c305898d0f45028e0268413027e028c664413f86d6375c47980f90d1e558409f8cc7030e0e2c69f413f86d6375c09f88f32ac20f442d584f781f205fc0be8cd104ae337a1e8c36b01f2013434786eb091e05fc668838b84ae15ba09fc13f19d6353209fc36b027e10fcbda413f9986375c1b5813f1a9a330c35582390bc203e42f1846d2b6e01346eb8d4509120e2c1b586910e3a1a0c27b8b1d05222d041e885a90662095c6a5413f99d61aac11c82170bc203e42f1846d2b6e198c36f838b09ee04fc2db817d19b104fe348868305222fbc09f804d007a276c5a0817d18d2336409c844f251e17e227bc0f90bc6178427b86628dd703e415585e10bc631643168c5a8d5703e4408465f81f217842f189ef13ce18b44f045e581f21bacbd5436b86d6330c2e293d286d7330c2f185e50cbe0dac6eb804d0826127c34486830d5635346a284890dea1bae07c85e30bc2271c6328d7518d51aae09f836b1bae013418d85a50d121a0c37a804d082636bc24f80f90bc2178c6ee8dc7138e03e402685e10bc612242fc8c6518d6219c6ba8839295a36e21b5c0f919860e2c1b5465f8a9e27122fcc48909b913de935804d0826127c344975b28f603a421f9666895303e42dc805700aa014c38c85e10bc6298c85c8d19144a284c50b8a1d0c5a3764699443f81f2197a1b5c0f90d12178434185e30df6198a18dc4891b8d09de2af81c8839701ac21f416380de01a427740f98bf2330c07c814f2612330c07c814f0bf24fcc34486830df603e466185f90bc2178c38a939911264b2a07cc0f9026a03e413b871d0396058c4d1905c82c723cc07c816304ee54c4036808d0f8603ac344869111ae4bd4abd882a84ef349c69241cb91e6058c07580f92ada09da07cc68f03960c6c07c856e863723cc66181cb2a920c9c18d85e30bca17e42a989c52ace004402681630d56111c195831108261a3c34184a90eb61c642f08f050ff613dc36f836b1b7e36b45c2817d199d1aae6778d4286d7013401e87b7104e0dac6bb8c69255d072e66188f324d650cca8d41639986058c0e589d32a91072e479816313a61aaa0b1ccc30d12058c98b81cb0bf2154c4bf8dda82c7330c3b58777198623cc37595490d06052c23685f90e321a24ad7810f02c6168c3cb86ef0df604d41c9815f003e327a377ccc30ed6362ca3846eb8d560134209868f021e127ca9585748d571a3cab685748c8308e419845f98abe1c6438a92a682c7058c6bf45f581fe1e52118cbe1046100368ed800d06aa1d5ca9e45ef84ae001c2f3c36d00190b661558a2d0c5a28ca07cc2d901f2330a2dcc06f00da32aa0b1c1631a6205f4662431b863634f40978d14863704b409c8d1684af0c6c12b97ab193a15f46eb431b8636179c2958257000e1cdc529431b84ae0c6c2dc80070bde179a18dccff063632ba2f7d5af07861c6438e85e11011179e12b87190b7258c400345b9800e095c341868907d61bdc37d91bf08d601ec1e1804d082645e427741e785fe476c0f383548b6729b4acf45599faa3e8486d90b1190a427a27ed66929325a4a270d0d70b72436a250c5591d410f4ea208f2a876b1c8c40743738dd61bba19ec12f02723dea12bc007116e08c60038cf90b45079e3ab970d0669066e3468687206d02f608b854515d902be07d8cbc800f02f4057871d0d22001c0cd83a304ae5b5434486832cca178c2f0962500f601f433486f91b465eac1dc8bf0833702bc0cd80bd0d221c740038eb129561c64344871d0bc6179c3e183933086079c118419b877e001a0c8d1b91b5103f6820819b03223a22057c0af01fa45d400340af800e0efc07e80bd22da02bc12f920c859b38640c28f5c81fb001c05e80fd2762589a12bd3b1000d03f6250833d017a51cc1da80bd000e0f6489991b524a61e0c1c193b12d5650643a993f706e25b1cb3296252daa0e9c340868b1e8a326c2e08257252a0dcc16683d31732329407e87f72f3d0ed619e84a1017a001c2c093b107aa5994b1296d508060e9c1da84e105550ed61d3807900fa1604652856b01e2045c58692ab15c10d0e78881951cd90cf625080bd000e51cc9d883d52c4a01ec19e925327ee50643a9868b1e8a17041b98a4a867b001c1ea80bd2762599420183a7226646d4b6a84a128e6160452595b1067a0d0c39083b5257a32946b082ab17522eec5df873b0d361b04a8244a1817a001c9d88be12d8e5994b1296d50d5e01f403d80691ffa1bec37e85a30da219a43ac8d350bf21282232c0ed05f102f605e9191000d08c61188358817b02f41e8984111e50f46aa48cc285b3330467e428381de46ba10ac3b9077629da0f1c3552a46085205ec0bd259e02f409ac17b225102f61418007072602f4070898f1e9a0fdcc208395252d02f60f1828307ee) (q (ReplayFast.packedGroup 6 0x314672c8e1f0b5e394a171c6d51a0e0b8c37d4c4f838e07140424c4589d65552417c0531679005e00b855f06ea014c02a882e8f2f1b6c3cb47bf835a1efcad64c078ac2157464f4bd9a27e4cc464f4b9ba1aa20f245dc5411ad10f4e1e988be8f530efcb56464780a64b9a2fcc5f913b6191a38dc71b0e2e0f741ba92cb228222ec3d44b3f877a0d32565c4bb10be61aa4eac067277d27461ed8bee920744cc13a48af8d3a5bea310c64525a25494b0a438b8db2084c310945716ca08fc23088af029a324407082c485e70e2c62b82f3050b283c3a983dd24e25e8417f836d2b5e0a12179c8c1180e0e2c62b8acb17b20bcc62989d118aa46644818b9a93a30bcc6298c450d821a6c4608c0717b20eb41c58c57159627544e882032eda3144c188b9a85e70bcc1c5875318ad0bce1c58c5729e20bca460c38b18ae2304a808c5291830e2c62b83d924a631446278c550c62311436096ab27ee4ec41d38b9b11822cfa627c2f30716315c1ec886d8b3a4f322b4c7230e765d3a1c5cc4f180e31d443683d507164ec459f86a9159615a462a87230ef6234c89b9783188915a615682f287170bcc4eb87410e76314462a864d06ea005c1c585690ba531d61dd93b1167d21b66298c4f180e0c1c5658c750d7e1a6c881886c98eb16546224c4f9596055c1e68c450b2a1eca5cec17f25e521b64d88c5485e72b2c627857d19922f641dc82f3167e2e744699137231221b46038c7518ae331cc3d927517360b3c6284c7597b20ee4627857d07b231d462a80072a1e4e246298c51076a311263acc4f0afa4664b438b9b18a631d45cc486d85fa091cc4b42f397b20ee46628c5710da301c5ec8c4f0afa0bcc5cd8cd1a332001c3cd486d989e15f41df825310da314c68e88dd188a31d4444858b10a933166628c4e99932b2c6278cc9167e334462b8cc597863312668c3c3199f50244ed8a0e9993313c5658cc9077a333a664cc4f1992333e6038bc31126315a664d3ab17360eec627857d11ae1ce46648c57198e4a8a664c73713ae34e2663cc4f0b1a2b2a662d3b1180d330e0039860946316341e683ad14620e1c4699168998349d4a664caf8e9621da656c6d125a2481437b4cab9a0e327c37d4ca1a64240cca3c4c9d8c623c7a64ac59d0ae2167c6464c858ea653c2635ce3f02de3f1a634c36d0019319e6b0909298cb1aa43bd42c3858631ca62fc18702fe5b9262dc147028238da62cd16b257e493261ac73d1171095612a907288670344258843298631c8ca7e4c2f9f123f725ffd62518912e165c282948af7438480581991f210daea398632831b06342bd836a97e322341ad40a59aa6074c052829097df20cc5edc8ed25f64a1a5d4c6292df52e7659f93b517b12e663618e54970b4ccc33344b78e8a12da5b7d6f12f152da61788ca0968b0f3c5a245e38b26178a161d5af12b50afe98582c3057d2d06254899a86e7276c461429d9d0a101a020c29d0eee08fc020401180220dca26cc01109b10b2e00882ca812f004404b419b8022066a118c0110461074600881d096670044b9c4b1d8022419a57cc0111fc5298e008932494bb0044a7649878022261a529c0112f6d29260088cf6948f00448724a3380225e9241ec011107928b60088fec9407004480749e9802246da15fc011057d0a06008828093bf00445b44499802212624edc0112989274e0089318812b004404a4675802219d23dcc0110f71271e0088cf8938b0044ae549b18022512a4cac011246d2636008974c93030044b2c494d80225d22487c0112c9d23ce00891b091db0044b5448058022201246bc0112a1122ee00895be8a630044298433b80220cea45bc0112c2d224e00888b6865b0044196449d8022127243bc0112069215e00891d290a300444ef469580221a5238fc0110e3d20ae34d981290530044a73437b86f20dec683409d813a0aba408c62924c9203e08b8b0b15c1202693a8ade8ff71c04be147f78e1e49d23e5c72718691f0e1d983bb16711f0636a969e8f7b004445d45b98b722c323b8d6c105e227a436892c88e4303fc9a38537024d1c1e1d98ed70e021c1c8b1471d877a280a384c3bb0e111c66b7f8b088e2b4ec4545470da942236a384c3b314f11bd617f835a8a27306428986898e7a1a22377c75929f11bae54d83cb110d1aae9d88a888d230044a84932485673fc4b7340e3a3fe004407182b28d1f0e4c52546898d7a5eba341c093297d197e57791f915c517e6008903a8bcb10e4679436b831a0dac7af8ed11ec1178e2ca8c768bc31cec3a18aee8b732b5c2628ae48af7067c7af44f789ee15ec0d5819f03663a022bdc4f70f7a3ecc0d38e9a89ef13dc2bd8d9d1f5d15ee0c9819d1d0513de3de900889530044aec449f8e2e1dc2020c0410eed03f61e380fc887f2d6c7a743d1875a445a174c6cd05d1068e0aa81a28717005c52e413f891a04fa1b5c19320850d9e04e91ac863704bc1b3420f8db2083a16cc3c3229d0abe1df8bda827f035c52340f981a22922051c44b186102465ff8160809b2d6c62f40478d52243a008ccc3009a00440a780472611013602680911ab101360088cc3029e011c98480470022375c479804d0826127c7898bef0bc902460238cc3002210fc4c74047808e00440268413093e172c66140479bae004402686890d06330c2e580470dea) (ReplayFast.packedGroup 6 0x33549848e2f0192038484e80371d761154043908b07ee421c083984102263eec01780f32376046c8358d950fbe4294a5881911901041e188832b0b65021e2a68ff5001e012479b8f131c5e061c8504049810e422c02481811c5d0126043908b0a9a3fd400780f71efe4b7c84380f5023601243ed40878a9a3fd407b8f7f01ea00e40079399026e427c1fb83ed210e41ac08d8b5b214a1f843ed87df104e1f44909903f027201e43f280390a9a3fd400783f707da03dc5ad8137213e3dfc07a908720d6429408d87df0fc2209c909903f02724e647178159213a021c0f88eba810f15347fa80f71efe03d4843909302361f7c3e48107001e021c06587bf1416419414c81cf1d4e223437486172f3a079ca9041f18a9a3fd4007922f012905662a68ff507ee03dc8438f7f01ea046c3f08827242640fc3ef87c9026e427c83590a5007204c4025845501ae497c0c881cf02b23aec0b487d882b3021cad58a0b21360a642f541398f9215347fa800f245e4e6407b8f7f026e427c098804b26120724ad2909d0192038471784551d76497c04395ab1416064484d8299039e17aa09bd0a1026e04e42a683f71fe904de09c854d1fea003c8458187026d04e62a68ff5029e003c09c908b0392039c0c38e2e827315347fa800f245e056409c854d1fea053c1f68b5b010a57d40778e2f213a16a4851854d1fea03dc00781710306095c7dd8f3729a661020acc54d1fea003c9cc41398a9a3fd40a7800f02724c2484e4139898215347fa814f001e07240738e2f091a060c56690f71e6d04de96f8e2e8253184ca4e411d86461c7a08ac4550a6103de850800f0282311c71789db0177060c79b405d851a385470d8d7a801f0174007909f026e02ec79b400f80ba03dc7fa8139210e003c7bf813307a503de2e3857100ba003c7bf89db1e6e04dc84f854f001e3dfc69b87ce80bb1f3c02e909f0a9e017484f85c7001e3dfc69b857080bb003c7bf805d13b63cda05dc00f13b63dfa044c46b16a90176850854102da3eec95c80890b92017484e96370e9d02262e696b1244e041c88e405d801e3dfc69b850f028203fc85085a50b9214cc84e96371b2a21d4240848d117d003e3e785a5091e003c850805d213e04a479b8089213a11547dd80f7022a4aec75c94730175022684e8fbb011202ee0b88e2e8113145c84d850f028e039ca39874f0112120424480b101764252044c5172136146428784550262051c0259355212a018c64890a5044a40fc044822b043e421c83283291db902260258131044a00f422a966f00ca4a4c43388370ebe13744dc841a810700ac207900c80c7020c10b843b0812371202ec1291e6e051c850800f1f76123c84e85a50b8e428c0b88e2f01ce056484d806300ba143c08e81150111047622f91c3011613fc8064063a13a12cc18b405d834a03dc2cb887b10fa1f7442587c9023a018c02e945d09ae3aec24080de82b3069407b8449095e14742cb887b10fa1f744258433023a3aec02e960501bd04a60078fbb02da428205dce250c9607c2007c48f213a003c84a80bb1d761d3c85081591e6e060c71781290b32428c2e68d9b2136153c9aa4159a14202ec75d800f212a123c84e85a509fe427c2e681591c5e123407c909b0b364d5205dd4732a2a024c71789a501763cda007c88f1e6e003ca398e2f0177060c850400f891e42744478f37025624843fa844f007a012c2d28ebb0e9e135cb6c886710c6219410b87d310721f14795841b082a0c440ef800f207e02eca5b81af1c5e23d48514921ac6e3aec25990a32142060c71788f582521662447c413028e223c85185c72949223e247909d0fea113c2d285811c923aec3a781af096657323fac481091622fa247c5a50b92172c851909f214204c428a888f212a114465f8fbb0fea4aec00995ef0902123c45fd5e71c5d223e447840d0b9204548f195ed0eaa4962447c5c92146172c84f85150262169484d844b0fea392475d92bb0a9212d40098bf710e11fd60d781a51d761f66b1b8fba8f9f3fd42a6d0a103724af40bf816702fa422c7dd888f1c5d0f4e4e28f36862f51cc75d4129829a421c0a08f7f029e427c0a38f3700fe039c75d8129213a172485181af0a2a0f4c45f83170fb640fc3e887e4825301fc2d281411efe053c84f81471e6e053409480e71d761d3c22a854d2136365428b89211d72579c24080f88a9b427c79b84550e9e00e48438f7f06960d7481f87e50f9e15343ec848128f63ae463647e59e5635ac188908b23520a1c3fa454d88aa421c3ea87d71096497c43584dd032208ac2a686df214a1d6c798435d81ea0d7418b965e8b33056479b803901ce1d3c1a590a10392171c84f845518ae0614843908b260a40fc5368531862e22520acc14701ce276ca3981c91efe3aec2d280893082589caf38f1d0e6e120423c9227060217242e3909d30fe427c29880f9213502268508ebb1efe07247dd8eb902e603dc044908b07ee0fb4843811b0fc21f7c41387c902b217242e3909d213e1d3cad584552c1e0d7484d90a50f1e40fa0accf7f21263eec07b908702361f7c3e487db0fca1f8441380892142428c0ac8599213a172c84f960f214a11ac85745998b320f2c47a4c57a14206141fb908a98ab08fc6484c539dfa3b9c779844f1a25155609187590aaa14ea4aac9551cf9)))) (q (q (ReplayFast.packedGroup 6 0x62c09984d303860d7c3f6411b95020eec00c869b0e461dec46d880104de046c13692431599041e646857081cb4664118879a80332bdc00c8be115f5006657b8019020e039209cd1012565041e9d88abd020e2b9c3a1878313a22a5c3a68c3f24ba29245554107938e2aac9d883b90d622af417892e315ea27443a08a971a16205c452858111be4d1408340e580322bdc9d88abd07660394155872322724bcc3be8acd15e6010c465800681cb4ec455e83b30556236c96380e515564ebc4fe8af303b61a84b5a84850c5218b40ac8a9681cb234c8c4913711b6227c46c82f105561c8c9d88abd07661cec358892506220bf468588a1000e2a5c1e3824f0daa5dc416393e515ea07f410486c524ea4fd4bc088c90c222bcc314851b22fa30a4573842301ca1554042401995ee2a0400c8abd02720aac0ba8af302362a5c1dd872318ca236c96382cf15ea1b14bbd8ee11556271c573411b95e62a041dd872318ca234c89b86a90d9a10b488183c70b02046c55583bd2812276c8a3417595020eec15587830d52006455e8175152e1b348819059187d05d654083bb05561c8c63288db113e006455e86ad132a1b5412c83d7174a0b9c97d82c718525cdc0fe862911922bd20acd49115e904e657b801914ba2af208dc2450906041e9138acc8087489c160401980321d34021811b020e04de9f489a9148e4ef208dd6810031041e00c8a810d520ebc57991cd0e4e519c40583c7242e2bd2021c01907060f1402183752d024bc497081fa80872aac00c8a810d52010c579829b2389006654086a9075e091c1c1878305561c8c88f8c6511b603dc566801903b617bc0838aab07a20a6c0aa8af30aee5c942378adb2dfe2bd2083cd8715ea1774362889108de15ba07bc231244d03ce314854124c9036e43c85110dde2b9a017c7590f42084c89786d91622096c21c8d571aa60494a1040238e261412000c02f1d9e000474e817f1df900060178ecf00d601bc03680690046136c0008ec500aa0fec1f8800f058a35841b693b112d60eac4b9402f80023b141fb8e9d00023b1401095b51cda05e477e402380463a746f6806b004200bc08981751cd900be000836d1d89008e6f680011d8a015401080231cda052419483271d4a3b3c13583fb07e2003c162828d1ac22522011c0011d8a0fdc0c08ece8003015475780531cfe04bc10e80f30046000473698891bf1000608380f300aa014c757821d1cfe04bc02b8eed00d2007c1a580ad01ee120408d87e11086047c00080130f6e10540178ee71d3a580c06d411b804601540298eaf043a39fc097959c820f008c02a80531d5e087473f836100ae3bb41a58ded006e03dc083811b01aa2134007411b825e567a083c037004601540298eaf043a39fc097834b06ce567a07bc44708963b9c27f8ef8804701ac010802300da0c4407b8ea503ea041c1438ecf062a14d2083c06d0622008c07b8ea503ea03cc02a80531d5e087473f812f00ae3bb41a58ded006e041c7368df9062a1f7c767827d001e035426388f7088e3c04ae98ee681ef0c4407b41078622072a079c0531cfe015c776851d1dfe145c77c80551d5e087409780f31de6041c2e38efd1d3a036c0bc8e6d09fe3e5c773410781e6046c18880531cfe015c77685171df2143c1b0802321721d6c3a68e4b020e3b9c27f95d314b503ce0298e7f00ae3bb428e8eff0a2e3be4287806b01e5046e0298e7f00ae3bb428e8eff0a2e3be4287806b01e604dc77380531cfe015c776851d1dfe145c77c850f00aa3abc10e806b00de0d2c779811b0ad6171c6298e9d106a225a09bc0531cfe015c776851d1dfe145c77c850f00d604dc079c5c501e6514a09bc0531cfe015c776851d1dfe145c77c850f00d601bc779811b0ad613fc2e38efd1cda05e474e411b80ae3bb4224805300aa0d841aa8e7f1d5e0874097834b0eb61d3418d835b104a0bfc477811b24bd041e779805300aa0d841aa8e7f00ae3bb4757821d025e0d2c01e810706362094b05811b933e1d3c1f98e9c820f00f402b8eed1de611240298e7f06c201541ad82ff1d5e0874097801f004a0d2c08383131d4a479c6318eb30e9e09fc6f6410780ae3bb4205803d08921c5c02a8eaf043a014c73f812f00da0d2c76780f71d4a074c78683210bd21d3c6f687b50916105a07bc06b00421872079c0531cfe015c77685171df20d8402a874d06b61c5c3b7851d1dfe01a445580571dda014c73f85171df201ac287851d1dfe1714a29875b00aa3abc24080f31d8a04bc10e80f71dce111c20584151086209c1b440f7893613fc77e8ded030639b2079c50f0a2e3be43b594528177115409e87b6805f00bcb138d88805f051c07381c9005e3bcc2e48fde805f1adc260802f29bd021e1fb8358805f051c07381c913b639fc2d284ff0a063be40988455010e044c01780f328561522043d0f907863b3c77e81731d1100be4ed8e7f0a1e039c0a38113005e009c05680871dfe145428e8ef92bae3bb2043c50f0b8e3be42828517084210ec7764049a8e63c2a007c54d1fea03dc02480871d7203840078cd528e6200a043c54d1fea42840438ebb28e6024ca8a8e2f134a02ea043d0a1009215347fa80f71efe003c0d6909307da422c0c281871e6e3c4c71740498a9a3fd407b8f7f026e427c098804b001e012479b81471e26) (q (ReplayFast.packedGroup 6 0xb7c489978711f5146e1d984850d4e1a8448894e9125514661d986c50e8201ac034806d00de15f4a1888d3226e49d43c489130796240228ac36700d6008408981608a231b4440244f380aa22b2270c6bf0dcd137602b805500a63df483a851720f1135e2c2878330ae3302269c05700a6448c2a3910a898f13cc3c342df849e0b7c36a92f48977015c02990cf1f1e145c86c448387ca120a257c051105d126e9be89e0891f015c0299114891702dc1c0c05700a20e02241cce1145e253221cc05100a6344221bc0510002015c02998631f3110ce86b84b121a1106e02b805100a639e40cb8e92882f014402b93490002014c74b819509623e62207c05700aa18a431697df14090f4e02b937d2212285c94d8a44875f0c1c95443ab80aa0144bcc438f8b3628921b7d22712210da64e089f114390d9e02a80530e9a0dbc37a43658a9e191a1b0c05700aa1b44a2b435f87b20c1c3a992a8864b0dcc14a40c59e5a03141d443238b42489c2a9872f0bf22c62190d10f09724074ad793551f350c6e3609814862f526c28485070a6e1ccc66543158b9a1744c20911c8627040c89e815e858f0c9463742c38e764f049dc4193a0163f1c0c990e0858318b49948361139509f639b8cf10e3d09be434860c84db0f0c97f873526460de48a2425d87762e6210fc6d311e5080e3608471098a12ea05dc5950d9602dc565409f8176270c559820317aa300c1e680bb0b4a2f942ca821f0b364c3c5ef809f022e1314c2c911b11d2608442f83a9085224b42b887212901027e5f280bb043e4c3c5ef84710d4e300c3658ab30b2a080c5ea83cd013e09749668b83049209b45fd85dd227622c2136c2490d960f343aa8ee5195a1ec4b24425d8176087c9878bdf0d4e166c5f28c03013e26d4314825d17f610dc36886511956313c2ad85d084bb11c43658ab30b2a080c5ea83cd0bba22c4474889f200660144648b2b170607f417888ed0daa20cc97d97ea843f2f94559820317aa300c1e680bb17d25fb447491ef113e087c5ef825d2fce138c5c18249274a0b44c1786fd0da23cfa12ecc0317ca2fa410f8bdf1566080c5ea83cd04ba300c5f2811717d25fb4474889f17f66124958425d98062f94365820317aa2acc1e680471656045c5f4821f17be1d0c8d987f2843f2acc1018bd5079a5fb4474887f0e8616543538471043e045c262981316f221843148bfb016e52445c1421f8d4e2acc1018bd5079a5fb4472915f043e176c2ee867b17ea2fec1d886d10c8a46ac595421f88e22acc1018bd5079a5fb4474885f0d961654801980516562e0c1ed879c817702ec5c182ab04062f540038ab30f362f0c601420988624342101c21f1706082405dc00730c20aac2be8ab30376001c4d789b3180616341e786cd040640bc870944f11020fc41f985bd216a003c09e822701ba57ec05d421f84120aac2be8ab3000e495c601858d2249082610f820904ba4fdc5c1425d95662f9405b82990b3a5f4c90d421f9806087c5f281171566165410188d30b9e09b412e8d1c84db15fc5ef935317ea4bcc12ed3b106c9087e6018ab3013e2f942ca821f17060896927899525f62e9210fcc03043e46441ea8299264e06e455980b7079e3b642bf817917be398ca8d82b0843f2acc05b8c03079e0a648c88155264e19943a18be90b360f5476d4209841260b42bf8bde84130aac003922a84072acc89b918904062f540ab838e84072acca05927517060b3c5fd41f59f1a38140c18f0683e3089c11586e4831f13848054175a016063c7e3416382c621ba0b2c7590e3d05665998a3282670594161401982b22af4183801915f626c4099401982b22af40218581003205d457a927511ca48fc3dd8aab03cf0f540e5cb3f06da4eac1de871d04ba062e4ed8c6882eb0064021858102ea2b9cc2a88e5247e1eec6c38aaa82eb056455e804318fa2a5c3ab8019060e271c555800729aa2bccb4e93b1150105661d98159008626c43de8aab02ea1c6c57d41758e520ecc00c869b0086160449286bf2a0a1214528961d0e861d0454b83c711b62b9c57a887f005d056600c869b0086160415580071b0e224c6d5910315f504ce021811b9126001a06dc55300cd010e0218a9702362af41d980190d36121457d83dd02362af41d980190d36010c54b848515f6036c9c48af481b700640218a970d86046c55e83b30d36248c48f848515f64f34155820315b5010e08d8abd00321a6c49280db1502091c3cd8afb0d7e011c1e38043155645ac1e888db11a6055443f815902662bd20acd78b005e5a9a021c0190f362bec06d8a8102362af435f8047078e010c9208af480870bfc4d8879b15f61d0400c80db1502046c55e86bf008e0f1c1d982ab1172010c5738a1f0eb230e206dc0db07860b741ed840328123c4c66a80e12c89036e06d8aaa826761c4b2340db8e52046c55e83b300321a6c3cd977115f62bd46d587410f76541406d82ab06ea04cc314862b15e61cb46e1897e8267006434d927915b5036e00c87bb11b6227c46c872902362af417e863101b5046e9d8801915020eec08d8afb07b24f349c482ab15ea010c35e9211143e0b4416981fd0a4a2a5a08dc11b14ba0aaa08dc01915020eec1c1869b124a1c8c2b4877b078e010c46d88dd212221fc3f3811b152e4eac5559227159a02846ae8155147a) (ReplayFast.packedGroup 6 0x24240008953016e252213bc0db0b8e09dc8b6801f00d202b402b805308720fb43cf84a702e23f0a13bc0db0b8e123a06dc05700a6036c29c806b00d2008400f8051055e07244ad815f04ee01a40378005055e13d403581c900ae014c06d8539093606ec509836113f50abe1af82af01b6134a1b0c0db00ae008400f805100a63bdc4aa85171dd606840d68fcb177a12ea1afc2af00de0014034922709e2015c02980db0a72008400f805113ae27dc5108955098a3bc405b81a1035a25ec7e68cf5125d0abe037800500d2489c278805700a6036c29c806d06c2270415782f313ee28841b484c50afe322c51293cd0e8e17541f89298855f015c02980db0a720d842c8835f1376055c9138591139e036c2bf801f0042057c15742c7800a01ac010806d00de044c9de927706fa008ca3e877484ef0d7c1b040dba44e008400f857102be036c1ec949e81b7036c03580690392172c13b801f015a0b1c6cc84ff06ca336c0b1cdeb2249036e010801f00a601444ad815f06be01bc002806909e2036c13b801f015a058c27f8365058e336c6d94163803e014c0288069015a181206dc0db00d601bc0b1427781b601ac037827702c715ac4f8816284ef014c02880db13de09dc4ad8021003e057c00289eb00d202b4035806f19ba1814280869106ca1ce4179806709e2273c34d87230b2227cc360950502fe253a13bc06b00d2015c02881c90b9626244e740db80a6014413b895b12b2008400f815f000a157c0b189c101b6120c52b8a211316122c504427780d201ac13b42c780a2015c508857f058d0d8666d8a110b2228a216fc1ad1ecd0abe02b80531fa23f2428b8f64800b0f4c15683d305be015c02a805100a60d841f883f3055e171c2e48001001e06440678381223244848848fa7096200121c0c36105be01a4035838107e601541f88191001e0f4c15785c91ffa25142e385a50042007c036806f0afe103c4bb857508366252207c0510002033c02b805500a602dc7d682a111e241d40519078855f0d8416f83f307a60abc2e586fd0c5225142a0805700a20f1c5f08989142228344bc873b1ad2514421642af86c20b7c034838107da0f4c02b801f00a2014c29c840f09c602b4b9d83b30776129c4df82af12ad129e02b8053091e105e0c3879e881f2f8402b80530a7201444c48a11081e27da1c0c3d305be2f84035806900ae014c036806f0702172c2e48539123a2504207ccdb09a50e061b083d305be01540288053081e171c1f8838107e641ea207c05700a20eae4c48914870315fc03580690042007c036806f06ce24440af841729490d861e985a505be015c0288053081e0e042e385c907560d8448e800109ba123c15384a686c30eac1e982df070217242e38361079e144220bc4172e5914461e985a500ae014402980011eae129e86d90d71f2243442bf80f887570f4c16f83810b92171c207806900d60eac010801f00a2014c036806f120225ec688848f02be15fc4bb972d2762136a1c0c361081e0b7c1d5805700a2336c288838112f2129c4bd451186c2103c02b805119b60b7c48e8915094f134cae3898887030f3c8704361881e01a403583ab17c201b40378993145225042538a11016e0e041b08a60894f2f8416f83ab1326015402884a7057a0fe41788ec90776259a253c3d305be1724034806b17c2008400f806d00de15fc4f9989522da106eb96815f082f1dc426d440f87a6166c1b283d393320b7e1e9856f07a60b7c2bf857d08f227741b2851c85bf14442538417081e106c16f8021003e057c48a8515127e12b41dd82af11f514561e9918c8a23106c66d83d31789129e037806907a6103c91384ef00ae014416389148937015c02990191ef2409c4a792b6882f0f4c0348fde881f14541e9c5190b36103c156802105be007c0af8581083613cc48a85e1127e1b2c39184ad0f0e0eec1dc88e511f6241491f81d70d46126c28883d2881f008416f801f0a32057c2cd856d0b02106c28d851d13a662542098417122a28344bc87230e765034a7488e913fe4b1c350840f0bd9105e28c859b094e105c48e44a780420b7c00f851902be01a42b6859b0a36147425392d5312a1264368841b082e24cc49f94e9125618b42f844178a32166c28e84e3082d14762bf802105be007c0af8911139e0d8420d857f11821d0c00f8069015a0b7c0aa805700aa01444f3843125b225dc05b866502fa379a28dc2ad0a332f8411889750b4513ce028805312c9106e5f0841b09e6058a28ac05100a63372279cbe11422106c51f857d05be01ac0348021003e0144036806f02be250423c81bb13a6264c05b8e9888370b7c5f0806b00d2015c010801f00a201b403784f30d5e138c508815f12824c3c23c8a292e56274c26d8993100a02dc3688a610862106c52a44f397c227cc2bf82df00d601a4010801f00da01bc0af894107aa01440298e7a8723066474843678afe45b448842df85be483427983a706ce0b7c183836117c201ac034805100a601b40378253072234149548941126624fc47d87590d8a1aa466d910289e745d416f436789e60b7e1b08be100d601a4036806f0a2a0e9c25789411266243416f874106ce24143fc872905fa0f1cb41451580a2014c28a8b3d05bf0d845f0806b00d201b403789411266243449f86c50766146400c851b1202))) (q (ReplayFast.packedGroup 6 0x19c13787470e5e435c8ae876d1d4e03bc1b340c5a79a0c8cb458b9300ce2a3c5c587470e5e21dc9138349018a2e346c886ce818b2e24b458b93170e13142c885a5066613b47ce8517018a0cec946426f86460f1c9768b9300ce2e2c4368b8d0e8e2e2426586c124a6221c21887450e5e1db434d862904dd029e13a81b3306501a605380688a3b061473a451b8b1a4d0a28ccaa515aa2adc3d28a90845b08b48bf425184a20c24b87828e8a2b46ac23596c08a233bcca218847264e374225ec36d2f420d543ac95ae893702dc36485930862233c25e84bf0c52130433e93ad0df9030e20d8cb4806b00d436880c300f6126a01ac6d109d200d227ad10d091644aa279c3bb18c913c62c2928328a249d2270c7532f41137e22a845921f90cde390918284770b9c92786fd12d2364a03bc6cd30e900ce1298737234601dc19b951d01d208ec019855d26710dfe2af87490ca60dfc5c844ddad6215c42b7871f0136000226dc8793021134e24e82b089771cdc28244b1a2da05748d3800087a31cdc803431384920f42000c001062509f6000827c805f000401744af80022f62253c001180d12760008c4e871700041c542e380020b8a12ac00104a9029600080a486f700041bd449b800232aa24cc00119d1123e00087c6891700046c040c38002030a241c0010a4110e60008656886f0004be0442d8002346a20dc001214d0bb600082ec881f00042b34403800238721e9c0011c4101160008044839b00040e643af80022fe21bfc00106fd0eae0008946871f00044704381800230321b7c0012be90da600089ac86cf000449b4365800235021b0c0010dfd0d7e00085fe85cb00046ad42c78002588215ec0011aa90abe0008d52854f00046a34297800234d213bc00109bd036e0008d06810b0004678406f80025692036c001052d01ae00088bc80d3000467340578002498a02ac00105c9014e0008ccc80a3000464f40338002473a012c001006500860008084803f12742734001804a2454028805701b600044c4400589962962000c00101b621bc0008025003227044998915004a014c48e80051276036c02b88a88003160401280010b8e2454012806b00da01a40378053000a24ec0338941123a6154472923f0d361afc06d805700a24d242af893f0e46440c0bf97c2800301542c0802500d601a4010801f00da01bc0af859d122a250401280051276014c48e985511ca48fc3dd89052756240406d805700a2175c26e800105420a9c00783f308650156012806b00d201b403780550b3a250202ac025122a0094029891d000a24ec2c08277127e5eb4474889f10fe5fc44998025000a24ec02b80550aea45b434589110c461a745d4427780a6009448e8005127601542ba916d08de189c4888d011265014e02b805304ee0abc2cd8538855f153c13bc975138e036c012805700a2001c1d540db86c20abc2ce8361055e166c01282bd1202036c02a80511ac209da15ec0db00aa014416282d1055e0d842ce859b04ed0abe1b08025000a01a403782af12020d7c98784f0855f01a4037800509e20b1c157836101b60154028930f057a0b4413b42c7804a15fc1b74277804a01ac036806900de250448e874304ee1a6c26082c686bf0094035806d00d201bc1578941123a1d0c13b869b01b6130402a8051058a0b44163ccdb09c10abe06d949e84ef0094002893a81b7008406d801f1779036e06d806b00d2072406d802500ae014c2e485cb0a7224741b3848e81b70f5401280db120a2434012800512760f1c1b3869b007e0f6c48040db87aa009448680db07860ecc1b390c681b701a400f919f13e90096163835f090601ac03480250392036c0028021003e01b41b2919f05f209dc157811311ae1d1c12b840284ef01a400f8365233e0d7c163806b004a072406d80210f2209dc1c988d7022637c21b2c2c706be01ac0348025039200849c283bf022605da1b0c00500d201bc27a435f804a0014034806f09ea009443742c78042007c0af827780a201ac0348025039220ba012c0250042007c028805304ee057c59e4277858e55f4037806b00d201b426d86b701b609dc2e2802506be05dc27f94de86bf009402880530d1e009425742c7804a008400f805100a62cf452591a102690abe010801f11860abc0af427784ee009402b8021003e01440298b3d266e0004525815f032a0e4c4b2817f1f1509de01284f30042007c163827702bd0b1e163857f22da0bca163c59b01b509de1af873704ee036c2c080050b36235c5148a210e721afc2bf88c10f0e23a447394e9258e21e450b9803071e157c163949a86bf0094035802100a2014c08982af167a55f4037806b00d201b426d86b725aa09dc06d8581000a15b40398695145228844d086bb07721ca434d8a512a0a0f1c39c83ae855f014402988c31be20e4c19f42778b3a036a012c0db0b92160402b8051004a16742cd8a2913ee000421b80b7034206b44bd84330f660f5c4df40258a1e036c2e3806b000a015c02a8021003e01b4037859d04ee057ca52802529d20abca4d84b9246619b4312835f07da238a1afc00500d2454c93f92d50dba1262157c021003e057c06d85c900d6044c1ea936f19da52ea012c06b294a008400f815f004a01bc034800500a201b40569393084e044c4d281d7077a0be41ea83ff1132) (q (ReplayFast.packedGroup 6 0x10e7e1804300cb019471c401d81ae42f41948527217e102c28088570a52153c10e8f8b15f2280c18f9049215204bc1118013043a3e2c0258d9f1e26430c00e8e388653153c0098329089a3b3a194d0c701ae42f42a783291f860de48618489089e004cc2090c90a1e08747c584b3027e212471c90bf011a14b2194c1550ae1035e27f821d290208747c590c50262143c009804b008638e401b83290b4a172486180d7256a034c1fd800f00ca08847e1889920910ca60218e390a1e004c194844700310de696280128653431410e8f8b08d20ca47e181a106f23b3a194c037043a3e2c0988013009661046cf90c31286035c95a800f01a60884194904888d3004c223cd9f04810de600981c381c23bd2032c171218d010e00980e70b363352009c135008640141bc90c5029613fc85e90c7038616dc86180eb0026114c22390cb136e42fa009c379218a052c09a9005218e070c2db90c301d611a4010821709fe42f401e8043019a08747c5812d0096019441b80130902582420a90bf081256f2009c379218a401486381c30b6e430c23481350026550a0e1c1c3002600621bcc1c3200a004c86385b50031070e09a821d28e6181a009c0130269059e9aa90bc8027004c86190c70bae13fc85e84890a9e157480280cd0b4a08747c5812d28e6181c0b38409081610ec85f4167889e105441a87ef0385004e86390050b4a010c10e8f8b025a1714862837902ce3f0ca39808d21ea181cb018481217a57bc228801325750de602185c5218a431c80280cd043a3e2c096804b0a1e145c85f935508ba42f421d84510062102494087370e5e1ccc1bc8fc321ea46d48de848109c642a403f8dc50cda07e482d437982ce4012021d005219216ac10e8f8b200a43240cc8379008514b629696b104f90de61bc80fb23e90de62ea855d0296044cb58813523ea023404285d301d60de401045d58ba208747c590052192066402145b389fe05da2d5c5ab218d16668778fc2889b03844c7421d843a11344ed8d37028249fc039c0e700e6311a10ec9db02d5034e8548223043a4122066c0d3019a38e4a398ece889b276c0bb42818262145c85e90cb089a00dc0258281211616cc47e8841107620dc8cd84350c12182c31a906d0b3201922d9c04b219642f428b81310502422c2a0844d006e16cc8cd88710a965d7c31f87a301a60fec80245b38502422c2268037086a1824305862d0c5e41b4a138599ab26032c7674281889a00dc06a82290f6a1e8ca138835233623f43168434843b42a410e8227045641b484590cb301a0a04182810f239510362258451217e103485e437986f260ac198408b8116207a2cbc23d00ad06167918179030a3ffa2b4c5690b2e06640ce8e0528e639da2cbcb6128e638f22b4d0091ede385c0d794731d21159e7e284c9899206a40d28e7689933a0c0d78f60830313245348bf3034e38340c08f168a77393429d455b93b61ee429d454d938e173a2a3c72d309d14e62c48579098e1c04983453591b623a43fd92508a6718a42af8a428a6338246f681951c3d14961be855f172249dc87387750e0a008c08892890472015a290c3cd008d0e66444937e86ef5204a968316862b166c99d96b106290c7627182ad073260ba0f0c6990f02236440c88db10024b1c17e81e1048e3594513924d31160c7431c863b100d0c8ebee85d3306643d4639428586aa09be9a38356831f1c8c2a28583260d03161bb8323050a2e342be80c50e460d24188818f1716151439f897112da16f42dd81bf038209bc46c88790eca4a0c1158bd084df0a145c6857d018a1c8c1a493a126fa4f245c3826f171d0c8e1428b8d0afa03143918349031e2e2c442888310f248fc941937d279218a41918b8e8693063c5c580c5050a2e342a28b75151e161c0dd8d82858315f49b84285850a14845c980c50e462e5c0c78b8b171247e4472923f0d462e1c271972d0d5e239c43c83490e6e1d6c8b693530f2a3c745c783050a120b042b08035110d0a160c78285069114860c78b8b151e11cc5cb8067192911ce9378ac086932dd41a485810b3a2e5c5c480c51616239491f8473268a2e1a239c0c5069216745cb8b890b022c2c472923f031e1d6c9a98b8f25424bca1a4c34906ef063c5c58b890b222a3a1a4d85d244e2e1a0c7c33b171a03140c78b930e460d245c392272ee616045cb8b890e765eb447488e710fe21e4b7b9811171d0d2619d8b8d018a063c5c993a10af2134446d88d3191644dc4438755171235445cb86d708e6162c547433b8a9e4c3c199c59b2902276c18b418f831e2e340628bc1172e1cec391930f170e2a3c35188d3226e5e0c5c44323a5fe2c4a0c7c18f17c22e5a13ac7510b42492a137c8cb1625063e062873b0e4609bc47388e510f248fc9d08b873022063a137c0c51aa22e22104d26f30ad03165ca82ad172a08245c980c5172e2a3c1ba874d0d361afc5c6858d1712132c43b82ff16ea1ca413788870e824a84a82426f971203145cb8b8d151e16341379893171d09be547936d16fe2e1c2a0982484132e5410483c70e9a0dd4397877717364f141bb867684132e240628b97171a2a3c2c6922d11ca48fcb40818f94ce2e3a062c3dd018a16745c68b89064609d49768b9300ce2e2c1379253031e221cb39820884eb03145c4859d171a4bb45c984cb0646) (ReplayFast.packedGroup 6 0x32e2b185650041006e1ba874d095d00261fd80ed0012335400d83f3220e263c284406b875a2b1a02ad2470aed008e1e683cf0691006e0768009144500361b4806b0b99002600683f900aa0024175808e801312742ae800901960fe402a800d0046071407683fb07e603444ae85072936441c2cb8e250842040469b94ff019a187c01380ad0035034624e855d0196141c24e855d001a108418a40cd963e51145d140098196003401183fb07e608d4004849d0aba033404a8357253e074a066c88d0672073c21186491e69032e0068023038a0fec1f9952d0226213c883920a817f0c642e140958e2636da02ac023038a0fe41fd83f3244a0c1c1cf805508ca5da4137884e80ab0fe41a6868707e60c1c1cf839d004607141fd82f5006a0154bbb8356811f2c7c0094055a68e1d5cb654009801a008c0e283f901da0fec1f987590eae22341aa934729fe45d401685fd2cf609fc0048181143237bc24b400992c60022006c3fb07f2003402a802307e6179c25e81cf0315015669491ca801b0fe41fd9407038a0fec02a83f305d60fe4011873705b212f4165800c80ab03b40e283f300aa023c76184bc811f01541fc84230bce0fcc8e684bc80ab0fe41fd832f1c5a0c0c211849c8047071402a855d07e60fe404a91df05ba0fec05f808f0f86008c0c3817301960334b13883e819b45b461d40cb8aba1cdc07685970a09008e1f983f9012a477c16e80bf0f86071402a855d0e6e03b41fd90b322421d7c893859728c2357c01188b72c6102fe0e280550aba03b41fd8b910eea165c011409585ba0fe40479155163d023e1fc801281070eec0fb407187660eec59b406594be05cc70c4039811e00e2031c5e706da0ff2030c54f2901010e15b91fe8073070c4fa403388da2d5200ec21b25b5004e0058009019a4012004c00b00ca00240098ecf01a2032c8618e39003a172415c8506803b002c009806100ca431410e8f8b00123d0407a812b21924914b9d80710fc621ac86385a70a91004ea39800924fd002e00580650482002c03290c5010600240bb800b0b4a004c85f845d00ca431410e8f8b00123d0407a812b009603bc14184ef0d5e120400e850f0a864d5421d9673238642f420486d100c6371420a8695004220dc0a687d721520424113822b06224ba484590cb04e6074200ec00b0b4a004c85f828301de0194862821d1f1600247a080f50256012c06b801d2f7a42a4113822b21161bcc865401380263b3c00585a500ca431410e8f8b00123d0407a812b0096112c28b899d2192007402180ef006642f414484812d2613f441a831110e6001c3ad854a803b00e4a13875b0039020e86485a7218d00ce23180828027002c0328033217e004c1204083842e034c0a6802080270194862821d1f161694a3980951c72118c009403380161694019845d012900ce00580650481002e00480f90106002c01980091e8251ccb1b859881070194862821d1f16145c85f850f08a2059a005c0f90a1e019410e80431d9e43147c58517217e00247a0812b0072012c05f90a906ba412400581a11f8649fcaf389a30902003c1139355252642f4baf8dc508125a92005c0091e8208747c5812b01f23b3c2878065248a010c05f90a906ba41248628517217e00e402580190b9205ac93f80e71346003c113800b26aa4a4c836808329625d7a05fc065218a08747c580f90a2e42fc92280091e8204ac01c814d017e00642e4927f2186039c1f88c5521760fec865800f0dc208a47e040bf843a3e2c0d680be81f3035c03290c5043a3e2c0048f41025615247b6887081af0194862821d1f1600247a080f5025611542288459081a430c85e90cb02ee122c08f87db0fa2035c9748f2a81af38a493f40bf87e242ea032c04300ca087400485c7017e5ceca39927e817f01942e390c90b96430c0a785a5043a3e2c0048f41025600e4025816b24fe039ca3995e72c4e3b3c240826101a2366c25990bf08be148c0298217001e5b6405f84570542432c119906c80cb010c0a78009188e49fa021c00902ed00cea398150803b00e492f80070faa57da009c46b0501002600980092186051c98480130012430c6cf801d043a172c92290c70afe489c179400980123f0c009803301ce0192019c0090ae2431c0048fc3008600cc00985c71e2500ce0048fc3218e00cc021c1711c7100ce2608013028e00cc39b85030226009c8068013028e044c0138eac80671304120801d002643140a3821d1f1600cc0898a63004e008c056848128e63b3c07c9355217d00ce004810f22da02b4014840e8013004cc2080fb0e6e010c0048cd50b8e035c71c808d2bce589c78e842d03d200ca06bc00901f6004c02198410d063b3c66a85c7218a08747c585a5218e1cdc00e848d01f242fc940843b08b61412004c0130086431cc2087370622007410e8f8b00fa032407680e101ce003c7678e39091a035c27f85c7217a24a4227875b06fa42a409782270011035e260821d1f16431412080f9217e4a0421d4043a18e004c260801d028e087486485a9008649142e68ae703920384b9d404380263ce471c90c9218e03ecc20821d1f1613fc85e844f027e3b3c0708682803b004c06b801d008612ecc20404381ae42f400e90c508a208747c58fc30086432465f801d218a010c8648013028e16942d693092185))))) (q (q (q (ReplayFast.packedGroup 6 0x14d443f86bf0d36097454f83db06f22a241dd87af24422bbc3a0836e86f30f6c9d882dd2ee22b141c48b070766027c3a0964284bb2c3c34d825d15124ec48988ac484bb2c3c02382ab0afa0eec12e82d30f5e004c260800f15de03c400484e686e30dc4c308b0e86e3011c38582aa86df00bc583404786de027c0f38ac506de027c1d980130786270c58786bf06de027c34d8ac50766121454f80130e6e2a2402383c705fe0db41a48b0702ca2bbc1b88ae30be253a46d0437195aa369c2bf8e57288a3a8c202436f86221b7c2e787bb11a644dc4e1865f161d0da61d9919286cb4c9c01c435da64e3a441c98e8e86930db417f875707b65be219cc27f09250c261848103054d0cce1999017205d0cce0d8819f1ef50cbe23580ef00410b7e9fb80c4853f153c033418b853e062a0d1c1a30ace0b7c743432dab5e502208ec73702390ca61ea80f8863f03bcbda4319958602dc60d431586ea03e2181c2c51b92022466942f7804e579216cc009001d0b2e2af901c858f17cc49342b980420d94320429fa0c23aac14f8eb682eb51cc59e404980922cf207ec0fd02e9086e114821b20fd0ade65b85d300310ace4ed8ca680e734dc0a080728543154c3a5894b13b614f2139c2ed2d7d08fe2098d20846f15f400c414d8a9e0cca014c14d0051075646c88e726c50666bfe831c814b4b1c99f40918dbe3a9a037c17102da3802036c4c9036206cc0d58e6e80cb489c9c9405d8d0240aa014c02900ba589caf3837100de019421086b729bd0196014805d188e579c1b8827680bb00a4c20898280530174a39805d01ce01941d7848b07ee0024014806d24e25974b6e944480db00241f88091058a017407383f7074201b40cc409180520174073806518aa0dc424583f707e20e8400481d51062066458f965d27ca119c1398bcc805301941fb8029014a05aa014c05d01ce0fdc1f883a1001200a400982c500db119c63392a080530fc402e80e700ca0ebc245837100de01b446a865b0d1607e4014900c80db0fc402e925301ce01941d7809106e201b433185fb0a09019602e809106e20fdc96f8009046e0fdc07383f10742004c032939a846f039c13b80ad004e044c0b5409180ba4b7c1fb800901221bf4bf080db288a08dcbfa409180ba002407383f7047e122c21c83af1ffa039c8068091005251140fc97f480bb0fdc00983f107ee45d402e800905423854938846718d50a861fb9175163d0176004805d163d06661fb801282b3472470981168217337462f8e7481ef5b9c6f28e5d03320aca048d6dd058d006e00d809101ee024417a810b029601441c781588217042c0048cbc82b311b4842856e82170bdc17896df233e11ec0489665003615cc07bc4a70461024617882f505ee006c00480f70462175c37884e309d259dc37680db012210dc150810b056e0bd4004801b01ee08c42eb80db05e21bc427196770dda0244150810b077a28cc4fa40918012024446183f502a603fc2b68158856f10044288f0a8543002400d80f70462175c27482f7086e0bd406d86ed09c60bc4b3b86f1021a0a8442889e914660e5c07c42a180123c2c20783eb1c620f1207bc2e705ee006c00498a90ba2407c7ef80f705420ddc00c8c3f306654b45c242a18ade0bdc39b85050a120444028859708c64212147c01b08090a2658680190b0a2bb2140c0fb1e3a29ca054c1470012610462396272bce3ce42e380a8810f0a040438d091a5221dc2868737000d021e1448281245e141c9cc836f00123424694856f0ae2137443b87370e6619b4043927f077e3cf4a5c8f348513141c0a7828126120024141cffd0add0a06283854f0b8e5ac468485711a6e15bc23f828107da0fdc8e042818a0e05ac2e392272bce49fa043c0871a1a0a0a043c2811a1a021a140c5070b96153c2e38d090502489ca228d9905e61374b588e490b3e575c4c48ac90b263132043c5070a9e171c6848d29244e023ca22927f040a0e4c69b80868507141c6948d09011e21dc1c1814f0012003c9cc922f261224a4003836f0a1a128c6cc927f0e660fdc07881fb1c660a0c7ac8b211cad0a0e140856f1ffa1c3a140cf5b1bd605b4b138fdc84e710cc76f426f8abe175a12ac0dd01aa3942120c73b2f5a1c8c26d88e684571d9c3598ca0843b1cec1e897ac82930524515421982924d4a054c73727221cdc0548255021e1422054c6b7051e0a4c0f780a905c907a639188e711ca21e491f93a10431074e3a481d1896221da0a4c479090615949904137a0de0ebc1ad411f838a071c00484390df902961a2832d0291005e65285d70031002e9f080a5002e029452e83c50015029608f8737278a029208fd68114ba0dd43a683db13a203e41e29425023e2d8a047c3c5011d02969e18136802f005c3588a5d06ea5a043a6801b17c24f849f68b911362032c18585a316de0954052401786ea1d343308e4a80170dd400d8407002e4e649178a5d029e263c1b793090192443461e8b1f0015070e39b92cb27860a64326813786fa1cdc3a682ff026e2e6c5f8418ba0e2423c1508eda826f1d3409b41858e2e4112031c3c300c506060c290b682cf4a446f841198e4a04620a8c757071504fe0a78c5a823f052c4c341098896137a080c3dd09c103e61ff80090801035e06a8b7681a7291c81e40d18d9649e2066c55313bd) (ReplayFast.packedGroup 6 0x227c43c94f90b36001a011c21b05e605fc0698c1301da303c0058c110e461cec2ca9783095a541447586730d521fac59782f1004613045a280c507b62f6a011c0d3182616544e380ed181e1f048b080c5004615d492a80b70176055487f8c08843705fc0698c1301da303c0058c110e461cec2c9821b0c5208f444386c524ea541447486970ce6217c602843116fa12fc2608c29016e031211ec21b0c52034c60980ed181e002c608873b0479086e0698c130b2605fc0768c0f00163044391873b04ea221c137864518161a84a8286cb180905fe0698c1301da303c0058c110e461cec55b817f05e6164c10d8275110e09bc3228c0b1b0e2f2c1db8b2f2ee2031436697a7070a409213ac0d3182617c4602426f81a6304c39d80ed181e08f60d08c048437301431480d318262adc0bf82f301da303c0058c110e760684443862d18161ab410d92cd0189086e8fc88e9113e217c8f783cf093506863ab94912ea25864b3e80c482ff271c1dc8bca81db05fc55b87bd17960ee407682ad181103b60698c130b1a2f2c39486bf0d361dec252950514a2236c1798741078e008c43f80ec82ff2adc60880d318261cec602978311ca48fc0d082f3138e05fa0d0c0d31826304439d8c052f06239491f88e9113e5fc44438d8702ff1eec5e5413fa6fa348446d88492b110416182810481df162495540d381a6270c60440d381de304406982f30a8a16945f08893000e04fa077cbe101de303a069c275181e034c2e0413f85e630146048583181e2a0c2768067222103be07784d5181103be60286df0b4a132c2769199018a2adc05b8ef30a224c9cbae40ed805e221a069c0d3053e3252069c0d301da0b7a069c6df0d162ae492480d281db04fc23c80ed01de301209fc6df182e5d8c06940ef8dbe441423c8a8301da15e4bb08c1500ce443c1908545183903b623f8299018e1b7c88284791506034c05b858b0b423bc2069d10508f22a0c23f80d3183e0bcc55d857927ee0b7c05b80c71ddd034e16f847f08fa0e2c88284791506034c0238ab7031e0062069c47f0532031cb11407d8ca2193c24e4021804201f40a380d3038e15aa069c02101ce03bc27f84a30a0203b43a68b1d1b32034c5238a03002624241d98b2e819f15f462e40a38b96171c006856e80773f747d481a11dfd008666a80090042171c91340218042579c01d8cd48043263c5d585c70506051c4c7813f0aba00842af84ff17560f1c06780a30c5208e40bf828d1b3224245a3417f851a15040338d9912122d245a587230585028e5d580cf0146386486981870025028e4c784ff0b8e2eac06780a301f657241c193b10e1e36cc86483bb168d04fe06780f9025b0db401440cf931e171c1cd80a3abfe263a02dc06f027e329a01dc05b007500f625a9108807715c401d803d002605fc0b9813f1f6900f6ad780df1d460c3c59e8d890aea0a1c145827b0d163dac26c8c4500f6175c13784ff0a024e1ca0890ed0afe2b4a01dd5af01be3e9c4b0823d061e40b409680df1dfa3a8c00780cf0b4a00f407585c52cee02b489082870056415caf6803b0442028c884403da05a3a8c00780df0696169488c85d709fe140452390f3007a113c4d590b3064e4a741438757068a52d410d87f0861f51140738147238e02b211ed0c1027f039c80a41139fba3da40d78e8880b7153c2cd805b0ba203bcb3b946b027e02b4015802702261cdc28284632aa2008497f823d07865372102c9db00df01bc1024281835e0e4213cc25926f508360a5838e83e745cc90441ef861e0092035c06b1569064e22b84590955018e0c98c2f033e06ac7da4055824a15dc1068054803f0f0ca04801f17c2168c1e1926705e21a2c70a8f1d0aed007e1e185d9078607bca04801f028e5b0419791aa803f0f0c178801f1c36502400586b1050208c42bb401f8786018c1789409065a2f840f981ef00161ac413c8f1d1ae6168c4ad801914921d5cb1f801f0df2518c28f401f8cd2557403e801f0159018ea04968f07b63c4c03141f59f1a3e3c20083ff244e579c70281f5030e0f82200c5691f1a05f47b741b78ade06dc99343ff80da3d84a3981711c090f867c3839b81f661041de95c886b3053c019420986b21afc34d8209152a2dec2c687070e520ee488180c514ba09aa1acc39b11a644dc34d86bf06b203143838a9523f22a4a1acc3e1055a4ec41ac43e1976611cc00c43598f060f841ac8a9487c30e6c46991370d361afc5608b23176e440c2ca8ba686b32a84549926f23f1014e2b0855d00a509ae3bd88d3226e2b0446d887f14a2502c93a83c7176e47dc649421f9ada087a134c30707c20d620c1d66b2c6e175a01cc03912c101be0378f1b030638420fbc22b03ed099e13382691c560994711426984d609a481c4267a08e42241338e3487fb16bc7ec43fb8d4a046487d88c487f31ffc5b843f384ae489a1e8ca01187d0ebe5438ac315620bf458a42af88fe11f4157871e8743130c3658538807f1a9c2bc803e873f0f74066c3750e9a4f8472580cd22810e76525932720a50e5e1f6801287170abc4d8438986da03e2006c5d30b9a3ff4842814f00190de60db856e86e31bf42308619046652c441680312be50dbea4e844109d21bf212ec29b1605011e023825d04ae001c00983b303ce2b1212ec37130c2011c155857d161e)) (q (ReplayFast.packedGroup 6 0x2b7446686a10149030e4e180c31592138c0058ae315ca1cec0e1823f2fce2a4a11fc6cd0f0e16042e641c395ca030c56486af09c6002c571872311ca48fc0e183a70562071400484f3006a60bc37e8a7d30165b720e1c8e5247e239c43c873b0e464bccc088adc8187321457286a70902002c57181c30b0208fc2eb84eb09d2030c20d8a930d9a440c1d380f9080e0f541788ab9185a29f211fc5c9038a00247fe811f0dfa15d456e86290afe08fca5241c3ad6215c42b785d10b9a447418486850d16071400481c709d2610437b839b057101de0e1988506fa1d340058ae12fb62e4434d801922ae01dc4e3897e8387070c570869b03ce44c455c40778d36236c469887f226e49d43c6985500ee2b7c1e3830515b109e613c82ad003109e62be872f0e9a002c1ba8ae10a6a21fc17c87010e4e1ca4928827915ba2a9c4728ac91196079c91f87091a390be62be800b15c214d443f869b2fb62d7c17c897d0e82234c56c8adf226e20a4c2c8ab9078e0f2c182c02f152507562be8ae30e761c8c95281d515c221e400d82f911a644dc93a878728522b7c35d86cd078e096c54942f9a7924df49d48a7d15ba4ebc553425ba9865ae4a6082130616096c6ab4185893e11b40c242ef866615ea172c3e329e90b0e93a88e5247e3b3215dc01b05f10a7e4fa82b329562cf2034c6b726ea01a40124297804a043c1e942798d7e2c5c26885790c521dcc263426b803e27f2121c7250c5a13c20fbd2f3265e0462079d7ef01e6607a0dacd672629062629e952d084904ce1c388e5075a47f43d59166800b4ec436f821b000a06245b98133055615f458d86c3079e06ecc3d82ef11ca134491f8b4926fa07da0c4c1330556001436f81890ea6235c04f8ecd043623745a98889308d062609982ab000a1a6c58d86df16720c8410d41339386001434d8b1b16e604cc3e18485167104ce0028b73000a2c6c36f821b079e2d4c61088e5247e1eec0f3809e81a70fac007400584c21b7c00282d30776034c10d81330b36004c007800919ca0fac0c48a4b2cc6414a0c4d41d056504ce36f821b077600141698013001e00241f580632cc6266a069c3bb000a0b4c13086df0556004c2be800f04ae2e640048b2719ca130427380f10ad500160698133018a2f2436f83bb0436079c10480050b9e0aaa002c6df0b1a15f40dd8005175d04ce0698bc90d7e1b7c290821a81cb001c9c440d391260f74a7a8007293d02861a494913096027a02fc24907961b34911405380a62bbc05085e31931014e07282ab15de017c08b869b00a631dc36080a119321c1c612826b0e021c9c9459783191e4eac47494e901a6217c10182f2814303944e182aa80a7039402982aa80bf0394155805f00a70ee41dd809f00a62d5a02fcaef00be30940ab80a110b23262050c0e5055653d436993f7043e16743d682bb01a60bcc2bf8efa80bf017c0dc80e505562bbc9ff80a10ba204cca8d8322814331dc57781b901ca0aac00d859d1932028417984e3305e5f9cbf0972d312a175c0948bb728e613fc1e783d51bfe180a050c1b9090215fc9d883d516ae07cc20280a12eb61e9c9368e3a80bf039415582970daa0b9cbf382f30afe062461293ab07ae2e9402f81f317de50f4b1b95251e8e2d5a0c4c0e5055606d4577827919320a5c63b97e705e615fc35382e70daa055c1e68671031250145ab82430d6227a48ea8fb0836b2bbc13c8c99052e31dc07282ab2fce0bcc2bf86a705ce1b5414f8c2502ae0f343388189036a50145ab80b3048623b428a95370592462c119849d08210a7e1eb8ba5230659acb1b85d2836b15fc07282ab15de055c1e68189036a2d5c3f4805325164faa14bc27919322bbc5db829718ee034c8c98c25079e0a7c1ae8132853f510c4e483ed1d950a5e13c8aef19322edc1e78c7701a6464c612829f03e60554993856d06ba199476396350e720fdc8838296853f464c1ea8c2484f3039464282aa81cb2bbc2d2857d037609e45db8c770b160a7c61283b3178632640728005822e1a6c002429f95de09e45db8c770b16169414f83e505c90a7e14f88e5061e0c1213ccaef04f2234c8c483c1184a2374444913730f632643a988d70b4a001ca878117308e31da13cc57d058630941e48279137a027a161c2c31d9a027a161c57d05850c8682783c085df1634a2742e58ea64f6c12b91df000d014e0298aef037231dc4498c990bc60b945db93ab17da3092172caef06d20b92029c5a500a50b960f38c2480a70f0cc4182ab05de0bac190857f05e6014c172432185ba00241e18aef065a47fc4b2430fa7560ee404f4305a47e4bcc64793530aae0bca14fcaef193249d4a05829f19250b0e9be9135191e075c5ab429f859e2eda13cc57d076644d49be941f16ae323c46582f284eb1ccc310426fa9a2006211ed16b150d086e0238116839b1514391818f039a2c14568914304562bf20e6d33d146a2b4c1158afe83271d4c3cb410998c2064c08491128343097c69681cc82ff42ac76281ad1f0903b62a280470179034e5778bb7016e31da05dc279264e0e92008c6870d0a524400894c080472adc0bf80d3182603b4607800b18221c8c39d8023110e301436585950342541432286a11815008e10d82f3138e1d640698c1301da303c0058c110e461cec3628c052f06008c47488e70c52) (q (ReplayFast.packedGroup 6 0x35a406e8455027a4aba00bc4e30d5e00d4a8181c50c5222ec00b411b83322b5410f84e308f24c3c587811b0cbe239491f92f3246a2c020cccc8502362c3c0cc86a7158a121454f80130afe507c46d9091113e0f6c4e88a89078a04e41a4823b160d0666642811b00262c3c1df83bd1512027c9a2801b0afe236c4699091226e04e47fe92550cbd04e626091850081046e1d98ac507761aaa04eca8b013a1252076cffd246a0662068c8d7244e074400340c3823607fa052d8870b8a171c811406180aa010436086df00c2019c05280c317fa0344c2a88e911ca48fc1bf821b04821eec34d9103074e21fc9638aad0c6e0aa451b96b51056257c2098a7703b61304168988081a31a6c55480d106fe1782068c72907725412061cd87014b019c02a80610d361b7c02080a515d653a4574862b01a24bcc1d383b91552149410d8bfd0439029602a806129d2019c02091f911ca48fc474889f00aa029457e85f10c5236842af87bb0e622ab2052d84925e60ecc3dd888703ce2aba033c06715e201540308041014a53a458140a58d361b0439380a516126124315889b240e222c91f88b52d6a452437281db04ca0b4454586b70f51029636f81d30436361c55a8c590e29019e578805500c2010456383b329d2019c5818ab525e6236c44f98491b0e2c22033c69b238a236c44f94e922da2c0c0aa984905360c4c5848a8b23662a82030c06115ae1b7c2dc8055008215fc34d86c10dbe019c46d909110fe461424886e31516104c3149535160618dc165821a80cf1eec68e937d226a2ad41d98b031516075c563406180c2015402091f911ca48fc3dd8067154a02942f88d8715a102968fc88e5247e1eec0338aa50b1e1a6c36086df0c52029456792ff14f60eec88187bd043502968fc88e5247e1eec0338aa511d2227c36f98490c6e2b4493b821a80bf4df489a805f159d019e8fc88e5247e23a443f885f2122163c34d84c516f20ea491e88af0afe1a8c215842f045212449be87230832228c32140618d36015402086c115e20bcc26280610b0215fc0338aa900ee347489a937d076629fc57481d7157501de262847111b6234c848885f10fe44dc248849504060ea491e922d24ea0a8c50587cd0869019e34d87290772541478f85330bc1018602086df0ae215bc342869300c26084179857f21ea019c53f8ed52269019e262869b0dbe019c459882b247a18a41688293074e1dfc46d90910922104ca5295350abe2ba431b821a80cf131434d8853247e124448c937d08262aa439a8ae880c30bcc02084c50afe446202ac0410d821b7c00c85a30996015448d891715e21a6c4bf922705e613b41d08d7d0af2370410d853506ea424442f887f2e3642b48c38491230a3cb491e81f122de04f406a84531029017e97f8a7a80ab0064020858309961b7c91384ed22350106020801900aa017c0308ad900ce2b942d1897d244e15e4564406780a2297402880410ea60f6446b806115b2006402f86df01da2b8c2be800718324e2456f4061938e2a9c02f8051105241649d88ae315ba316453e405f80be002c570405f80c22b8c5708041138e2a9c003801b244e2b2402080191d9a236c40092c700a241649d88add14fa5dec47c805f15bd01865708ad900aa014402080192a022b942d1897f244e2b2400d86a311a644dc93a867f15be1b3402fc93d15250156028804100321c0439387290e462b745538ae303ae0c0453e8caf00aa2b841af889d0caa45f45728ac926aa25fc2bc881d15be1b149c1405580a21c8c5718729154e0c046578ad90e4e2b740eb8a7d008200642be83bb0f5e2114572405180a22f8457080550e521c8c5538ae3138e275202ac05117c22b841ee8041003209bc46c88dd10f2222402a8ad900ce4f84571847525062b74314863126222b7c56484a1271215e4bf9405595720154549805117c22b8434d83dd138e2a9c052831280ab01445f08ae1008200648cc8ae30e4609bc46c887900aa4a0cbb28ad880ab01448cc8ae317c22b84314863100c101465728ab900ee2a9c1d6804100323b3446d88d310fe017c54983db00a2002c13c8ae12fb616044bf869b005e04e2028cab900ee2a9c1d6804100323b34469805f15260f6c89b88d910f2236c43f82fd0e522b8c003873b244e2dbcb418ac90d4e030c3ac81d50aaa1e14028853b024a572402a405187b61b64a48912f005e096c230805115c1030e020897f2d4e202203bcab90082006403b8ae30e461cec2be83b30efa234c6c389c7226e2b7c4bf9272814b05541004061a9222b7a020c04113862b92020c04100c2010456c80a515c20ab40f38ae315720ecc61a8d8715bd018656c8743014a5f6c570869b154e1ca43dd83b911b6234cba79505113e1604913856f2d6219e4564846f15c615fc2898dd515be4204b538a9306ca0a9477e40418a9e166c2e881c700822b8c4e3859b00c2153c0528ae1154e0ddca9687bb263a141c46d96db15b9029606185610a82002c57184a7014a171427585cb0ade1a14bf4803506ce10e456f840715ba0e9c0fb40a58186153c56c80a51592129c0058ae30e7e15742b0854106c23ff4314856f1ad216042ce85c7118e2314572923f226e44e43c583a7090d02960058ae30186153c56c873f0aba15842a084e3094e0d84c178ffd0c525b7491a8d690826) (ReplayFast.packedGroup 6 0x1cecb5c414b8afa161c0a5814d060e26c408b93670c363b320a6c587037a3b34469913723124e34a118c40829704e42c38ecd11ba222442a85a3244e15445188a828273161c0dd857d060e45544d88257022e40bc2a28089224104b6365922080575dc4b53912f0426273436c802a8257101c02280f8824b306c3878b0a824730ac65482cf1946046e3bc921911a60f3489b87f6822302544cd410d8ea629241ee94f501eb0334661402ba6aa00ac01887172d921a1cb6640cba9ea006434d88db10fe607c46c88790e4634bc318820115d502c627485d681173b047c081951ff1020e8758a8a808b032c1f58009021a3c2c04581610026011404183d513fa54b459e8962810703a400d83dd07d60f1c1689377016245c404183d707460aec18088d081970fac004810d1e16006c1ed80f4808b0fac004810d1e16022c07481610036004c1f787772b5e2cf4065804504fe03d491c870881970fac1f7821512c60bac12983a30196127a022c72f02220cc4382849f030a0112041cb3b00e21f0c5cf8082821b0fac004817707aa03ec1f580130012456207ac235067103b61a18f2e81cf18a431b971e81bb03e4021840481b70af41f69182813b03145638a790d9a0b4c04e81bd06ea0a3a06bc6fd0eea0562060c0e1099a0302049cac7156a2a2c39480ec8087010c12b809300860fd4055c7770b45028e52e8256813b29e4bc38ac48127010c049875b04ad024e1f5819317c2024c1cf821b022e4bdc1f5800923fe292c07e974301fe049c7538ca4812b292cad880fc81270fac92983f5055600643a38e6b0126154c97b8fe919122eec6518c7b086202dc7698a5d079230aa049c74722b9010ec30801b008601d402180950126002404e95a9203d0276ad7800918e502560048043012a01d4817409580120fac1fa8093013a329c1aa822f203e052c04a409d87ea0fac1aa822f00120bbc049809d203e083415b409d8012024cc21809d1b760b8204ecc5107fa60ca04ad01f071e32da049c09300860fac004801905de0064a0e8062812701e41f580090032018c98d899a80870fac02183f5012615dcbc5847f087d024e02183f507d6441c184816480870fd41f5809d01461d6400480191336024c02180950ce9028e3ac8123024a0fac2b7800908fe11f4012901f196e081c1c7409d801215dc23f80ab06e502260268021001204b40a783ed0aa64c240e4939901c2022404e82d901ae095c66980a321c23bfc7d481ad20f9035e669858106aa028e37e901306e2185c29f409d809a14ac004814f00424c241418089825a008402683ed2732053c0e480e101124c242a980f10a8206e408b809d014614bc4c4804118f6321c2c6873b0e460b02051c09d004204b4004804d07da4e640a781c901c202242a982d901e2039c98483550146269c073875904d2476c0a8853f078a1a7c8f18edd1e11028e1aa850f20261d5429f86192a462d0c0de90d71f2238fc7a590e3025603d401b8dbc813b0084026855304ad0226bb28e5f24a6389a026c021125201341cf85a280eb0f444f1404d804224a4397874d09b900ce8708eff035a3ea2010c009025a053c2e585c7038e00cc2af854f0aba008424e80870146022404e83ed01ae1ae402d8359047245c420e866301b601d402640db9ee6023a06bd6b12b923f7c2b780271c161a14349840304720a441e2409d9fbe49fa044c54f0042071c2e380891fbe058a044c0330a9e00842ae849d011200f41cb94f481134e6c754807080fb06cc74440338a9e00ca025c04b1c1500ce03e83ed2762071c1838bff00fa0fb4096802100120e0c0e385c70b96053c0378d3706aa00cc0b186fd1c161c3a03ec12d0651012eb1286b8807b216c4064035809600dc09780d6802f0acc829400d808200d400b811b0e4601f42bf86a311a644dc58585810ade5ac400692fb09d23bf421d803c80fb01f46428af080fb3214044873f08e21a9c391857f0d46006c46d88d92122227c43c809d0dfa18a43b088cf0a822c2403e85d6813b130409c809c81131cfc23886a70e4612046428ac701122a84086815506262ad439b814d01b6142428289db26aa037206dc37b0a8215842e585c5094e036c5b4856f2fd2194432c8a8b16120fec581414d8d4e120409e85410aba15841b086290afe30c209ec7370bae141408f80092c5e2e8437e410d8aea1a14345810d0df6129c00485d6821b15d423e857109021714af6911d2b5e03762bf911481131b5417380dd02aa15c42ba85810d2611f47fe97e9098213ac97d85c50c520b2488e84b701120434584820f081d037606e8ac681db0ec47eb40dd93a20f6c545824707621c0c3bd82fb11b6273438c4035802e12040a6401782361c8c00b80350d5e138c020930f29be087c57884790826138c91a842116061a8406e82f5094e134a06ed82f2fc21b443148b09056a17b201ac017190a2b5a00bc017008200d4469913723f205341794035802e1c8c01a8c6514f64bcc5678013077e60a44e88518806b0eec53d83b32762008a00bc0410d961cec39186af09c611e4987972b29be51cc9aa89890b021e1c47488e711ca4b1c43c923f246a45b421082c7002e00d4b13921d05620e9c25380ed080d00d6bf3834b09c61c8c36f826105e21dc4a5c85f5001e1bf418e84cf14e218a410b90770ec6)))) (q (q (ReplayFast.packedGroup 6 0x8c6bc78014845f48c400a422d85c6005210fc6df304108765f780148037006c00a421b97b6005210bc8330029084eb968014841f08c400a420d8dbe0b52104d0850029081e36f8f3083b31b7c0ec4203974a00520ffca53002907ee7fe801483e31b7c7a141efa50a00520f0c2ed0029077e36f965683bb1b7c77141d7870200520eac6df0d3d074e36f8a1a83a3585400a41c38dbe15320ded537002906b6c3480148333276400a419797c200520c9c98d00290616b92801482cb23cc00a416391da00520abc6df068d054636f866a829b1b5400a414b8da2005209cc6b100290496357801482471ab400a411d8dbe1b7208dc4e30029045e36f866c82231b7c331410f89d6005207ac6f90029033e37e801481871c8c394809e817b030ca88854d0179030e05e80b5154215345df858b176102f605e801503ce082205ec0b515422ee42c88bb0816f0c340f740b5816a0f8c06640b5816a0b943a983d9000e1e6205ac75307b250bc9b74065ad620192058c55d016101c60d8828080c7006c97140518e8632ea01ec70103c100ae2f28126803b04746d84015802a271c00e8ab10a9a00642be802b0b421e6c1ee9389244e2a74582804127522b4c2ee88db11a61a9c23897b323f628ec561402b938e2ac42a680190afa2c349d488d3226e00ac1c188290e1e203a015c9c71562153458680190afa4ea4469913700a216249f6802a803b5d8c4e385cf00c601c401e801d18022f4c5e18bea803b271c2e78071003a26c4185872f0aa647ac14c803d037a4e6c39480c3016a45b435b82a1196228ca05ac0b5274e26f446d88d311ba310460d8c0f1856217c89b8398816b15f48f840718b021c3c91383b302ae485445288df00e24d1406793a680e330042c68bea80d31d6405a4063938e173c3ac80690b021c3c2aa807107b6018c05ad1d90ab501c65e38bbb14622e02031c3b30706004c038808902220bbc59a806280e3489c18b4069a7da00764e385cf003900f64e385cf1052007608d80070afa449200ac0bd01ea270c1568117007a005400e802b11ca48fc9cd873b0e4644e43bd92f30cde01c4115806880e32f745698cd7181d00ae08b9429101e0f34092401d855a045c00a873b138600f407a80b70e460bfc6c3962f003a1e1c472923f0d4600ac88192f300d208ac13693b680d330cc5f68afe80570e9c1d980712812031401182dd021e01a200ec6cb0d8a320a00ac9c301ea02dc1568117161a325c6438c41178e00546c38cb927f62dc4354824707ce1b1c2ee889f2006628c0a54015816e270c5e383db055a045c64b873f01ea31046438a6f14d62c3401e872318020bf41d6802b197217743638431027205341158c710d4e11c4091826105ba15fc0ab9345219a425cabb88db11b2092c126885f113e177c9fa80b507be13ec00a801c8247270c15680b701ea2c346438c01178e00ac1ed8c41027205341158c710d4e32e464b8b71048e048a0a6cc97197210c42ee8c41075a0bf408b873f178e29bc53587231966198cc518d751136457c44587112ef65ad427c84fb16e2077c0ee82dd2132625c16b824d002904e689691e308823fa42ba8081237a141a015c3db225e00acb61977f16ca56bc6fb4123990e1774363812302aa15d423786930d1611fc45396cd113648a2091c3ad05fa045c391870281eb02dc4e182ad022e0e0c0f393b107aa1c3c0f980f5192e321c6008bc716e20b3c65c812319665decac598a28247325c6438cb908621ccc115872b18e25b1c1fc857f1c8903d608b87230e7603d436586c5175a0b3c64140c380e20a640de80c311a644dc8c4940102460eba07ac78711ca48fc061d39709e61a8c90e822b168d02de14c89c301862c3464380b701ea079c9d8830707aa02ec0f9815b1dbe053409c96c707f237a42bf8c708273270c9d9822b103604e474f8e73032e3a2c01083f73082053e8838508829b1e9ca9694ff120504e60fd807f283a08b207ac9c301862c3415681170e46310409188a511be03d2091c3c1188103d635183b318e24bcc09c40c3938600f414c82ad022e1c8c39d86cd0f0e239491f80c3037a1b343c388e5247e457c14c86a301ea0f0460d8023063245b411597d302aa30cc5ce866481eb2b0c56998090f65030e14c81e727620c1c1ea80bb018608f455840c3879e3b7c05b8be32d462d4205ec0bd191203d45f5801902460e7c06180070d761b6c36b8c7b244e2eec65185910862317405b934508e21c32091c0f517d60ee439480191952164c3a1811b13620bec1838c2b079a5a0a08dcca917d60ee43948117000e489c62e905f0afe5e448188bbb079a048a07ac01903ce224c6158ca902ae0f342c987b2817b03d40f38d870f7a224c52481170e72046c05e814d192e2f0c611414d83761c8c2be85870a8a4d9c1609891029731c409cc22b196502f608b87230afa24e449a8aed161a0a2405e81cd09ae4d942dd81e90581046e5b593a111a644dc08d8aed09ae2c3208dd3a111ba222435387230afa046c64b858726cd03d609c83dd01e904e609c8aed15622c341dc8ecd11a644dc26b867f0d9a2a741679771078a004a09cc57d02962f9c600858717861d0c5e993b102722ca49cb92a31701052e394814b192e16345188ecd18462364469830707aa21e489b89b124ea61ec08b94cd176a) (q (ReplayFast.packedGroup 6 0x45b4587818f15ad017e00c803d00063b3455a4059807a000c55a916b007a000c02a8ac704c2000c01e803f16121d5c55a806701e9015601e8003007e2c243ab8ab500324ec42be8a8b276a236c848900101a22b5a023c03d00062ad417e8383007e2c2404983132ee22a8201fc03d00062ad43948019008e01ac02a8b0f046e4e9c46c8879007e2bc42a29283023218a4581931115ae063c020403f80be010402c801b0eb200f402a8003156a011c0358237274e234c8c48ac70bba1ca4003806315ae00fc75e80bd1541018e01e800308f2064c2bb91811541017e020803d00aa000c55a804700d608dc9d388d3158e0bf454580930d5243ec0aa846f000e15da02cc003007a0154587804700d62ad400c86bd0c623c7c265804080ab00f40018ab5008e01ac00587292292236c43f802f86ea00ba023c03d00060c1c02389b1161d011e00c857d007a000c55a93b115164ed446c887911b6200496381ef0e52011cbbd8b0302460894550824500aa2bc4941862926221804a1f8ad680ab00f400180190afa4ec45458ab5276a236c963977b20b22c0a01fc03d000600641e383db007d011e00c803d00062ad448c88db113e1af434d87290e7a0ed460c86310d1215042a281b508522bc456b813f0eb20624581403d807a011cbb180551551011e02c819707ba03340238019020207f42be8a1e80b300f41ee80cd00aa016450789c7065a2bac12b936a80b32abcbdc8aa880ab0f740208197019a011c39180190a8a160c2be9850807b015401e819700821b0400c84cb07ba0334023869b016a016402f8887075a58741898f1f02aa032c100875d039a2baa02fc197008200641ee80cd008e08dc1da4059816a0b7c54d83ad193901561888cd0807b0c441ee80cd01c900be39780190082015479685531021008e10b8193063e06f2001c003138e008c3c180608047000c4e38003049a008c001831100321e0c0178c4b0016361c2be83b322ae016446d88d911a6237444f8879226e222420f897f0afa178493a803d15fa2c1c57581c1037e1c9c2a28c311a5e18f431f959e805f002c10c802e807b49d42de8b070a8a2baa017c01900460ecc2be921f11a644dc2f0897f0259008e00181e700060064483890b05fe271c4d88d8715762b143fe88870b0a15f4391854524ea090c278936516be0b042dd88e503d22afc314923f255a08ac02f4003846e000c059809f0e52006405d877d11a644dc011802f007a1d5c0058063169e053453a4063958a3544020403d8032027c0598003046e02ec011802f0e521df446d92c700821624256800b030a2a240508b00805f1ca43be88db10fe1a6c3d7802f15762d3c54a94910c52607c020402f8d361ca43be88dd1112234c89b88db10fe1d54020858930025fbc79684cb0636358c05c85410c5216fc8f481b90e5a52441e38783013a2d3c53a88ff007a2a62011c09f0e5208dc00c80bb0efa237444488d91032236c43f800304c2008c5a7827100c61a6c3d780c5005e01048d985892fde3cb4265831b11fe0362017c6bf0d36234c89b88db10fe01042c4980100ee0f1c0178a9080c7006411b809f00462d3c05d80030272018c0208589095a35ba062d7711529008e04f8729046e006405d877d000602cc062802301e604e403180ef158903ce35387af1572162403b40c58166027c3948237003202ec3be88dd1112234c89b88db10fe000c8d980c50d9a19fc55d80410b1212b4562800b06ea1a6c39780f281770ee404f40038006027c00c82c304620062001c019046200642be80b3013e006444381330dd60f1c1d682fd05d2000c49887290efa236c46988dd10fe44dc44480bb150a0b740968739017a1a6c02097ef1e5a132c18d80d988b216fc11480d92a8d04b60b187868177027c0598887075a006405d812d008102ee39486a9075a1df446e888911b621fc498873b0e862c1c575800b06ea00f40208afd0e5a03ca05cd2a5008d02ce9d880190462027c00c8ecd11a644dc46d887f10be0ee405d82590172080c0ff80b300821b2c585800b24022b5205cc3d704b21ca434d86bf04c61e8405c40bb813e00642be80bb00824a940238ecd11ba222446d887f2fde3cb42a08629148502ee04f80191d9a234c89b927511b6424400d804130022c2c1e3800b000e197c5838a89060e460c0a591f30176056c56a8165034208440c58a9e813f027c4b1809f03df4ec410a409f803207bc04f821b045e2ab435092f311b6234c43f913707b6002c35f9857155200bc5578a65008108be0f7809f045e0062118c589008108be1ba821b045e1a6c396857d29ae1ebc46d88dd155221fc44480f30081086e546800b0d3612145518231155a086c55284d10af22e649d88a7684631a6c2428aa325e6236c43f93b114ee0b4c18d8aa684372a34005869b090a2a8c9d89197115907be00c80ef81de010201fcad7007e2a820b1c6cb0081053614d8253153103d6129825c817b093c0b1814d03de04e410d80f528e6279415789ed046102c636f80bc802b02c400a400d801a005209ec13d00290896112801484a709d400a424d84d60052008c0110029073636f81cc80c7018c00a401f803e0052125c36f002909061b88014847f13d400a41598dbe056211ec303002908ee13980148017002c00a411f823e005211ad72f0029) (ReplayFast.packedGroup 6 0x640b794731cb1006602f8019000600840e281c70012018c032805528e6008c005831106da0d540338fb91ece3f4c4fc8e0f1f7a04c401b80d51b9629340218fda80cf29047e3406580ca018c0018fc700fa3f72032c05f00c6019400589db003200842d84065a4c20302031c05f00060fc41f680db0016271c24795af1c92044a030c3ed2811017e00c85d10006017c27b895b00c20f540054061828a1cdc4e383511079017e02f89db052a000a02fd4731185008e001920d07aa4984343868d0046025c02a40198aee00640304047938e002a00cc0db0016271c06d800b08fe5dac917800900be5e2c21d8019010a1a2c349800300aa04141f883ed004a07ec1988047039e07b40ec406180060a5400cc0191472002a00cc06113b6281c23f868b0d265e2c001873704fa224c254835300ea5b34063801909ed01864ed847f2f16009451c800b138e049cb698081028611fc39b8085066a1da4285405f8d0a1a4c34584d908f2423498483250005017697d81fa80b7037403a80191e9a037200cc003003234dc7ee40599e923c640d38e68805f00bc0388e77033a3dba02ac06d034500fe01f8b6080a3147466e40479c26297c0d28e42808301042eb808d0ada579cc3f841d0002166c35b9635003e02a4284949b0e6e002c0ad9381004a0fc402282508083166c2ae855f0ac20144020801f008e08ec0f080cf035a052c3468129047219a4af894dd0e6607ac23b850c808f0144020856d003e171c02385b330fd01462e3801f0269011ea3980030b8e0104ad88e97011a157c05680e9001e1b848c781f103aa1ccc023401f8786007a023c7570ce90106a3985c700060acc59e403f92a2404201cd4d307b60bfc5f885e6803f0efc005401d8016006c1e189fd2812007c78987590039008e0c68002801b489cb58911d0b99002e0208055007e008c02a92a1008e2f3c01c80510016001c00695150006163492d8bcc80ab00e41cb80408047014401c80470046023a028c04107b6011c01c804107da004c5e7922f001a000ca8a92a1179a0834b154047807201041f68013008200e41f6800d308249fc02392a1163e00e40e381c5004200a40dc800d02aa000caf380730f2a3dac35b930f02062f342b7982d0b922f5ca6f86650e721cec3a181370eea014a023c03900820034c2094b92c6e00241f681c5038e004c58f824f0332011caf38f6b2b8a1adc2b785c929be574c1664047a7ce0a34bcb805c808711145aa404180720104044800d3082011c9178042808f00e40208089001a610402385cd2de215bc23c911c808f003401c804101126104014859b1a6e053a021c4b904ae0192020c039005203e201cc039001a01046f891b5025501060068f1d007205da01fc3dd17ad00f63199833007e06c40cf8b351c06381a01cc039197a0034a8d80410bae00348de807f0336546ca96803d00720f14a5c8003043e1adc99081f919f63c24022839c808300348de803d0122003402080070e5e546c80e804301f6057c04d91bd0102066c01c83c52de23e5421386b50522569c8f5404198fe003201fc0a70c6500f601c803d2a5a32f201ec3c500720034001803d236a0fa410e9327067d00f601f8039003600341e28405007a197409c82612de2000c1a590df0a6232f4c528965027600dc8de80fb044e05f40408a33255e40a40a5844b087a406a01fc01b001d00f609c82bf042e4c9a01cc00d3086003c001800d2de20f142fa947304f60a2c01c83e90cce27a43c9803d007e166caf695d70bad00fe0558256807b00fc001800d078a17d4a39827b051600e433389e90f2600f412b85a301e225ba01ec03f000600341e285f528e609ecc21828b1e3a00e41f4803d0cce27a4790879307b604743ab835b0c2a082c84190f50b8a054c13b403f800600341e285f528e609ecc21828b1e3a00e41f4803d050e199c4f482610296002c003859b049600fc08d90f4807f3c0c6df8eb51d2a326c16d92af1026208c01f84491e4e022c9098fe6807f3fdc7f291d71e4900f6001803d032a00342fa92c1001a000c78e85f528e603b201ec003001a3c742fa9473007a05e4076403da8e63bf201cc00d28e6000c2fa8a4a805f01c40cf81b31ce10036017800d007254b40ba800280730034653402f801a27d200cd0e1034e3bfa006c571003200341f681c7000600bc77a8d10805f54b48b6805a80330034003800b0052001c0448775245e4e6400c85471b1d0066044874922b90036009800d074e000c0b5952d007205cc0c38a151c2100361d38f0b074e000ca3981612a5a2cf2001c00d1386000a006c003001a070c030400d8006002c0064003807a000c01781e7158e0bfc39b8019007e2c240208b03275e2a2c04186a9048e15f48ab88db1002271c4d8814915e22c3c0288ad70a8a483c8ad8c190c52076c0e84041807a000c01789c715e200fc58481e7158e0bfc00c89b1161e0ecc2a281f6807f361c017c003007a00fc5848ab50e52006402a80410afa3b3446d88d3212221fc8c4802f000e1554913806915ae1a9c800918727625dc4563804715423af40b48d0e805f00f4017800a808f00f40018ab5158e0bf403593ef008d0156001803d007e2c2455a8af10082168c02a8ac700d60bf402c8a8b2ee22a84124805f11a646241c68155093200f400180191362))) (q (ReplayFast.packedGroup 6 0x361c02c834f06963a5c64d98a50322399c370833d06c6463c4108825022211b40a881dd233a582c2f4898503ca13fc8284029855a009e12b802394ba1d34524800a803b002c4e380230b02095c013820f003a002c952801300a60ecc3e193af0f9625f2013c2570046002c013801316760ecc2f393af1886039c0ed9839186d009e00589c704ae093459d8012804715f400ec003002f00fc005801d13b6005c030804304ae0fdc4e3805a802f00744ed802304ae005c0b04023803a002c39b8019166a2d0200ec035007e00bc00e80230032199c93d80df015d008e00c96f129720aac005922f273200241f895e707da004c14b8b31004e02640eb94dd0052045c6e780752391007601780350016095c01e8023245e4e6400483f10026453400e81df008e5bc4af3829710ba0a3470a89810bee045a023c02f007a008c005825707e24534082840e8047095c00b8022807b095c5988012805f00bc01e825700870e24005403d803200ceb1b8032805f00d40218019005e49ec06f80fb0079010e12b801720a500fe449800a806b043400589c7132d00a6014804c8063002c015c005000500a60018005008d008e0248002802f04d478e8176802342d472c8fa92236448c22a8034800f00840e3859b10ba1e3c0ab84a31b320bcc20b9114800b0014906825f07aa0c1c9d88017004657940334005800e079c1ea8011005246d4002836b1495004600383d527620d54008801b004b292c0e984048037006c202401183ce61049d8962707aa001493e400783ce0f5418393b10022589cc2081411a6e00a414295251be6001c19d93b103ce5494014814107aa00147a681c92612032404482d9209a436c1a58f4b2156435c1108114800f4ec40f383d5060e00440a08a5d1a6e00a414295253082589c0048005016a099c05f8b2d0676001c592858d1699004600893b1004a589403c833b283900964ed83d5000a18ca008ca5d07aa4ec400289db0302059c1f996c6800b000c52e8025078e00144cd81e70022001a012c025069a1a1c933805d121e001424340258022297412b8003000a0f1c4cd802500ba4c9a012c011077a001402f8a5d000d001600883c7000a00941fb831503ce001a012c00500220f1c05180f8800b0024002802507ee0152012c02502820f1c0028009002202d407c805b011200649848395268e29741ab82410a6d00961e3800300ba0064a8a8032800b0f1c0e5802900ba0f1c00c80032a2a00cc00493b1078e03e400c9627072a0174008922f2732000c04483a7016a050407f91dd1a06297482a835703fa0b640619149000a009446d889f0c1e057419b802b040e2d745b6858d02b10046008800c804b0b4c0314011802201741e393ff000600fc00085d700a235cc86f40118b3617241e393b103e6589c0128235002100969d881c700420714012803100c900961e381f302b6057400483ab016e00949b798410096010c02b94a480cb4ec400181c7001201741e3830703ce00a40328c490046019e1028d1080cb6104b138d3703c60d541198e0b019d017618389b127560174003837880bb0f1c8aa800d00ba498400093ab0006175c028947321bd017600f81f32c6e0174101406381623fca02ec1f3000205740e28009038e589c4d28e0b058a41bc0434055847e0d32028c0950bad00062e4805500a2017465e808d01d646a41c996f1001609f40008341066901762cd805500a20e4cb7895ed0016000cb3585c50b92276cad98f1d0656034c02e85311bfa0b4409d8a4f0b4a00dc0be8dbf2e7e4cdc80d844b23c901762e48965000501462e481770b92004c0bd805121e901562e4805d02ee1724b35805480bb59ac2e4801f2daa32f402ac00313b6292a028c4e5026a480c78e403b801a00ec2e385c90022018a020c5f5145900ee01d8011001a000c2cd85812c5e00fc00a90f500825d6a00ac00b0696000c8a58135197a28b4ad9832b1496259429898a5006e05f419e8e9d1fd6088c2d2801b002a034c730843b255e406c22591a5014a40a201dc01128e600ec02e80550ae90046028805d0076006c7c98575002a01ec03c810f03064c9c14e822d019e0f5c008949280a3006c006859b00a217242e381c5038e01940fd80cf0aea079cc2094a5293648cc09b4051801a080c00d859b07aa01442024065ac6a56bc23e81210411018e09e800a80bb03847c94059a64e15d2028c003073a1e9c07e4043847231e2019c0331a9e3b7c0d78f90801b0034021833b009a002c39b8106801b079c19d801900866104026800c80870cec021801928e6014402ac0af24f5014600c81b70087000c021802f12b601441c98055244e007cbad405180860144913975b0215014602193b112b6042c0288f1d01ed01564ad94b90c0a03ec1534043803256a42e8403f856605d44fa402f805e00fa01dc68501c60172011c3a50d0e1a3412c80968033017c51c800b007600644ed80608033017c01d83ed0006006401181a5035239fc009947302de382201dc0190006008c0d581a5007651cc0fa89db1a7500ee00c8003004606ac0d48ede804700ec1ea803b0046276c02f8061001500ee01189db007651cc5b3403b8046276c00c800300b205b401d81a721b900ee00c80030046276c02c816d1df5008e001802300aa392402f402380be0fb400980030076) (q (ReplayFast.packedGroup 4 0x342e4859b065a4f840058007042604f2005cf1d2041001e2e48009000e004a002c00100060014005836d0255000600d80150002618400f8003003200140aa800b06da271c06e83c707b6008c00b81bb0a3640bc2c380531772309c5ac857d0d523dda00dc00100190056000800d002a0fdc1f6800130c2000c00c89c700b600ca00ac01f00560f12000c001011200549f08256802b005400083f701120fb4004801f038a071c2e4859b27c2000c002800b0622006c007802506aa34448f68559295601bc4c88fe104aa0cac1038b55006e05c47db8445009e3efc1108894804b53fc17b82048037000c002800b000202242cd85c9038e07141f683f70012007c067811f003656bca7f8f73005a412a00dc73700360d5200ac00107ee02241f68009003e589c001800500165bc4a5c83110e6e50944e382571a6e361c0e281c70b9258dc1aa8443002a033c11e8a70802b293c0bf8015003741bc2824015801e095472190d3021204bc01b8a4c8003007c001800500160db4000801b053e010401283548003009c001801f002a175c000829e802b0114013801f00060014005836d00520f6c14f85c5005e07ec067800b1b0e0164b78800b0b36160401d8015024a537c78e95f11ee500be2e2800b05fe1cdc1888003001e0a7c020856d0e3e) (ReplayFast.packedGroup 2 0x620004a04836d1b0e276c001874d0071000e0038031000a271c02680012812276c0a38d87261233547898ccf03ce000c004836d002e002c50080d70026003c0ea80108017001c01881e70002333c00e40078062079c00280012812051c2f38021038e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38313 : (runProg 6 (evenMask 217) (s38313,get4 s38313 0) p38313).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H4_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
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
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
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
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1173 := (m.upC 22 1 [18, 30, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2419 := (m.upC 46 0 [42, 38, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [36, 20] (by decide))
  have Z2736 := (m.lowC 52 0 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2737 := (m.upC 52 1 [53, 54] (by decide))
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 48] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2747 := (m.upC 52 1 [48, 36] (by decide))
  have Z2748 := (m.upC 52 1 [48, 20] (by decide))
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
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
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
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4055 := (m.poolC true [14, 22] [2] 0 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4065 := (m.poolC true [14, 28] [1] 0 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4067 := (m.poolC true [14, 28] [2] 0 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4087 := (m.poolC true [14, 42] [2] 0 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4093 := (m.poolC true [14, 47] [1] 0 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4095 := (m.poolC true [14, 47] [2] 0 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4103 := (m.poolC true [14, 50] [2] 0 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4105 := (m.poolC true [14, 55] [1] 0 0 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4107 := (m.poolC true [14, 55] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4119 := (m.poolC true [14, 62] [2] 0 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4148 := (m.poolC true [21, 38] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4197 := (m.poolC true [22, 28] [1] 0 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4199 := (m.poolC true [22, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4479 := (m.poolC true [37, 42] [2] 0 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4487 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4601 := (m.poolC true [42, 50] [1] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [1] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [1] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [2] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [22, 37, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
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
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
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
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6661 := (m.poolC false [39, 46] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [48] 0 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h14 h62 h64 h78 h79 h91 h96 h103 h106 h109 h110 h128
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u45 := (R u109 Z2295 109)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u125 := (R u121 (R u117 (R u109 Z3148 109) 117) 121)
  have u126 := (R u62 Z3158 62)
  have u105 := (R u121 (R u109 (R u106 Z2115 106) 109) 121)
  have good : Claims4 f s38313 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3531,(R Z7449 u110 110),(R u1 Z5 1)⟩,⟨Z930,(R Z4533 u103 103),Z930,Z930⟩,⟨(R (R u96 Z1655 96) u128 128),Z5414,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,⟨Z2608,(R (R Z6747 u64 64) u128 128),Z2608,Z2608⟩⟩,⟨⟨(R u68 Z172 68),Z3758,Z7634,(R u68 Z172 68)⟩,⟨Z1115,(R Z4914 u79 79),Z1115,Z1115⟩,⟨Z1924,(R Z5742 u103 103),Z1924,Z1924⟩,⟨(R u117 Z2737 117),Z6917,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4056 u79 79),(R Z7823 u110 110),(R u65 Z427 65)⟩,⟨(R u121 Z1268 121),(R Z5044 u79 79),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u106 Z2178 106),Z6126,(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R u57 Z2914 57),(R (R Z7036 u64 64) u128 128),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u14 Z669 14),Z4230,(R u14 Z669 14),(R u14 Z669 14)⟩,⟨(R u96 Z1439 96),Z5204,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2401,Z6486,Z2401,Z2401⟩,⟨(R u62 (R Z3183 u61 61) 62),Z7242,(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3582,Z7476,(R u65 Z25 65)⟩,⟨(R u4 Z982 4),Z4608,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u106 Z1749 106),Z5554,(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2661,Z6796,Z2661,Z2661⟩⟩,⟨⟨(R u14 Z248 14),Z3791,(R (R (R Z7684 u64 64) u110 110) u128 128),(R u14 Z248 14)⟩,⟨Z1135,(R Z4936 u79 79),Z1135,Z1135⟩,⟨(R Z1971 u110 110),Z5842,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u62 (R u53 Z2758 53) 62),Z6952,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4094 u79 79),(R (R (R Z7845 u64 64) u110 110) u128 128),(R Z518 u27 27)⟩,⟨Z1319,Z5076,Z1319,Z1319⟩,⟨Z2212,Z6222,Z2212,Z2212⟩,⟨Z2946,Z7072,Z2946,Z2946⟩⟩,⟨⟨Z716,Z4280,Z716,Z716⟩,⟨(R Z1497 u125 125),Z5253,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u109 Z2439 109),Z6562,(R u109 Z2439 109),(R u109 Z2439 109)⟩,⟨Z3318,(R (R Z7286 u64 64) u128 128),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3637,Z7513,(R u68 (R u65 Z63 65) 68)⟩,⟨Z1018,Z4673,Z1018,Z1018⟩,⟨(R Z1816 u103 103),Z5583,(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2684,Z6860,Z2684,Z2684⟩⟩,⟨⟨(R Z328 u79 79),Z3837,(R Z7755 u110 110),(R Z328 u79 79)⟩,⟨Z1173,(R Z4974 u79 79),Z1173,Z1173⟩,⟨Z2030,Z5958,Z2030,Z2030⟩,⟨(R u53 Z2809 53),Z6986,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4118 u79 79),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u91 Z1374 91),Z5131,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2242,Z6318,Z2242,Z2242⟩,⟨(R u57 Z3010 57),(R (R Z7136 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u14 Z773 14),Z4398,(R u14 Z773 14),(R u14 Z773 14)⟩,⟨Z1531,Z5300,Z1531,Z1531⟩,⟨(R Z2479 u64 64),Z6661,(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3373,(R Z7358 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3686,Z7575,(R u4 Z154 4)⟩,⟨Z1076,Z4708,Z1076,Z1076⟩,⟨(R u68 Z1854 68),Z5692,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2710,Z6889,Z2710,Z2710⟩⟩,⟨⟨(R u68 Z365 68),Z3880,(R (R Z7795 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u96 Z1213 96),(R (R Z5008 u79 79) u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2068,Z6022,Z2068,Z2068⟩,⟨Z2878,Z7009,Z2878,Z2878⟩⟩,⟨⟨(R u14 Z653 14),Z4174,(R u14 Z653 14),(R u14 Z653 14)⟩,⟨Z1394,Z5177,Z1394,Z1394⟩,⟨(R u106 Z2281 106),Z6390,(R u106 Z2281 106),(R u106 Z2281 106)⟩,⟨(R Z3073 u64 64),Z7179,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z882,Z4492,Z882,Z882⟩,⟨(R u91 Z1590 91),(R Z5366 u103 103),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6716,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3428,Z7399,Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3539,Z7458,(R u1 Z11 1)⟩,⟨(R u91 Z948 91),(R Z4540 u103 103),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨Z1659,Z5525,Z1659,Z1659⟩,⟨Z2613,(R (R Z6763 u64 64) u128 128),Z2613,Z2613⟩⟩,⟨⟨(R u1 Z186 1),Z3762,Z7643,(R u1 Z186 1)⟩,⟨Z1121,(R Z4918 u79 79),Z1121,Z1121⟩,⟨Z1935,Z5798,Z1935,Z1935⟩,⟨(R u117 Z2742 117),(R (R Z6931 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R Z464 u42 42),(R Z4066 u79 79),(R (R (R Z7829 u64 64) u110 110) u128 128),(R Z464 u42 42)⟩,⟨(R u121 (R u91 Z1276 91) 121),(R Z5050 u79 79),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R (R u106 (R Z2185 u105 105) 106) u110 110),Z6146,(R (R u106 (R Z2185 u105 105) 106) u110 110),(R (R u106 (R Z2185 u105 105) 106) u110 110)⟩,⟨(R u57 Z2920 57),Z7048,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u14 Z676 14),Z4238,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R Z1470 u61 61),(R Z5224 u103 103),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2409,Z6510,Z2409,Z2409⟩,⟨(R (R Z3233 u61 61) u64 64),Z7254,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R (R Z7482 u64 64) u128 128),(R u65 Z29 65)⟩,⟨(R u4 Z989 4),Z4620,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1765,Z5567,Z1765,Z1765⟩,⟨Z2666,(R (R Z6805 u64 64) u128 128),Z2666,Z2666⟩⟩,⟨⟨Z270,Z3806,(R (R Z7696 u64 64) u128 128),Z270⟩,⟨Z1151,(R Z4943 u79 79),Z1151,Z1151⟩,⟨(R Z1975 u110 110),Z5849,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u62 (R u53 Z2762 53) 62),(R Z6967 u110 110),(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨Z546,(R Z4098 u79 79),(R (R Z7852 u64 64) u128 128),Z546⟩,⟨Z1328,Z5084,Z1328,Z1328⟩,⟨Z2221,Z6254,Z2221,Z2221⟩,⟨(R u62 (R u57 Z2953 57) 62),Z7077,(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩,⟨⟨Z720,Z4293,Z720,Z720⟩,⟨Z1505,(R Z5261 u103 103),Z1505,Z1505⟩,⟨Z2456,Z6602,Z2456,Z2456⟩,⟨Z3331,(R (R Z7291 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3644,(R (R Z7530 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u53 Z1038 53),Z4680,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u4 Z1825 4),(R Z5657 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2695,(R (R Z6868 u64 64) u128 128),Z2695,Z2695⟩⟩,⟨⟨Z334,Z3860,(R (R Z7767 u64 64) u128 128),Z334⟩,⟨Z1178,(R (R Z4991 u79 79) u103 103),Z1178,Z1178⟩,⟨Z2035,Z5974,Z2035,Z2035⟩,⟨(R u53 Z2819 53),(R Z6997 u110 110),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u68 Z586 68),Z4124,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1379 91),Z5135,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2264 u42 42),(R Z6334 u110 110),(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R u121 Z3027 121),Z7142,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R Z806 u78 78) u79 79),Z4410,(R (R Z806 u78 78) u79 79),(R (R Z806 u78 78) u79 79)⟩,⟨Z1567,Z5311,Z1567,Z1567⟩,⟨Z2489,(R Z6674 u110 110),Z2489,Z2489⟩,⟨Z3386,(R Z7379 u110 110),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3692,(R (R Z7587 u64 64) u128 128),(R u68 Z160 68)⟩,⟨Z1090,Z4712,Z1090,Z1090⟩,⟨(R u68 Z1862 68),Z5697,(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2716,Z6898,Z2716,Z2716⟩⟩,⟨⟨(R u68 Z372 68),Z3884,(R (R Z7802 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1218,(R Z5023 u79 79),Z1218,Z1218⟩,⟨Z2073,Z6062,Z2073,Z2073⟩,⟨Z2891,(R Z7018 u110 110),Z2891,Z2891⟩⟩,⟨⟨(R u14 Z657 14),Z4190,(R u14 Z657 14),(R u14 Z657 14)⟩,⟨(R (R Z1419 u27 27) u32 32),Z5182,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨Z2287,Z6410,Z2287,Z2287⟩,⟨Z3092,(R (R Z7187 u64 64) u128 128),Z3092,Z3092⟩⟩,⟨⟨Z895,Z4498,Z895,Z895⟩,⟨(R u96 Z1633 96),Z5387,(R u96 Z1633 96),(R u96 Z1633 96)⟩,⟨Z2560,(R Z6727 u110 110),Z2560,Z2560⟩,⟨Z3462,(R Z7407 u110 110),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3546,(R (R Z7467 u64 64) u128 128),(R u1 Z15 1)⟩,⟨(R u91 Z958 91),(R Z4552 u103 103),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨(R Z1706 u105 105),Z5529,(R Z1706 u105 105),(R Z1706 u105 105)⟩,⟨Z2639,(R (R Z6778 u64 64) u128 128),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z208 65),Z3778,Z7658,(R u65 Z208 65)⟩,⟨Z1125,(R Z4925 u79 79),Z1125,Z1125⟩,⟨Z1945,Z5806,Z1945,Z1945⟩,⟨(R u117 Z2748 117),Z6937,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u106 Z482 106),(R Z4076 u79 79),Z7834,(R u106 Z482 106)⟩,⟨Z1288,Z5057,Z1288,Z1288⟩,⟨Z2191,(R (R Z6166 u64 64) u128 128),Z2191,Z2191⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7052 u64 64) u128 128),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨Z708,Z4250,Z708,Z708⟩,⟨Z1475,Z5230,Z1475,Z1475⟩,⟨Z2419,Z6526,Z2419,Z2419⟩,⟨Z3256,(R (R Z7264 u64 64) u128 128),Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,(R (R Z7488 u64 64) u128 128),(R u65 Z33 65)⟩,⟨(R u68 Z1004 68),Z4654,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1782,Z5572,Z1782,Z1782⟩,⟨Z2671,Z6830,Z2671,Z2671⟩⟩,⟨⟨(R Z280 u78 78),Z3826,(R (R Z7726 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1155,(R Z4948 u79 79),Z1155,Z1155⟩,⟨Z1984,Z5857,Z1984,Z1984⟩,⟨(R u117 Z2783 117),Z6971,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u4 Z555 4),(R Z4103 u79 79),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1336,Z5108,Z1336,Z1336⟩,⟨Z2232,(R Z6278 u110 110),Z2232,Z2232⟩,⟨(R u121 Z2976 121),Z7086,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z724,Z4302,Z724,Z724⟩,⟨(R u62 Z1509 62),(R Z5267 u103 103),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2463,Z6630,Z2463,Z2463⟩,⟨Z3339,(R Z7303 u110 110),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3671,(R (R Z7545 u64 64) u128 128),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u117 Z1056 117),Z4692,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u4 Z1833 4),Z5675,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2699,(R (R Z6873 u64 64) u128 128),Z2699,Z2699⟩⟩,⟨⟨(R u4 Z341 4),Z3868,(R (R Z7781 u64 64) u128 128),(R u4 Z341 4)⟩,⟨Z1182,(R Z4997 u79 79),Z1182,Z1182⟩,⟨Z2044,Z5990,Z2044,Z2044⟩,⟨(R u117 Z2833 117),Z7001,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4146 u103 103),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1386 91),(R Z5144 u103 103),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2270 106),Z6350,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z3037 121),(R (R Z7157 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u65 Z843 65),Z4477,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1574 u27 27) u32 32),Z5335,(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z6690 u110 110),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,⟨Z3413,(R Z7388 u110 110),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3725,Z7602,(R u68 Z164 68)⟩,⟨Z1101,Z4720,Z1101,Z1101⟩,⟨(R u53 Z1874 53),Z5704,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2722 53),Z6902,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z379 68),(R Z3930 u103 103),(R Z7812 u110 110),(R u68 Z379 68)⟩,⟨(R u96 Z1223 96),(R Z5028 u79 79),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨(R Z2079 u103 103),Z6082,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨Z2901,Z7024,Z2901,Z2901⟩⟩,⟨⟨(R u14 Z661 14),Z4199,(R u14 Z661 14),(R u14 Z661 14)⟩,⟨(R u96 (R u91 Z1425 91) 96),Z5189,(R u96 (R u91 Z1425 91) 96),(R u96 (R u91 Z1425 91) 96)⟩,⟨(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R Z6434 u110 110),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2344 u105 105) 109) u110 110) u125 125)⟩,⟨(R Z3101 u128 128),Z7195,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z903,Z4510,Z903,Z903⟩,⟨(R u96 Z1638 96),Z5403,(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2584,Z6733,Z2584,Z2584⟩,⟨Z3471,Z7428,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3566,Z7471,(R u65 Z21 65)⟩,⟨(R u4 Z973 4),Z4601,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R Z1736 u42 42),(R Z5537 u103 103),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2649,Z6787,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z218 65),Z3784,Z7671,(R u65 Z218 65)⟩,⟨Z1129,(R Z4931 u79 79),Z1129,Z1129⟩,⟨Z1957,Z5815,Z1957,Z1957⟩,⟨(R u53 Z2754 53),(R Z6942 u110 110),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨Z506,(R Z4086 u79 79),(R (R (R Z7839 u64 64) u110 110) u128 128),Z506⟩,⟨Z1305,Z5067,Z1305,Z1305⟩,⟨Z2199,Z6206,Z2199,Z2199⟩,⟨(R u121 Z2936 121),Z7065,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z712,Z4268,Z712,Z712⟩,⟨Z1485,(R Z5247 u103 103),Z1485,Z1485⟩,⟨(R Z2425 u45 45),Z6546,(R Z2425 u45 45),(R Z2425 u45 45)⟩,⟨(R (R Z3260 u125 125) u128 128),(R (R Z7277 u64 64) u128 128),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3620,Z7503,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z1012 68),Z4662,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1805,Z5577,Z1805,Z1805⟩,⟨Z2678,(R (R Z6847 u64 64) u128 128),Z2678,Z2678⟩⟩,⟨⟨Z302,Z3830,Z7738,Z302⟩,⟨Z1162,(R (R Z4968 u79 79) u103 103),Z1162,Z1162⟩,⟨Z2000,Z5865,Z2000,Z2000⟩,⟨(R Z2805 u126 126),Z6980,(R Z2805 u126 126),(R Z2805 u126 126)⟩⟩,⟨⟨(R u4 Z563 4),(R Z4107 u79 79),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨Z1340,Z5112,Z1340,Z1340⟩,⟨(R Z2237 u105 105),Z6298,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z2999,Z7119,Z2999,Z2999⟩⟩,⟨⟨Z758,Z4374,Z758,Z758⟩,⟨(R u62 (R u14 Z1519 14) 62),Z5284,(R u62 (R u14 Z1519 14) 62),(R u62 (R u14 Z1519 14) 62)⟩,⟨Z2472,Z6646,Z2472,Z2472⟩,⟨Z3353,Z7340,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3680,(R (R Z7565 u64 64) u128 128),(R u4 Z148 4)⟩,⟨(R u117 Z1064 117),Z4697,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u4 Z1838 4),Z5687,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2705,(R (R Z6882 u64 64) u128 128),Z2705,Z2705⟩⟩,⟨⟨(R u4 Z351 4),Z3876,Z7788,(R u4 Z351 4)⟩,⟨(R Z1207 u32 32),(R (R Z5003 u79 79) u103 103),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2053,Z6006,Z2053,Z2053⟩,⟨(R u117 Z2845 117),(R Z7005 u110 110),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z625 u45 45),Z4166,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨(R u91 Z1390 91),Z5164,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2274,Z6370,Z2274,Z2274⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7169 u64 64) u110 110) u128 128),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z859,Z4486,Z859,Z859⟩,⟨(R u96 Z1583 96),Z5354,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2507,Z6702,Z2507,Z2507⟩,⟨Z3422,(R (R (R Z7394 u64 64) u110 110) u128 128),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3732,(R (R Z7626 u64 64) u128 128),(R u68 Z168 68)⟩,⟨Z1108,(R Z4907 u79 79),Z1108,Z1108⟩,⟨(R u117 (R u109 Z1905 109) 117),(R Z5724 u103 103),(R u117 (R u109 Z1905 109) 117),(R u117 (R u109 Z1905 109) 117)⟩,⟨(R u53 Z2729 53),Z6910,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4050 u79 79),Z7818,(R u65 Z415 65)⟩,⟨Z1231,(R Z5039 u79 79),Z1231,Z1231⟩,⟨(R u57 Z2097 57),(R (R Z6098 u64 64) u128 128),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z2908,(R (R Z7030 u64 64) u128 128),Z2908,Z2908⟩⟩,⟨⟨(R u14 Z665 14),(R Z4212 u103 103),(R u14 Z665 14),(R u14 Z665 14)⟩,⟨(R u96 Z1431 96),(R Z5197 u103 103),(R u96 Z1431 96),(R u96 Z1431 96)⟩,⟨(R u62 Z2362 62),Z6466,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨(R (R u62 (R Z3179 u61 61) 62) u64 64),Z7199,(R (R u62 (R Z3179 u61 61) 62) u64 64),(R (R u62 (R Z3179 u61 61) 62) u64 64)⟩⟩,⟨⟨Z914,(R Z4526 u103 103),Z914,Z914⟩,⟨(R u96 Z1646 96),Z5408,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨Z2600,Z6742,Z2600,Z2600⟩,⟨Z3501,Z7438,Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3534,Z7450,(R u1 Z6 1)⟩,⟨(R Z938 u27 27),(R Z4534 u103 103),(R Z938 u27 27),(R Z938 u27 27)⟩,⟨(R (R u96 Z1656 96) u128 128),Z5416,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨Z2609,Z6749,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z173 68),Z3759,(R Z7639 u110 110),(R u68 Z173 68)⟩,⟨Z1116,(R Z4915 u79 79),Z1116,Z1116⟩,⟨Z1929,(R Z5743 u103 103),Z1929,Z1929⟩,⟨(R u117 Z2738 117),Z6923,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4058 u79 79),Z7824,(R u65 Z430 65)⟩,⟨(R u121 Z1270 121),(R Z5046 u79 79),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u106 Z2182 106),Z6130,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨(R u57 Z2916 57),Z7038,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u14 Z670 14),Z4232,(R u14 Z670 14),(R u14 Z670 14)⟩,⟨Z1447,Z5205,Z1447,Z1447⟩,⟨Z2406,(R (R Z6490 u64 64) u128 128),Z2406,Z2406⟩,⟨Z3211,Z7243,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3583,(R (R Z7478 u64 64) u128 128),(R u65 Z26 65)⟩,⟨(R u4 Z984 4),Z4610,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u106 Z1752 106),Z5555,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2662,Z6797,Z2662,Z2662⟩⟩,⟨⟨Z251,Z3794,(R (R Z7686 u64 64) u128 128),Z251⟩,⟨Z1137,(R Z4938 u79 79),Z1137,Z1137⟩,⟨(R Z1972 u110 110),Z5843,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2759 53),Z6957,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4095 u79 79),(R (R Z7847 u64 64) u128 128),(R u91 Z529 91)⟩,⟨Z1320,Z5079,Z1320,Z1320⟩,⟨Z2214,Z6226,Z2214,Z2214⟩,⟨(R u62 (R u57 Z2947 57) 62),Z7073,(R u62 (R u57 Z2947 57) 62),(R u62 (R u57 Z2947 57) 62)⟩⟩,⟨⟨Z717,Z4286,Z717,Z717⟩,⟨(R Z1498 u125 125),Z5255,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6566 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨Z3319,(R Z7287 u110 110),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3639,(R Z7518 u110 110),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1023,Z4674,Z1023,Z1023⟩,⟨(R Z1817 u103 103),Z5585,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2690,(R (R Z6862 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3854,(R (R Z7758 u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨Z1175,(R Z4975 u79 79),Z1175,Z1175⟩,⟨Z2032,Z5962,Z2032,Z2032⟩,⟨(R u53 Z2810 53),Z6990,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4119 u79 79),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R u91 Z1375 91),Z5132,(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2247,Z6322,Z2247,Z2247⟩,⟨(R u57 Z3011 57),Z7138,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R Z783 u32 32),Z4402,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u96 Z1537 96),Z5303,(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R Z2480 u64 64),Z6666,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3375,(R (R Z7361 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3689,Z7576,(R u4 Z156 4)⟩,⟨Z1082,Z4709,Z1082,Z1082⟩,⟨(R u68 Z1857 68),Z5693,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2713,Z6892,Z2713,Z2713⟩⟩,⟨⟨(R u68 Z366 68),Z3881,(R (R Z7796 u64 64) u128 128),(R u68 Z366 68)⟩,⟨Z1215,(R (R Z5009 u79 79) u103 103),Z1215,Z1215⟩,⟨Z2070,(R (R Z6026 u64 64) u128 128),Z2070,Z2070⟩,⟨(R Z2880 u64 64),Z7010,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨(R u14 Z654 14),Z4178,(R u14 Z654 14),(R u14 Z654 14)⟩,⟨(R (R Z1415 u27 27) u32 32),Z5178,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R u106 Z2282 106),Z6394,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R Z3074 u64 64),Z7181,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z885,Z4493,Z885,Z885⟩,⟨(R u91 Z1592 91),(R Z5369 u103 103),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6719,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3430,Z7400,Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3540,(R (R Z7460 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u91 Z952 91),(R Z4542 u103 103),(R u91 Z952 91),(R u91 Z952 91)⟩,⟨(R u1 Z1663 1),Z5526,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2623,Z6769,Z2623,Z2623⟩⟩,⟨⟨(R u65 Z202 65),Z3763,(R (R Z7651 u64 64) u128 128),(R u65 Z202 65)⟩,⟨Z1122,(R Z4920 u79 79),Z1122,Z1122⟩,⟨Z1937,Z5799,Z1937,Z1937⟩,⟨(R u117 Z2744 117),Z6932,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z469,(R Z4067 u79 79),(R (R Z7831 u64 64) u128 128),Z469⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z5051 u79 79),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R u106 (R Z2186 u105 105) 106),(R Z6154 u110 110),(R u106 (R Z2186 u105 105) 106),(R u106 (R Z2186 u105 105) 106)⟩,⟨(R u57 Z2922 57),(R Z7049 u110 110),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u14 Z677 14),Z4240,(R u14 Z677 14),(R u14 Z677 14)⟩,⟨(R Z1471 u61 61),Z5226,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2410,Z6514,Z2410,Z2410⟩,⟨(R (R Z3234 u61 61) u64 64),(R (R Z7256 u64 64) u128 128),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,(R Z7483 u110 110),(R u65 Z30 65)⟩,⟨(R u4 Z990 4),Z4650,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1770,Z5568,Z1770,Z1770⟩,⟨Z2667,Z6820,Z2667,Z2667⟩⟩,⟨⟨(R Z275 u78 78),Z3808,(R (R Z7704 u64 64) u128 128),(R Z275 u78 78)⟩,⟨Z1152,(R Z4945 u79 79),Z1152,Z1152⟩,⟨(R Z1976 u110 110),Z5851,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u53 Z2763 53),Z6968,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u4 Z548 4),(R Z4100 u79 79),(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1331,Z5085,Z1331,Z1331⟩,⟨Z2222,Z6262,Z2222,Z2222⟩,⟨(R u57 Z2955 57),(R Z7078 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z721,Z4294,Z721,Z721⟩,⟨(R u14 Z1506 14),(R Z5262 u103 103),(R u14 Z1506 14),(R u14 Z1506 14)⟩,⟨Z2458,Z6606,Z2458,Z2458⟩,⟨Z3333,(R (R Z7292 u64 64) u128 128),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3647,(R Z7535 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u53 Z1041 53),Z4682,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨(R u4 Z1827 4),(R Z5660 u103 103),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2696,(R Z6870 u110 110),Z2696,Z2696⟩⟩,⟨⟨(R u4 Z335 4),Z3861,(R (R Z7768 u64 64) u128 128),(R u4 Z335 4)⟩,⟨Z1179,(R Z4993 u79 79),Z1179,Z1179⟩,⟨Z2038,Z5978,Z2038,Z2038⟩,⟨(R u53 Z2820 53),Z6998,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u68 Z587 68),Z4126,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1381 91),Z5137,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2266 u42 42),Z6338,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z3028 121),(R (R Z7144 u64 64) u128 128),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z814 1),Z4418,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1568,Z5328,Z1568,Z1568⟩,⟨Z2498,Z6678,Z2498,Z2498⟩,⟨Z3388,Z7380,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3696,(R Z7593 u110 110),(R u68 Z161 68)⟩,⟨Z1093,Z4717,Z1093,Z1093⟩,⟨(R u68 Z1863 68),Z5698,(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2717,Z6899,Z2717,Z2717⟩⟩,⟨⟨(R u68 Z373 68),Z3885,Z7805,(R u68 Z373 68)⟩,⟨(R u96 Z1219 96),(R Z5024 u79 79),(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2076,Z6070,Z2076,Z2076⟩,⟨Z2892,Z7019,Z2892,Z2892⟩⟩,⟨⟨(R u14 Z658 14),Z4192,(R u14 Z658 14),(R u14 Z658 14)⟩,⟨(R Z1420 u32 32),Z5183,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨Z2293,Z6422,Z2293,Z2293⟩,⟨Z3098,Z7191,Z3098,Z3098⟩⟩,⟨⟨Z897,Z4500,Z897,Z897⟩,⟨(R u96 Z1634 96),Z5399,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2576,Z6728,Z2576,Z2576⟩,⟨Z3465,(R (R Z7410 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3547,Z7468,(R u1 Z16 1)⟩,⟨(R u91 Z961 91),Z4596,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1712,Z5531,Z1712,Z1712⟩,⟨Z2645,Z6781,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z212 65),Z3780,(R (R Z7659 u64 64) u128 128),(R u65 Z212 65)⟩,⟨Z1126,(R (R Z4926 u79 79) u103 103),Z1126,Z1126⟩,⟨Z1947,Z5808,Z1947,Z1947⟩,⟨(R u117 Z2751 117),Z6939,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z487 u78 78),(R (R Z4078 u79 79) u103 103),Z7835,(R Z487 u78 78)⟩,⟨Z1299,Z5059,Z1299,Z1299⟩,⟨Z2194,Z6170,Z2194,Z2194⟩,⟨(R u121 Z2930 121),Z7053,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z709,Z4252,Z709,Z709⟩,⟨Z1476,Z5231,Z1476,Z1476⟩,⟨Z2420,(R (R Z6530 u64 64) u128 128),Z2420,Z2420⟩,⟨Z3257,Z7272,Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z7495,(R u65 Z34 65)⟩,⟨(R u68 Z1006 68),Z4656,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1787,Z5573,Z1787,Z1787⟩,⟨Z2672,(R (R Z6838 u64 64) u128 128),Z2672,Z2672⟩⟩,⟨⟨Z281,Z3827,(R (R (R Z7729 u64 64) u110 110) u128 128),Z281⟩,⟨Z1158,(R Z4949 u79 79),Z1158,Z1158⟩,⟨Z1986,Z5859,Z1986,Z1986⟩,⟨(R u117 Z2785 117),Z6976,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4104 u79 79),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1337,Z5109,Z1337,Z1337⟩,⟨Z2233,Z6286,Z2233,Z2233⟩,⟨(R u121 (R u106 Z2980 106) 121),Z7087,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩,⟨⟨Z725,Z4303,Z725,Z725⟩,⟨(R u62 (R u14 Z1510 14) 62),Z5278,(R u62 (R u14 Z1510 14) 62),(R u62 (R u14 Z1510 14) 62)⟩,⟨Z2465,Z6634,Z2465,Z2465⟩,⟨Z3341,Z7304,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3672,Z7550,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u117 Z1058 117),Z4693,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u4 Z1834 4),Z5676,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2700,(R (R Z6877 u64 64) u128 128),Z2700,Z2700⟩⟩,⟨⟨(R u4 Z345 4),Z3873,(R Z7783 u110 110),(R u4 Z345 4)⟩,⟨Z1186,(R Z4998 u79 79),Z1186,Z1186⟩,⟨Z2046,Z5994,Z2046,Z2046⟩,⟨(R u117 Z2834 117),Z7002,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z595,(R Z4148 u103 103),Z595,Z595⟩,⟨(R u91 Z1387 91),(R Z5145 u103 103),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2271 106),Z6354,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7162 u64 64) u128 128),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u65 Z845 65),Z4478,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1576 u27 27) u32 32),Z5336,(R (R Z1576 u27 27) u32 32),(R (R Z1576 u27 27) u32 32)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6694 u110 110),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3415,Z7389,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3726,(R (R Z7604 u64 64) u128 128),(R u68 Z165 68)⟩,⟨Z1103,Z4726,Z1103,Z1103⟩,⟨(R u53 Z1883 53),(R Z5718 u103 103),(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2724 53),Z6903,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z387,Z3950,(R (R (R Z7814 u64 64) u110 110) u128 128),Z387⟩,⟨Z1224,(R Z5036 u79 79),Z1224,Z1224⟩,⟨(R Z2080 u103 103),(R Z6086 u110 110),(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨Z2904,(R (R Z7026 u64 64) u128 128),Z2904,Z2904⟩⟩,⟨⟨(R u14 Z662 14),Z4200,(R u14 Z662 14),(R u14 Z662 14)⟩,⟨(R u96 (R u91 Z1426 91) 96),Z5191,(R u96 (R u91 Z1426 91) 96),(R u96 (R u91 Z1426 91) 96)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6442,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩,⟨Z3102,Z7196,Z3102,Z3102⟩⟩,⟨⟨Z908,Z4512,Z908,Z908⟩,⟨(R u96 Z1640 96),Z5404,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2585,Z6734,Z2585,Z2585⟩,⟨Z3489,(R Z7430 u110 110),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R (R Z7473 u64 64) u128 128),(R u65 Z22 65)⟩,⟨(R u4 Z976 4),Z4602,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R Z1738 u42 42),(R Z5538 u103 103),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2658,(R Z6789 u110 110),Z2658,Z2658⟩⟩,⟨⟨(R u65 Z219 65),Z3786,(R (R Z7672 u64 64) u128 128),(R u65 Z219 65)⟩,⟨Z1130,(R Z4932 u79 79),Z1130,Z1130⟩,⟨Z1963,Z5838,Z1963,Z1963⟩,⟨(R u62 (R u53 Z2755 53) 62),Z6943,(R u62 (R u53 Z2755 53) 62),(R u62 (R u53 Z2755 53) 62)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4087 u79 79),(R (R Z7841 u64 64) u128 128),(R Z514 u27 27)⟩,⟨Z1310,Z5070,Z1310,Z1310⟩,⟨Z2200,Z6210,Z2200,Z2200⟩,⟨(R u121 Z2938 121),(R (R Z7067 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z713,(R Z4270 u103 103),Z713,Z713⟩,⟨Z1487,Z5249,Z1487,Z1487⟩,⟨(R u109 Z2428 109),Z6550,(R u109 Z2428 109),(R u109 Z2428 109)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7279 u110 110),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3632,(R Z7508 u110 110),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1013 68),Z4664,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R Z1813 u103 103),Z5578,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2679,(R Z6852 u110 110),Z2679,Z2679⟩⟩,⟨⟨Z303,Z3831,(R (R Z7740 u64 64) u128 128),Z303⟩,⟨Z1163,(R Z4970 u79 79),Z1163,Z1163⟩,⟨Z2001,Z5867,Z2001,Z2001⟩,⟨Z2806,(R (R Z6981 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u4 Z564 4),(R Z4108 u79 79),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1368 91),Z5114,(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R Z2238 u105 105),Z6302,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨(R u57 Z3000 57),(R (R Z7127 u64 64) u128 128),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u14 Z762 14),(R Z4380 u103 103),(R u14 Z762 14),(R u14 Z762 14)⟩,⟨(R u62 (R u14 Z1520 14) 62),Z5294,(R u62 (R u14 Z1520 14) 62),(R u62 (R u14 Z1520 14) 62)⟩,⟨(R Z2475 u64 64),(R (R Z6650 u64 64) u128 128),(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3355,(R (R Z7342 u64 64) u128 128),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3682,(R (R Z7566 u64 64) u128 128),(R u4 Z150 4)⟩,⟨(R u117 Z1065 117),Z4698,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u68 Z1848 68),Z5688,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2706,(R (R Z6883 u64 64) u128 128),Z2706,Z2706⟩⟩,⟨⟨(R u4 Z352 4),Z3877,(R (R Z7790 u64 64) u128 128),(R u4 Z352 4)⟩,⟨(R Z1208 u32 32),(R (R Z5005 u79 79) u103 103),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2055,Z6010,Z2055,Z2055⟩,⟨(R u117 Z2847 117),Z7006,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R u109 Z644 109),Z4168,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u91 Z1391 91),Z5172,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2275,Z6377,Z2275,Z2275⟩,⟨Z3052,(R (R Z7171 u64 64) u128 128),Z3052,Z3052⟩⟩,⟨⟨Z864,Z4487,Z864,Z864⟩,⟨(R u96 (R u91 Z1584 91) 96),Z5356,(R u96 (R u91 Z1584 91) 96),(R u96 (R u91 Z1584 91) 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6706 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3424,Z7395,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3753,(R (R (R Z7629 u64 64) u110 110) u128 128),(R u68 Z169 68)⟩,⟨Z1110,(R Z4909 u79 79),Z1110,Z1110⟩,⟨(R u117 Z1907 117),(R Z5734 u103 103),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2732 53),(R Z6913 u110 110),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4052 u79 79),(R Z7819 u110 110),(R u65 Z418 65)⟩,⟨Z1235,(R Z5041 u79 79),Z1235,Z1235⟩,⟨(R u57 Z2099 57),Z6106,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z2909 u128 128),(R Z7031 u110 110),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u14 Z666 14),Z4220,(R u14 Z666 14),(R u14 Z666 14)⟩,⟨(R u96 Z1432 96),Z5199,(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u14 Z2363 14),Z6470,(R u14 Z2363 14),(R u14 Z2363 14)⟩,⟨(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R Z7201 u64 64) u128 128),(R (R u62 (R Z3180 u61 61) 62) u64 64),(R (R u62 (R Z3180 u61 61) 62) u64 64)⟩⟩,⟨⟨Z916,(R Z4528 u103 103),Z916,Z916⟩,⟨(R u96 Z1649 96),Z5409,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨Z2601,(R Z6744 u110 110),Z2601,Z2601⟩,⟨Z3503,Z7439,Z3503,Z3503⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3536,(R (R Z7452 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R Z941 u27 27),(R Z4536 u103 103),(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5521 u103 103),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨Z2610,Z6755,Z2610,Z2610⟩⟩,⟨⟨(R u68 Z174 68),Z3760,Z7641,(R u68 Z174 68)⟩,⟨Z1117,(R Z4916 u79 79),Z1117,Z1117⟩,⟨Z1931,(R Z5747 u103 103),Z1931,Z1931⟩,⟨(R u117 Z2740 117),(R Z6928 u110 110),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R Z436 u105 105),(R Z4060 u79 79),Z7825,(R Z436 u105 105)⟩,⟨(R u121 Z1271 121),(R Z5047 u79 79),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R u106 (R Z2183 u105 105) 106) u110 110),Z6138,(R (R u106 (R Z2183 u105 105) 106) u110 110),(R (R u106 (R Z2183 u105 105) 106) u110 110)⟩,⟨(R u57 Z2917 57),Z7042,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u14 Z671 14),Z4233,(R u14 Z671 14),(R u14 Z671 14)⟩,⟨Z1450,Z5207,Z1450,Z1450⟩,⟨Z2407,Z6494,Z2407,Z2407⟩,⟨Z3231,(R (R Z7247 u64 64) u128 128),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3585,(R Z7479 u110 110),(R u65 Z27 65)⟩,⟨(R u4 Z986 4),Z4612,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u106 Z1755 106),Z5556,(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2663,Z6800,Z2663,Z2663⟩⟩,⟨⟨Z257,Z3801,(R (R Z7687 u64 64) u128 128),Z257⟩,⟨Z1143,(R Z4940 u79 79),Z1143,Z1143⟩,⟨Z1973,Z5844,Z1973,Z1973⟩,⟨(R u53 Z2760 53),(R (R Z6958 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4096 u79 79),(R (R (R Z7850 u64 64) u110 110) u128 128),(R u91 Z535 91)⟩,⟨Z1322,Z5081,Z1322,Z1322⟩,⟨Z2215,Z6234,Z2215,Z2215⟩,⟨(R u57 Z2948 57),Z7075,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z718,Z4290,Z718,Z718⟩,⟨(R Z1499 u125 125),Z5257,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2454,Z6577,Z2454,Z2454⟩,⟨Z3320,(R Z7288 u110 110),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,Z7520,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u53 Z1027 53),Z4676,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1818,(R Z5654 u103 103),Z1818,Z1818⟩,⟨Z2693,(R Z6865 u110 110),Z2693,Z2693⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3858,(R (R Z7762 u64 64) u128 128),(R (R Z332 u79 79) u103 103)⟩,⟨Z1176,(R Z4976 u79 79),Z1176,Z1176⟩,⟨Z2033,Z5966,Z2033,Z2033⟩,⟨(R u53 Z2817 53),(R (R Z6991 u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4120 u79 79),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u91 Z1376 91),Z5133,(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2248,Z6326,Z2248,Z2248⟩,⟨(R u57 Z3013 57),Z7139,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u96 Z803 96),Z4404,(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R (R Z1551 u78 78) u126 126),Z5307,(R (R Z1551 u78 78) u126 126),(R (R Z1551 u78 78) u126 126)⟩,⟨Z2485,(R (R Z6669 u64 64) u128 128),Z2485,Z2485⟩,⟨Z3382,Z7367,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3690,(R (R Z7577 u64 64) u128 128),(R u4 Z158 4)⟩,⟨Z1087,Z4710,Z1087,Z1087⟩,⟨(R u68 Z1859 68),Z5694,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2714,Z6894,Z2714,Z2714⟩⟩,⟨⟨(R u68 Z367 68),Z3882,Z7797,(R u68 Z367 68)⟩,⟨(R u96 Z1216 96),(R (R Z5011 u79 79) u103 103),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2071,Z6042,Z2071,Z2071⟩,⟨(R Z2881 u64 64),Z7013,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨(R u14 Z655 14),Z4186,(R u14 Z655 14),(R u14 Z655 14)⟩,⟨(R (R Z1416 u27 27) u32 32),Z5179,(R (R Z1416 u27 27) u32 32),(R (R Z1416 u27 27) u32 32)⟩,⟨(R u106 Z2284 106),(R (R Z6398 u64 64) u128 128),(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R Z3075 u64 64),(R Z7184 u110 110),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z888,Z4494,Z888,Z888⟩,⟨Z1594,(R Z5370 u103 103),Z1594,Z1594⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6722,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3443,Z7404,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3542,Z7461,(R u1 Z13 1)⟩,⟨(R u91 Z954 91),(R Z4544 u103 103),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨(R u65 Z1689 65),Z5527,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2634,(R Z6775 u110 110),Z2634,Z2634⟩⟩,⟨⟨(R u65 Z206 65),Z3775,(R Z7656 u110 110),(R u65 Z206 65)⟩,⟨Z1123,(R Z4921 u79 79),Z1123,Z1123⟩,⟨Z1939,Z5801,Z1939,Z1939⟩,⟨(R u117 Z2745 117),Z6934,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u106 Z470 106),(R Z4068 u79 79),(R (R Z7832 u64 64) u128 128),(R u106 Z470 106)⟩,⟨(R u121 Z1279 121),(R Z5053 u79 79),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R (R u106 (R Z2187 u105 105) 106) u110 110),Z6162,(R (R u106 (R Z2187 u105 105) 106) u110 110),(R (R u106 (R Z2187 u105 105) 106) u110 110)⟩,⟨(R u57 Z2926 57),Z7050,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨Z706,Z4242,Z706,Z706⟩,⟨(R Z1472 u61 61),Z5228,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2411,(R Z6518 u110 110),Z2411,Z2411⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7261 u110 110),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R (R (R Z7485 u64 64) u110 110) u128 128),(R u65 Z31 65)⟩,⟨(R u68 Z999 68),Z4652,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1771,Z5569,Z1771,Z1771⟩,⟨Z2668,Z6823,Z2668,Z2668⟩⟩,⟨⟨(R Z276 u78 78),Z3809,Z7720,(R Z276 u78 78)⟩,⟨Z1153,(R Z4946 u79 79),Z1153,Z1153⟩,⟨Z1978,Z5853,Z1978,Z1978⟩,⟨(R u117 Z2780 117),Z6969,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4101 u79 79),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1334,Z5087,Z1334,Z1334⟩,⟨Z2223,Z6266,Z2223,Z2223⟩,⟨(R u121 Z2974 121),Z7079,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z722,Z4298,Z722,Z722⟩,⟨(R u62 Z1507 62),(R Z5264 u103 103),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2459,(R Z6614 u110 110),Z2459,Z2459⟩,⟨Z3335,Z7297,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3649,(R (R Z7538 u64 64) u128 128),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u53 Z1043 53),Z4683,(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨(R u4 Z1828 4),(R Z5662 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2697,Z6871,Z2697,Z2697⟩⟩,⟨⟨(R u4 Z339 4),Z3862,(R Z7778 u110 110),(R u4 Z339 4)⟩,⟨Z1180,(R Z4995 u79 79),Z1180,Z1180⟩,⟨Z2039,Z5982,Z2039,Z2039⟩,⟨(R u53 Z2821 53),Z6999,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u68 Z589 68),Z4134,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1384 91),(R Z5141 u103 103),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2268 u42 42),Z6342,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7146,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u1 Z819 1),(R Z4470 u103 103),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1569,(R Z5329 u103 103),Z1569,Z1569⟩,⟨(R (R Z2501 u110 110) u128 128),Z6682,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,⟨Z3390,Z7385,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3719,(R (R Z7596 u64 64) u128 128),(R u68 Z162 68)⟩,⟨Z1098,Z4718,Z1098,Z1098⟩,⟨(R u68 Z1864 68),Z5699,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2718,(R (R Z6900 u64 64) u128 128),Z2718,Z2718⟩⟩,⟨⟨(R u68 Z377 68),Z3886,Z7806,(R u68 Z377 68)⟩,⟨Z1221,(R Z5025 u79 79),Z1221,Z1221⟩,⟨(R Z2077 u103 103),Z6077,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2895,(R (R Z7021 u64 64) u128 128),Z2895,Z2895⟩⟩,⟨⟨(R u14 Z659 14),Z4197,(R u14 Z659 14),(R u14 Z659 14)⟩,⟨(R u96 (R u91 Z1421 91) 96),Z5186,(R u96 (R u91 Z1421 91) 96),(R u96 (R u91 Z1421 91) 96)⟩,⟨(R u109 Z2336 109),Z6425,(R u109 Z2336 109),(R u109 Z2336 109)⟩,⟨(R Z3099 u128 128),Z7192,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z899,Z4502,Z899,Z899⟩,⟨(R u96 Z1635 96),Z5400,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2581,(R (R Z6730 u64 64) u128 128),Z2581,Z2581⟩,⟨Z3469,(R (R Z7422 u64 64) u128 128),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3550,Z7469,(R u1 Z18 1)⟩,⟨Z966,Z4598,Z966,Z966⟩,⟨(R Z1734 u42 42),(R Z5533 u103 103),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2646,Z6783,Z2646,Z2646⟩⟩,⟨⟨(R u65 Z213 65),Z3782,(R (R Z7666 u64 64) u128 128),(R u65 Z213 65)⟩,⟨Z1127,(R Z4928 u79 79),Z1127,Z1127⟩,⟨Z1948,Z5811,Z1948,Z1948⟩,⟨(R (R u117 Z2752 117) u125 125),Z6940,(R (R u117 Z2752 117) u125 125),(R (R u117 Z2752 117) u125 125)⟩⟩,⟨⟨Z493,(R (R Z4080 u79 79) u103 103),(R (R Z7836 u64 64) u128 128),Z493⟩,⟨Z1300,Z5061,Z1300,Z1300⟩,⟨Z2196,Z6174,Z2196,Z2196⟩,⟨(R u121 Z2932 121),Z7058,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z710,Z4258,Z710,Z710⟩,⟨Z1479,Z5232,Z1479,Z1479⟩,⟨Z2421,Z6538,Z2421,Z2421⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7274 u110 110),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3606,(R (R Z7500 u64 64) u128 128),Z35⟩,⟨(R u68 Z1008 68),Z4658,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1789,Z5574,Z1789,Z1789⟩,⟨Z2675,Z6839,Z2675,Z2675⟩⟩,⟨⟨Z290,Z3828,(R (R Z7731 u64 64) u128 128),Z290⟩,⟨Z1160,(R Z4951 u79 79),Z1160,Z1160⟩,⟨Z1995,Z5861,Z1995,Z1995⟩,⟨(R u117 Z2786 117),(R Z6978 u110 110),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4105 u79 79),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1338,Z5110,Z1338,Z1338⟩,⟨Z2235,(R (R Z6290 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u121 Z2981 121),Z7109,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z729,Z4304,Z729,Z729⟩,⟨(R u14 Z1517 14),Z5281,(R u14 Z1517 14),(R u14 Z1517 14)⟩,⟨Z2467,(R Z6638 u110 110),Z2467,Z2467⟩,⟨Z3351,(R (R Z7306 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3675,(R (R Z7556 u64 64) u128 128),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u117 Z1059 117),Z4694,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u4 Z1836 4),Z5677,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2703,(R Z6878 u110 110),Z2703,Z2703⟩⟩,⟨⟨(R u4 Z346 4),Z3874,Z7784,(R u4 Z346 4)⟩,⟨(R Z1203 u32 32),(R Z4999 u79 79),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2047,Z5998,Z2047,Z2047⟩,⟨(R u117 Z2836 117),Z7003,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z599,Z4154,Z599,Z599⟩,⟨(R u91 Z1388 91),Z5159,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2272 106),Z6358,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u121 Z3039 121),(R (R Z7166 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u65 Z849 65),Z4479,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u96 (R u91 Z1580 91) 96),Z5337,(R u96 (R u91 Z1580 91) 96),(R u96 (R u91 Z1580 91) 96)⟩,⟨(R Z2505 u128 128),(R (R (R Z6697 u64 64) u110 110) u128 128),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3417,(R (R Z7391 u64 64) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3727,(R (R Z7617 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1104,(R Z4904 u79 79),Z1104,Z1104⟩,⟨(R u53 Z1887 53),(R Z5721 u103 103),(R u53 Z1887 53),(R u53 Z1887 53)⟩,⟨(R u53 Z2725 53),Z6907,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3954,(R (R Z7816 u64 64) u128 128),(R u1 Z389 1)⟩,⟨(R u96 Z1226 96),(R Z5037 u79 79),(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2081 u103 103),Z6090,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R Z2906 u128 128),(R Z7027 u110 110),(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u14 Z663 14),Z4206,(R u14 Z663 14),(R u14 Z663 14)⟩,⟨(R u96 (R u91 Z1427 91) 96),Z5194,(R u96 (R u91 Z1427 91) 96),(R u96 (R u91 Z1427 91) 96)⟩,⟨(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R Z6446 u64 64) u128 128),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2346 u105 105) 109) u110 110) u125 125)⟩,⟨(R Z3103 u128 128),Z7197,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z911,(R Z4518 u103 103),Z911,Z911⟩,⟨(R u96 Z1643 96),Z5405,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2598,Z6738,Z2598,Z2598⟩,⟨Z3491,(R (R Z7433 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3570,Z7474,(R u65 Z23 65)⟩,⟨(R u4 Z978 4),Z4604,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u106 Z1743 106),(R Z5539 u103 103),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2659,Z6790,Z2659,Z2659⟩⟩,⟨⟨Z228,Z3787,(R (R Z7677 u64 64) u128 128),Z228⟩,⟨Z1132,(R Z4933 u79 79),Z1132,Z1132⟩,⟨Z1966,Z5839,Z1966,Z1966⟩,⟨(R u53 Z2756 53),(R (R Z6945 u64 64) u128 128),(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z515,(R Z4088 u79 79),(R (R Z7842 u64 64) u128 128),Z515⟩,⟨Z1313,Z5072,Z1313,Z1313⟩,⟨Z2207,Z6214,Z2207,Z2207⟩,⟨(R u121 Z2943 121),Z7068,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z714,(R Z4272 u103 103),Z714,Z714⟩,⟨(R Z1495 u125 125),Z5251,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u109 Z2430 109),(R Z6554 u110 110),(R u109 Z2430 109),(R u109 Z2430 109)⟩,⟨(R Z3263 u125 125),Z7280,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3633,Z7510,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1015 68),Z4670,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1814 u103 103),Z5580,(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2680,Z6853,Z2680,Z2680⟩⟩,⟨⟨Z304,Z3833,(R (R Z7747 u64 64) u128 128),Z304⟩,⟨Z1165,(R Z4972 u79 79),Z1165,Z1165⟩,⟨Z2002,Z5870,Z2002,Z2002⟩,⟨(R u53 Z2807 53),Z6983,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4110 u79 79),(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1370 91),(R Z5127 u103 103),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R Z2239 u105 105),Z6306,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨(R u57 Z3001 57),Z7128,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z765,Z4386,Z765,Z765⟩,⟨(R u96 Z1527 96),Z5295,(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2477 u64 64),Z6654,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3357,Z7350,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3683,Z7567,(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),Z4705,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u68 Z1851 68),Z5689,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2707,Z6884,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z353 4),Z3878,(R Z7791 u110 110),(R u4 Z353 4)⟩,⟨(R u96 Z1210 96),(R (R Z5006 u79 79) u103 103),(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨Z2056,(R Z6014 u110 110),Z2056,Z2056⟩,⟨(R Z2857 u103 103),Z7007,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨(R u109 Z645 109),Z4169,(R u109 Z645 109),(R u109 Z645 109)⟩,⟨(R u91 Z1392 91),Z5173,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2279 106),Z6378,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3061,(R (R Z7172 u64 64) u128 128),Z3061,Z3061⟩⟩,⟨⟨Z873,Z4488,Z873,Z873⟩,⟨(R u96 (R u91 Z1586 91) 96),Z5359,(R u96 (R u91 Z1586 91) 96),(R u96 (R u91 Z1586 91) 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R (R Z6710 u64 64) u128 128),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3425,(R (R Z7396 u64 64) u128 128),Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3754,(R (R Z7631 u64 64) u128 128),(R u68 Z170 68)⟩,⟨Z1113,(R (R Z4910 u79 79) u103 103),Z1113,Z1113⟩,⟨(R u117 (R u109 Z1914 109) 117),(R Z5735 u103 103),(R u117 (R u109 Z1914 109) 117),(R u117 (R u109 Z1914 109) 117)⟩,⟨(R u53 Z2735 53),Z6914,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4054 u79 79),Z7821,(R u65 Z421 65)⟩,⟨(R u57 Z1242 57),(R Z5042 u79 79),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u106 Z2176 106),Z6110,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨(R Z2910 u128 128),(R (R (R Z7033 u64 64) u110 110) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u14 Z667 14),Z4226,(R u14 Z667 14),(R u14 Z667 14)⟩,⟨(R u96 Z1433 96),Z5201,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u62 (R u14 Z2364 14) 62),(R Z6478 u110 110),(R u62 (R u14 Z2364 14) 62),(R u62 (R u14 Z2364 14) 62)⟩,⟨(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R Z7226 u64 64) u128 128),(R (R u62 (R Z3181 u61 61) 62) u64 64),(R (R u62 (R Z3181 u61 61) 62) u64 64)⟩⟩,⟨⟨Z917,(R Z4530 u103 103),Z917,Z917⟩,⟨(R u96 Z1653 96),Z5411,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨Z2602,Z6745,Z2602,Z2602⟩,⟨Z3505,(R (R Z7443 u64 64) u128 128),Z3505,Z3505⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3538,(R Z7457 u110 110),(R u1 Z10 1)⟩,⟨(R u91 Z945 91),(R Z4538 u103 103),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨(R (R u96 Z1658 96) u128 128),Z5523,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨Z2611,(R Z6760 u110 110),Z2611,Z2611⟩⟩,⟨⟨(R u1 Z176 1),Z3761,(R (R Z7642 u64 64) u128 128),(R u1 Z176 1)⟩,⟨Z1119,(R Z4917 u79 79),Z1119,Z1119⟩,⟨Z1933,(R Z5749 u103 103),Z1933,Z1933⟩,⟨(R u117 Z2741 117),Z6929,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z440,(R Z4065 u79 79),(R Z7827 u110 110),Z440⟩,⟨(R u121 (R u91 Z1274 91) 121),(R Z5048 u79 79),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R (R u106 (R Z2184 u105 105) 106) u110 110),Z6145,(R (R u106 (R Z2184 u105 105) 106) u110 110),(R (R u106 (R Z2184 u105 105) 106) u110 110)⟩,⟨(R u57 Z2918 57),Z7044,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u14 Z672 14),Z4234,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R Z1469 u61 61),Z5223,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2408,Z6509,Z2408,Z2408⟩,⟨(R (R Z3232 u61 61) u64 64),Z7248,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3586,Z7480,(R u65 Z28 65)⟩,⟨(R u4 Z987 4),Z4618,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1761,Z5558,Z1761,Z1761⟩,⟨Z2665,(R Z6802 u110 110),Z2665,Z2665⟩⟩,⟨⟨Z264,Z3803,Z7688,Z264⟩,⟨Z1146,(R (R Z4941 u79 79) u103 103),Z1146,Z1146⟩,⟨(R Z1974 u110 110),Z5847,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u62 (R u53 Z2761 53) 62),Z6965,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R Z541 u79 79),(R Z4097 u79 79),(R (R (R Z7851 u64 64) u110 110) u128 128),(R Z541 u79 79)⟩,⟨Z1326,Z5082,Z1326,Z1326⟩,⟨Z2220,Z6238,Z2220,Z2220⟩,⟨(R u62 (R u57 Z2951 57) 62),Z7076,(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩,⟨⟨Z719,Z4291,Z719,Z719⟩,⟨Z1500,(R Z5259 u103 103),Z1500,Z1500⟩,⟨Z2455,Z6594,Z2455,Z2455⟩,⟨Z3324,(R (R (R Z7289 u64 64) u110 110) u128 128),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z7522,Z88⟩,⟨(R u53 Z1032 53),Z4678,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u4 Z1822 4),(R Z5656 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2694,Z6867,Z2694,Z2694⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3859,(R (R (R Z7765 u64 64) u110 110) u128 128),(R (R Z333 u79 79) u103 103)⟩,⟨Z1177,(R Z4978 u79 79),Z1177,Z1177⟩,⟨Z2034,Z5970,Z2034,Z2034⟩,⟨(R u53 Z2818 53),Z6992,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u68 Z583 68),Z4122,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u91 Z1377 91),Z5134,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2249,Z6330,Z2249,Z2249⟩,⟨(R u121 Z3026 121),(R Z7141 u110 110),(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u96 Z804 96),Z4406,(R u96 Z804 96),(R u96 Z804 96)⟩,⟨Z1553,Z5309,Z1553,Z1553⟩,⟨Z2487,(R (R Z6670 u64 64) u128 128),Z2487,Z2487⟩,⟨Z3385,(R (R Z7369 u64 64) u128 128),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3691,Z7586,(R u68 Z159 68)⟩,⟨Z1088,Z4711,Z1088,Z1088⟩,⟨(R u68 Z1860 68),Z5695,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2715,(R Z6897 u110 110),Z2715,Z2715⟩⟩,⟨⟨(R u68 Z371 68),Z3883,Z7800,(R u68 Z371 68)⟩,⟨(R u96 Z1217 96),(R Z5022 u79 79),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2072,Z6054,Z2072,Z2072⟩,⟨(R Z2883 u64 64),(R (R Z7015 u64 64) u128 128),(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u14 Z656 14),Z4188,(R u14 Z656 14),(R u14 Z656 14)⟩,⟨(R Z1418 u27 27),Z5180,(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2285,Z6402,Z2285,Z2285⟩,⟨Z3086,Z7185,Z3086,Z3086⟩⟩,⟨⟨Z890,Z4496,Z890,Z890⟩,⟨(R u91 Z1597 91),Z5386,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6724,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3456,Z7405,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3543,Z7462,(R u1 Z14 1)⟩,⟨Z956,(R Z4550 u103 103),Z956,Z956⟩,⟨(R u65 Z1698 65),Z5528,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2635,Z6776,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z207 65),Z3776,Z7657,(R u65 Z207 65)⟩,⟨Z1124,(R Z4923 u79 79),Z1124,Z1124⟩,⟨Z1942,Z5804,Z1942,Z1942⟩,⟨(R u117 Z2747 117),Z6936,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4074 u79 79),(R Z7833 u110 110),(R u106 Z476 106)⟩,⟨(R u121 Z1280 121),(R Z5055 u79 79),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R (R Z6165 u64 64) u128 128),Z2189,Z2189⟩,⟨(R u57 Z2927 57),Z7051,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z707,Z4244,Z707,Z707⟩,⟨(R Z1473 u61 61),Z5229,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2418,Z6522,Z2418,Z2418⟩,⟨(R Z3237 u61 61),Z7262,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R (R Z7487 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R u68 Z1002 68),Z4653,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1776,Z5571,Z1776,Z1776⟩,⟨Z2670,(R (R Z6828 u64 64) u128 128),Z2670,Z2670⟩⟩,⟨⟨(R Z279 u78 78),Z3823,(R (R Z7722 u64 64) u128 128),(R Z279 u78 78)⟩,⟨Z1154,(R Z4947 u79 79),Z1154,Z1154⟩,⟨Z1982,Z5856,Z1982,Z1982⟩,⟨(R u117 Z2782 117),(R (R Z6970 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u4 Z554 4),(R Z4102 u79 79),(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1335,Z5103,Z1335,Z1335⟩,⟨Z2224,Z6270,Z2224,Z2224⟩,⟨(R u121 (R u106 Z2975 106) 121),(R (R Z7081 u64 64) u128 128),(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩,⟨⟨Z723,Z4301,Z723,Z723⟩,⟨(R u14 Z1508 14),(R Z5265 u103 103),(R u14 Z1508 14),(R u14 Z1508 14)⟩,⟨Z2461,Z6622,Z2461,Z2461⟩,⟨Z3337,Z7298,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3651,Z7540,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u117 Z1053 117),Z4690,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u4 Z1831 4),Z5673,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2698,Z6872,Z2698,Z2698⟩⟩,⟨⟨(R u4 Z340 4),Z3866,Z7779,(R u4 Z340 4)⟩,⟨Z1181,(R Z4996 u79 79),Z1181,Z1181⟩,⟨Z2040,Z5986,Z2040,Z2040⟩,⟨(R u53 Z2822 53),(R (R Z7000 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u68 Z590 68),Z4142,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1385 91),(R Z5142 u103 103),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 Z2269 106),(R (R Z6346 u64 64) u128 128),(R u106 Z2269 106),(R u106 Z2269 106)⟩,⟨(R u121 Z3036 121),Z7156,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u65 Z840 65),(R Z4472 u103 103),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1573,Z5333,Z1573,Z1573⟩,⟨(R Z2502 u110 110),(R (R Z6686 u64 64) u128 128),(R Z2502 u110 110),(R Z2502 u110 110)⟩,⟨Z3412,(R (R Z7387 u64 64) u128 128),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3721,(R Z7601 u110 110),(R u68 Z163 68)⟩,⟨Z1100,Z4719,Z1100,Z1100⟩,⟨Z1871,Z5702,Z1871,Z1871⟩,⟨(R u53 Z2721 53),Z6901,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3910,(R (R Z7807 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u96 Z1222 96),(R Z5026 u79 79),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨(R Z2078 u103 103),Z6078,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨Z2898,(R Z7023 u110 110),Z2898,Z2898⟩⟩,⟨⟨(R u14 Z660 14),Z4198,(R u14 Z660 14),(R u14 Z660 14)⟩,⟨(R u91 Z1424 91),Z5187,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),Z6426,(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125),(R (R (R u109 (R Z2342 u105 105) 109) u110 110) u125 125)⟩,⟨(R Z3100 u128 128),Z7193,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z901,Z4504,Z901,Z901⟩,⟨(R u96 Z1637 96),Z5402,(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨Z2582,Z6732,Z2582,Z2582⟩,⟨Z3470,Z7423,Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,(R Z7470 u110 110),(R u65 Z20 65)⟩,⟨Z970,Z4600,Z970,Z970⟩,⟨Z1735,(R Z5535 u103 103),Z1735,Z1735⟩,⟨Z2648,Z6784,Z2648,Z2648⟩⟩,⟨⟨(R u65 Z214 65),Z3783,(R Z7669 u110 110),(R u65 Z214 65)⟩,⟨Z1128,(R Z4930 u79 79),Z1128,Z1128⟩,⟨Z1954,Z5813,Z1954,Z1954⟩,⟨Z2753,Z6941,Z2753,Z2753⟩⟩,⟨⟨Z500,(R Z4085 u79 79),(R Z7837 u110 110),Z500⟩,⟨Z1302,Z5066,Z1302,Z1302⟩,⟨Z2198,Z6190,Z2198,Z2198⟩,⟨(R u121 Z2934 121),(R Z7064 u110 110),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z711,Z4266,Z711,Z711⟩,⟨Z1481,Z5234,Z1481,Z1481⟩,⟨(R Z2423 u45 45),Z6542,(R Z2423 u45 45),(R Z2423 u45 45)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7275,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3613,Z7501,(R u4 (R u1 Z36 1) 4)⟩,⟨(R u68 Z1010 68),Z4660,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1799,Z5576,Z1799,Z1799⟩,⟨Z2677,(R Z6844 u110 110),Z2677,Z2677⟩⟩,⟨⟨Z301,Z3829,(R Z7737 u110 110),Z301⟩,⟨Z1161,(R Z4967 u79 79),Z1161,Z1161⟩,⟨Z1998,Z5863,Z1998,Z1998⟩,⟨(R u117 Z2789 117),Z6979,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4106 u79 79),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1339,Z5111,Z1339,Z1339⟩,⟨(R Z2236 u105 105),Z6294,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨(R u121 (R u106 Z2982 106) 121),(R (R Z7117 u64 64) u128 128),(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩,⟨⟨Z730,Z4310,Z730,Z730⟩,⟨(R u62 Z1518 62),Z5282,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2469,Z6642,Z2469,Z2469⟩,⟨Z3352,(R (R Z7319 u64 64) u128 128),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3677,(R (R (R Z7563 u64 64) u110 110) u128 128),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u117 Z1062 117),Z4696,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u4 Z1837 4),Z5679,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2704,(R (R (R Z6880 u64 64) u110 110) u128 128),Z2704,Z2704⟩⟩,⟨⟨(R u4 Z347 4),Z3875,(R (R Z7786 u64 64) u128 128),(R u4 Z347 4)⟩,⟨(R Z1204 u32 32),(R Z5001 u79 79),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨Z2052,Z6002,Z2052,Z2052⟩,⟨(R u117 Z2843 117),Z7004,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u14 Z602 14),Z4156,(R u14 Z602 14),(R u14 Z602 14)⟩,⟨(R u91 Z1389 91),Z5162,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2273,Z6362,Z2273,Z2273⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z7167 u110 110),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u65 Z851 65),Z4480,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u96 Z1581 96),Z5339,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2506 u110 110) u128 128),(R (R (R Z6698 u64 64) u110 110) u128 128),(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,⟨Z3420,(R Z7392 u110 110),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3729,(R (R Z7622 u64 64) u128 128),(R u68 Z167 68)⟩,⟨Z1105,(R Z4905 u79 79),Z1105,Z1105⟩,⟨(R u117 Z1903 117),(R Z5722 u103 103),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2728 53),Z6908,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u1 Z398 1),Z3958,(R (R Z7817 u64 64) u128 128),(R u1 Z398 1)⟩,⟨(R u96 Z1228 96),(R Z5038 u79 79),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2082,Z6094,Z2082,Z2082⟩,⟨(R Z2907 u128 128),Z7028,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u14 Z664 14),Z4208,(R u14 Z664 14),(R u14 Z664 14)⟩,⟨(R u91 Z1429 91),Z5196,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u109 (R Z2347 u105 105) 109) u125 125),Z6450,(R (R u109 (R Z2347 u105 105) 109) u125 125),(R (R u109 (R Z2347 u105 105) 109) u125 125)⟩,⟨(R Z3104 u128 128),(R Z7198 u110 110),(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z913,(R Z4520 u103 103),Z913,Z913⟩,⟨(R u96 Z1644 96),Z5407,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨Z2599,Z6740,Z2599,Z2599⟩,⟨Z3498,Z7437,Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3581,(R Z7475 u110 110),(R u65 Z24 65)⟩,⟨(R u4 Z980 4),Z4606,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u106 Z1746 106),Z5552,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2660,(R (R Z6792 u64 64) u128 128),Z2660,Z2660⟩⟩,⟨⟨(R u14 Z242 14),Z3789,(R (R Z7681 u64 64) u128 128),(R u14 Z242 14)⟩,⟨Z1134,(R Z4934 u79 79),Z1134,Z1134⟩,⟨Z1969,Z5840,Z1969,Z1969⟩,⟨(R u53 Z2757 53),Z6949,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4093 u79 79),(R Z7843 u110 110),(R Z517 u27 27)⟩,⟨Z1317,Z5074,Z1317,Z1317⟩,⟨Z2210,(R Z6218 u110 110),Z2210,Z2210⟩,⟨(R (R u121 (R Z2945 u105 105) 121) u125 125),Z7071,(R (R u121 (R Z2945 u105 105) 121) u125 125),(R (R u121 (R Z2945 u105 105) 121) u125 125)⟩⟩,⟨⟨Z715,Z4278,Z715,Z715⟩,⟨(R Z1496 u125 125),Z5252,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2433,Z6558,Z2433,Z2433⟩,⟨Z3317,(R (R Z7282 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3635,(R (R Z7511 u64 64) u128 128),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1016 68),Z4672,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1815,Z5581,Z1815,Z1815⟩,⟨Z2681,(R (R Z6855 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨Z306,Z3835,(R (R Z7753 u64 64) u128 128),Z306⟩,⟨Z1169,(R Z4973 u79 79),Z1169,Z1169⟩,⟨Z2003,Z5954,Z2003,Z2003⟩,⟨(R u53 Z2808 53),Z6985,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4112 u79 79),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1372 91),Z5129,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R Z2241 u105 105),Z6310,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨(R u57 Z3002 57),(R Z7133 u110 110),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u14 Z771 14),Z4388,(R u14 Z771 14),(R u14 Z771 14)⟩,⟨(R u96 Z1528 96),Z5297,(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨(R Z2478 u64 64),(R Z6658 u110 110),(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3359,(R (R Z7352 u64 64) u128 128),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3684,(R Z7574 u110 110),(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),Z4706,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u68 Z1853 68),Z5690,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2709,Z6886,Z2709,Z2709⟩⟩,⟨⟨(R u68 Z361 68),Z3879,(R (R (R Z7793 u64 64) u110 110) u128 128),(R u68 Z361 68)⟩,⟨Z1212,(R (R Z5007 u79 79) u103 103),Z1212,Z1212⟩,⟨Z2067,Z6018,Z2067,Z2067⟩,⟨Z2859,(R (R Z7008 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z4170,(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1393 91),Z5175,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2280 106),(R Z6386 u110 110),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3072,Z7173,Z3072,Z3072⟩⟩,⟨⟨Z879,Z4490,Z879,Z879⟩,⟨(R u96 Z1588 96),Z5360,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6713,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3427,(R (R Z7397 u64 64) u128 128),Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3756,(R (R Z7632 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1114,(R Z4912 u79 79),Z1114,Z1114⟩,⟨(R u117 (R u109 Z1917 109) 117),(R Z5737 u103 103),(R u117 (R u109 Z1917 109) 117),(R u117 (R u109 Z1917 109) 117)⟩,⟨(R (R u53 Z2736 53) u61 61),(R (R Z6916 u64 64) u128 128),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4055 u79 79),(R (R Z7822 u64 64) u128 128),(R u65 Z424 65)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R Z5043 u79 79),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u106 Z2177 106),Z6114,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2911 u128 128),(R (R Z7035 u64 64) u128 128),(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u14 Z668 14),Z4228,(R u14 Z668 14),(R u14 Z668 14)⟩,⟨(R u96 Z1438 96),Z5202,(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨(R u62 (R u14 Z2368 14) 62),Z6482,(R u62 (R u14 Z2368 14) 62),(R u62 (R u14 Z2368 14) 62)⟩,⟨(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R Z7237 u64 64) u128 128),(R (R u62 (R Z3182 u61 61) 62) u64 64),(R (R u62 (R Z3182 u61 61) 62) u64 64)⟩⟩,⟨⟨Z924,(R Z4532 u103 103),Z924,Z924⟩,⟨(R (R u96 Z1654 96) u128 128),Z5412,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,⟨Z2607,Z6746,Z2607,Z2607⟩,⟨Z3527,Z7444,Z3527,Z3527⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38313 ok38313)
