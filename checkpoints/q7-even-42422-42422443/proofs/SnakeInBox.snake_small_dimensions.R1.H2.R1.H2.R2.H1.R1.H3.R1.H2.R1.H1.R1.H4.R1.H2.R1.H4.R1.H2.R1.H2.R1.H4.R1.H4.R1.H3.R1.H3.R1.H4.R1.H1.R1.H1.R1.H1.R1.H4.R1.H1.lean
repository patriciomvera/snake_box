import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def s36360 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3277077) (lf 90117) (lf 90117)) (node (lf 122606218043535) (lf 927836091842150444) (lf 122606218043535) (lf 122606218043535)) (node (lf 12685025441) (lf 15435956326) (lf 12685025441) (lf 12685025441)) (node (lf 14832853205) (lf 7674638246268285353998) (lf 14832853205) (lf 14832853205))) (node (node (lf 1138699) (lf 3162439) (lf 1138699) (lf 1138699)) (node (lf 2751782949) (lf 918828889500385324) (lf 2751782949) (lf 2751782949)) (node (lf 14698520779) (lf 846758100450377748) (lf 14698520779) (lf 14698520779)) (node (lf 1071984270166999238) (lf 6936723451720333836310) (lf 1071984270166999238) (lf 1071984270166999238))) (node (node (lf 7674638256168252850316) (lf 3285391) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 97318323159184) (lf 113261777895476) (lf 97318323159184) (lf 97318323159184)) (node (lf 8191291231262545068174) (lf 1044959919126413348) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16980484301) (lf 7674638258362913259556) (lf 16980484301) (lf 16980484301))) (node (node (lf 1269787) (lf 100064618741814) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 9371927886321861476428) (lf 1531963) (lf 1531963)) (node (lf 47834326425623) (lf 999920070199853148) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712016089) (lf 8191246185913173721150) (lf 16712016089) (lf 16712016089)))) (node (node (node (lf 1597575) (lf 3359011) (lf 1597575) (lf 1597575)) (node (lf 10805829777) (lf 1135006072748081204) (lf 10805829777) (lf 10805829777)) (node (lf 97926090784102505085681668) (lf 1144040757645934694) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122610245099727) (lf 6936651393026784149524) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 42334217707533) (lf 3260753) (lf 42334217707533) (lf 42334217707533)) (node (lf 1400875) (lf 9371972904725949218860) (lf 1400875) (lf 1400875)) (node (lf 51132458639373) (lf 1130506870629826582) (lf 51132458639373) (lf 51132458639373)) (node (lf 108807751488355205353373736) (lf 7674737329858134196246) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 46732801122323) (lf 3375485) (lf 46732801122323) (lf 46732801122323)) (node (lf 1482805) (lf 9371981916323250487348) (lf 1482805) (lf 1482805)) (node (lf 114912791199888) (lf 1022431476434206768) (lf 114912791199888) (lf 114912791199888)) (node (lf 16040911055) (lf 8117414160427787976742) (lf 16040911055) (lf 16040911055))) (node (node (lf 102815008776339) (lf 13825531982) (lf 102815008776339) (lf 102815008776339)) (node (lf 1548349) (lf 117661569302606) (lf 1548349) (lf 1548349)) (node (lf 999917878962077846) (lf 8559964867118130970636) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139105000063196) (lf 8560280156475442823248) (lf 139105000063196) (lf 139105000063196)))) (node (node (node (lf 1105927) (lf 3440943) (lf 1105927) (lf 1105927)) (node (lf 55528357437477) (lf 15302115428) (lf 55528357437477) (lf 55528357437477)) (node (lf 56630687948871) (lf 1022424876948422668) (lf 56630687948871) (lf 56630687948871)) (node (lf 843875) (lf 8560081965106489327636) (lf 843875) (lf 843875))) (node (node (lf 9961593089371192508422) (lf 3440987) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 26941055082509) (lf 13825065006) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306960629957) (lf 1022424877887946778) (lf 130306960629957) (lf 130306960629957)) (node (lf 909355) (lf 8560226083593100328986) (lf 909355) (lf 909355))) (node (node (lf 10256632912558071889926) (lf 94568604295212) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 12148056213) (lf 138550679928886) (lf 12148056213) (lf 12148056213)) (node (lf 8043744303020015894674) (lf 1022438074309378108) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 679987) (lf 8560145030894435418160) (lf 679987) (lf 679987))) (node (node (lf 12684894357) (lf 15301927012) (lf 12684894357) (lf 12684894357)) (node (lf 1548469) (lf 125358553464916) (lf 1548469) (lf 1548469)) (node (lf 1117012018962530456) (lf 8191147079233580695564) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 8389599345))) (node (node (node (lf 335889) (lf 3473723) (lf 335889) (lf 335889)) (node (lf 8412526040113757855876) (lf 98967589650476) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 5436416071) (lf 1022424877082640398) (lf 5436416071) (lf 5436416071)) (node (lf 130307497435301) (lf 8191291198819703324692) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 2214731789) (lf 3359079) (lf 2214731789) (lf 2214731789)) (node (lf 8707709974640019669132) (lf 1035953265466703918) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 100949364644900102929465414) (lf 1022435873407041568) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1663147) (lf 8191201133424225517600) (lf 1663147) (lf 1663147))) (node (node (lf 1677910037) (lf 1135001673158066220) (lf 1677910037) (lf 1677910037)) (node (lf 1499317) (lf 125356808634426) (lf 1499317) (lf 1499317)) (node (lf 121510599237781) (lf 1022439174357893188) (lf 121510599237781) (lf 121510599237781)) (node (lf 7852564533) (lf 7969876248729490063420) (lf 7852564533) (lf 7852564533))) (node (node (lf 88521357615247) (lf 1035953267681312868) (lf 88521357615247) (lf 88521357615247)) (node (lf 12819292319) (lf 8486529212276024311894) (lf 12819292319) (lf 12819292319)) (node (lf 122610379350171) (lf 6493920524759159963662) (lf 122610379350171) (lf 122610379350171)) (lf 3326217)))) (node (node (node (node (lf 155659) (lf 3211543) (lf 155659) (lf 155659)) (node (lf 8191075032088930599054) (lf 1026915283644481580) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 4765294659) (lf 16643981424) (lf 4765294659) (lf 4765294659)) (node (lf 139103053717709) (lf 7674692289463813898254) (lf 139103053717709) (lf 139103053717709))) (node (node (lf 1812062219) (lf 3293511) (lf 1812062219) (lf 1812062219)) (node (lf 7046766629) (lf 8486430109994477797420) (lf 7046766629) (lf 7046766629)) (node (lf 13893197963) (lf 1022435872601735188) (lf 13893197963) (lf 13893197963)) (node (lf 1908841) (lf 8117360108436166410262) (lf 1908841) (lf 1908841))) (node (node (lf 1812127763) (lf 3359091) (lf 1812127763) (lf 1812127763)) (node (lf 3557187619) (lf 8412670159695316156468) (lf 3557187619) (lf 3557187619)) (node (lf 8781650092016033906830) (lf 1022424878693253158) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1957999) (lf 8117414159328276348964) (lf 1957999) (lf 1957999))) (node (node (lf 1270064574753816586) (lf 102263507779642) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 94905178124558541550665754) (lf 136353133035596) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610110882003) (lf 5903597691702104670220) (lf 122610110882003) (lf 122610110882003)) (node (lf 1007707) (lf 8117540274411494113342) (lf 1007707) (lf 1007707)))) (node (node (node (lf 1335443) (lf 3260709) (lf 1335443) (lf 1335443)) (node (lf 1335331) (lf 1035927980457377846) (lf 1335331) (lf 1335331)) (node (lf 97926681115943860034904068) (lf 138001326563388) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 122610245034143) (lf 6493974571253223391252) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 9887797121270329483268) (lf 3473749) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 3959808043) (lf 9372080991117006307372) (lf 3959808043) (lf 3959808043)) (node (lf 100344827939107644646129676) (lf 1022431474689376278) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 136904835899561) (lf 8191345243114743496726) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 10182981059645083369476) (lf 3473789) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 33538661720085) (lf 102266795671606) (lf 33538661720085) (lf 33538661720085)) (node (lf 5839167571) (lf 1022439173015715888) (lf 5839167571) (lf 5839167571)) (node (lf 7584210993) (lf 7969849215037097885734) (lf 7584210993) (lf 7584210993))) (node (node (lf 8043618172539877081226) (lf 1026937272333533268) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 68723570810925) (lf 13825343566) (lf 68723570810925) (lf 68723570810925)) (node (lf 12691900403601495457864) (lf 7674566187574735667212) (lf 12691900403601495457864) (lf 12691900403601495457864)) (lf 1139548160517701820))) (node (node (node (lf 581639) (lf 3244337) (lf 581639) (lf 581639)) (node (lf 88255274378863047984037892) (lf 16912728188) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848774) (lf 1022438071088152588) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1892579) (lf 7969840197942238478356) (lf 1892579) (lf 1892579))) (node (node (lf 113810124972175) (lf 3342685) (lf 113810124972175) (lf 113810124972175)) (node (lf 90673421238059478307651596) (lf 14227767342) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8117504253868195217548) (lf 1022439171539320858) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1958125) (lf 8560027928508030550048) (lf 1958125) (lf 1958125))) (node (node (lf 10256777044238822162438) (lf 1294469) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 34638307581975) (lf 1144014369366868022) (lf 34638307581975) (lf 34638307581975)) (node (lf 48933972254741) (lf 1044938474623098940) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859795) (lf 8560172052492199690288) (lf 1859795) (lf 1859795))) (node (node (lf 14832607393) (lf 1089648) (lf 14832607393) (lf 14832607393)) (node (lf 2072765) (lf 138552693194836) (lf 2072765) (lf 2072765)) (node (lf 52233044189211) (lf 8191201122429109239820) (lf 52233044189211) (lf 52233044189211)) (lf 3195139))) (node (node (node (lf 598057) (lf 3277117) (lf 598057) (lf 598057)) (node (lf 88858040197222780681601030) (lf 7527091331768779194412) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 5973286981) (lf 936826796073680910) (lf 5973286981) (lf 5973286981)) (node (lf 1044961022799544484) (lf 8560280123490093989908) (lf 1044961022799544484) (lf 1044961022799544484))) (node (node (lf 5436088337) (lf 3506535) (lf 5436088337) (lf 5436088337)) (node (lf 34637904994319) (lf 1144052852273938478) (lf 34637904994319) (lf 34637904994319)) (node (lf 114912858300559) (lf 1044959918857977888) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389533805) (lf 7674728328156437577760) (lf 8389533805) (lf 8389533805))) (node (node (lf 5972893717) (lf 126452897726510) (lf 5972893717) (lf 5972893717)) (node (lf 1499289) (lf 138550948364346) (lf 1499289) (lf 1499289)) (node (lf 990910679573217428) (lf 1022438074980466758) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 8121147479) (lf 7674737350748855124028) (lf 8121147479) (lf 8121147479))) (node (node (lf 105014166282391) (lf 1117019160485757030) (lf 105014166282391) (lf 105014166282391)) (node (lf 140200551866551) (lf 14630649946) (lf 140200551866551) (lf 140200551866551)) (node (lf 9224371956933029675210) (lf 7305586271203111387150) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3260685)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162395) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 112160789856302) (lf 1318945) (lf 1318945)) (node (lf 14161584323) (lf 139654620758136) (lf 14161584323) (lf 14161584323)) (node (lf 1135028616763703500) (lf 8191210130727875624974) (lf 1135028616763703500) (lf 1135028616763703500))) (node (node (lf 13624254603) (lf 3457357) (lf 13624254603) (lf 13624254603)) (node (lf 1384615) (lf 119858310889516) (lf 1384615) (lf 1384615)) (node (lf 1679437) (lf 1130531059751780372) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 7305757412386998288406) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 14161191059) (lf 3506547) (lf 14161191059) (lf 14161191059)) (node (lf 12148170915) (lf 125356405981236) (lf 12148170915) (lf 12148170915)) (node (lf 44535523155985) (lf 1022439172344627238) (lf 44535523155985) (lf 44535523155985)) (node (lf 7584210991) (lf 8191210142822503530532) (lf 7584210991) (lf 7584210991))) (node (node (lf 10671579275) (lf 1135009369739460666) (lf 10671579275) (lf 10671579275)) (node (lf 105015911276715) (lf 1026932872743518284) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610110881943) (lf 8559928838321111941132) (lf 122610110881943) (lf 122610110881943)) (node (lf 2056411) (lf 8191246189211708604484) (lf 2056411) (lf 2056411)))) (node (node (node (lf 106501) (lf 3227943) (lf 106501) (lf 106501)) (node (lf 11476967587) (lf 13691502668) (lf 11476967587) (lf 11476967587)) (node (lf 125908377247941) (lf 1022401787203895308) (lf 125908377247941) (lf 125908377247941)) (node (lf 140202699579551) (lf 8191093040436098662420) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 13758472331) (lf 3178841) (lf 13758472331) (lf 13758472331)) (node (lf 12550758563) (lf 12080021550) (lf 12550758563) (lf 12550758563)) (node (lf 121509793849541) (lf 1044959918186889238) (lf 121509793849541) (lf 121509793849541)) (node (lf 136355080093864) (lf 7305703371390492999706) (lf 136355080093864) (lf 136355080093864))) (node (node (lf 14295408787) (lf 3408255) (lf 14295408787) (lf 14295408787)) (node (lf 93091568025196665124454420) (lf 116560447045686) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14698586323) (lf 1022424880169648188) (lf 14698586323) (lf 14698586323)) (node (lf 62129454063665) (lf 8191291208715307974694) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 14832378011) (lf 117656670568534) (lf 14832378011) (lf 14832378011)) (node (lf 1548475) (lf 9298185947122674466894) (lf 1548475) (lf 1548475)) (node (lf 12691900403601495359512) (lf 7231862344203410636812) (lf 12691900403601495359512) (lf 12691900403601495359512)) (lf 140203773386943))) (node (node (node (lf 1630343) (lf 3473717) (lf 1630343) (lf 1630343)) (node (lf 125905692565667) (lf 963864884029014060) (lf 125905692565667) (lf 125905692565667)) (node (lf 127008023044291) (lf 1022399588314824718) (lf 127008023044291) (lf 127008023044291)) (node (lf 59930430971941) (lf 8191210134026410508308) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 927820697673220230) (lf 3342687) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 103915728511141) (lf 1144031961552699438) (lf 103915728511141) (lf 103915728511141)) (node (lf 8707854109071898083468) (lf 1022413883174158368) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1941675) (lf 7231916398394055458848) (lf 1941675) (lf 1941675))) (node (node (lf 118209782145171) (lf 10604290160) (lf 118209782145171) (lf 118209782145171)) (node (lf 93696104730988573316399126) (lf 9371864826031473524794) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 102762974726246480931749908) (lf 1022431477373730878) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389599349) (lf 8191291214212866113584) (lf 8389599349) (lf 8389599349))) (node (node (lf 14832607373) (lf 16643981319) (lf 14832607373) (lf 14832607373)) (node (lf 1564735) (lf 9372081013107238862932) (lf 1564735) (lf 1564735)) (node (lf 52232909905947) (lf 8191237151226128269324) (lf 52232909905947) (lf 52232909905947)) (lf 3416479))) (node (node (node (lf 1384583) (lf 3359043) (lf 1384583) (lf 1384583)) (node (lf 88859811120685952352403462) (lf 100067101294636) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 7047159881) (lf 1044959917650018318) (lf 7047159881) (lf 7047159881)) (node (lf 65427989127207) (lf 8559982887014198624278) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 11879456911) (lf 3309929) (lf 11879456911) (lf 11879456911)) (node (lf 26941189365801) (lf 9371765743541136310324) (lf 26941189365801) (lf 26941189365801)) (node (lf 122609573945487) (lf 1022420480512458788) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315693645) (lf 8560181050895361425440) (lf 7315693645) (lf 7315693645))) (node (node (lf 1253527) (lf 927840488345157684) (lf 1253527) (lf 1253527)) (node (lf 1482921) (lf 9372062984415078187066) (lf 1482921) (lf 1482921)) (node (lf 1761367) (lf 1022435876628267088) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 8191291220809935880252) (lf 8523800631) (lf 8523800631))) (node (node (lf 122608365609119) (lf 1135043454599921784) (lf 122608365609119) (lf 122608365609119)) (node (lf 1564861) (lf 8486529214475047567450) (lf 1564861) (lf 1564861)) (node (lf 9224371956382669815962) (lf 8117288046444081840142) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3211535)))) (node (node (node (node (lf 1597573) (lf 3211553) (lf 1597573) (lf 1597573)) (node (lf 19327623184) (lf 125354929586222) (lf 19327623184) (lf 19327623184)) (node (lf 1613893) (lf 9371981942711529554020) (lf 1613893) (lf 1613893)) (node (lf 69825364451407) (lf 8560172033800502018062) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 11476885643) (lf 3457359) (lf 11476885643) (lf 11476885643)) (node (lf 15637749925) (lf 11543642156) (lf 15637749925) (lf 15637749925)) (node (lf 51132458688525) (lf 1022408384944848918) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129454227497) (lf 8191201127926667378710) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 12013756563) (lf 3449251) (lf 12013756563) (lf 12013756563)) (node (lf 12282388627) (lf 138550545711156) (lf 12282388627) (lf 12282388627)) (node (lf 12396716465226405969936) (lf 1130507971886301232) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8523735119) (lf 8560226089090658467876) (lf 8523735119) (lf 8523735119))) (node (node (lf 14698111123) (lf 1117004866834595916) (lf 14698111123) (lf 14698111123)) (node (lf 9224227824150620029082) (lf 9150621000632472748108) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 122609976533143) (lf 8559955859918876213260) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389501021) (lf 8560289157077627813956) (lf 8389501021) (lf 8389501021)))) (node (node (node (lf 1155205) (lf 3375405) (lf 1155205) (lf 1155205)) (node (lf 12013887651) (lf 1135023664934125652) (lf 12013887651) (lf 12013887651)) (node (lf 8412670172895966150788) (lf 1022413881831981068) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1144036915530088606) (lf 7674638249566820237332) (lf 1144036915530088606) (lf 1144036915530088606))) (node (node (lf 13758734477) (lf 3293529) (lf 13758734477) (lf 13758734477)) (node (lf 26941055131661) (lf 1144014369366392878) (lf 26941055131661) (lf 26941055131661)) (node (lf 114912724033677) (lf 1022413882771505178) (lf 114912724033677) (lf 114912724033677)) (node (lf 893003) (lf 8191201130125690634266) (lf 893003) (lf 893003))) (node (node (lf 117110136316053) (lf 3539327) (lf 117110136316053) (lf 117110136316053)) (node (lf 103915996995749) (lf 125356540198966) (lf 103915996995749) (lf 103915996995749)) (node (lf 14430134467) (lf 1022431477239513148) (lf 14430134467) (lf 14430134467)) (node (lf 974947) (lf 7674692308155511570480) (lf 974947) (lf 974947))) (node (node (lf 12684845197) (lf 119855693824090) (lf 12684845197) (lf 12684845197)) (node (lf 139100906021045) (lf 8412679184486756958292) (lf 139100906021045) (lf 139100906021045)) (node (lf 136903762043033) (lf 7231916387398939181068) (lf 136903762043033) (lf 136903762043033)) (lf 1148555359906676926))) (node (node (node (lf 204805) (lf 3473719) (lf 204805) (lf 204805)) (node (lf 6641602578041397330052) (lf 7527082324569524437036) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1035945575395639430) (lf 1022408384407977998) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 107598678076771388835266596) (lf 7969885233938512265236) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1140973581) (lf 3424613) (lf 1140973581) (lf 1140973581)) (node (lf 6936768500368374268044) (lf 917550) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 44535523106831) (lf 1022421579755667488) (lf 44535523106831) (lf 44535523106831)) (node (lf 1958059) (lf 8560081971703559094304) (lf 1958059) (lf 1958059))) (node (node (lf 7896026202252887867526) (lf 11543814188) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12819292311) (lf 117660227125306) (lf 12819292311) (lf 12819292311)) (node (lf 121510330785989) (lf 1022425980218163268) (lf 121510330785989) (lf 121510330785989)) (node (lf 8389566565) (lf 7674701321951836094524) (lf 8389566565) (lf 8389566565))) (node (node (lf 990895282853200012) (lf 17046741118) (lf 990895282853200012) (lf 990895282853200012)) (node (lf 69823216672815) (lf 14362214486) (lf 69823216672815) (lf 69823216672815)) (node (lf 104576584825608357357895706) (lf 8560226075896518934540) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3211529))) (node (node (node (lf 1253521) (lf 3227973) (lf 1253521) (lf 1253521)) (node (lf 8486322021408760414342) (lf 9371783753541599313964) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 6107553867) (lf 1022407285298987028) (lf 6107553867) (lf 6107553867)) (node (lf 108203214782563297027211302) (lf 8117288050842128351254) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 14026940557) (lf 3441003) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 8412553066105004310580) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131406606491847) (lf 1022431475628900388) (lf 131406606491847) (lf 131406606491847)) (node (lf 7315497005) (lf 8560289137286418513952) (lf 7315497005) (lf 7315497005))) (node (node (lf 14563877013) (lf 12214902838) (lf 14563877013) (lf 14563877013)) (node (lf 16711590041) (lf 116561923440716) (lf 16711590041) (lf 16711590041)) (node (lf 65427317923927) (lf 1044959922079203408) (lf 65427317923927) (lf 65427317923927)) (node (lf 2039929) (lf 8191345264005464424508) (lf 2039929) (lf 2039929))) (node (node (lf 105014032031887) (lf 94568603566124) (lf 105014032031887) (lf 105014032031887)) (node (lf 1564833) (lf 15301738596) (lf 1564833) (lf 1564833)) (node (lf 68725718605901) (lf 7010510423617259749390) (lf 68725718605901) (lf 68725718605901)) (lf 3326223))))) (node (node (node (node (node (lf 155653) (lf 3293461) (lf 155653) (lf 155653)) (node (lf 122608365592727) (lf 954857689606422572) (lf 122608365592727) (lf 122608365592727)) (node (lf 1450145) (lf 136354877866086) (lf 1450145) (lf 1450145)) (node (lf 139103053766861) (lf 8117360104038119899150) (lf 139103053766861) (lf 139103053766861))) (node (node (lf 1006739467) (lf 3211591) (lf 1006739467) (lf 1006739467)) (node (lf 3288670247) (lf 9371864818334892130348) (lf 3288670247) (lf 3288670247)) (node (lf 13758980235) (lf 1022424877485293588) (lf 13758980235) (lf 13758980235)) (node (lf 1071984270166999206) (lf 6936768487716607623190) (lf 1071984270166999206) (lf 1071984270166999206))) (node (node (lf 1204243) (lf 3408241) (lf 1204243) (lf 1204243)) (node (lf 1466419) (lf 9298086853637220974644) (lf 1466419) (lf 1466419)) (node (lf 8781587041621250719886) (lf 1022413883576811558) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 16980484269) (lf 8191147092427720228900) (lf 16980484269) (lf 16980484269))) (node (node (lf 50031738707987) (lf 1135007170716205110) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638710399003) (lf 125358016593996) (lf 34638710399003) (lf 34638710399003)) (node (lf 65427317907527) (lf 1022439175968505948) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712007896) (lf 8117504245614475083838) (lf 16712007896) (lf 16712007896)))) (node (node (node (lf 1204363) (lf 3178789) (lf 1204363) (lf 1204363)) (node (lf 1319071) (lf 837769596852715574) (lf 1319071) (lf 1319071)) (node (lf 97926681079912863791333380) (lf 9372063008604333998182) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 140202699612375) (lf 7674521155976508391444) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 9887652990688889487364) (lf 3342673) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 3154485291) (lf 9371981911925203976236) (lf 3154485291) (lf 3154485291)) (node (lf 59928551661581) (lf 1022424877619511318) (lf 59928551661581) (lf 59928551661581)) (node (lf 136904835916005) (lf 8117504223624242528278) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 46732801155093) (lf 3391869) (lf 46732801155093) (lf 46732801155093)) (node (lf 33538661834789) (lf 1144013269855240244) (lf 33538661834789) (lf 33538661834789)) (node (lf 14027440272) (lf 936845487771353136) (lf 14027440272) (lf 14027440272)) (node (lf 17114718415) (lf 8191201136722760400934) (lf 17114718415) (lf 17114718415))) (node (node (lf 120407194820755) (lf 113258758275150) (lf 120407194820755) (lf 120407194820755)) (node (lf 33539064504365) (lf 119860592590926) (lf 33539064504365) (lf 33539064504365)) (node (lf 999917328870719638) (lf 6493947545257412608012) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 139105000063164) (lf 8560289163674697580624) (lf 139105000063164) (lf 139105000063164)))) (node (node (node (lf 122887) (lf 3457327) (lf 122887) (lf 122887)) (node (lf 55528894308389) (lf 15436333158) (lf 55528894308389) (lf 55528894308389)) (node (lf 98530627489893313900199942) (lf 1022425976460066828) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 811075) (lf 7010609506107596963860) (lf 811075) (lf 811075))) (node (node (lf 81605370723237347941498886) (lf 3473755) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 33538393350157) (lf 1026933971449659438) (lf 33538393350157) (lf 33538393350157)) (node (lf 121509793800333) (lf 1022425977399590938) (lf 121509793800333) (lf 121509793800333)) (node (lf 811051) (lf 8191345245313766752282) (lf 811051) (lf 811051))) (node (node (lf 10256777027746147745798) (lf 10604306478) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 846776247694688404) (lf 139650191573046) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1744981) (lf 999902478013808700) (lf 1744981) (lf 1744981)) (node (lf 111830139851395718072385586) (lf 7305793455477668479024) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 14832378005) (lf 15435874309) (lf 14832378005) (lf 14832378005)) (node (lf 16980091061) (lf 126458065109076) (lf 16980091061) (lf 16980091061)) (node (lf 136354006220952) (lf 8560081960708442816524) (lf 136354006220952) (lf 136354006220952)) (lf 211114689265784))) (node (node (node (lf 598033) (lf 3506491) (lf 598033) (lf 598033)) (node (lf 1368103) (lf 8486313016404165951532) (lf 1368103) (lf 1368103)) (node (lf 5973286983) (lf 1022425976594284558) (lf 5973286983) (lf 5973286983)) (node (lf 1062977070778040516) (lf 8560226080294565445652) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 3288473613) (lf 3408231) (lf 3288473613) (lf 3288473613)) (node (lf 8707709976289488437388) (lf 1144039658134208558) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 100949364644900102929465358) (lf 990879885596262432) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9224444023323630321834) (lf 8560136014899087638560) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 2214797335) (lf 100064618266670) (lf 2214797335) (lf 2214797335)) (node (lf 12282405017) (lf 126456320278586) (lf 12282405017) (lf 12282405017)) (node (lf 119311307415701) (lf 1044959921273897028) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 8117450201319434911804) (lf 7852433461) (lf 7852433461))) (node (node (lf 105014166282395) (lf 1135032459349426276) (lf 105014166282395) (lf 105014166282395)) (node (lf 17114325175) (lf 1144031961552912470) (lf 17114325175) (lf 17114325175)) (node (lf 121510733373595) (lf 7674512145478718750734) (lf 121510733373595) (lf 121510733373595)) (lf 3178765)))) (node (node (node (node (lf 286731) (lf 3227927) (lf 286731) (lf 286731)) (node (lf 8191210140627843104918) (lf 1035922482899238956) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97322144410151951708749891) (lf 16912449648) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832804045) (lf 8117414147233648443406) (lf 14832804045) (lf 14832804045))) (node (node (lf 9597722763) (lf 3342663) (lf 9597722763) (lf 9597722763)) (node (lf 7046832169) (lf 7896161321232462676012) (lf 7046832169) (lf 7046832169)) (node (lf 14698504387) (lf 1022438071625023508) (lf 14698504387) (lf 14698504387)) (node (lf 62129454243941) (lf 8560081966206000955414) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 10134659219) (lf 3391859) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 9298113875234985246772) (lf 3959873587) (lf 3959873587)) (node (lf 1712209) (lf 1022425978204897318) (lf 1712209) (lf 1712209)) (node (lf 7584211047) (lf 8191201135623248773156) (lf 7584211047) (lf 7584211047))) (node (node (lf 1270064576834265106) (lf 102263641997370) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 94905178115550791936065562) (lf 138552156323916) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 119311441748167) (lf 6493893502061884063756) (lf 119311441748167) (lf 119311441748167)) (node (lf 1007675) (lf 8191345265104976052286) (lf 1007675) (lf 1007675)))) (node (node (node (lf 1597587) (lf 3309861) (lf 1597587) (lf 1597587)) (node (lf 2617548835) (lf 12483543098) (lf 2617548835) (lf 2617548835)) (node (lf 117111747289283) (lf 1022395190134030348) (lf 117111747289283) (lf 117111747289283)) (node (lf 140202699612319) (lf 7674566191972782178324) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 9731940491) (lf 3490133) (lf 9731940491) (lf 9731940491)) (node (lf 11611234467) (lf 927840484519739438) (lf 11611234467) (lf 11611234467)) (node (lf 114912724082885) (lf 1022435872735952918) (lf 114912724082885) (lf 114912724082885)) (node (lf 136355080093924) (lf 6493974574551758274586) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 10182981059645284720644) (lf 3539325) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 64324987297813) (lf 9371783759039157452854) (lf 64324987297813) (lf 64324987297813)) (node (lf 6107603027) (lf 1044959919931719728) (lf 6107603027) (lf 6107603027)) (node (lf 7584194609) (lf 8191210143922015158310) (lf 7584194609) (lf 7584194609))) (node (node (lf 10805797013) (lf 1117009264881107028) (lf 10805797013) (lf 10805797013)) (node (lf 1423205656064065580) (lf 136353267253326) (lf 1423205656064065580) (lf 1423205656064065580)) (node (lf 12691760790363645214744) (lf 8117288045344570212364) (lf 12691760790363645214744) (lf 12691760790363645214744)) (lf 2089087))) (node (node (node (lf 1171591) (lf 3309873) (lf 1171591) (lf 1171591)) (node (lf 88255274414891845003001860) (lf 17046945918) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 98531217821735768159698950) (lf 1022439170599796748) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859779) (lf 8117414150532183326740) (lf 1859779) (lf 1859779))) (node (node (lf 113810124955787) (lf 3162463) (lf 113810124955787) (lf 113810124955787)) (node (lf 90673421238057828838834188) (lf 1135023662652096558) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8707800064226900869260) (lf 1044959918455324698) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941731) (lf 6494001599448057430048) (lf 1941731) (lf 1941731))) (node (node (lf 118208171548823) (lf 1294471) (lf 118208171548823) (lf 118208171548823)) (node (lf 65425170161703) (lf 9372080996614564446262) (lf 65425170161703) (lf 65425170161703)) (node (lf 51132995510293) (lf 1044959920737026108) (lf 51132995510293) (lf 51132995510293)) (node (lf 1859763) (lf 7674737344151785357360) (lf 1859763) (lf 1859763))) (node (node (lf 12684796045) (lf 1106032) (lf 12684796045) (lf 12684796045)) (node (lf 12685058221) (lf 139652204838996) (lf 12685058221) (lf 12685058221)) (node (lf 51133398278219) (lf 7674701295563557027852) (lf 51133398278219) (lf 51133398278219)) (lf 3227907))) (node (node (node (lf 79791760605869320014184452) (lf 3309885) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 88859811084653856798556166) (lf 7822239236948668891180) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 7047028805) (lf 1022435872199081998) (lf 7047028805) (lf 7047028805)) (node (lf 1062975421309026468) (lf 8560289130689348747284) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 5436219409) (lf 3178857) (lf 5436219409) (lf 5436219409)) (node (lf 34637770711055) (lf 7822239241346715402292) (lf 34637770711055) (lf 34637770711055)) (node (lf 122609573945543) (lf 1022408385884373028) (lf 122609573945543) (lf 122609573945543)) (node (lf 7584194637) (lf 8560172043696106668064) (lf 7584194637) (lf 7584194637))) (node (node (lf 5972959257) (lf 9060614190) (lf 5972959257) (lf 5972959257)) (node (lf 2039991) (lf 139650460008506) (lf 2039991) (lf 2039991)) (node (lf 972894631594852500) (lf 1022439174492110918) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 8121147447) (lf 8117459208518689669180) (lf 8121147447) (lf 8121147447))) (node (node (lf 122606352326807) (lf 1135033558995271782) (lf 122606352326807) (lf 122606352326807)) (node (lf 140200551866527) (lf 136354072559706) (lf 140200551866527) (lf 140200551866527)) (node (lf 9224371956933029675162) (lf 8559982882616152113166) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 3293453)))) (node (node (node (node (lf 1138821) (lf 3244315) (lf 1138821) (lf 1138821)) (node (lf 158331889188880) (lf 116558836432942) (lf 158331889188880) (lf 158331889188880)) (node (lf 13624729795) (lf 139654889193596) (lf 13624729795) (lf 13624729795)) (node (lf 1826911) (lf 7305793436785970806798) (lf 1826911) (lf 1826911))) (node (node (lf 10403045515) (lf 3490125) (lf 10403045515) (lf 10403045515)) (node (lf 15637749927) (lf 8486484153190006341676) (lf 15637749927) (lf 15637749927)) (node (lf 44535388921869) (lf 1022401787874983958) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129454243881) (lf 7674692293861860409366) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10403111059) (lf 3539315) (lf 10403111059) (lf 10403111059)) (node (lf 12148170899) (lf 126455917625396) (lf 12148170899) (lf 12148170899)) (node (lf 12396576851988690042896) (lf 1044959919260631078) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8523735143) (lf 8560172045895129923620) (lf 8523735143) (lf 8523735143))) (node (node (lf 12550660251) (lf 927853682484691020) (lf 12550660251) (lf 12550660251)) (node (lf 105015911276699) (lf 9150611993433217990732) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441649815) (lf 6493920523659648335884) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 8191291225207982391364) (lf 2056379) (lf 2056379)))) (node (node (node (lf 172037) (lf 3260711) (lf 172037) (lf 172037)) (node (lf 12013838499) (lf 13825720398) (lf 12013838499) (lf 12013838499)) (node (lf 954875284410613892) (lf 1022405085738827788) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 140202699514015) (lf 7674593213570546450452) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 112711552835723) (lf 3211609) (lf 112711552835723) (lf 112711552835723)) (node (lf 12550758539) (lf 1035926877187244078) (lf 12550758539) (lf 12550758539)) (node (lf 112713566560397) (lf 1022405086678351898) (lf 112713566560397) (lf 112713566560397)) (node (lf 136355080077480) (lf 7674638252865355120666) (lf 136355080077480) (lf 136355080077480))) (node (node (lf 117110136283283) (lf 3441023) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685058227) (lf 117659958689846) (lf 12685058227) (lf 12685058227)) (node (lf 14295916739) (lf 891816086956720188) (lf 14295916739) (lf 14295916739)) (node (lf 7583965233) (lf 8560226090190170095654) (lf 7583965233) (lf 7583965233))) (node (node (lf 10403094669) (lf 117656804786262) (lf 10403094669) (lf 10403094669)) (node (lf 16980091067) (lf 9298194954321929224270) (lf 16980091067) (lf 16980091067)) (node (lf 12691900403601361141784) (lf 8191093036038052151308) (lf 12691900403601361141784) (lf 12691900403601361141784)) (lf 140204511707358))) (node (node (node (lf 139271) (lf 3522869) (lf 139271) (lf 139271)) (node (lf 125906229436579) (lf 981879282806931500) (lf 125906229436579) (lf 125906229436579)) (node (lf 127008023109831) (lf 1022401787338113038) (lf 127008023109831) (lf 127008023109831)) (node (lf 57731139018789) (lf 7674728321559367811092) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 927828394321764486) (lf 3514795) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 97318390243469) (lf 14630469678) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 1130500274231050272) (lf 1695823) (lf 1695823)) (node (lf 1958115) (lf 7305703374689027883040) (lf 1958115) (lf 1958115))) (node (node (lf 118209782210711) (lf 10604306544) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819292339) (lf 113262180548666) (lf 12819292339) (lf 12819292339)) (node (lf 121510599237843) (lf 972881979761164350) (lf 121510599237843) (lf 121510599237843)) (node (lf 8121131109) (lf 8560226095687728234544) (lf 8121131109) (lf 8121131109))) (node (node (lf 846764701211852940) (lf 16644104312) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 34638576148527) (lf 119861129461846) (lf 34638576148527) (lf 34638576148527)) (node (lf 52232909840411) (lf 8560172032700990390284) (lf 52232909840411) (lf 52232909840411)) (lf 3514795))) (node (node (node (lf 1187973) (lf 3490115) (lf 1187973) (lf 1187973)) (node (lf 127005875298467) (lf 9371765739143089799212) (lf 127005875298467) (lf 127005875298467)) (node (lf 1663051) (lf 1022399588717477908) (lf 1663051) (lf 1663051)) (node (lf 57731273252903) (lf 6493974572352735019030) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 14026940559) (lf 3342697) (lf 14026940559) (lf 14026940559)) (node (lf 26941189365777) (lf 7600896326860307644468) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405666967695) (lf 1022421580024102948) (lf 131405666967695) (lf 131405666967695)) (node (lf 7315693613) (lf 7969930276531855818784) (lf 7315693613) (lf 7315693613))) (node (node (lf 14563877015) (lf 954862086109429812) (lf 14563877015) (lf 14563877015)) (node (lf 1482905) (lf 9372080998813587701818) (lf 1482905) (lf 1482905)) (node (lf 52232775721043) (lf 1022438075651555408) (lf 52232775721043) (lf 52232775721043)) (node (lf 7986798679) (lf 8560226102284798001212) (lf 7986798679) (lf 7986798679))) (node (node (lf 87421577519247) (lf 1144050653854679160) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819341489) (lf 9371972930014716657754) (lf 12819341489) (lf 12819341489)) (node (lf 1810525) (lf 8560009904213916385294) (lf 1810525) (lf 1810525)) (lf 3244303)))) (node (node (node (node (lf 1138823) (lf 3244321) (lf 1138823) (lf 1138823)) (node (lf 158331889188880) (lf 819754098831573044) (lf 158331889188880) (lf 158331889188880)) (node (lf 55531042021443) (lf 1144039658134306916) (lf 55531042021443) (lf 55531042021443)) (node (lf 69825364418639) (lf 8560226076996030562318) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 13624369291) (lf 3178833) (lf 13624369291) (lf 13624369291)) (node (lf 1450153) (lf 136350985551916) (lf 1450153) (lf 1450153)) (node (lf 51132727140421) (lf 1022413882503069718) (lf 51132727140421) (lf 51132727140421)) (node (lf 108807456308923179341512744) (lf 8560136009401529499670) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 14161240211) (lf 3473785) (lf 14161240211) (lf 14161240211)) (node (lf 12550824099) (lf 139650057355316) (lf 12550824099) (lf 12550824099)) (node (lf 114912858316945) (lf 1022424879364341808) (lf 114912858316945) (lf 114912858316945)) (node (lf 8523735087) (lf 6936768496512700645414) (lf 8523735087) (lf 8523735087))) (node (node (lf 12550627467) (lf 1144026463994478597) (lf 12550627467) (lf 12550627467)) (node (lf 9224227824150619963546) (lf 1144026463994773580) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 999917878962176198) (lf 6493929530858903093260) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 8389500989) (lf 8560226107782356140102) (lf 8389500989) (lf 8389500989)))) (node (node (node (lf 1220741) (lf 3440941) (lf 1220741) (lf 1220741)) (node (lf 8338730055520019054755) (lf 981902377114878038) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1026937276964839556) (lf 846753702403866636) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1144036915261587614) (lf 7969786154746709934100) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 7527046280383705464964) (lf 3342681) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 24741897609229) (lf 12482723886) (lf 24741897609229) (lf 24741897609229)) (node (lf 130306960662733) (lf 846761398985261082) (lf 130306960662733) (lf 130306960662733)) (node (lf 892971) (lf 8117423161029972967450) (lf 892971) (lf 892971))) (node (node (lf 14295670933) (lf 3244417) (lf 14295670933) (lf 14295670933)) (node (lf 99517816152213) (lf 126456051843126) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 972880880249536572) (lf 14430134419) (lf 14430134419)) (node (lf 974931) (lf 8117414165925346115632) (lf 974931) (lf 974931))) (node (node (lf 14832328845) (lf 119855828041818) (lf 14832328845) (lf 14832328845)) (node (lf 12685107373) (lf 119860995244116) (lf 12685107373) (lf 12685107373)) (node (lf 136903762026649) (lf 7305703363693911605260) (lf 136903762026649) (lf 136903762026649)) (lf 8523849849))) (node (node (node (lf 335877) (lf 3359035) (lf 335877) (lf 335877)) (node (lf 8412490009117514285188) (lf 7600869300864496861228) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1035945575865442438) (lf 1022413881966198798) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 130307766132933) (lf 8560181044298291658772) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 2214731791) (lf 3457381) (lf 2214731791) (lf 2214731791)) (node (lf 8707709976289488486564) (lf 16643981358) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 61029271347279) (lf 1022424878290599968) (lf 61029271347279) (lf 61029271347279)) (node (lf 1859787) (lf 7010609512704666730528) (lf 1859787) (lf 1859787))) (node (node (lf 7896026205551489900678) (lf 11543830572) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 12282290327) (lf 119859250413626) (lf 12282290327) (lf 12282290327)) (node (lf 121510330785941) (lf 1022431477776384068) (lf 121510330785941) (lf 121510330785941)) (node (lf 8389566549) (lf 7969849227131725791292) (lf 8389566549) (lf 8389566549))) (node (node (lf 990895282450497676) (lf 17046683655) (lf 990895282450497676) (lf 990895282450497676)) (node (lf 12819325111) (lf 136353804124246) (lf 12819325111) (lf 12819325111)) (node (lf 104576584816600607743361050) (lf 8191345237617185357836) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3227913))) (node (node (node (lf 1384593) (lf 3260741) (lf 1384593) (lf 1384593)) (node (lf 1035927981128999046) (lf 7822338316140471222316) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 6107521035) (lf 1022408384810631188) (lf 6107521035) (lf 6107521035)) (node (lf 131407277777095) (lf 8560009908611962896406) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 11879587985) (lf 3457387) (lf 11879587985) (lf 11879587985)) (node (lf 11216124826914795094032) (lf 837768494254080052) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 122609439662223) (lf 1022435873675477028) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980484325) (lf 7674593222366639472676) (lf 16980484325) (lf 16980484325))) (node (node (lf 1319065) (lf 12214919222) (lf 1319065) (lf 1319065)) (node (lf 2039977) (lf 9371900864724097204300) (lf 2039977) (lf 2039977)) (node (lf 52232775720983) (lf 1022438076188426328) (lf 52232775720983) (lf 52232775720983)) (node (lf 66528440295513) (lf 7674728344649111994430) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 122606218076303) (lf 810742501530304556) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819243169) (lf 136354743648356) (lf 12819243169) (lf 12819243169)) (node (lf 68725718556749) (lf 6936768483318561112078) (lf 68725718556749) (lf 68725718556749)) (lf 3178773))))) (node (node (node (node (node (lf 90119) (lf 3326229) (lf 90119) (lf 90119)) (node (lf 122608365592719) (lf 963864888861179948) (lf 122608365592719) (lf 122608365592719)) (node (lf 104466222547104) (lf 138553901154406) (lf 104466222547104) (lf 104466222547104)) (node (lf 14832853197) (lf 8560081961807954444302) (lf 14832853197) (lf 14832853197))) (node (node (lf 1812045835) (lf 3227975) (lf 1812045835) (lf 1812045835)) (node (lf 7046766631) (lf 113261241024556) (lf 7046766631) (lf 7046766631)) (node (lf 13893198019) (lf 1022425976996937748) (lf 13893198019) (lf 13893198019)) (node (lf 1044962122311188646) (lf 7010555464011580047382) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 1543675923) (lf 3457393) (lf 1543675923) (lf 1543675923)) (node (lf 3691421747) (lf 8043735278220454035508) (lf 3691421747) (lf 3691421747)) (node (lf 8781650092566125297806) (lf 846767996055027750) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 15906480301) (lf 7010609514903689986084) (lf 15906480301) (lf 15906480301))) (node (node (lf 50031738707979) (lf 12483338298) (lf 50031738707979) (lf 50031738707979)) (node (lf 32439015923739) (lf 126457528238156) (lf 32439015923739) (lf 32439015923739)) (node (lf 52232641372183) (lf 1044959922884509788) (lf 52232641372183) (lf 52232641372183)) (node (lf 1024123) (lf 8191291221909447508030) (lf 1024123) (lf 1024123)))) (node (node (node (lf 1335435) (lf 3195173) (lf 1335435) (lf 1335435)) (node (lf 1319065) (lf 12215107638) (lf 1319065) (lf 1319065)) (node (lf 97926681115941660810297348) (lf 9372081023002843512934) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 122610245099679) (lf 8559964871516177481748) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 9887797105876965343236) (lf 3375445) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 3020251171) (lf 1144008871808729132) (lf 3020251171) (lf 3020251171)) (node (lf 59929625468941) (lf 1022425977131155478) (lf 59929625468941) (lf 59929625468941)) (node (lf 128108608659625) (lf 8560226081394077073430) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 10182836929063844724740) (lf 3416479) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 33538661834773) (lf 9372062981116543303732) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027423888) (lf 1022435874480783408) (lf 14027423888) (lf 14027423888)) (node (lf 139654017630414) (lf 7305766428382346068006) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 102815008776331) (lf 14227767303) (lf 102815008776331) (lf 102815008776331)) (node (lf 68723570860085) (lf 125358150811726) (lf 68723570860085) (lf 68723570860085)) (node (lf 1777753) (lf 8559982881516640485388) (lf 1777753) (lf 1777753)) (node (lf 139104999932092) (lf 8191345279398627213400) (lf 139104999932092) (lf 139104999932092)))) (node (node (node (lf 188423) (lf 3506479) (lf 188423) (lf 188423)) (node (lf 55528894341157) (lf 1294448) (lf 55528894341157) (lf 55528894341157)) (node (lf 98531217785703672605851654) (lf 1022431474018287628) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811043) (lf 7231970434992514236436) (lf 811043) (lf 811043))) (node (node (lf 9961593105863934074886) (lf 3490139) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 33538124849165) (lf 1035941170838618158) (lf 33538124849165) (lf 33538124849165)) (node (lf 130305886822541) (lf 1022431474957811738) (lf 130305886822541) (lf 130305886822541)) (node (lf 614443) (lf 6493992592248802672672) (lf 614443) (lf 614443))) (node (node (lf 84023517546404981246148614) (lf 98966650806324) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 1499191) (lf 8486529194683838267446) (lf 1499191) (lf 1499191)) (node (lf 51133264076869) (lf 1022439173821022268) (lf 51133264076869) (lf 51133264076869)) (node (lf 2056419) (lf 7674728336952530599984) (lf 2056419) (lf 2056419))) (node (node (lf 12684894349) (lf 15436128358) (lf 12684894349) (lf 12684894349)) (node (lf 1548461) (lf 14227996756) (lf 1548461) (lf 1548461)) (node (lf 136354006204568) (lf 7010609501709550452748) (lf 136354006204568) (lf 136354006204568)) (lf 211114689233008))) (node (node (node (lf 335897) (lf 3522875) (lf 335897) (lf 335897)) (node (lf 30239724216359) (lf 810742498443296812) (lf 30239724216359) (lf 30239724216359)) (node (lf 7047028807) (lf 936826794463068174) (lf 7047028807) (lf 7047028807)) (node (lf 1062977070778040484) (lf 8560262109091584475156) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 5435957261) (lf 3424615) (lf 5435957261) (lf 5435957261)) (node (lf 34637904994343) (lf 1144040757645852718) (lf 34637904994343) (lf 34637904994343)) (node (lf 100949364644899552838074382) (lf 1022438072430329888) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1941613) (lf 8117423164328507850784) (lf 1941613) (lf 1941613))) (node (node (lf 5972893719) (lf 1089582) (lf 5972893719) (lf 5972893719)) (node (lf 16711606453) (lf 12483166266) (lf 16711606453) (lf 16711606453)) (node (lf 121510330671253) (lf 1022431477910601798) (lf 121510330671253) (lf 121510330671253)) (node (lf 8523817079) (lf 8191237177614407335996) (lf 8523817079) (lf 8523817079))) (node (node (lf 122606352326811) (lf 126452763590758) (lf 122606352326811) (lf 122606352326811)) (node (lf 17114325151) (lf 125358956118106) (lf 17114325151) (lf 17114325151)) (node (lf 122610245066907) (lf 8559955861018387841038) (lf 122610245066907) (lf 122610245066907)) (lf 3195149)))) (node (node (node (node (lf 548875) (lf 3277079) (lf 548875) (lf 548875)) (node (lf 8191210140627843104910) (lf 1135001674701570092) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 13356277955) (lf 17046683760) (lf 13356277955) (lf 13356277955)) (node (lf 16980353237) (lf 8191201123528620867598) (lf 16980353237) (lf 16980353237))) (node (node (lf 10403029131) (lf 3375437) (lf 10403029131) (lf 10403029131)) (node (lf 11342766245) (lf 116559775957036) (lf 11342766245) (lf 11342766245)) (node (lf 14698504331) (lf 1022439171136667668) (lf 14698504331) (lf 14698504331)) (node (lf 66527500755045) (lf 7010609507207108591638) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10403094675) (lf 3424627) (lf 10403094675) (lf 10403094675)) (node (lf 12282405043) (lf 117659824472116) (lf 12282405043) (lf 12282405043)) (node (lf 44535523156041) (lf 1022431475763118118) (lf 44535523156041) (lf 44535523156041)) (node (lf 8523751535) (lf 7231979450987862016036) (lf 8523751535) (lf 8523751535))) (node (node (lf 1270064576834265098) (lf 1116994971229945914) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 94905178124557991190806554) (lf 139651667968076) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 119311441748119) (lf 6936615359831718608908) (lf 119311441748119) (lf 119311441748119)) (node (lf 2072827) (lf 8560280146579838173246) (lf 2072827) (lf 2072827)))) (node (node (node (lf 1597603) (lf 3162407) (lf 1597603) (lf 1597603)) (node (lf 87650737709102135901454371) (lf 1026922980225876026) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 125907840311491) (lf 1022398488668962828) (lf 125907840311491) (lf 125907840311491)) (node (lf 140202699579599) (lf 8117288049742616723476) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 112709673787531) (lf 3424599) (lf 112709673787531) (lf 112709673787531)) (node (lf 12550774955) (lf 963869282075574318) (lf 12550774955) (lf 12550774955)) (node (lf 121510062301387) (lf 1022438071759241238) (lf 121510062301387) (lf 121510062301387)) (node (lf 128108541542568) (lf 8560009910810986151962) (lf 128108541542568) (lf 128108541542568))) (node (node (lf 10268876947) (lf 3359103) (lf 10268876947) (lf 10268876947)) (node (lf 11363716799950764785700) (lf 112162400469046) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 6107619411) (lf 855787289937690684) (lf 6107619411) (lf 6107619411)) (node (lf 7584161873) (lf 7674737338654227218470) (lf 7584161873) (lf 7584161873))) (node (node (lf 10805797005) (lf 14362386518) (lf 10805797005) (lf 10805797005)) (node (lf 12685107381) (lf 138552290541646) (lf 12685107381) (lf 12685107381)) (node (lf 12691900403601495457816) (lf 8560009903114404757516) (lf 12691900403601495457816) (lf 12691900403601495457816)) (lf 8523604031))) (node (node (node (lf 1237127) (lf 3375413) (lf 1237127) (lf 1237127)) (node (lf 95119098552483) (lf 1035953269224816740) (lf 95119098552483) (lf 95119098552483)) (node (lf 118211393151171) (lf 1044959917515800588) (lf 118211393151171) (lf 118211393151171)) (node (lf 1859747) (lf 8191201126827155750932) (lf 1859747) (lf 1859747))) (node (node (lf 711647915559436422) (lf 3244383) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 103915460059301) (lf 1144030862041055278) (lf 103915460059301) (lf 103915460059301)) (node (lf 8707854109071898132620) (lf 1022407286104293408) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2056429) (lf 7010510433512864399392) (lf 2056429) (lf 2056429))) (node (node (lf 118209782161559) (lf 125354929872996) (lf 118209782161559) (lf 118209782161559)) (node (lf 11437512784544503578662) (lf 112162668904506) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 102762974726248130400632900) (lf 1022424880303865918) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 8560181059691454447664) (lf 1728691) (lf 1728691))) (node (node (lf 14832279693) (lf 16643981317) (lf 14832279693) (lf 14832279693)) (node (lf 16980091061) (lf 9298185950421209350228) (lf 16980091061) (lf 16980091061)) (node (lf 51133398278171) (lf 8117423153333391573004) (lf 51133398278171) (lf 51133398278171)) (lf 3260675))) (node (node (node (lf 1187975) (lf 3350935) (lf 1187975) (lf 1187975)) (node (lf 88859811120682653817520134) (lf 7896026213243641315372) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 5973352521) (lf 1022438071222370318) (lf 5973352521) (lf 5973352521)) (node (lf 1892455) (lf 6493947550754970746902) (lf 1892455) (lf 1892455))) (node (node (lf 9731956877) (lf 3211625) (lf 9731956877) (lf 9731956877)) (node (lf 91277957943850287122169894) (lf 100067638165556) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 131405666967751) (lf 1022413883442593828) (lf 131405666967751) (lf 131405666967751)) (node (lf 7584194605) (lf 7674737335355692335136) (lf 7584194605) (lf 7584194605))) (node (node (lf 10268893333) (lf 136348502523950) (lf 10268893333) (lf 10268893333)) (node (lf 16711606441) (lf 8486529196882861523002) (lf 16711606441) (lf 16711606441)) (node (lf 990909030104334484) (lf 1044959921408114758) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 8523800679) (lf 8191246184813662093372) (lf 8523800679) (lf 8523800679))) (node (node (lf 105014166282383) (lf 138547391594608) (lf 105014166282383) (lf 105014166282383)) (node (lf 140200551833759) (lf 138553095848026) (lf 140200551833759) (lf 140200551833759)) (node (lf 9224371956933029609626) (lf 6493974567954688507918) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 3326221)))) (node (node (node (node (lf 1204357) (lf 3277083) (lf 1204357) (lf 1204357)) (node (lf 158331889188880) (lf 119857371365422) (lf 158331889188880) (lf 158331889188880)) (node (lf 14161600707) (lf 9150621013826612281444) (lf 14161600707) (lf 14161600707)) (node (lf 52232909938767) (lf 7674728318260832927758) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 11476787339) (lf 3408207) (lf 11476787339) (lf 11476787339)) (node (lf 11879653541) (lf 125355869110316) (lf 11879653541) (lf 11879653541)) (node (lf 51132458688581) (lf 1022405086409916438) (lf 51132458688581) (lf 51132458688581)) (node (lf 66528037642341) (lf 7969840199041750106134) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 12013723795) (lf 3252619) (lf 12013723795) (lf 12013723795)) (node (lf 12550856883) (lf 12080513076) (lf 12550856883) (lf 12550856883)) (node (lf 101553901283135817486237712) (lf 846773493613166640) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7449927759) (lf 8117504231320823922724) (lf 7449927759) (lf 7449927759))) (node (node (lf 14698143899) (lf 13691297868) (lf 14698143899) (lf 14698143899)) (node (lf 105015911211163) (lf 9298185946023162839116) (lf 105015911211163) (lf 105015911211163)) (node (lf 122609976631447) (lf 7231790286609372577804) (lf 122609976631447) (lf 122609976631447)) (node (lf 2072701) (lf 8560226106682844512324) (lf 2072701) (lf 2072701)))) (node (node (node (lf 303109) (lf 3309863) (lf 303109) (lf 303109)) (node (lf 11476983971) (lf 14228373588) (lf 11476983971) (lf 11476983971)) (node (lf 1026932878448541828) (lf 1022407284762116108) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 1144036915530088654) (lf 7231916391796985692180) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 11611021453) (lf 3227993) (lf 11611021453) (lf 11611021453)) (node (lf 837764100167843978) (lf 12214255662) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 121510062301381) (lf 1022407285701640218) (lf 121510062301381) (lf 121510062301381)) (node (lf 893027) (lf 8560081968405024210970) (lf 893027) (lf 893027))) (node (node (lf 12147957909) (lf 3473791) (lf 12147957909) (lf 12147957909)) (node (lf 12148170917) (lf 9298122883533751631926) (lf 12148170917) (lf 12148170917)) (node (lf 14295916691) (lf 1022425979681292348) (lf 14295916691) (lf 14295916691)) (node (lf 111225344864161882050265136) (lf 8191345251910836518950) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12684845205) (lf 14630821978) (lf 12684845205) (lf 12684845205)) (node (lf 103916399665325) (lf 1144027563506401358) (lf 103916399665325) (lf 103916399665325)) (node (lf 136903762043093) (lf 7674593209172499939340) (lf 136903762043093) (lf 136903762043093)) (lf 140204511707326))) (node (node (node (lf 204807) (lf 3408183) (lf 204807) (lf 204807)) (node (lf 125905692598437) (lf 11543101484) (lf 125905692598437) (lf 125905692598437)) (node (lf 963883583311200390) (lf 1022405085873045518) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 107598678076773038304280644) (lf 8560172037099036901396) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 927828394254614662) (lf 3375461) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 103915728511117) (lf 15301640238) (lf 103915728511117) (lf 103915728511117)) (node (lf 52232238784583) (lf 846764697520144416) (lf 52232238784583) (lf 52232238784583)) (node (lf 2056431) (lf 7674638256163890004000) (lf 2056431) (lf 2056431))) (node (node (lf 6715326495144419672198) (lf 138549069406332) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282388631) (lf 8412643141396086767674) (lf 12282388631) (lf 12282388631)) (node (lf 119311307530437) (lf 1022435875420307518) (lf 119311307530437) (lf 119311307530437)) (node (lf 8121131093) (lf 8560280138883256778800) (lf 8121131093) (lf 8121131093))) (node (node (lf 990879889287708812) (lf 16912523388) (lf 990879889287708812) (lf 990879889287708812)) (node (lf 69823216705591) (lf 125358687682646) (lf 69823216705591) (lf 69823216705591)) (node (lf 104576584825608357357961290) (lf 8560181039900245147660) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3383707))) (node (node (node (lf 1253509) (lf 3178821) (lf 1253509) (lf 1253509)) (node (lf 819747502366670982) (lf 102266124582956) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 5302231115) (lf 1022401787740766228) (lf 5302231115) (lf 5302231115)) (node (lf 108203214782563847118798918) (lf 6936696430122569564182) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805715085) (lf 3359083) (lf 10805715085) (lf 10805715085)) (node (lf 62125695688749) (lf 7822257255745224917044) (lf 62125695688749) (lf 62125695688749)) (node (lf 122609439695047) (lf 1022424878559035428) (lf 122609439695047) (lf 122609439695047)) (node (lf 8389501005) (lf 8560226086891635212320) (lf 8389501005) (lf 8389501005))) (node (node (lf 10805780629) (lf 12080685108) (lf 10805780629) (lf 10805780629)) (node (lf 2039989) (lf 113263388508236) (lf 2039989) (lf 2039989)) (node (lf 48934106587159) (lf 1022439175163199568) (lf 48934106587159) (lf 48934106587159)) (node (lf 7986798647) (lf 8117540273311982485564) (lf 7986798647) (lf 7986798647))) (node (node (lf 105014032031895) (lf 1144052852273938439) (lf 105014032031895) (lf 105014032031895)) (node (lf 12819341473) (lf 9372081016405773746266) (lf 12819341473) (lf 12819341473)) (node (lf 51133398294605) (lf 7674584203072756809742) (lf 51133398294605) (lf 51133398294605)) (lf 3260687)))) (node (node (node (node (lf 1204359) (lf 3277089) (lf 1204359) (lf 1204359)) (node (lf 158331889188880) (lf 837768497341087796) (lf 158331889188880) (lf 158331889188880)) (node (lf 46734412161093) (lf 9372063007504822370404) (lf 46734412161093) (lf 46734412161093)) (node (lf 1576312102422495310) (lf 8560280120191559106574) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 7453250302387237781643) (lf 3211601) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 15637815465) (lf 138550008840236) (lf 15637815465) (lf 15637815465)) (node (lf 44535388872717) (lf 846759199962005526) (lf 44535388872717) (lf 44535388872717)) (node (lf 108807751456828358694338600) (lf 8117423158830949711894) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 7748434236364146507923) (lf 3187075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550824083) (lf 8486529193584326639668) (lf 12550824083) (lf 12550824083)) (node (lf 14027440332) (lf 1022425978875985968) (lf 14027440332) (lf 14027440332)) (node (lf 7449731119) (lf 8560081975002093977638) (lf 7449731119) (lf 7449731119))) (node (node (lf 14698111115) (lf 1144026463994478599) (lf 14698111115) (lf 14698111115)) (node (lf 9224218816401005428890) (lf 9372081008709192351820) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 999917878962176150) (lf 6936651388628737638412) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 8389369917) (lf 8191345269503022563398) (lf 8389369917) (lf 8389369917)))) (node (node (node (lf 1351813) (lf 3457325) (lf 1351813) (lf 1351813)) (node (lf 1351717) (lf 14362591318) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1022420478901846028) (lf 1630279) (lf 1630279)) (node (lf 9371950412022486253726) (lf 8117360107336654782484) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1171471) (lf 3359067) (lf 1171471) (lf 1171471)) (node (lf 33538124898317) (lf 13690830894) (lf 33538124898317) (lf 33538124898317)) (node (lf 121510062301325) (lf 1022420479841370138) (lf 121510062301325) (lf 121510062301325)) (node (lf 909411) (lf 8560172040397571784730) (lf 909411) (lf 909411))) (node (node (lf 7822230218758660702340) (lf 3309953) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12685058213) (lf 12214730806) (lf 12685058213) (lf 12685058213)) (node (lf 14698569923) (lf 1022435875286089788) (lf 14698569923) (lf 14698569923)) (node (lf 811091) (lf 8191201142220318539824) (lf 811091) (lf 811091))) (node (node (lf 14832607387) (lf 1117012563415990362) (lf 14832607387) (lf 14832607387)) (node (lf 16980091067) (lf 8412697198885266473044) (lf 16980091067) (lf 16980091067)) (node (lf 136354006221012) (lf 7674638245168773726220) (lf 136354006221012) (lf 136354006221012)) (lf 8523849841))) (node (node (node (lf 598021) (lf 3391803) (lf 598021) (lf 598021)) (node (lf 8412526037914533249156) (lf 7896017206044386557996) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 8486466157489704943750) (lf 846754801915494414) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307766132901) (lf 7969930269934786052116) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 3288473615) (lf 3506533) (lf 3288473615) (lf 3288473615)) (node (lf 8707655931444491223180) (lf 16912449582) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 52232238784527) (lf 1022425977802244128) (lf 52232238784527) (lf 52232238784527)) (node (lf 1859755) (lf 7674692299359418548256) (lf 1859755) (lf 1859755))) (node (node (lf 7896026205551422750854) (lf 1035922481355735084) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 105015642841255) (lf 9298140900131284402234) (lf 105015642841255) (lf 105015642841255)) (node (lf 117112149942421) (lf 1022435875822960708) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389566517) (lf 8117423179721670639676) (lf 8389566517) (lf 8389566517))) (node (node (lf 990895282853150860) (lf 17046757502) (lf 990895282853150860) (lf 990895282853150860)) (node (lf 12819325087) (lf 138552827412566) (lf 12819325087) (lf 12819325087)) (node (lf 104576584825607806998102042) (lf 8560280119092047478796) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3260681))) (node (node (node (lf 1384601) (lf 3293509) (lf 1384601) (lf 1384601)) (node (lf 1035927981061849222) (lf 112161729380396) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 1022413882368851988) (lf 13893214411) (lf 13893214411)) (node (lf 128108608413863) (lf 6936714444521079078934) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 14027071633) (lf 3506539) (lf 14027071633) (lf 14027071633)) (node (lf 11879686313) (lf 9371783757939645825076) (lf 11879686313) (lf 11879686313)) (node (lf 131405532684431) (lf 1022438072698765348) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676941) (lf 7010555471708161441828) (lf 15906676941) (lf 15906676941))) (node (node (lf 14563942553) (lf 1035927978913873974) (lf 14563942553) (lf 14563942553)) (node (lf 2039961) (lf 117661435084876) (lf 2039961) (lf 2039961)) (node (lf 65426915254343) (lf 1022439175700070488) (lf 65426915254343) (lf 65426915254343)) (node (lf 8121032793) (lf 8117450202418946539582) (lf 8121032793) (lf 8121032793))) (node (node (lf 122608365592731) (lf 819749700785061932) (lf 122608365592731) (lf 122608365592731)) (node (lf 1548465) (lf 138553766936676) (lf 1548465) (lf 1548465)) (node (lf 1567303803656110156) (lf 7010555459613533536270) (lf 1567303803656110156) (lf 1567303803656110156)) (lf 3195157))))) (node (node (node (node (node (lf 155655) (lf 3162391) (lf 155655) (lf 155655)) (node (lf 7010483411371519295630) (lf 11544018988) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1597507) (lf 139653412798566) (lf 1597507) (lf 1597507)) (node (lf 16980353243) (lf 7010609502809062080526) (lf 16980353243) (lf 16980353243))) (node (node (lf 2885787659) (lf 3260743) (lf 2885787659) (lf 2885787659)) (node (lf 3288670245) (lf 8412643133699505373228) (lf 3288670245) (lf 3288670245)) (node (lf 14698537163) (lf 1022431474555158548) (lf 14698537163) (lf 14698537163)) (node (lf 1071983720075411622) (lf 7674638250666331865110) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 1812111379) (lf 3482023) (lf 1812111379) (lf 1812111379)) (node (lf 3959857203) (lf 116560312827956) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125265038) (lf 1022421580158320678) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1135037413527748780) (lf 7231970443788607258660) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 1270046982567772170) (lf 12483354682) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 94905178124558541550665770) (lf 13691125836) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 103367511432038939215151174) (lf 1044959923018727518) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1040507) (lf 8560226103384309628990) (lf 1040507) (lf 1040507)))) (node (node (node (lf 1597579) (lf 3227941) (lf 1597579) (lf 1597579)) (node (lf 1319057) (lf 1026920781202620470) (lf 1319057) (lf 1319057)) (node (lf 97926681115943859833552900) (lf 1144052852273938544) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 140202699612367) (lf 6493947549655459119124) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 81000834017446539126980612) (lf 3424597) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3959791659) (lf 9372062976718496792620) (lf 3959791659) (lf 3959791659)) (node (lf 100344827939109294114947140) (lf 936831192509579286) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 136904835915945) (lf 8560262110191096102934) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10182981044251920580612) (lf 3441021) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 29140480991253) (lf 9372080995515052818484) (lf 29140480991253) (lf 29140480991253)) (node (lf 1728595) (lf 1022438073504071728) (lf 1728595) (lf 1728595)) (node (lf 62129856913489) (lf 7674701309857208188966) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 120407194820747) (lf 14228185172) (lf 120407194820747) (lf 120407194820747)) (node (lf 68723570860077) (lf 126457662455886) (lf 68723570860077) (lf 68723570860077)) (node (lf 66526426882133) (lf 6493974566855176880140) (lf 66526426882133) (lf 66526426882133)) (node (lf 1139548160517701820) (lf 8560289170271767347292) (lf 1139548160517701820) (lf 1139548160517701820)))) (node (node (node (lf 319495) (lf 3211569) (lf 319495) (lf 319495)) (node (lf 88253503491431971867082756) (lf 16644292728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 98531217821732469624815622) (lf 1022435872064864268) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1876195) (lf 7674692292762348781588) (lf 1876195) (lf 1876195))) (node (node (lf 87420906365067) (lf 3539291) (lf 87420906365067) (lf 87420906365067)) (node (lf 90673421238059478307651620) (lf 113257214492718) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 8707854109071898132676) (lf 1022438072027676698) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 109412288176133264657432618) (lf 7674584212968361459744) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 10256777044238889312262) (lf 113260301967438) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 30239992635415) (lf 9371981917422762115126) (lf 30239992635415) (lf 30239992635415)) (node (lf 51133264076821) (lf 1130525564877914172) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056403) (lf 8117450194722365145136) (lf 2056403) (lf 2056403))) (node (node (lf 14832377997) (lf 15436144742) (lf 14832377997) (lf 14832377997)) (node (lf 16980091053) (lf 136353669906516) (lf 16980091053) (lf 16980091053)) (node (lf 1794139) (lf 8117414146134136815628) (lf 1794139) (lf 1794139)) (lf 3162371))) (node (node (node (lf 598041) (lf 3244349) (lf 598041) (lf 598041)) (node (lf 56628540203047) (lf 9371756731943835041836) (lf 56628540203047) (lf 56628540203047)) (node (lf 5436416069) (lf 1022431474152505358) (lf 5436416069) (lf 5436416069)) (node (lf 8707908163813707907236) (lf 8191345242015231868948) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 3288604689) (lf 3457383) (lf 3288604689) (lf 3288604689)) (node (lf 26941189316623) (lf 139646433361966) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300615) (lf 1022439171941974048) (lf 114912858300615) (lf 114912858300615)) (node (lf 7584194661) (lf 7305793446681575456800) (lf 7584194661) (lf 7584194661))) (node (node (lf 2214797333) (lf 1105966) (lf 2214797333) (lf 2214797333)) (node (lf 1499305) (lf 136351925076026) (lf 1499305) (lf 1499305)) (node (lf 990910679573217476) (lf 1022435875957178438) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147495) (lf 8560172059089269456956) (lf 8121147495) (lf 8121147495))) (node (node (lf 88521357582479) (lf 126452897808486) (lf 88521357582479) (lf 88521357582479)) (node (lf 105015911309471) (lf 126458467762266) (lf 105015911309471) (lf 105015911309471)) (node (lf 122610245001371) (lf 6936651389728249266190) (lf 122610245001371) (lf 122610245001371)) (lf 3244301)))) (node (node (node (node (lf 286739) (lf 3326231) (lf 286739) (lf 286739)) (node (lf 8191210140627843072142) (lf 98966650126382) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 13624713411) (lf 138555109113976) (lf 13624713411) (lf 13624713411)) (node (lf 16980353229) (lf 8117423154432903200782) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476770955) (lf 3440973) (lf 11476770955) (lf 11476770955)) (node (lf 11879653543) (lf 117659287601196) (lf 11879653543) (lf 11879653543)) (node (lf 8043708269824413548682) (lf 1044959918052671508) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 57731273498697) (lf 7231970436092025864214) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 12013707411) (lf 3473779) (lf 12013707411) (lf 12013707411)) (node (lf 12550840499) (lf 119858847760436) (lf 12550840499) (lf 12550840499)) (node (lf 62127843434573) (lf 1022435873809694758) (lf 62127843434573) (lf 62127843434573)) (node (lf 7584211023) (lf 7674701308757696561188) (lf 7584211023) (lf 7584211023))) (node (node (lf 10671579283) (lf 1135009369605242938) (lf 10671579283) (lf 10671579283)) (node (lf 103916399648923) (lf 8486529206778466173004) (lf 103916399648923) (lf 103916399648923)) (node (lf 122610110881991) (lf 7674485122781442850828) (lf 122610110881991) (lf 122610110881991)) (node (lf 2089211) (lf 7674737355146901635140) (lf 2089211) (lf 2089211)))) (node (node (node (lf 7158066364012550996100) (lf 3211559) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11208532131) (lf 1135009371282964538) (lf 11208532131) (lf 11208532131)) (node (lf 125908377182403) (lf 1022399588180606988) (lf 125908377182403) (lf 125908377182403)) (node (lf 122609976598687) (lf 8560009907512451268628) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 11610988683) (lf 3473751) (lf 11610988683) (lf 11610988683)) (node (lf 11611234443) (lf 981883680853491758) (lf 11611234443) (lf 11611234443)) (node (lf 114912724082829) (lf 1022439171270885398) (lf 114912724082829) (lf 114912724082829)) (node (lf 1117020816129425576) (lf 6936714446720102334490) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 12147925139) (lf 3383707) (lf 12147925139) (lf 12147925139)) (node (lf 11363716799950764785684) (lf 113261912113206) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 14430150867) (lf 882808887701962812) (lf 14430150867) (lf 14430150867)) (node (lf 7584161841) (lf 8117504232420335550502) (lf 7584161841) (lf 7584161841))) (node (node (lf 12684894363) (lf 14362402902) (lf 12684894363) (lf 12684894363)) (node (lf 12685107373) (lf 139651802185806) (lf 12685107373) (lf 12685107373)) (node (lf 103972048106303450790821912) (lf 6493992581253686394892) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 115457101795695841518534718))) (node (node (node (lf 1368199) (lf 3424565) (lf 1368199) (lf 1368199)) (node (lf 99517413499043) (lf 125354929684580) (lf 99517413499043) (lf 99517413499043)) (node (lf 127007486173379) (lf 1022398488803180558) (lf 127007486173379) (lf 127007486173379)) (node (lf 1876069) (lf 8117423157731438084116) (lf 1876069) (lf 1876069))) (node (node (lf 7600770206283894702214) (lf 3318163) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 95119232770189) (lf 14362001454) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707854107422429315212) (lf 1022408385615937568) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1941707) (lf 7674593220167616217120) (lf 1941707) (lf 1941707))) (node (node (lf 100615985488019) (lf 126454441500774) (lf 100615985488019) (lf 100615985488019)) (node (lf 11437512784544503578646) (lf 9298077849736501100602) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762974708232082422267924) (lf 1022425979815510078) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 137454121795762) (lf 8117504237917893689392) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 14832607381) (lf 16644087928) (lf 14832607381) (lf 14832607381)) (node (lf 16980091053) (lf 1144030862041284692) (lf 16980091053) (lf 16980091053)) (node (lf 51133398212635) (lf 8191210129628363997196) (lf 51133398212635) (lf 51133398212635)) (lf 3326211))) (node (node (node (lf 1253511) (lf 3547567) (lf 1253511) (lf 1253511)) (node (lf 88859811120685952419553286) (lf 8043600165833586163756) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 7047094345) (lf 1022439170734014478) (lf 7047094345) (lf 7047094345)) (node (lf 65427989127239) (lf 6936669408524805292054) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 10805715087) (lf 3228009) (lf 10805715087) (lf 10805715087)) (node (lf 1450033) (lf 8412535051706494795828) (lf 1450033) (lf 1450033)) (node (lf 114912858267791) (lf 846766896543399972) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389501029) (lf 7969885240535582031904) (lf 8389501029) (lf 8389501029))) (node (node (lf 10805780631) (lf 138547525812270) (lf 10805780631) (lf 10805780631)) (node (lf 16711606425) (lf 1144016568390123578) (lf 16711606425) (lf 16711606425)) (node (lf 990910679573102740) (lf 972891875365814352) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 8523800663) (lf 8117504244514963456060) (lf 8523800663) (lf 8523800663))) (node (node (lf 122606352326799) (lf 138547525812336) (lf 122606352326799) (lf 122606352326799)) (node (lf 1144019321196298398) (lf 139652607492186) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 9224362949183415074970) (lf 7674566188674247294990) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383)))) (node (node (node (node (lf 1335429) (lf 3178785) (lf 1335429) (lf 1335429)) (node (lf 19327623192) (lf 1294382) (lf 19327623192) (lf 19327623192)) (node (lf 8338874188302428700867) (lf 9298194966416557129828) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451415) (lf 8191237152325639897102) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 13624270987) (lf 3440975) (lf 13624270987) (lf 13624270987)) (node (lf 1384613) (lf 126455380754476) (lf 1384613) (lf 1384613)) (node (lf 42336231399437) (lf 1022407285433204758) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454227529) (lf 8117414151631694954518) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 14161207443) (lf 3408249) (lf 14161207443) (lf 14161207443)) (node (lf 12282388643) (lf 136351522422836) (lf 12282388643) (lf 12282388643)) (node (lf 12396716465226540187664) (lf 1022420481317765168) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 7449927727) (lf 8191291207615796346916) (lf 7449927727) (lf 7449927727))) (node (node (lf 12550627475) (lf 13691314252) (lf 12550627475) (lf 12550627475)) (node (lf 9224227824150620029098) (lf 1035940071998275660) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 118211661586583) (lf 7674512144379207122956) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566557) (lf 8191345268403510935620) (lf 8389566557) (lf 8389566557)))) (node (node (node (lf 565253) (lf 3326247) (lf 565253) (lf 565253)) (node (lf 12013854883) (lf 1026937273877037140) (lf 12013854883) (lf 12013854883)) (node (lf 1026937276495052932) (lf 1022408384273760268) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1004422578034032798) (lf 7305703368091958116372) (lf 1004422578034032798) (lf 1004422578034032798))) (node (node (lf 13758505101) (lf 3277145) (lf 13758505101) (lf 13758505101)) (node (lf 1417261) (lf 1035927976698888238) (lf 1417261) (lf 1417261)) (node (lf 130306155323589) (lf 1022408385213284378) (lf 130306155323589) (lf 130306155323589)) (node (lf 1007725) (lf 8117414153830718210074) (lf 1007725) (lf 1007725))) (node (node (lf 14295441557) (lf 3506559) (lf 14295441557) (lf 14295441557)) (node (lf 12148170901) (lf 119858981978166) (lf 12148170901) (lf 12148170901)) (node (lf 14698602707) (lf 936852083230507068) (lf 14698602707) (lf 14698602707)) (node (lf 958547) (lf 7305757426680649449520) (lf 958547) (lf 958547))) (node (node (lf 14832328853) (lf 14630838362) (lf 14832328853) (lf 14832328853)) (node (lf 12685107381) (lf 117661971955796) (lf 12685107381) (lf 12685107381)) (node (lf 119311441764505) (lf 7010555458514021908492) (lf 119311441764505) (lf 119311441764505)) (lf 140204511576254))) (node (node (node (lf 139269) (lf 3424567) (lf 139269) (lf 139269)) (node (lf 125906229502117) (lf 1144008871808188460) (lf 125906229502117) (lf 125906229502117)) (node (lf 1035941177349128326) (lf 1022407284896333838) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 107598678076773038304280612) (lf 7674737328758622568468) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 1187857) (lf 3391845) (lf 1187857) (lf 1187857)) (node (lf 130304812884133) (lf 15435874350) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028331806791) (lf 1022420480244023328) (lf 61028331806791) (lf 61028331806791)) (node (lf 1958091) (lf 8191147090228696973344) (lf 1958091) (lf 1958091))) (node (node (lf 7895918115861830975622) (lf 810742499986800684) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12819292327) (lf 116560715481146) (lf 12819292327) (lf 12819292327)) (node (lf 119311307530389) (lf 1044959920871243838) (lf 119311307530389) (lf 119311307530389)) (node (lf 8121131061) (lf 8560289146082511536176) (lf 8121131061) (lf 8121131061))) (node (node (lf 990895282853200020) (lf 16912539772) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 69823216705583) (lf 126458199326806) (lf 69823216705583) (lf 69823216705583)) (node (lf 104576584825608357357961242) (lf 8191291194421656813580) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178761))) (node (node (node (lf 1384581) (lf 3195205) (lf 1384581) (lf 1384581)) (node (lf 1035920284480454790) (lf 837764096207568940) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 6107537483) (lf 1022405086275698708) (lf 6107537483) (lf 6107537483)) (node (lf 108203214782563847118798886) (lf 7674566193072293806102) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 11879456909) (lf 3391851) (lf 11879456909) (lf 11879456909)) (node (lf 62125695672361) (lf 102266661453876) (lf 62125695672361) (lf 62125695672361)) (node (lf 122609439694991) (lf 1022425978070679588) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389500973) (lf 8191345248612301635616) (lf 8389500973) (lf 8389500973))) (node (node (lf 1253525) (lf 98965107114036) (lf 1253525) (lf 1253525)) (node (lf 16711590057) (lf 7896161338824648720460) (lf 16711590057) (lf 16711590057)) (node (lf 52232775721031) (lf 1044949469739376720) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986667575) (lf 8191327249606954909756) (lf 7986667575) (lf 7986667575))) (node (node (lf 122606218076311) (lf 1144052852877934716) (lf 122606218076311) (lf 122606218076311)) (node (lf 1564849) (lf 126459138850916) (lf 1564849) (lf 1564849)) (node (lf 68725718605909) (lf 6936723447322287325198) (lf 68725718605909) (lf 68725718605909)) (lf 3293455)))) (node (node (node (node (lf 1335431) (lf 3326241) (lf 1335431) (lf 1335431)) (node (lf 10805829785) (lf 12080889908) (lf 10805829785) (lf 10805829785)) (node (lf 55531042086981) (lf 9372081021903331885156) (lf 55531042086981) (lf 55531042086981)) (node (lf 1576329145188270158) (lf 6493929535256949604372) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 1155085) (lf 3244369) (lf 1155085) (lf 1155085)) (node (lf 1908905) (lf 139649520484396) (lf 1908905) (lf 1908905)) (node (lf 51132727140365) (lf 1022420479572934678) (lf 51132727140365) (lf 51132727140365)) (node (lf 108807751488355205487591464) (lf 7674728322658879438870) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1220629) (lf 3219847) (lf 1220629) (lf 1220629)) (node (lf 6863008549520194945170) (lf 9371972909123995729972) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 114912791199888) (lf 936845486160740400) (lf 114912791199888) (lf 114912791199888)) (node (lf 17114718439) (lf 7010609516003201613862) (lf 17114718439) (lf 17114718439))) (node (node (lf 14698373275) (lf 13825515598) (lf 14698373275) (lf 14698373275)) (node (lf 9224227823600260169882) (lf 116562057658446) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 972895731106496662) (lf 7674521151578461880332) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 114852565098911132447113276) (lf 8191345275000580702288) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 1613957) (lf 3522861) (lf 1613957) (lf 1613957)) (node (lf 55528894275619) (lf 14631026778) (lf 55528894275619) (lf 55528894275619)) (node (lf 47834058006599) (lf 1022421578413490188) (lf 47834058006599) (lf 47834058006599)) (node (lf 827491) (lf 8191147083631627206676) (lf 827491) (lf 827491))) (node (node (lf 9961448974183116652550) (lf 3391835) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 33538393350181) (lf 1144026463994478638) (lf 33538393350181) (lf 33538393350181)) (node (lf 130306155323533) (lf 1022421579353014298) (lf 130306155323533) (lf 130306155323533)) (node (lf 909387) (lf 8560181047596826542106) (lf 909387) (lf 909387))) (node (node (lf 1237015) (lf 126452897726469) (lf 1237015) (lf 1237015)) (node (lf 12685058197) (lf 136351656640566) (lf 12685058197) (lf 12685058197)) (node (lf 14698569875) (lf 990895278759051324) (lf 14698569875) (lf 14698569875)) (node (lf 811059) (lf 8117423173124600873008) (lf 811059) (lf 811059))) (node (node (lf 10805747853) (lf 15301910628) (lf 10805747853) (lf 10805747853)) (node (lf 12685058221) (lf 981901274516242516) (lf 12685058221) (lf 12685058221)) (node (lf 119311374647448) (lf 8117360102938608271372) (lf 119311374647448) (lf 119311374647448)) (lf 8523817073))) (node (node (node (lf 204817) (lf 3440955) (lf 204817) (lf 204817)) (node (lf 8412526040113556504708) (lf 8043591158634331406380) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4899528773) (lf 1022420479036063758) (lf 4899528773) (lf 4899528773)) (node (lf 128108474179749) (lf 8117504222524730900500) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 5435957263) (lf 3539301) (lf 5435957263) (lf 5435957263)) (node (lf 8707709976289488486540) (lf 17046683694) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 52232104501263) (lf 1022431475360464928) (lf 52232104501263) (lf 52232104501263)) (node (lf 2056395) (lf 8117414157129253093408) (lf 2056395) (lf 2056395))) (node (node (lf 1253401) (lf 1135001673023848492) (lf 1253401) (lf 1253401)) (node (lf 855784546461073558) (lf 9371927876426256826426) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 121510599237829) (lf 1022438074846249028) (lf 121510599237829) (lf 121510599237829)) (node (lf 7852564565) (lf 8191210156016643063868) (lf 7852564565) (lf 7852564565))) (node (node (lf 88521357615255) (lf 1035953267547095140) (lf 88521357615255) (lf 88521357615255)) (node (lf 17114325179) (lf 139652339056726) (lf 17114325179) (lf 17114325179)) (node (lf 122610379350219) (lf 8560289126291302236172) (lf 122610379350219) (lf 122610379350219)) (lf 3293449))) (node (node (node (lf 756688309946728580) (lf 3342661) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 1384489) (lf 8486421102795223040044) (lf 1384489) (lf 1384489)) (node (lf 13758980291) (lf 1130500273425743892) (lf 13758980291) (lf 13758980291)) (node (lf 131407143297191) (lf 7674584207470803320854) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14027202705) (lf 3539307) (lf 14027202705) (lf 14027202705)) (node (lf 11879686289) (lf 112162266251316) (lf 11879686289) (lf 11879686289)) (node (lf 8781650092566125297862) (lf 1022439172210409508) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 15906676909) (lf 7231916400593078714404) (lf 15906676909) (lf 15906676909))) (node (node (lf 1777817) (lf 100064484524086) (lf 1777817) (lf 1777817)) (node (lf 1116992775226982552) (lf 119860458373196) (lf 1116992775226982552) (lf 1116992775226982552)) (node (lf 48934106488855) (lf 1044959922616074328) (lf 48934106488855) (lf 48934106488855)) (node (lf 13872496543863466164312) (lf 8117459209618201296958) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 105014031999119) (lf 837764099294576684) (lf 105014031999119) (lf 105014031999119)) (node (lf 1548449) (lf 139653278580836) (lf 1548449) (lf 1548449)) (node (lf 121510733455565) (lf 7231916388498450808846) (lf 121510733455565) (lf 121510733455565)) (lf 3227925))))))
set_option maxRecDepth 524288 in
private def p36360 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x40fe027903e9fe700fc7f947c78f8e004204bc0cd012a025c37151098e5e1ccc799441588b2192c20a874ea20f1d3c08e9102a20b14e429d802ea2071b7436d809d206544060ee81d7011a02ea87fc4e721fb104c22b50fb812e033a5aec7890f162d7287bc6f3048a0b1a5fac7890f0e2fd21b7c64d0dba097416e436d86de0db20a6c14d21ed43e624480cb013943de2dc85a0a1eb14c43a7436d86da01fa7c0c071003e0972708ce111f0a13647c050f3809a013c1af485b8c821c5c3ba82670ced1f563ea885aa1e3409c17650ef909a0cb2876c7590dde18fc3c288d5109a248432c83310a961e7a875c32d058e43a6428883d920e20f2873c4791f613ede1548fb6a1cb14b430b85d69133241c44c50e3807600e400a801303ba074c2f081a8a1c3162c3a750df863e1d3a86ec78b05520f4c1c350db865a236e46d890710a1436646c89191075435e42188609fa33f443a150d58502344a859d0b300d5434e03590b3015123964728919112d43462da859aa19f241c46d47ef808624743f780c0a19b207410d50cba192145a3edc9150fb601aa864c8a3042a21b440f50c791b2246449350c582e201fa861c58f0b26083a860c8b1100f2474403508b82f6422a485c92512161d0a4abc3a5074e255a85fc215212b425440550bd81ce087285dc8b30ffb247c3fe50b997de17e45c650b79032086a53cc3a514e9299e53383a514f142d623485b2a167423c3ec50b1977617ec5bf50af8bf217dc5bc50ad820a050a855d0ab175e18545ef50ab8c2e18645d050a997de429e5d1861b17a542965f68b8b0bea2f22851c17302a942866098fff97da185c5ee47e59ffe1f9242bc91910ad427e3b0890d923224343a148b5922a22d284ec817213724743f75099842a425e45a9095922a206a849c8e710c1424640d8214915f1dcc2c388af0ce9227644e908f923e1f92846c17d211703ec03f508981fa01fa843c7e5123e2022842c0451012050a841c9bf138201fa3eec06b0fba22da840c8b5122a227a413c915104d41fe079807ea0fb05fc03f507ba0c217bc371853f0a7a0abc83cc2ab005d41de20a840d0acd3f160c98fc4a0eb0c7418d9036a0e7219443788c6a0e31e3c38f87b4a0df1e3430687a0915b246445648f78e1e143c36388f709c141b607f807ea0d721bc432506990b2239e48388e6a0331b1c80c8860a02f1e2c1ea9016a0cf3f2c49050658f261e8a80fc641203d418e07880cea0c31b6c3a485eea0bf110433a505d8636159c215802ea0b71e4c18a83db073d3ebe24085310bfe17ba7d6c7931f5a0e747d7831b063a40ea82cc7930f49204648e8810a0af207482ac7dd00d53eb63c986e105620acc7d650538762411a81cc2990d6123de47b892511291f563ea883891f723ec36349238f261d3418d831d207217c23e8c7d11245414621884c6a08f064c823504d8e0a4132827c2ad0776413605c82de917b24bc45e504b8c1a1e92824c3bd0f261c0430787a6a08f1e4c18a83e7073141162998535005d12162448485005d19e63208678a087192439084530d0d4106149828d0cc940fe324864d04ed23d63ea88f50d8d23163638921125e23d23e9c7d3118940f605c82e0917f249445f503b891a40e6245802ea06f120c23f802e9f933f2445f5035a04a24ca819c64b0c9a00ba818c5370c4a17c2448c90711213fbe3828feea05f14ac2fa85d4a05b19243678664a057191c37d8664a053191c37f8feea04f2104812c91911c9408e15182f505d93ece7d986c6a0430f1c7ed501f888219e2457c8e7120e22ba80ec6d90daa0f6c1cb500f8f5e403c176501b8d8e230c80cc90711f5405e1858386a02b0aa4185838ca0271ccc3968f56a02322f449789209087241c421500f9086241c49a500d821604f213ac04f04e91f7648087dca017103422b5009807e024425980baa00f00f4146822f04b94016027828f04e9400e0b38107024a085c800c7fd1fff247c40c418d8a6e17aa0c5c18d0012062a7fec0e10425043e088810f0e9d3bce18783969ddf16243a74eed9dda3bbc2308ef29ff71ccc28b4eed88c611b47764ff9807605dc03f467f8c9219fc3714ff7845e096a7fac051082611f422a4ff38c8e192c21a4ff1851e0a3416d4ee79dce3bc422f8eea9dcf11942358ee69f533ea422d845909d610342634fa989ea3ea27f7c793055a1b8a7f6c17f1fcd3fae3908fe988fa1b8a7f3c04f052201fa7f2c05100fd3f8e39787331de93f86324878f0e9d3f7e0df81c50685209648f882491030a34027822f04f11cde48e88808d731e1442d88630faa1f4c49088c50bae176439b86b90f3d3f7615682e103760e727edc78d0df61e8a7ecc37b06fa01fa7ebc75b0f0e1dbc2948fd58d6a1e7c49087d510b624241c386c30e851ad635a86bb1fa71d0c1c38fd1921a246442f4fcf87ba3f1a7e6c0790b7d3f2e497885a9f931f444984fab9f5617c27e3c7931f8b0ab41d7839a9f6b18fc3b086f31f693f0e18783428cc7191c3314fc18f2212042f74fbf8276075a3d4c78d0e021ea2310c7910a6e188424385e89f7b1e4429b8621090e17c27ddc647086219aa7dcc93110bb249442e4fb7860e0e1a7dac2450cb13ece49288f69f631e2429585f70ba924b6497892c9f5f17bc3a6839c9f5b17bc7d5c53d0a7e00ba7d4c41308b9) (ReplayFast.packedGroup 6 0x465603c85c4a32712048bb5191854e0c1c1c5518f8e0646361e787a6a31714a42a6518982fa170a8c3c2ad072d461624086050bdd460e1568ef2a3030acc822517f88a613fa1d6c3ad1de545f635190f4a2f7104421951798e3e1eca8bbc705017213328bac763121945ce3448782a2e3009418f516f8d4645b634086850d9245868209160a2d714c42b35169833e3eb28b3c23304b145960cf83b11f59458e38386e28b0f1a8c3c185a506f6161c21e86810d0a1b248b0c275045e19928afc40d08a9457620f854d094e456e44888a8a2b31d4c29685a7205d455e38f86870d02455614986b2a2a705542cf5151852609d28a7c23704e94536210887f00d5452e2d38586a2931bec3d051478792451630387a4a2870c8c32b51418fa623e289fc6fb0cc540be20f902ea27b024c066513ba26e1e0a89cc11302e2055289bc29f0d5944d6156839c9f6314b42d38fb12267161c45688c0a26340442ec512f8d5a1e0a7d4c2451f51035604980d4a25b14bc218860b0acd212e3ec884b05f544ae346900f8de2403a817c5f5205e2382894c931117e2382808d0110f3d449e37b879ea24b14c42ff84310acd448e3e487f0a0a31bf482851218e021e8288fc09320c5447604980cea23717fc88cc5310bd1445e1e487a4a22b1954889c54d222322ac46e510f87923f6a87ac6fd0862198a877c0f301a5182638086090f411ea630787a8a1cb163c2e150d38e02183c3d050ad8a5a17e4845c4770ba941ee14e86aca0bf14ac82ec4790ba940f617f82fd00fd40be2a688a71181408e0898154a02b14dc2f4500f883e19527fdc6ef0f3d3f76154838c9fab1c8c3d94897912e22b42c345018dae14027dbc40d08b13eae3e387ce91c311dc4704fa98ec243ba49ec31d20b924be01890d2924b1e4483d48f788ea23da48fc787201d24763c98fdc92331e147ea40978096025a1b7c64706dd22be32088ae8d6f1e447d546b58d6e1ad248ac77320bd244e0288fa8922311b47fd490f8f2243d2484c78b1f6d241e02290ac920b0a6c84549018f0e439247fc711204523ee382903c91df0f4c80a48e18f1240ba32ac63f0ca9049601981248ceb190433a4249806a0922125c0350495091e01a8246884f00dc2134423806e108a210c0370841109601b8424814f00c405340a38062028a052c031014902a601880a8828b01140a24143808a050a0a4c0450291051e0228146828301140a040bf808602fa061c0430185030602180c0818b010c062426b808e09aa136c04704d909a6023826884e3011c138412b806604aa214c037085109be023826e825300cc09441278066049a222c0490889111e024844688870124221444b8092112a224c049089119de320867691af249446b4871925e21c23efc92f0fbd08b6497822c91a724bc47047cd92021f3243dc90110f520ce48088329053240441447e992021fa23fac9010fe9228648088a0910f240444347cb922a1f2a442c91511dd21e648a887890632454418480b922a202a3ffc9150ffd21be48a888490a721bc429483f90de20fa205c8d3081522ae46988aa9127234c44948f3920e23ea46cc9071209213e48c884e914f246445348d192322362436c86d11a1232643688c890ff21b443f48f190da23ca45dc86d1175228e43688a2911721b444548cf919e23c2435c8cf10d5212e467884a906b233c41a482b919e20aa47ec8cf12791f2648f87c890ef247c43b47c7923a1f1a465c91d119520b648e882c8e87244c3a148f992221d0a439c90f0e8521c648487428d8f23fc363482191fa1b1a3f0c8f90d8d102e439840a8fbf21c4205422d904208b2035c7e100d51f663ef806a8faf1f6403547cf8fae01aa008c7cf00211f363e680108f971f2c00847c98f920042886c41f0de21d7c254809f05c208f432c486590ca21bc49c87ae870f1e2c1c3438d8f160e321c4c78b07110e2e3c5838a8f3f1e143cf47af8f0e1eba2ecc7890bb117763c485dc8bab1e242ea45d78f12175a2edc7890bb5195e31f86568cb318fc32c50fd80a243f287fc05121fd43ee02590faa147013485150638096418a827c705209d3f163c98fc4a2170a3413a501d862a4072825c78d209541063239040a01b00ec806500b80a2402a818c791206106363c8818c9de71e4c7794ff7851a3fda13bc04f04ed09e6027827884fb013c13e445980a2116222ec05108b9115e028845688ab014422a445b80a2116a3dbc78f0f6d1ed63c787b48f671e3c3d947b98f1e1ee213dc04f04f5096e01e825a8bdb1e442f645eb8f2217aa1cfc793073d17c63c885f08bd31e442f445ef8f2217ba301c6030f511e963c687a48477193411d44178c96105a068c04b01a1035602580d48d0f19243434157809a055a0acc04d02b10576026815c82b701340ad40d38096034a066c04b0199033e02580ce817700e405d413d807604f20aac04d02a9199632386648cd3191c33446858c921a12341c6490d051a06324868084b300f412c4261807a098212ec03d04b9097e01e825e886b00fc21a4433807e10ca21cc03f087110de01f8436887700fc21d43978f260e5a1ccc79307310e6e3c9839a873b1e4c1ce46678c8e199a335c6470cd51e9e3c687a68f471e343d147a18f1a1e825aec78516b92fd63c28bf49f5f1e447d74f81807a3e02830c79120c1)) (q (ReplayFast.packedGroup 6 0x291a9bbc0ff0a454dd60ce8199005d4dce39186330f714dc630b8b588fbb1f742d5536f910e22da9b6c6ff0cc54dae0b9859302b14da60b985930b814d9e2068436a6cb21ec45b45978b2e1d3a806c16d20194d8e11782589e370bac78d4685851e0a74342536186360ac41cb51518d0e4544340535f8cd60a64331535d8dfa10b433553198e0a0b823a9c75326314d6e07e80ff08094d666e48f0b05823cf29abc0f701fe132a7d6c19f0c0a3eb29aac0ef2279248e3a689228d6f1b8415882b30d6d4d4e29685dca65f107c9975351852e09829a7c02904b94d362b584c30ad14d2e1dc87a2a69314bc3a751cda15a17e48e649158c8224529a3c16f02ad4d1639684e0a6870f7c3da53418c461ee299fc17102b5248e2f8848d12454cf6229859aa6770ecc9024feb8c923faa930c2ab055e498217cc0e305f2028c8478846a6730c4c0878342a66f0c541cb533591e621ca999d0cf11854cc699684a8a65f1954253932d91262372995c29904c14ca61828870a64f110445753258f1e4c8e186874ea6430a9c1c3531f845e09d28c0c74d25ea46041ce531d8c1610c42b7856d263714bc2e153198d2a195298bc6fd098e133c33180f90d5201fa98ac5310c02468a989c4310ad9472637f91c8a6231a9c8a78686a61f055c1f68158a61b2a3454885f715394c2e28e852501e61422984c2eb04d1488e22c84551fea488a983c1710f021a0c1ad930582b24c0e08b81150e9d4c0622192ff91161fe297ec02525f703bc0f380cca5f305cc2c98156a5ef1b2436b84ca89a3134436784c8a19303a48648512a5eb0c6c158839ca5e7117c204812725861082978c67304d54bbe37f8664a5db13bc28f4fe9886e10cc37e8fe8a5d7201c0a052e9806203943e752e78cb612dc21a44fd8cf613f422b5275a4ea1f5a972c29f02fe1e0495252e38da21b8426652e182f603bc92552df868204f296ec6fd2569141e445880e8a03140428352db8e3e1ee296cc6b125af01f42e152d58aa61d3a969c0ff0a494b4603c85c2a59f12f429252cd81f2148a965c4af0a494b269618126a237120488d52c78d921b5c26652c58c1615a2961c87f10094b0603d8522a57f1a2c21152bd8f021ac23f7c0890fdd4aee23287daa5731b3c37082daa56f1c0c3d344af895e12fc37152b5853e1e0435952b382d204142bf8144a56315543a752af82c2041409392a1a5420302956c2f5140d4aae07692a981160342953c31906260dfa952c311062e0dfa924c0ed24914a8e91c812725431ffc3f9529f8cbe10da94ec1190e9d4a6e07984ef01a14a660828126a52f08cc12e52958cbe1aca945c06300d24a2a949c12525230024051528580ce018c005800f25094a3e3c085c4a51b15c42df528b886e10cc32784910492209c3f380a8a5130dfc943c3550e9d1fae41587eaa50b028c941d211024d4a060838126a4ff018c03482e7010609ac053908f105d49f6275859908a949ee04a80d0a4f3241c93bc80924eb1ff409352738b92204a938c009014949be125926d84da20b4411526ba4ce16f2934c82b1005499e2068fb70d4610da92ec08324b9499684787f0a4c702ec37f86e3059e1992912c125244a050a930c313005d497e04180c2a4bb030492e87f0902704240c481431016204a92ed08f0149496e04280a3031220443f15259811603b40675257890e18a42f85255852a0972929c13b24a30d0c927c29704b549360b1923902121fcc4058142a49700fc03f5249811602ea923cbc30bee2f9a922c5370b39490e822856aa483185c5f2523f9fa2242259ac76b0ed22cd291ec109028148ee06e80db1da948e604480c0a46f03a406f8deca46b11b46bc52339ace343c3398d7e8d431f6446786a0848f08ac123523185a6096a917cc8f06523402916c2ad073548ae0b7815aa45303bc06952278e4209cc34352258ffa2022911c7210dc5488638d87aea43f0ee418787a30da20e7290ec3b32435473e3ad91cea4370c541ed8398a4330f7c1d89216a24f1d6c89352178736485636c87b4a4271bc48f352118fd22002907c4770951483658a8bf9048a2a62905c11302ad48261f487b4a40f16948b943c78e060f1c3d1491f8e36247a902c31507b60e5a901c23d0cad480639084530d0147fe38d8ad8a3fb09143b08656a3f70c1448651f98d8a0e328fbc3a51211461e1d79186a3eb0f443da51f387be0ecc8d4d1a90f4547c61e487a2a3df1d9c48643c387861e8a8f6c0e1015147ae122832c95031bd454051e98a56175a8f3c41f0cb1479612b8342a3c70edc8df51e18fa21e7a272c4790e3a13928efc37516294776324874ea2ff1c848bf51db8dfa198a8e1c75d0dee470a8ecc6f5170d475e1e887b6a3ab0f7c3db51d3811600ba8e8c3050eba47028e7c6f50f3d473637a9010a39705b40aa51c984ae1992540c6f71501471e3dd8c08a38b1dd4133885b20d341a41a651c387521e7a8e0c6410eea24328dfc30f073146f660491bb8f7630328dcc13b0ad546de159839aa0af415c10951b580fa17128d9c7230f6946c637082dea35f05cc0ad51ad88fa18da8d5c29104f546a636487b49e3f099c78f51a78132469611c802ea34704ec2b451a18856159a8cfc13b03b9467603c8524a26b0eec89a42d785ae1b8a8cdc16f02a9452e294914aa333095c8cbc6ff0cd5) (q (ReplayFast.packedGroup 6 0x19c0318491042a205c40c909b211e030405184d30a1a3a4ca7a80bf29e63a0aa7ac0ff0a3d53ce17482e71d1a3a041608e7d045e0a341ab8274a7f310349fc54f189e253be079851ea9db1bd423b85f9094d42260b790888ceb1b14360889911ce13843968674a9d7066c0cb9032a31717ec8c554e98c9619243a484570b353fa67f48432a123036c84854e78792412a5d0ca330c622e82a72c6fb0f4d3fa69718fe8a9c71efc60543db862a0f6c8c354dd82de53740ab853f0bd1132626484cd0dfa4d9aa70c64b0c8e10daa6fc0ef223953760b78595283a17baa6dc5370c4617a2a6cc0b3055e0272a6bc4410d1a22ba80ac6252029535631587b6a4ef041493b54d388ce102426a9468a533058494c541fa83e10eaa68c17106b20552a67d055116e16c27fac5011f6e52447fa87210a0953368af840d1fd12ee63298bb8a9974ac42df54c9897202ea9ccd3990d39531e22a944308b1531624f94c3810653027ddc6fd1f7552ce17594b2a983036405254bf82621712a5ec6fd0cc9520e26a94828c3b172430e4269845609a200ac01d002a05e403f54bba7660292a1ac089286952e62489488a73f08049cf54b789de1152a5ac77d0b6152ce339826ea53b12d421942e382fa171216cc2d90da20b8a08dc11b253952c6041841d80c6423c3fe80a5083a049aa57c17d292d490e011801d002a00a492154ad8046007400a802900564a7c32f904504ba0c4c3a754ab828a52a62838446a94f05f4a135365a6ca16aaa52c17f0f020dfaa51c44728461092a50c67d04f1527e0bf85c2a93b09649b6825ca93705fca4cc7810b81525e00e8015211152560929493a002084aa48c40d0865523e25c851ea91b039424e80a4a917127ca44c0850149521e0b3946aa90b18b4a10548388c2110aa40c5c9147d51fe0b190bf028551f614f807ea8f71804a3cc5310bdd4f8e27880d2a4ef058493b93e2a8ef134c29151b38c6e46cc31c520b83be482aa3ac1e1019951ce041947181b20302957c0d9255d51be05284910a4951b60798522a8d704149ff54698b0a110a1a9c3530e9d519e29885eaa8cb4a1c0ac546380924aeaa30c015003a01faa2fc233063d5176009801b00fd516e19a874ea85307dca145293a11e4a4aa2cc4a10149515e0229056a8ab03f428f5453881e10d2a28c90b11c619e2a27c4eb0b1e1152942c4c30abe10ca8a6c04908124532413c06905824a14124882710521f9c40080a30012049aa26c33504b9512e14f86aea8932e0c5f285f917f9511e09e83370e9d51162068fb708aa510e3908682a883059c9404091811e024437154298b2250a2a1fc1730b2216faa1ec033043a206440d87fd000f1f6c0038126a877197c21a543989ba0302a1bc2eb017d4d8e1469362a86b1364060543385ce02faa18c07b0176009c2195275806649d2a17c4090ce61112a16c1f9227950ae041849d014d50a60b9920aa84f00e407a807e89d313a427986e2a84b117c20484430842508e43b8882a8431c8c3dc50b18c5a3f52857c4110871429685790b1214942be85790a4a83f18440de8fdaa83b07dc905541b8afe050aa0cc2c1014d505e33e90fca12f085484b85aaa82b05cc2c88156a82720d41365411805a10daa07c163021242fc0a050fb820e05a42a390bb824e42ec2d545958b2a045c0ab44f789ee43eaa06c1132145502e140822b0495502614f82970cc9501e27d911ca80b14bc2da856aa8070584a00c10524f14ffe10a9001024d4ff627d915ea7f709dc01280d0a7f312d42b28432a7ef022405f53f5840a025a9f9cc7b0ce6321246bc57f1961195e32b88d711c54fc60499032a49b036c92653e98dba4fa29f7c36527014fb60268113206606440aa53eb81b6319a9f4c2e127ae0b7a9f3c67318014f960b093e3820a05025ccc68b17314f3e08e9032a7974f2c6b184671af143569e790d51a01091e19482469fe31b749ee87490e961924326804f1fe209e4819835b02394f864008126a7bf03b404580cca7bb00f401c82e0a7b703849ecc08501454f5e323864d24a94f560bc85610b894f4e07580dd18cd4f461948b08a79f0a241428ceaa79b00dc01a8cf4a79711bc2358d5aa707134c9c153c981c203a462253c78fb61f5c3f392938ffa4a4a9e2c34127014f0e023804318b1340e6818d2b0506344a681c28b050a340a9e0cc850afe31ca9dfc8f310c20e2a9decd730e62349a9ddc5c919594ee60a190c10b554ede0708085276b028c9d9c7e504294e06323864d27014ec69d78bf70d2a30029d7c68d0d222fe29d6cfcb10994eae3298cdaa753058c0a153a78092011465253a58e921924325859f0b3a13ac22b53a38a962c229d0c6470c9a0a6412e51158de2107c88a539f89e249629cec6470c9610dc3048ff2a737191c325855f086d4e6646787d8a72f1924325858f08b14e5684780a2a72712d421a537b80764dea9c8c6330c624b44291538f80d621fc214538d81f212e4292538b8c8e192403886aca713191c324807700721ab436d86470c9200fc4e289bf1392133c34589951b0a31342508d62a59f03e496753879af21ccc695538582fe01fc14d829705b94e0e07c851e834f186c51941a3834e068c8195381852e0972853c7ab2156429a9bfcd6b1afa15fc657537d851e09da9bdc10d011a40ca9bccbeb0c56) (ReplayFast.packedGroup 6 0xb0473a8e8302ea178e14e906c8a1b147405644c1815a12ac273851c891f02b4059840d00a200fc6508c9f098236742868e21021a178c74a84711d3619ec973890529221574247802f0133026c04c86e2891f10340568e9508e23a6c973867b1942327c012874f04721b8c273915f091e179c2ce4905881a02b464f8ca10166178c74a84711d364b9c33d810d1cfa014401f84ab0dc60264017822904720aac9428e8305821a3c413c55d0e9d1a3e20680b3251639f22f1c10d081a014401f856302f210cc9b385bf027a12ac25b858b0cca1d3c33d831129fa1b8a286c4c11b3a178c74d84711d2a43f405680b31cfa014401f806700c6143473a817d0a4a124494f87e70ffe049c00789051fce3a0c74082c1104e1a3c93f8de7012651d294fd4c3014a379c04084ef03c2033a286c4c11b3a178c74d84711d2a02b4033806327fe08540048819211e0294248850d2a0213bc6f350fd815a02cc73e806700c603fc07e80f31d0639d46f382c101064ed22f1c4c1023e02b402890fd0bc612d4950829f249605ec0ee528581fe0a7418045e38bc6328420680ad0cf6327c97386e3007e014404c802f047252443a7855903ba49ee07e85248bc702b420684ab09ce026ca48915f2a02123c29785e30ad119ee33d84ed08ad4696028806729fe20043f494c31bce03cc277927aa1fb328464f811a9fd3209c74144c1815a1034028803f00ce018c6508c9f011a03e425c80bb086a06cc0d686ff1c4239d429084ed09ce1b8c15593ff020600ba056c40d00a200fc6508c9f1d2611b42378e951d3602b4a4892b1098204647f48d9d011a4b940174fe999423a4c2368e95081a11bc74d8c9f015a524495884c10232157c74b84350cb6014401f8063093e4b94017809b012602646f386e3253e19ec74c858f1f6d1306749846d1d2a02b4a48855f1d2e158c710854300ce018c7378107024e20043f484c129163672260c0b31d2611b474a846f1d3602b4a4885431942103464f92b1086a158c7108e6f25ca019c08381270ff6426c32d8051007e018c260802f0122022c33d8de708ae134c91c44c19942327c99c8319051b0a7ca5240ad881a3a4c2368e9508de3a6c028803f1942327c1469285096613140568563256210c4260811b053e529c0eb44c980c601a4173808904d6030c33684d308ad130602884c1011e4692260c6e3244619ec258c5b50d5502b69b38e9308da3a54206828d098a11bc74d8051007e328464f84b10b161d3ca04878102fe4a949538fe5015a00ba258c46f1d3611b4a4d8e94851b12442068e9308da3a542378e9b007e3674146855f09621304935846d1d2a11bc74d806700c6328464f858b0b1e1d3c74c84fd1cea4a7c6f384c9023639bc9d9948889fb1e0417144c980a213f43718239012a00ba146c40d1d2611b474a846f1d3602cc73e8051007e328464f92c725c60a3426493671fd2533424190fd282e162c3528e810e9e08ac96e8179021e04f4991c311005d4b762368e951b3a02cc73e840d00a200fc94582c11d0642340ee529f89ba4972146d2e31d2611bc74d846d1d2a10346508c9f08620a3491185b524c70a7c359428d88de3a6c23692dd1d2902ce2068051007e328464f80b3051a3a4c236846f1d2a3a6ca1d865f05324a7c958855f046652b496392e304b640dc38286e2851b02cc2068051007e328464f950729ea12d493184ab253e3a6c2388e9529ee457c805858b0e9e08cc146802f021e046c0ed428d851a19fea368de6851b020464f8ca11d3611c474a858b0e9e08cc33684911b3a02f414680990cfe3a04960932326ee0b7a991c23300ce01a412c832106763884a6087e70ffe20c4092800f04d60b9c74180ff06010a36a6c809d0db21a0c9b1828d264609d2a7bd4f5092202cc6ce806309a613bc92e8de6a4c753d420695070166367401f8ca1193e150ca7d94f709ce10c4a818e9b08e23a542b192631c41540e14c95050d5953d6206943b2a0653d2a7bc0b322be14bca8494f72a021672a84d00b29f61034a838051007e328464f84ab0862541474d84711d2a4ac4119802f06264b0494b5505881a014401f82990cf61b8c11894ad005d53ee20695070166328464f802529f6457c80595050a5e0abc16f80ff052a51742db8e950b3a11c4a7b8e9b095619ec3715507896e198421a5505a2be14bca82859d2a0610c4960825aaa0b54148af852f081a53dca2784b50ad154168af852f1942327c2b18e950b3a1d3c23894f706763a6c218932aa9f702040598d9d00c6134c2778de701821fcca7d925caa0710340598d9d007e524421a85430ac6198471092632a0352442b1855f0a3e4a8607e81dca4c7014403380631942327c26984ed09de139c3718de70462020c95094fe816710346508c9f01663a4c07c84b9086a50ec330851f09da139c048926281671034a808051007e328464f846d08de3a5474d943b0cbe0a64a5692b10466096c059802eaa0310cc94f84b91d3611bc74954fb89225244206943b1d3611c474a85631c4210d4330854300a200fc0338ca1193e1ffca7d84ed09ce1b8c11894ffa502049c737810329fb026401754fb89225244206943b1d3611c474a855f0ac6147c07e80f903b953e640c908f102e426c0318083014653cc05f54f7881a513ca1d94f59d2a11c474d450d8106)))) (q (q (ReplayFast.packedGroup 6 0x11aca1752df82ca506a96ec0df2855091e1408246a553058c9db52a781e24fea952c6cb27114a8e0b38126a4bb036492e52a1853e4b8294fc28525e1471e3de91c68fbf190c3ef422d8c8a08b2205c6430815244607589109bcf13c46f3458b8532162a921c13324854a5614b944ca5170a6494a527f852652823a9c6e70ea549ae36593e8a4bf07eca03523b82ee4b7a48ac715122948de06c925ea4630a5491851a781be48ea8d2c0eb246d2a063748a80920f058448348ef8f1623ba8c6c3ed26e5442e117910a9fef00f47fb50fd854e0f541c3409b8236026c0d443e987d24cda85dc313264541d681b9075032e0e7283cc6e5178a1bb454686eb16f21ba45e4860f231924960b490ba833b02e43238481124a133c3718199033a10b483c421f8442087c03f507d84ae23ec9ae82af055600bc189812f06853fa624086050bd93f26839838a9d373f243d74e958c624b6a748c29b20f93a3e14a82589d07242c42a834c8b5b10cca5e84368b5316a403385ac9d0311b407587ce9cfb13ac22d4e7583e644f2737d36f0b5538862bb84d50885379e10090ee9b3b01140b287da9943198c12d490584560922347c0f309e219fe0fd911c8b17197c12e450d89ba144a27ec5770b611326078913c81671b643708508815b13240568e8f08ce3a4c33f80b31cde13f40dd8d9d015a3a3c2338e9309924ddc0d88e751d06019c03194f9043913f60568e8f08ce3a4c264806700c63a5c9668d9d0942148c07e80f31cea379c9d994c2899302b474780b31cde117c74884671d26019c03184d309de379c2648e750436205c84d80c10012020c6ce81bb1d2e06cc710854b27fd13260598e6f099206c474b44c9815a3a3c2338e9308be3a440598e6f09de379c2698063035a367420ec4a124b902ce0568e8f08d63a6c22f8e9108d23a540598e2102f2107401d848f853e3f9220ec0ad1d1e119c74980fd01f202cc710818108d23a542358e9b083a3a5c3c093d4883b17cc0ec40b38166041c0568e8f08ce3a4c033806301fa03e40798e751b3a379ca5890b68167019c03180b31cea524c0598e75015a3a3c2338e932882152c74b841d259e367220ec0ad1d1e041c033845f1d22119c7498063010a10743f8848e816702b474784691d2a05f42648de70166200427e44c9815a3a3c2348e9502fa117c748805108ce3a4c03180890992529c6ce84fd0ff6200484d87e921fa0294248851e89fb041c0568e8f08d23a542358e9b00ce049c2a1928e899302b4747846b053e3a6a247d0fd0a4502ce3f480ad1d1e117c74884671d26018c277851f092252249548d9c815b02b474884611d26132407e8067091e150c0598e6f08c63a542b18e21020e049c40087e900c64e3429294b91b39139e8ab86aa899302cc24780ad1d22118c74a855f0991123e0568e9108ca3a6c2318e95091e13f473a448f80ce123c2738ffd1b39139e0568e9108c24e34749448f815a3a442308e93091e4e346ce448f891e206484780b31cde02b474884611d26018c042946e891f20648478817213602cc73780ad1d221184749806301fe03e40798e831b3a379c9ed94f327ed08a636486d905b502ce0568e9108ca3a6c14f80b30a8602b474884631d2a158c71082291cfa123c3278431015a3a442308e9300ce018c9c692d31fd23672247c0ad1d22118c74a84651d361e0424744ab804210d2247c0ad1d2211943598e9a845302b474884651d360a6494a84631d2a11943c08e9a816702b474884611d26118c74a80b30876123c74b94e504524292247d17b283e17848ce85a30b7d08a62928fcd0c421472059c0ad1d22118474984b50972119474d84631d2a02cc27e81dc816705e494740ad9942327c20680b3015a08a42a1843326ce12e425a84ab096e367474b848f1cde241471085471d2a139c332840d00a200fc33d86e30e9e046c8d344e7a6ce162c9358664891f02b420682290a8610cc25a84b90302076c03180ad081a08a42a18433097236740428491014a1f8c84d90fd201602cc73e848f1d2a11c474d867d1d0208ac34782b705824a14741448f881a10cc25b936702f2199435185c4845302b42068063091e39bc1148e9b08e23a54a278e99271a367404284e7092212d474b85c9014a1fb446485fc89cf123c73780ad04523a6c2388e95271a3674042806700c65244a80856321fa38843f987ff250113262b181d6845302b427382291b3a130607c948e8453139c805867d1d0219b42648229004a103405692e70cf602cc73e8ca1193e130428686e309220aac9428e83058249fc6f380f301a1139e2648025081a02b4973867b091e39bc0598e7d00c6328464f84d309de139c6f386e301120aac91c92850fe23a0c847855d1b3a143424894188abb03e4a6444c9881a02b4973867b091e39bc028803f00ce018c6508c9f0992367407c84b9012252440178521020604c426984ef1c424a8c6f344c9881a02b4973867b091e39bc0598e7d007e018c0348ca1193e021426086e30a1a12448d280a51c421f9c3f18831213643f48af900b0cda19f4740822b04d64ddc74182c109920b943478de71d1a15742b180f327ea167287ec4d309de03046f3450d891e39bc04280ad016639f4028803f00ce018c28684d309de379c06087f30fe2426c3ff908f102e4a0471080a3042a) (ReplayFast.packedGroup 6 0x55dc5224fb19f621f043bc83e3237954f623c953c9f631f043bc95af2b6646f4838918d1f622fa2ad9d5af0f76292cad8c7b50f6e1c8c31b55af8f821de4ad69575237956b63e08a44a12b0d8458a4147a12a051aad5c6d905bd5466216841685c71894a8c819502a60b8aad4c3c52af9569e36c904caabf0ec4aaf55a58c2e28f2ad1c19f0762486aad0c69517ed536e24094daa8731814a1c4fb197522f6460084790c2a11047d851efa3de2302acfc6e711e556760eb81dd011a06a2acdc259289d4a9e14792a6ab3302640e9542f88f21904a17559797162eb42878c0aab23564457f5595833e44d2a8cc53702a618942ce5341862e5462311c6232681564e0ca818c8c47065436b8622ab232c542878b00ab1f121c31485ec831b18940c6558d8c821c54462433986721d3a952c64b0c9a418495293748c4714dc31185f0aadf536c36b956e85c70b8c105415782da055aa84c4530e424542886c891219e18fc37895092219479e31f86f12992479aac5c16329755626518841f148119e61338678a0bf186482f5047877a411a361c78b10ba1b0a0d3c1a71479561638d9584ab0f295456a82450de61962ac2c7191581560e5878b1b0c322c02ac0ca4b147e186451940a781060364053557fa5560822abec0b903b1547e32084792a3d55ae315956aaaf7188c3db55798c4e3f52abbc3ed29a955d631887b6aae72c648fd8b40aae3064c31b556f8c461ecaab6c3ed0f691b0e361890a9fd318ac5d0c1951fd118b65d08a330c5a28f25d0c633174155ae1f687b8aa3b18c4a8e4347868e2432ab4c45122a14ca63b59328aacf1c7c34050858f920584842555588ee17d4295863f0de2107caaa87e0aacb18cc96d5563807e00f433555618c261752aafc193073155763aa841f22261d4aaadc3eb1f8940be295902eaab32d342fa8b5aaaaf01b40175555914e1532aa9c1770279554644884a6aa9f190438a847911e547be32091ee970317ec2fb8b80aa9b1b6c3a7553b86161d6ca9d503b862240eaaa5c7210d01552685d874e8e7f1d6c3c285292a191b0e361873f070d551e24385ecaa7714a4a9d55458f8e1f8aaa1c653084547a62fb91e8a8af17dca2b554188de144a550caa10d162a8aa93c41f2a4d54fe418826caa7b1c74479553b8eee2462419c833103954e602780510d0d54de0c085daaa6b099c47f489d913a144a33bc70b0d221d9c33b55338182427684e8214a977021407094baa92b041c0b39494aa6300cc01b8550aa5f187c465889aaa1b1904a86552d8c821dcc99a552b805600b486f5111a2221962a94c6eb08ee14ac31f875f083e548c80d88f51152060444695278aa2483ca92c11f013e074aa91c41f0ebe18fc23b85f50dd6433c44888f3201e1c9c25352e3879602e4971904ca65b4cb490748f9915623e2a90c5370e9d547e38a88f4a41f17d4907551d82a6082aa8dc02d085a4d7aa8cc319005d541e3aa9506aa2f1b141c54753883e1d4aa88c5f52a21545607493b4a663107c9988752aa271d5420f875322221542a88c6e70a561d5423b841f29661d4c0c088dd112622ac2548551013e543e08f81da9f933f24a66550d8ee62432a83c6410ece5142a15c31128551ce6295871105521e2c37594cd20361ce439f9506aa171c7c3415509854223caa83c78b1182231c486906b0d860e32a66c5f52999541605781d8a03717d423b901aa8570aaca1555038d9e1b841705501807a00e416c54ff88fa1332a7ec11b035153062fa94c0a3f71dac8fd54fb81ee02ea80dd01b299953e637c88f2a307044ca6843b5876a460a35bc6b712460e72a7bc4b3098a1b8aa7ac6410eea099c74154c18ebe107ca6094cd8a565332a79c3052281536686788912219533623b85daa96717d4a5954c990e22352a60d3330cb152e636486d7098d52ce3af86e70d2a14ac20f84770caa4ccc2ed54b18d461a0aa56c1dd01ee4402207c40f086552964518512a9431994334840d0dfa10ca9ccc46f2731523e0bc813c88a30144228802ea9170c14a28547f8dae17c2a3ac68b184951be70284df1e9930663488c18a8af14ac2ed54518f1214ac485544f8d6219929afc66b26be09621f3c31507ce0e7aa26c2a90616511e1338859869a0bb4421885882af042c0ab503b8e9a0c4c81d85f0a87b14f49ba85eb0bda14fc246802e8a7b14f424585e8a873120405c94358e0a133aa19c02f00a24d72a15c24f047543c613390f1285550be1548717277f1e2c9df5209854643da1f4d2090db20fa2834c26720d24cde346885aa6330ab499b52558e0a4c6492a82dea26311dc2fc9130a8330e8ca0c50658e06419232bc6e70d16195ca15c68b10b54c8618383a32641507e42f941b909e0cb2a0cc307054e0e1c42f884f23d71d848f554178c825142a03c16728794ffe0b19456a59703e4965493d8e9a24f204dc6df01354fee9cb874ea29b117c8a653f582ee511a7f8c6cb1fe14fa60b393fea60f19249834fb18ed23ec220ac051082923de37588f6a0fb0f2c83e450d88da143227ec46309f9107606c841ca3171d6c8c553b5821251fa9c4c28529654dc60449432a6df4dc45ad52bd853e4af2817c75f205d0dbe365836ea00700cc80150fd861643f29aec71f22a138862318e20a1130134844532381be50d2978c0e328314b9606f9438a5c3)) (q (ReplayFast.packedGroup 6 0x3f1a59ac34f077247cc17187550a863bcc99b8b35214a4c9c90c90710f6e1e2429581810326184c2eb95ad118230143209572966b3bcc1a7936107721de47419059032e066c8388b34a0b31bf49b0839b07321b64159831d20b13a0e779834f077247cc3aa8e83243241c40c995ad153a2ff46058b19180a4ebe1228656a66f0d3c1dc819f24313bce1a78ef30db21ed41dc4e839d062b72993cbed0f822fa28f3c29b1ff10ee61dc834f122e0ecc60687a9171a479c86c839aa3cf0ee41a78917076606040cf8bef2966544286cc6d10f45419603c8300a0b3558ca8d90d887731e1c1a7891707661dac3aa83b920b214ac3df90651fb6412458a8bf9241a2e1c18291e6a2db2af456c933115a941661a7891707661efc82c860717d10ee61a783b9122d436659a9539005d11362268416966b1bf4ab1959b2a3601c4017491b8f7e291248bc77f2b66304a3bfc7bb29c5169e026804b040d0d3e3bf82e3166a0d3c5a19327166e14ac48b8b330b4e2cf41e490d30f4a3f6c59685f32aba2ce248bd57514491dfe59a910f0efd2156331949122d91dfe48d830b0ed60d3c3aa8855266e43645ff8bd520e2169c5fb93af2a0e245c3bf50d9a66e2154295891b06161dac1a7878b166a1d5431f945110e2245c46a88d320e2434c3b5875521b21a543a98b7d0b4e1dfa469c52b06161d543c5876b0c7e21c446a83c911a54cde1a7933717fe55d4520533790aa14ac48d830b0eaa1e2c3b5863f10e223542e3834f166a0f2446994850f4a55d43db85f30c1e56da469cc0d0ea6535a42ac34f166a0f2442a932717de2f9483887a517ce183c5bf875311aa234c99b8ad290ab0f248a28be8869f0b8c9a587bf166a0f2459a8fdb0eaa246c3b2932717d2291429583d506161e2c5fc863f28a2243442a893110be0d3c09f83d504462b6438d88ef0f5e0604309820aa6971efc59e5327a28e2cd27bed4911ef943665fc8b8721b2300295bc26710be425642b834c97a714ac2948bd292372cd4171875516521dac84a907116c62d9434892b716b2169c55d885b11ce246c3bf52b7a0e22d8c32087ab2af62d6c3da8abb0d92216c1e188e32916411a90ecb2907b22aea84ad09516d53f4e2f99592966b2cd47e9934a84331f3440e8217842e017c10c4fd385c648741e98add07a63a0e3e08ad89aa70f4c56f415da606057259ad34b1d06354c59a93269aa756cc59ad2b70f160b8c3aa90712af6354c7e98b41180a2f7459a8529121653e27e9c7790a8655ec2de90711aa61e2c3aa91590ed61f046008bd90a52169c43888d5114a3f4c54c83c51eb60e943ce8b151f1215343028419170e466486c8bf89fa71e2c15383a71fa545661719158a75b0aa4ad752b785c60c2c5a082e306164562741d2b7275a2d747418bed2a4a4c9a35ec6bd0f5d54968388c052a0e53e64718c0b0d22216c56e4e838f821eec606876b0eaa41c45f4852b18021904741826715b1354e3bc85430b7a19046a985a717ad4eb695b830b26972da43e08b64a56f0b8c90ecb4122b31f0459e512b877a064c1cd512188ea53e286cc755225519de1338676a12b1efc5b2504795ee47cc58d43b987723bcc368934a8c07436487b43e991b60cc21edc307054e09141c593ad06610b8e17187bf0c060b8c3c383e90eaa44848ac863f0c9e4adc3079095208e107c37883db16c9411e5a6904714610f6e99d921d07b60a840c094cd2036230c38d90cf2b0d4ade1f48603079241645b2515987923f6c5b09047148144863018be92b462d92886c3bd2289180e17187bf2a4a448429583e907920b8c3b287870eaa4adc2f9860f06c245645fc863f170e2c543018477060e2a64439870323fe4432a94c6f108ee18fc3c387550e360aa4aaa88f50efa235480752b7aa4a448429583e907920b8c3aa94e517f20d8458a8603256e2a62301c3a30c0554968a383e8aa270f343d35159a21e0fa2890c2e3115f1efc5f448538f0e190438993348c070c1c3b287870c7e09143a1885306590b8e1f487550ef2150c1e488af22b20f841118c0d2242181c0ca82e329ca180c0eb8bdf17fe2e3408f85290b4e1d4c20f88dd1156153a890c8af17de0fa48ac8223181a0f2489085f30c1e2e3499895119fb62ffa998c6eb08ee14aca59951326620604a925121915e0fa460683c929ca2ffc89095111719448689083e8a9af1ea45c65159915e292a5bacfcb11a922be1f483c907c647cc3da87b720e23f6c3d287090e46184c2f986070c1e56e43c595bb044655d4457852b2b7a56fc15495290b4e2dd48ac86eb11c22fdc5d288c30c8254f25bacb751706535c5c2552997aa54a45be55bf95aa2af48ac8aceab7b2fe45c3915917b122be5f48be717462f4c22086910a52169c45755bb8f6a1c8cadb87b6ab732d945ad8b6116a62d34295905d26661d4aadbc6130f1628fc2958a45142e0aa45198a4114624174a9188c2ab6b0fb4aba4fb18c0e0f343d243e99f620fa4993d4e318250fa67d883e30f6a1edc8388c0b0e121c8c3098c050d222eb41f4957b17ba14a42d3932687d33ec4ada8b6907620fa2adacfb107c61ed43919071180a302c34887b706c22fb42958789180a1d9c3208bad0eaa2c6452483070c62242c5ee88e3122956ce3e091baab5f1c7423a88f49f633ec43e095af23753f4e6a98fd2ab5f) (q (ReplayFast.packedGroup 6 0x10121d6d215075958860c98a469e0b2fec9b08f3b2c2e2a6c58b825f0752091478255c186423cecb0b8a9b17f6097cae0473b8e761eba80fc715203d587e8388c02ac3b184c3db4f3b948e3cec608961b8326486279dd55f062a3cec59f5619885e4d7ab0bca471f8b0f747e2561598221ef46045421a8422eaab09d1c707be3042b08c08d005d54863c89520ac1f1d0439d83d710ca3f72b06cadb2c1a1c745d590b12be214b45ed560d95b60aa439e878b11e6172c5f59577148d51fe18587850e863f448358c1123af0e1c810d1d7148e18cc5d5862b17d611e41e8957517b6184c8388c030f162b6c60482a9268a1ba437386ed181e2fec8108a9aa68b1c5422086410fc23ecc8128895268a245296dc75d074a0c1c1e88b890dea4b6c3cf85f30bf62f1c29885ef0dae58343da8c10a5b74b6cb068c10a5b7249c3c583d115b60f4c59f8a470c56188ca3f92db17b6149ca868c029fd358346088fe9148d58361eb8adaac171bf43594ff784a63fdcaf58682aabb1c7cab3955d0d053d861f187b69c9339242a58f60ac131a3448a53ad8f164eb2b03c4c703a2132ab02c6e1098d580e1b88274a2971da48a5560185c62f2aa6fc1e129bd57fe3038b30abfb0b2c07182c6a19705ac07490caabf706ec26350158902181480a4f3b87b22b6a790cf3b1c160b9c79042bb8d8a0aea913d06708a645fc9138151090957e6154953cabef42c45d555f58bee2f1aaf9c19523094cb6295841f0bea154280bc41f265a484a7e8c78706163f4480b55f1aaf22faaaf7c5fb201e431c3cf55278a56549aaf6c44f22a155ae20f900f0e5a53b2a6ac3e529a951feab5862b28fd57ae14c86b29d3703bc06649018c2e3a6c48042bb857612a2af4c8e12666484aaf3c6050c41579624386270bd1578e2b381c30ad557861f195b0abbf16d431b54fd813253f2aeed2112531576e04981a8abb30f943da55d78c663f5292bc531032a495aaeac1951f5d574e1f287b687db0fb43db55d184720c7aae7c3050ec6242aae6c52f0b6a1672ae5c6310f65572604180beab8f043c09e55c5807e012c0788e90ab8716343a755c1848a3c42adfc3bd209556f6807841f265956ee3e68815030d56e638282ad077623ec05c843104a241d426755b7a3860ea4122941ba836249aad7c19f1f7956b6296861520b9569e20c811f0ad942ce85993da80074ee400187dcab4718548e65001a00204aa930c3cd2095095e1e5813b2332095c8f2842f24c1566e0829274ab0f11dc479551f8f12547aaa1c46b2a85546e37e951a8a1b037c286537181ba4dc2824c76f2091464e3029192a4271d7c909555f87ba557a807c75f201d47f637991fca543012c950529584664a5212bc6ff079604ec8cc825705c2479421780af2175436e37991fd048a436aabec73d277d55ee306918eaae7059c93a50938d1a306a33bd0dd212619da95bc30b256e437280cc2a920324372ab1c72f1a29557688594a0aab30f94838515ba2b612a2311c3e50c45555637d9562833b54043c88605033954a60448812aa4b1b3c335551187ca3a52a83d30302a953e61f29574a1bb0c2c86e5225820a4892a71c2a9070d47e6206843490bb217445f91f8a9af1ffc94c54b381c2415a98ec13b08624c740bf856ea9171804a3353b982ca4ee28fcd1f90bb950ce111819503ad4d7631f86f126794d2e36b84cea67b1e2c38d82a911e54cde317933ca6631e2c15386ed11e5181e303877ea25344a43d75327883215b2303c7bf29ce181c5e2521f8c02564a35fd06b1272218c3e9852d0c2e1ebc35f85dca3df1eec5e4516d8ae2204a833c4530b451c6638c86190f5d412638c861b0f5d411e03d807906fd1f563ea82c899c70434a474bd391ce216a5d1c0b10322076248dc0b1090613321a7c16d02b10b8e1718607069e246c5a183e51449246e171860726951d5615490588ea70c2c1c64607869e181c1ef83b11746246ca88834f0c0e0f7c48d89dd1746276459a8bef181a41245c6852b0f120e043aa863f0ea652cc46a81812652487c823491b8c0e0d3c1ee891a9747181c1a783df122d26d61228a9c91a71ef45f448af803a26d2303c76b069e419c1e48fdb0f5247bc1858607115e0f945228a410a561e2c3aa863f10e223543a98a30915f181c8f7906707921ea47ed87a50be622bc111916d11a62ffc3df8bf891a7234c3df9529170d22be48d8a4a8c0f47bc185878b20ce0f243d48fdb0ed61d543038ce317ca2dfc5f48ad30c7e1bc43a982a911aa21c4ad78ba317a5181e83383c90f4a181c4578beea3df419c1e487a91fb62d845a68ce316b655645b29331044628aa671d14720cd086632186450432338a8f4c817042d45662fd8a30a0cf0d3c48b83e520ce29225d1d0b11745419e3e0834f122e0f945225059870e419c3cf4ef393ba1eec4eb419dab4e0672741c2a914a913d6302957c87731144343434f85c60d3c1dc84f5168247cc9a58b42966b181c8b244f5a2b20ee61a783b1069e2cd41dc91f309ea3f1452444f587721edc1a78b351f8e066c7e287851d060ee48c38181063a1d2c18183b526c247cc3aa861309ea1f049938c010a5647bc8f449b580de04f227ac2e30e3e4d74779863709ea113c8148fef286626fc4ca89b529662722779c2e30ef255a403b807506fd3a0e1a78b35033e) (ReplayFast.packedGroup 6 0x88c7ed8b8917f617d4a6681812a4d0efe47f8b6723520efc608877111fe2d9c185870d0d722f1c2958219181e1e2c1e490d31fb62e245fd84770dd618fc3af93348d730864a738c0e8baf14ac8ba44a98912032c28443bf8432303c47f8b670f160efc37287030df61c0454d8bfb18122e24153863f08ee175c5d586b917b614b4523918d1e7612a459f93310fc20c2c3bb8861121a4c843af8b1724c22f1a35cd5f70baf0efc36485d717b6572c52345d7877e086460786fb17f618fc3808b8911fe2d9c3c5870315360a9c604861511ee10f42209157180515f631f959e877f0efc54d857d17561d0410c8c0f108a1f4cad685f3231d15f6aeb8a46878708641e38c0e877f0efc10c8c0f11fe2d9c15383c3162e0c1c1d185d70afa1cf45d586b910be0e1c79d8a468e7b1cf43a0cbdb29f2291a39ec219181e21143e995ad0be61e8235cc8ff16ce1e2c39190b117b614b448687770f6a0f8c59f45d78432303c23b90d3171115f610c8c0f108a1f4c31f86410e7a2fec601914922f217ccab043bf84320efc60744a98e222b6a1dfc3c320de2c5c3b18bc686c702c42674219948e08641b183c52c2a0f94782421991fe2d9c3c58a9b074e58541df8b3f061615f410c8bc70eb614ac8938927148e470435c8c02843315f447f8b67077e2cfc1858a9b2c2a12a45c486f7074e0a9c3058219071641ac495879f23861d642eb42198afa23fc5b383bf167e0c2c54d8c092c2a1bdc1d382a713a227340c18185148e088c1f282190d72300c3a084790ba62eac3198f3b1f151d0638588ff16ce1e2c479886123ad1ae61f288450fa654449b9909517b515f61df8b3f15363024b0a86f711fe2d9c153857d0b9e173452383e52c3e23fc5b3830b0f16190438587750f2e4cd22bec8ff16ce0efc59f830b15363024b0a86f7074e0a9c2be8fd522f22eac601942f15b5175e58b931d17f515f647f8b67061621143e986130afa2eac3198a468afb11e4387957d0bb90efe54d96150dee23fc5b383a7054e21143e983e3077e0d8458b83070afa0e2c430960d0f6e1ed430987232c4617722beca9b077e0d8458b875d11fe2d9c183961507c6302437b82a70f16173c2e68a47231a2eac3878f610c622f6c838952d18050efeb0a83e311fe2d9c1d382a7108a1f4c1df8181148e088c8c68bab2b5a54745ed43bf908a1f4c47f8b67077e0e2c3a085db0bae11e43099420877f587435c436386c645145c484a92c290d8e52383bf108a1f4c4e989cf0446462c5d58363171241f405c961517f640ec37787592b5a15f45ed4363a3162eac23c85c711fe2d9c37a84a906c630445fd863f21ae24a499e8adaa317575cb0a5145908a1f4c47f8b6713a6273c1d083a7074a2a6c58b961520fa02e45fd8a470dde1d64111857d17b640ecaeb9095ab5a2eaa81dc5f3233e57d22bec3e511fe2d9c56d82a90c62521474a87b91756300c36c8c090d16547c47d88d524050d8e248879513a6273c12b861106c512a652385f9108a1f4caeb8bab2b5a53e45ed436387962f1c3ad884511561f4c24886f50bf61e7c69f892120763d8ca488f6b06c6027c254857d175618845f5852b299a15440c0950e8afb23fc5b393ad15b512a61b1809f0eb617ec42288ab17b614a48c585510aee15fc08f8f791d2e076c0ee817b28390d8e2fd8d3f0dea1d6c42288ab112623fc5b3920f09522fac362847308ea2eac3108bdb0a52462c2be85510aee15fca3f811f1ef23a5c59f862929ba0d8ca0e81d68d5f192432386aea077106420f919917f53f4e7e9862513a6273c5d0921f032a2e245e390310dea1d6c36d879f12423f2c84a8b172076548284ac1950c4a2e8447f8b6725b647dc56d50219252433c8fe48e9874e43f2422c8ff16ce42546079145074a2c5c422941e90b741c413b484591fe2d9c56d82a9212a303c8e38c1120423024474884505da300c83883e5148d0bb6388885b04ce1cbc176514595b657c443188ff16ce538c1eb9378a12b23fc5b39095054e0f1c54d509598124254608870d11fe2d9c3c583c921a63f6c5c48bfb0dd618fc4108477228a2faa84acc0911fe2d9c3c583c921a63f6c5c48bfb0dd618fc84a8adb05521c44410509588ee11d484a55f191fe2d9c1838b170616507e1b08b3ea6f3408460851a985522b6a86bc6f10eb217e43cf5095abe22eaa209c6870826115279dc3d126e53c7e1e990dd04ce435c1764f059e0a23fc8108b669e0b23fc5b38adb0552302458b878b20e2300c32087b70f6a1c8c5d591a9181e47dc37488612a7a4de259ac30723ee0e943ae941e91ff274c4e7961715363cecb1083b125ea486c56d8b3f11fe30441ef91f30732303c1878f05162e58ac1d48f1e91ff58841d888ff061e58941cc48ffac420ec490d8b3f162e0c1456d8b351806099c3b88f3b212a58841d88adb24362cfc59a8c0304ce3cecb0b8a9b108223fc6045613853e0dfaae0c29904b52cd6b1296130f5658841d8921b25ea274c4e7839907360c7418786d9056645440178b171e0a55a42278c0f17b62eac30d95c1166a18d2b09d6210762486cb0b89d3139e584c1cc830f2c55584e1d896131fb6303ab15d2f507320e6c18e86d10db20acc9af9151081a00bab14c29104e9589e18d82b1073d58961ee8a46ac4711e45d54f1f980609f478f5215a50a))))) (q (q (q (ReplayFast.packedGroup 6 0x1b2c8f84ceb8c9219341478278983300ec326864b012604340174b258c8e19248934b2386162bc6153905895c707fc08e4aa781b62a8e84e80be9543205c1094a73993232c43398ca494cf1924323907a94af2a9c99892db0dba1d2c32386cb27e605fca0f87a31542344c6a58a5707ee0e5c6ab8a7327ae2bc4680834914ce32c49ee804d207929cea0f86cb0f4629ca52bd41f0d961e8c52b8a7386ea304252bd2db154234aca0f8d4b154e4cc468986cb0dba19249c08d0105b60afc5518a7304ce295a550d41f154e4cc436e86470d9619245508ae3164a424c6108b4906ea099c9c08ceb05b62c8a592cae31542507c55386dd0e96192417783f7072e30845a48b6f16431dd438b83d328992a865718c1906ea2c84326864706f60974365941f0f462c9455083f70c9a0dd4323837b04ba2a9c998937295431b7436582db154250841d48d16a83f2a9c99883f107fa4b6ca17941f1a2550be553933107e2191c326909306f60dd412e9372a8430bd45504ae38c8e19245728ae70d162b8a9f9caa726624b6c3c190931a264fcc1fe83f1283f34ac6ab82e515bd4fce96d87830d961e8c60853f1a7e6323a9d6d3ad1ac94eae9d58cdca46b134c80550939832191c3248219212630826b8d23508e211bc6b85235a46a35fa9dec46508c635fa9c9c6470c964e4a9d6cd790ce634329d5cccf0ce633a29d0c46b08e235729bccc2320194cc6324864d04f9472e6ac865319ed46366208c470a9230b2592c6470c922c92859cc1d19d13fa63af91ca983742cc6924b2398363fa45914b2b8dba1d2c8c64af196962bc41d28b2aa63b191c98e52dba5b61924553864d053e09e4998837527424dce553874b0c8e19246038bff15be2d0c58d82671a0e33ac1e9824516d6461c54f5331a5b61a2455386dd0c8e1b2c1ba83f707e24e843d182db17fe2d0c58d8c13153e0c143b083a921b54c763249136a5b7192432386aaa56f20fc1654b75a3fa2dd49905205853a1aba804c6470c9a4022901ccf9186a127467a51ef9882127c6ad4b7199a20afc66b4afda11e47b2533ca6716e22c9a533ca6707520e9c57e51d7987a34c424e8d38a3971bbcaf750b9a172304a8e0cc3319a20b0466651a98c9a192c0399556a33f32d465c82c11861463e147903ea31b53ac1ce518b99e2345c1608c3ca30b10642b55175897210d28b0c6490c96164c22c515799d6194c68451458ac6538260ed3ab19992dce0df81ab22052c96a3a8c1e95d30bd45744aa7954e1b2c1b08b2523e22c9a592cc0d06d6306432486470d560d845538b25078a4e04680864707922dc2592c6490c8e0dac3558c0d18320d849c08d01154e1b7436592051a9648bc59287a316e3307c1228aa8964b352c36e86cb078e0b6c17089f716e60fdc9bd8d570706332a553cc0d0dba191c324836b06c21aac60c8b25154e48146a583a50f822dc2553cc0d06d60d8459286490c8e1aac60c93811a020f1460e82450f822a9a590c6470c922c82893c0770d593076606864706d630721b1c6db0d960d8a80fc64d0c96407a891c20128292c8658f868b164130763e08c1ca1af0c1c43850b398fa152468d50958d9607140e387a6a0df071c263503b852640fa60cc6491831407e9ba90609543191c3248aa0984706d409881cb2205306660c86950d16308a60cc6470c92306460e42d18c8e19341689009852a096a7fbd3bd1b093fa61228aa49faf0c1c3b082a7048a43dc196d0e906593f4e67e86531abd3ee666d8c41198203840b390b29f6300249514fad82264fc27c5d1950a453ceeb008218964b1f045924f1f81c23c160b382129823245c6084e4b922e08626e5c2e323dd0f9e15981a507cd36d61718218981f16d43c14c098a6e2f1a360c4870d81300e38f953897f74dac2c9802b08a92fae6da8dcb06ae58a25edcbd90c2e2fa25e3c04d00a2168a5d5d12301812e26a5886ff0d4645825b3c6a32ab92cfe3258456894b129424c88f2962f020ca994adb82f2042c80685910aae519254dc10b2395291e1d88fac93a707d4a0649d19ec6392c2a48f74939f182c0ee49cd849e3fda47fc7171e3d217614d83008d831c8c28446bf8c2e14b435f885d071a24c436087ae908b0c1c3ae90588e831dcc80f473d8f221b6c24695488e031e44aa685f08433086452346fb8eda1eba311c3e30f690efe9a0874e843308645f589d3139e06541df8623181e1d743ad8759162e2f1c5fd8601262a14c490f813b04ae4b442f7856d201246240ea46238432451c5f543bf84322fac1df8b170c463ec46074623ac2a08645f5819511fe2d9c31595772af245e459f8bab15b6300c185871d0eea099c37d862317b51bee10c8beb11fe2d9c3c58441282e149c29485eb0c022f1a1e1c775256d0efe10c8beb032a451c60783bf178e1804a33862b2c290efe10c8beb032a451c60788ff16ce0e947e98bdb0786563c1df8bab078a2a6ca6a8c110d723fa496d46b9a6423ee482443c384322fac47f8b67074a3f4c5ed8307032a17cc30292db1fae54ec6089577167d0efe10c8beb032a451c607854304460c840eb83bf0a7e554a1dfc21917d623fc5b383a51fa62f6c1838195230a17ac5c492db0c5617ec7eb8c108433302452386b9178e086460788451156224c3e983bf167e0d8458b876307862a6c37683c921a6) (ReplayFast.packedGroup 6 0x211c630808301460adc8048de719e9211e425884701a64f3c67a840319b6059c9498de7858a4fba425c0e12a1d211e190938119ea0ca49f7448f908e336c069908f1982123c620884b0806346a425c0e320de4f62423ccc1091e3104069908f02ce4f6c6f3906f109234c2247ccc1020e2b8c06987fd1096336c0b3812506424e0467a848f108e0a2498e8d62891f0bec324864b00c6123c9848d6329ba11949bc8d59101a115c3fa84d309de48e4630448f81f200e46ae93a11d36118c6b18171091e3562571c0472a3a4cc4684484b9096346c57194751bcf041c06987fd024a0c84194938119e92b8e0bd82fb01f200e4069882502c2328c7f390891a120a5c67a81c51a620afc123484b85f600e408380d30ffa0a6c425812502c24224651484b8c9a191c9188cf5065251d2423ccc1020e034c3fe8cdb02ce0494190938119ea0ca4698884710930ff468d48478066336c0b3841581ce415a17dc0d3104a047c01987490e9619343258d5b108e051468480471bce105468d8283282a336c0b382fb1a9a21241738c610096212c7dc803901da022c0178ae301993ee64259415028a342420a8d1b0506011c4238033188241bc7dc484b882a346c0a28d090066011c06988251bce0a0ca0a8cdb02ce356c42382fb1a9a21241738c610e661f6c44f81f901aa134c28b48499ab61ccc423884a85f70a0c02387db10920b9417d5415882a346c0a28d0907f235341728d1b1ab61ccc56c506f8c8e193415b82c1249e33d220ac0d3104a05146848de7211e105463094151882020ca178cdb01460adc804906f19e950be20a8c61282a310404180d3104a05146848de7008e211c847803302ce519467a828120ad50561fe864d0c8e48c467a81451a12034c41287fd1a620ca412382b7282a02346608107024a059ca8754158db61b2ca7d84c70376071c6608cdb2567041ca38441581a620940a28d091bce1ff402593cf19ea105466d8167256600e4045903302064fcc69893fb865204929f9c6db0d960b540e884c724914ace0a28d0901a620946f393cf19ea310495993ef87fa34c29e7c04b0536034c84786470c9a00f49c0825b24620c8415b8c4125264f640b08cc11f5a328a20ac0d3104a05146848cf5082a3104837d06f1a624ace1628246a0df31040698825028a34246f3908f035e07246608d5f23de522220ac1c520de10546984de79ab6191c32680eb01be03940748d1b18c2310466d81c5246241bc6988cf5082b0adc12340d381a60516148903e81a720240198d09008e034c65181612a224de43eb81451bce356a0a2cd0901a6328c0b095110066011c40493790fae051462080e301c210526f3c0eb01d21056a878d1a828b00e468480d319460584a888033008e20249bc87d7023e1d243a587450c9205146ae93a5082a356495983491a9a0fdc68d80e701ba336c630804b011606b49e741459a12034c65181612a2200cc023880926f21f5c08f874902fe05142b885bf259e15b20a2c10502c205141a48d4d07ee379c68d53799946192432588471d364c246b184651ab211642b88906a6130a7c93ec7810d5d3a6e3a587450c92357423193a5285d211e3238649108e356a069c0d31a9a3a6c1fb8d1a9bcf039c6f34e9b81a6353474d80d701c6039c06e8c4119b6318404581e901993a6e684828301a63534023803324fa3a6c3eb527d8c8e1924a6e94e29d37059c6f3c3f919b5211e23693cb1d363572069c0d31a121b743a583d1108e4dcc1728c611a36379c52b83d907ae0ff41cb87ad144608046b04de78da61ed2423cd09108e4c2468d82831bce356c17dc0eb0e660bea6f3cd092612346c36983d101a6191c32487b514ae1eb46b094e3105e1fc4325927d1bce3564630929f01ba002c9bc530987a21b4c98487b514ad4c261e88d09105e206436e874b0c92192c3d68d6108060ff466d839702ce54449f7931d24fa4c246b153ef876a356a984cd590ce609bc1ea8b6281a73424369952106b2353406993f2876b03a410a40d386b235341a2882f0e921d2c3a286470c92034c0b3816919b635749fd81eb282a356401183b51ac63a6e3c0944a876b4e2474d8c6081a70d646a68345105e00cc323864d27de5444a968d6329ba547c069822b19ea00f49c0829704b60cf41da8d312612318406e80d92a4d4c2602686490c963eb4660838316c619cc6ac84fb0b321172069d30904da3184339820101a613ec6ac552da7de0d646a68171009a0d14417829f2a5a33d4115930918c20804a2e80ccaa5b0a7c01e807eaa4f31049188d1aaa23018414195111a354fbe323864927de0a14a7153ef81ae0d646a68345008e20bc32386490fae53746b1944b27de1e0467a8d5d045611b49848d5b01e63182a90c34510124f94651551f808e0a143eb551d808e0114684835b1945544640c821d2a1f100c66d54e3a26e358aa6ed3a108ca45846ac547f8ce6358aa3ac1c51a6141be36d86cb20de4922a38c1670249519680482b70145513604186490c9651c426984df08ae3562a17c4151ab150860818cc1020e04246418ca300760134881541f832240ca9f9cd610f724f763d68a56a6e7192432682eb26e54de6324864d286e4dce13e8d08a5b7036c0738c5a96e700ec5b951f180764de2893c36b2661424e3468218a0f7326c0858c7ca0b3)) (q (ReplayFast.packedGroup 6 0x73c0e181cd198234c466d8c4102d63a6c9ed87e7129f22d4571493f81a6320c1f3810b02da07c4424891300761d246af8567203e491a1f3c1f11092244c36d87490d96328c1f389631abe159c49f87a7214a4e94263493f90920f9c6af80d3190607c448989630e92159c68d8cdb0ae206d40e5925b1981244e3a4804d00a2167a424c1f10ae20ddc32493970b2235649d38ca31226012c0278c611a122c9466d816301b62dcc6b184650ce60a1449f894f0f9e21244038cc10212050a5b9c91300e249f2592c913009e342403881f106ee164465183e71abe4e5c6ac80d319061b6c3a48649035617bc68d89c70b6a19cc3578d62922707c41bb859119460f9c6af80d3190600ec489813b026240cc1b18d5b19b606fc0e08b73188249ac69894f1164a47bc53e4d5b81a6320c01d8913026240cc09d81f106ee16446518571224e33046ad925b9882474e07093b49ab707c41bb85911946058c2b883e701a6320c489813b007604c48199127198204240a1880d0fea0d8c9cb8d5901163184991924d2706356a893c0d3190606d40d981911a6231049358b25140d244e0698c8303e20ddc2c88ca307ce357c4b18179248e04bc48993971ab2192489391d31cf9449e0f883770b22449c6514d1b8db61b2c68d524780761b2c819813d06c6544c85251d3a6620a34a3f8d089227244c36581f106ee164465183e7068a474c3d389631abe034c641817900761b6c85284c7099e03e41b685c4a3a7034c64181c1036a072c66d8cc118820384a07512787ce33d273ed2471809244e0f885b50c924af46b18357a74208620f8c1f101a6320c0bc835706d6170a0f8c0d3190607c40ab8ca307ce00ec6ae8913203e01446ac857f14790d5e0698c8303e2055c65183e700760d5c80f9061036a06cc2df8d31188204ec74d926b12810d5e1bb93971ab20d5c68486490b7e39f44e386732716358a73ec377272e35641ab8d0901a6320c09d8131051a358c33980d3190607c40ab8ca307ce00ec81983631abe1b2c32487a11a9b2f9c5c285f918090d5e0698c8303e2055c6518377009e258c1ab93309a3706fc0e084cf0f4e4292489c74901a6320c0f8815719460f9c2b38d5d1abe0ddc3658649146a28fc51e85f50afe28c44898d5887cf034c64181b707cd258e0698c8300761934325901f26ea0f9e0e18cc1224e336a1abc6d30c720d5c3da41f186ee034c641803b0db61d2436e86cb0c9207c4026816d021650740ac8203040240cc66083e71a9a027405881cd0396357c2f78d310f4e0e0c8528b630ace4e5c6ac835b0c92342433992bd1ac507c60698c8319462124660817703e121261bb80d3190600ec3a5810d183206440fe903318c2353402790f31a124dcc1a4896283e3496c1bb80d3190600ec36d86dd0e961b2c0c08849038606fc0e081ef03e2357c2678d31073a1e9c6a690a5070604c44c391029093060492d837701a6320c01d86db0e921b743a586cb0c9a192c66d8163224e357c42481cb1a620e743d38d1b1cfa356c26390a5042a04c42b38817272e426c6ac932318c241be02591d29cfb503c1a2816306ee034c64186491cfa356410a93b5103615fc6ae93b1278a4cc43c093cd21aa518c6b14d1b81a6320c01d864901d2039c06d8d5b1a36318473e804b040a13c46ac85e31a9a4a9c6b183831a1219cc5b1484999b6449c0c08c4103b24aa48378848a5534aa4620512782c6449a92dc0d31906171c0ca8cc120c204240e781c3039a34c466d8c4101c23a6c92d53b182f2170a9d0c6470c924ec2891c10b20653586085912299eb1b2c3d043779ac20ddc6af93a11982172436d87490bd2191c365864d279e0f1ca898cf4a79f1b6c3658377279e133c6b08d5f274233042e487490bd2034c64186470c9a429409d93ef19eb097c67a8be5161e091454853ef86ee1d242b380d3190604c409d8d5f274233049e78c410db61b2c6b085c90bd200ec36e82b724d6070466d80e124b626dc51f94212066031c9c253cf9ac20ddc6af93a11982172436d87490bd2034c64186cb039634c43d3879d17d94e860698c83274206cc62053a181a6320c60c8c611ac206ac66d944d26f3426c8f44fb982c608521bbc0d319060ddc6ae81b7039e070c0e68cc11a62336c620816b1f7130660258c1890971924325845886ef212c0698c830e9205e42b085bf178e4de40698c830ac2073462081790b7e15c40db8cc10b8a00ec07093b51946042c806910306ee41fa425c0d31906212c9bcc1c319b5212e6ad80d3190603a44258cc1278a33d40e781cd042e34c46208819058a4a4e84793d8a24f034c64181cf039a34c46208fb9a76e3a6e15b8b25858a0b0c67a90091a352b8e2d582e30b61212e06981b71905211e326864b00725842247c08501c6028a069c03315c6123c4238d1b01a6336c0b380e7217a205c40d88071096358c14f86af164a0dac1be912727da34249bc828320ad379e26984429097211c68d828b01a6336c073816715c600cc40587db29ba4de217dc28b28c5034e4238d1b091e0bec069908f023e1b6c3a486cb035e06b40d88d311882133c6af856d0f4e0b0c07180a30106318434785e92149211e24780d30ffa191c3268847188200e40469231037233d46988329035a336c0b3812502060414819804d1945211e42580d3211e) (q (ReplayFast.packedGroup 6 0x150c619803f176620043f480a901c62d525d9cc7700964a6464a8fad03a907c654481f129c24e4c079804b0e924c242b48bb1853e3fe2544d31d19be012c01f86db0d9619343258ce903e21cb48a2939b29c231dc7f984cd0a8603b4045802f02062a245aad5c519a12a262488cdf19d211bc32480eb0a32227c3ff81272532057c64a807f22c20a449d58c0084d31cb49c340cf81a600fc324826929c205f498480cf01fa2a242da8fb71fce19247ec84030096316c6388c6318b21cbc9f34a89819e318407e93092736451401f87492312148c54484ef09e2012c2d18fad07fe076a1f3c4ef2015033e984939b228a3fcc01f86db0d9613341f380f50da61b6c3a4874b0c9a192c8c48a890096022c0178b55019e06b408e91610b2213fa5aac7490e96079c0f0811c87cf1b2c9cd8ff30db6133407a94e1007e1b4c32485b507ce3edc281804b1fb12bce3de8b4084d3191c324913701a62bcc1344b0387f21ed2579c0fd0f06148c54484f10f06086436987b301a64e7448b4ac3888226ba544c35718e10f9e365939b1fe61b6c26680f502fa1924805803f1fce4aac6338c6318e2316439693e684d31d24323864b29c210d456192c48187034c061826901a60f9ca7049638f060d5a1f3c0d315122b0c3a486470c960f9c6ad856887f71b4c1fd87b489630a0c16182f985ce0be21f3c64909a6402c1f38963007e1b6c32386cb0c964e6c21a84cd035a12c2563cd7909b235b2258c7490e96134c36d85ef0962047436584cd0c8e1934325891b22ee07140179253044601c40be84d30e9618dc2da83f921e60dfa544c4d3150f03f4291489d87aa295a44dc161244916be26990a68a2b310c26f8c4a896307ac66042698c92134c8058cdd09b2137c66f8ce70c8e192c21a849118c230cca6187e70ffe53842a193930e9209a463b856903aa4a64a148c9484d322d46308c3301b200c4a708543272600fc323864d228a04ec670846304d232542bf8d9d02ca09fc2d7825d0ef23334357828919d109a609d8131026e20c461980d9006202f4323864d009a308c819910324d606449f6825f113a0d146668ce914ce40ec6688ccf050e0b9c13440c381a6191c32580c30962337421a84910a2a318492e8c328a2b191c325843509224d9c3248fb72016014405e86d30db61d2466f8505272e16646708c9508da14549a6937b194632ca28ac4910a861b6c3658c33099a530c2b287e729ae31da258c0d30c8e192c28a8c61086a1244258925d188512c632394e118c24e4c05e803f0e9219247db8a870356226c2588568950f01443a4874b0e8a440c098856922c2441a44dc5430e9206ac2b491610b6a226c04183571899226e1ab8c4d191e4abc65847ef831e507a28ac0bd01a61b4c36d87490c8e19243258437086a14548058ac3158e141228ac0d30a2a02f436d86d30a06191c32584350dba1d2c3268d5d158645dc6848c852b8206b40e2909519ee3f7c69a839d15e51456561889b017a1b4c36d86dd0e96191c3248d630a0635b45818ff3092206b405c81c5212a330c69a839d0fde14545d98b63074e2a223f7cbb1150e0e9c5aa451588de037c34587ef0a292c0e323864b1605358e36986db0e92191c324864b20164d9c2828435158f4e5c962489b817a1b4c36d87490c8e19243258d6520163edc9b38505086a150c9cb8599092232a45618c87269a4a6462288010fd2530a061c0d31136030c74d4ac3837e070c68440c3a63a030c36d843d0da602f4281864907f235440bd8ac301f62b1c9d68d0d05d62b12563c03f1fcd2b0e6a88d790c8e192469082e915862b143458ac68187030c323864b1ac610d2061cc61008600fc6268465080630e406e828b0186407c844816f0226077c1b38154a03f53842a18c61185e06ac616880b82c2566a061c0dd29c2150c630803f1862030c61792390fe61ffc405901e818730c404480dd01fa42240b78fe7052e30dc61a82e70456030c94f9127906a1fda409c5c90b0a204a80fd299021230b496f9145188d3a6e323864b19be318421a8c331ac7124492e4d5f86b64cc244ec46510621d242d28569278a33341448d9d192a042c54d94d1068a0d6c66c9389199d226e069889b113a33946aec6470c9610dc6adc60b0869227644d889d01a535661d3879e9a6314a42a8489d8db610f436980bd0a16140c323864b113a2c0e21a8d090c16538244ec6db0dba1d2c323864d035a071c84a81c5037e0e746a08c8b1fe645dc92886470c9a097c5798cfc91371b6c21e86d3017a142c281846101a61b743a586470c9a17cc44d889d1a1206b484a81c5037e0e7465e8c751fe645dca70925304be32d4579c32915e62c0c1d38a5a9a131b6c32386cb0c96133421a489d9966342406f8c330106127c44e80a49a1317cc36d86d3017a142c28186cb03721e9c5d681b919b71e7466b4cc18b2218da44dc6470c96226c24884349137118406f85131136426c9914ca381be192480584d31907144c3f7c7ef11353186323864b22e931066c18d690b0a32b25b9c3d714ad2c961f389639aea13646b5493fa6fe24fc2bb857b194924fe6b38585195521260b7920a908f0134089884683e333a40f88ce087cf137426f8d6486ef15fc9da41f18f061df410c40d381a6320c1bb81f10ae221246ae83e70b323564231893f036e) (ReplayFast.packedGroup 6 0x5142898c7b01e619cc62782e715ad144e23283e701a602f48a28c7d0516318461680c3273601240738ff30922084401f817f0a26313c025907f052e31e4160892f03aa058c7d68c728a27034c05e914502fe00fc7f38c7b0ce630b41f38c7d1fe6124432494c305ce1f9c4b4883100fe4a7c14b822b18f10f9e06980bd273645147f9803f0db61b2c28984cd01fe299c1f38c8f19460a147f68c7a9947030c28980d3017a45141f38c2d01c200c4365939b1fe61b6c2668a67191e03fc248803f2b8a3a44627804d00820144a618c73190a1f9c0b192ba87cf034c05e851301860f9c07080db2b8a30aa1f3c3e70186059c9d94a8986ae32c21f3c0d3017a144ca7086491a1e328c1f38c4312e33edc2da835687cf343c65189710186059c06980bd0d964e6c7f986db0a261334533849129c2150c01f87f9298602940408005001249d4a4383e7009a4584819811319850f9e3248a8907ce3142687c0d31fe6144c533849129c2150c061803f189a1fe4a618ccb18e2012c7d68ca5a90e32c2651c0490186059c36580d3017a4e6c7f986db0a26133407f849129c2150c01f846512e2202c93a8009014a343c61749718d96034c05e939b1fe61b6c28984cd01fe00fc14289711fda30da4b8c0d31fe6299c24880c323da0adc804918f21a91fe6070944124225222289c0d318c202f406185132b8a3a6a289c9710372034c63080bd228a3fcc24880c3194a321c63a8d63189e35c43fc909b1146205c10a80670a26328c26c8c849ae3034c05e91450c924c8c91c92351909358e06995c50179329606994e10a86030c01f8ca50096022c819810327d1329607b80d318c202f401f8ca51d21342e08393e8994b030c0b380d329c2150c02680511ae2521c0698ff30922030c6528c5108c2358a4b8c0f70c9a191c91880d318c202f48a280c3007e1b4c36d874b0686342cae28e911d36013402885031ae236746528c51192e327c26c832912e13676061816701a653842a1946a9ae3030c74d80d329c2150ca438ca89abf119482a4d55a92604aa685c0d3017a03dc01f8d0b1a1f01347484d0b81a602f48a28c730186058c06980bd228a318464380f71fe6124401f95c51d22014464284611b3902f60698d5d01793306323864d1a0648c486a4cab81e250b2633cd0b1abe4e9a5d9c10724e92e8e3f280a896ab0a7c9254963809a448a3eec46d0a2642042d540bda63a030c069803f0e92258c63094e10ad204dc5aa804d017a035c07380e100fe0a6c61c40bd81a600fc4b18c610e9253842b4813702622d543ee8345017a192c326804d005e020432384350922030c3248ba300ca05ac6358c47278a0d6c1f380a519f6343c91987e7045654fa5d1c0d3007e258c630874929c215a409b813116aa02f4325864d009a00bc0408647086a12448d18543174630643f78c7118d630ac0ab8471014a15c45d985aa9747192c069803f009a191c21a84910e9253842b48c610186192488180f307ce01fc655827f0c8e2e8c803903f20ae012466194bb18852e8e9e2903f1a16415a3eec64b0c9a013401793ed02aa056488180cb040253a205ec0d312c653843a485690262192c326803f16aa013401780810c8e10d424881372346150c63080c30422192405e91f1220649ac5d193ed04be055c2b8903b0fba32ac805851b06ce01fa3eed03f01b6010c3ee94c30fce1f8c3ed909b02d6460c1ad8d55286e343a3eed03f189a311c61a816b0fb92d56069896329c21d242b491a30c8e192c21a8c61007e1b743268b55017a319c12f8f8118464952633c0c301b6192406993a51f6e32ac63393a729c2150c630903f198231346238c2f188630d42bf87dd85121f72660c0d318c240fc06180db0c8e192c21a849129861f9c81d87da96ab19240698963274a3edca7087490ad204c409b91a30a86318406186470c9a330460c81b516aa49ac12f4cc18186034c63094e10a861d242b48649274a3edc6558d71007e191c6608b551f02440a660c0c301c200c432480d3274a3edc9d3803f009603cc03f827f198135c66158c47185e310c60c857f019e30c26b3c0e701c230e2660cc6720ad32ae9de8d6708e235b2633c16b02c632aa5aad03f274e31c46358c5718563144631847102d60a24070857f0fb9258e0618b551d36034c63390a71ae233044b18c711afe3404695804302d600d4143905699831b4c36583f70f061e8448bc2190f6a245a5aac0d301862d546604d0b8092011c6854cc18da61d2436587830f4208646da93a1122e1ecc3da8205219215a40988c1929a23302864cbc50f822f22633c07118cd429e36d87490c8e1934325825b04ba45dc8d18438a07f00d40188c34a07709fc81f90d4a03f42749fb4e9b81d24faa6cecc4f190a321c6b1c4d92191356e5e1868d1781342636986db2556033410284fe9983332c6bc8cb12a2a235e6bf88d71ad9319e01f87490c8e1b2c32594e1086a15a448d813120652d56025803f0e92191c36586490c96402c7db936709f610d42ce85691236448a544ccb108ca32920f8c08b0126076a067c1092771030e06180d30e92033c62a804b15124e4c63080f329c207c45aa93c50ad12ece3f488b696ab2d5401f86dd0d964e125aac6470c9a493a0f8ca8918c24e4c0f88b552b8a47025aad1450c8e192c21a849129c2)))) (q (q (ReplayFast.packedGroup 6 0x19cc00382d1186a194c1f986d30dba1d2c3238649187e0e7c5b18a4d04021ee45b98ae080a7038400a8c3101a6036c615918f186e4f245338c4d017a310c339804b01ae001c36986dd0e96191c32483e705a230d4329805313be228c8198c3f073e2d8c5268201029e1ee444e8b4480a7005407080d301b630ac8c78c37186a08ac00393c914ce31343298c2d020e02f462186730812014c03180370c8e192404080110f9a2934445881504024b8422381890c2a312a1f3c21103a5005606980e901ae001c20c86470c9a00e491880151d364fcc67c804b0116463c69c8d0d07ce207c662851912c6321c1949002903f1934323923119f2001c20c86db0d964dec6438247056e57ec05d451981d200546548519103d208e14e808b00721d24324864b019a342410284591fca05e42ce481f81d200540698e9b009600e404590330206463c686805f01ae19243258143028215c41a484591a1235421f3c0e9002a001c32680d30c8e48c467c8e9b231e34340258039011640cc081841927e6017c41188291002207c65483e707ee354240fcd390072258c9fd8c8687cf017c1a492ea802b1934069864926fa036c00a881f18d60f9c631800701a6299c638864d0c8e48c462b86530c92316433988470f063052423ca670efa31c240fc0db002a0f9c631800701a6299c638864d0c8e48c462b86530072035c324842918b219cc4f08e908853013c748413f80be018c09f43e781a6035c028884b05f613ac1f380d701b6034c00a800714ce31c432686472462315c329884b05f613ac21484190e92458440f81cd0ad5207e6358007103e15240e68c4e903f191c5e0442998de014400384190e92191c636862107ce211c8b08c5318d6159c2e4854517790f9e01c87491d22167200ac015017b13bc17d40158d96034c00a81b903761e9c003841900964dec3a4856d0db61a3c2f48847030200e404590330206463c533864d0c8e48c406d805f0c92168c40f84d3017a0f9c2148c73191a31e463d8c850ca619cc2c28be087cf0f9c656442980be018c00386470a96049c3fd88010e6e21ec4978bbd179a17e4214492f800e10648e592e122ad02f66588d01017a323c6a58d6d0b0a227e1949224903f034c0258039011640cc0c79062802b022c06b801501a10bee3248b3e802b00540258039011640cc08180d314ce1934323923101ae1b4c26984f109de0bec40f8cb111461ee49ee8d56903f193406986472462022c00a84d309e213bc06b881f231e001c36986dd0e96192465b8cb51926330c970822b114619cc44487b9073e32fc5b1883514ae0f5c94f481f8c9a034c323923114ce022c02580392066040c00a84d309e213bc17d874b0e921c048c780d7113e228c40f80cc914707fc066489f800e1d243a586470c92047464b8a73039a194c9dd8bf0903f193406986472462299c045804b007240cc081801509a613c427782fb0e961d2438082110da61b743dc820b073e295c0a7881f0f5a353a40fc04b0072022c819810301a6463c32686472462014c40f87ad1a0d207e00384090c9219cc9708b631106207c67983d707aa2ada40fc007006e191c324822b0ca61f240c28bf085f71d2c3a4870101a6463c0298007006e1b7432386491a2233fc6648caf1ad6361c11584090ca619cc9708a4d17e2220c0ff87c9073e06145b640158116012c01c903301ae034427884ef002904fe17d8142802b1d243a5813f023a040c06980d70a324ea449f829b0029146640391e88a27102422143e7827e017c031800709a613c42778c411ad2050c20482fb901a221c22140d381ce359c96d80e91a42035c069804b0072022c819810305f634a427880d085f7085c40b8807275215c42c2884b1a39034e0258039011640cc83d8c9b108e32e406994410ffa206410b40d39936211c3a58749273e1c040258039011640cc83d80070a86152c69384bd24920f1c30840c3a5c2221c40040bd999631c43478d86800f030c289816700660f9c0698ff3092253842a1800718c2359c28c80bd103e206440d827718720bec621481f8186034c0038c6107ce359c45140bd8a32034c05e94e10c9225c228cc0c301a602f40038c6107ce359c28981671fe61244a7085432612313485b8277a11e1ff47d880a4800f1b2c98e881f01a602f49cd8ff30db613346518277000e14640248461113d09de1f386490c9a09fc13b8d02913f030c289816701a653842a18bb31016332c4238cb0800f328c44f8461009202f40bf86cb07ce4c7440f80d327363fcc36d84cd0186144c0b3849129c2150c01f80b71fce33045d9880b000e32e44238c9a913f24bc98e881f06ae146628980d3017a53842a180c31ada45846524007806611bc3988519113e1ffc0034ca3925e4c741ab8d78925f4c7440f851307ce034c05e94e10a86030c32485b51f6e24bc6908d791aca0a2c2329406925f034c05e86cb27360f9c98e8ff30db6133401f8269139602dc7ec48a39e0a144a40fc3e7018603a40738d208a27034c05e94e10c8e19242898fb70b6a1aac06980bd29c219242898fb70b6a451410c93a1191d144e06980bd228a3fcc24880c307ce31f40738c850a26321c230892f0a32228c40f8216925f0f9c06980bd228a1ccc63e451381a602f48a285132612323a289c0d3017a45141f38c7d0c92) (ReplayFast.packedGroup 6 0x2f462a808901a61e7432386490c9a305c9be93aa81a7005402f884b05f613ac2b8927319cd02f632686472462001c20c81bf14ce42cc3a581b30dba072c1ce8cd70d9607343d38649231e05d405e93ab025e2d8c58e83a5182d02860078053036600540df81cb0e921b6c0e685ef19a2037462a817502624f1436587a719ca1b7416d8ccd16e24c32029c00f0072005402f8063000e10643a48053035a06e40dd8c7719ca15b4082854b024e1fec39b80a119a203740758c5519be012c05e868f0fde33746739259081216146f340a1802a335c63b800f000e10643a586470c9a48c4666834303d9014e029800f0072005402f80d7000e10643a4874b0c8e193408e8175014231dc62a810501ba33449188a67085233348598ccf01a6074466b8329024a49a4a0540d381ae003c01c801518ee001c20c87490c8e33942b6854b13523a42050c7490e960474029800f0072017c06b800708321b6c323864d02fa071c0e290950ada17bc05080dd0b7e15c4069923114ce10a47ef828f1916350444f8cfc851f001c20c87490ada192473e90a509220d8c819805127e2014400381050a964bcc4b98d35065233da069c0071972349c63e81090a9649e2050c749038e001c20c856d02fa05d46278c6d0a9616fc2b8940280a7003c01c800708321b6c3a486dd0e96191c326864b0ad6014c91880d3051e047414a81c7038a42547ef85ef073a02846358c4f18da317c62b8549065225cc57a8b05161600bc1d385f9015e02c453d40a18e96003c02980d3051e0a540e28749038e193432392311fbe425400384190ad6037c1688a67014235fc6448cfb1a7a35ec329832927450b463a486db0bde001c20c86cb098e42946b940a18c9a003c32392310e92001c20c856b274a212c53380a1191631e49e08c8f0a8a2ee2050c0070832191c2a480a11ada34d467b91cb27a1028608280a0852b005402f800719c231dc62a8549020a037c0938cdf0ff64e94425880725be3372147c64d0c8e48c43a48007083215ac00a874b035a06e46708c77199a335c1a1854903db0ca45848a672165034e007803901ae1d243a5804b02ea04743f7913c80a700540298cd119c231dc06e80eb020a315466f80bd19ba02862bf80a080a7003c3a4874b035a04740ba805303da31ac2bf80d283db15c406e8d25109615fc68e40d398b6318c06993d280a7018c02980dd189e04140508c6a82eb00e4326864b20dd028603180070a922492029c0070832349463e8c1b020a2492007c01500be001c20c87490dba1b2c02980e303da0a3c9d2884b001e34746688c9b1a4a15fcaf181750386072463e8c1b05be041497980a1151505d600384190db61b2c26781751a4d003e14781ed274a212c02980d9002a035c00384190c8e1924533800f068a33ac2018c9518aa33846748ccf275633741a4857f19b22f8460e942d05a24f140e9400fa31e003a030c8bb15c5003e1478a6703da4e94425801500be018c0308007052a100c6708ccf27563374204857f088e52ac444800f28250a5600a840319290a3e02980e301ca005414741ed80a6038c072801503da0a3e66f84031a4107b606b8523000e0a3c02980e301b2316c05e8d1d0812326c0f6817d00c61d2426984f10b4634a42df85850a86110ca12888309421ff469392990ac231f2147c40303db014c07180d9002a035c00384190c8e192462a8cd1009602f4533918f27563a4401e90b313bd05d6250854516ed034e9d2884a80a7014c6218051185e0054619805f000e106436d87490c92192c069803b038606ac62485ef1862346c2b38131272e40cc6258459010217248b640d380a6310c42580070832014c62180d318964e5c8c68c2d185e15c4082805f24f1034e6168053188630bc00a8c3300be001c3a486470c9a184c42585710b3a05f406985430a96171462481c9187a0dd4935922504be0ca461a40d3a80230b2029cc2f0e9210f40298c2d020a034c30985a302ea161451e41758b0a184c0038409087a005461986d30e921d2c09f8515185607b40f087b90e0216bc52b40d381a6312c00a8c3302ea30ac0f780d727c505d600a8c3301ba100c61c4053985e005461980d7000e106436d86cb02ea014c2b885850afe312c623828f1856037c62285bf0ac2133c292428f8ae2005461980d70db61d2460c839f03de31140e180eb0bde30e41fd863880a7014c069cc4501d630e400a84031865014e00a8c330076001c2048c2f00be018c0298c2b01ba30e45338c4d035630c40848143101a203c44388bb088e19cc61b804f051e440ca578ae3188d014e00a8c33000e10246178c191862042409f84d30386001c20c86db0d96133ca2a401580c6035c00380e101b6034c00a93c91856299c8c78c4d186e02f462184090ce6014c6178295186204241cf84470a0e4ea21cfc0bd1886161462584f10a450a5600380bd1886102460c868f185a312c2c2822ba952241a029c0e1002a034c9e48a67189a036c615918f186e02f462186730456012c7d680528457001c3238649007a0e7c4ef4053802a038406980db1856463c61b93c914ce313405e8c430ce6012c00386dd0e96191c3248c3100a600ec0b6822b187a0e745b18383187e07fc83f8295149a0e7e3298c348457005407080d301b630ac8c78c372792299c62680bd1886)) (q (ReplayFast.packedGroup 6 0x57e2570c75d2b6d14e68a285388b3b143c2ce43e7854e0f9a55bc3a31fad09a6285826895171bdc6ac44138dae104a53dc71b2c1d299e3af932c949b1bc4ade4a3b8de2405a1e1c3d307850f6e1d183da940b1bc4a60412582c20492289c45f0a25280606d93f68d83189c36049ed81b257224c4c52f1311214e0f09354833b1bf40ce476d8eda214a4f2c7892035278e38590f093bf1dd483449d58ec2436a1edc76107b527263c4953c938b1d5c99449bf8eae47ea4dcc7892a45026e36d809a936300dc8a649ad80260a7484649a9a13a4b92092c1050249267e3de89d6932b1efc10c498f8a5e16d42b44985930a27724c4c051009a16d42cf4985a22e275c3de89ca92ff282c5008441140925e64709333201d25d62c891ae92cb4264571459582e21654943950692bf0b0c2474249802651f2005c2c125e2002c12447438a561dc438683d528a21d0c99a893120d61ebc2e9838c8d534da49b39491081a164c35486fd2082531a4acc0db1a15254606d901e88871fd444380c1001a110a4a4c40908be1092481c291229d239614b8341269e48ea451c03101b21f3a3eac5632476526c2d6841127e914e62b181790b8a16fc3c0810f27ea48ec29c85ac8fa3101c21947558a5e434238ec8e509c1186e30d8a3a8b3b11d438784e0858f1bb415182f5058d153e783932b1ecd1136009874d178e1134017452183ea460a28ac3130685138e0b281428947143c5a9445785b20b7c118825c875f004c748432b802603fc74842d1838206d4103407780260134862407581be136406240738b264dac015845880a71d6c2fb901128ad00fe15387d521b900ee00994ad080900e636486d905c1004e00989df13c22722009c375002500667028f4105d63c72009c0190026265200cc03913520b4400c403992ca004c4ca807305a2148c4ba803b060a26a41ef83d11392153c01c803f09a217cc4ea89750dd2261400bc75d002d00f61d291f7137e21843978bd2807726a41f18978803301cc01c803f0b3a1ed200bc3a50ea9004e00982d1133d004e4b2807512b200ec039807700ea0c0416884910a4226a400980d1003200fc151917908ae014c195803d002e138c7a884df1e9500f601c803d1b1e37d41608e0086571be423a89750a9e143c24d89ed13ca1e143ae83a92b1a1e7a01dca670c2601cc03b807506021c7423a82d10922148401e803f075e005c4ac82a309c6348c7808d1f224224a47a282c5007a01cc16884910a423c044ba803b1c720cac68f8d230a9e00fc25184a10a2a3ecc481879f13da278c39a86890cd1138e4d4803d05d20bd4160895107ca3c3a00bc039002e36f417482e717d50ebe039807700ea0c0438e847505a21244290801301a225d42a7803b007200f401f8e151b1e37d46f18a4d1c02138c25182c106520cac44a91e112bd01d638e847500e60b442488521002603444ba854f007600e401e803f14ce01d46348e151b1e37d46f18c65149a128c194832b1c12228c30984e3112a1f447d9879f05520ebc4c748a393520fb61f887b680eb299c03982d1092214841f68949135253e400c82d108aa26a403a807300ee26b41f288a320e2420c4e286ad08821a2c7cd43ed94ce01cc16884910a4226a44ba854f13da25443ae83ed0c2618c431589b1137247341d2955b13110fb64a889a905a2005c00c807707da45e413a897f08ae27941338f2d09be3cc2533c50f1391293601c803f1c2a12846c749d985ea4822168c2d113b2575c4a449e18f8208624efc9d50a9f153c4ba89a907921e8c36487b30f6a00ec01e8fc313bd153e190854e93bf0f941fc90e28a9f01cc1e480770f461c0c18089651392153c4ac49bf855223fa4d4c2d113b125ce133874080a7014c70a8e1709aa384a46fc72d2aa11b1e379851485a327244b282d111be1b1c3df88f386ea086246fc07300ee20fe1e383008d8f153c4ac83cf2a01153eaaa8073007200f401f82f5137e25d41228daf1dfe434c2928995093a3c0224cc49f1e89125e2d2854e892b0ea437a863f048a12647da8495238624a441e849711e5125624a84a1256e1b1a24cc3a90dea235446f88d111ea20fc49382cb0932470a24bc497059525c61eb91f6927f0c1441c492f89be497245dc41f0bf62272451c03d007e465a44fc3d5074e2c8a44ed1c3218e3ed2168c2d113a9202e022880a90f71dc47e848478c2e47322d7c5af099d20e631f909e90470b0c781481f8dea44c23dcc1bd1f79180e2a090de8b5f11f4291459d8a464bda28cc6f715e1145631f88f5107243da214c75f22290fee378824529810f9e8fe83a30c050e7e20f8fb485a31ef44e44295809e01343a6835e851f1024035914d1116150c946844283db03cc97640d381e20c0205ed00d0aae1d3a050c6f1265d014e0298f9309b23e42029c4df09ba3e3a007c015000e10643a4874b0c8e19340078053192a071c0df81ad038a32b4639856d023a327c2a5817518a203740508c9b196248c464b8fdf0ca64f42050c05301ba299c64d4053801e005406b800708321b6c36e874b0c8e1b2c3268053037e06cc0e681cb196633943d38cd7073a028491880bd19be131c06f849b18aa336c5a78b95070642cc4118cd8817b00540078053037e193432380a1246206cc65981cb19ae1b2c0e687a719ca001c20c8a672166) (q (ReplayFast.packedGroup 6 0x2a2e68387a30d921ecc7ed8375078e0fec36887830d12560c545877f1a1a29bc30c8ba516ea2d4a686ca9117ca50645ad4d078f461b243d995811fb60dd41e3837b04c21e940db8d069a1339447af8f111a123e12683c7a90a3a0dd41fd8d07143d342619495909a0f0ecc41c8a330a1e291267dcad90a1e2b02542c50f1509236e8f588db1f6933e61628a198ca62a5250acb650947128c5a64a1394261ccc3978ec094273acc3968eb4942314149ad8524941f1cbc7a849f9949628941ea8a2a87f70dac1e387a91fb61e8c368904b228e0f441ba8cf909121dfc1cd8181141e28941ec89f91422285450c83fb1425283e50d83d9141d33e63d186c907a21ed46754cf3806e00d40188db099d733ac5b58d53168533ae90e83d707aa2ad2670c37b04c133763458b74876733746708cea864b0ecc1924ceb969a0ecc3d186d10efe28c2670c30707464c847e58fa9221e2e0a66ec3c714f9336e85590a89527157c21d4a6f8c322a12529ca9314a60f0c5374cd981a20822667c07d0b7d3326329846b0d41331623b935c99874aac1034cb989161234017473d89161cf22cdd00b0b3530fe3a785670832001a1dbc3b723452a2e5ff868909120f1c5b58a9f13ab0c1c1d189d4891347cca7384891e75068618e81a1073119e638b8678891312248f98375163512261d98fdb091120e67b88e6106523c5a244d14723e62fbca7391f3179612241d987a30dca1ea41e391f3153e1e2431f8245171a11dc9098c0d15be2354151871111e91dfe1ee912a8e27107c8899212891347cc5ff4325a1b24cea0a8c4890c022fbc0a888390efe1c4c19284890a5e149c30585f313ba2e345b586f508ee0d8458d875d074a0c1c8e689190f3e184c85583d11242292c1b488bd0446176c0c0820d019223ce1b3807e82a320e43bf84890c1617cc5c68b4316d61bd40a888479636156e1938ade82a312243bf8b6b16860c2c3058b8d0c022fbc23b89dd0e260c943068bf50ab214bc29a855b0e9a149c2f98375078208641a1875106e605645258223108e184c8558151153e0e9c545891912420f4445e9537041505461278be1015e0abc0a84847a15a473446083a7121a2a7c31f919917fd20e6244860d18251dfe244874d2abe292a389c4890a5e2f7a192c4890a5e0c945ef432787a6005a192c76904321ddc244836b16850c8e1928323064e3932192ce31064a3c2a244c7130a5e1ef45ec86010e261ef45f487130c161ef45c386170e26180429385530c1a2fd4479877f04321d343de8783162a1d743b786890dea211c85683a107520e9446188c10fa6433c49b883917f21a8c5b28a9918020ab41cb83d1091120e68a1883891e71dfc47947138efe18043068bf50aa614bc3a685270c161c4a1dbc3b7187d208618388388e2717cc10c8bdd17da2e2c65f847719721f4c3c18cc3153a1be43898c050d46302c5fe870d1041330e49b876f18161c343d783d106d6461c5a083d516d11dfe306877e904318fc41047138c821c4c410c82105462b7265fc61717d932e65f6908b171510de2da82188823104421b4111a8f217bc088813c996f0a6c14b82d8996b12e42194cb38062038c82a4caf82ca16c486084e291ef190422088f6995304240c44ca58c8e1d3a651c979240e40ba64dc03302ce039c3e74c6582f2158c2df4c2b821215ec0a140c589ba031237dc0d9213a27b2284c3d7244112a66e782c51e21122638986fa84e718fc1948325299219620a8c19121f1053698584fe812f1c84a9c904308a648041398293095205443a38c2b091245fc28480f300fe025c292814d2c1505469009043052609cc22987212a7231942cd906702a205cc2428c850a1112a60a984a91856168a64bc7892b0d0eb61ef83ac984700c401b85f508ee1bac8ad8c22992b03dc1804c93821e523a644c7850a564504873474187b21d021f4c3e91f69308e295953094030cc487482ca912f0ba45004829848e0ca44148801024913863b984410e2a185423c852d112e1382009c01318451fbe00987ee92c7004c4b14c85802641fa63bc01329d52cae0098b2a98d7004cb15473d80261cf210fc013043d291e0098a46877f004c1df4c69802645a2632c013244d318e00995b884af004c12b4c61802655a21dcc01307711ade00986b698bf004c9a044518026114262dc01329593166009943c98af004c8444c55802641d2629c01320f9311e00990ba9887004c8b24c4180264dd22f1c0130bc5068e00981a2987f004c8c04c3780264c5a491c013124530ae009910486df004c1b74c1d8026440260dc013220d3056009910297e3004c81e436d80260db249ec01312791216009848497d7004c81b4be1802641125e9c01320652f360098fe6977b004c7f2402f802600ba03fc01300fd2ee60098fd889332ee424c8f4f093a3d1a24cc4a109312ee66df8dbd093636e23a0c2670e812e5679c8f3709b237ea147c45f051d2dde3a49327000d2dce3ac8ffa8e831d0481a904882bb1d243a3815c96db0b4c1b09362968b004c8364b3f897250c412a843a8fbb05942bf84d90fb92c8e23690ca8baf1e242eb400b850e002a13bc0e104ed227e37b889e892b1e1424a4017860e005a58ec0e11f712c2e17190c8908b0e9442246bf8ede1afa15dc6bb05752c1617195fe92031dbc4804af18f12) (ReplayFast.packedGroup 6 0x2d7e3978dea87872e9c5a98ac107862cba57cd4792bbd2bd6aee80a295df1fcca394aeb885600ba562c0db1c112a4e20b802e952314b489995ac951f03dc42e4a8b97d63fba537c17b01fa0922536c3c514f929ae0258c8494b305fc77794ca94ab10244378879257e1112528c46128d10b3e1678a1184620962501c10908da033c1718cae93731b6c3698502829f008c0a780cc925b136499192ff0889240601993c691f305ac84b47f989221fe2463c65f252a1d3c2978410918303cc025817f04911ea6074849f0eff2c7440b8819100e423c93893a88edb11548af85330ad51d560be85be8ea701f483246758cea4d1215dc025057509e611b82788e87287c5158a0716ea290239dcf871e1e194c7bd473994a20f4c53645d98bb229d2254c4a915211b96567861715a5176653883d314a9175e23685b28a9f03c403f445388a6365c0718e3888a703940758d9287f72a2c52540d38792034a1cfc419086a001ca95432584720ad415dc023063d0536027829300fd034e8a3814d1fb62f94192814d05762b14069837507f61e8c3688fdb0f520f1c825839f16b60e6c97a825f08762fa41228ad317760bd420f8752873f09141d182a726422dd443090cf107a484c87b872f177d0c960a683c715210af629488f91a61053606987a30da20f1c0a6839b07ba281c15e863f0f4605342448ac507f61b943d285f3064a328c1cf904b15910e7e23b871b0546325c46189350e761752192c2bd057609143b087a30da2034c0a6839b07ba4bd419291f30912285cad29581144a291432b950914850af60a680d30f461b441cd83dd1fb629020a6cfdb057a2d842eb83fb05764c8443187d3057a053456287a30d923f6c8258bff0f6a1ecc1f2861311c228da15ec5d705760feca0c82bd29ce2d5a15ec5d7057609140a68ac50f461b24af486130f662daa0a6c5d7158a11dc3c482bb06ea1e8c37287a50be63f6c3d483c7029a539c1cf863f0ec209145b2870d16ae14ac20f92130e2628ec46a85a511ea45cc15e843b0a9d0e7e2eb814d1fb62d820a6d4e707f60aec99088630fa621841538307158a1e8c37286cf0d921e942f98fdb0f52433c23b87890bb21d8c29588e120be1db430b839f0c262f545d28bf708a605322eccbc1178a1c342be45d786d60aec56285d90e721d0c18383c729ce3f6c54a863f0eaa1dc42eb88e11519175e46085d715191d566518a6a8e871d0c1e3836b14e11d0e30b861305760c1c1e38fdb152a1d8431f87a30dca29bc54c8a8f0e861d542da8a108e871e245468e830e851ce61e38a748bb30f1c54f83c71fb62a5456287a30d921ed43d983e50c26328c1e394e714050aee1ba83c714c20dd458780d306ea1e8c36882bb07360f7450f42bb86ea0aec58a43b38f66184c65142bba9ce2b141ba8fdb05762c441ba8b070c7e0a9c3c483750f461b94364875f1372230c470861306d61ecc5768b1b06161d0a15dc37515ed034e1d980d303020dd41fd87a30dca1e942f98fdb0f520f1c39c8a6115fe2c5458882bb0912176458d42bb8c7e1c344808b0d0b6a2c1ca66841f140a279446188910575176606983750f461b2c364878d29ce176239cc73907671e940698fdb0f522a4c2d2818106ea0fec1e3904b19c20ecc3bf8a91256a24b23bfc3fb0f521e941d9904b0f461b442f98fdb078e231c5468bc1146a1dfca0c8b56918f1d8ca66852b1182231c453906b0a9a107c54a8a4126421dfc5b0492d97762f945f4841f048a3c4c786872f0ea70fdc77f46038466097a2ecc7b507c61ecc301811b07ca18dc0d491711ddd034ea7385d91776034c30985d90ea61ce2301c7b507ca42c408d81a9004e0094301483983fa18e23a9c3fb0f520ecc1b58fdb078e2a4459b8be517d2343420f84891f6a1c343b888d5125a1eba39cc375161d1766069861306d606041ba83c70ea629843d285f314b211dc2ec88c1078e3f6c54a863f0e7229c454683050ee2175a39cca59078e3f6c54a87a30d921ce43da83e51946280a3a9c0d30c260dac0c091730f4a17cc56284770bb2230c867837507f63f6c3a9883923fa25e4583483996722f0441c8bf88ea71e942f98ac508ee1764463906b1186433c1ba83fb1fb612243a991fd26422d823a9caeb0ea62bd46518af895d72bbc4bc8aea958b0dd41fd87a907662bfa3a9c2a70ea529661ba83fb0f520f1c1d98a588e171c44387870b1589034e1e38fdb01a62a5431f87a30d921ecc1ba836b03021ea4825873915221e1c53e8a8d14c229c43b194cd0a561dc4a794739878e2a7a2d0c70d225112a630b8a8e864707e40f0840481a70fec7ed8375078e0dec13087a5037612a419187a30d921ecc0c0904b0362034c20285210b421ce45af8bf3961e185c5864b5f95160f749b78d0d2832185c5ea473986ea0fec7ed87a909122f2c58f8b1b07662d7c5b58c0d0e722b7a5afcbf328322d7a58fc75f0ec62c7a2d0c5a114231e0c229913681a71e8c364837b0d9e1ea41e383f701a62842545d5a5147d12a641183f709523d7a411c82326b120e638687712251208e41182bf058a3702411c8231b650c8e3d4851d1fb60dd41e3837b04c21e940db818107f617cc6838a8b1a120fdc1ee8d0f076620e41918d0d142a33ec23b85d920e63f72687c51d2b2229847b88f17057e3d42684c51d1a11)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fa0aec30d04460574077813b078207c406643138a1e0f0a0aec30d045204ec4aa83c103b6057420180b30806089c09d83c11acd0576186822302760f041b08955045202442a1876d0ffe468c297815d1aae0c4c93087ec8fff04ec1e081db04460d8411480910a8650346ab926108a61fb662387ff1e9e3ce43ce8a488edb089c42e4313983a150c71d8e391c7a3784189846d093e53143b687ed09a6529260ec0d901ca38023ffcc1d0fce1ffc94c8d5d8e5a3a2a6abc091178d354e3fd880121361fa4a39850f2985311e700872d1c09307639694c51ea92f1e6e1872d1b792bd61dc8c1092ab0c3411280f506e249841ba822300fe27844aa49f793ee03840748dbc93ef369c0728ed48cb7196c6f680d91b4d27ce4f989f701ca037c6c449f79b5203646f749f381c203a406d8d8e8bfb17242fe49cd9bde1cb46f9430d82760c341e081dc930b3d4c6ab8f4a92bf38ac3968e2e8647012c076807e861b04ec1e081d7061a2a3c19193de861b0c341e0822902760dd41b9895f01220c842a18a8f1047256c411495fa636354a4add1a7234a3802497ced91a4a3902434c6912b41208e2298d250fbb3b543968ed888a739043968e38861b0dc418643139c7a38e46c9849f08a50c3611483730782468c3a6813b0ade07740eb834306260234186465d9c7e378426f8e3688a738ec71c84531c3e37843ee8e368cb7038406d8d8a8b3738fc6c98de1125e38da2aeced91c8238144ac8eb4862704ec00f806d24a643d460e430d8a6601fc5f080b704a610d2114c3750451095e3ac95a2845308a4abd83cb12be4ad495e825718060c32114c3c106e6257c98d8228861b0c344f887bf13ed08a61e0895f257a4ad41b9829f027615b49458229044e0c4a114c13b068615b42188c5b045102461ba809082f703e42ae409182f614bca4f8090861b471c3e089f2812305ec298852f061a054404883b984460fe4ad8409182f60c342cd80910d5615648cc926104321f04199cadd05ea2a72048c17b0b360f040a8871f0e9a04ec1a189cd01221974af540918e921d1c0489598861b166c1e0895e82f70c342cd817b053e089c930886918210c4e14f813b0ada492c4348984861b166c14f82ef0276196c95a92bd02fe36cc1898333061a0c4419a82751f7608a42af85c30cd65424364851d22a20ee45de80ab0202024c0e942299f7604ec2b681dd085e08a232dc59b24c20bbc09d9315258a46e48d18d5d061a0c3c1999263085e0a7c358928b027610141b9822905b2074c04c83ef032207f4623865b178e1c8466d882312b508a6114806d15e908a6925945d2a7208a405d4db38b3649846ae45af8b5e14926d8c6cd0dbe1332228c29f1fc21ac2227c3110626311c20b844f08a218da6aec29f0d623f8460849cd980627345f0465baa72311c206842f22aa1a1a04cc78f053e04ec6ae928b0d62498c1a18c030e3e196c2178099188d33ee67d8abc9a5303746f74af58156311a4afc13b234615bc3a6928b068521a63588c0300fd219e25c943a8b370bbc09d854315ea219c50988690e5e0c846918d1d01c6041c09488010fd24f644af82c10b360cf43998f7290d31cbc69481c5038e2bd443382ef142604ec19085431a3a041c09487fb1006426c43587331f423dcc3ce83ab01ea05ec15f8f19052e2f34a138f3300964dc470d48679a522bd409d81b1035e06b439783210a86348c68e873301c63dcc7d0879d05860eac43388690ffe1fa494881289a532bd409d85430e5e3f8c1908d291a39220613c88810685365e76094951cc535666cb8e231ca600c4022816308d6415a4e1ce631ab237622cdc7331e3114860b88d550a42044c297948502aa46e40fb8e950b3519ce72e8e571c6605ac02486731386415a6b5c1711ad536760fd95da9ad70d6c0ac412b825604940b48ea681530b040544d63808637a250cc2c11431282e3458a0a9abf03740718d8895eb0f046af860b24f6357c305851d09a604ec19085431ac6074c29280f31b3a35ac6948af49ad736c439780e71ad637949bc80c095eb1cbc73d8ee31be636b406e8af49b631cbc7174daf9c4a399472d857f0c593676177852108092bd6161808315e935c623884651cb135ae6f280831b31358e9678d5f85de04ec6af80fd1ac6076c0598d678a4a148c87a8d6581fa05ec111837506e24624a30945d00fe579c0d4801f1f86413c12d40b38276358c0ed80fd02f64c548d1856f0e9a14d4297852506862f3429190f5096e0a5ca22945d00fe012c00f825b209e0b7c0d481e50165358e07e817b0276358c292938d21ea02e42b6874d0686494c14b801f294d358e09d91a30ade1d3429984b9068610d414b91c90abb51742ae4d5f8276077407c8d5f02fe354c292874d21ea02e41a19253052e007c03f4d5f827607740eb808d234615bc3a68533097215748f284349ab3059c8008f1e9aaf01246af4d55822605626a9c13b03ba4e342b64d4f85d22a8a698c0f90a4934a60738d2582ce3552691c7331bb1347e10c87c1168130464ca8c109a3b1ccc7314bf397e62c6a68dc5c30b8a15c42a194029a2312442a194909a1f1b2c36d84ca9a1b0cec3a74d0985a653ea683c6e30bce53f2670d2c31291328e2bf92df0a0e112209fc409027d32168db802e97cb36d45e24b758d2a2dd25dfc72f1ce1) (ReplayFast.packedGroup 6 0x1cc2353c6a700fd355e2d38207013a34869818c5f02b109a69c382690e5e34823eecfe30fb91cc63988d589aa714c4af242cf8dfa19948ed82cf29ed261671c8033130934ae04680ba9a53067cab84d25898e07346874bb387c62eca263c6cb0db6131a68bc6cb0db6133a676cbeb15d62a8a642d36103423212643c6630cca459c95846738e961d24339434f82160d3a623c06f0b7d093e127802e987328c42878a32945301145144c1d82e635525d9d5672a1611540168274974b05fc1bf4ba38d1629025c7c29d0a9d2e0e5d18ffc95eb4e5c4dc4ab388fa50d2170c6cb0dba0b82557cba50a1e2e0a531c6cb0dba0b7a52fc6cf23611a5636495aa85af1a543488b8e859b0b3416b44cd8e0a133252ec2a7277d08c6118825e94b729745318a5f09c2296a556d46128ba06a2555cab3155e2aac2708aac8d67113ca2f8ca4892b1acc59c8b41092a2cb2562d36d25de094412a92b128c20c7a506c5570262270a1cfc555073d27fe4ff83a514192a8e0178be1082d2a4e23584651f1d29a6a378f5685ab075416a81d693ef182c26784c7016e148a4e6c167176519fe0198037006236521b9d49d252e0dca27bc9f713990c6e3c780d713e60c6caf2867e8637035c00789f30e9e046c02581fb0126497c6ce831b09ee2a4a514c0491ac51ace5428a6889cf1acc273807d21c9289e2ab835294471064003945322c5286e7638edd19f23ba24fec11b025127de07389f6939b27dc07580e31b51270ea858fe112bf08dc1ae831e92b742cc8e08a9492b3001c16c8c391a2e34ac67c8cec92ab20643fe881b00664a64a318ea09103191c0ee92d50c8e07740e9860102360aea1f3ca1b1452288c4fe8a270d160f9a401ca31100628fa435d3df0c664aaa401c5f91491200629a85312b391fb636896048edb0224a994673823a2f4a2b5c64b2a5515663a985c28a43039c4ad451581d22b12192c32529ed13fe27f895a828f058c0a3821289ff03ac69444ab816a01fa242c0831ffa2a8c40c82f52729117622e8f4908be3d3222ec46b08ca3d0a228c0d70a4a27da227c60304be0dce326874e86230afc54a42bb857606a20fcc0350ca611ac9c74151a3f21034911412b86e201fa059c0f30a49026604c8223016618341ba892e813302cc3068375182202641e08375080a02cc30680c387ca24ba04cc0b30c160a6c1b9854f25a604ec1e083610806030c1fb837306ea0a6c04880b30c16180430683210a8602642b592430a6614bc0a887b702b256c48388633040e11740dd89f30d6204aa04cc3750166183404c8c108187442c18896028133100c0fc89f3078204ec0e980b30ab20fdc1b9837506c20a6c048860b0c02183419085430a4202648388881018653e41078fb702572784095844f138634946b88673050a38ca095c9f30e5a04ac6928daf0a1e2e2a095c72d03e2257c4e68d530255113e7768af48757278456e40c3a0e21e3c20c80070f6a046c391900b018507e6059855907ee100c1b9837502760f041b0829b0122180430681bb01ee2a3c5de82d30a2a3044061820729f20562061d1532b6102ae14482851df50246059860b0c1a02448ce851d06ea170c8588c10812302ac025837106e607e4048895501860eac09d8e390642150c4fb8450875704ec4aa8091018638e41e08f39015602cc3058321038e06ec9248ed51d660adc9598375100621ac4f083aa818702ac025837106e6030c0fcc22700fd030e1ba80c3015625541e080b30abe154c300860d0276074c04981f9256a113c95e41f9818604ec4aa80910642150c3f64129812607e40d440c38156255409d83c106c202cc2af860b0c1a02442a181c7249203b48cc837106ea0dcc95a8bbd18220dc48cc804b0642559c440942b27be4aac26986330e4613fc24281030956030c4348e40818734940948ed11d963b640618ed2895703a44348ed88157255409d80b30c1a02441908543015638e41ba84ab0eda088c497476d9b7a307471c854308a112ae0e3895b08a3349476a40ab92aa0f04059855f0aa61804306837106ea0dcc25592b5257a1abc4ac953900fe089c08080ab089f1014608837106ea1abc4ac95390f1e0f942289179089e516ca9244ab92aa02cc2af809102760c842a184ab178e1fb422981b11426041c042812910021fa4a46876c8957255405980910276150c0e381bb09552bd64af8ef51cee3b3c142880a92ab0fdc1ba80b30c1a30441b989550b85256636486d528b619aa4aad575125f2784524486990d20862188c3110685217623384249047323c3968c868a9f012c2a747ed93ee1cb4497476d8e5a3d22255ca130fba0f2e2298959188d0d26a2e80ba8453013c03f41f19b521cb46d6415d869249da059c0910276150c114815d2af60f2c8e484ab23461db43a6852f03ba076c1a188490446093c20181f10166114c3f68bc6895704ec0ae83cb045247242558823044e149429180b903b6100c6b24823895604ec0ae83cb03ba1ffe05c80b50a4912ae09d815d06e208a48e4957b09560894113840325c60c34297853106ea2bd2255c15d02760f2c0ee8371095605fc19144ab827605741e582292392077405a8371095602441908543104507c602581f117c112ae1e5813b01720b4c255476d817204ec8d1856f0a6610d2255c3430e9a05fc186c56d0956)) (q (ReplayFast.packedGroup 6 0x2340fe863320e218ac0d794290c260dac1bd827b032606e45ae840508a600ec6848987056e1cec3988f2f1e2a3dbc75188291cbd1cee67d89c70552265c4d088f7135d1c2e06381fd0f6a1b2431581af0e16333c7e6873b01a60c043088955878a077239dc3cb0f4606f43d0470b818e07ec0d789f303fa1ed4369863320e2116c31594290f1e16942a189fb0aa6157c2ac874f252a064c0de904b012200e4202837b06d60bbc13d84950946176427083a3074e2c622ecca950bb21cea251cedd1c8e3dcc78281670156255224ac70b19f6128c557959105522adc24a8a8514fe0f4c4f144e196b62d645b184e116a527ee06381fd0f6a1b240fd862b035e1e840ee83fd079a04043988bb8835f031c0f281ad035e0fe4201d5b10f6a178496341af87f205f42df80c703ca56c431387b50db21b242f085e50f1e15b42018d29035e02440d682df129a0dac1cf494d8da61b24a048c868b5b1acc2d649459b4e49746f641db890246b20e2ca2113f60e9c50e40c78802076c06381c50c1224ba0edc0c703b602dc7d781c50c6e11f439195b110d629b428183f1271a1e3c04880b724323ebcad883d10172182c5c281d70aae1e045dc8559128a261c4a6941912812e167d783b894db01445dc41db818e182c7d781c50c6e1c8c53693b103aa35640ed4a6d8122031c3058faf038a18dc3c795b114da158c2ab813109a2345c3a7851b06a6486418f801f177129b630583f583aa0fd40ed491b8e961d2460d4703a55a285a2d3c0e71abd07161f28091018e182c0e2939125ae169c2b194b92ada2e922d3c60b2312170c0ea817310d6081a0e2c633018e182c0e285a70a461c0c2b184d1037e29b2381c0c70c16071411181d68b4f02dc11081d8838b182c2dd86330e06148c0e28563039613420e2c60b16ee0f94305878f0f6a1b2436b92c72c0e246c0e2886b256210ac2d38d21040d1c0e30580b7044207542b195d90a431b249a544ff8a4213fa063c0c70e0616f25bacbb320e12be60bf83752b8d1c0e0638dae8933043c9fa440182fe16fa1e5c6110931031e0638091080215842a9860107964b5c38195e117491c0e3c7822307ca074c0bf837f2ada21ac3699287040d0f2e20086010ac2150c063870303a64b3c4358a6d2b620fdc3c083ca94db0f942d384528e07100430083b888a7199c2024401818e29b40eb81790e06024496b840108a60f8c1bf4adb90060f32200c70325ae031c53681d702f20764048878f07ca0dfcab6886b0da61002536c22315b51c0e3818a6d20c2243ca3c86cf0c4e114c1e88091018e2be40ec81d70ac604c490c83e312be0c7ca2f8413003e19ac33392b914862e8c3a14af98e062b6e1fc845294db1c0c04880c70f1e18dc53683b903b2075c698855702624864af093df15ea1d3c18f801f0cce2752536c703018e412c4014731932e275c2fc89b68e070f943da86d3018e16ec3c7822303b2075c435810f040e0dac0ac45598ab23292333c0f7075d15763998d5c8ab34db43348335052e459a16acbc70e5e348a063c0c727620b52273c72f1d49100656d820685ab0b5406383c50ab10b5616a80c70b7a183406382d50aba07240e88401125e13dc2de8543040a41c496c8a13082f1f7468582d08803031c49782d5018e15742de809125ae36cc2a9878f080205cc944440185aa07241f2820685ab031c20b840105aa156220bc0c70b7a105c063855d0a861e843648d590f6a4524273866707a21e84381914901220ef410c8a41140e287c5ba8a2a8ccf08141e5455da33a170a1e5ca130fba157439783ca8abb1f742908a130aba342c68e4417882e031c49744538f6a56c436b9478882f031c96892d70446075443583e500ee081a168c4530e5e3472063c731039e031c1688ccf1f9a36a2168c731039e031c0e782d128f21b5c1f987b485a3319416883f32b610b460e581c10276155c0bc878f2bae0f943da907105a21b6436b86d308b6358405e84171aad0b460e085a71ace0b42063c0c70cce362428e46678cce1cc43c78ccf067e36cc64946678cce3594a3c466793aa034c33349d58f020f32333c803018f1cc40bc80c70b7d126685283cd9b162be2189c3cd1925031e39885570ac204c40e581c102760c4c1f2878f2bae14744ea874f18ca05e43da90710b4e1b2436c86d708b6105c6ab8d6114da031c24c878115f112663da86c918ca575c28e849906d64864a2f89030f02199c8848b850e5e37647ca84a115792e1617a82e50e762a52063d55b05ba517c62f80c706d9126624c8eb31b7a562c7434a6d8f021f72189c78f0e62155caeb851d0262072c4ea83130e9d275636982692716305410287b486271cc41f28c65027604c4aeb90712b220e841b5921928be128c3c0866906262abc5368b850d1627526c5c7331b1536ce32486470d5a09a2398c7311b5f3f346238bb89b530f141804d9582e616fa6c7c0d30c21362e3968f5495f33d3c3978fa08e631cc457c8d89aaf20fc4ad84d718532459a6b3c0f1075d2be639886370c022be46b2c6d71ac70fc43da4d5987ea1ed2398c3e52bae14742dd87311ab2012c1bd807e9ab31ed436985bb0f1e088c103836b26091cc63da86d320e20244aeb85bb0a861e3c03d80d704420dac13d9305040e4aac07881d5051a157c3ee8a131a16114c8848d1d050a) (q (ReplayFast.packedGroup 6 0x2b7a254c99f13b9128e8098a0f1f45125652484538f7a292a20bc6390c76121ca3c440388de1a721f3c4a9153d0e7e1cf8f9f1bb612747cb42d797aa49045ff409b85ae026a1e5d1f90d4a3eda1dccb8d16fe185c5be439f873e374424d8dd6873f127c2508f928727064c0cf86388713036c0708d8c85770ea41d18b4e84ab517c18f823905b5035665c9478818f18d47d7851c81570954977409196b617e45b4403980723f54048409b97322e4a048c0912762026c01c80c68137024405581cd00721ecc364878f01221b4c05581cb0f46026c36b817922f20dd408787d5257a04f488c92cd13ee2b6a055c0390f661b4c048878f0156158457c40ab8122026c01c81790156043406a8375027903563d9878f0da604343db86d70aae44643a7813b07260f8c15d40ab81220e2405580390f6602441c486d70bda1b243d080d502f252621c4c0390f661b5c2f686c90f42024404d85630a42147440189d4835f012c6b34091812205cc01c878f0f6e1ecc98786d3260506a62af81ae812300e404880c787ee1eda048c09100723f54966803901221ecc36986d70f6e0e243c780c7011a06ec1ef817f023606a488c85be818f031c01c8fd501224aac27f9179257a0b443ee8a131a16150c2004395897a14721c7c2510cd50e2604883892bae4aaa1c4c22300720f9410743259df237cc26f8ef086372efc736430d9e921ccc7ca42fd942613dc20b427b89aa294213cc4b503b907c62d3865a83b70bfc17e8aac835f45ec2b584328123024420040d58a3a0f2a063c03907f21eda048c0390f6e031c3d986d30f1e026c06a83df07c606bc0ee85530c0202443a741af80720fb206ac0390f66031c36b81b122320ee2063c0390f6e031c1f881d2818f031c01c87b30dae154c2f883b8818f00e41fa87b68137574c01cc0c7013606cc04d93b1013605e401c85be815731947e6852309a100e63c080c7013606dc01c85630a421ed40fe81db099e1e3c68b85570e9e0e4c09d87050dfa0f445068a270e06285c3a183e7035e0a8c52089e3148500e604d93b1018e026c0d98039013605e42df4039818e026c086878f0aae00e460c874f01561c8c31387b507263672055c0c7007207ec06a40398f02026c09d80ab07ee026c06380390f1e158c2ab855903e202ac3d881fd036e06d43d2870704f2189c186874f072653f213cc09b018e1ec40fe810d0f1e147431b8d2904d2243c6838a272ba107c61a093508157031c04d81b7036a1e943c785630aae156401c94290b4a41c43da86d30e461d3c28e845b252a0cdc0d58d29063628a420282ef05360dac13c849504f602ac7b98f9b1e323764162897e815733cc51480ab152607c4192816320ad0c9673f8d9f1d3e33e4749427b8e46147483884950c561764270827b1ee63c641628dd884f71c8c28e8cf301562a4c1cf81f120ae058ca248ea283e3286c0f840398136031c3c085570ac61e3c9b681b500721ed413d93c505c109ee2ab874f252a0fdc16c4039996e1b4c01c874f06824a5a04dc09b293d09862738e86825336143968d728137031c3c7809b025234c496684bd2bae1c8c31387b502fe16fc5bb8d31097e4b2c1ca94fc825310043c0812882bb2b7456985f9157904a609480c70f1e034c1b5837506f6057413d87b107f20fdc1f883df03ba273c44085e10e0e0984a7e830d8e06256213dc15d06f60dd41b58129018e026c347878f20e256c43da827b0bca189c2f086d3129a147429193770a421d3c9ad841906060e841c78a170e0600640d782a3061a236c1cf8a1c861b0dbc51641af941628220aec37b06ea0dac0948543018e026c28594290302184c3c785a50c6607f40f2862b0a3a4ddc5ba87b5080a43d4186827b0d921b5c1d0838f060627dc20c84e102ba1cbc39581af05ea2aac46d8ad4835f2a5452d8a530ec2195446a88bd1f960e241c587390d8a4d4a0aec15d064a0a9c1cf836f035d0e7e55b868b16250dbe59c88ff17ed0c9654a868b152d05767458f1d1c8205747a0430d8da629643a785530a4104a604d80c70f1e0dac1ba837b061a04a41fc83f707e20f7c1b782d90236517c3a7855310010c3631981fd0a460f149ad41af95ae1a2c56a41298f1e56c43da85e50c4e178436486d90da61d3c2b6851d26ee0b74218929481371e0404d411987820aea048c11901220aea04dcdaf018e026c0468453035e1e3c1b5837502520c343d883df07ee0fc4134811b037606a4400890f23260c942b6430d8e76031a094c37506d6150c04d886b018e02340698453035e50a43c7812907be0fdc1f8826909fe046c0dd81a910020f34313890f1386116c4af945f187229243ce84a282530dec1ba836b0b761e3cad887b50bca178436981b9080a03dc547819f158a0c3204dc453035e031c04d85e102520e7c20141298252026c0638453035e178406981dd07fa0f34385ca3522b2292204dc453035e026a094c453035e031c04d85e1073e100c094439f87e20772094c0c70f1e06bc229809b0bc22ddc08d85e50ada4ac4313837506d61ed43648d2928be19941cf409b86f6031c3c786372b621c8c1ef83f7013609a44fe81008137026c0bf8bbd0a0632ac09482690235114e0d780c703fa1ed4229870b0e7706e405c8a8f08091c2e96392f70abe36ba229c0c70e1606ec06980c70e16) (ReplayFast.packedGroup 6 0x124408c82b9259e06342c98591039e0a3c17b80951b8603842038a6924ba381204ac119039e06342c8859305724b3c248828f05ee12d422e84bb095a15c404a81f104c2059c6c98e350cba3784168ca5515dd0986024867f05a236e4204826104350b4610a881710321cdc847887729860b446ff40958b26117433f85910b7251b453584d304fe1054186816718fe025220acdb914aa206c10b430d809252ca17bcdbb1c6e059ca5d81bd1d610a3e25a8491259e164c2c885b90ae2039c397830d080e0a3c03381671b3239546f28e6b0812137c9809472851f1cbc073867f051e377c6e98d9108be137c22190cc851f0124397828f089a117c17b8de509be39aa17bcf1f082a0bdc40c444d9f32137c70c428f8e5e039c2268513051e220c17bc2f715f9113672a83cf1c31101e25a84ad0976124496785910b7251b453584d304fe101c0b38c91012b13a4ae18095260608e422644078cfe0a3c2038dd2851f01241474407a97606f475e430d9cb637540b394bb037a3afa16ac7b90c210b4620492bf088d0ae608c81cf031a16442c985b50ae2074425182d102ce169416a84f7042a205c40e873708a2124415c84071ea63d3424e94830fa20c32203c72d130a3d2c0348693088e101c20484331e890ae6168816709ee085440c908f102e204440e85f30e5e1ca43998f9b037a01246bb86eb09ee0b5416881670066284c6cb82fd010a041c24781890ec60bdc15c852b192e4154454845f0a991146a5d81bd142509862358819103621dc3ed86990845063608c81bd0232073c2b8813f031a1f7496782611b4e3aac71489071012203484787f5110e121406b81f108a2148c25a84d309de3b442898ed2890b522424885250a3a03cc26992391bd90986130872f1d59098618d80e304c10c6e3978dac84c31cbc6d68e2f120e2024406908f0fea52249ec849105ea14944f680f31be5063673d872f1ce504fe08c8261259e15c40c680d701c2039c0f885230a4a12146d184d309de12d40848dbb027e36e20c6c119039e09849678571031a0c6c248855c863712543bf831a8c5f205c40c8807211e49c40a1455d8a4a1474079862f0411098608c826103a213da130c2610ae24ed4509418d8ae2063424a431b86361574a5d4495890a12549da8da2892b4ed43978da4890b366c3978da0831b04642b8870702c606348e98e27217e241a0c6c1630ae24ed42428495031a2d7a24ad3b502c612145af80f30a4a183c24a47078b6a046418d855d2976124428e8fbd1b1d15760b38e1f0e5e3892130c55d04c11b7e08493a88d6705fc2e2418da16251b208cc3c902320634497468f9616086230dc5371f8104663c0811901a616d40c683cd03fa55bc24a421381b6084a2ecc0e91351169e8a287d4807b0f4c01e43cf82ce0f3a2cdc60b18c502a607180a88ad71e24aa7455982d6175a062c0df0189155e0b58c2a8aa7010c45145218c32186a282c9e12379138657a850489330a0448243ed88fe5462001c16500050f3e0708b1686df1b8462a4313975e143c5c641198b6a046418986212162295c3a487450c8e034c1e083c5089e0dbc67e87bd17fa26d458c436f8626034c38190a5067f146c5dc43138a3a4b34395427797de1ef45f64119831a034c08c90b1092908de3de8bc88233147408c94db046d046e5798b4282332a1c966823707da1e3c2da818d0b120dac24c83b103aa3bbc08d8118846f0634069849483fb292451f85f7146906e66098b8d0bf62f2a0c6c73b0372072c0e081b5031a0cfc3c085b5115e07f41f88bb901e61a920fec269079a324c1898db1214906e61ff82370b6a07f40dc823706de16d42a1817f079a0b4468d83cf05a21f7427b82d51a163c14509881903e609dc24f826086df16d407987070a4908dea7c8237132a3cea11bc3f129f206e402585710f022ee41b580d301da03cc16a83cd05a21f7478f8817100e241cac983b1078a07542f6930d03e60bd46758e84837306e42da873a83fb4ad48a4868e83730ffc0dc817f0b8a07540fe81010f020f340ca80d3041f1c0c5dc41fd83fa06e60dc83f10d4907f60bf85c501a61e040ea8195032607f41f89575041e430c0a9823719d6138211bc1f1214a12442f68955261a0bd42d3859b1e0a33ac40c908f0ab107f60ea81f102fe17143c08571285218bc0fe851d092208dc2ec84e10e5e155c6ee8e691c3a059c2a9423783aa063c0c8862f0a4646a428e81fd0c62064c0ca817f0b8a034c3c083a106d625541e0930d0dbe0bd411b8ceb1a3108de98682a305ea163c2c48eef0d6615ac18f86690a4208dc34080191cfa1a2c1b78b60879f1a3c30483ce8e770f24347473995ba1ef456f45ad8f7a2c645b48bfd180a337454e456b8ad616b21e7c3cf24910c4e3c683128dbf139c56687bd15951b3636686df099d1caea708d168e0f18243474703934e275c2fb89b68b4745eca4885a28d4b081c2c8820c8d1f53e4608465b84322c1479d465597161ef45c64333897e1ef419945f1a61a0bd42f6c4e71591141636d86d30a09155e7168dab1be2155c73c45d99b7e3a247018e3d2986421c48345578aae241a2d3cded1dae3b4c26f89448ab336dca618dfc8aaf2024406908f0fea029c17a89ec8aa7020c6a744ff811232a2273cad30bee2b72270cf8d0e5e3cfa25fca9f05ea)))) (q (q (ReplayFast.packedGroup 6 0x93c31487910076075c3dc834f03b24c54a3c8faf02621b8436b848d018e392c8b5915f04aa219492494fb144645bc1e18b9506662f646068ad9167a1d04600425599864c541fb86cf04aa243a4a2cb6917162b749ae8bfc925b076405c90b909d21efc21745338222075a1b4c3e103b2075c9558361201a081a088c36906c20442127c03b0c72093c299863b0a7e196c35281d691ff093c32d8533114714fc352c37506fa04f231dc24f0c0f0dac22e425d8a6614fc0eb824f06c2554a09acb8d0c0e2cb201dc13500760e4c0ee810d04ba18d441c8d9d0d4a429424888a30cb60dd431d48f796b62da42fb8b568c77134c432863a91470d84202875302791a9612e863509a600ec0ee810d0726367441c8135030204ec43287b90bca124431dcceb1c0e49746e245e5a172024447984e9060e1ef408d83d511ed13262f387bb085f0dac10c425d84ba246c12e803b03ba0434aa9425d826a0e4c98a88650076065412e84c90f7218ec269839319d610ba264ce4b06d60fba12ec405072606542f2879106a60fba09ac03b03ba097409a808d17e21a9212ec03b03ba04341c9818104ba1324aa945e796d22c64609830707ae23da264c1dd026e2fc42644503a1720244479815d09d20c1c1eb88fe89930b64157823d21720244479815d060e0f5c59a88f684bb00ec0ee810d2aa600ec0ee810d026e097421acbf1055d097601d83930bce065431d87b909a629241f78ceb04ba1e74217c4c91db63d6c7038dc501c205ac58b425d832a0b6434a916b04ba10bc1288c4084bb47e44518503086a097489e48a3886a149412ec02d00f60972350cb6b074a2c6a01dc181072606cc35088a30c7220e43c681fb00761406280891b86ea0d8432d450186c202641ba8501043100ee01d845d214a02dc5dc49058bee145613b8be8807724144328543007602dc3078ceb1db63a347218515290d241605c90b9214a02440ae808d07ae13a4479830711ff1ef447bcbed0d7e2f72479cb19161e17e457f48db86ea36d2451c1951103292c52487bd148921ae58c8b1b0f7a2c52432c86b10ca0ea453c486b96322bdc1d38a6090cb2a741d18b6890530dd422e482186ea196a400ce490a8a151c72247ff816a2ee220acdb5082a2d5c1d38a8c88bb08646da845c8feb28ac52483a5143d1a8635086350cba1fd485246a1832a18ec32e87ff0d421fd63ee833f1b691f765e587d5846e2f123e8cbc916ae0e9458347b986d6392a3d8cec31f4a3aa47ce810925bd1e360fb86388eff05c41b58d548e873bdc6ed873b81c22e0a352c1dd021a1a92157c70514be413426782af05562baa395c2550e9d1ca624084870a3915a629885688e0f29dc1d48afa8d4b077491d82d88d4303e469546999a620772349c75b0eb21d74584467fa5a6101232ed38d036615ba307c36911e510be217916a8947128c85245eb8f16208221ec43d229514ce2f785eb090e18ea20bc28b0d410de61448cc8849f14c420b85ea811b468c09d8fbf0e9a14d429981dd06860234127437197de42e42fb8bcb0276077405b837106f201fa2f0ccbf182515769b78b6a83f3001c0fc89b119ed144e3dd84438886304a280cc0d0c0e2cf227bc3dd041513ce00384a109363112274cc0b17d217e45c344a3800e106405c8d16892b3ed4ad38330812302445a644859c9e3b94a438e9c88bb372c5e544518f76292a227c1790ac61712226c00708d6117c6b644438c0e2d0220acdb51791101e4d389c1083e265a19cd5891469068e36d81a320610c965fc841f170d0c6e2f08c08861b17ec5c342fd8096014428042cd8eba2c1a09fd0fd07aa219204ac13f29f20254522413f87620f141e080d30b6a025409f82cd16ca2c545e28c0b15322e1c3ae85fb113e0bde1b58b3c859b0254606423181a6304a09fc095027e4054522413f812a16d41e083c5076230341b5813f16ca2fa458a8bc515322cf43ae85f7113d04fe0698c0a8233530c93289ec812b0ff404a409d975e1ef45d64095823202541668269259e073c09f8231037a1d243a5811d21a61b6c36e8525016602748d44231812a0b34134813f0da61b6c2c8916121a64c2a09fc119037a0bdc04a82cd04d204649678745039e04fc118860b0a4a02cc036891a827f046404a939b0c8e0b3413492cf03921d243a283c50782113c09f895a85ef025436985910f66295c16682690db645849858173009a04640e4860b0b8a2ee41f880f30d4a0b563de8a48859b4c2404a42b988c208aa0c6c4611259025608c8095059a0ae40c642d184320b8c5bc42cd812a1aca15cc0950e750a3e04485d884c3102422f8446814f1cdc22340958f02029c147851d2162046413080950c1a3042147c1190c1609860538095046304648ca85251f1642c43078c10831b183449740a7812a04640e881cf037a072410c82e305f9025608c81c90b7216d408c8571031a16342c88593012a1f7413087dd259e124425d84ad096a198c7738231014e369c76c8ed71da63b446f684df05a1029e18d872f1de23bac6f983250a26220c437908f0fe6029c17a923684631f74a368a6b09e6134c1478cd31db23b4c76884e90812144c44188772a863b1419c82cd04610a3e18d872f1de23bac2898883211e02a414b8ec8812b16d408c82b9012a098628e80d305a907c640e90bc812b) (ReplayFast.packedGroup 6 0x42942a1816b11e6024485c88651a86134c0ae85e7055225c453d875d0f7a21ec43087bb09922c8c59b8b2d112242d4a76408d811a02b20a0cbb71796185c5dd40ad8282063c15b8135030200340c580ad092202e40ee813d02be06640d382051dbe1cec6e342058bda179c3ee85f703b7234c5f741998e860664770873b1b9106663e884e70f3a179a056c18b028204d400690a5015a0b8c0ed81a71eea3b7c0b58217103622d427e8f6b292206647b1900d08d23a5c2bd8ae2834f2fcc2ae81a70475076e6da90a5031e0adc0c081db1dee3e9411d820502d63e5c2a48e67027a06cc8ce8ddb073e1cea102d4911f3a15fc3bf8ea8831705040c7854305da02b609a8181001a062c0ed83b9040a3dd476f816b042e206c45a8e4b0ef216a42d9857b0efe02b2102c15d0bce17e428a41db8a063de20c5c23b031615745f981a7874a17820c5c18b1dee3e940b58217103622d472587790b6642d423884631f2e3e9c7ce91f90d463eda0c5c09111e60e942f3815c82830504046c08d1051050609a83fb001a050422e8a4906d627e424683ef0f3a3d7a0a0c13507f600340a087f510063de20a0c0b903ba043409b81db055d04d60ca8135262a20a209ac181026a00340a087dd0316022c432853d040a06cc0d38198840b003409a818b011606040a0845d090e17a429f86a503b9069e65a93df1fe9066640089d0831706040a088650fba3de47bb85471c9a0664aa9414190ca150c88c911b08e6121c394808b1c963dc46a18f771dc21de48b58a152b22565c0a0855922be0c1c54088b91eda297447e958509ae02743e241359c960dd40068135034e022c24385e918b20aac10287f5031642bc38583391ec508ee5ee8b59074a2c320d3c00d026a003429e8c590556069c128833311f610ca0d3c53d031610e43fa81a6840b094419988fb22f5069e7b287dd1ef215147bb418ba82250e209ad1190d9e1b8424387290116392c2b4916b22be06cc16f950306d6447c88589f907de38442098f2b165e2b041338ba6818f27e41f78f5e8117069c525400d8f4a003201dc2191e761efc5f2400d8076003431c8635018e1ee411d81d703b20d3c09a8205011649240c58ceb0f26557c0d0874d049d04d63dc823b03ae0d3c063800d0c6a134c31c803b040e0f7409a825d10c904d67ba8edf02d63b7c70580db026908ee3dc80c7001a18d4269863900760e4c41c878d03f633ac7ae8f891dca3a74707886502d6085c06d8321103254cc3fe8083024a37340d98e4e831713c410284fb1f063aec7c48e9d1efe15fc501411197da2f745e48c1318162e2c5a087770b41031e006863900761ee406386131f9e076405c87ff022104d675b8e0b0eda3b7a088c2190cb604d42218fbf0ea21eec5ef8bef0d424732063c63509a618e41c988390f1a07ec6758f891dca3a74707816b042e036ca9988170012020c4038dcd25be06cc05c8f7f090a393c2a185491ef9003601d85c71886031c0eb81d9022208ec1a782550c5200347df812f0d4a196a0a0ca7d150a2a62006c8651d6e3dd476f8e9702d6085c08488171032201c408887725be05040c584ff03123dac1858e0b001a457c10292491ec63d74248846907aa108c6098a9f15c22c6a12ac0c703ae044447f823b83b218ec1f08533080a120412a4111818e044411d825d9f7e208211dc23b0c52031c0eb811109ea0764621803b1c960974314834f0c2633ac955820704ee0df41bd83f7027a00a416982751d6e3dd476f8e0b1e4205ac4a842d387861a8213bc38f182509760eb834f09ea310ca3c813722d614740ec80b519d64aac10383f716aa4ae41e6823d16ca302c58a8b3515b108ee06381d711fe044606381d9015e075c12e862902220f8495583690dc2122c20282070262035462f82d31ad608ea12ec25d018f310c01d819504ee1ee406393151041031e4fc8865018d09de18682771042310c0ca803b091b27e41f787f51eb90f0e3de879b16ca2c541b8c01715b10c363038277833209dc176c0b903ba0abc09b8bf084ef0654621803b1c9615a40d9836b13f20fbc3bc85430cfe3e247728dcd1f0605ac07090990bad031e1f78f5c807700ec0eb81d9018e1e4c621921b0c720d3c1ee955f1f9e32140d082070e9a009c924824f927a4fd2063c03b03b2184c3dc80c70c6a093c852865b017204fc13b8371182509de32d88f719d62fd413b89050fa909de2f6871b05522fb45ee8c0b16821dbc2f8830b0a12247c35f893504c6099c2e78c050afa1c84a588bfc827f04fc60989051795093e0ec809f1f7e06e4432813f16d6304c6068a9f16861ba41868ade827f219409f87970f7a2d945ec8be9167a2a64296876f06160f5415386c310f624c435e413f953a2f745b48c0b16821dbc386813e837302e485c809119d6057438d82a90a260864274850304ee195408d87bd08ee17343b88bdd0f5e24d4499884311ce251445682ed0b0e3012063c03b03ae1ee412786130c52031c32d81b9025e1a92186c4bf007d06e61e181d7069e196c0ec81b911463f020dcc1b924920c3410343c383ae196c0ec84f503720dd41a78cc3061b0f441c787bd061a2f121c7cbdd175a412449a889912621e1c28e8bdd17922eb46058b8b16822c643b785292b9e16742878d6f0afe329a199c6ff071d095624694fa818f)) (q (ReplayFast.packedGroup 6 0x1b7432386cb093e0b744ad842b016630540819573185a31e463a8c7d18f6313c04282c105f111762468781067a001c20c86db0d961924325809508b20744b0383fd08b912de00384190c8e19245c38c0117f2480c9d68653093a313222ecc67091a1e04365800708321b74323845d05ba09a44ad86dd0d960b7400384192796191c54c8b8717f2467c901841f0ca609044e68c8e82a3001c01b8ce71aea361c6468cff002a1cb40a844b1999a42cc5b88a94895f0dd4432444385c2001c3238442867b001c20c87490e8a191c14b833d06e512a60038647187a33c450c8d4a894b1d243a586110a3a189c380449f802a33440718c32891b191c324913a890f33d4852415b8b32056a242c00708321b2c32682971941117600a8cdf01d6334222bc0070832191c3248ce519ae4eac859879d182d110e6668cd7186633e46744439964a14846374433808e011464c442b80da149220ac21905c6356a209c21913821a344e343e780e21aba1b3c99509110d7e1f1836706bd0f5e815913f04b200b421943cd987229121afc85b06bd0f0e4978a4486670bd400c41a5990a069401742ed86660bb21bbc76b06ed0ee625c9490876f12a44e5439f9de608621c9c4df24710e3e297856c86f32b04569861915bd0dde3b38b4686670b94199436d82ee584a001c0450005025e324809686d316e403f43478d46198a19cc10f0e550cce1748df6865f0a6412c430d88da16c2176cf1b1bf50b5e0b7930485a71c1422b42cd848a1bcc16542c986fa2fc215ac6410e2e325a157c777127d0aae220867484ef05c4982425d916a16c212ac2eb09c9093e3c583070ec648fa102c6a3040a45ba11dc5290bd508e629687690c2a110482e8a911186239c3be8914842f1bf4218935e8417037c641403b81a600ea104c75b059908168af936c838b1d743ac8b1083730f748f141a78eee0c2c48641998e4252c20c7c7bd16c9062e2188c3682bb18545d4415182ce0de20a0c083096104fe3a49185000d04d600384191a1d04be3a58749187d04b614b825880f301e429140c7809a05c41b6815a8117022c0e240ad9e7a38341738f228037006c00f80b9056a12ba046c6e923b1022e4ff83a3075228ba006c08b001a001c20c86cb0f4e2cac05687ef03ae0764063808d06c6212c5e98963025e003c4328d3d19ae34d464f83771979031e00380370e961d243a28c3f016a128c0578ce51af62f4c4b1801502d611a40968cad12ca4ffc2bf827f177a35a2056c74b0e921d1461f86cb0f4e001c1fd86391a8a360c6be84a311ee4c342a283a7179102363a587490e8a30fc852924919ca35ec663811118da00540b586350112134ca99408ba54a00363d2800d0116023462183fb0326414c0eb834f09ed02465f091a1005d0236045800d18862fd4048921b25ea075c0ec834f09ee29245258a3d147e285c512876f0a5a1c6c1ec87af126624c445f90ad146202e404683b72c5207f451a8f351b023aa43ad8346811b292450f808d0eba0c146a1890c8123022c0c98880811b292450383a9143d022e0ae800d011a024404581d7022204d408f81d902822fd42ae90a117e60c1c3ae80c7015a3dd476f8d3f1d6e085c40b88070aae3a5c0ff8f5d07ae2f7c2bc857310e2213419740ad8aba031c15490a117e61d74183809f027e0f9c92486f7140208f412282d71f7602b209fd0a1017242e43de84e8826b02340ec81d7001a02440ae813481170fecaa3808a826b069c0a087f48223083410483e1069d02460468151001a02447708f7702d63de40468eb9022207640eb8135042e206c45a81411c96062c806820b07c204fa0c5c7791eee150c2eb90b51ee24e347b24141a8ce551c806957e826b05ac6a181571d3204245248a4b147a28ac5038a1f042e1d742ba82a7102e21ec9754091822202344328fbf01210446046800d026a057408881411ef1057604681519f7e20a2088c08d03b202d405781d7001a1fd40a8808d001a057477b81d70fea085c40d88b5102e201c7d2816b026a076405a80b909a6392c3bc818b0a864034104820b0f620f441f084ef02223e7c35087bd1645062e2eb85251f3d0576006808d026a05020a8ccd9069e0f84068820c8283076449681b8826b076405a80af0172075ca3395471236403409a8cd90e163de209ad00d19b21fd2063c6e515bd02b64828140811b02341ba8e4a81230dd420a408d811a04d45fa818110ca0244056855d17e60f9c18382a70716217c8358fcb1256392c0638bdf18262fbc29691c30eba543460381510bee2f2a0a8d17d1f520b5a063cbdb0f7a3ffa056c08d10ca00347bc8f77015a063c06388650fba151caa98e4c818f0234432800d1dc202b410b881b116a06440c780910a8600347708f7702d6351c7258779216a15642d98f651ee2118c218842b0cba12dc7b6802f03ba054411c8826815b02340068a4b10ca29243dd821906d6031a048c08d10ca04d40c0800d012215745f983e7060e0a9c1c5906b125602b48e190a0815b06040468865026a0034048855d17e60c1c1f382a70716218441e83b90df20fec5fa90b90bca13a41f0870d080a0bbc164849f094a4b4c69b409190ca06047bc8f771dc202b44798091217221946a1815d10ca179c154897114f613243ae887b10c21e6459b89c9165d02b610b881b116a) (q (ReplayFast.packedGroup 6 0x1b2c09f800708321b6c13496070649022e04a86490c8e1aac04580a9149d02c609a8095000e1064323864923ae02a46a5809b1721025605880c7012a001c20c86db0d961e840a084cf028a06ac8308731028202cc0a28129027649ac32380c71f021b743a5809503560e744c380b10d961e846a08c4919fa255c1628960825302c436d80c7000e10640a086cb099e04a20a2c6db018e001c20c86cb01620504267864716ee101a0a0c48d012a02cc05886cb0f42031c0268647037e06b45bb90610eaa1c0c2b88d41195a322c44d832106523e0467e4101874e1462058c0b10d961e8c06380950da62c0c1db40c7812a089c5dc40b387fe0252058c1c9012902a60038cf10ca6352a04ac0a9012a1234003803708321b2c0bf878105361e8c05993c5018e040407f814506562ef403b90d50082113422b800f0282058c82a880d016204ec62385710dbe04a468b81b320c21c0c6634129800e191c20340b1812a12343c080c701664f140bf8101028a1b2c3d180a9053603fc5de8457065601dc0a0816321aa22bc09484910161050632481508253040496980a882030dd424687810d96031c05980950f4604042da8129076e00e44e54129891a02a43c080950d961e8c05980c7020206bc27085b50da64f14952866705c22cac0ec87ef0c6e1ecc66d88651a8904060038419098e0c9445792a5214a04a2063c0b3091a02a42b080c706560dd445740c78166001c20c8d2506ea025405993c5091a158436587a3039a0b8430886dd0e9606dc1ce80a9115e06bc20084e10346022c1e68d3881670dd404a86cb091a1e8c054829b0f0205fc003803708321b6c9eb80b3018e4d5c5de814518ce113403b90d508ae003c0fc40c7816602a404a8c5b01662ddc054848d000e191c06384070655031e24680a9012a4f5c17080b316ee1d2c1b583f7230e0504270804b27be1fbc0eb40b38166031c054829b000e106436d86cb26ae0c02063c0a901664f5c04a80b905c102ce05493d7053612343c0817f012a001c01b84190c92192c05980c7280a1164633844d0202110c0ba801501fe051403b90d503f30cf482b417581524f5c04a86cb0f461b4c36e874b06d60fdc3da839714ae12fc675845c820303dc1a440c7816602a404a86cb091a1e8c5478101188e12aa059c0a927ae0a6c246817f012a001c20c86d305c206ec07b8bbd07ee1ed452b92d302ea50140d78bf100ee081c2708601018e02ca0bac48d01520fdc1b5809527ae0b840dd874b0d9624743d187490c221c040a084e10c524f7a0a0c6d30f6a1b2c3d1832519d6195404e850f1aa102ce21c89468163003c00386490c96150c2da89b108b235b49d381f881530dd424687810166001c20c80a9098e05146818d1701f2025436587a7006e1924326864b270202c41b18963001e10cc0a085b502621164676844d08ae415c0b1815194e6271a0a0c8af177102c604a848d0f0202a49c081750d9602cc0038419098e345c07c87a716ee4b342008621041d02a6059860b06ea1234058817f016612f43c080950dba1b2c16f84850886191c4ac84a9028a340c24f8007006e02a480688af08660dec19f8a6b05f6113482b8163193230bc0a08c50815302cc05884bd091a1e0404a86dd0d960b7c24284430c8e256425481451a06124400381d3015211ac397836b080a274c2198647241a047463c40a9989a323c6808d1301520b0c3f58246816302c430580b2816302c40598135091a1e040a880b90909054604a800708321d2c6928342816302cc00384191a4a02549c0848d0f0209a405981350ef2181405880b703760dac202815106f6272c1b441518c92192c22c8c4718ce19cc8d783e50406295c5ed815082eb1b7436582db000e10643238d411a4e361467e8fd306210406308809509560c6c0e940b3812a1b7432386cb0f4602cc0ba93c505b60404698842b12b212a459584ae8203095c36e86cb012a02cc0ba93c505b612340bc87a30e9619243258269064a16d422c8101073a001c2578b871a82126c69c410184d24f1460c81b302022f3425b42578dba1b2c04a80b302ea4f1416d87a30e96191c0db81cd073a256425784a88167025412b869902ea095c0a286cb012a1e8c00384190dba191c324864b016610ac69893c305be12144ac84a90956150ca028459089a0b7463b84ae89930afc1618c348957193432586111882074a12bc17504d2095c5bb832484af05d413486cb012a1b743a5825705be12141a184be84af12340ba826904ae16d41924257891a05d40bf826904ae0a5c24289cb0955095e264848d02ea09a436580950f461b743a5864705b60d0c0dd9249073a13843008b8717f22f646058be910ca095c5d444c982ea09a4192409587fa025219ec16702c631ca17cc52329de01b40094095891a0cf417c8095000e10642008b77099202cc21580128993072c68b433d867a05d417c80070832131c134832516ee072c2798b86867b05d417c8ff705f2361400384190c8e0cf47e98bf8864b0c945e241758f02123208ec007006e00540b39056818f1d243a5863d09c203b40ba80c702390be60e782f8864b001c3238324897f001c20c8647170e4834901445d8c8e19242d642f9837a12343c0833d0c92192c22e8145012a100422c854318ce11340e8860b25a60b7686a80070832) (ReplayFast.packedGroup 6 0x1e7a1abc04301c200c482b434385d22a9a0fec34303f90d4ea73833c869304ec2de4135826a428a1a1c5f32add0cf610c82e300750ce6087923b0cc90c9626e83ce86370ea48f542fb80760b8c17cc0d3043109f6171821904fa0ef488690d30f463f6c51f8a310d920ecc520427d87d6064c1de9216807700ec5ab827d032628d213ec03b16ae082490c8bca846f088c13e42098f5608da01dcbc5007628d41048b0706ea0be410c4209841208de01d8bc484132f1410482371785082617d80d317922b2410491f710c241e4154803d1662188c3918b9f0ad62eecabb8a3484130bec56487110552034c5e483a50642082418383d120e21edc3da8a351786184c391862b0c622e7c5dd8bb704ab1dcc12a42f985f22c2a17dc2fb146908de83883e5146900ee5e5803b046d0bee10c82fb16150c460c095a885f7086417182f984325564aeb94f907921e948a38bc3173e2edc2f9823917750b861c285dc85bf10dc89642dd807a2b7a16bc78b20310b4629b873d20610b3e1ef91b323a906e60c981b884ab1104320878b0a5a11e44859417266a225412a86b4858b449c4f642c3832a519a15fd565290a116215dc6a30dfe215213ec79303260ec4aaf83dd1f9e10143a6831d151e05d40e94277878a1a52139c30529e909a629482ae84b703cc88e425787ee0ff41cb4007800e4382123c0070671090600382d6843b001c13b401b800e006a107c0071a1907e600382ce83a3001c98241cf800e2a2a0e5c007118d07260038c928383001c2ca40bd800e02f20dec007077d06be0039506834b001c41341a3800e0d4a0bac00727e905460038596828b001c9a44141800e4ce209fc007264904d60039302825f001c487410f800e043a094c0070dc50476003874e8197102422340c7aa5e145a059d361034902c63b982aa815f001c94340a9a6221a02053c76506ed026e3b08272812b05ac4b2408b8eb63222020c4631945004e3af8712801f1c7c58940078d961b6c0038419012a022c007804100de004c2e28b77025207040d581bf0f4e418426787308083022c04d8cf50081026e007801302fa022c04a800708321b2c07e85af0b8a06fc5bb404181164a940208129001e001c20c86470c9a131c8528b77027607040df926b165613cc53e825f15fe0aec0584041801e004c0be81290116025400386cb0b8a2ddc09d81c1037e49ac3d38b2b008212844328c3c8083022c00384190db61b2c04a8013001e05f42e28b77037e133c0e08b2b0f4e04ec935811d0532481457f8a7d0576462a009c745011604bc04a8cf50d1d003e04a86490026013c02883e7001e4eac4e3400f8026025432386490826025400983e700da022c6c280b328ee02541f3804d1962012c6388163009e022c6c28051089a003c0208007006e10746268cc120ad005605387ce8027022c04a80070832031c009836317a600545bb86b2802b05e4a5f4013815e04fc0948015026a022c5bb813b254a1a24003809b0942004c595926b0151004e326864b01162ddc098802f254a0be400981b509e2032c6189481189504fe0948015015e13cc04d40af8c9a192c0458129002a04d45bb8131005e04ec9528689039602bc59580a98c9a191c12f808b0d961e9c43280a9289104d604a86470c92105200ac129018e022c003864d0c9604fc2a18b77263a33a400a8131027600bc0408135189a128405287e7211e21e440c8141002a08720a0c00700ce058c2108cb1081245846b641358c9a192c017808b0d96072c05787a7026a352a09fc129018e022c04a85bd232a46d408e813f1af2147c3108486827f0254003849b05a104d6595886482534c740458d85012a0d5a08ec0950d5d031e04580950c921d140978647082a4c743a2808b025e001c01b86471b0a33a46bf801508d215140b58bc1134a4a9482c84a3261a415c323864d04fe090412d8d008167012c02889b90116001c20c84c7012a0f9c6bc8c7109362b1c4c9409b812a1924323809b1722424c5cb408b811601bc04a80c7016618342e240c78116025403780b327aa170c2e2860b012a01b4063851f21620e7a063c543012a0f9c028844d009a003c02786471396208c04c8f8121aa202c54440b3811602541f38051009a191c3248913135e104c46b408b81161b2c05987a3079202ce04a86d30f66392a045c6cb01661e8c04580950da60fdc48b40b38792022c04a86d307e6245a045c08b0386022c04a93d5011602cc0e681b7263a1b7436582df0c8e4f1406389590952132404a83571afe332c626816b276d031e36e86cb05b6001c20c8647096102ce0e7808b81161b2c3d183c90117022c0598b2b0dba1b2c0e382df012a1d2c32386490d5612141a1895910ca12a2059c1c901174c740638b2b01664e5c226809518ce022c2428a63015e06ec7f88d0306ae323c08e8ce881171b2c9cb844d012a1b7432382db0116074c24f844312b250a419e83570952323c6808c4d245e0a1c15f890081171b2c36e82db080a022c967826881171d2c1a1812907ca022a094c0951c95031e36980951ac6392a059c0b3012a1b4c36586490c9a1e8c98e83571c9635fc64787b507c609f468180c707f233a2063c0070a9211a400a940681674c7405981d1037a07241e4813f012a001c1ab8e4b1afe323c6268ccb19d212942a487f88167))))) (q (q (q (ReplayFast.packedGroup 6 0x64059432b80320caa1a9c01914dd0cfe00c86a6866700641b4418b8032062a197c01923cd024600c8090863f006419f400d8032003218dc0190c1d035600c80d48603006464242fd80322a8a176c01916a90b5600c8b4485a70064a5342cf803226b2124c01904910b2600c8bb0856b0064635421f8032087a155c019148d06f600c81bc852b0064634427d8032166a0d1c0190d6d066e00c8c52827f00641d7407f8032178a038c019124501be00c924a80db00645f8405180322faa027c01917c1012e00c8ff8805f00640174021803201fa00ecbb9003300643d5804e803719041558872803300744ee80190856300c038860913ae006c32780210ae2272c35680390f06278200dc01900da182c291872300961bf4218801b0b5d012e037806d00e2420a010c021131226ba010c9e11395007600e833c803f1bc40cd401d803210ac00f89dd003201bc0368051003a012c03885232bae1c8c85886c12b624d0c1ba801b155a04f41fa401b8f1e00649a1801a803f0064010929d13ba006403681a3027e171c30884ad0976148c2e38c030f1e007401080710e4642c40948c470a82007c89741a38032434c215413f80a2012c09f86c1136d04fe00c806d0a3e18144db401f8f1e007400f8ca50f6a0e4433581a3066a0c7a00cc019009f02a41db4019809e00644e5813f13c20d4c4eb413f98060dac4e38967011625ec1f2826704f90136111808a8033006415a894a80330064164804d0f8225aa026c2c900321d443e083d11806007c02689e713161c5c1e9898112a60a5409f957706be3d84ada95d712ee26ec18186131366268c1d2819c85930b2410c898b12d60f4c1b589808593259c00c898707a627841b5897a80330064027c9a1011618cc17e401987a2300c0368071003226444c58b63009e1de416786b106020b22027c0d31319006600c82d30e1e013c4b789f107a60dac4c1404f85aa300c027804b01a6434c8a394e7079227a44b68999137a26ac176864105521bac1c189e485ab01b4038883e85a70be44f7401980320b3e3bc833d2af6275a00cc07118061de435883d100da013c0258301059e0b244f5896912ba0f4c17a897d00320a5409f94e721a60f5c43442c9809e012c34882c92aea250c1998940859f0f444f7895304460f2420242c98d2201445618f9b0e663d3213ec051009e012c13e42c38bf600ea15ac04b009a088c1ee8193040d09f66fc8f2509b23c9a0e0c203038109a63ba867883bb076467181dc84ab18a45d042178c0218ac16141fd8172182c2188ab2833b0aa412a419b8a5611dc8ae4197a32602e49609377033a0b4a045c08b01530f241fc408b910202a419e819b032e290c50b8a49011628ac52286e903fa0dd450f41fd8076292418391f7002e217c0fe873f1479066e50b80a9067a022c51583d306d628920cbc8810e3e47d4440871f0152022c5158a1714921e2c3da8197143e0e948fb885f20d624ac1f1833d007629245128b6714822dcc0fe82691479065e0548375067902a6524808b1456291404c8a1f032e18040cd84531aa628942988a49125e55bc09780390ace285c8af803d14861c7c054419b86d60f0a0cbca450132287c045819706d624ba0cbca49145629145128453147e29241d28a450dd21e2c50b8327007a0aa486e87111006290c497886110be45f48bc8a410c7e15f457885cb055e18b2045c217129609f41dd808b2af629141fe8197036224bc1648404832f085c0cd894b032e09f41dd808b2af629141fe9361005e461c3a69319033e291452487bd0f82292c1678437227241dc2cf427d856a287c5038217033e28fc0c0808b076209f40698a490eba0ea452283fd26c20b5422987b720e2184c607881f065e44dc7dd8a3085ab034c52482cf08a509f6522827d07850ad615a808a842f022c10b82b58132291210bc08b042e56fc524427d81a60d9a10bc795042e0c6c7e34217943e281c1d4875d04fa28fc3c4808b0762486c97a8a25142e0c1416a8219042e290412f863f048a3abc15a85f30b9a0eb4428887306621ddc08f898f14790eb641e89d914890ad61828ae0842f022c13e83b1140e285c15192f524361bdc3ca8a1f147e252c10b8a311006470c49482b5148631ac18dc3fd14890b565038a170546486c51292f50dee1e5450f8a3f12960c6c52082171462200c8e18929056a290c16a8c6a86370c141d487890c7e193c1228ae10636097c4268eaf0b9a271216ac3df08a109f6045894b072d022e01d82d504fa0ec40458a4485ab0cf45258a4501a60b52045c2d51496292401d83df0f6a0eb43db9071242e1c8c80e8a1f0c26290c0cf8a33144a0c143208775011628fa1feca4907be114a1fcd04b05f50fce089919a867705dc305813c841f197c19d820f034a10421cfc10b073e05621f6cce1024d0fae27c915e87cf0d049b143cfa60248e21e6c5070dbd0efe0b1923c877b021440943b382d611c482b439f8b1a05d21cec0db0ed90a3e0b3828e86df4a0ca62409381264a6a12bc4eb22bd055e54d815704670d542c6811c839f0eec0e7904f055a23ec11982ad04ad073e82783bb01721c141ce82ad24aa0dbc0e7839f033600bc21684cb04ae1d349bb84ed07d90e7e82783f71f8d0e7618e819722690e5e3008c42870b182c21a43778bf6473a1b1c6f50d26) (ReplayFast.packedGroup 6 0x28e451b814129360f5a059c0a7193a0d140598d050522087a059c1611902016402a80650c8a190c320826d105e20c43f980b318ba07840c2ccbb02121f240c1c085029f06fc61d40b382c232040598123811204860d58cba81a7092c67740b380be016402a86450c8650dc3e48d2d0212078c65d40a7868a017c03286450c82029c0ef81e903ce32ec6968c5d01120d6c682826d224e50da053c34500b2015403286450c8619040538c5d01a6040c0898cbb01121f2441780b281a70d1403380650c8a190c320934725f215c46998447111220d4059c26d0145029e03380650c861904077814f268e4be42b88d33088e222441a80a101470d6c68240a18c8a19041368345019a008c851409786b64bf4b1440878fca0ed2029c5472531007e0d080b28027004c54f808701a6007c0298ae9184d014e54f8b1b003e025c043836b054a2b84182872f1691007e04b8b1b153e1bcc00f8bcb0a561e242e380a107520a948e186891252249c490883d117a43dc15086c50546014c2ea8abb15ce0604345905b15ca2ae41578ad124020de2050c231010d025e04380d3179617dc6094013803e004c0e78b6a810f0bec60882fb1636007c5e5852b002618fc3c485c716de309c10c8ae7039e1bbc2fb8aa5054a0a8c8e18689212624a44938c21139222b44df8bb516924804829954b17c6025c21e401f9636021c5e582fb18262a7c2fb801e810f0f1c6098b1b181a2f2c3778307074a193c58f85f70f3e24847e580870302249c42788a7125223640098a4b01720f1c382852b078a088c0e9811f0aa20cc420c8653047a540c16c873909960bbc388850b0e69021ea8b8052803f0c1c570401397963cec0918013003e2c6c29585f50ec2107c0508087240e1532043c3bb055a0f1c2fa841f0de211dc29582b70d121d8431f878911522294867889129b222f4909920f094e1b24a66823d0486027c04280e503020b64051913525ea1f9c1818315110a21c48028683014e021c34587751691021e37884770bea107c253846f184a55ac34f401380262daa00fc12302422e6a009c12301422c6c3b085c70026194400f8921010e2dec1e38b9d17020e943cf4087803e2484452888d0142004c3298b1b0486194401a830702460adc3b0864f08ee08b45e5852b0bea483c53383af0a9a129c072832908e2060c3eb908f27b2028c0438fc883070f1c4fa401f97962c6c050812300262e3423b88bd0ca608fc3288035060e0adc3b0864f0c7e1e2429585f511c253344388183030a061c12e85830af21f7c00f854d1152229c4488927241e08b407293d913ea551212ec187163602840918013171a22f4a66818503060c1c3b0863f0f1214ac43888e10bea11dc329823f0ca200d415b864f04ba007c2a6846f1152229c4488927241e08b407293d913ea1f9c43787cb0fbe1354337844884bb2c6c0508307002619443298b8d117a23843b0863f0f1214ac43881870bea11dc327877b04ba129c448892904dd097605084711636004c12180350ec2193c12e83af114e249c137c22d182509762d888b11196187c28883b6830f0f1c091401380260aa455f818700261b1435d8b1b060e048c15b80a10ec209745e5425f8f9a4f8212ec63f0f1214ac20f85f5140a484c51d95e910e20e4446e85790ef6224c45584a7075e03941c1830c8027004c295803a80272c6c18387610c7e1e240c3801310e1061e0918b1b11aa061c9098bca845b17e41d28362830f2dec06383c71739031e18383a521d9004e58d8123030e028431f878908ee1bc447a8bcb083e17d49098a3b2bd2004c46e84710af2224c25380e50e4e136c0634187860e1d842e38b7b078e2e743778b81074a506c3cf412381422c6c3b0863f0f12061c5e5852b04ba26744cd8a8316a21bcc122830707460a9c17c832d21ee57f4165828b0612097c05281230fce0cc41ed883110a221340c190cf1f9621c432c932108361f2c116834b05ca09ba196c3a3060e09143b0832c86130a9c1d18307048a1bcc3b087db0fce0c2419682ca84df19c4137430984be029217cc6971735097e1d1808508f60e2a12ecbcb16362a7c12e960105f1061e58d864f0b8e2e3424483b1075a184454f824504ba2f441d4818684bb22ec60941879e12097c97a8181070904861e3865481432e340c38b1b0ec218fc3c48477179614ac611841f0bea29344bc900f0852235446e88bd115653345338085024202842bb8579081621c4183830913b656ea050cb1b030e2f2c17187890a5629344bc85f508521d8423b80a101ca11b480788d5117a533446e88ab14ce0ebc12e85b1117223f43e143b793b6533a12ec41f0dce22ec3e08fe927b2026c3f3857904b9061e5e5818717190a9681091c2830f14ac58d87610c7e1e2423b841f0bea1bc45268979201e10a405088d511ba11b445e88ab299a299c1d780850242276c15288b7102a2b8c2bc90d7030d0a96072803111421fa428b80a309b6135447a840b054a1f321d7c52b0bea107c53381690a990e2e29582a7060e0f6c1c5886110c6433c3e98fb50a96176a1d6c5f50075025e309809707f50e5e39095ec87231d7c888854c870b00ec5ff8a0517190e0e94988b286d3043c09e4197821e554a00cc019032d04ae00c812a839f00640e7436780320e5a1afc01907090b4600c82d08167)) (q (ReplayFast.packedGroup 6 0x3c693f867d046a43fc094407d8c8a19040a0402380de345406e8cd501ce0154322864100f601f413f802301e235240a68d050436205c416814184d60b941738d2d03fe3172078c27f08e203c4000c0e700aa1914320800118ba07fc69682e504d602fe419821a8003011c322864105ce09ac41688310f9e1fcc00080be804709fc03e807b01ba33540378d1500121914321902302aa2a6c65d80230206320401982ed179a35246828471008e033464d8c5d025702243e340dd80de345400480550c8a190c0b78c5700be03f413f8cbb0256466c54d80230206320401982ed179a35246828471008e033462e80dd01123eaa095c00900be32ec13f806f1a2a03de322864103d2079c6968c5d01ba0ba49fb87f3106209ac078c2911a0901be037829b0281029e07f832e80ef1914321815902061f1c550406f853601dc69b805501f603c407b8cd518ba30ec0538d3b08da01bc1ab40a782e2002461480a701a732042b1839e814f00c4041804302e2002402a8c290c8a190c32085d91a8650a42c88cbb02b2041c0c6802b04be34cc22c854326d20fac983406f853634dc004806f1a0a0fdc6968275235641c49b08cea814740342a188f880df00246148281050a33bc6a4865f252a01bc640810b069e051491d406f81ee30ec0788c5d01f6335402a8c29064a350c05381c11a59002602a835b1a0a05c41ac8d2d014634bc004827f0506345403780fb01e203dc66a8c5d1876029e17586fa8013029c640803302e20d6c6828047001234ec1a280550c8a190c320826d106e20b441a888b01a60a5c0958d15028234dc23692e90fb230ec06b80e901be2ef466a8c5d1a66079c92c84d30889050607f80768257034c14b83450c8a19041ad8d0504da20b440b80a7190200cc02380091a7601547408d3718ae01dc66a80f91e3e30ea069c3450c8a19041ad8d0504da20bc41280a31a5e05c40048d3b0c7e33bc24c82b701a611b42388d371a9201fc14f8d1502f60b0461d400b904a423c31f83b9292230ec248800a81a70d14322864106b63414136863f014e20dc4788835190200cc0518d2f02e2011c0048d3b00aa1f6406b82ed1a921df434e40a7814634bc1aa835b1a0a0d1461486450c8218fc08581a5201a48ec1908cef050249ba051c3591a5a05c41ad8d05001234ec1a286450c86190431f8469014e320408580a305020a141418cef1a92345491d8543084a21f441a827105d62e3c62e40a7801234ec23483591a5a0d6c682834500aa1914320854900ca21f443f8835100a09b4138828305d6345462e80f11cea029a05ec46900c9028e1a286450c820d6c682826d105e21dc4168047001234ec02a86430c7e00dc23487cf084a151469f81c3039a33540708c3a80cb190c31f8549084900260518065001230a41198285015f526c6a4406580ca00246ca4065815e0d14322864106b6341413688371116019432185710b22054c2c98d431a66520c2258d3709a6137c62e925904b6074a057c3450c8a19041ad8d0504da20dc4458643015e15c42c881530b26350c6999483089634dc26984df21de3172057c3450c8a19041ad8d0504da20bc0238065190200cc32188491976041c3e4808101124bec62e4009985202bc05e8cd50a8601946408173068a1914320863f1a5e0d6c0048d0501a609b441787fd10ee4a8c4a4810325f234ca004c0bd19aa150c0328c8102e60d1432286430c8218fc1ac835b1a5a3414069826d105e20c43fe88770fe6510495184251976002403181f3286e3172069c0550c8618fc13f80690506109468a887705aa20641da8d36817b150c61480d310fe02f2069c54300ca3204614880501a632ec119884881a7015494040bd80ce34bc057c555015d029e9408cba8143190c32085710b2634cc2328446812f0a0c1428d15059e3522033c6430c7e109c42e849124f634da032cc2902ae0d540a980bd06ca0d2202acc290c8a1904032805519aa059c0b58163190234ec64e8067068a0d541ad80bd1a0a49b4059406780aa33540b18c9d02ce3204085816b1a76019c0af8c290c86190431f834f073e4dac2b885430ac634cca518d2e80ab029c02a805f193a05840d58c8080bf077c1f9405989be0f3a02accbb00be32040b08c9d02d234ec053815f1852015409a82210255015665d805f1902058464e81691a76041c02c805500ca19143218141187603d406988eb105a1f1c0448c5d03ce025c0508d0481a7029c1468d4900ce0194320863f01a505060538cbb00be32040b48d3b051a3524083805900aa019c03286450c86190431f80850f9223b4069c69d0d361de40698ba480bf029c02f805900aa30a43228643038606fc69f8c3b010a050464e8165021234ec3e387e328b214e4697414184462a6a069c29b2ac502ce322863f01a5029e02f80650c8a19041a280a71a7605a40b28c81193a06ac085835506b632ec682826d105e423c05940d386420d0406940b39852070c0df8d3f187602140529459092234bc0d2917b02e9029e1a2805900aa019432286430c82029c64e8161190202cc682826d105e06ac0c240b38166029c64e816119020d1402f805900aa30a432286430c7e0a440e181ab037e34fc65d8c3b021202143e387cd0fc6203440a93d928b202940a48189056e34bc24885f90ae217d41f385630b4e) (q (ReplayFast.packedGroup 6 0x3ec07780f500d6345462e8c3b012e0a1c96e80831a0a33bc15b87c707ce04146404049804634dc0be804710ea1cdc01b8001193a190c32080491a66534c2228d4309a61364002922918b9012643f8001193a011402a8bbd04fe01ac075813f1a29008e0be887d008e00442a188cf0c8218fc07e80210b8a09fc3bc869d0045011e233846b1a6e008e1a98d48802321fc4028001193a004494c8c80802321d401b80098002327402286450c8606fc0d58c3b1976021408487c6800b000464e80450c8a190c0f281ef19763174084812a80030154321863f0012000469780111902042c1a78571004634cc9b58d3b08d200149b28424800b0044640810b0012008c699936b1a7600140008d2f0a8a010e0e18d3e80470014004801119022a6c0f38c5d069e15c40118d4300be32ec0008d2f0c86117c02c80d9029d0046004800500be32ec0008d2f006e19143218107008e079c62e804301121f1c43a80bd1a76019c2a18755000234bc32180370012001402f8cbb020e011c0f38c5d0086191404487c710ea02f469d8011111619042b8859304c234ca023c009000a017c65d8107000234bc02a8641245615c4023888304c234cc2c98d3b0a924b2405e40478012001402f8cbb020e000469780370c8a190c43b80bd1a76164c0338d330a96012469f87c9010a071c61d4023800a05bc0008d2f001219040f5815b153648ac4ba8d33190215c469d84630196508c03240058012011c65d802319020d3c0378571000a34ca011c08b008e32ec0f98c5d000234bc0118d3b08d2335402a806510ee20641094047800234bc0118d3b08d233540238c810a9201949619440808f000469780231a7611a400480550c820d3c2b8804700df335403780e701d234540538d3680df00241a78571000234bc0118d3b08d2335461480a3066e0542023cae31a6622c439b80ca804705cc00480231aaa32ec66a834f1902056408180290056022c0008d2f006e01540378d3317f6134c1ce8c5d296e032469b802108ce03a413f9057008e58a4682406f80aa18fc1f685430b7d008e0458cd5000234bc32186410c7e15c42c885931a8634cc22f80cb110621bc43b87f3119a108c24880051976008c62e81ff1a5a01bc3d6861e80df34cc26984d529de34da011c0db072500160008d2f08be1904065886f0116335402a81f321223172000c005001200048cd8115245630a429d811c800301bc68a805519aa07c400280011a6e00243218887004646bc4ba85710b26350ca418d328047221c0048005000234dc32186411a7611b40118d33088e15c499f4023800234dc69d846d1142008c0048005153601bc68a80730ae2457c269891080e734ec6408cbb020e43ec4928d3f0a86524426181d28047002489c800580de34540008d3701d6002402a800500be07cc0fa81f719aa31746968d4305d24274062400580de34540008d3701d6015465d80051a8607ac100820319aa3174696909d112d001665d80011a6e001469d846d00de345400480551852008c699807303d2079c6968c5d05d21374062820b0fe6124445a94910a8616ac2b8824080e732ec0118d33000234dc0028d3b08da01bc68a80eb0012015466a807303fe317414784dd01123204060834f0fe615c44a74073881a34dc2368d1501d6015469683010436206c45a8ae30ae2457c15f8cea8047000469b80051a7611b402a86431c4215dc39b88b115c500160048c2902e6008c65d800501a5008e0008d3700de345400486432852044c4e98c1d03e6350c9b58d2d0ae2317469982e929064bfc03a40058066008c66a817300de34540008d3701d601540838073000a02240428c5d18760c8c13f905727d211842a186a91a6501ce083802319aa00cc0b9806f1a2a000469b80eb00120154322864300e631741da93e9102e150c3e38049008e34cc6828bfb0d5203241144073800234dc0378d1500aa0a3c1a18d43040634b2011c0011a6e01bc68a80090c8a190c320805f03d207ac0f38cbb1a5a350c62e818d05d2010c0448d33018a4dac3f8810302161f240198c80800301bc68a80091852000469d802319aa315c02f827f197603dc09a4023800234ec0048c29026a000469d8173001230a406980231a6601240378d1501ce000469d8173001201540198215102e1cdc41680730a8650fc6a1807d02b2355403b802b197632d40428c3a80fb05cc32186410ae20284223844b1a9201a426f807d18ba34141498a6a80e7015410a88190ffa205c39b81730012190c32093e92882040c65d8159285207cc2b88d4318ba137c2254023800234ec0048c2926d601cc08b811523b9000606e8023017e00040b880f0802b190c3208463002903c60048a9b0042408c07c81d2817f00cc0188c81187605b407c8020800300046a4847100de3454145802301ba335407381411a66103405f814b004203cc62e8043076502fe02a94b718ba010c82b400181ba33540378d15001230a405f80011a0a03c4699812902820a1c677817103960742094cc29006600d40948c8119de00b4107858a82830124073800900aa190c32090550f9e207439b84470ae20d3c7828c80825300d40188cef10ce30ea078c40d0cf64b9c07840018506000205fc06f1a2a037466a80e700120154614806908c634cc206867b25ce03c468280bf00f9) (ReplayFast.packedGroup 6 0x13e4a2184c5208207e202fc00519aa34dc02a81b3036e30ec69f80872989011e0028cd50002327465d8d3701d200dc69d80111a5e011c2f993b50ae231940eb40499a6e001466a8055076a205c39b86430c82118403b8444808f001466a8d37002234bc01b8d3b1a7e157c0358400800b004469780371a7634dc0008c9d008a0154322864302fa011c65d8109000a30ec01880e5010a1f243e387fb0fc6017c62e80ef004209fc02487d719021184a4492811a2234ca02fc001193a042403740498c8619140008c9d008e32ec0848005187600c402280850f9234dc072805500f609fc3eb82c908de3522002c005037e3202002c0111a5e00dc69d81c71a7e0b4c07a8001193a011c65d8109008a015432286430066017c2a1812704be1fec40280810112232462e80490ae200146a185850bfa34cc24891f901760f2c055400581ea0014066405f802234bc0e38d3f008e017c207843b22f653942f790a480bf00cc0088d2f006e34ec0e38d3f05a609fc07a8047197605f469b8001193a011402a86410c7e1314259805f00ea01f43aa85c50c36163c3bc87a71cfa45dc19f8685261a139c6a48d1505e64e6203ec001193a01546a185c9120e54a44078c5d10da187403bc4d32555017e03a80498002500c64e4047808e00dc69d80111a5e017c2af8d3f0a86000464e81ab1902041469b805506de012202fc0371a76017c03ac5710ea9017e0008c9d002234bc0d58c81020a00cc69b80450c8a190c48388090f9206c402f8d3326ce524437e81ad187653fc04194df18b9017e3218641057101264298c5c808f06b461d4037806e335469b80491902000464e804702120482023cd37006e33540248c8100be317402380750356060c65d4047800232742bd80471a8501d60008c9d008a191432184e3101201d43e4405f9a6e00dc66a80491902017c03780758062053a037c0df002234bc0008c9d008a015432286430f92018440484d309b2050c699857122bd017e0248123190101260088d2f000232740228033020a017c6a180490ae215fc0238d3318ba457c06f84d300c2020c0448c3b035a32ea030c6450c862eaa024c001193a11b4024405f80023274082846d002234bc32186410af64ee44838caf0456150c4068d3329222284248850d18ba1df49508d48806f34dc2368001193a03a401b8c8100be350c2bd806080bf00446978001193a017c61d80610afe34cc03785430a8e52442618d3e80df0004a438c9c80c3000464e8049920e0124407405f800232740828033008a01543228643042a205c40387c7120e020c0238c5c809301540304047802234bc0008c9d0ae215fc9fe8d32806f00dc69b40438c8619042bf8446806f03a42368037008600ec1718219012a00446978001193a30a42b8857f1a664d9c93394a10cc20ce2021c08b042216940088d2f000232742a1856511f215c42bf800d1a6618cc8af403781d211b40008c9d1a8615ec04a40118c8618fc00880431a7611a405e8423190201bc0218d3b0c7e190c0088469084a151469f80bd1902000464e8641036e32ec0848047006e34ca023d2df0a0e012201bc0470022010c69d80bd1902190c31f84690846124421285451a7e070c66a8001193a06dc65d8109006e011402a864503da0e5462e851f18760e2404480ff0f921f1c68a87f10fae1f8c24782f113d9011e00880431a7602f464086430c7e11a42118491084a151469f81c319aa000464e81b71976042432084d3008234cc0f684eb18ba350c2bd924c80870044321863f00be34dc0218cd5008e108c248927a808f011c021c0431902017c69b80370002327402280550c7e05fc1958d1b1a2a1de43c080e71a921cbc235841680d7000464e80e90ae24ed202fc6430c7e00442338423093a30ec0218c8110ba152c69f805f038e335202fc17f0c8618fc008885d0a86017c9478d4880bf03a4321863f0022119c211849d1876010c640885d0a9634fc01b8001193a011402a864100be1de49cc827f050a0a2c1448d051a2a33bc5b6931e80bf03a40bf8001193a011402a81bb1976017c3fe92b306423c1440b881b100e1f6c1df827f068a0dfa02fc8191e09010e00880370c8618fc02f8d4908d6108c0218cd500de000464e804500aa190431f832b1a2a0a2c073806b11e201ce397869a808718fc321801100be35242358423037e30ec250804280cf06dc65d405f80ce34dc321863f0022017c21181790f0209249ea80f91a7e128461d40678c7e190c008805f00ce108a037cd3700cf127424d8c3b039a34fa02fc06908ce117c69b80231a65011e0238cd48047008c4608c5c804705e403f8d150592191432080f91876008c68282e7058a09aa011c67d257900460088cd5004634ec02f801119aa21dc40c80011f723272032c6430c821364222405f81ce03a468a832b1a6d0166614828305160a1c6828d4919de0a34117949b066a013c08e40238022335443f8805000232740118c81020a152495140498afe0982011c03710ea004466a80231976004466a8877103201540d98ffd1875008e4038001193a011432286430dbe04242ab857f0f8e350c69980810112021462e8c3b09f603b4068401190ea00dc00880231a7615240048c808047011c43c87e710fe21d401b8001193a011402a86450c86008c69b804901ae)))) (q (q (ReplayFast.packedGroup 6 0x2da41548b19060e01943ab866d0cee347c31186c921d608f4a27829f0cc90196032806781523044b0d892e80cb02a43e08bfd0dce2c643ab8c1116d21e2c18380651ec2188c30987230e3e2eb4602876700ce5354a7c8bed17ba006e23c852d0035019e054892e80cb02a43e08bfd16322da41838c111a3e0eac1e989df180a030c83840638c7e1bb436387e10e5e23448fe406180da53ea02fc0fd004101760c8950480b702a4725405982fe1e042e140578736068436c82b318c2056202ac0430007000c82840538dc20acc15882fc8097067c0d1404983260762023c39b23c62842022c6c90c45010e21886fd20a24b342674035a6c600d2020c4410e3a25ca01bc481031616ec892403588aa1a1a019c63f0eba0c1c3c5852910e2031a018c58104d100b63c581a680571eac2894023a37e008a012c02d072d008e91682b4802b16ec010401182362cf2005cc070f7a3012004c0b906bd001654f87bd1539000e28d80208003000464e8009190204140058d3b0062138c40480111a5e0014320800309a60104699802b271a30ea001c6430c8a000464e80091902041400180450f921ff40058d3b002234bc00284c11876014c0418d3f18ba12d4a77400b801200140128023002a317400580111a5e09e4a7740258046005462e80331a66002c61d80111a5e00140008c9d00aa5154a6f90ef096a32ec0f78d3f077a350a011c005002a31740198d33000232740048c810c86190426984f11a861614225888b101e241a00ac6430c8a000464e8009190204140018045001630ec04187c910121fc43e380331a66001402a8023120e4f944f68571087e0d142a9827f04ca341413a802500b20052011c001193a00246408105000601140058023187500ce0058c3b000232740048c81020a000c0088d2f008a1914321840d005611542b8803318ba020c8424033806a0044697840d001630ec002802b08aa15c4079851f092200ca01ac00b1876001401580e1150e3352019c0091902000464e8055120e18bc4048b1d211e3354a4494df197500ae0008c9d001232040828003000a011426984ef18ba008e06c808300c1002e0028011271a34ba004c0111a5e001400581790ac6002461d84b901f232d421d8021005650c4a4782c9239100260058005001200561958d14801300cc03180111a5e002c2b180030002327400a8d4908ca34cca48849100461f8c847800910322c7466a4023800a0294a61808518ba024c65d401580461fdc00a82c8804700cc03180050002327416480fd19aa00d440b8fb8802b002c00a8005004634cc0798c5d002234bc614947313da137c17482e71a8634b46828c650b1204741ae8902806b00140088d2f002a002c16480f318ba020c41585630006000464e80450c8a190c3e381030166523a019c0150016000c0088d2f000a000464e804500aa190c32080330e6e00d468a80e30fb2233c01b8d49004634cc0358446806f0054320863f00e500d6005832b000900ce00a800b000600446978001193a011402a86410c7e23ac3e780e101c6335468a82cf089e35243bc869c802b0044697800b0ac605e4002827f05aa345414582871a9233bc32f88e4801700140088d2f0002327469d8031002a30ec0058d3f27f234cc23180430386222c66a880f0dbe019a00ac033006200140088d2f000232741dc81bf036634cc66a8cbb08c60f34021400b8be600cc002809f001633bc14b817724760434a4b81d8801700140058287014e3452005c03100aa002c6a48471002a22dca5a40158006000464e804500aa415465980d7065e3452005c0330062000c0088d2f000a000464e804500aa05dc1a982c900fe335406b8d15002a0854699800b103100ce01880111a5e000464e80550c8a18fc2a18035187600dc66a80e1006623e40a382151a6601a423883451032206c317840d1a92209445a8491287616a4677877904960c841b64037806a30ec09080310006000464e80450c8a190c08480850f92202427140358a8600c40008c9d036632ec01a81bf19a900c62b88030806b4ed403180ce8067118c7378042806300140088d2f0002012464e4003800a00446978001193a00cc01a803100b6017402b8c8119de30ec01b8d3b008e150c0018571009315ec2bf8d4304ae34ca023c0111a5e00140198c81006a33bc0188c3b01f22cfc025403781f205e42b18b3f004100160088d2f0002327402a8c290c8218fc69b80371a76001466a80e9008e00cc01a803100b632046778c3b02f2158c0d98cbb276a0ed42b8881b0b8222143bc84031a92083c0e440479a6e001466a80e9006e34ec0088d2f0002327402a864300be350c0238c81020a4fa410a8543102e207439b8807114209ec9d48d330ae20192023cd37000a33540248c3b008e004469780371a76000464e81b71a7e1ea4035c57118c9017e02f804703f6022a024cd37000a335402380111a5e017c01b8d3b036632040008c9d020a03a402a83b527d2205c40e8543100e22849d48571009234cc032d15f2922134c2489541015d017e0238d370002327462e805f1902041403780831876000464e8105000a335462e8d3701d2004469780371a76015461483b527d2205c40c85430e6e201c3fe93a9024a15c419080651a6601ac2de406588c20192035d15f1f6e52449b392671fea) (q (ReplayFast.packedGroup 6 0x3bc007805917d1003e5f4804f00ba016c92b80f5181a01d400783d517b2033404e86b915310176111804f17d2005c1e280ef002b065427a8601291651ec069943303b2017436786e1091616ec09880b500c20b6c017824d002901d65f4808b243e016c02f86012add003e0078be880df02ec377808d00062fe202fc0170075003e007808a80b7005c07740598782180409d9432801f2cf400780590431003e1f0801700de003c0774059817655dcad94051832a0b42027c3e5001d005e00b8543067a003c00b83e50115005e606805116ca013c05d875b11b62c541d2830700b22cf444f83d50ee22a6448c85270a562fa402d8ad907de005caf9808c80b714ac5f483c500a22d9405d83a5009e3d74302808d06e101662a1836b067901462a182370115013e05d85f717d217ec5c387910be6150c19e8375011601340ca8197003a02dc0ea40378d461994a5086c90d0100d63b7823a80532a1c2664003a1ea01d400184310c1601642b74003805211f47dd90f50532182c09b80028053014403a8029009e3eec87a82990d62016c38f8034805301d401b80d7005201460988fbb04a202c2021c3df001d00a60288fbb21ea0a640278259005201d4218805906760b240bb8043016e1b5c268805f268601561d8800c80a3013c05d80510e0e0e941d38a6480a33eec87a8299009e4d8c01b80750862124430581370086008436b80b709a2017c03f80f300a218d4aec863680a301440da8111011501467068dc9015a0462027c60b1f76094c87a829908621bf402a93130ade1d1c29a804f00a2414426780f9011e005401090391fd601e202acfbb04a643d414c81330272014402a407580ea1e4c061830f0289030e03a87930a5e43d47dd912d04fa16d481c8d7123b901d629780748163014430581fd008501d637e8fbb21ea10c4305912d05320e3c2db813b004202dc26786cd090611fc0de8074812b0d9c11b40538d4645bca58820522be4d8c334404983260684029404180163002015c02b014d00e60658ad880370dec0bf804d032601241d882070a9e1012007c039016203dc838801b001e2f645678bd706ea2c3401e836b1665006e01c80b10f6a1c8c8388ac117522e9c1ba8b01007a0dac597400f807202c41c080f70f6a1c8c36b87b70c2641c402086e906ea006c0078ad7074a022ca6a836b01ca2f9c3bb832721ba14b42f980c3019e217c2f5804317ed006e020837500721ba4058878b0f6e184c04a8ab1060e1d7400d80fd15a5006e3b9801a812b03dc020837500721ba4058878b07021ed439187b70c2641c4154934508f2022ca6a836b01ca00f45874041811641c46008ad9007202c43da87090f6e184ca6a8be901c6477a01cc36b012601a405880f701fa56c41b590710f6a1c8c05d803923560dd4111878b0e121edc30987ab0ef20f4c05080b3012a02ac3e180af0a5a11e4133893b04e601047948ecd116a1d8c2ac40fd81fa1eda058c7b701fa03dcad880b12c36028a058c7b7016203f6315808a816303dc3da87230f6e184c83895b12c361e1455d8b6316b22d945a98b5b0dd211e411180b1268a230c15195ad215a4d4c53a85f306222d3207dc0ab238a01a207bc7b70c62022a043c0bd010e091404240e596762cdc0348aed16662cbc55a80e5165103d65b5818f014503c605180a707aa01a2015c02b043103be1048bce8097184c02583fa81db2f7c3de80a081d70ccc5d240e9a67a24d4284408381060772039c63f00e5039e1a3915f22dd02463908b8880931e4c10e402787ba007c01393610342064c0dc804903ae0e6c09e94fb0fda158c04840e58e2e038e1d2875d060e0672070c11d26da459c334406f832a01ba06fc3b107ba3f1490a40ddac4e0e6c1cc86d905660c7418a8c6081b70c541cc405380a60e6a06ccb8d0586029a06bcbe902ba2f6206ac0051531027604e8ba881a718ac312800c81a31c5c3ba944681531e148e8400b8152002a067c0a91a9900160548004802302a400840cd815221aa04ec0a9013900ae054802a819702a439c40c98152046a062c0a92171030e0548e7c818302a45fa40bf81522ff205ec0a9183d02ee0548c0a816702a45f640af81522c62055c0a91809029e0548c12814b02a45a540a381522da2050c0a917b9025e0548b8a812b02a45d6409381522b72044c0a91849021e0548aa8810b02a4593408381521842040c0a9153901f6054886480f709143b083e880ef1b141704075821e517c08e40738a521d7c0164071852a56540cf85df00e100de2ff803680df18040978319062e0352034c0a91681019e0ca947a806b3eeca8d803480cb0914468884f092900661e28018807f00fc10c40638f0a11d44628376808b0a9c031403f81521a3c04c8069015201943e0803f153a1bfc03382ef281201bc054804480cf01943e080a9007e2a7437f83ab00ce2da4608807307ee0bfc8388c0516420c6c68f407380ca02a4a048069008a01be2028225044e0082022c0c3182100fe03480a907561f040338b6905521c4458c83070d1e01943ab8c11056e1bb41d182f5000243ac11e8fbb1716011403583e31a3e411c01f82d70a4a124c79c406b809a1012022c3f70ea60a6c838837f008a513a034c0a90f8230440348c0507e241c2034c0a907561f041e28a9d05ea1bb460883a100ce) (ReplayFast.packedGroup 6 0x50cc00688a5023e125a00cc001002a00ec3af801b0586006402e401b809e000400780150076008400e86c50dce001c31f80ed019a0dac29480610192032c42287770036093a010c419083e50e402e401d802a007400cd193063e006200ac3c50116088c00a401d80ba00ec027800f000e1e2c000863f01da03342948307003a029c3b7803510e6223c8678054803b1b9c1d28b731fd2237c494401b809e003c003878b000218fc05380a1015e1dbc294830701360af2007c0070a6e022caf9805d2b2617cc0ca903108e6487c01d8001083e0cf4028800300360f14312822307020df41bd800f248a40340e980b50041006e02780010c9e016c38680170f7a0e0403e878b000201140404017809e0332005d4190101001e00380950115001e02780f4800300041b5804f0a0a001a000c039000e0dd400d80030f7a013c00583c516862c6c3ae802317be005c5f7852d003a2dac1d28001005a217c03091f715bd005e027802317be2c6c00583c5000600a40158205175e14741898c070882005c5b583a508b63da200bc04f002e1c94814402b809e2d0c58d800b00062b7c0488c07007a022c04a8b6a8053002c014808a8047002c0118047009e008c00586ff000600ac00b83672b5e40a415d87248057013c29b879116362d0c1e28b6b074a00ac2f980d92b2618844c789f90a3a0c4c12383f71eb100ae02786e90ab5008e0278b1b1686002c00186e90ef200ac00e855b16d500767e2808a8017013c00186e90ef2002c00e805716362a7c1d48023004e0ec456f80010e220a8c0188bef0056470c494883d1086325c163953500ba08f460382df006d00c602783b100020aac0cf83671f7a017401d8063175d008e027805716362a7c00e83050eba002c3bc8b6b004604042f9802b2b26022a015c04f17de03142fb82df0075008e0278cea803b013c008400b809e000c06480030f7a013c58d8a9f0eba0c1400e80230d46510c9b18037297a40b4005802b00ce022a015c04f16d6031467581008017002c0454023809e2f7c3bb8b1b060a2a7c0018c0700462dac0138adf2a6a099c4208857204a02a401883508047013c0018c0705ba2c6a00ec04f17be000c5d780230d92014c00e4023809e000c5d78bdf01ce0076603804f00c22b7ca9a902712e5006e001804f17fe1ef4003c0bf000e0d841ba802a80170ec41ee81930035001e027807100d2024c001803f000e029c0058049012202ac13383c500c202bc18287710e1a0df407d86890e5e0d349b68b2110ae03d44998793039e3f143d781af0096184c011400b809e001c049807100c2000c01f80af00d20c1405387710e1a0bd415180d110b2002c1318198800f013c049807100c2000c0578069060a029c3b8870d003a020417a82a3009e00fc1bd80d110b2002c13186a322de52c43c186c90daa0d1c332915f22ce001a00ec01d009e024c0388061000600fc0578069060a022c7e280a306fa0aa40368277171202ac07d872f01a1007600e800280e310bc02780a70f7e000a015c04f005501be7e580c6809f013c001406b80e6217a00ec03f016a0072030c02719d50156375841f201e1cb42534029abaa464ca1c80b9090218143c881952be60954208802900f2066c02a400f86f60dac2da80eb051a02d417f81dd05b2020c3c885370352003a027c04f01150176001808b00ba013e027803e80bb01745c6405f86ea00e202ec09700af1ef400140498f7a0202013c02700830dac01c40278762000c1e8936100ba3f1c8f1812d0092009c1e89361008201747e391e300860e6c36c86d10cca017c802868300ae02940448085017a021c3b0865680af0f640344049809a01741e88fc723c6022c202802fa6c20e6c1598399063a00bc3688753053a2e3c64a820703a6015c80696190d59009e1e893610082013402e8fc723c6022c021839b0db21b443c9805f200a1d4c747806100d64a145c7829d004e081c1068c9503a2074c2cc900d0aca0122035c6830cca07143de8c0716362d0c9d78bfe80c329c41ec8a9e80bf0f44035405d8326022a004c04d0c1602e44aa81370262002202dc0a716362a7c44e8bfe80b30264001405586d20752023d5e70031010e00180cb0083000c021803e807300fc0014023ab9a168a00dc0db0045005e1dd8070801f03841b940038006003c0454009878a0022007c0170176088ca7c850501de303c1bd837d001e0f740c983b101be3f14202839b01ba011c54780270da21ab40e985650cd5003ea7c801701de02ec282836b002214040668305181e1a2429785b50072003c07a83d3074a242460691c520d61dc402089390e324cdc5d440038116000c5c38bd90036303405d800f0bf214b430b908b0fa624dc3dd82190ede0dac59e805523fe1eba02ac3d915b1006e05d800f00062e1c2fc8bd92bae2ea402783e5043241c411c8c008007003c5ec80170076171c0018bf90036575c06b80552c362d9202ac00f2bae2ea423c80bb0eb218fc2968017007601bc3c2804f07ca0864838876918021c54b0488e3117e3ecc03b890a8037005c01d800317f2182c5ec80bb181a471c00d8b6505ee30343b7800f0c2e02ec3ac863f0a5a00b4499850915b1006e111836b07ba006c02a400f81162fa402f800f043202ec10b91ba801f022c007809517d1003e0458017009e))) (q (ReplayFast.packedGroup 4 0x2602780070012076c0594009801e00ec0088009009e000400580a70dde003400380c5108e003c02c803a8023013c0058a9f009e002c05383a7054e0004007803b001a0c2c00883871f96000c02780991f520332008c04f001a0d14030400b80ae013c007803b001a002c004805d08ee000402c80af0ec21dc41ea830b000e030431f80030dce1c3404982a9198a03a499a88610ba20e32005c00d00b202bc1ea800b0001003e027800d0616001c06080010c7e1d7c295800f0ee221cc486885f12660044049871b0552142447785d30afa000a008c057001f013c0008db50a860dd4009400d801a0104034400d809e015c0208b42800f013c0208011009e000400a8017048a003c0038019007600345ef80a100de23a2006c04f003200ec0008015002e091400382a7001a0e04190807d0ec218fc3bb8529006621ec0534019809e001c00b82a7001a0e0400a832100fa0c1c0008761008214c430080651076217c49382cd23224c8404f818101e201340ea8faf16e6047c02e84a100f5005e027800d01a9005601c8375009e005401d8041001a003c003800115da2c6c58680af14c201ac474401580b2005a006c05f000600fc02783c5001e001c3c580010c7e005401d80210ebe006c2f98019014e028405785290ede0c1c045804d10e2) (q (ReplayFast.packedGroup 2 0x64c1cd82a1000e001417a800b1686278c603400b8f7a002a002c04f01163f140024007809e022c1ee83b1003e064c11180410f26001c06e80250c6a087427b400b81160f741d8819307361b640dc80010c9e3f14aaf860326c2010c1118027008201a405780810ec2091417a86571dfa02ac01790050d05) (ReplayFast.packedGroup 0 0xc027800901ea013c0008041004e0ec4045804307ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36360 : (runProg 6 (evenMask 217) (s36360,get4 s36360 0) p36360).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
  have Z160 := (m.upC 3 1 [2, 7] (by decide))
  have Z161 := (m.upC 3 1 [2, 11] (by decide))
  have Z162 := (m.upC 3 1 [2, 19] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z165 := (m.upC 3 1 [1, 11] (by decide))
  have Z166 := (m.upC 3 1 [1, 19] (by decide))
  have Z168 := (m.upC 3 1 [7, 11] (by decide))
  have Z169 := (m.upC 3 1 [7, 19] (by decide))
  have Z171 := (m.upC 3 1 [11, 19] (by decide))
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
  have Z244 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z309 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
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
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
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
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [1] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4661 := (m.poolC true [47, 59] [1] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [14, 26, 50] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6209 := (m.poolC false [10, 39] [48] 0 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 43] [48] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6665 := (m.poolC false [39, 51] [48] 0 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 29, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 29, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h87 h92 h96 h100 h112 h120 h122 h123
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u28 := (R u92 Z1394 92)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36360 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3417,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z749,(R Z4910 u15 15),Z749,Z749⟩,⟨(R u96 Z1646 96),(R (R (R Z5843 u48 48) u112 112) u120 120),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u78 Z2381 78),Z6976,(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨Z175,Z3642,Z175,Z175⟩,⟨(R u4 Z973 4),(R Z5134 u120 120),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u117 Z1905 117),Z6129,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R Z2660 u123 123),Z7217,(R Z2660 u123 123),(R Z2660 u123 123)⟩⟩,⟨⟨Z384,Z3823,Z384,Z384⟩,⟨(R (R Z1231 u87 87) u120 120),(R (R Z5366 u48 48) u112 112),(R (R Z1231 u87 87) u120 120),(R (R Z1231 u87 87) u120 120)⟩,⟨Z2025,Z6394,Z2025,Z2025⟩,⟨(R u117 Z2787 117),Z7506,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z599,(R Z4356 u120 120),Z599,Z599⟩,⟨Z1447,Z5686,Z1447,Z1447⟩,⟨Z2204,Z6689,Z2204,Z2204⟩,⟨(R u92 Z3098 92),Z7779,(R u92 Z3098 92),(R u92 Z3098 92)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3477,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u78 Z786 78),(R Z4950 u15 15),(R u78 Z786 78),(R u78 Z786 78)⟩,⟨Z1734,(R Z5865 u120 120),Z1734,Z1734⟩,⟨Z2438,Z7043,Z2438,Z2438⟩⟩,⟨⟨Z244,Z3692,Z244,Z244⟩,⟨Z1023,Z5182,Z1023,Z1023⟩,⟨Z1942,Z6196,Z1942,Z1942⟩,⟨Z2692,Z7272,Z2692,Z2692⟩⟩,⟨⟨Z450,Z3873,Z450,Z450⟩,⟨Z1288,Z5411,Z1288,Z1288⟩,⟨(R (R Z2079 u100 100) u120 120),Z6470,(R (R Z2079 u100 100) u120 120),(R (R Z2079 u100 100) u120 120)⟩,⟨(R u117 Z2844 117),Z7593,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z637,(R (R Z4528 u48 48) u112 112),Z637,Z637⟩,⟨Z1500,(R (R Z5718 u48 48) u112 112),Z1500,Z1500⟩,⟨(R Z2240 u123 123),Z6762,(R Z2240 u123 123),(R Z2240 u123 123)⟩,⟨(R (R Z3205 u122 122) u128 128),Z7838,(R (R Z3205 u122 122) u128 128),(R (R Z3205 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3539,Z88,Z88⟩,⟨Z877,(R (R (R Z5036 u15 15) u48 48) u112 112),Z877,Z877⟩,⟨Z1782,Z5998,Z1782,Z1782⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7116,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R Z303 u15 15),Z3737,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1088,(R (R (R Z5261 u48 48) u87 87) u112 112),Z1088,Z1088⟩,⟨Z1967,Z6262,Z1967,Z1967⟩,⟨(R u53 Z2729 53),Z7386,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4052 u15 15),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u92 Z1328 92),(R (R Z5492 u48 48) u112 112),(R u92 Z1328 92),(R u92 Z1328 92)⟩,⟨Z2131,Z6554,Z2131,Z2131⟩,⟨(R u57 Z2928 57),Z7658,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u78 Z690 78),(R (R Z4652 u48 48) u112 112),(R u78 Z690 78),(R u78 Z690 78)⟩,⟨(R u96 (R u78 Z1538 78) 96),(R (R Z5768 u48 48) u112 112),(R u96 (R u78 Z1538 78) 96),(R u96 (R u78 Z1538 78) 96)⟩,⟨(R Z2292 u100 100),Z6826,(R Z2292 u100 100),(R Z2292 u100 100)⟩,(R u64 Z3275 64)⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3594,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z916,(R (R Z5081 u48 48) u112 112),Z916,Z916⟩,⟨(R u4 Z1825 4),Z6070,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2605,Z7160,Z2605,Z2605⟩⟩,⟨⟨(R u4 Z345 4),Z3784,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1127,(R Z5298 u87 87),Z1127,Z1127⟩,⟨Z1998,Z6330,Z1998,Z1998⟩,⟨(R u117 Z2751 117),Z7450,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u4 Z548 4),Z4184,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u96 (R u92 Z1421 92) 96),(R (R Z5566 u48 48) u112 112),(R u96 (R u92 Z1421 92) 96),(R u96 (R u92 Z1421 92) 96)⟩,⟨Z2175,Z6618,Z2175,Z2175⟩,⟨(R u57 Z2955 57),Z7743,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z733,Z4676,Z733,Z733⟩,⟨(R u96 Z1585 96),Z5802,(R u96 Z1585 96),(R u96 Z1585 96)⟩,⟨Z2325,Z6889,Z2325,Z2325⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3424,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z753,(R Z4915 u15 15),Z753,Z753⟩,⟨(R u1 Z1663 1),(R (R (R Z5847 u48 48) u112 112) u120 120),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2391,Z6995,Z2391,Z2391⟩⟩,⟨⟨(R u1 Z186 1),Z3649,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R u4 Z986 4),Z5143,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u117 Z1913 117),Z6150,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2666,Z7234,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z398 1),Z3833,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 Z1244 57),Z5376,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2029,Z6418,Z2029,Z2029⟩,⟨Z2806,Z7527,Z2806,Z2806⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4406 u120 120),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1470,(R (R Z5690 u48 48) u112 112),Z1470,Z1470⟩,⟨Z2216,Z6716,Z2216,Z2216⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7787,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3493,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z811,(R Z4961 u15 15),Z811,Z811⟩,⟨Z1738,Z5914,Z1738,Z1738⟩,⟨Z2442,Z7070,Z2442,Z2442⟩⟩,⟨⟨(R Z254 u14 14),Z3712,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R u53 Z1038 53),Z5192,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1949,Z6210,Z1949,Z1949⟩,⟨Z2707,Z7287,Z2707,Z2707⟩⟩,⟨⟨(R Z465 u14 14),Z3877,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1305,(R (R Z5424 u48 48) u112 112),Z1305,Z1305⟩,⟨(R u57 Z2086 57),Z6482,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u64 Z2868 64),Z7600,(R u64 Z2868 64),(R u64 Z2868 64)⟩⟩,⟨⟨Z651,Z4568,Z651,Z651⟩,⟨Z1518,(R (R (R Z5734 u48 48) u112 112) u120 120),Z1518,Z1518⟩,⟨(R Z2263 u48 48),Z6787,(R Z2263 u48 48),(R Z2263 u48 48)⟩,(R Z3209 u122 122)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3547,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z887,(R (R (R Z5040 u15 15) u48 48) u112 112),Z887,Z887⟩,⟨Z1790,Z6014,Z1790,Z1790⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7132,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨Z316,Z3749,Z316,Z316⟩,⟨Z1100,(R (R (R Z5270 u48 48) u87 87) u112 112),Z1100,Z1100⟩,⟨Z1972,Z6282,Z1972,Z1972⟩,⟨(R u117 Z2737 117),Z7409,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R Z519 u15 15),(R (R (R Z4094 u15 15) u48 48) u112 112),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1358,(R Z5505 u120 120),Z1358,Z1358⟩,⟨Z2151,Z6561,Z2151,Z2151⟩,⟨(R u121 Z2942 121),Z7665,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z694 78),(R (R (R Z4658 u48 48) u112 112) u120 120),(R u78 Z694 78),(R u78 Z694 78)⟩,⟨(R u96 (R u78 Z1542 78) 96),(R (R Z5772 u48 48) u112 112),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨Z2299,Z6845,Z2299,Z2299⟩,Z3319⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3602,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨Z938,Z5090,Z938,Z938⟩,⟨(R u4 Z1833 4),Z6079,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R Z2610 u122 122),Z7168,(R Z2610 u122 122),(R Z2610 u122 122)⟩⟩,⟨⟨(R u4 Z352 4),Z3791,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1137,(R Z5312 u87 87),Z1137,Z1137⟩,⟨Z2007,Z6342,Z2007,Z2007⟩,⟨(R u53 Z2755 53),Z7462,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R u4 Z561 4),(R Z4236 u87 87),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u96 (R u92 Z1426 92) 96),(R (R Z5570 u48 48) u112 112),(R u96 (R u92 Z1426 92) 96),(R u96 (R u92 Z1426 92) 96)⟩,⟨(R Z2185 u122 122),Z6638,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z3002 57),Z7748,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z737,Z4700,Z737,Z737⟩,⟨Z1592,(R (R (R Z5819 u48 48) u112 112) u120 120),Z1592,Z1592⟩,⟨Z2342,Z6910,Z2342,Z2342⟩,Z3376⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3441,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z758,(R (R Z4925 u15 15) u87 87),Z758,Z758⟩,⟨(R u65 Z1694 65),(R (R Z5851 u48 48) u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2395 u112 112),Z7006,(R Z2395 u112 112),(R Z2395 u112 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3675,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨(R u92 (R u68 Z1004 68) 92),(R (R Z5165 u48 48) u112 112),(R u92 (R u68 Z1004 68) 92),(R u92 (R u68 Z1004 68) 92)⟩,⟨Z1924,Z6164,Z1924,Z1924⟩,⟨Z2671,Z7250,Z2671,Z2671⟩⟩,⟨⟨(R u65 Z422 65),Z3840,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1270 121),(R (R Z5397 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2034,Z6438,Z2034,Z2034⟩,⟨(R u53 Z2810 53),Z7536,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u78 Z627 78),Z4416,(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1484,(R Z5694 u120 120),Z1484,Z1484⟩,⟨Z2222,Z6729,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7800,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3501,(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u65 Z843 65),(R (R (R Z4995 u15 15) u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1755,Z5966,Z1755,Z1755⟩,⟨Z2446,Z7092,Z2446,Z2446⟩⟩,⟨⟨(R u78 Z263 78),Z3725,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u117 Z1067 117),(R (R (R Z5201 u48 48) u87 87) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1955,Z6226,Z1955,Z1955⟩,⟨(R (R Z2717 u100 100) u120 120),Z7336,(R (R Z2717 u100 100) u120 120),(R (R Z2717 u100 100) u120 120)⟩⟩,⟨⟨(R u78 Z473 78),Z3882,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1313,(R (R Z5466 u48 48) u112 112),Z1313,Z1313⟩,⟨(R u121 Z2115 121),Z6538,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2878,Z7620,Z2878,Z2878⟩⟩,⟨⟨(R u78 Z682 78),(R Z4606 u120 120),(R u78 Z682 78),(R u78 Z682 78)⟩,⟨(R u96 (R u78 Z1529 78) 96),Z5741,(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨(R Z2267 u48 48),Z6798,(R Z2267 u48 48),(R Z2267 u48 48)⟩,Z3257⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3568,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z897,(R Z5064 u87 87),Z897,Z897⟩,⟨Z1805,Z6034,Z1805,Z1805⟩,⟨Z2573,Z7142,Z2573,Z2573⟩⟩,⟨⟨(R Z330 u87 87),Z3757,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1113,(R Z5284 u87 87),Z1113,Z1113⟩,⟨Z1976,Z6302,Z1976,Z1976⟩,⟨(R u117 Z2741 117),Z7426,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z535,(R (R Z4106 u15 15) u120 120),Z535,Z535⟩,⟨Z1367,Z5531,Z1367,Z1367⟩,⟨Z2161,Z6578,Z2161,Z2161⟩,⟨(R u57 Z2947 57),Z7675,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4663 u48 48) u112 112),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1553,Z5788,Z1553,Z1553⟩,⟨Z2308,Z6860,Z2308,Z2308⟩,Z3331⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3621,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z943,(R (R Z5095 u48 48) u112 112),Z943,Z943⟩,⟨(R u4 Z1838 4),Z6094,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2622,Z7186,Z2622,Z2622⟩⟩,⟨⟨(R u68 Z366 68),Z3799,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨Z1183,Z5326,Z1183,Z1183⟩,⟨Z2012,Z6362,Z2012,Z2012⟩,⟨(R u53 Z2759 53),Z7472,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u92 (R u68 Z580 68) 92),Z4272,(R u92 (R u68 Z580 68) 92),(R u92 (R u68 Z580 68) 92)⟩,⟨(R u96 (R u92 Z1431 92) 96),Z5585,(R u96 (R u92 Z1431 92) 96),(R u96 (R u92 Z1431 92) 96)⟩,⟨Z2189,Z6654,Z2189,Z2189⟩,⟨(R u57 Z3012 57),Z7756,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨Z741,Z4724,Z741,Z741⟩,⟨(R u96 (R u92 Z1633 92) 96),Z5823,(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨Z2347,Z6942,Z2347,Z2347⟩,Z3384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3470,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R Z4931 u15 15) u87 87),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1712,Z5856,Z1712,Z1712⟩,⟨Z2415,Z7014,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z218 65),Z3684,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨(R u68 Z1012 68),(R (R (R Z5174 u48 48) u112 112) u120 120),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1933,Z6182,Z1933,Z1933⟩,⟨Z2679,Z7254,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z430 65),Z3861,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1277 121),(R (R Z5401 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2056 u48 48),Z6460,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2820 53),Z7555,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u78 Z632 78),Z4504,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1496,Z5699,Z1496,Z1496⟩,⟨Z2233,Z6746,Z2233,Z2233⟩,⟨(R u64 Z3172 64),Z7815,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3527,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u65 Z854 65),(R Z5019 u15 15),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1763,Z5982,Z1763,Z1763⟩,⟨(R Z2450 u112 112),Z7112,(R Z2450 u112 112),(R Z2450 u112 112)⟩⟩,⟨⟨(R u78 Z274 78),Z3730,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1079,(R Z5221 u87 87),Z1079,Z1079⟩,⟨Z1963,Z6246,Z1963,Z1963⟩,⟨(R u53 Z2724 53),Z7359,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z482,Z3886,Z482,Z482⟩,⟨Z1319,(R (R Z5488 u48 48) u112 112),Z1319,Z1319⟩,⟨(R u121 Z2123 121),Z6546,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2920 57),Z7646,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4634 u120 120),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1533,Z5755,Z1533,Z1533⟩,⟨Z2278,Z6821,Z2278,Z2278⟩,(R Z3263 u123 123)⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3577,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z911,Z5076,Z911,Z911⟩,⟨(R Z1815 u100 100),Z6050,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2585,Z7153,Z2585,Z2585⟩⟩,⟨⟨(R u4 Z335 4),Z3778,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1123,(R (R (R (R Z5294 u48 48) u87 87) u112 112) u120 120),Z1123,Z1123⟩,⟨Z1984,Z6314,Z1984,Z1984⟩,⟨(R u117 Z2745 117),Z7432,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z543,(R (R Z4162 u48 48) u112 112),Z543,Z543⟩,⟨(R u92 Z1373 92),(R (R Z5552 u48 48) u112 112),(R u92 Z1373 92),(R u92 Z1373 92)⟩,⟨Z2167,Z6602,Z2167,Z2167⟩,⟨(R u57 Z2951 57),Z7735,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z702 78),(R (R Z4670 u48 48) u112 112),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1571,(R (R (R Z5798 u48 48) u112 112) u120 120),Z1571,Z1571⟩,⟨Z2319,Z6872,Z2319,Z2319⟩,Z3352⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3635,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z967,Z5114,Z967,Z967⟩,⟨(R u53 Z1885 53),Z6114,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2639,Z7198,Z2639,Z2639⟩⟩,⟨⟨(R u68 Z373 68),Z3805,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R Z1203 u32 32),Z5334,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2020,Z6378,Z2020,Z2020⟩,⟨(R u53 Z2763 53),Z7486,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4342 u48 48) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u92 Z1436 92),(R (R Z5665 u48 48) u112 112),(R u92 Z1436 92),(R u92 Z1436 92)⟩,⟨Z2195,Z6666,Z2195,Z2195⟩,⟨Z3052,Z7763,Z3052,Z3052⟩⟩,⟨⟨Z745,(R (R Z4904 u15 15) u87 87),Z745,Z745⟩,⟨(R u96 (R u92 Z1638 92) 96),(R (R (R Z5839 u48 48) u112 112) u120 120),(R u96 (R u92 Z1638 92) 96),(R u96 (R u92 Z1638 92) 96)⟩,⟨Z2356,Z6962,Z2356,Z2356⟩,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3418,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z750,(R Z4911 u15 15),Z750,Z750⟩,⟨(R u96 (R u92 Z1649 92) 96),(R (R Z5844 u48 48) u112 112),(R u96 (R u92 Z1649 92) 96),(R u96 (R u92 Z1649 92) 96)⟩,⟨Z2382,Z6978,Z2382,Z2382⟩⟩,⟨⟨(R u1 Z176 1),Z3644,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R u4 Z976 4),Z5137,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u117 Z1907 117),Z6138,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R Z2661 u123 123),Z7228,(R Z2661 u123 123),(R Z2661 u123 123)⟩⟩,⟨⟨Z387,Z3827,Z387,Z387⟩,⟨Z1235,Z5371,Z1235,Z1235⟩,⟨Z2026,Z6402,Z2026,Z2026⟩,⟨(R u117 Z2788 117),Z7509,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z618,Z4364,Z618,Z618⟩,⟨Z1450,(R (R Z5687 u48 48) u112 112),Z1450,Z1450⟩,⟨Z2206,Z6690,Z2206,Z2206⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),Z7783,(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3488,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 (R u78 Z787 78) 96),(R Z4952 u15 15),(R u96 (R u78 Z787 78) 96),(R u96 (R u78 Z787 78) 96)⟩,⟨Z1735,Z5867,Z1735,Z1735⟩,⟨Z2439,Z7047,Z2439,Z2439⟩⟩,⟨⟨(R Z249 u14 14),Z3696,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨(R u53 Z1027 53),Z5186,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1943,Z6202,Z1943,Z1943⟩,⟨Z2694,Z7279,Z2694,Z2694⟩⟩,⟨⟨Z456,Z3874,Z456,Z456⟩,⟨Z1293,(R Z5414 u120 120),Z1293,Z1293⟩,⟨(R (R (R Z2081 u100 100) u112 112) u120 120),Z6471,(R (R (R Z2081 u100 100) u112 112) u120 120),(R (R (R Z2081 u100 100) u112 112) u120 120)⟩,⟨(R u117 Z2846 117),Z7594,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z638,(R Z4540 u120 120),Z638,Z638⟩,⟨Z1505,(R (R Z5725 u48 48) u112 112),Z1505,Z1505⟩,⟨(R Z2241 u123 123),Z6767,(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7840,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3540,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z879,(R (R (R Z5037 u15 15) u48 48) u112 112),Z879,Z879⟩,⟨Z1787,Z6002,Z1787,Z1787⟩,⟨(R u57 (R u53 Z2524 53) 57),Z7128,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z304,Z3738,Z304,Z304⟩,⟨Z1090,(R Z5262 u87 87),Z1090,Z1090⟩,⟨Z1968,Z6266,Z1968,Z1968⟩,⟨(R u53 Z2732 53),Z7392,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4056 u15 15) u87 87),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R Z1339 u122 122),(R (R Z5493 u48 48) u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨Z2136,Z6557,Z2136,Z2136⟩,⟨(R u57 Z2929 57),Z7660,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u78 Z691 78),(R (R Z4653 u48 48) u112 112),(R u78 Z691 78),(R u78 Z691 78)⟩,⟨(R u96 Z1539 96),(R (R Z5769 u48 48) u112 112),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨(R (R Z2293 u100 100) u112 112),Z6827,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,(R u64 (R (R Z3287 u32 32) u48 48) 64)⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3595,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z917,Z5083,Z917,Z917⟩,⟨(R u4 Z1827 4),Z6074,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R Z2607 u122 122),Z7161,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R u4 Z346 4),Z3786,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1128,(R Z5302 u87 87),Z1128,Z1128⟩,⟨Z2001,Z6333,Z2001,Z2001⟩,⟨(R u117 Z2752 117),Z7451,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u4 Z551 4),(R Z4196 u87 87),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u92 Z1423 92),(R (R Z5567 u48 48) u112 112),(R u92 Z1423 92),(R u92 Z1423 92)⟩,⟨Z2177,Z6622,Z2177,Z2177⟩,⟨(R u57 Z2956 57),Z7744,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z734,Z4686,Z734,Z734⟩,⟨(R u96 Z1586 96),(R Z5813 u120 120),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2330,Z6895,Z2330,Z2330⟩,Z3372⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3425,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z754,(R Z4916 u15 15),Z754,Z754⟩,⟨Z1680,(R (R (R Z5848 u48 48) u112 112) u120 120),Z1680,Z1680⟩,⟨(R u78 Z2392 78),Z6997,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨(R u65 Z202 65),Z3651,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u4 Z989 4),Z5148,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u117 Z1914 117),Z6154,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2667,Z7236,Z2667,Z2667⟩⟩,⟨⟨(R u65 Z415 65),Z3835,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z5380,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2030,Z6422,Z2030,Z2030⟩,⟨(R u53 Z2807 53),Z7528,(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4408 u120 120),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1472,(R (R Z5691 u48 48) u112 112),Z1472,Z1472⟩,⟨Z2217,Z6719,Z2217,Z2217⟩,⟨(R u57 (R u53 Z3123 53) 57),Z7791,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3495,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4972 u15 15) u48 48) u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1743,Z5954,Z1743,Z1743⟩,⟨Z2443,Z7076,Z2443,Z2443⟩⟩,⟨⟨(R u78 Z256 78),Z3713,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R u117 Z1056 117),(R Z5197 u87 87),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1951,Z6214,Z1951,Z1951⟩,⟨(R (R Z2713 u100 100) u120 120),Z7295,(R (R Z2713 u100 100) u120 120),(R (R Z2713 u100 100) u120 120)⟩⟩,⟨⟨(R Z466 u14 14),Z3879,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1308,Z5430,Z1308,Z1308⟩,⟨(R u57 Z2089 57),Z6486,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z2874 64),Z7602,(R u64 Z2874 64),(R u64 Z2874 64)⟩⟩,⟨⟨(R u78 Z679 78),Z4580,(R u78 Z679 78),(R u78 Z679 78)⟩,⟨(R (R Z1526 u14 14) u32 32),(R (R Z5735 u48 48) u112 112),(R (R Z1526 u14 14) u32 32),(R (R Z1526 u14 14) u32 32)⟩,⟨(R Z2264 u48 48),Z6789,(R Z2264 u48 48),(R Z2264 u48 48)⟩,Z3211⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3550,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z888,(R (R (R Z5041 u15 15) u48 48) u112 112),Z888,Z888⟩,⟨Z1791,Z6018,Z1791,Z1791⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7133,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z322,Z3750,Z322,Z322⟩,⟨Z1101,(R Z5275 u87 87),Z1101,Z1101⟩,⟨Z1973,Z6286,Z1973,Z1973⟩,⟨(R u117 Z2738 117),Z7411,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z526,(R (R (R Z4096 u15 15) u48 48) u112 112),Z526,Z526⟩,⟨Z1359,Z5508,Z1359,Z1359⟩,⟨Z2154,Z6562,Z2154,Z2154⟩,⟨(R u121 Z2943 121),Z7667,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z695 78),(R (R (R Z4660 u48 48) u112 112) u120 120),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u78 Z1543 78),(R (R Z5773 u48 48) u112 112),(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2300,Z6850,Z2300,Z2300⟩,Z3321⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3603,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z940,Z5092,Z940,Z940⟩,⟨(R u4 Z1834 4),Z6082,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R Z2611 u122 122),Z7170,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u4 Z353 4),Z3793,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨Z1146,Z5317,Z1146,Z1146⟩,⟨Z2008,Z6350,Z2008,Z2008⟩,⟨(R u53 Z2756 53),Z7466,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4240 u87 87) u120 120),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u96 (R u92 Z1427 92) 96),(R (R Z5571 u48 48) u112 112),(R u96 (R u92 Z1427 92) 96),(R u96 (R u92 Z1427 92) 96)⟩,⟨(R Z2186 u122 122),Z6642,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R u57 Z3003 57),Z7750,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨Z738,Z4704,Z738,Z738⟩,⟨Z1595,(R (R Z5820 u48 48) u112 112),Z1595,Z1595⟩,⟨Z2344,Z6930,Z2344,Z2344⟩,Z3378⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3445,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R (R Z4927 u15 15) u87 87),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨(R u65 Z1698 65),(R (R Z5852 u48 48) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2401,Z7009,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z212 65),Z3677,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u68 Z1006 68),Z5167,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1928,Z6170,Z1928,Z1928⟩,⟨Z2673,Z7251,Z2673,Z2673⟩⟩,⟨⟨(R u65 Z424 65),Z3841,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1271 121),(R (R Z5398 u48 48) u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2052 u48 48),Z6442,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2817 53),Z7544,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u78 Z628 78),Z4472,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1485,Z5695,Z1485,Z1485⟩,⟨Z2224,Z6736,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7805,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3503,(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u65 Z845 65),(R (R (R Z5005 u15 15) u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1760 u100 100),Z5970,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2447,Z7101,Z2447,Z2447⟩⟩,⟨⟨Z264,Z3726,Z264,Z264⟩,⟨(R u117 Z1069 117),(R Z5203 u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1957,Z6234,Z1957,Z1957⟩,⟨(R (R Z2718 u100 100) u120 120),Z7337,(R (R Z2718 u100 100) u120 120),(R (R Z2718 u100 100) u120 120)⟩⟩,⟨⟨Z476,Z3883,Z476,Z476⟩,⟨(R u92 Z1315 92),(R (R Z5474 u48 48) u112 112),(R u92 Z1315 92),(R u92 Z1315 92)⟩,⟨(R u121 Z2117 121),Z6541,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z2879 64),Z7621,(R u64 Z2879 64),(R u64 Z2879 64)⟩⟩,⟨⟨(R u78 Z683 78),(R Z4608 u120 120),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u96 Z1530 96),Z5745,(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R Z2268 u48 48),Z6803,(R Z2268 u48 48),(R Z2268 u48 48)⟩,(R (R Z3258 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3570,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z899,(R Z5065 u87 87),Z899,Z899⟩,⟨Z1808,Z6038,Z1808,Z1808⟩,⟨Z2576,Z7146,Z2576,Z2576⟩⟩,⟨⟨(R Z332 u87 87),Z3763,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨Z1114,(R (R (R Z5285 u48 48) u87 87) u112 112),Z1114,Z1114⟩,⟨Z1977,Z6304,Z1977,Z1977⟩,⟨(R u117 Z2742 117),Z7427,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z538,(R (R Z4108 u15 15) u120 120),Z538,Z538⟩,⟨(R u92 Z1368 92),(R (R Z5535 u48 48) u112 112),(R u92 Z1368 92),(R u92 Z1368 92)⟩,⟨Z2163,Z6581,Z2163,Z2163⟩,⟨(R u57 Z2948 57),Z7676,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z699 78),(R (R Z4664 u48 48) u112 112),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1564,(R (R Z5789 u48 48) u112 112),Z1564,Z1564⟩,⟨Z2310,Z6861,Z2310,Z2310⟩,Z3337⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3629,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z958,Z5101,Z958,Z958⟩,⟨Z1871,Z6102,Z1871,Z1871⟩,⟨Z2623,Z7190,Z2623,Z2623⟩⟩,⟨⟨(R u68 Z367 68),Z3800,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1185,Z5329,Z1185,Z1185⟩,⟨Z2013,Z6366,Z2013,Z2013⟩,⟨(R u53 Z2760 53),Z7474,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u68 Z581 68),Z4276,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R u96 (R u92 Z1432 92) 96),Z5586,(R u96 (R u92 Z1432 92) 96),(R u96 (R u92 Z1432 92) 96)⟩,⟨Z2190,Z6658,Z2190,Z2190⟩,⟨(R u57 Z3013 57),Z7757,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z742,Z4728,Z742,Z742⟩,⟨(R u96 Z1634 96),Z5827,(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨Z2348,Z6944,Z2348,Z2348⟩,Z3385⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3471,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R Z783 u15 15) u32 32) u48 48),(R Z4937 u15 15),(R (R (R Z783 u15 15) u32 32) u48 48),(R (R (R Z783 u15 15) u32 32) u48 48)⟩,⟨Z1720,(R Z5859 u120 120),Z1720,Z1720⟩,⟨Z2418,Z7025,Z2418,Z2418⟩⟩,⟨⟨(R u65 Z219 65),Z3689,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨(R u92 (R u68 Z1013 68) 92),(R (R Z5175 u48 48) u112 112),(R u92 (R u68 Z1013 68) 92),(R u92 (R u68 Z1013 68) 92)⟩,⟨Z1935,Z6186,Z1935,Z1935⟩,⟨Z2689,Z7255,Z2689,Z2689⟩⟩,⟨⟨(R u65 Z431 65),Z3862,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1279 121),(R (R Z5402 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2060,Z6462,Z2060,Z2060⟩,⟨(R u53 Z2821 53),Z7568,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u78 Z633 78),Z4509,(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1497,(R Z5704 u120 120),Z1497,Z1497⟩,⟨(R Z2236 u123 123),Z6752,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨(R u64 Z3173 64),Z7821,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3530,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z859,(R Z5021 u15 15),Z859,Z859⟩,⟨(R Z1764 u100 100),Z5989,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R Z2452 u112 112),Z7113,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨Z277,Z3732,Z277,Z277⟩,⟨Z1082,(R (R (R Z5228 u48 48) u87 87) u112 112),Z1082,Z1082⟩,⟨Z1964,Z6253,Z1964,Z1964⟩,⟨(R u53 Z2725 53),Z7366,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u78 Z485 78),Z3889,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1322,(R (R Z5489 u48 48) u112 112),Z1322,Z1322⟩,⟨(R u121 Z2125 121),Z6549,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2921 57),Z7648,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4636 u120 120),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u78 Z1534 78),(R (R Z5761 u48 48) u112 112),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2284,Z6822,Z2284,Z2284⟩,(R u64 Z3265 64)⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3589,(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z913,Z5077,Z913,Z913⟩,⟨(R Z1816 u100 100),Z6054,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2598,Z7156,Z2598,Z2598⟩⟩,⟨⟨(R u4 Z339 4),Z3780,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1124,(R (R (R Z5295 u48 48) u87 87) u112 112),Z1124,Z1124⟩,⟨Z1985,Z6318,Z1985,Z1985⟩,⟨(R u117 Z2747 117),Z7444,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z544,(R (R Z4164 u48 48) u112 112),Z544,Z544⟩,⟨(R u92 Z1375 92),(R (R Z5559 u48 48) u112 112),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨Z2169,Z6606,Z2169,Z2169⟩,⟨(R u57 Z2952 57),Z7736,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z703 78),(R (R Z4671 u48 48) u112 112),(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u96 Z1580 96),(R (R Z5799 u48 48) u112 112),(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨Z2320,Z6878,Z2320,Z2320⟩,Z3353⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3637,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨(R Z968 u87 87),Z5128,(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u53 Z1891 53),Z6118,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2645,Z7200,Z2645,Z2645⟩⟩,⟨⟨(R u68 Z377 68),Z3806,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R Z1207 u32 32),(R Z5336 u120 120),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2021,Z6382,Z2021,Z2021⟩,⟨(R u117 Z2784 117),Z7495,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u92 (R u68 Z589 68) 92),(R (R Z4344 u48 48) u112 112),(R u92 (R u68 Z589 68) 92),(R u92 (R u68 Z589 68) 92)⟩,⟨(R u96 (R u92 Z1438 92) 96),Z5671,(R u96 (R u92 Z1438 92) 96),(R u96 (R u92 Z1438 92) 96)⟩,⟨Z2196,Z6674,Z2196,Z2196⟩,⟨Z3060,Z7770,Z3060,Z3060⟩⟩,⟨⟨Z746,(R Z4905 u15 15),Z746,Z746⟩,⟨(R u96 Z1640 96),(R (R Z5840 u48 48) u112 112),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2365,Z6972,Z2365,Z2365⟩,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3420,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z751,(R Z4912 u15 15),Z751,Z751⟩,⟨(R (R u96 Z1656 96) u128 128),(R (R Z5845 u48 48) u112 112),(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,⟨(R u78 Z2383 78),Z6980,(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨(R u1 Z180 1),Z3645,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨(R u4 Z980 4),(R (R Z5141 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u117 Z1909 117),Z6142,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R Z2663 u123 123),Z7229,(R Z2663 u123 123),(R Z2663 u123 123)⟩⟩,⟨⟨(R u1 Z389 1),Z3829,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u57 Z1239 57),Z5374,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2027,Z6409,Z2027,Z2027⟩,⟨(R u117 Z2789 117),Z7522,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z619,(R (R Z4394 u48 48) u112 112),Z619,Z619⟩,⟨Z1464,(R (R Z5688 u48 48) u112 112),Z1464,Z1464⟩,⟨Z2207,Z6694,Z2207,Z2207⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7784,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3489,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u96 (R u78 Z796 78) 96),(R (R (R Z4959 u15 15) u48 48) u112 112),(R u96 (R u78 Z796 78) 96),(R u96 (R u78 Z796 78) 96)⟩,⟨Z1736,Z5868,Z1736,Z1736⟩,⟨Z2440,Z7051,Z2440,Z2440⟩⟩,⟨⟨(R Z250 u14 14),Z3707,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨(R u53 Z1030 53),(R Z5189 u120 120),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1944,Z6206,Z1944,Z1944⟩,⟨Z2696,Z7281,Z2696,Z2696⟩⟩,⟨⟨(R Z461 u14 14),Z3875,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1294,Z5416,Z1294,Z1294⟩,⟨(R (R (R Z2082 u100 100) u112 112) u120 120),Z6474,(R (R (R Z2082 u100 100) u112 112) u120 120),(R (R (R Z2082 u100 100) u112 112) u120 120)⟩,⟨(R (R Z2857 u87 87) u120 120),Z7598,(R (R Z2857 u87 87) u120 120),(R (R Z2857 u87 87) u120 120)⟩⟩,⟨⟨Z639,(R (R Z4563 u48 48) u112 112),Z639,Z639⟩,⟨Z1507,(R (R Z5732 u48 48) u112 112),Z1507,Z1507⟩,⟨Z2242,Z6777,Z2242,Z2242⟩,⟨(R (R Z3207 u122 122) u128 128),Z7843,(R (R Z3207 u122 122) u128 128),(R (R Z3207 u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3542,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z882,(R (R (R (R Z5038 u15 15) u48 48) u112 112) u120 120),Z882,Z882⟩,⟨Z1788,Z6006,Z1788,Z1788⟩,⟨(R u57 (R u53 Z2525 53) 57),Z7129,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨(R Z306 u15 15),Z3739,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1093,(R Z5263 u87 87),Z1093,Z1093⟩,⟨Z1969,Z6270,Z1969,Z1969⟩,⟨(R u53 Z2735 53),Z7399,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z517,(R Z4060 u15 15),Z517,Z517⟩,⟨Z1341,Z5494,Z1341,Z1341⟩,⟨Z2147,Z6558,Z2147,Z2147⟩,⟨(R u121 Z2939 121),Z7661,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z692 78),(R (R Z4654 u48 48) u112 112),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R (R (R Z5770 u48 48) u112 112) u120 120),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R (R Z2294 u100 100) u112 112),Z6839,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,(R u64 (R (R Z3289 u32 32) u48 48) 64)⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3596,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨Z922,(R Z5084 u120 120),Z922,Z922⟩,⟨(R u4 Z1828 4),Z6077,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R Z2608 u122 122),Z7165,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u4 Z347 4),Z3787,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1134,(R Z5306 u87 87),Z1134,Z1134⟩,⟨Z2003,Z6334,Z2003,Z2003⟩,⟨Z2753,Z7457,Z2753,Z2753⟩⟩,⟨⟨(R u4 Z555 4),(R (R (R Z4226 u48 48) u87 87) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u92 Z1424 92),(R (R (R Z5568 u48 48) u112 112) u120 120),(R u92 Z1424 92),(R u92 Z1424 92)⟩,⟨Z2180,Z6630,Z2180,Z2180⟩,⟨(R u57 Z3000 57),Z7745,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z735,(R Z4694 u120 120),Z735,Z735⟩,⟨(R u96 Z1589 96),(R (R Z5817 u48 48) u112 112),(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨Z2334,Z6899,Z2334,Z2334⟩,Z3373⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3427,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z755,(R Z4919 u15 15),Z755,Z755⟩,⟨(R u65 Z1689 65),(R (R (R Z5849 u48 48) u112 112) u120 120),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u78 Z2393 78),Z6998,(R u78 Z2393 78),(R u78 Z2393 78)⟩⟩,⟨⟨(R u65 Z206 65),Z3671,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u68 Z999 68),(R (R Z5150 u48 48) u112 112),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u117 Z1917 117),Z6158,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2668,Z7248,Z2668,Z2668⟩⟩,⟨⟨(R u65 Z418 65),Z3837,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1265 121),(R (R Z5383 u48 48) u112 112),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2031,Z6426,Z2031,Z2031⟩,⟨(R u53 Z2808 53),Z7531,(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),Z4412,(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1473,(R (R Z5692 u48 48) u112 112),Z1473,Z1473⟩,⟨Z2219,Z6721,Z2219,Z2219⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7792,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3498,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z833,(R Z4973 u15 15),Z833,Z833⟩,⟨Z1744,Z5958,Z1744,Z1744⟩,⟨Z2444,Z7078,Z2444,Z2444⟩⟩,⟨⟨Z258,Z3719,Z258,Z258⟩,⟨(R u117 Z1058 117),(R Z5199 u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1952,Z6218,Z1952,Z1952⟩,⟨(R (R Z2715 u100 100) u120 120),Z7305,(R (R Z2715 u100 100) u120 120),(R (R Z2715 u100 100) u120 120)⟩⟩,⟨⟨(R u78 Z467 78),Z3880,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R Z1310 u28 28),(R (R Z5447 u48 48) u112 112),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u57 Z2095 57),Z6533,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z2876 64),Z7612,(R u64 Z2876 64),(R u64 Z2876 64)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4594 u48 48) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u96 Z1527 96),(R (R Z5736 u48 48) u112 112),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R Z2265 u48 48),Z6791,(R Z2265 u48 48),(R Z2265 u48 48)⟩,(R u64 Z3221 64)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3563,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z891,(R Z5042 u15 15),Z891,Z891⟩,⟨Z1802,Z6022,Z1802,Z1802⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7134,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z328 u87 87),Z3753,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1107,(R Z5276 u87 87),Z1107,Z1107⟩,⟨Z1974,Z6294,Z1974,Z1974⟩,⟨(R u117 Z2739 117),Z7414,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z529,(R Z4100 u15 15),Z529,Z529⟩,⟨(R Z1363 u28 28),(R (R Z5525 u48 48) u112 112),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2157,Z6570,Z2157,Z2157⟩,⟨(R u121 Z2944 121),Z7671,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u78 Z696 78),(R (R Z4661 u48 48) u112 112),(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u78 Z1545 78),Z5777,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2302,Z6852,Z2302,Z2302⟩,Z3323⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3613,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z941,Z5093,Z941,Z941⟩,⟨(R u4 Z1836 4),Z6086,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2613,Z7176,Z2613,Z2613⟩⟩,⟨⟨(R u68 Z361 68),Z3794,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1151,(R (R Z5320 u48 48) u112 112),Z1151,Z1151⟩,⟨Z2009,Z6354,Z2009,Z2009⟩,⟨(R u53 Z2757 53),Z7468,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4244 u87 87),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u92 Z1429 92),Z5572,(R u92 Z1429 92),(R u92 Z1429 92)⟩,⟨(R Z2187 u122 122),Z6646,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u57 Z3010 57),Z7751,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z739,(R Z4714 u120 120),Z739,Z739⟩,⟨Z1598,(R (R Z5821 u48 48) u112 112),Z1598,Z1598⟩,⟨Z2345,Z6934,Z2345,Z2345⟩,Z3380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3446,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R (R Z4929 u15 15) u87 87),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨(R u65 Z1700 65),Z5854,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2412,Z7010,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z213 65),Z3682,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u68 Z1008 68),(R (R Z5172 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1929,Z6174,Z1929,Z1929⟩,⟨Z2677,Z7252,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z427 65),Z3854,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u121 Z1274 121),(R (R (R Z5399 u48 48) u112 112) u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2053,Z6453,Z2053,Z2053⟩,⟨(R u53 Z2818 53),Z7553,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u78 Z629 78),(R (R Z4486 u48 48) u112 112),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1487,Z5696,Z1487,Z1487⟩,⟨Z2228,Z6740,Z2228,Z2228⟩,⟨Z3158,Z7806,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3505,(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u65 Z849 65),(R (R (R Z5014 u15 15) u48 48) u112 112),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1761 u100 100),Z5974,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R Z2448 u112 112),Z7110,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u78 Z268 78),Z3727,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1070 u87 87),(R (R (R Z5215 u48 48) u87 87) u112 112),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1961,Z6238,Z1961,Z1961⟩,⟨(R u53 Z2722 53),Z7341,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u78 Z478 78),Z3884,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u92 Z1316 92),Z5479,(R u92 Z1316 92),(R u92 Z1316 92)⟩,⟨(R u121 Z2119 121),Z6542,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z2882,Z7627,Z2882,Z2882⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4622 u48 48) u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1531,(R Z5749 u120 120),Z1531,Z1531⟩,⟨Z2271,Z6812,Z2271,Z2271⟩,(R (R Z3259 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3574,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z903,(R (R (R Z5066 u48 48) u87 87) u112 112),Z903,Z903⟩,⟨(R Z1813 u100 100),Z6042,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2581,Z7150,Z2581,Z2581⟩⟩,⟨⟨(R Z333 u87 87),Z3775,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1116,(R (R (R Z5292 u48 48) u87 87) u112 112),Z1116,Z1116⟩,⟨Z1982,Z6309,Z1982,Z1982⟩,⟨(R u117 Z2743 117),Z7428,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z540,(R Z4116 u15 15),Z540,Z540⟩,⟨(R u92 Z1370 92),Z5536,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨Z2164,Z6582,Z2164,Z2164⟩,⟨(R u57 Z2949 57),Z7683,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z700 78),(R (R Z4666 u48 48) u112 112),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1566,(R (R Z5796 u48 48) u112 112),Z1566,Z1566⟩,⟨Z2316,Z6867,Z2316,Z2316⟩,Z3341⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3632,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨(R Z964 u87 87),(R (R Z5108 u48 48) u112 112),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u53 Z1874 53),Z6106,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2634,Z7192,Z2634,Z2634⟩⟩,⟨⟨(R u68 Z371 68),Z3801,(R u68 Z371 68),(R u68 Z371 68)⟩,⟨Z1186,Z5330,Z1186,Z1186⟩,⟨Z2014,Z6370,Z2014,Z2014⟩,⟨(R u53 Z2761 53),Z7477,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u68 Z583 68),(R (R Z4286 u48 48) u112 112),(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R u96 (R u92 Z1433 92) 96),(R (R Z5656 u48 48) u112 112),(R u96 (R u92 Z1433 92) 96),(R u96 (R u92 Z1433 92) 96)⟩,⟨Z2193,Z6662,Z2193,Z2193⟩,⟨(R u57 Z3014 57),Z7759,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨Z743,Z4731,Z743,Z743⟩,⟨(R u96 Z1635 96),Z5837,(R u96 Z1635 96),(R u96 Z1635 96)⟩,⟨Z2353,Z6953,Z2353,Z2353⟩,Z3386⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3472,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4938 u15 15),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z1723,Z5861,Z1723,Z1723⟩,⟨(R (R Z2423 u15 15) u48 48),Z7032,(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩⟩,⟨⟨Z225,Z3690,Z225,Z225⟩,⟨(R u68 Z1015 68),(R (R Z5176 u48 48) u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1937,Z6193,Z1937,Z1937⟩,⟨Z2690,Z7261,Z2690,Z2690⟩⟩,⟨⟨Z436,Z3866,Z436,Z436⟩,⟨(R u121 Z1280 121),Z5403,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R (R Z2077 u100 100) u112 112) u120 120),Z6466,(R (R (R Z2077 u100 100) u112 112) u120 120),(R (R (R Z2077 u100 100) u112 112) u120 120)⟩,⟨(R u53 Z2822 53),Z7576,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u78 Z634 78),Z4511,(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1498,Z5707,Z1498,Z1498⟩,⟨(R Z2238 u123 123),Z6754,(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨(R u64 Z3174 64),Z7827,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3531,(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z864,(R (R (R Z5022 u15 15) u48 48) u112 112),Z864,Z864⟩,⟨Z1765,Z5990,Z1765,Z1765⟩,⟨Z2453,Z7114,Z2453,Z2453⟩⟩,⟨⟨Z281,Z3733,Z281,Z281⟩,⟨Z1084,(R (R (R Z5251 u48 48) u87 87) u112 112),Z1084,Z1084⟩,⟨Z1965,Z6254,Z1965,Z1965⟩,⟨(R u53 Z2726 53),Z7375,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z490,Z3891,Z490,Z490⟩,⟨(R u92 Z1325 92),(R (R (R Z5490 u48 48) u112 112) u120 120),(R u92 Z1325 92),(R u92 Z1325 92)⟩,⟨(R u121 Z2126 121),Z6550,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2926 57),Z7649,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u78 Z688 78),Z4640,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨(R u78 Z1536 78),Z5762,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6823,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,(R u64 Z3266 64)⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3591,(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z914,Z5079,Z914,Z914⟩,⟨Z1817,Z6061,Z1817,Z1817⟩,⟨Z2599,Z7158,Z2599,Z2599⟩⟩,⟨⟨(R u4 Z340 4),Z3782,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1125,(R (R (R Z5296 u48 48) u87 87) u112 112),Z1125,Z1125⟩,⟨Z1986,Z6322,Z1986,Z1986⟩,⟨(R u117 Z2748 117),Z7447,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z545,Z4172,Z545,Z545⟩,⟨Z1378,Z5564,Z1378,Z1378⟩,⟨Z2171,Z6610,Z2171,Z2171⟩,⟨(R u57 Z2953 57),Z7737,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u78 Z704 78),(R (R Z4672 u48 48) u112 112),(R u78 Z704 78),(R u78 Z704 78)⟩,⟨(R u96 Z1582 96),(R (R Z5800 u48 48) u112 112),(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨Z2321,Z6879,Z2321,Z2321⟩,Z3355⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3639,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨(R Z969 u87 87),(R (R Z5131 u48 48) u112 112),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u117 Z1900 117),Z6122,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2649,Z7205,Z2649,Z2649⟩⟩,⟨⟨(R u68 Z378 68),Z3808,(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u96 Z1219 96),Z5339,(R u96 Z1219 96),(R u96 Z1219 96)⟩,⟨Z2022,Z6386,Z2022,Z2022⟩,⟨(R u117 Z2785 117),Z7503,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u68 Z590 68),Z4352,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u96 (R u92 Z1439 92) 96),(R (R Z5673 u48 48) u112 112),(R u96 (R u92 Z1439 92) 96),(R u96 (R u92 Z1439 92) 96)⟩,⟨Z2197,Z6678,Z2197,Z2197⟩,⟨(R u64 Z3069 64),Z7772,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨Z747,(R Z4906 u15 15),Z747,Z747⟩,⟨(R u96 (R u92 Z1643 92) 96),(R (R Z5841 u48 48) u112 112),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6973,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3422,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z752,(R (R (R Z4914 u15 15) u48 48) u112 112),Z752,Z752⟩,⟨Z1659,(R (R Z5846 u48 48) u112 112),Z1659,Z1659⟩,⟨(R u78 Z2384 78),Z6992,(R u78 Z2384 78),(R u78 Z2384 78)⟩⟩,⟨⟨(R u1 Z181 1),Z3647,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨(R u4 Z982 4),Z5142,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u117 Z1911 117),Z6146,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R Z2665 u123 123),Z7232,(R Z2665 u123 123),(R Z2665 u123 123)⟩⟩,⟨⟨(R u1 Z392 1),Z3830,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 Z1242 57),(R (R Z5375 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2028,Z6414,Z2028,Z2028⟩,⟨(R Z2805 u120 120),Z7523,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R (R Z4396 u48 48) u112 112),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨Z1469,(R (R (R Z5689 u48 48) u112 112) u120 120),Z1469,Z1469⟩,⟨Z2210,Z6702,Z2210,Z2210⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7785,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3491,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 (R u78 Z798 78) 96),(R Z4960 u15 15),(R u96 (R u78 Z798 78) 96),(R u96 (R u78 Z798 78) 96)⟩,⟨Z1737,(R Z5871 u120 120),Z1737,Z1737⟩,⟨Z2441,Z7056,Z2441,Z2441⟩⟩,⟨⟨Z251,Z3710,Z251,Z251⟩,⟨(R u53 Z1032 53),Z5191,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1945,Z6209,Z1945,Z1945⟩,⟨Z2701,Z7285,Z2701,Z2701⟩⟩,⟨⟨(R Z462 u14 14),Z3876,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1296,Z5417,Z1296,Z1296⟩,⟨Z2083,Z6478,Z2083,Z2083⟩,⟨Z2865,Z7599,Z2865,Z2865⟩⟩,⟨⟨Z640,(R (R Z4564 u48 48) u112 112),Z640,Z640⟩,⟨Z1509,(R (R Z5733 u48 48) u112 112),Z1509,Z1509⟩,⟨Z2245,Z6781,Z2245,Z2245⟩,⟨(R Z3208 u128 128),Z7849,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3546,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z885,(R (R (R Z5039 u15 15) u48 48) u112 112),Z885,Z885⟩,⟨Z1789,Z6010,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7131,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z309,Z3741,Z309,Z309⟩,⟨Z1098,(R (R Z5264 u87 87) u120 120),Z1098,Z1098⟩,⟨Z1971,Z6278,Z1971,Z1971⟩,⟨(R u53 Z2736 53),Z7405,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z518 u15 15),(R Z4080 u15 15),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1355,Z5502,Z1355,Z1355⟩,⟨Z2149,Z6560,Z2149,Z2149⟩,⟨(R u121 Z2940 121),Z7663,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z693 78),(R (R Z4656 u48 48) u112 112),(R u78 Z693 78),(R u78 Z693 78)⟩,⟨(R u96 Z1541 96),(R (R Z5771 u48 48) u112 112),(R u96 Z1541 96),(R u96 Z1541 96)⟩,⟨Z2295,Z6844,Z2295,Z2295⟩,Z3317⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3601,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨Z935,Z5087,Z935,Z935⟩,⟨(R u4 Z1831 4),Z6078,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2609,Z7167,Z2609,Z2609⟩⟩,⟨⟨(R u4 Z351 4),Z3789,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1135,(R (R Z5309 u87 87) u120 120),Z1135,Z1135⟩,⟨Z2004,Z6338,Z2004,Z2004⟩,⟨(R u53 Z2754 53),Z7461,(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u4 Z557 4),(R (R (R Z4228 u48 48) u87 87) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u96 (R u92 Z1425 92) 96),(R (R Z5569 u48 48) u112 112),(R u96 (R u92 Z1425 92) 96),(R u96 (R u92 Z1425 92) 96)⟩,⟨(R Z2183 u122 122),Z6634,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z3001 57),Z7746,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z736,(R Z4696 u120 120),Z736,Z736⟩,⟨Z1591,(R (R Z5818 u48 48) u112 112),Z1591,Z1591⟩,⟨Z2336,Z6907,Z2336,Z2336⟩,Z3375⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3430,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z756,(R (R Z4921 u15 15) u87 87),Z756,Z756⟩,⟨(R u65 Z1692 65),(R (R Z5850 u48 48) u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u78 Z2394 78),Z7005,(R u78 Z2394 78),(R u78 Z2394 78)⟩⟩,⟨⟨(R u65 Z207 65),Z3674,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨(R u68 Z1002 68),(R (R Z5158 u48 48) u112 112),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1919,Z6162,Z1919,Z1919⟩,⟨Z2669,Z7249,Z2669,Z2669⟩⟩,⟨⟨(R u65 Z421 65),Z3839,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1268 121),(R (R Z5390 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2033,Z6430,Z2033,Z2033⟩,⟨(R u53 Z2809 53),Z7533,(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u78 Z626 78),Z4414,(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1479,Z5693,Z1479,Z1479⟩,⟨Z2220,Z6725,Z2220,Z2220⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7797,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3500,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z840 65),(R Z4977 u15 15),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1746,Z5962,Z1746,Z1746⟩,⟨Z2445,Z7080,Z2445,Z2445⟩⟩,⟨⟨(R u78 Z262 78),Z3721,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u117 Z1059 117),(R Z5200 u87 87),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1954,Z6222,Z1954,Z1954⟩,⟨(R Z2716 u100 100),Z7310,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u78 Z472 78),Z3881,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨(R Z1311 u28 28),(R (R Z5457 u48 48) u112 112),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u121 Z2112 121),Z6537,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u64 Z2877 64),Z7619,(R u64 Z2877 64),(R u64 Z2877 64)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4596 u48 48) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u96 Z1528 96),(R (R Z5737 u48 48) u112 112),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2266,Z6794,Z2266,Z2266⟩,Z3237⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3566,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z895,(R (R Z5043 u15 15) u120 120),Z895,Z895⟩,⟨Z1803,Z6030,Z1803,Z1803⟩,⟨Z2560,Z7141,Z2560,Z2560⟩⟩,⟨⟨Z329,Z3756,Z329,Z329⟩,⟨Z1108,(R (R (R Z5278 u48 48) u87 87) u112 112),Z1108,Z1108⟩,⟨Z1975,Z6298,Z1975,Z1975⟩,⟨(R u117 Z2740 117),Z7417,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z531,(R Z4104 u15 15),Z531,Z531⟩,⟨(R Z1364 u28 28),Z5530,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2160,Z6574,Z2160,Z2160⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7674,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4662 u48 48) u112 112),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨(R u78 Z1546 78),(R Z5785 u120 120),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨Z2304,Z6853,Z2304,Z2304⟩,Z3327⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3620,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z942,Z5094,Z942,Z942⟩,⟨(R u4 Z1837 4),Z6090,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2621,Z7178,Z2621,Z2621⟩⟩,⟨⟨(R u68 Z365 68),Z3795,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨Z1182,Z5321,Z1182,Z1182⟩,⟨Z2010,Z6361,Z2010,Z2010⟩,⟨(R u53 Z2758 53),Z7469,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4248 u87 87),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨(R u92 Z1430 92),(R Z5583 u120 120),(R u92 Z1430 92),(R u92 Z1430 92)⟩,⟨(R Z2188 u122 122),Z6653,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u57 Z3011 57),Z7755,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z740,(R Z4716 u120 120),Z740,Z740⟩,⟨(R Z1605 u87 87),(R (R Z5822 u48 48) u112 112),(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2346,Z6940,Z2346,Z2346⟩,Z3382⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3469,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z4930 u15 15) u48 48) u87 87) u112 112),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z1706,Z5855,Z1706,Z1706⟩,⟨Z2413,Z7013,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z214 65),Z3683,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u92 (R u68 Z1010 68) 92),(R (R Z5173 u48 48) u112 112),(R u92 (R u68 Z1010 68) 92),(R u92 (R u68 Z1010 68) 92)⟩,⟨Z1931,Z6178,Z1931,Z1931⟩,⟨Z2678,Z7253,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z428 65),Z3859,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u121 Z1276 121),(R (R Z5400 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2055 u48 48),Z6454,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2819 53),Z7554,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4488 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1495,(R Z5698 u120 120),Z1495,Z1495⟩,⟨Z2230,Z6742,Z2230,Z2230⟩,⟨(R u64 Z3170 64),Z7812,(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3506,(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u65 Z851 65),(R Z5015 u15 15),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1762 u100 100),Z5978,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R Z2449 u112 112),Z7111,(R Z2449 u112 112),(R Z2449 u112 112)⟩⟩,⟨⟨(R u78 Z269 78),Z3729,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1076,(R Z5217 u87 87),Z1076,Z1076⟩,⟨Z1962,Z6242,Z1962,Z1962⟩,⟨(R u53 Z2723 53),Z7358,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u78 Z479 78),Z3885,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R u92 Z1317 92),(R (R Z5481 u48 48) u112 112),(R u92 Z1317 92),(R u92 Z1317 92)⟩,⟨(R u121 Z2121 121),Z6545,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2917 57),Z7645,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4624 u48 48) u112 112),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨(R u78 Z1532 78),(R (R Z5754 u48 48) u112 112),(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2272,Z6820,Z2272,Z2272⟩,(R (R Z3260 u123 123) u128 128)⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3575,(R u4 Z148 4),(R u4 Z148 4)⟩,⟨Z908,(R Z5072 u87 87),Z908,Z908⟩,⟨(R Z1814 u100 100),Z6046,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2582,Z7152,Z2582,Z2582⟩⟩,⟨⟨Z334,Z3776,Z334,Z334⟩,⟨Z1120,(R (R (R Z5293 u48 48) u87 87) u112 112),Z1120,Z1120⟩,⟨Z1983,Z6310,Z1983,Z1983⟩,⟨(R u117 Z2744 117),Z7431,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z541,Z4128,Z541,Z541⟩,⟨(R u92 Z1372 92),(R (R Z5544 u48 48) u112 112),(R u92 Z1372 92),(R u92 Z1372 92)⟩,⟨Z2166,Z6594,Z2166,Z2166⟩,⟨(R u57 Z2950 57),Z7685,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z701 78),(R (R Z4668 u48 48) u112 112),(R u78 Z701 78),(R u78 Z701 78)⟩,⟨Z1568,(R (R Z5797 u48 48) u112 112),Z1568,Z1568⟩,⟨Z2318,Z6871,Z2318,Z2318⟩,Z3351⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3633,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨(R Z966 u87 87),(R Z5111 u120 120),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u53 Z1879 53),Z6110,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2635,Z7196,Z2635,Z2635⟩⟩,⟨⟨(R u68 Z372 68),Z3803,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1195,(R (R Z5333 u48 48) u112 112),Z1195,Z1195⟩,⟨Z2018,Z6374,Z2018,Z2018⟩,⟨(R u53 Z2762 53),Z7483,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u92 (R u68 Z586 68) 92),(R Z4300 u120 120),(R u92 (R u68 Z586 68) 92),(R u92 (R u68 Z586 68) 92)⟩,⟨(R u92 Z1435 92),Z5663,(R u92 Z1435 92),(R u92 Z1435 92)⟩,⟨Z2194,Z6665,Z2194,Z2194⟩,⟨(R u57 Z3015 57),Z7760,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨Z744,Z4732,Z744,Z744⟩,⟨(R u96 (R u92 Z1637 92) 96),(R (R Z5838 u48 48) u112 112),(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2354,Z6961,Z2354,Z2354⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3475,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u78 Z785 78),(R (R (R Z4945 u15 15) u48 48) u112 112),(R u78 Z785 78),(R u78 Z785 78)⟩,⟨Z1729,Z5862,Z1729,Z1729⟩,⟨(R (R Z2426 u15 15) u48 48),Z7041,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨Z228,Z3691,Z228,Z228⟩,⟨(R u92 (R u68 Z1016 68) 92),(R (R Z5177 u48 48) u112 112),(R u92 (R u68 Z1016 68) 92),(R u92 (R u68 Z1016 68) 92)⟩,⟨Z1939,Z6194,Z1939,Z1939⟩,⟨Z2691,Z7266,Z2691,Z2691⟩⟩,⟨⟨Z440,Z3868,Z440,Z440⟩,⟨Z1282,Z5407,Z1282,Z1282⟩,⟨(R (R Z2078 u100 100) u112 112),Z6469,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨(R u117 Z2843 117),Z7588,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4526 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1499,(R (R Z5710 u48 48) u112 112),Z1499,Z1499⟩,⟨(R Z2239 u123 123),Z6758,(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3183,Z7837,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3534,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z873,(R (R (R Z5029 u15 15) u48 48) u112 112),Z873,Z873⟩,⟨Z1770,Z5994,Z1770,Z1770⟩,⟨(R u57 (R u53 Z2512 53) 57),Z7115,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z302 u15 15),Z3735,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1087,(R Z5257 u87 87),Z1087,Z1087⟩,⟨Z1966,Z6258,Z1966,Z1966⟩,⟨(R u53 Z2728 53),Z7381,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z493,Z3954,Z493,Z493⟩,⟨(R u92 Z1326 92),(R (R Z5491 u48 48) u112 112),(R u92 Z1326 92),(R u92 Z1326 92)⟩,⟨(R u121 Z2128 121),Z6553,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2927 57),Z7656,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u78 Z689 78),(R (R Z4650 u48 48) u112 112),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u96 Z1537 96),(R Z5764 u120 120),(R u96 Z1537 96),(R u96 Z1537 96)⟩,⟨(R (R Z2290 u100 100) u112 112),Z6825,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,(R u64 Z3269 64)⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3593,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z915,Z5080,Z915,Z915⟩,⟨(R u4 Z1822 4),Z6062,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2602,Z7159,Z2602,Z2602⟩⟩,⟨⟨(R u4 Z341 4),Z3783,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1126,(R (R (R Z5297 u48 48) u87 87) u112 112),Z1126,Z1126⟩,⟨Z1995,Z6326,Z1995,Z1995⟩,⟨(R u117 Z2749 117),Z7449,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z546,Z4182,Z546,Z546⟩,⟨(R Z1393 u123 123),Z5565,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨Z2173,Z6614,Z2173,Z2173⟩,⟨(R u57 Z2954 57),Z7738,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z732,Z4674,Z732,Z732⟩,⟨(R u96 Z1583 96),(R (R Z5801 u48 48) u112 112),(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨Z2323,Z6881,Z2323,Z2323⟩,Z3357⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3641,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z970,Z5133,Z970,Z970⟩,⟨(R u117 Z1903 117),Z6124,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2658,Z7209,Z2658,Z2658⟩⟩,⟨⟨(R u68 Z379 68),Z3809,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u96 Z1222 96),(R (R Z5356 u48 48) u112 112),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2024,Z6390,Z2024,Z2024⟩,⟨(R u117 Z2786 117),Z7504,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u92 (R u68 Z592 68) 92),(R Z4354 u120 120),(R u92 (R u68 Z592 68) 92),(R u92 (R u68 Z592 68) 92)⟩,⟨(R u92 Z1444 92),(R (R Z5680 u48 48) u112 112),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨Z2198,Z6682,Z2198,Z2198⟩,⟨(R Z3076 u28 28),Z7778,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨Z748,(R Z4907 u15 15),Z748,Z748⟩,⟨(R u96 (R u92 Z1644 92) 96),(R (R Z5842 u48 48) u112 112),(R u96 (R u92 Z1644 92) 96),(R u96 (R u92 Z1644 92) 96)⟩,⟨Z2379,Z6974,Z2379,Z2379⟩,Z3415⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36360 ok36360)
