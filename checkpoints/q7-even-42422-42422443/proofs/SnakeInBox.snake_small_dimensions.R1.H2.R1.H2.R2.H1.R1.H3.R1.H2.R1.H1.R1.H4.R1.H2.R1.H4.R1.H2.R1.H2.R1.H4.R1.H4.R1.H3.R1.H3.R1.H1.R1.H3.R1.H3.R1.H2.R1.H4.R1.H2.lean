import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1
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
private def s41523 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309863) (lf 6789194534027151147028) (lf 90117)) (node (lf 10625612833327407104016) (lf 136348368306240) (lf 10625612833327407104016) (lf 10625612833327407104016)) (node (lf 4362592317) (lf 918828888426643500) (lf 4362592317) (lf 4362592317)) (node (lf 9076870067985174806694) (lf 140754333909014) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1384581) (lf 3318163) (lf 7010609509406131847194) (lf 1384581)) (node (lf 3959791659) (lf 139647037456480) (lf 3959791659) (lf 3959791659)) (node (lf 15638012101) (lf 9150503897146556252218) (lf 15638012101) (lf 15638012101)) (node (lf 16980484301) (lf 1130524465097834552) (lf 16980484301) (lf 16980484301))) (node (node (lf 11879456911) (lf 4295196677) (lf 1153049059767681072) (lf 11879456911)) (node (lf 96218744414351) (lf 927843783054671900) (lf 96218744414351) (lf 96218744414351)) (node (lf 113263389507728) (lf 9150548943038434689100) (lf 113263389507728) (lf 113263389507728)) (node (lf 16712130791) (lf 8117206980551277395980) (lf 16712130791) (lf 16712130791))) (node (node (lf 837756402512576650) (lf 963864887183458348) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 2039993) (lf 774706001621647390) (lf 2039993) (lf 2039993)) (node (lf 16711884953) (lf 1022401787203895308) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099734106334) (lf 5682272792713718054926) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 1597573) (lf 3391803) (lf 140752387735572) (lf 1597573)) (node (lf 10773348921001831055364) (lf 1035940073407561804) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13624729795) (lf 9372080991117006307372) (lf 13624729795) (lf 13624729795)) (node (lf 136904835915945) (lf 140752723329050) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10403029131) (lf 3342697) (lf 1153049058291286042) (lf 10403029131)) (node (lf 33538393350157) (lf 1144040757645852679) (lf 33538393350157) (lf 33538393350157)) (node (lf 927853687049044106) (lf 1116994970223116346) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16040911023) (lf 1130531062436134972) (lf 16040911023) (lf 16040911023))) (node (node (lf 1220629) (lf 6442680327) (lf 1153025970828460092) (lf 1220629)) (node (lf 35737416605713) (lf 136347495432220) (lf 35737416605713) (lf 35737416605713)) (node (lf 14832836757) (lf 1026933971449806926) (lf 14832836757) (lf 14832836757)) (node (lf 141303956299993) (lf 6789095450437302304780) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 4093878293) (lf 95666437832750) (lf 4093878293) (lf 4093878293)) (node (lf 105015911211163) (lf 9371783745845017919518) (lf 105015911211163) (lf 105015911211163)) (node (lf 53332555702301) (lf 140754333827084) (lf 53332555702301) (lf 53332555702301)) (node (lf 3547567) (lf 8117261024846317568014) (lf 3547567) (lf 3547567)))) (node (node (node (lf 565253) (lf 3178821) (lf 1153018271696814102) (lf 565253)) (node (lf 11745435815) (lf 117656670437462) (lf 11745435815) (lf 11745435815)) (node (lf 15369609413) (lf 918829987535618094) (lf 15369609413) (lf 15369609413)) (node (lf 811083) (lf 1022413883576811558) (lf 811083) (lf 811083))) (node (node (lf 112711552835723) (lf 3449251) (lf 1153018272770555942) (lf 112711552835723)) (node (lf 97318390243469) (lf 1026907583170199580) (lf 97318390243469) (lf 97318390243469)) (node (lf 15906611405) (lf 1117005965339246656) (lf 15906611405) (lf 15906611405)) (node (lf 1908913) (lf 124809469526084) (lf 1908913) (lf 1908913))) (node (node (lf 14429642899) (lf 139646903238684) (lf 8117540274411494113342) (lf 14429642899)) (node (lf 12685090965) (lf 1035941170838618140) (lf 12685090965) (lf 12685090965)) (node (lf 122610110881991) (lf 9298185951520720978006) (lf 122610110881991) (lf 122610110881991)) (node (lf 1007707) (lf 8117360102938608271372) (lf 1007707) (lf 1007707))) (node (node (lf 34636696870935) (lf 927843786745823290) (lf 34636696870935) (lf 34636696870935)) (node (lf 68723570745373) (lf 963857188119035934) (lf 68723570745373) (lf 68723570745373)) (node (lf 6510321753) (lf 1044959917650018318) (lf 6510321753) (lf 6510321753)) (node (lf 3260687) (lf 7010609502809062080526) (lf 3260687) (lf 3260687)))) (node (node (node (lf 204807) (lf 3359063) (lf 999920073622388758) (lf 204807)) (node (lf 7046832169) (lf 136348368306266) (lf 7046832169) (lf 7046832169)) (node (lf 8486466154191170060422) (lf 8486529190285791756334) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 2056363) (lf 1022424879364341808) (lf 2056363) (lf 2056363))) (node (node (lf 113810124955787) (lf 3506559) (lf 1153024870511509552) (lf 113810124955787)) (node (lf 26941189316623) (lf 1135001672419213340) (lf 26941189316623) (lf 26941189316623)) (node (lf 13893165199) (lf 138546787385408) (lf 13893165199) (lf 13893165199)) (node (lf 2023635) (lf 1044959922884509788) (lf 2023635) (lf 2023635))) (node (node (lf 12416393365) (lf 86870479077406) (lf 1153042465382170712) (lf 12416393365)) (node (lf 16577257623) (lf 139646433181724) (lf 16577257623) (lf 16577257623)) (node (lf 9076770979996205891734) (lf 1135032458745249888) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1153060609606910172) (lf 8117450174931155845132) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 999903581552459918) (lf 117656670355520) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823216705567) (lf 783720897457799212) (lf 69823216705567) (lf 69823216705567)) (node (lf 1062977070778040516) (lf 140752723279892) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3244315) (lf 1153040261392826382) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 155655) (lf 3178801) (lf 999895884231999508) (lf 155655)) (node (lf 1335331) (lf 138547391594560) (lf 1335331) (lf 1335331)) (node (lf 35738222010417) (lf 9150548925446248644652) (lf 35738222010417) (lf 35738222010417)) (node (lf 57731273498665) (lf 1022418280818081818) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1646737) (lf 3490145) (lf 1153024869035114522) (lf 1646737)) (node (lf 12550774955) (lf 1117018059967332359) (lf 12550774955) (lf 12550774955)) (node (lf 1663051) (lf 963872580879171642) (lf 1663051) (lf 1663051)) (node (lf 8523735143) (lf 140754334187576) (lf 8523735143) (lf 8523735143))) (node (node (lf 1450129) (lf 112155286536199) (lf 8117423177522647384120) (lf 1450129)) (node (lf 131404458745999) (lf 1026922976333217820) (lf 131404458745999) (lf 131404458745999)) (node (lf 6107586579) (lf 1135019264605634636) (lf 6107586579) (lf 6107586579)) (node (lf 17114783959) (lf 6493920523659648335884) (lf 17114783959) (lf 17114783959))) (node (node (lf 102264984453258) (lf 1026915279751708679) (lf 102264984453258) (lf 102264984453258)) (node (lf 1531963) (lf 9371720695450234617886) (lf 1531963) (lf 1531963)) (node (lf 12765696388745191374874) (lf 1022418279878557708) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 9408965512754617893054) (lf 6936651389728249266190) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1597575) (lf 3522875) (lf 7010456384819777716246) (lf 1597575)) (node (lf 11611185315) (lf 1135019265209892940) (lf 11611185315) (lf 11611185315)) (node (lf 1613893) (lf 837765194645454894) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 1022418281489170468) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 11476787339) (lf 3457387) (lf 999895885305741348) (lf 11476787339)) (node (lf 90671650296583557193433100) (lf 1144050653720461432) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 51132458639373) (lf 9298185936127558189114) (lf 51132458639373) (lf 51132458639373)) (node (lf 1958121) (lf 1022425979815510078) (lf 1958121) (lf 1958121))) (node (node (lf 1220755) (lf 125353386082332) (lf 8117459208518689669180) (lf 1220755)) (node (lf 11215908654132547092496) (lf 963882476215304220) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 120960776290452) (lf 1144027563506270286) (lf 120960776290452) (lf 120960776290452)) (node (lf 136905775325369) (lf 999883789067042828) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 6241624093) (lf 1026916381612605486) (lf 6241624093) (lf 6241624093)) (node (lf 1126003273486385306) (lf 86867458916382) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 12839492372788972978204) (lf 1022407284896333838) (lf 12839492372788972978204) (lf 12839492372788972978204)) (node (lf 3227913) (lf 6936723447322287325198) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1613957) (lf 3342661) (lf 7010609507207108591638) (lf 1613957)) (node (lf 15503515811) (lf 1035945571099918422) (lf 15503515811) (lf 15503515811)) (node (lf 56630687899719) (lf 9298086850338686091310) (lf 56630687899719) (lf 56630687899719)) (node (lf 1958125) (lf 1022421580158320678) (lf 1958125) (lf 1958125))) (node (node (lf 7527046280383705464964) (lf 3375485) (lf 999902482509824038) (lf 7527046280383705464964)) (node (lf 103915460010125) (lf 1144001175226662940) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629901) (lf 117654187327552) (lf 130306960629901) (lf 130306960629901)) (node (lf 958563) (lf 1022435875957178438) (lf 958563) (lf 958563))) (node (node (lf 1677910037) (lf 774706006386376734) (lf 8560280146579838173246) (lf 1677910037)) (node (lf 12617973908) (lf 117653784674332) (lf 12617973908) (lf 12617973908)) (node (lf 119311441649815) (lf 9372062999808240975958) (lf 119311441649815) (lf 119311441649815)) (node (lf 2056379) (lf 8117396131735627300876) (lf 2056379) (lf 2056379))) (node (node (lf 105014032031895) (lf 1026922978548154426) (lf 105014032031895) (lf 105014032031895)) (node (lf 139100906021037) (lf 1144001175227154462) (lf 139100906021037) (lf 139100906021037)) (node (lf 843875) (lf 1022401787740766228) (lf 843875) (lf 843875)) (node (lf 3195157) (lf 1153024868229808142) (lf 3195157) (lf 3195157)))) (node (node (node (lf 204817) (lf 3490135) (lf 1153049058022850582) (lf 204817)) (node (lf 12416524455) (lf 139646903238746) (lf 12416524455) (lf 12416524455)) (node (lf 4899528773) (lf 9371981913024715604014) (lf 4899528773) (lf 4899528773)) (node (lf 7315693645) (lf 124809469362224) (lf 7315693645) (lf 7315693645))) (node (node (lf 7600770206283894702214) (lf 86870344319004) (lf 999903582692556848) (lf 7600770206283894702214)) (node (lf 61027123585039) (lf 918829986595848220) (lf 61027123585039) (lf 61027123585039)) (node (lf 113813078204559) (lf 1135032458745249856) (lf 113813078204559) (lf 113813078204559)) (node (lf 137455464104146) (lf 127558584352872) (lf 137455464104146) (lf 137455464104146))) (node (node (lf 1269787) (lf 1116979578067157022) (lf 140752388325468) (lf 1269787)) (node (lf 135252279607446) (lf 138546787385372) (lf 135252279607446) (lf 135252279607446)) (node (lf 53332287348809) (lf 1144040757645852768) (lf 53332287348809) (lf 53332287348809)) (node (lf 2089087) (lf 1153040261258608652) (lf 2089087) (lf 2089087))) (node (node (lf 4362330141) (lf 9060433984) (lf 4362330141) (lf 4362330141)) (node (lf 12819325103) (lf 7896044227642150830124) (lf 12819325103) (lf 12819325103)) (node (lf 1892455) (lf 1022408384944848918) (lf 1892455) (lf 1892455)) (node (lf 3178785) (lf 140752387686414) (lf 3178785) (lf 3178785))))) (node (node (node (node (lf 286731) (lf 3309873) (lf 1153022669609173012) (lf 286731)) (node (lf 11208532131) (lf 139646432968711) (lf 11208532131) (lf 11208532131)) (node (lf 11806208975238779568176) (lf 1035922479141093420) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 66527500738601) (lf 1022424877887946778) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 7379454317793767374980) (lf 3457381) (lf 1153025968546758682) (lf 7379454317793767374980)) (node (lf 11745452171) (lf 1144039658604183652) (lf 11745452171) (lf 11745452171)) (node (lf 6107553867) (lf 9150548933142830039098) (lf 6107553867) (lf 6107553867)) (node (lf 8523735087) (lf 1022425979681292348) (lf 8523735087) (lf 8523735087))) (node (node (lf 1812127763) (lf 113258757996572) (lf 999920075904090168) (lf 1812127763)) (node (lf 8781505959783715651726) (lf 1144016568389681180) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 14430134467) (lf 1135019264605683788) (lf 14430134467) (lf 14430134467)) (node (lf 2023639) (lf 7231790286609372577804) (lf 2023639) (lf 2023639))) (node (node (lf 4093878299) (lf 1135001673158066220) (lf 4093878299) (lf 4093878299)) (node (lf 32439015923739) (lf 9371729702649489375262) (lf 32439015923739) (lf 32439015923739)) (node (lf 1810525) (lf 1022425976460066828) (lf 1810525) (lf 1810525)) (node (lf 17249050873) (lf 8117243010447808053262) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 1335443) (lf 3309885) (lf 1153006177068728342) (lf 1335443)) (node (lf 15369314469) (lf 113258623926350) (lf 15369314469) (lf 15369314469)) (node (lf 97926681079912863791333380) (lf 963865983540789294) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9150634525732254580904) (lf 1022425978070679588) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 7453250302387237781643) (lf 3482023) (lf 999902482375606308) (lf 7453250302387237781643)) (node (lf 90673421238059478307602444) (lf 774706000279355420) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 100344827939107644646129676) (lf 9372080998813587701818) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1958065) (lf 138003609010238) (lf 1958065) (lf 1958065))) (node (node (lf 84023517438318590189256710) (lf 126452897726492) (lf 999917877149237308) (lf 84023517438318590189256710)) (node (lf 11879702697) (lf 1035940071326973980) (lf 11879702697) (lf 11879702697)) (node (lf 1761367) (lf 117654187360342) (lf 1761367) (lf 1761367)) (node (lf 1153058410315186392) (lf 8117306059743079727116) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 1302559) (lf 1116988373152940039) (lf 1302559) (lf 1302559)) (node (lf 35738222026781) (lf 1116979577060065310) (lf 35738222026781) (lf 35738222026781)) (node (lf 122609976598687) (lf 1022420479036063758) (lf 122609976598687) (lf 122609976598687)) (node (lf 3178765) (lf 7969786151448175050766) (lf 3178765) (lf 3178765)))) (node (node (node (lf 319495) (lf 3260743) (lf 1153024868766679062) (lf 319495)) (node (lf 2751782949) (lf 1144031962022789206) (lf 2751782949) (lf 2751782949)) (node (lf 56630687948871) (lf 95663954804782) (lf 56630687948871) (lf 56630687948871)) (node (lf 1941675) (lf 1022438072832983078) (lf 1941675) (lf 1941675))) (node (node (lf 43433863667727) (lf 3473789) (lf 140752387883046) (lf 43433863667727)) (node (lf 6936768500368374268044) (lf 918828887084204060) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1504262753983479878) (lf 1144031961552699456) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 974931) (lf 140752723689542) (lf 974931) (lf 974931))) (node (node (lf 204821) (lf 86870344597534) (lf 1153030369411907652) (lf 204821)) (node (lf 12819308695) (lf 1117010363385823260) (lf 12819308695) (lf 12819308695)) (node (lf 118211661586583) (lf 138546787385434) (lf 118211661586583) (lf 118211661586583)) (node (lf 14020088513050675347548) (lf 8117414146134136815628) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 122608365592731) (lf 1135009369739460666) (lf 122608365592731) (lf 122608365592731)) (node (lf 35738356244527) (lf 1134993975838244894) (lf 35738356244527) (lf 35738356244527)) (node (lf 1859747) (lf 1022418280415428628) (lf 1859747) (lf 1859747)) (node (lf 3162391) (lf 1153025967741452302) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598057) (lf 3342681) (lf 6789194537325686030362) (lf 598057)) (node (lf 15637749925) (lf 126452763508832) (lf 15637749925) (lf 15637749925)) (node (lf 7047028805) (lf 102260621705274) (lf 7047028805) (lf 7047028805)) (node (lf 7315497005) (lf 140749300523056) (lf 7315497005) (lf 7315497005))) (node (node (lf 1187857) (lf 94566925828124) (lf 8117459201921619902512) (lf 1187857)) (node (lf 97318524510375) (lf 95663954444316) (lf 97318524510375) (lf 97318524510375)) (node (lf 131406606491791) (lf 1144040757645852736) (lf 131406606491791) (lf 131406606491791)) (node (lf 2023543) (lf 140753059471464) (lf 2023543) (lf 2023543))) (node (node (lf 50031738724379) (lf 783720902088310828) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524816023577) (lf 1135032458745249820) (lf 66524816023577) (lf 66524816023577)) (node (lf 66526963769369) (lf 9371981942711529554020) (lf 66526963769369) (lf 66526963769369)) (node (lf 1720444884832075838) (lf 140752387670028) (lf 1720444884832075838) (lf 1720444884832075838))) (node (node (lf 6510092319) (lf 9060483136) (lf 6510092319) (lf 6510092319)) (node (lf 140200551866543) (lf 9150422824656682041388) (lf 140200551866543) (lf 140200551866543)) (node (lf 108203214755541699262988326) (lf 1022424877619511318) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3178789) (lf 7969669061156398088212) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277113) (lf 8117423157731438084116) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 112159112249420) (lf 1351717) (lf 1351717)) (node (lf 5570601027) (lf 9298185928430976794668) (lf 5570601027) (lf 5570601027)) (node (lf 15638257893) (lf 1130524463084568602) (lf 15638257893) (lf 15638257893))) (node (node (lf 2885787659) (lf 3457383) (lf 999920073890824218) (lf 2885787659)) (node (lf 1417261) (lf 1135033558861054054) (lf 1417261) (lf 1417261)) (node (lf 13758980291) (lf 1135009369000984634) (lf 13758980291) (lf 13758980291)) (node (lf 1958095) (lf 1130524465366270012) (lf 1958095) (lf 1958095))) (node (node (lf 10403111059) (lf 8926216220) (lf 7305766440476973973564) (lf 10403111059)) (node (lf 35737416622125) (lf 6040322076) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564352149) (lf 963883576398102606) (lf 14564352149) (lf 14564352149)) (node (lf 13872496543863466164280) (lf 8117243009348296425484) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 51129237069845) (lf 95666571837486) (lf 51129237069845) (lf 51129237069845)) (node (lf 94905178115550791936065562) (lf 837756398149779486) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 68725718605901) (lf 122055186735116) (lf 68725718605901) (lf 68725718605901)) (node (lf 3227907) (lf 6789095451536813932558) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1089541) (lf 3375425) (lf 7010555464011580047382) (lf 1089541)) (node (lf 10846892702916925472774) (lf 1117005966212005966) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 125907840311491) (lf 1035923578652459054) (lf 125907840311491) (lf 125907840311491)) (node (lf 892971) (lf 124809469263908) (lf 892971) (lf 892971))) (node (node (lf 81000833945388945089052676) (lf 3252619) (lf 1153042461892509732) (lf 81000833945388945089052676)) (node (lf 103915460059301) (lf 918821190502694940) (lf 103915460059301) (lf 103915460059301)) (node (lf 112713566560397) (lf 1117004865827602496) (lf 112713566560397) (lf 112713566560397)) (node (lf 17248919729) (lf 1022425980218163268) (lf 17248919729) (lf 17248919729))) (node (node (lf 10671562903) (lf 138546786828293) (lf 1153042463503122492) (lf 10671562903)) (node (lf 797232803100295312) (lf 963883575726948380) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 12618104419557713690646) (lf 1117010363385905238) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 1153058409375531192) (lf 1153012773467504652) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 2080563215) (lf 102258876825605) (lf 2080563215) (lf 2080563215)) (node (lf 68723570860061) (lf 918821191845249054) (lf 68723570860061) (lf 68723570860061)) (node (lf 122609909481630) (lf 1022438071222370318) (lf 122609909481630) (lf 122609909481630)) (node (lf 3293453) (lf 1153018271159943182) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1368199) (lf 3408207) (lf 999906879482658838) (lf 1368199)) (node (lf 3288670245) (lf 9060483162) (lf 3288670245) (lf 3288670245)) (node (lf 127007486173379) (lf 1035923578652721198) (lf 127007486173379) (lf 127007486173379)) (node (lf 1958059) (lf 140752723427366) (lf 1958059) (lf 1958059))) (node (node (lf 81605370723245044590043142) (lf 3383707) (lf 7010609521500759752752) (lf 81605370723245044590043142)) (node (lf 8707709974640019669132) (lf 94564442800156) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13893198023) (lf 139646433181760) (lf 13893198023) (lf 13893198023)) (node (lf 679987) (lf 140752723837016) (lf 679987) (lf 679987))) (node (node (lf 5973155865) (lf 963857190602063902) (lf 999920076843614278) (lf 5973155865)) (node (lf 16577405079) (lf 125351037190172) (lf 16577405079) (lf 16577405079)) (node (lf 135804116066455) (lf 1117019159478976602) (lf 135804116066455) (lf 135804116066455)) (node (lf 114852565098911132447113276) (lf 7969849200743446724620) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 122608365592719) (lf 112159246352448) (lf 122608365592719) (lf 122608365592719)) (node (lf 69823350956079) (lf 9298194927933650157598) (lf 69823350956079) (lf 69823350956079)) (node (lf 107598678076773038304280612) (lf 1022438071625023508) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3293463) (lf 8117459183229922230286) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1384583) (lf 3473755) (lf 1153018271965249562) (lf 1384583)) (node (lf 8560118009301034123428) (lf 138547391594592) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 14564270279) (lf 1116994970222854202) (lf 14564270279) (lf 14564270279)) (node (lf 1941677) (lf 1022424879901212728) (lf 1941677) (lf 1941677))) (node (node (lf 139277) (lf 95660598853639) (lf 1153040263674527792) (lf 139277)) (node (lf 131403519221927) (lf 1135002771930857500) (lf 131403519221927) (lf 131403519221927)) (node (lf 1695945) (lf 927853679867445324) (lf 1695945) (lf 1695945)) (node (lf 8523800679) (lf 6493893502061884063756) (lf 8523800679) (lf 8523800679))) (node (node (lf 85231410240267290920763402) (lf 94562295316487) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 11511308769138242289688) (lf 1144040757645852700) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 14564384969) (lf 9372063008604333998182) (lf 14564384969) (lf 14564384969)) (node (lf 141304358887647) (lf 7010429358823966933006) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 6509797393) (lf 126450682822661) (lf 6509797393) (lf 6509797393)) (node (lf 17114325151) (lf 1026915279751872556) (lf 17114325151) (lf 17114325151)) (node (lf 128108608413863) (lf 124809469149206) (lf 128108608413863) (lf 128108608413863)) (node (lf 3162407) (lf 8117261028144852451348) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 155653) (lf 3375405) (lf 6936768486617095995412) (lf 155653)) (node (lf 10625756948515482959888) (lf 136347495432199) (lf 10625756948515482959888) (lf 10625756948515482959888)) (node (lf 35738356228145) (lf 9150503889449974857772) (lf 35738356228145) (lf 35738356228145)) (node (lf 1908841) (lf 1022407285701640218) (lf 1908841) (lf 1908841))) (node (node (lf 1646725) (lf 3375457) (lf 7969840201240773361690) (lf 1646725)) (node (lf 3959808043) (lf 1035953267547095140) (lf 3959808043) (lf 3959808043)) (node (lf 1777865) (lf 7896134307331279798330) (lf 1777865) (lf 1777865)) (node (lf 16980484269) (lf 124809469427768) (lf 16980484269) (lf 16980484269))) (node (node (lf 1187983) (lf 8926003228) (lf 8117414170323392626744) (lf 1187983)) (node (lf 105015105904783) (lf 963872580610506780) (lf 105015105904783) (lf 105015105904783)) (node (lf 1728595) (lf 112156629221452) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 1152999579327774732) (lf 16712130775) (lf 16712130775))) (node (node (lf 86871821664394) (lf 94566926204972) (lf 86871821664394) (lf 86871821664394)) (node (lf 16711622825) (lf 774706003769131038) (lf 16711622825) (lf 16711622825)) (node (lf 1117012018962432152) (lf 1022407284762116108) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 9445881521099734106302) (lf 6124994650483552600078) (lf 9445881521099734106302) (lf 9445881521099734106302)))) (node (node (node (lf 1138823) (lf 3440955) (lf 6493947550754970746902) (lf 1138823)) (node (lf 10773348923201055662084) (lf 1035940073541779532) (lf 10773348923201055662084) (lf 10773348923201055662084)) (node (lf 14161600707) (lf 837765192497971246) (lf 14161600707) (lf 14161600707)) (node (lf 16712016101) (lf 140754333941786) (lf 16712016101) (lf 16712016101))) (node (node (lf 11476770955) (lf 3359083) (lf 1153012775078117412) (lf 11476770955)) (node (lf 33538124849165) (lf 1144040758250029158) (lf 33538124849165) (lf 33538124849165)) (node (lf 1679437) (lf 1135009369001033786) (lf 1679437) (lf 1679437)) (node (lf 17114718415) (lf 140752723607612) (lf 17114718415) (lf 17114718415))) (node (node (lf 10182728842672787832836) (lf 9060483100) (lf 999906882032795708) (lf 10182728842672787832836)) (node (lf 91880723694654925561987088) (lf 138546787123228) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14564237461) (lf 1035941170838765646) (lf 14564237461) (lf 14564237461)) (node (lf 141303956299961) (lf 6936669403027247153164) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 6241361941) (lf 95666437881902) (lf 6241361941) (lf 6241361941)) (node (lf 1126004373065261226) (lf 918821190502973470) (lf 1126004373065261226) (lf 1126004373065261226)) (node (lf 68725987057693) (lf 1022398488803180558) (lf 68725987057693) (lf 68725987057693)) (node (lf 3383707) (lf 999883789201260558) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1155205) (lf 3195205) (lf 8117396137233185439766) (lf 1155205)) (node (lf 127005338443943) (lf 117656804655190) (lf 127005338443943) (lf 127005338443943)) (node (lf 8412634141899923931268) (lf 918829987938271278) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 811051) (lf 1022418281623388198) (lf 811051) (lf 811051))) (node (node (lf 112711552868493) (lf 3473785) (lf 1153022670817132582) (lf 112711552868493)) (node (lf 130304007577765) (lf 1035914782559158300) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832738445) (lf 1135020364117164096) (lf 14832738445) (lf 14832738445)) (node (lf 2105521) (lf 1044959921273897028) (lf 2105521) (lf 2105521))) (node (node (lf 14429708439) (lf 139646432673799) (lf 999917877283455038) (lf 14429708439)) (node (lf 12416491669) (lf 1117005965339246620) (lf 12416491669) (lf 12416491669)) (node (lf 135804653084887) (lf 9150621006130030886998) (lf 135804653084887) (lf 135804653084887)) (node (lf 1007675) (lf 999895883695128588) (lf 1007675) (lf 1007675))) (node (node (lf 34636696870927) (lf 102263507599418) (lf 34636696870927) (lf 34636696870927)) (node (lf 11658900736126696652828) (lf 9150548917749667250206) (lf 11658900736126696652828) (lf 11658900736126696652828)) (node (lf 193520556802136) (lf 140752723230734) (lf 193520556802136) (lf 193520556802136)) (node (lf 3293455) (lf 7969840194643703595022) (lf 3293455) (lf 3293455)))) (node (node (node (lf 335879) (lf 3408215) (lf 1153042460952985622) (lf 335879)) (node (lf 7046897705) (lf 136347495645191) (lf 7046897705) (lf 7046897705)) (node (lf 8486466157489772093574) (lf 9371972905825460846638) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 1663147) (lf 1022425978875985968) (lf 1663147) (lf 1663147))) (node (node (lf 113811198697611) (lf 3539327) (lf 7231979457584931782704) (lf 113811198697611)) (node (lf 34637904994319) (lf 1144008871808172060) (lf 34637904994319) (lf 34637904994319)) (node (lf 16040845519) (lf 139646433230912) (lf 16040845519) (lf 16040845519)) (node (lf 2056419) (lf 1130531064583618652) (lf 2056419) (lf 2056419))) (node (node (lf 14563877013) (lf 1026907585385365534) (lf 140752388292696) (lf 14563877013)) (node (lf 104465954029718) (lf 125351037239324) (lf 104465954029718) (lf 104465954029718)) (node (lf 9076798002144061472918) (lf 1144039658134208608) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1153060609606910140) (lf 8117459182130410602508) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 999903581552427150) (lf 117653516058631) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823216607263) (lf 783720899605282860) (lf 69823216607263) (lf 69823216607263)) (node (lf 1062977070778040484) (lf 140754333892628) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3277083) (lf 999920073085517838) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 286727) (lf 3211569) (lf 1153018271562596372) (lf 286727)) (node (lf 2617548835) (lf 138547525812288) (lf 2617548835) (lf 2617548835)) (node (lf 4362575929) (lf 94564443177004) (lf 4362575929) (lf 4362575929)) (node (lf 66527500755017) (lf 1022420479841370138) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 1384601) (lf 3514795) (lf 7969849208440028119066) (lf 1384601)) (node (lf 11611234443) (lf 1135032459349426276) (lf 11611234443) (lf 11611234443)) (node (lf 5302231115) (lf 963872581281824826) (lf 5302231115) (lf 5302231115)) (node (lf 7449927759) (lf 1022421581634715708) (lf 7449927759) (lf 7449927759))) (node (node (lf 1204243) (lf 112159246352412) (lf 999903583229427768) (lf 1204243)) (node (lf 7010555477762724118670) (lf 1035930175722176540) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 1761491) (lf 1144026463994593356) (lf 1761491) (lf 1761491)) (node (lf 2089207) (lf 6789068428839538032652) (lf 2089207) (lf 2089207))) (node (node (lf 837756402512576650) (lf 1035922481221517356) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638710399003) (lf 6862972508620426952734) (lf 34638710399003) (lf 34638710399003)) (node (lf 12765696388745191309338) (lf 1022420478901846028) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 141304359002361) (lf 7010438366023221690382) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 1204363) (lf 3195197) (lf 7231817313704694988822) (lf 1204363)) (node (lf 15369281699) (lf 1144026464464650316) (lf 15369281699) (lf 15369281699)) (node (lf 55530505150531) (lf 9150422825756193669166) (lf 55530505150531) (lf 55530505150531)) (node (lf 136904835899561) (lf 1022420480512458788) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 13624270987) (lf 3506539) (lf 1153018272636338212) (lf 13624270987)) (node (lf 90673421238059478307651620) (lf 1144050653250650119) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 59929625468941) (lf 9371972912422530613306) (lf 59929625468941) (lf 59929625468941)) (node (lf 16040927409) (lf 1022435875420307518) (lf 16040927409) (lf 16040927409))) (node (node (lf 1253525) (lf 126450682527749) (lf 8560181066288524214332) (lf 1253525)) (node (lf 97318524526761) (lf 112156226453532) (lf 97318524526761) (lf 97318524526761)) (node (lf 118761350267028) (lf 9298194954321929224270) (lf 118761350267028) (lf 118761350267028)) (node (lf 141303956185305) (lf 8559982881516640485388) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 33537050976269) (lf 1035923580733145134) (lf 33537050976269) (lf 33537050976269)) (node (lf 1126004372998013082) (lf 86867861569566) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 16980353229) (lf 1022408384407977998) (lf 16980353229) (lf 16980353229)) (node (lf 3260681) (lf 8117315068041846112270) (lf 3260681) (lf 3260681)))) (node (node (node (lf 1105927) (lf 3162439) (lf 7969840199041750106134) (lf 1105927)) (node (lf 15503581351) (lf 1117010364258517078) (lf 15503581351) (lf 15503581351)) (node (lf 47834057990211) (lf 963865984212058158) (lf 47834057990211) (lf 47834057990211)) (node (lf 1941731) (lf 1022424878693253158) (lf 1941731) (lf 1941731))) (node (node (lf 918828891447050372) (lf 3391869) (lf 1153024869840420902) (lf 918828891447050372)) (node (lf 130304812884133) (lf 783720896249823260) (lf 130304812884133) (lf 130304812884133)) (node (lf 8707854107422429315212) (lf 1035945568885194816) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 958547) (lf 1022438074980466758) (lf 958547) (lf 958547))) (node (node (lf 204823) (lf 783713205506916382) (lf 1153042463637340222) (lf 204823)) (node (lf 12349374612) (lf 117654187327516) (lf 12349374612) (lf 12349374612)) (node (lf 135804250415255) (lf 125351037239386) (lf 135804250415255) (lf 135804250415255)) (node (lf 2072701) (lf 1153022669072302092) (lf 2072701) (lf 2072701))) (node (node (lf 122606218076311) (lf 1026922978682372154) (lf 122606218076311) (lf 122606218076311)) (node (lf 16980091053) (lf 1026907583170740254) (lf 16980091053) (lf 16980091053)) (node (lf 1876195) (lf 1022407285298987028) (lf 1876195) (lf 1876195)) (node (lf 3227925) (lf 7969849201842958352398) (lf 3227925) (lf 3227925)))) (node (node (node (lf 335889) (lf 3178841) (lf 8117306067439661121562) (lf 335889)) (node (lf 15637749927) (lf 125353251864672) (lf 15637749927) (lf 15637749927)) (node (lf 5973286983) (lf 9298276001523035996206) (lf 5973286983) (lf 5973286983)) (node (lf 7315693613) (lf 1044959919931719728) (lf 7315693613) (lf 7315693613))) (node (node (lf 7600842263877932630150) (lf 86863432089607) (lf 8560145030894435418160) (lf 7600842263877932630150)) (node (lf 91277957943850287122169894) (lf 927837185984806940) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 122609439694991) (lf 1144039658134208576) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389599349) (lf 17181687907) (lf 8389599349) (lf 8389599349))) (node (node (lf 32437673631771) (lf 1134993976442454046) (lf 140753059430504) (lf 32437673631771)) (node (lf 135252682260630) (lf 139646433230876) (lf 135252682260630) (lf 135252682260630)) (node (lf 66526963769431) (lf 1135043453861691488) (lf 66526963769431) (lf 66526963769431)) (node (lf 1720444884832141422) (lf 999920072951300108) (lf 1720444884832141422) (lf 1720444884832141422))) (node (node (lf 6509813789) (lf 6442975237) (lf 6509813789) (lf 6509813789)) (node (lf 12819325087) (lf 837764094731173932) (lf 12819325087) (lf 12819325087)) (node (lf 57731273252903) (lf 1022418280549646358) (lf 57731273252903) (lf 57731273252903)) (node (lf 3211553) (lf 1153049057485979662) (lf 3211553) (lf 3211553))))) (node (node (node (node (lf 548875) (lf 3178809) (lf 8117414150532183326740) (lf 548875)) (node (lf 11476967587) (lf 139647037456448) (lf 11476967587) (lf 11476967587)) (node (lf 1597507) (lf 1116987273641721900) (lf 1597507) (lf 1597507)) (node (lf 13282128667113555558440) (lf 1022425977399590938) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1138699) (lf 3359079) (lf 8117459189826991996954) (lf 1138699)) (node (lf 12550758563) (lf 1144039658134208519) (lf 12550758563) (lf 12550758563)) (node (lf 6107521091) (lf 9298122885732774887482) (lf 6107521091) (lf 6107521091)) (node (lf 7449731119) (lf 1130512370738184252) (lf 7449731119) (lf 7449731119))) (node (node (lf 10134659219) (lf 117656670355484) (lf 1153042463234687032) (lf 10134659219)) (node (lf 8781505959783715618958) (lf 112155286831132) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 14430134419) (lf 1144026463994642508) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 8117234002149041668108) (lf 2039929) (lf 2039929))) (node (node (lf 6241361947) (lf 1144008872278605868) (lf 6241361947) (lf 6241361947)) (node (lf 94905178124558541550665770) (lf 837756396404949022) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 53332555817037) (lf 1022435872064864268) (lf 53332555817037) (lf 53332555817037)) (node (lf 141304291885304) (lf 999881590177972238) (lf 141304291885304) (lf 141304291885304)))) (node (node (node (lf 1597587) (lf 3162431) (lf 999889287296352278) (lf 1597587)) (node (lf 15369347237) (lf 113258758144078) (lf 15369347237) (lf 15369347237)) (node (lf 11953940559313576148996) (lf 95663551938606) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 909421) (lf 1022435873675477028) (lf 909421) (lf 909421))) (node (node (lf 1155085) (lf 3359091) (lf 1153024869706203172) (lf 1155085)) (node (lf 97318390292645) (lf 783713199668314140) (lf 97318390292645) (lf 97318390292645)) (node (lf 13758980293) (lf 963882476215304256) (lf 13758980293) (lf 13758980293)) (node (lf 17248919785) (lf 1044959920871243838) (lf 17248919785) (lf 17248919785))) (node (node (lf 10256777027746147745798) (lf 136348368306204) (lf 1153040264479834172) (lf 10256777027746147745798)) (node (lf 11879702673) (lf 1117004865827602460) (lf 11879702673) (lf 11879702673)) (node (lf 48934106488855) (lf 1117010363385856086) (lf 48934106488855) (lf 48934106488855)) (node (lf 1153058410315186360) (lf 999889286625263628) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 2080595991) (lf 1116988374160179246) (lf 2080595991) (lf 2080595991)) (node (lf 68723839311931) (lf 1134993975837982750) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699579551) (lf 1022424877082640398) (lf 140202699579551) (lf 140202699579551)) (node (lf 3195149) (lf 8117360104038119899150) (lf 3195149) (lf 3195149)))) (node (node (node (lf 581639) (lf 3342663) (lf 8117423158830949711894) (lf 581639)) (node (lf 3288670247) (lf 6443188229) (lf 3288670247) (lf 3288670247)) (node (lf 98530627489893313900199942) (lf 1116988373153300526) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1958115) (lf 1130524463889874982) (lf 1958115) (lf 1958115))) (node (node (lf 81604190059559036492267526) (lf 3506557) (lf 8117396151526836600880) (lf 81604190059559036492267526)) (node (lf 8707709976289488486564) (lf 927836086473162780) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12322920480632667160590) (lf 6443188288) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 974899) (lf 1022438076188426328) (lf 974899) (lf 974899))) (node (node (lf 3825410069) (lf 86870478815262) (lf 999920076709396548) (lf 3825410069)) (node (lf 16577454265) (lf 1135024762163740700) (lf 16577454265) (lf 16577454265)) (node (lf 135804653068487) (lf 139646433230938) (lf 135804653068487) (lf 135804653068487)) (node (lf 14020088513050675347516) (lf 999902480764993548) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 105014031999119) (lf 1144016568860000314) (lf 105014031999119) (lf 105014031999119)) (node (lf 35738356244511) (lf 1144001175227203614) (lf 35738356244511) (lf 35738356244511)) (node (lf 1876069) (lf 1022420479438716948) (lf 1876069) (lf 1876069)) (node (lf 3211543) (lf 7305793436785970806798) (lf 3211543) (lf 3211543)))) (node (node (node (lf 79791760605869320014184452) (lf 3359067) (lf 6936768489915630878746) (lf 79791760605869320014184452)) (node (lf 12416589993) (lf 126452897726560) (lf 12416589993) (lf 12416589993)) (node (lf 7047159881) (lf 102261024358458) (lf 7047159881) (lf 7047159881)) (node (lf 1941733) (lf 140754334122032) (lf 1941733) (lf 1941733))) (node (node (lf 1140973581) (lf 94567060045852) (lf 1153030368069730352) (lf 1140973581)) (node (lf 97318524510351) (lf 1026916379263352860) (lf 97318524510351) (lf 97318524510351)) (node (lf 8781650092016033906830) (lf 1135043453861691456) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523817079) (lf 140754334580840) (lf 8523817079) (lf 8523817079))) (node (node (lf 50031738740763) (lf 837764097616855084) (lf 50031738740763) (lf 50031738740763)) (node (lf 1405158271937216536) (lf 1144039658134208540) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 12691792317210438467608) (lf 9372063007504822370404) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 14093884496544902529086) (lf 6124985643284297842702) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 4362313753) (lf 125351036977157) (lf 4362313753) (lf 4362313753)) (node (lf 140200551866527) (lf 9297996777246626889772) (lf 140200551866527) (lf 140200551866527)) (node (lf 108203214782563297027211302) (lf 1022425977131155478) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 8117243013746342936596) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 1138821) (lf 3309881) (lf 1153025968144105492) (lf 1138821)) (node (lf 55528357404707) (lf 112159112298572) (lf 55528357404707) (lf 55528357404707)) (node (lf 5033746499) (lf 9371972904725949218860) (lf 5033746499) (lf 5033746499)) (node (lf 16712016103) (lf 124809469181978) (lf 16712016103) (lf 16712016103))) (node (node (lf 1812062219) (lf 3211625) (lf 8560280126788628873242) (lf 1812062219)) (node (lf 24741897609229) (lf 1135033558995271782) (lf 24741897609229) (lf 24741897609229)) (node (lf 13758980235) (lf 1144016568389943354) (lf 13758980235) (lf 13758980235)) (node (lf 1958063) (lf 124809469460540) (lf 1958063) (lf 1958063))) (node (node (lf 14161207443) (lf 9060433948) (lf 7969849227131725791292) (lf 14161207443)) (node (lf 35737416622121) (lf 6442975260) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832787605) (lf 9150548944137946316878) (lf 14832787605) (lf 14832787605)) (node (lf 13872496543863466033208) (lf 999881590043754508) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 33537051025421) (lf 918829990421299246) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124557991190806554) (lf 837756398552432670) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 51133398229021) (lf 124809469067276) (lf 51133398229021) (lf 51133398229021)) (node (lf 3260675) (lf 6936669404126758780942) (lf 3260675) (lf 3260675)))) (node (node (node (lf 106501) (lf 3408193) (lf 7969786155846221561878) (lf 106501)) (node (lf 88859811084653856798556166) (lf 1135020364721520718) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369543875) (lf 1116988373153087534) (lf 15369543875) (lf 15369543875)) (node (lf 909411) (lf 1044959919126413348) (lf 909411) (lf 909411))) (node (node (lf 81000834017446539126980612) (lf 3375481) (lf 6936768496512700645414) (lf 81000834017446539126980612)) (node (lf 95119232770189) (lf 963857187447488540) (lf 95119232770189) (lf 95119232770189)) (node (lf 121509793849485) (lf 1135019264605519936) (lf 121509793849485) (lf 121509793849485)) (node (lf 1941681) (lf 1022435875822960708) (lf 1941681) (lf 1941681))) (node (node (lf 14429659287) (lf 138547391594524) (lf 1044957171957956668) (lf 14429659287)) (node (lf 3959840803) (lf 113255738097692) (lf 3959840803) (lf 3959840803)) (node (lf 12618104419007622332438) (lf 1135024762163822678) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056315) (lf 6789194529629104635916) (lf 2056315) (lf 2056315))) (node (node (lf 4228112407) (lf 102263507386426) (lf 4228112407) (lf 4228112407)) (node (lf 35738221912093) (lf 9298077834343338311710) (lf 35738221912093) (lf 35738221912093)) (node (lf 139652943757470) (lf 1130524462279262222) (lf 139652943757470) (lf 139652943757470)) (node (lf 3162383) (lf 7305739393590442262542) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1630343) (lf 3440975) (lf 999907978994302998) (lf 1630343)) (node (lf 3825541157) (lf 125353251864666) (lf 3825541157) (lf 3825541157)) (node (lf 127008023109831) (lf 1116988373153349678) (lf 127008023109831) (lf 127008023109831)) (node (lf 1859787) (lf 1022418282294476848) (lf 1859787) (lf 1859787))) (node (node (lf 96216999387275) (lf 3408255) (lf 7969840213335401267248) (lf 96216999387275)) (node (lf 8707709976289488437388) (lf 1026915279751708700) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14966972619) (lf 125351037239360) (lf 14966972619) (lf 14966972619)) (node (lf 111830139851395718072385586) (lf 140754334449752) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10268893333) (lf 963857190736281630) (lf 1153042464174211142) (lf 10268893333)) (node (lf 12819161239) (lf 126450683035676) (lf 12819161239) (lf 12819161239)) (node (lf 9076798002144061571270) (lf 1135033558256894042) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 141304224653501) (lf 8117423153333391573004) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 855771350710796430) (lf 113258623778880) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 69823350956063) (lf 9371981904228622581790) (lf 69823350956063) (lf 69823350956063)) (node (lf 107598678058756990325784612) (lf 1130524462681915412) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3326231) (lf 8560181040999756775438) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1646727) (lf 3490139) (lf 6936804518712649908250) (lf 1646727)) (node (lf 1400875) (lf 138547525812320) (lf 1400875) (lf 1400875)) (node (lf 15638012103) (lf 1135009369000771642) (lf 15638012103) (lf 15638012103)) (node (lf 16980484325) (lf 1022425979412856888) (lf 16980484325) (lf 16980484325))) (node (node (lf 3288473613) (lf 95666571690012) (lf 999920075367219248) (lf 3288473613)) (node (lf 105015240155279) (lf 1144009971319816220) (lf 105015240155279) (lf 105015240155279)) (node (lf 1695889) (lf 9150512914241415659596) (lf 1695889) (lf 1695889)) (node (lf 8523800663) (lf 6789041407241773760524) (lf 8523800663) (lf 8523800663))) (node (node (lf 85232590831888008332066826) (lf 94567060209708) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 11511308769138242289688) (lf 1135043453861691420) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 16711885015) (lf 1022395190134030348) (lf 16711885015) (lf 16711885015)) (node (lf 141304358756543) (lf 8117234003248553295886) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 6510092317) (lf 126452763508800) (lf 6510092317) (lf 6510092317)) (node (lf 140200551768223) (lf 1116987273641459756) (lf 140200551768223) (lf 140200551768223)) (node (lf 131407143297191) (lf 138003608682518) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211559) (lf 999883789603913748) (lf 3211559) (lf 3211559)))))) (node (node (node (node (node (lf 548869) (lf 3457325) (lf 7010555462912068419604) (lf 548869)) (node (lf 10625756967207314849808) (lf 136348502523968) (lf 10625756967207314849808) (lf 10625756967207314849808)) (node (lf 4362592313) (lf 927836087681400876) (lf 4362592313) (lf 4362592313)) (node (lf 66527500755045) (lf 1022408385213284378) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1253521) (lf 3408225) (lf 8117414153830718210074) (lf 1253521)) (node (lf 11745468587) (lf 1117018059967332357) (lf 11745468587) (lf 11745468587)) (node (lf 1908937) (lf 927843784262795322) (lf 1908937) (lf 1908937)) (node (lf 15906480301) (lf 1044959920468590648) (lf 15906480301) (lf 15906480301))) (node (node (lf 11879456909) (lf 4295196679) (lf 999902483717783608) (lf 11879456909)) (node (lf 105015105872015) (lf 102260621656092) (lf 105015105872015) (lf 105015105872015)) (node (lf 6107619411) (lf 1026932871938129996) (lf 6107619411) (lf 6107619411)) (node (lf 2040055) (lf 5534689831825006821388) (lf 2040055) (lf 2040055))) (node (node (lf 102265185853586) (lf 94566926254124) (lf 102265185853586) (lf 102265185853586)) (node (lf 16711622809) (lf 9150359766565317345310) (lf 16711622809) (lf 16711622809)) (node (lf 51133398212635) (lf 1022408384273760268) (lf 51133398212635) (lf 51133398212635)) (node (lf 9445881521099733975230) (lf 6493929531958414721038) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1204359) (lf 3473723) (lf 6789095455934860443670) (lf 1204359)) (node (lf 95119098552483) (lf 1117004866700378188) (lf 95119098552483) (lf 95119098552483)) (node (lf 14161633475) (lf 7600896323561772761134) (lf 14161633475) (lf 14161633475)) (node (lf 15638241481) (lf 1022408385884373028) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624254603) (lf 3391851) (lf 7010555471708161441828) (lf 13624254603)) (node (lf 59926403915789) (lf 1135043453861691397) (lf 59926403915789) (lf 59926403915789)) (node (lf 42336231399437) (lf 1144016568389992506) (lf 42336231399437) (lf 42336231399437)) (node (lf 17114718383) (lf 140754334220348) (lf 17114718383) (lf 17114718383))) (node (node (lf 1243006692703223812) (lf 125353251864604) (lf 8560172059089269456956) (lf 1243006692703223812)) (node (lf 11215908654132681343016) (lf 139646432968732) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832672917) (lf 1117005965339394126) (lf 14832672917) (lf 14832672917)) (node (lf 136905775456473) (lf 7969687071156861091852) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 4093878285) (lf 95666572099630) (lf 4093878285) (lf 4093878285)) (node (lf 1126004373065261210) (lf 927828389891932190) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 68725718491165) (lf 1022399588314824718) (lf 68725718491165) (lf 68725718491165)) (node (lf 3178761) (lf 1153006176531857422) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1220741) (lf 3227973) (lf 999900282412793878) (lf 1220741)) (node (lf 15503532199) (lf 1026938371710943318) (lf 15503532199) (lf 15503532199)) (node (lf 1630279) (lf 9150503890549486485550) (lf 1630279) (lf 1630279)) (node (lf 614443) (lf 1022420480646676518) (lf 614443) (lf 614443))) (node (node (lf 774698310208405636) (lf 3187075) (lf 7010609516003201613862) (lf 774698310208405636)) (node (lf 103915728511117) (lf 1116979577059786780) (lf 103915728511117) (lf 103915728511117)) (node (lf 15906480269) (lf 1144027563506122816) (lf 15906480269) (lf 15906480269)) (node (lf 1153052362330144944) (lf 140752723673156) (lf 1153052362330144944) (lf 1153052362330144944))) (node (node (lf 7895918115861830975622) (lf 139647037456412) (lf 1153040264614051902) (lf 7895918115861830975622)) (node (lf 12684927125) (lf 1135020364117164060) (lf 12684927125) (lf 12684927125)) (node (lf 122610110881943) (lf 9298194958719975735382) (lf 122610110881943) (lf 122610110881943)) (node (lf 2072827) (lf 1153018271025725452) (lf 2072827) (lf 2072827))) (node (node (lf 34636696838159) (lf 102263507648570) (lf 34636696838159) (lf 34636696838159)) (node (lf 12685107373) (lf 86867861782558) (lf 12685107373) (lf 12685107373)) (node (lf 1859683) (lf 140754333843470) (lf 1859683) (lf 1859683)) (node (lf 3326223) (lf 8117414147233648443406) (lf 3326223) (lf 3326223)))) (node (node (node (lf 598023) (lf 3424599) (lf 1044957169407819798) (lf 598023)) (node (lf 11342766245) (lf 138547391594586) (lf 11342766245) (lf 11342766245)) (node (lf 8486466157489704943750) (lf 9150620984139798331438) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023323630321834) (lf 1022438073504071728) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 113811198828687) (lf 9059926021) (lf 7969849220534656024624) (lf 113811198828687)) (node (lf 34637770743823) (lf 837765192095219740) (lf 34637770743823) (lf 34637770743823)) (node (lf 14966972559) (lf 1035953265466703936) (lf 14966972559) (lf 14966972559)) (node (lf 2056403) (lf 140752723869788) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 1035914784640122910) (lf 1153049062452035672) (lf 14564139161)) (node (lf 135252682408102) (lf 126450683084828) (lf 135252682408102) (lf 135252682408102)) (node (lf 9076798001593970114710) (lf 1117019159478976608) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153060609606779068) (lf 8117540246923703418892) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 8191210140077751713934) (lf 6040322053) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11732417495893935505438) (lf 9150368781461153497132) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 1044961022799544484) (lf 1022401787874983958) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3375389) (lf 1153042460416114702) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 548871) (lf 3244337) (lf 7010591491709087449108) (lf 548871)) (node (lf 2886000675) (lf 139646432968709) (lf 2886000675) (lf 2886000675)) (node (lf 4362575921) (lf 1116987273641672748) (lf 4362575921) (lf 4362575921)) (node (lf 66527500754985) (lf 1130506870898262042) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1646745) (lf 3375461) (lf 8117423161029972967450) (lf 1646745)) (node (lf 11745452195) (lf 1135032459483644004) (lf 11745452195) (lf 11745452195)) (node (lf 6107537483) (lf 8412679170193105797178) (lf 6107537483) (lf 6107537483)) (node (lf 7449927727) (lf 1130507972691607612) (lf 7449927727) (lf 7449927727))) (node (node (lf 1543675923) (lf 113254932381701) (lf 1153025970560024632) (lf 1543675923)) (node (lf 8781505959783715651750) (lf 1116994970222805020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 1728707) (lf 1026932871938179148) (lf 1728707) (lf 1728707)) (node (lf 16577781975) (lf 6936642381429482881036) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378261) (lf 1116987274514333740) (lf 1946378261) (lf 1946378261)) (node (lf 33539064487963) (lf 783713200876404766) (lf 33539064487963) (lf 33539064487963)) (node (lf 104576584816600607743361050) (lf 1022421578413490188) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 17249067261) (lf 7231799294908138962958) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 1335435) (lf 3244349) (lf 8117261029244364079126) (lf 1335435)) (node (lf 11611218085) (lf 963883578881130574) (lf 11611218085) (lf 11611218085)) (node (lf 55530505183301) (lf 9371783754641110941742) (lf 55530505183301) (lf 55530505183301)) (node (lf 16712016073) (lf 1022421580024102948) (lf 16712016073) (lf 16712016073))) (node (node (lf 11476885643) (lf 3539307) (lf 8117396144929766834212) (lf 11476885643)) (node (lf 90673421238059478307651596) (lf 1144050653854679160) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124504285601153092) (lf 9298276008120105762874) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 2105583) (lf 1022438074443595838) (lf 2105583) (lf 2105583))) (node (node (lf 1237015) (lf 126452763508764) (lf 1153030368875036732) (lf 1237015)) (node (lf 97318524526737) (lf 112156629106716) (lf 97318524526737) (lf 97318524526737)) (node (lf 120960373522580) (lf 9298276019115222040654) (lf 120960373522580) (lf 120960373522580)) (node (lf 141303956054201) (lf 1153006176397639692) (lf 141303956054201) (lf 141303956054201))) (node (node (lf 51131384569877) (lf 1035923580867362862) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548349) (lf 1026907583170478110) (lf 1548349) (lf 1548349)) (node (lf 16913244364) (lf 1022413881966198798) (lf 16913244364) (lf 16913244364)) (node (lf 3293449) (lf 1153012773601722382) (lf 3293449) (lf 3293449)))) (node (node (node (lf 122887) (lf 3211591) (lf 8117414151631694954518) (lf 122887)) (node (lf 8486285992611741450374) (lf 1117010364392734806) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 56630151012419) (lf 9150548926545760272430) (lf 56630151012419) (lf 56630151012419)) (node (lf 2056429) (lf 1022425978204897318) (lf 2056429) (lf 2056429))) (node (node (lf 918828891648401540) (lf 3416479) (lf 8117423167627042734118) (lf 918828891648401540)) (node (lf 130303739076749) (lf 837764092583575580) (lf 130303739076749) (lf 130303739076749)) (node (lf 1695823) (lf 1117010363385823296) (lf 1695823) (lf 1695823)) (node (lf 958515) (lf 124809469542470) (lf 958515) (lf 958515))) (node (node (lf 3825410071) (lf 783713205641134110) (lf 140752388079678) (lf 3825410071)) (node (lf 12617810068) (lf 1026938369496236060) (lf 12617810068) (lf 12617810068)) (node (lf 122609976631495) (lf 126450683084890) (lf 122609976631495) (lf 122609976631495)) (node (lf 68727329366109) (lf 7010609501709550452748) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 105014032031887) (lf 1116994971095728186) (lf 105014032031887) (lf 105014032031887)) (node (lf 138551150198956) (lf 1035914782559698974) (lf 138551150198956) (lf 138551150198956)) (node (lf 1892579) (lf 1022408384810631188) (lf 1892579) (lf 1892579)) (node (lf 3277077) (lf 8117423154432903200782) (lf 3277077) (lf 3277077)))) (node (node (node (lf 598033) (lf 3227993) (lf 8117315074638915878938) (lf 598033)) (node (lf 11879653541) (lf 125353386082400) (lf 11879653541) (lf 11879653541)) (node (lf 7047028807) (lf 918836583665762362) (lf 7047028807) (lf 7047028807)) (node (lf 8389501005) (lf 140749300326448) (lf 8389501005) (lf 8389501005))) (node (node (lf 7600842271574581174406) (lf 86870478536732) (lf 1153025970023153712) (lf 7600842271574581174406)) (node (lf 91277957943850287122169870) (lf 963865983540641820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 122609439662223) (lf 1117019159478976576) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121131109) (lf 17181728990) (lf 8121131109) (lf 8121131109))) (node (node (lf 50029859676187) (lf 1144001175697211422) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515577) (lf 1035953265466703900) (lf 1515577) (lf 1515577)) (node (lf 66526426882121) (lf 1144050653250650208) (lf 66526426882121) (lf 66526426882121)) (node (lf 14093884496544902529086) (lf 8560280119092047478796) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 6509813785) (lf 8926265408) (lf 6509813785) (lf 6509813785)) (node (lf 17114325179) (lf 837764095133827116) (lf 17114325179) (lf 17114325179)) (node (lf 108203214782563847118798918) (lf 1022420479572934678) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3244321) (lf 6789077440436839301140) (lf 3244321) (lf 3244321))))) (node (node (node (node (lf 286739) (lf 3211577) (lf 999902481301864468) (lf 286739)) (node (lf 11476983971) (lf 927853682350473292) (lf 11476983971) (lf 11476983971)) (node (lf 4765294659) (lf 1135001672419639340) (lf 4765294659) (lf 4765294659)) (node (lf 13282196222757367775272) (lf 1022435873004388378) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 1006739467) (lf 3408231) (lf 8117540254620284813338) (lf 1006739467)) (node (lf 12550758539) (lf 1144039658738401380) (lf 12550758539) (lf 12550758539)) (node (lf 6107521035) (lf 102261024571450) (lf 6107521035) (lf 6107521035)) (node (lf 1958119) (lf 1022435875286089788) (lf 1958119) (lf 1958119))) (node (node (lf 10403094675) (lf 117656804573212) (lf 140752388030520) (lf 10403094675)) (node (lf 8781505959233624260750) (lf 113254932676636) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14832836819) (lf 9150621000632472748108) (lf 14832836819) (lf 14832836819)) (node (lf 66527500640313) (lf 999880490532110348) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 15944730714125) (lf 837765197128482862) (lf 15944730714125) (lf 15944730714125)) (node (lf 94905178124558541550665754) (lf 7600896314765679738910) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 68725987057755) (lf 1022438071088152588) (lf 68725987057755) (lf 68725987057755)) (node (lf 3162371) (lf 1153003977508569102) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1597603) (lf 3309887) (lf 999890386807996438) (lf 1597603)) (node (lf 8412490009117514285188) (lf 1026933973664432206) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940561512800755716) (lf 95663954591790) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 893027) (lf 1022438072698765348) (lf 893027) (lf 893027))) (node (node (lf 42334217805837) (lf 3391859) (lf 1153025969217847332) (lf 42334217805837)) (node (lf 103915728511147) (lf 837756396002066460) (lf 103915728511147) (lf 103915728511147)) (node (lf 14832738507) (lf 112156226453568) (lf 14832738507) (lf 14832738507)) (node (lf 1941737) (lf 140752723623998) (lf 1941737) (lf 1941737))) (node (node (lf 10256777031044749778950) (lf 136347495137287) (lf 999920076172525628) (lf 10256777031044749778950)) (node (lf 11879686313) (lf 1135019264605519900) (lf 11879686313) (lf 11879686313)) (node (lf 12618104419557713788998) (lf 1135024762163773526) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 1153058410315055288) (lf 1153011673955860492) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 2080595983) (lf 1135002772535476270) (lf 2080595983) (lf 2080595983)) (node (lf 33539064438813) (lf 1144001175226941470) (lf 33539064438813) (lf 33539064438813)) (node (lf 140202699514015) (lf 1022425976594284558) (lf 140202699514015) (lf 140202699514015)) (node (lf 3244301) (lf 999895883829346318) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1171591) (lf 3375437) (lf 999903580947726358) (lf 1171591)) (node (lf 3825541159) (lf 8926265434) (lf 3825541159) (lf 3825541159)) (node (lf 98531217785703672605851654) (lf 1135002771931217966) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2056431) (lf 124809469280294) (lf 2056431) (lf 2056431))) (node (node (lf 81605370651179753903570950) (lf 3539325) (lf 999900284157624368) (lf 81605370651179753903570950)) (node (lf 8707655931444491223180) (lf 963864884028997660) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1504262753983479822) (lf 136347495645248) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 811091) (lf 124809469689944) (lf 811091) (lf 811091))) (node (node (lf 466969) (lf 918821194462494750) (lf 999917877820325958) (lf 466969)) (node (lf 12416508055) (lf 1144031961552699420) (lf 12416508055) (lf 12416508055)) (node (lf 122609976533143) (lf 1035953265466703962) (lf 122609976533143) (lf 122609976533143)) (node (lf 14020088513050675216444) (lf 8560136003903971360780) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 122606218043535) (lf 112155286831109) (lf 122606218043535) (lf 122606218043535)) (node (lf 69823350956091) (lf 8486529181489698734110) (lf 69823350956091) (lf 69823350956091)) (node (lf 57731139018789) (lf 1022424877485293588) (lf 57731139018789) (lf 57731139018789)) (node (lf 3227927) (lf 8560172033800502018062) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1187975) (lf 3391835) (lf 8117360110635189665818) (lf 1187975)) (node (lf 15637815465) (lf 136348368306272) (lf 15637815465) (lf 15637815465)) (node (lf 13490512069) (lf 1026922976333267002) (lf 13490512069) (lf 13490512069)) (node (lf 2072813) (lf 1022420481854636088) (lf 2072813) (lf 2072813))) (node (node (lf 139279) (lf 95660598853637) (lf 8117540266714912718896) (lf 139279)) (node (lf 105015240155303) (lf 1035923578652311580) (lf 105015240155303) (lf 105015240155303)) (node (lf 1695949) (lf 1144050653250650176) (lf 1695949) (lf 1695949)) (node (lf 8121147495) (lf 5460875833932270125068) (lf 8121147495) (lf 8121147495))) (node (node (lf 50031738707987) (lf 837764097751072812) (lf 50031738707987) (lf 50031738707987)) (node (lf 1405189058732695576) (lf 1117019159478976540) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 12691900403601495359512) (lf 9372081021903331885156) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 141304358953183) (lf 6789068429939049660430) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 6509797401) (lf 125353251864640) (lf 6509797401) (lf 6509797401)) (node (lf 12819226783) (lf 9371783753541599313964) (lf 12819226783) (lf 12819226783)) (node (lf 131407277777063) (lf 1022435872735952918) (lf 131407277777063) (lf 131407277777063)) (node (lf 3227941) (lf 999881590580625428) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1204357) (lf 3326265) (lf 999920073488171028) (lf 1204357)) (node (lf 10773096719422698307588) (lf 1026932874152804428) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 13356277955) (lf 9371981911925203976236) (lf 13356277955) (lf 13356277955)) (node (lf 15638257865) (lf 138003608715290) (lf 15638257865) (lf 15638257865))) (node (node (lf 5033385995) (lf 3228009) (lf 1153042461221421082) (lf 5033385995)) (node (lf 33538393350181) (lf 1144040757645852677) (lf 33538393350181) (lf 33538393350181)) (node (lf 13893198019) (lf 1026922976333529146) (lf 13893198019) (lf 13893198019)) (node (lf 17114718439) (lf 138003608993852) (lf 17114718439) (lf 17114718439))) (node (node (lf 14161240211) (lf 6442680325) (lf 8117423179721670639676) (lf 14161240211)) (node (lf 35737416622097) (lf 125351036977180) (lf 35737416622097) (lf 35737416622097)) (node (lf 14161584277) (lf 113256140849230) (lf 14161584277) (lf 14161584277)) (node (lf 13872496543862660726840) (lf 1153003977374351372) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 51131384569883) (lf 927837189676056622) (lf 51131384569883) (lf 51131384569883)) (node (lf 105016045559963) (lf 9150422816960100646942) (lf 105016045559963) (lf 105016045559963)) (node (lf 68725718605853) (lf 1044959917515800588) (lf 68725718605853) (lf 68725718605853)) (node (lf 3416479) (lf 7010456380421731205134) (lf 3416479) (lf 3416479)))) (node (node (node (lf 172037) (lf 3522881) (lf 8117360108436166410262) (lf 172037)) (node (lf 10847144904496058220550) (lf 1144027563976278094) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13758963909) (lf 1135002771931004974) (lf 13758963909) (lf 13758963909)) (node (lf 909387) (lf 140752723410980) (lf 909387) (lf 909387))) (node (node (lf 81000834017453136398098436) (lf 3408249) (lf 8117360117232259432486) (lf 81000834017453136398098436)) (node (lf 103915460059277) (lf 86867458637852) (lf 103915460059277) (lf 103915460059277)) (node (lf 14832738501) (lf 1144026463994478656) (lf 14832738501) (lf 14832738501)) (node (lf 2105577) (lf 1022438074846249028) (lf 2105577) (lf 2105577))) (node (node (lf 10671546515) (lf 138546786828295) (lf 140752388063292) (lf 10671546515)) (node (lf 3959840787) (lf 113256140750876) (lf 3959840787) (lf 3959840787)) (node (lf 122610110882003) (lf 1144031961552781398) (lf 122610110882003) (lf 122610110882003)) (node (lf 1024123) (lf 6936768482219049484300) (lf 1024123) (lf 1024123))) (node (node (lf 4228112399) (lf 102263641604154) (lf 4228112399) (lf 4228112399)) (node (lf 68723839311917) (lf 927828391100006430) (lf 68723839311917) (lf 68723839311917)) (node (lf 139652943691934) (lf 124809469083662) (lf 139652943691934) (lf 139652943691934)) (node (lf 3211535) (lf 999900281875922958) (lf 3211535) (lf 3211535)))) (node (node (node (lf 57349) (lf 3457359) (lf 999917874599100438) (lf 57349)) (node (lf 7046766629) (lf 125353386082394) (lf 7046766629) (lf 7046766629)) (node (lf 7896134315035445444742) (lf 1135002771931267118) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1859755) (lf 1022420481317765168) (lf 1859755) (lf 1859755))) (node (node (lf 96217938927759) (lf 3441023) (lf 8117414165925346115632) (lf 96217938927759)) (node (lf 1433647) (lf 1035922479140667420) (lf 1433647) (lf 1433647)) (node (lf 13893197967) (lf 126450683084864) (lf 13893197967) (lf 13893197967)) (node (lf 2056439) (lf 124809469722716) (lf 2056439) (lf 2056439))) (node (node (lf 12416393367) (lf 86870479028254) (lf 140752388145222) (lf 12416393367)) (node (lf 16577454247) (lf 136347495645212) (lf 16577454247) (lf 16577454247)) (node (lf 8191327264458147414166) (lf 1135043453861691482) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 141304224522429) (lf 8560145011103226118156) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 999886538786652302) (lf 113258757996608) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 34638576082975) (lf 9372062969021915398174) (lf 34638576082975) (lf 34638576082975)) (node (lf 107598678076771388835266596) (lf 124809469132820) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3162395) (lf 1153030365788028942) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1187973) (lf 3539291) (lf 8117396139432208695322) (lf 1187973)) (node (lf 3154485291) (lf 139646903238752) (lf 3154485291) (lf 3154485291)) (node (lf 1646789) (lf 1144016568389730362) (lf 1646789) (lf 1646789)) (node (lf 15906676941) (lf 1022435875017654328) (lf 15906676941) (lf 15906676941))) (node (node (lf 401425) (lf 102263507337244) (lf 1153042462697816112) (lf 401425)) (node (lf 131403519221903) (lf 102258876825628) (lf 131403519221903) (lf 131403519221903)) (node (lf 1679561) (lf 963882476483821644) (lf 1679561) (lf 1679561)) (node (lf 7986798679) (lf 7010402336126691033100) (lf 7986798679) (lf 7986798679))) (node (node (lf 102815008776339) (lf 918828890909671468) (lf 102815008776339) (lf 102815008776339)) (node (lf 1515689) (lf 1144050653250650140) (lf 1515689) (lf 1515689)) (node (lf 14564384921) (lf 1022398488668962828) (lf 14564384921) (lf 14564384921)) (node (lf 140204310388959) (lf 999880490666328078) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 6510092313) (lf 126452897726528) (lf 6510092313) (lf 6510092313)) (node (lf 1144019321196232862) (lf 1135001672419377196) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 9076870068535266394310) (lf 1044959918186889238) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3227943) (lf 1153006176934510612) (lf 3227943) (lf 3227943)))))) (node (node (node (node (node (lf 90119) (lf 3457327) (lf 8117360107336654782484) (lf 90119)) (node (lf 10625756967207180632080) (lf 138546787123205) (lf 10625756967207180632080) (lf 10625756967207180632080)) (node (lf 4362592305) (lf 963864884700430380) (lf 4362592305) (lf 4362592305)) (node (lf 57731273498697) (lf 1022413882771505178) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1384593) (lf 3473761) (lf 999902481704517658) (lf 1384593)) (node (lf 11611234467) (lf 1117018060839911524) (lf 11611234467) (lf 11611234467)) (node (lf 15638143177) (lf 9298086856935755857978) (lf 15638143177) (lf 15638143177)) (node (lf 1957999) (lf 140752723574840) (lf 1957999) (lf 1957999))) (node (node (lf 1187981) (lf 9060220956) (lf 1153024871048380472) (lf 1187981)) (node (lf 131403384938639) (lf 102261024309276) (lf 131403384938639) (lf 131403384938639)) (node (lf 6107586627) (lf 1117004865827717196) (lf 6107586627) (lf 6107586627)) (node (lf 17114783975) (lf 5682263784414951669772) (lf 17114783975) (lf 17114783975))) (node (node (lf 102265185853578) (lf 1026915281966759980) (lf 102265185853578) (lf 102265185853578)) (node (lf 16711622809) (lf 9297933719155262193694) (lf 16711622809) (lf 16711622809)) (node (lf 12765696388745191374922) (lf 1022413881831981068) (lf 12765696388745191374922) (lf 12765696388745191374922)) (node (lf 9445881521099197104318) (lf 6789077437138304417806) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1335431) (lf 3506491) (lf 6936669408524805292054) (lf 1335431)) (node (lf 11342749859) (lf 1117004866834595916) (lf 11342749859) (lf 11342749859)) (node (lf 8338874188302428700867) (lf 7896044228741662457902) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15638241449) (lf 1022413883442593828) (lf 15638241449) (lf 15638241449))) (node (node (lf 10403045515) (lf 3441003) (lf 8117360116132747804708) (lf 10403045515)) (node (lf 59927477723149) (lf 1135043454465704056) (lf 59927477723149) (lf 59927477723149)) (node (lf 51132458688525) (lf 8486529196882861523002) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040714415) (lf 1022424880303865918) (lf 16040714415) (lf 16040714415))) (node (node (lf 1243008891927830532) (lf 125351036682247) (lf 1153029269363392572) (lf 1243008891927830532)) (node (lf 11215908654132681310224) (lf 927853678659469340) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 120960776290500) (lf 1135020364117311566) (lf 120960776290500) (lf 120960776290500)) (node (lf 136905775456441) (lf 8117261023746805940236) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 6241361933) (lf 1026916381478387758) (lf 6241361933) (lf 6241361933)) (node (lf 9224227824150619963546) (lf 963857187447767070) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 12839492374438441861196) (lf 1022401787338113038) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 3211529) (lf 7305649321597894688782) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1351813) (lf 3260741) (lf 1153022669743390742) (lf 1351813)) (node (lf 11745419427) (lf 1026938371845161046) (lf 11745419427) (lf 11745419427)) (node (lf 47834058006599) (lf 927837187193028654) (lf 47834058006599) (lf 47834058006599)) (node (lf 109412288176133264657432618) (lf 1130506871703568422) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 918813498284261508) (lf 3219847) (lf 8117414160427787976742) (lf 918813498284261508)) (node (lf 130304007577741) (lf 1134993975837704220) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 117653784674368) (lf 130305886822541) (lf 130305886822541)) (node (lf 974965) (lf 140754334285892) (lf 974965) (lf 974965))) (node (node (lf 1253401) (lf 774706006252159006) (lf 999920076306743358) (lf 1253401)) (node (lf 12617973924) (lf 1144027563506122780) (lf 12617973924) (lf 12617973924)) (node (lf 135804250415303) (lf 9298276023513268551766) (lf 135804250415303) (lf 135804250415303)) (node (lf 2089211) (lf 6936804511016068513804) (lf 2089211) (lf 2089211))) (node (node (lf 87421577519247) (lf 102263641866298) (lf 87421577519247) (lf 87421577519247)) (node (lf 16980091067) (lf 1134993975838195742) (lf 16980091067) (lf 16980091067)) (node (lf 827491) (lf 1022399588717477908) (lf 827491) (lf 827491)) (node (lf 3178773) (lf 999902480899211278) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335877) (lf 3473751) (lf 140752387751958) (lf 335877)) (node (lf 11879653543) (lf 138547525812314) (lf 11879653543) (lf 11879653543)) (node (lf 1646665) (lf 9298194936729743179822) (lf 1646665) (lf 1646665)) (node (lf 8389501029) (lf 1130524464560963632) (lf 8389501029) (lf 8389501029))) (node (node (lf 6420178585566483398790) (lf 9060220933) (lf 8117423173124600873008) (lf 6420178585566483398790)) (node (lf 34637770711055) (lf 95661806960668) (lf 34637770711055) (lf 34637770711055)) (node (lf 16040714383) (lf 1117018059967332416) (lf 16040714383) (lf 16040714383)) (node (lf 1859795) (lf 140754334482524) (lf 1859795) (lf 1859795))) (node (node (lf 972878684850667668) (lf 1035914784774340638) (lf 1044957174105440348) (lf 972878684850667668)) (node (lf 135252682408086) (lf 136347495694364) (lf 135252682408086) (lf 135252682408086)) (node (lf 1777753) (lf 1135033558256894048) (lf 1777753) (lf 1777753)) (node (lf 1139548160517701820) (lf 8560262104693537964044) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2080612377) (lf 8926216256) (lf 2080612377) (lf 2080612377)) (node (lf 11732696719620923932702) (lf 837764092986343468) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 1062975421309026468) (lf 1022407285433204758) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3490077) (lf 1044957168870948878) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 155659) (lf 3260721) (lf 8117396136133673811988) (lf 155659)) (node (lf 3422871587) (lf 139646903238720) (lf 3422871587) (lf 3422871587)) (node (lf 4362543153) (lf 1026915279752134700) (lf 4362543153) (lf 4362543153)) (node (lf 66527500738633) (lf 1130507970409906202) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1646761) (lf 3424613) (lf 999903581216161818) (lf 1646761)) (node (lf 12550791339) (lf 1144039658134208517) (lf 12550791339) (lf 12550791339)) (node (lf 5302214723) (lf 8486466146488078221370) (lf 5302214723) (lf 5302214723)) (node (lf 8523735119) (lf 1022424880169648188) (lf 8523735119) (lf 8523735119))) (node (node (lf 1812111379) (lf 113258623778844) (lf 1153040264211398712) (lf 1812111379)) (node (lf 8781442908838841073806) (lf 1135009369000722460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 1728659) (lf 1117004865827766348) (lf 1728659) (lf 1728659)) (node (lf 2023655) (lf 7010429357724455305228) (lf 2023655) (lf 2023655))) (node (node (lf 1946378253) (lf 1135001673023848492) (lf 1946378253) (lf 1946378253)) (node (lf 34638576115739) (lf 783713203023888414) (lf 34638576115739) (lf 34638576115739)) (node (lf 12765696388194831515674) (lf 1022424876948422668) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 17249067257) (lf 7305586271203111387150) (lf 17249067257) (lf 17249067257)))) (node (node (node (lf 1597579) (lf 3277117) (lf 999883789738131478) (lf 1597579)) (node (lf 125905692598437) (lf 113258623877198) (lf 125905692598437) (lf 125905692598437)) (node (lf 11953832472922519257092) (lf 927837185984954414) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16712016041) (lf 1022424878559035428) (lf 16712016041) (lf 16712016041))) (node (node (lf 13624369291) (lf 3285391) (lf 7010609514903689986084) (lf 13624369291)) (node (lf 90673421238057828838834188) (lf 1144052852743716988) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12249124504285601153036) (lf 9372062984415078187066) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 17248936113) (lf 124809469476926) (lf 17248936113) (lf 17248936113))) (node (node (lf 10256524826167014998022) (lf 126450682527751) (lf 8117540273311982485564) (lf 10256524826167014998022)) (node (lf 11879702701) (lf 1026932871938015260) (lf 11879702701) (lf 11879702701)) (node (lf 120960776175764) (lf 9372062995410194464846) (lf 120960776175764) (lf 120960776175764)) (node (lf 136904835801273) (lf 7231862344203410636812) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 85837127663780156267462668) (lf 1116988374025961518) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 35738222026797) (lf 1035914782559436830) (lf 35738222026797) (lf 35738222026797)) (node (lf 140202699579599) (lf 1022418280012775438) (lf 140202699579599) (lf 140202699579599)) (node (lf 3326217) (lf 6936768483318561112078) (lf 3326217) (lf 3326217)))) (node (node (node (lf 188423) (lf 3227975) (lf 999902481436082198) (lf 188423)) (node (lf 1384489) (lf 1135024762768031830) (lf 1384489) (lf 1384489)) (node (lf 56630687883331) (lf 9298122879135705120814) (lf 56630687883331) (lf 56630687883331)) (node (lf 1941707) (lf 1022435873809694758) (lf 1941707) (lf 1941707))) (node (node (lf 1171471) (lf 3441021) (lf 1153025969352065062) (lf 1171471)) (node (lf 130304812884109) (lf 94562295316508) (lf 130304812884109) (lf 130304812884109)) (node (lf 43435743043599) (lf 1135024762163740736) (lf 43435743043599) (lf 43435743043599)) (node (lf 974947) (lf 1044959921408114758) (lf 974947) (lf 974947))) (node (node (lf 5972893719) (lf 837756401169678366) (lf 8117459212916736180292) (lf 5972893719)) (node (lf 12819308711) (lf 1035945568885194780) (lf 12819308711) (lf 12819308711)) (node (lf 122609976631447) (lf 136347495694426) (lf 122609976631447) (lf 122609976631447)) (node (lf 68727329366077) (lf 7969840193544191967244) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 122606218076303) (lf 1135009369605242938) (lf 122606218076303) (lf 122606218076303)) (node (lf 1564735) (lf 1116979577060327454) (lf 1564735) (lf 1564735)) (node (lf 1859779) (lf 1022413882368851988) (lf 1859779) (lf 1859779)) (node (lf 3293461) (lf 999903580410855438) (lf 3293461) (lf 3293461)))) (node (node (node (lf 598041) (lf 3277145) (lf 1153012774407028762) (lf 598041)) (node (lf 12416524453) (lf 126450683084805) (lf 12416524453) (lf 12416524453)) (node (lf 5973286981) (lf 963872580610555962) (lf 5973286981) (lf 5973286981)) (node (lf 8389500973) (lf 140752723509296) (lf 8389500973) (lf 8389500973))) (node (node (lf 7600842271574514024582) (lf 94560953008133) (lf 1153029268558086192) (lf 7600842271574514024582)) (node (lf 91277957943849737030778894) (lf 95663551791132) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 131405532684431) (lf 1135033558256894016) (lf 131405532684431) (lf 131405532684431)) (node (lf 8389566565) (lf 17181925598) (lf 8389566565) (lf 8389566565))) (node (node (lf 32437539397643) (lf 1144001175831429150) (lf 32437539397643) (lf 32437539397643)) (node (lf 66524816023593) (lf 1117018059967332380) (lf 66524816023593) (lf 66524816023593)) (node (lf 66526963769417) (lf 1144052852273938528) (lf 66526963769417) (lf 66526963769417)) (node (lf 1720444884832141374) (lf 1153042460281896972) (lf 1720444884832141374) (lf 1720444884832141374))) (node (node (lf 4362330129) (lf 6442975239) (lf 4362330129) (lf 4362330129)) (node (lf 105015911243935) (lf 8412553061706957799468) (lf 105015911243935) (lf 105015911243935)) (node (lf 108203214782563847118798886) (lf 1022421579084578838) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3277089) (lf 6936651393026784149524) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 548883) (lf 3227961) (lf 1153024868632461332) (lf 548883)) (node (lf 1017906985415508131) (lf 963882479369502796) (lf 1017906985415508131) (lf 1017906985415508131)) (node (lf 5033730115) (lf 1144008871808598060) (lf 5033730115) (lf 5033730115)) (node (lf 13282196222757233557544) (lf 1022438072027676698) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 1812045835) (lf 3424615) (lf 1153040262198132762) (lf 1812045835)) (node (lf 6862972516324592599178) (lf 1117019160351539302) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893214411) (lf 1026922976333479994) (lf 13893214411) (lf 13893214411)) (node (lf 2089199) (lf 1022438074309378108) (lf 2089199) (lf 2089199))) (node (node (lf 14161191059) (lf 6040027141) (lf 7231979464182001549372) (lf 14161191059)) (node (lf 1450033) (lf 117653516058652) (lf 1450033) (lf 1450033)) (node (lf 14564352197) (lf 9372062994310682837068) (lf 14564352197) (lf 14564352197)) (node (lf 13872496543863466164312) (lf 1153002877862707212) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 33537051025429) (lf 95666437619758) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550600218) (lf 7896044219945569435678) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 53332555816989) (lf 1130524462145044492) (lf 53332555816989) (lf 53332555816989)) (node (lf 3195139) (lf 6493947546356924235790) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7158066364012550996100) (lf 3350935) (lf 6789194535126662774806) (lf 7158066364012550996100)) (node (lf 1368103) (lf 1035941172919189582) (lf 1368103) (lf 1368103)) (node (lf 13758931139) (lf 1026916379263500334) (lf 13758931139) (lf 13758931139)) (node (lf 893003) (lf 1130524463755657252) (lf 893003) (lf 893003))) (node (node (lf 80999653353768227677749252) (lf 3424627) (lf 8117450188125295378468) (lf 80999653353768227677749252)) (node (lf 97318390292621) (lf 86865713807388) (lf 97318390292621) (lf 97318390292621)) (node (lf 13758980237) (lf 112156629106752) (lf 13758980237) (lf 13758980237)) (node (lf 2105581) (lf 140754334236734) (lf 2105581) (lf 2105581))) (node (node (lf 10256777031044682629126) (lf 136348502523932) (lf 8560280145480326545468) (lf 10256777031044682629126)) (node (lf 11879686289) (lf 1144026463994478620) (lf 11879686289) (lf 11879686289)) (node (lf 12618104419557713788950) (lf 1035945568885276758) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 1121531562716496056) (lf 7010510422517748121612) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 4228112411) (lf 1144009971790233646) (lf 4228112411) (lf 4228112411)) (node (lf 68723570860077) (lf 918821191442595870) (lf 68723570860077) (lf 68723570860077)) (node (lf 139652943757518) (lf 1022435872199081998) (lf 139652943757518) (lf 139652943757518)) (node (lf 3260685) (lf 8560081961807954444302) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1237127) (lf 3457357) (lf 1153025968278323222) (lf 1237127)) (node (lf 7046766631) (lf 6443188231) (lf 7046766631) (lf 7046766631)) (node (lf 98531217821732469624815622) (lf 1026916379263762478) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1958091) (lf 1044959919260631078) (lf 1958091) (lf 1958091))) (node (node (lf 81605370723237347941498886) (lf 3359103) (lf 1153022671488221232) (lf 81605370723237347941498886)) (node (lf 8707709976289488486540) (lf 94564040146972) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12322920480632667160590) (lf 138546787336256) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 811059) (lf 1044959922616074328) (lf 811059) (lf 811059))) (node (node (lf 729113) (lf 927828393717252126) (lf 1153040265150922822) (lf 729113)) (node (lf 16577405095) (lf 6443188252) (lf 16577405095) (lf 16577405095)) (node (lf 135804653068439) (lf 1135032458745249882) (lf 135804653068439) (lf 135804653068439)) (node (lf 14020088513050138345532) (lf 1153024868095590412) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 122608365592727) (lf 112159112134720) (lf 122608365592727) (lf 122608365592727)) (node (lf 35738356146207) (lf 9371972897029367824414) (lf 35738356146207) (lf 35738356146207)) (node (lf 107598678076773038304280644) (lf 1022425976996937748) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3277079) (lf 7969885230639977381902) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1253511) (lf 3440987) (lf 999895884634652698) (lf 1253511)) (node (lf 15637881001) (lf 136348502524000) (lf 15637881001) (lf 15637881001)) (node (lf 1646791) (lf 1035930175722225722) (lf 1646791) (lf 1646791)) (node (lf 1941709) (lf 1022421581366280248) (lf 1941709) (lf 1941709))) (node (node (lf 3288473615) (lf 95666437472284) (lf 999917876343930928) (lf 3288473615)) (node (lf 97318524477583) (lf 1116988373152940060) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893214353) (lf 1144052852273938496) (lf 13893214353) (lf 13893214353)) (node (lf 8121147479) (lf 6124958620587021942796) (lf 8121147479) (lf 8121147479))) (node (node (lf 50031738707979) (lf 94566925991980) (lf 50031738707979) (lf 50031738707979)) (node (lf 1405189058262794264) (lf 1135033558256893980) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 12691900407449987383320) (lf 9298276032309361573990) (lf 12691900407449987383320) (lf 12691900407449987383320)) (node (lf 141304358953151) (lf 6936642382528994508814) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 4362313745) (lf 125353386082368) (lf 4362313745) (lf 4362313745)) (node (lf 17114325167) (lf 94564442964012) (lf 17114325167) (lf 17114325167)) (node (lf 135805324288199) (lf 1022438071759241238) (lf 135805324288199) (lf 135805324288199)) (node (lf 3309861) (lf 6936669407425293664276) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1153042460818767892) (lf 1335429)) (node (lf 88255274378863047984037892) (lf 1026932874287022156) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 9372062976718496792620) (lf 13624713411) (lf 13624713411)) (node (lf 15638257833) (lf 1044959918455324698) (lf 15638257833) (lf 15638257833))) (node (node (lf 9597722763) (lf 3309929) (lf 140752387784730) (lf 9597722763)) (node (lf 26941055082509) (lf 1144040758115811430) (lf 26941055082509) (lf 26941055082509)) (node (lf 13893197963) (lf 1035930175722487866) (lf 13893197963) (lf 13893197963)) (node (lf 16040911055) (lf 1044959920737026108) (lf 16040911055) (lf 16040911055))) (node (node (lf 945840594210685075) (lf 8926265372) (lf 8560145037491505184828) (lf 945840594210685075)) (node (lf 35737416605737) (lf 126450682822684) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832836805) (lf 1135020364117262414) (lf 14832836805) (lf 14832836805)) (node (lf 13872496542763149099064) (lf 6493947545257412608012) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1946329101) (lf 963865986695086126) (lf 1946329101) (lf 1946329101)) (node (lf 103916399583387) (lf 9297996769550045495326) (lf 103916399583387) (lf 103916399583387)) (node (lf 68725987057741) (lf 140752723214348) (lf 68725987057741) (lf 68725987057741)) (node (lf 3514795) (lf 7231817309306648477710) (lf 3514795) (lf 3514795)))) (node (node (node (lf 303109) (lf 3547567) (lf 999895884366217238) (lf 303109)) (node (lf 11342766243) (lf 117656670388310) (lf 11342766243) (lf 11342766243)) (node (lf 125907840344261) (lf 1144009971319963694) (lf 125907840344261) (lf 125907840344261)) (node (lf 909355) (lf 140754334023716) (lf 909355) (lf 909355))) (node (node (lf 95117487743115) (lf 3424633) (lf 8560081975002093977638) (lf 95117487743115)) (node (lf 103915728511141) (lf 86867861291036) (lf 103915728511141) (lf 103915728511141)) (node (lf 13758931085) (lf 113256140750912) (lf 13758931085) (lf 13758931085)) (node (lf 17248886961) (lf 1130524465903140932) (lf 17248886961) (lf 17248886961))) (node (node (lf 118208171532435) (lf 138547525812252) (lf 1153049060572987452) (lf 118208171532435)) (node (lf 12685090981) (lf 1026933971449659420) (lf 12685090981) (lf 12685090981)) (node (lf 119311441748119) (lf 9150611998930776129622) (lf 119311441748119) (lf 119311441748119)) (node (lf 1040507) (lf 7010555458514021908492) (lf 1040507) (lf 1040507))) (node (node (lf 17044242358287) (lf 918836587491065914) (lf 17044242358287) (lf 17044242358287)) (node (lf 68723839311901) (lf 9371873817837565493278) (lf 68723839311901) (lf 68723839311901)) (node (lf 1144036915261587614) (lf 138003608616974) (lf 1144036915261587614) (lf 1144036915261587614)) (node (lf 3244303) (lf 1153022669206519822) (lf 3244303) (lf 3244303)))) (node (node (node (lf 139271) (lf 3490127) (lf 1153040261929697302) (lf 139271)) (node (lf 3825606697) (lf 126452763508826) (lf 3825606697) (lf 3825606697)) (node (lf 8486430125394151096454) (lf 1144009971320225838) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 2056395) (lf 855780692867924016) (lf 2056395) (lf 2056395))) (node (node (lf 96217938911371) (lf 3473791) (lf 999902483180912688) (lf 96217938911371)) (node (lf 34637904994343) (lf 1116987273641295900) (lf 34637904994343) (lf 34637904994343)) (node (lf 14966972615) (lf 136347495694400) (lf 14966972615) (lf 14966972615)) (node (lf 2023651) (lf 138003609256028) (lf 2023651) (lf 2023651))) (node (node (lf 14563877015) (lf 86870344859678) (lf 999920078051573848) (lf 14563877015)) (node (lf 16577454231) (lf 138546787336220) (lf 16577454231) (lf 16577454231)) (node (lf 9076798002144061571222) (lf 1117018059967332448) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 139104127525053) (lf 1153025967607234572) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 999903581552459926) (lf 117653516058629) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 69823216705583) (lf 9372080983420424912926) (lf 69823216705583) (lf 69823216705583)) (node (lf 128108474179749) (lf 1044959918052671508) (lf 128108474179749) (lf 128108474179749)) (node (lf 3195163) (lf 999917874062229518) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1253509) (lf 3244381) (lf 1153022670011826202) (lf 1253509)) (node (lf 3020251171) (lf 139646433230855) (lf 3020251171) (lf 3020251171)) (node (lf 14564270277) (lf 918836585008037946) (lf 14564270277) (lf 14564270277)) (node (lf 15906676909) (lf 1022438074040942648) (lf 15906676909) (lf 15906676909))) (node (node (lf 9731956877) (lf 102263641554972) (lf 140752387964976) (lf 9731956877)) (node (lf 105015105904807) (lf 918836583665713180) (lf 105015105904807) (lf 105015105904807)) (node (lf 1679505) (lf 963882476886474828) (lf 1679505) (lf 1679505)) (node (lf 17114800375) (lf 7231763265011608305676) (lf 17114800375) (lf 17114800375))) (node (node (lf 102815008776331) (lf 927836090164428844) (lf 102815008776331) (lf 102815008776331)) (node (lf 1515673) (lf 1144052852273938460) (lf 1515673) (lf 1515673)) (node (lf 16711885001) (lf 1022399588180606988) (lf 16711885001) (lf 16711885001)) (node (lf 140204310257855) (lf 1153002877996924942) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 6510092305) (lf 136347495432197) (lf 6510092305) (lf 6510092305)) (node (lf 35738356260921) (lf 1144008871808335916) (lf 35738356260921) (lf 35738356260921)) (node (lf 9076870068535266394278) (lf 140752723296278) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260711) (lf 7010510426915794632724) (lf 3260711) (lf 3260711)))))))
set_option maxRecDepth 524288 in
private def p41523 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1cd295ac57b0b6e3bba52eca5d14b60242959ca6b14da0242958c7f30f4d34863a384fb09fe34846b18d0d244e352a957c5770f5701cc3d5886ea55b0cdc04852ab8e920f32954c05506291fd63df88b90fe94a9e5488a95012135d608180909aaf05940484d419aae1d246548b7102e2388c95385911aae1d246548b7102e21d1c6ba83ad0e761b9436e92a9030a4aac0e881c9030e350443dc57b0abd061e37d85050b1221ec445882711c20e5c31f8772830b061c0158184a5574aa475b51f38d221bec8f952a98e9232a43a38d7507aa33a2953cd5716e235842cb8ee6a54b0b141e652a38dc61b743118733067e178a950c281076e0e5a94fc32f253b1a6c188529b872e4a4c2c7529986d60d9408c815d02894a5e211841d0a4d4a5633783bd0ead48e63a386a524714a4e414883f10f94a463a387070d3a1e0a432c8c110c9217e445885ea51f0594139928d821202428d7c74302e2166c8d7528b907e20a244cc8b111314a2618c82eca50f116c2fe48d791ae207c3b6c73f0eda1b4c1c95285a35623228d6c74307a605cc93f83950c8a46b2941c5050b0d4a063a181730b1549fe1e99176a3f717248fd527d8df21a243b5527b820203a2918c4510bd9485e4449216914b21d445292308fbb23143ee52798fde49de3d58072a4eb1fb440bc8b9102d206e440881aa4e7141429b52718f461daa937c8a90c8d49b634b8780a3e31c243c048cb8e7a1bec3b7479d8f3a232a3d1c59d0e82235c46d87a30f3a232443a91f10c6e1d5a935c16924ad482e3a0848d0cda482a934c7a311921d4a933c28f0cc9499644488d32456485a923d24710c9498e14491f4a4c3236443952178e82162c2c4863d242d1dc639f8770a4bf116c8b8525d8d1e1dc23c3c6970f0d222639e88d711b61e8c3ce88c910ea49723cfc79f111146263a49188a4bb162c2c486370d961d4292dc29502fe49661f59212a3eb1d248fa52578e920fac1d2525587b2460291ec66f247a1daa929c50d0a1e00da928c74907e61e22927c74907da45ba926c74907da1e22925c71102860daa2b1c71106d515762b186e10ab9492634c8664a48f230446e449d893e127401b52458e7e1d44921d20124831cfc37c86890ed917ce2e485f2a47f173434f845b0e1a180291ed2010ead48ee3c68782a4730fc43c1523787ee1e0a91ac5cd0ba20932919d17d0ed548c62c386d50c8d228e3d188a30c8d48be3ac922d8c8e232446c88a2a4571e7c43d52298b3a4892913c66d0b32489639f92210ea2488e46487a310e6235c41e522189221a3c39f86c70d961dac8d38586a43f233443a521d8936126401b51a7a34e21d290dc033030548660578425023a00da8ffd1ff11b9485e368876aa42b173c2e88036a4271d241d552118df61daa42bc8b110ad483e2858560a41b1a148e3520b91b61e7443a88d70f4623242cc87510d96161a904c73f0ed9481e80d819f1ebd4816072828f07de0c42901c71102860d9a900d1e911ad479e39f827d23cd47fe4608896a3fb0a0c175517ba2f6191a8fdc4510be547e644c88b110cd479e1ec83190ee6479c17551f78c8e21e445888a8a3eb0fac1d151f38e820a0c1ef81712347468c3b951f18e8216742c386cb0ea91dae39f876aa3df161c25791ed90e6236442a51eb90e647a646c88c8900f22c440351e7900e22c446f51e581de03b401580850289478e2018372a3c30de48efc07310321eae45787aaa3bb1ba408d83668beb107422f42f980b217d417c824c818b010c16280c4a3b71f248ecc8c70fd5475e07c8200822f045c374406780d6019c04b80b6a3ab1c440a251718e1e45c229ec53d0a861ba28e9c04502c202422fdc5cd0bf619928e8c2110469473e02d8421092e11728e6c4db0a01472e10a8296a39311dc26f8462a38f1d241448664a38b059424391c0a387125c33242cd80860b3426280c8a383016413480908aa7097c20483728a9b154c2a686e8a37f04740c151bd8b9a1d1c38386e8a3770b248da51b9a36a031c34282d2a36f0e740c051b5808603123f9c8c70fe5212e462884aa3671cf48d8858b072a21cc36687a311921d628d8c73d103e209c3d1879f119221ec2c4858b0d9618dc3ac51af873246b636c858c91671d1433d87629047121404846358c6a1d6446487a3103e22cc1c986430db518d631a86390db60e4c45b88c11045462e8c58645096146ae46c881ea353466c2e151a78f3a236a0f2c14303c9469624584aea31719c48c551a3a3220e5a8d0c5cb0bc1467e38886e8907b1cfc34784910ed61b442c347a18f4220f28cec47f0e61466e8b98882a3331d5c31c8392887310e401b5197846646562e584410bcd46363a483a290431cfc8c687a31192461c410879d11b61dbc3b886c70c661d4a8c3c3950d9a461a8c9c73f02d6168c8c687a311921d5436386cd0ede0e548c8c8db231f2334410518d8e7e207c46b83950da61dba8c5c0b5055d462614783a2a30f0e5c31c8752a30b1cfc43988750f461e7446488db0ea218cc3b5518382e60a0c2c486d90735460639f876f11b61e7443a848d0ce245fc36a8586a2ff1cfc348827d0eda45f632388db22f7233445251798dd619b43a951778e8205cc1cb517586321a441ec84110eda20e48b9c8d911ad45c62e686a1049618028b7c70b0f1145b6245845109a1) (q (ReplayFast.packedGroup 6 0x171c2ee442180b61082982c05b26094b663a392d8914f1d1c453527b80aa49ea452c5cd11491cee3a2873aa53f0a1494f47878e8e1e1a936c74724d947c63a391f0a3ab015c8ea42f984ce0be2062c105018917d602d85f4a40b1a9c902531b8d1e48428e8c26523a10b3608382cc849b0164126446180b61182232c05b08c9117e02d845e88bb016c22e446380b6118a3c2c7470f091e0e3a387828f031d1c3c047898e8e1e228b7c74722dd08d602382348ecb1d143b240cb8086032a063c043018d085e2e88216884f173c21340eb80aa03aa077c05501dd18062e68600828b015c0a240ed80aa03b2073c05501cd03a602a80e88193010c06440cd808603322f1c5cb0bc517962e585e48bff17342ff45fd8b9a17f2221c04908850e963a483a4874f1d241d343a98e920ea22f3c5cb0bcd1d9e3a287668ec71d143b147618e8a1d82981c0552605216633988589c7f19e471f523580b248d298cc173236245da79ac2a1053a3cd23cac79500314c5e07380a9262b02ac3325313a20243e438a90d6a62311842e784230dd14c3e374811f26154c3632e829505261ba4288c5110a2600da985c65d0cb602c490a4a5d94ba0d92984d107081e4382863d1290bd6431a983c6890bdd4c0e08184dd26054c1626c84218842117a981c0ab01d14c0614783e906214bfe02a8059061d4b4e2e6824b25a54bf63118730a5f70fac92552878e061a642e6861b250d157602d855ca5f3103c88a519d8df21bec6a250cf9fa20b848674383870a0e0a2f0d19d0bc14bde83c818f1e894bd6381857b0e694bce348868918cd3a4e017849f1d254bc6285852aa0333d6c0cf9018a5df06340cf8f26a5db057c0ae873487070e0c04852eba5d6068c0d38f14a5d740740cf8f6aa5d31c1431783830e654b9e011802503054b969728bb319c207ac59152e5a5ca07a40f88b68a5cb2f440fd8ac6a5c71c141c2813906cd207e39e881ea5c31bbc14183df0d22235e39e88d6a5bf14fc39a52dd8dde199c3a9c73d0ea54b6e2e692d2a5b31bfc45348059162201296bc1f113454b562288ecc8eab1cf43aa52d38c361c04452496383d2258a968c61b23d31a54362511f8a0a162246bc75323d2235a88bd117223d48a64d0922913392176458885ca57b0f641ea8994a22f175488b5269831a067c791481fa4d2207a921c8d50f4210428fcc73d24861d4a71fc043008e0cbc14282d485d70c641754a8d900e2092514c045008e273e1c0834a936b094472b4991a57a01ca1d5c2f305f60eaa4c7c073257a02f24bac69b051e0fa418a48a980fa020419c48a78d2e1e0a452c6950bfd225e2c885c285d709f4175487390e6236444185c2912b225450448598b96216244ac77314f1216631185e08ee707ec49d473ba3f2010c02380491322186c3018975151a1d1c39d86610cbe19543a486c105aa225c27a84cb0b221dcc42c8e3f132521663338e3f12fe48944c147738b8e299455789cf1532263c51d82810df21a243358491114a233442c889511b613542f78773019e0b9c11b830f1369225e360861b0c06171c3a3873b0dca1b743a48a290cd24b445328aaf139e2a644c7848d05021be43448647114e22a446088b1112e21e42f68445091a01f453c85010b264a0c9408a4f12d616c42bd855aa5a3011402487470e761b94377852d0a5616442bd8e3f1326260c4c58981091a1be48c292829c7f010c0238e3e912322c44484e3f9ce638fc14f8da0945328ac51089bf145225f450c86f90d120edc50d859524794b3e34485ec8f5322e43d48072971b2e341ef8b92a56301cc958821ca59b1bbc33385c706960d2410c83ad0bb21d4c965c88f1182233a964c15d01210bd617a824c8fa323143e848b5913221e236dc8cd116a1b6a963c59524494b161018ca999521f523e4c8c70f914b0e2cc8d12a58316b477352bf80e602dc95eca9b0f4d4aee3f68206a57305548f052b5902222043e152a3821a04c28fcc9910c5e2a3436e83810e6a26f48fc86dd0e6a1d1c27d92b4a3f3160404851d9902e20323d9d1d90f653a8622491e09d2711842794e4780ae01641b54d41867e0b5245bc8c1116e1b6a674c7e90f7723143dd486d90da32a645c87ec98330e0439a4bef8dfa14d48fc85ec9537231c3d94a5d83ae0da24e8c14306d1272e1e78364937b015c02c836893231b744bdc3810e6525d654686e30dba19543a48a5d1a82272c31186c50bc21ccc2f182730212012404891c100b617fc4c88975137a27f45f783b7046625ea4bac7491d4a0ef41d9823312e9264632a86e30dba17fc02d8749153627445058bef075e08cc4c84bef9d42391c2f58e9293972a3432a92a3139609cc31786c4951b1b7431684830e61272e6a08a5d1396306467487491d4a2a3419b8bee9833272c6a08a5d0cc21d246748ea5151a041c16b8bef98ea0edc5fc4a8d93ea27dc04849cb94ba272c752840d1ce5272e6a08a5d0e922a3475283bd07662fbc4e589c925592a366a08a5d0e9232a45458a8d01220cdc60c83af1d494a8e52e8ea51d12102c75292a30e9231d2951cce907722c726a0ca5d0dba0e1c39a81630691297636e83810e661cd49518d41257218b43178a5d0af63b9c3a38eef1a4316dc682c4f50b59297652e85951a424aca52eca5d1a9613fc2cf8d04a5731b741c092b78b02) (ReplayFast.packedGroup 6 0xa3c9095421a4ee5082a12c6f30edd508e0b483a887470fc41d1542190de15d2a0fc68307921d8aa0ec6fb0edd506e125836aa76f05cc9db54198cda1d5aa0bc1190289505636894138c7a161aa08c3810691503e47088d3281b1dc43b7863328171b1c3a8540582e60f4ca0253b787660f4c9db54098e160fb43c154078cb2484aa02c3b3230d500e1e38762a8031a0c3b14c198e0a30629ffc6f327b14fde43e922b251623849fb53fd82d209ec1d453fb8d3e1c3422d85fca7f30f8c3b753f787c21dc43b7863f0da60e6a9fac3e327e14fce3338750a7e31a443b8511f8e161a9488f53ef87020d1a9f6c28505ad4fae1428310a7d30a1433253e782e60e629f2c50b0dd14f8e35283f10f114f86119834ca7bf123494053dda34e162a9edc49d0cc94f663a893d7a4021dba9ead30d07514f4e3208586a7a3027c01b53cf8cde1d429e6c171030d4d163369344a797461490b53c98466178a9e3c8890edd4a8634992a0a78b15ac29b53c3852a0e9a9e0c88f0e350346068869305d94efe41687cb024549e693c8200a77b1bac99c53bb8cc60b5a9dcc49101a21a4c26a53b7a3620e521d1c28f07454ed60448442a76719142c753b1a3d6162a82ec39d03093f7e82e81b91fbd0b2e1658664a75f1f243d253ad846619fc2f353ab878e1d9a9d4c3af274f0a041cb53a58d4e19929d1c36d0e35464e1f09192a7430f6c3b7539fa45623843b7539d8de61bac9c6539b8cce1bbc3a85399851246329cbc293272b0a549295393814646d29c8c22905a54e3e33783bd0ea54e368c285870c6e18f43a892010ed54e2e44288830f3a45cc3a886330ed54e268b985870c7a1daa9c3c4450bf94e169158588a707159c38b5381a4021d4a9bfc10306214df620e845ca6f7167c99c9379a646234a9bbc1b30a6d4dd63a9928507294dce34e870708f2121c2fe53718366415a06dc29101b60c429b7c8d30ea14db608c91d4a6d748ac9b4c8e124f94d9e90f8586a6cb10bc41b807291271c5c314c8931175178631485e0887f19f421f91a0a6c70a3c18a536186da0d1a9afc67b23414d7605380e6a6b715fc39a53598f3a22f2917c48b245d4d5e0b28582a6ab1bb43028718a6a7234c3ac53518a6a4d3e4328876a69b095c3d4534b87c220a44665349814e03ba408c7a710220c9a8b5c233068d445688a916aa68f20cc2175345a3d61d629a1c13326831f443cd533f814e03a299ec593091a22c299dc593263d4ce62cf93378cda1d4299ac67d08824682999d1eb0ea94cc6375932f8cda166499091eb0ea14cb69428396a657040c076532990ba21e2993c56b22c54c9634085ab0ec14c8e3cf85c2a64314142cc931f891a161a917c73d05060ee4917531d83763e5298bc4910b0d4c1e3d3881106514bbe3338758a5bf15ac38b52cf85060e6a42dc85b259b219429a52a3820203b2950c27d113d445688a871522c54a6e20e8460a533181438b529583a2060a4c7c03b131d4a0e39e92cca4df1d0c94d51ef8e8247ba91ec73d2479460e1ee91828c6b1cf431a51998e7a466291dc055262d3a4e0118e9297df17245f751af891a46ba91bce472531061e3a18186a373010c8dc51878e7a461a8bac73f22e917862e585e0a4631bf491843a38e8e0e8a8f3c69123cd478e12f91e2a393016c8e451938772464a8b6c68b22d9473625a91cca3cb172498351a38dc24b7a88fc747246d23660d192ee87571d241d548c7834249a2462c04f254523062e492ce85eb016417a48bf8e7e447a45cc743254122c63a09282915f1cf494a48ad80ae4792455c7472475228605091b6913b02848df45f18b9217c21cbc743072d175e2e385d68bdb17242f6421f807e087a110c03f0441087601f821c88630104218442f808210ba219c041086502ee01d80ba816f00ec05b40b9807602e205ec03b017904ce02781328263013c0984137809e04da09ac04f026904be027812e824b00f409240d3809a034a06bc04d01ad035602680d481b3013406c423b80a208ea11ec051047908e60288238824f00f40934435808210d2111c03f0445048e01e812288ab014c22a445780a6115a229c05308a51dbe39f876e8bdf17242f7489391b2224a430c8d910c100664578018908f22bc42347ff915e1ffa3dbc8af0f6d203e457880e8f8322bc3e04851915e21423ccc8b90f31222e45c889c908b22e442247fd91721ff23eac8b90fa91f2e45c87ca909f22e44274869911621a23f3c88b0fcd227e458926e911f230445f48499182223a41bc8371091220641b88a090e320dc4384853906e214a421c881113d20d6440883490632204418481191022042400c88110011fde44087f68f2f231c3cb4833918e210a415c8c710551f7e46387de8f2b23143ca47f9918a20ca3d7c8c50ff1191e45686468f5b22ac32340738f5e01ca3d3c7ad00e51e963d380728f371e9403940198f3600623ccc79900311e5e3cb8018907f0f7c348873f02e20a0c8d14829905220fc4719208919b0f840b983950db21cfc1cb86450da618fc904887591b6233443a858ea4bb1cfc92e43938e860e4a1cdc74307350e563a1839487331d0c1cc47518e7a1d423acc73d0eb11d5e39e8756a2f31cf48bc458b8e82162a2c7c7410b1d161e3a085868b131d042c4458d8e8216322ecc5c70bb1176e2e385da8bbb))) (q (ReplayFast.packedGroup 6 0x23e645983c515ce4e3c56548f58ece1e3457d86f315ce23e43b788f52a6a22cc46e888f0e320db41a3823315e619a4a8448f595f62b9c301953511ea19a49e48af291eb23e414c88f4a57f1c441b348f58de653d431e88f50edd23e61ea8ae5051254ba47ac6030b222bc447c88f511be236c4708857243e1e7c25684af085211c48d08af30c222bbc2c585c3012e4afaa7ac6030b221bcc39f8af111f223d4a7a951f085211c48d08af30b8e1844577876b091a237c470889f095e1e7c04c85c3257f15c40ff92beaa731ed405b551faa3e53d637994f510a918a654d880a8bdb1c5c31485ecaa6f045c1a655358b562ba2a99c109067154c6904863f072554be1e7918caa5b1c2c93651f18d2e47c2a2bd45724115496a048afa916722cc578536987aa0a04a4348b3a6d22bec4598af90dd62bdc3c79524aa57165498b9529a456234c3ab5527a3d61622a92cae726d22bec4598af90dd62bdc37f926d11662be43778af30dd62bdc9b48afb0d9654542da8aef15d6165498b922b11a622bc56595238cfe08cca8dc6230bc522ce33a88b315ee546c573551d88a22fbaa8dd36915f61e2c96c83f92a2b07c455948b3a6d22bec45994f78f1a1d82a77c7470e161ba2459d36915f61b3436585ab15d22bbc45983ad078e0f2c5728acb05021a5c99d887d25160e4c1e7870b115522ce3768af326d22bec3c688b2a6d31b2ca8a94f715f2546c57b86ed15e619eca778aef0bc64cec30c922b26d22bd2a8dd4f715f21e4433a87632a3a0f2ca8d8acaaa43164c577551f8b2212b42468aeeaa3b53dc57c86c70f221d8c1e38ae715ca0f543b7551b91b6463ca7b8af90f221b343b183ad078e2b9c57283d505020e4aa7bd5150dd61bbc2cf8af715e653dc46d879d0ce6188c2f18233159622bc57354f78dde2bcc3758af72a2a167c36386cb15de48843b7927d0ed64cec57583cf15ea1a1c43b8623250e1c042fe886515da111429d812d29ed5456a8a8ae8aa330a045655515aa2a2be4340951715ee1bb4a77919515e5545e3c89324aa2b1bac3778af715e6544e2208858aa23180c99a54ef8d8e1b2c47b88fb0dd61bb457c8af30e8a172c33d823304562b2ca778ae5078e1d9c2c885ab15de2ba42468587245623843b7927d079e2bd48c6829524a653ce38786e8a9df0a04a798aef0dd62be43768af30cf61b3436386cb0ede236c90f918f07260eb4a7787670b0e543e2d5848d15d154363858364a9df0eb42c894ef15f21d9c3418acb075e2b9a9cad4df272a0ea28cbc685232d542e21b8426aa13237c46e88912a0f223c2ec871926c308649b05505888219f42f383450a59540e1a2852eaa03167462854ff846619fc16954f1a9e21d42a7ec50b0b0553ee16d82d704520a2c01b54f98e0a53de1c08366a9eb45cc3b554f387aa2b9aa78c59515dd53be1d98ae6a9db19fc9e454eb8c5e28a404854e98c36118aa73c2e70471539607a840b036a0802a5ec11b0dd1214e04f80ff236a031c41d80e7092e1a9ca5e47c590a61f12a71c6a10619538608681248993132425d8664a9bf0a4c1d454dd82460dcca6dc81b0f9d08ee2f5823aa9b319fc2f154d78fa21ebc097823903620b7407345f78bee151c23054d581f200ec027810d0f4a1f24a6840bd833e02f2a69c6b50d521992a68c19f0245533e087818d0245533639784870c62179c39786730c61532e42987daa0b7014c027905aa9931a743c454c78116160aa62c5150dd1530e0428582a98304bc00a8238a97f1b8429454bd8d0a4fa2a5dc4bd0a5152e623687a8a96f1c3c350824b0bfd52d63418766a96712dc2628664a96301640ad8241012152be12d803f009e053493b54ad8e2a0ddaa55c5830e021ba228bc5170dd152a627080eaa94f00bc06347b9821a048a038c4e108c501be037806d00e208743fb87cf0f725296091800f016d5286037806d00220054a5054a386b21ba2a50c0b72856048aa4fc10f032a048aa4ec0a1018d526e0568182a933186422f5497847a52563d787f0a927025406a80b915361ef2a1ec123287a04c206bc09501ad5246a3687bea91f04440bd81310faa1f8241dc09f01fe03a23b6d17323561db241cc83b1072463c8b9876ca91b1b7c1b4548b8e86522444f882511be1db2a44c6cf0dae521e9049485a3220e4aa41c0a3020e031aa40c26f046951fe3828364a78f16549e3547d8b3216745964ccb8372052ca3781110f7e1f540984017a4ee01cc3eb88530266005c2294c8f9996323c1d98d44a8f71a4462854798dee15ac29a5477a4a614aaa3ad2cb0bad51ce3698392a8e30444097546f81360352a36c7d5025d51ae3bd85baa8d31c3c30054678d220a0c46b5465878a0ea2a31cec91c9e17ac76b54618fee1e9a421c7a71086185aa2fc1fb16e551761a986e8a8b71bd43758719118622f444c879d0bda18cc3a948c18df249048ff88c0a8b316ac3c9529b88ea4a6aa2bc88f11b95156105821ca8a70b0411a545180b64c42a27ccd91aa607ec5b0544d85f6040419c544b8dde4912a24c3c1288f19bc3ab54458e920ea432e86e8a8871d248cf5441a4021d52a1fc123287b1f243e9543b8142060aa1cc0a7030550de07f80cca86b1a44904543384ba49daa18c3f1284d50be3758754a80f0fb4a039408a85b0fb41d2542b8f6e1f32a14c3e9284f) (q (ReplayFast.packedGroup 6 0x4c1aaccc053009e37caacbc15d2b2b1b7c37385cd0b9e15842af84df08bd564e77895919db21c5474340bf812202fc90a558f873219142c6558d84e20b52ac5c4e5107556262828588ab0f17342e7854108c1561647b88fb0121560e25e958188fa110aabfc33504ee1b124dec6df137937160228dc4aafb1b7c2e685d106ce0da41fa824caaf7090413c443580e620dc21a55798b2e3362abbc8db231e0e52abac4bf0a4d55ceab98d95033e3762ab9c1a3034e35f2ab8ce85081e39aaab7ce290baa39e2ab6ce7f081e39927bfcee103263dfaa99c7a92a6555ae0b2809104e609bc16a5569869e1ccaaaac1070a014b56126836894671b7c329865b0dce173402b805500b629cc2b284f314864b54519550f9d0e103c73754f19d9a3b542998df8a95b0cbc362531183d22e6a7eec16d19293efe9928b2c9eff387c77081a3034e377c6ce8dc5822a028490a4aab9b3e067c6f04a6390fa4a2c1ca49b183d22f3a40ec4910b151eae0b88d4e8aef1e3493645598d4616d48b74063809e018c7ca40658f5615ca031c0531fba37146e1855100a23eb40298fdd1b8a370c2ac806302ba057ca878fbf1fc217e438a8fea80c71564032806300a23eb40298fdd00ae37141b0835526223efc2fc8feb0e2a160c7f0455980ca018c0288fad00a63f7402b8dc506b60d847e8931104964a444d88aab07b2280a032c06300a23eb40298fdd1b8a370c2a8955480c701447d680531fba11e403194f100c9018e0298fdd08f63fac23c8fe100a23eb4004806100c63dfc09287cf10360d54a568fbe80cb01447d6855900a63f7423d8feb08f23f840288fad00c201940318dc51b861c541b08377126a1ba440e851b10e2298c7f285970aed2a2638a85d51511556e423886eaaab015c1b083550e6617e4988455986aa3efa2a8c5510ab21ba2aa7c7eb0f92048aa99c7ed0409543e046846108460d8437454f186c20d5439a5479a3aa1ba2926c105236942ee17390baa3e31414a3c51c385264632858cf5321620a7c86f48f98d761ac433243ff95ce0ffcaa78ab287ff23e457d83ff15da22cc57891c315ee47c457795592a6547c61ff8aed11661e44aad51c391f22bec57883ff15da470c459871307d647c492687930cea0f1c3b3859115de543caaa524d880a45328f8c8b311f22bec1ff8aed0df62bc42b5871b117a22ec3ce91730ed618cc8f883ad0ea60f1c57c51f187fe2bb447c8afb0df622ec8b9876b0c7a22f490f83a515de05a457ac5050b1d23e68e188f58d2e493a1ffcaf107fe2bdc38191f115f623d457c88b30e92559c9f28af50b9649f457988db0cce1e74a7843ffa3e22bec47a8af911661d24379956b0f3a23e4ab48603249a237444787192ace0ffc57a524d8e9247c49268afaaad355ac3ce93bd15d21bcc4599567266a2bd4579956924f955ae46d924da4fa559c57a51f1a3861a5c384924c91eb470c47a8afb0f1a47c247ac67511ea2bdc3c89402aacb15ec39854238b964f229f9c5cd279123d633a83c70ec623d45658675078e1d9c2c8873f0e92559ca8f8af515d22bbc2e4868924fa123433888df11b6227c90f827b2846162a8e1d1c327e654ceaae8af8a9eb4b6c96882672a654ff60e885bca387559457d873f23862bb43a4956715ea1724344927d11be236c90f93f315f219d43c883c715ee1d9c47a951f0b222b2c5748aef0ce212342c593fd113d4fceab28afb0e92470c576956715ea49f446d879d0a1622cc38892450b962bcca7a93f2aad3199c3029508aacf173438693e48fc71f043f15565a3862bb42d995511565557633a9402a387554455991c315f61a5c1f985b515e22bbc575955d2a9a2be2aaec5051166165498b88772456219444788d32aba1e3c3aa8ae715ee1bdc2b5956388161c6aaaec50525b24a4457b8af508a251e28e1c8b315e2470caadd55b15f1470e8e18af1078e5572ab0c70506cd5576aae8af92abf19d43b1555d9166556e57795598df61414aa95557a456238498d5345a64216649a25549a7021daa8e1c6fb23865544559876b11b6487c37d88b32a922bbc282938d117e2be40b487912aae495aaa4caf12a922bbaaabc769078e1e4aaa4d33d0b2a2ba457c92e38cee0f1ca8f51c3aaa22acc45987490c6618f434392e32a922bec37d86890d1e2bd457585cd15de2bc4282955315f21e445738af72aaa470ca7955558a0a1bec2c388772456223c47095550edd552645985b50f1a2bc45778aeb15f254962829548a5c7554455992e315f60fcc2da929115d61a2c57a52e38d0e5494aa88ab311662bbc57885052aa62be433a92e30b221d82971c8b30d0e549457885052aa62be433a868f15d61a2457a863d11ee161c43b922b111e23843b783cf15ce1c3caaa8af70c364b6c27c92d125c61ccc08491c0aaab15ac202871aaaa716549c655258df65492918c5c924615546573954f83e22bc2aa6c78d2811552e34b9408aa931654aa3c7512a8b47ac98b55438d4616d492851c38dce23dc47d87490b262ba49cb86812385550637b85950ad61d44a9fd3590e2d54f63859244aa774d6438d52bb8f524aeaa9ac705248954be340951f8b561d9a9e4c50b288549163a486e887ff0ffc333866d0cde2bcc574919715950ffe57388b327920ffc92294f595de165457853c991661d4c464917324f9) (ReplayFast.packedGroup 6 0x1172b26c4850c61592e2438582ac9312fc2805647812e02e2b22c7090b5e582a962c14b03664b14098564384ee02421bcc12f06f250fe40d87d88f9f0524a1f87ceac83025407980d4ac7f188cb1ec6730d8958eea5e8144ac7305948e0563786be1ba296cc78f25b158d623c845cac67073c42955ed821a57b2b18c09f01fe031ab17c11303a605124b7c519294525b64b7896d012158b62418582a973014ca5c562b803a009404856298036008c048561d83965872a52ca9b2949536ea6d8126ac4f12a405c5625809e06cc93c56238906137c2a0845cac43014c20a9364ac3f09dc31854cf82a2533a052c11d0311028e05180a50cc958762a29416ac37177c221561985ce034ab0bc7ed040158560df82e101a5584e0df946e871b00f41c65611882a17ac22a541782be505ab07c0ff2369137626e84e70cc95836234841508a610bc419884cac171a8c3c444ef8dd61d4a274c3cb29690bf627484ef0cc90bce17982fd0cc958260e59416ac0f14cc0985605821e048a05dc29f01750ac601a845904990aa615486390561108623d85f9084121b6101886d0ae5580e0af854502895806028846d0bd61e9c400823cabff00fc0a7804f08e650caafec14b022206cc962812eabf7153c08d8144abf3096c2028372844309441058220abef09dc13785e2abeb142c2bd852a800b214493b800508a554ce07e9532abe71404af8c677099557be05482f301d557b60d1954faa9e080aaf5c47509da4df2411c109104557a617b824d2bcf00b407555e5808211bc93b55e38136034a463c8c71e0e064478655dfabbe06940c88d80aba70b4c16c8105018d572e2998dfcab93572472e840f1ce902f607c80bcab93102c2068e5aab8f029c90a4e778a66332e07a8cca936b2c1c5b28b6b16962c6c59e83d508a2230205fc68307961d8c3c880be906345cc3b7482f8dce10a4295482d82a6048a415c1490f9f043409745c5ab9626d471d4015802a08721e1c40d2b350e3693b87cd024502fe1e582990e961f3c416838d2b92571c73b80bf2ba605542e2840b106239ac70f825f01fa0f0c417882b101e1fac19194e504020b746e081b12bc303fc04f80e6ab5356a410040bf8d0619741e582d32b6608b4341865d0796575ca8f812b025256f405f4e7787961f3c73b95c6abbf382c0c78d8aab931a0c1e587672bbe01d4ae495c6abbf1a0c1e587cf1b62577636187629c1306942058d9d1b1e364c6bd847304c63822aedce75034a3622aebc04700860b621c6c7cf0d060f2c3b1807b071a1b0c6d855cf89865272704c0410e2a013407a91e09b63197416b8dc506910e362338089105a1f3c34183cb0ece197414c838d2b6638240aa95d705ae573c6d8840b0322387c7038e1104c603f402085ab018e027c6d38521009a576470a4db182aa119c041807b1d3e39747478263081e03f40208db1242a044c6f6804f260d36c61318467013e36c4290804d1d2a576693b871510320deaaebc3cb071a1f3caeb8e0b031e39dc6c555d7834a06446c08e7785820d1a704ce75032238221c6c65d07960ea4047882d0f9e1a0c3b186df0b9a17441c695d71cea3a143c6832f106209342008e771d0629741fe55d78cba0f2c1d4882d0f9e1a0c3b186df0b9a174414c874b2bae1e341978831049a10142058e8b07fa297474d55d79d3e387c2058e9f0b9617441a383c328a620bc6ce87b701f2575604b80b6871b19741e58467105a1f3c341876305320b4c10c95d30e961e341c685c59d3e39742078830871b19741d485c50b9617342058831071a387aae9ce751cb63a142068830905b1a0c1e584198d7a1d8a1c6c40b07862c8458e8afd163e2c9441686f50dda1d0c1c5838d2482211446f88dd2a12224445b86690bb6106421755d19cba064470355cf8a4a0d22ae6c1cb03091f3e34183cb0ec61b9c32e85cb0b9a1f3c13b86310d7e121c24082d3068614aa9dfc4c3018d1f3eae3868307961d8c3b3874b0f9e4efaae5c25d04ae3892ae2c041007e38ba958c20b25611f3e32e82990d86130c08382d3293a0d0c3e795b3ab6606840c88dc8ab67374c0c68e0a8f9f041c063809f293a570c41881fd03fe07c43e78dd31cba382c6d8803d04c2043c02681230f8e1f343dd95b324ed1f3e083949d081a373c3e78e069063172c2e68b21163a181458f47cf82a200f4ae18107018e027c08781230f8e1f343e787c90f7620c41e181ff081a07c4ae28dad2b6751bc23384cd2aa94efeae386830cba0f2c3b3876305321d2c74f86c30986041c169949d0686387c6ef8197021e05449df95b2ab9316aca4e55c78d060f2c3b1865d0d860b5a598cb310f4957162e585cd2b8a2dbc4938b6d0c1a49daae2d5c516ea24d43049276ab8b1814308892f0f49570ead28b66ab831ea43d287b5294b1f24a524b318f92049a597cb310c0a2cbaadbd5b71b16067c6e955b7834256daadfc1f52b3556f60118075018d56ee028804d1b5556e604f80eaab6f06946be55b5ab6a39ac1298e56ab6b098412b8e40ab6739ac74f840d2b65561e23c9586ab6706841e155b1831a3842ad5c0f9012e56aaad7cedd0326386aad6c7bb01a556ae05b87b38f66080aad4c7e90fa204baad3cd89033e3742ad2c5cb0b9a568e5b2860516c556863ae86c4ab3f1b9c293559d9d06103c734559b81fa)))) (q (q (ReplayFast.packedGroup 6 0x1802bb9c66305a91ffe11c87ff0fad5dc6047824caedf1f7c0bc576d82d250a2bb5c40521cd5da6108824caecf0fb4b9657658ace1c6abb1cce904051ece04b80f9031e1ecabb0c10f2a9d5c161f6970489a7033c269573f8b925cfabafc1712eb15d761fa941aaeb70fd4901575987a20a0c1cb5757a9260ab2baac66b0bad5d4e1d882812e66101c9d457518b921a2c44f48a38d16228aba7c3cf2de15d362c6974b8c8a0e5aba4c0a103115d1e387824b06d1563e93091ab2b1d5d16b2c8188ae872014156574182e22f22b9fc6fd116d17fe34e87070bfd5cf61d88b5eadbf0a1cb6f573b8d4a0fdc8b7573982d605cc5af573787620ebc570418b805e00cc0c55735878a5c6ab99c0b50ce20ab2b98d013033e3d42b97c2730671413e11482d8883f107c2505045a09e06e47e34fbd9f7a4112a32c28928c95cb61e29398970f12442c744c787762e1a25cc4b9098e1992b95d07d031e3d22b94cb7303d22f5ab93c48d0b195c9605180c6ae470a241d455d3aba6028416c57218792498ab8fc10501995a2eb4583a8ae3b1c042ff44398cfa468421c85e2ae370fa48c4521b805e486ab8cc3ef23115c5e79e818f20e5406624486649e1f40640d181a71e1d5c56134824cae271a949275711820e5a0a8aac45122a95c3e0af8144a9c7092ca71541b8e1e506ab86c2d72c624faab85c05700aa078ab84c30d24f60c52b83c0e906155c168c6865922dd5c0e31b858c887308ac21c5701913217cab7fc32f24095bf61ed88ca8a235bec0bf817d242a4bec38882470a224912b7dc28f07de484a8d7c3db0ee1191e2468647113e4a2c43c91aea6cf4844282936711b55be6915858aadef02840655391850e4e42b7ac2292dd95bce0ae8144ade3092c38794b706ca180c1b68718addf044c0a256ed851a091c10b5375a5ba23248d591730dde199c9ba96eb872e1b4c31f9208add3199c37785d8adcf19acb72c319031e0ab2b71c249042d5b86246859927624e6ab6fc229042d5b562ce816d242d537eb6a94dead9f502432c96cead9b232431f96ccadbb0a1433c8664adb705cc3b8876f0c7e18f4368926eadb345c4a5b96d788f61172b6ac02d0062060ab68c02d050e574ab62d38124115afe1d896c4ac4b052cb1254eb8c5a53aaa55c5cd29554f563a493d4ad6b1cfcb68400388d6000ab28c46f2ca1553e0a8954eabdb052caf6562188d25882b3ac14d2ce9580612b96009b63192c6d854dd82a65372a4cc47729314c363a4930ca3df12348f751838e86460a2efc46b0bbd5a0623996b4a92306fca4852c582224b12afcc14b2bf1594e91a9652ac2b1bccb4055ab81365852a72c18f2b5553560a594d4a99b0554a72548984ee533231dc63b291152c602294b0817703ec05d561188e25842b03c14f2c0d57a608095e8aaff19e4abf54d182a25342a49c0f3292508ee12b823aa8fb1654a3e53558dea4d5200bc271002d5a3627296beac5f0f1cb465477825251dab0dc15b2c5d583e240961aa8ab0944a2a55ad870251fa918c68b246117de24385f681af03cc06b545384da514a8f2c6f923c923160a488c485eb099c17a48ab8d2e22aa404c0f7064e56b44044ae587fe2b92af7c09f2c1d56e608095ee80c7013403154c981fe56e22acc3f90ab14df638394c8a60b11d49be473b88ee4c12326c64d0e7517d623a85f4a3a3011c8e856d38d4e039418a56d18b9245f49204fbd83723ef2b67c3ed23194fb619793ecad371bfcb4d56cda3560e4a21fc625087d5b2e0b8858aad930f2c3b1554d8d2e5532b63c791283d5b161ea817110520e5ab61c50524dd5b063858782aab7469c9044d578c6618e4a43489b84e6355a2efc14f082a14cc219955b0ae9147608380cc826720cc44d40178902177a002c51d0dd1000e0298533002e00140018132ad7f075499556bda34208d2b5dc08f01121a6c19c421f84ae1754105821ead73040407595ef26295ade148830726294cfe08184e5039e4cfab5ac2632d6705643d456b1820a5a0ab57c10126b95ab632c866309e5528626f85b880df528403755cf820e573aa74c4df0a8253a42c156ab836a578a407c80f0fdd208e13a8822ad5302bc0568664ad4f02bc2505665820e5992b52c1090a015a8e27281030a015a8634c84972d3f19dc3325651aca210bab4ec709114d5a6e3c7926cad331a941fd8782ad2f0bcc080923aad2b122c25656938dc21cd2b48c47708bd5246b0981112921530e3dd87d101aa003c09743138112530a185c3130cb20c2ab47cbbd0b663462b46d18d2d1719443b35689876e2c1ab43c8d111221772b42c53322595a0e05091b4ad031bacaa4567f8d2a17f2b3ec4510c0a2fbab3dc17b0fba1f1a3e7c10d0f9d1ee60a487b8acf34754afd86e8acef15540a2567586ee50fc0975673812a59ca8cac67d232959ce07980b882671f5c0995671841608e2b37d4b3018d59b620a8469085d59ae24180908f671ecc05c566988f20242ac5c1d52b15599e23b84e108b9593e2aa964eaccb12fc0635663a4ee1fbc10153bf820e4efab30c4e5020603a2b2fc721297959760838090acb713fc22142db8fae04ba168c2d10ca20b6ab2cc11d0dd151de0158025003a00c4a3b5657a996115ab2ac7d30f9253860a494e0aca700c4a79824c8bbf177c3185651aab615cab27c47709be) (q (ReplayFast.packedGroup 6 0x16741dc91b2b16b1ae49805117a22e42bab80d7010a7562ce1ea8cdeb1630f549ba58af877a2c82c56c5052a8d48be2d2922ea30749848d59182b1570eccbac928509dd62a68f597d2ae9f5d3c3b751fd862e47f2b26d8470cf20cbc120964d0d89629e33b92669147232414088a2b14b49dc40c8372b1471a3c3b5555baab622fac4dc4913135178634b86ff0bc14bf623c8460a51f164c905940f0ede48ac368933a910b2214441921f22e64cec368876e8bc319cc311963f25fa17849478732b14350ac3dc536f9112485c9e3877124561b1c319936eb13f19b42d28756ac871214b21589d9fd206e483351ef8b3647bac4dc68f26cd47be33880b523dd62663c697b8b12f1c1439b589587f25fbac49c78f2f716246379876a993f1a5cbd84c778b2a4e6a585cc771616327a43dc50b10f500c601680310311623e2c583cf273d623607285b107ea050c0f141e581ca16c40f24b0b83f62c2ac45c3db16214ac612892b0a9831f543fe94c0b11302540695887858a5ac2c42c47f00920154080889ab1070f24a5a510d880e4432c40c67730ff1e4c36240cb81965bdc14a83a8a74b0a3c9d2587d8a0a4c5ac3dd6e925964e6ac3cc1710b2e2072443c8870b85540e8ca84412a0561de99286bd26690b0e34d8285065e0b0c16b587587620ebc5715873821a0e32c38c48d113d5b6e1f096daaf831d04be052678e92499ac37c7450dd15e361dd978cae6f0eccb9b55ab81ee56aaa66c1912999602637c9808af271974bc9586d8f1a557a704c1551c1154263769508b0d712342c984aeb0d319dc36258678c324cd2c32c1510719618e07581e0af4b120c28055198506546245bc7072f49190e43b887d116e4a2c3218398af43487c458467b8cf65e82c30c22d05a5617e44285c2af5719d434d8745017e13a4197828507965eaac2ec6730cc950f6086943cb0b70a0c1c9585987620ecc5bf583f8e1a60fac2bc41d088552b633c869b295918a63148322a7074cd422086032706149a9edc69927b561562ca93d8b09f465c5b1443d8a4e14a421e984eb0a7171c33487430d220a0c44f53e98e8a4fa2c28c47f0a595f36be6983cb09f04ac048570d850a5c32c26d3dd30795b2634196c8b0831a9cc20584b964605c466b58498b42063c8d256db919a4644b6d5847850a1a6c197830cb08b4a2c47188272456141490498438c7a163ac20c0e5061d5c9e2cd9726b07f116c2b2583d8d1e4822624c691189141ee7a3818f20f560ee142830e858758c418742b385660b0c3324c498d1e3122c1cc289067160de1dc8b1ab06b355cb6253e98d4e4fa2c19c171178960c633c86c4aeef1a54bbb5439839e50e2c17c5c90d1a47da928c65d0cb21d2492887092cb2526ac16c27323a560ae02b805503b560a60188180a7a7233c46488b724c24f4ab80d70110cd609e414839aaeef19ccbbb5825890a1402a7fc28529fd500e1e3918d0ca2500a9b5d36b117d608e3489821917e469c908581fad520622c0ed1d106d15e1e3879786a90f0f7c3488283290d606e8d38588b03347441b15817a3562232bbbc6190d891e1624897768f071c2c3c187850d4616e2c0ac70b114d32a66548134b0271c3cb3f52cda59a2372c08c65905ad468633991a0b01f19e416a580d8cde58528f2c60523c9602e33c82d69147172445158098d1217cac03d71b23860932996d32d0ea957a613395e8b00b172c8e88346b0035f8cc008b06b0070f54410580187662da2bffd133227e1c5488357fd8e121ba2bfdd6f71edd5fe67b2875d1ed153de33a94f6afef463cbc2917aafeb1a5c3c457f3a2e6200abf8c047008a0d32bf7c69722dd5bbe0ad96eeafdb0f64a1a57eb8d125ad2bf3c0cb2dee0a5492c57e1afc25f9abf4c6750ecd5f9e60a83bf15b107961fa81e48fe30cf419d87950fe20872bf2c17327ee1622bf1c3bf0762328abf0c3bd07762da2418c83111755f7e9cf88beafbb490469b57db8e1e2292becc26504995f1e34897c6afaf172c92257d5877609f4b7357d3877e1d52be8cb6927362d8abe7c3bf160d5f368d393168c77190c31d57cb87b230a2be4c1e303be029c07557c78d1e311aa20c69107b20efca209208a4cf1a6c93357c58cde0ef4b6256dd8d365b72744ce89081e39cabe1c3d507a2317aafec0f52bf95f062e4849111455efe3a386a524cd5ef680f819f1edd5eee1fc96c0af731c2c1fc88a6af6f0e7c33257b5a9660b5a928c7090b6649425ded68f177a16bc5e0568f836216d4b4757b387f245ba686c66d1a195ec61fc97af8b6645babd6c1db0ef60772b05c3fb0b6a582a1d1c3c707455d16b549744af57132416b57a9825a14dabd3c3b1075e2b62bd2c69d0bf94fa634180bf27d15e7e38486a52f3d5e8e4618716af3f16ccbcf57a18092011c2f3579f87f61e225c8c3d117215d0e337938f063209f4ba188d0af3b124444f579b8e1e0d92bccc619296d274638889d0af2f1b9437396a0af2b103c83d57938dbe0fac92c817f1c8e05f490a57918e224c32bc7cb79111e4d545b9578d84fa0c64b99578b8146032abc4d1ab2f095e1e34f85fcaf0b190c36b8392af07180cbbf578182e605ac5b0577f8e0a0e0439b577daed6434abbdc9912ce50e9e14783ef074d5de638085fca45f19b4349922eaeef1a4c44f577584320aaa300c05900b6) (ReplayFast.packedGroup 6 0x48b62698d6b0f5648ac1d18ca102e64b3a269d8ff09a50e4628287432e7e0e44be04d5f8e861d4c46888c92f1262da692c5c70cce48b496e44d39abe2f3c2698d25193e34e26afc3a31942337c1d987ab245605ccc7f91ad251623543aa87570d965c0a40fc81f073134963d5922b311d343e14198bc98b717342e5863089a7134c33686670cde343c6af91971825134e1d18ca1317235b41d18ca1316635b426986891aca1a4462d97991abe1bbc9c044d39ada0e8c65088d704f61914141828118b6304c1979531119235b48b992090df634e49208d650d361eac42f91710496497c222830f09a63492a98c3a319420a04a988c12a90b0f5446bc8d72d9a1b34a4256cda4121b1c46b553196ce0e8c65083b92f7d1eae47083a31942337c3d58679320235acb6483cb0f1a35b41ea92411aca54c436997ed18b65eac12582c2aa6364046b5874519be1eac47096c90f1a35b41d18ca107aa2d9c1d888272d9a54c2c80cb670746328466f83b30f56234c96e8d5f2f7e465c3368d0eaf7f4b743ab8d5f0b4a465c6874a75876e19bc140882711a616740b887590d9a0e623d6c6690dde16643ac47ab98261eb46098827074632841d788e10f56316c1e8985b2eb21b4cbf68d6d2f722f3c0b58b668f57209c1d18ca1223e35b41ea93a90f562d9a3d6c827074632841d788e111a60a043a1990118b65efc6b6878d1ad64e3c33792dd0d921b346af83932f3229d46b28d251a9e1a2c24887acaf7f0e8c65083d52f7d64061d18ca1075e238441388d307a2616c36686d3271e5fb46b5878d1ad962d691588e110fa4a2ca25c3d528e529de2e5829124a653ba53ac3a319420f4c2ac8bce936309c411a43a3874626c4a1443a3b20a0facc5a83a3078e35aa1d1cc5b14ea512c6098cdf06320e8c3a5879321da0e8c4d8909128962d9c909818f052a49347af4a75b20a26c453b8a7507e6484c32e870b272e4912c5ad90524ae26c64d88d4eb0871264c535835a0a206e47e449b199be60d46b68b6730860fcc4d85843b06a35b438598431ad660d44558d6cb0872d9c66f98351ada05a4a258c130b3a1c2cbfa88af119249842c499010b1614142488bbcb06b60d45b35381a7025efac1ac16907465efc46d921f306a349440e859d0b3635ac9718d0eb06b60d42cd9908b06b0e8cbdf88db243e05a43a492170b1635ac24692cf1a1e54bc1ce839f1d5a5a82bdfd25d0ee21dbc93e8d250d221bec6b28c5b24be34e2b3cd26122e6162c2c4863d0da248229a9c24b2da514468b992610a0a610c90843a3a6a6316c66f83a31ada0f6c5e78d4f16ce60d4a258c1314ee29d428883c71a7235ac37d85050b3a4e2446488ae87472d9c9a98c5b285205a4a258c13074659e4c858d4eacf31c2c9a98c5b2e761a9488f9429079e1d2453b8a752cf2091cc8196592f7e50e4c5a5903879e4d4c62d83a316ce2f3c6b59835075a172c6af92dd11924984c8157bf8e1650a492292192f7d59e6a14874906ca0dac4ba837f0232029c90a9678b21735ac2ce979f1a72141466f88af11924984c3e97271a4a642627a8d0ea3f71a2c8fd5835b06a4d4e66f944b18260f5c5e78b67077629d4bc983d91ada53bc2818d4f0ab23494248874104fa64241e38d6b0cde16742c3887924564d4c3c2590994ea337c1eb8bcf2f260f646b694ef079e29dc9cb918ca6a71b249a959078a0a1bec9c65905979e337c0f48b66b207353cc80c59d02da162c2c484910a0a3494b228d38b11f61f42ac8d24b09b028401b544ba8965d9c6b6544b8e926134a258d4f1a1e2d9c2cd946502d25b34246988f2e594e7e9cf858ab09b2d9c6a786971ada1a546b286f90d323494b9683cf28ca05a4248983d11b6487c2c5859b3202343aa25d72d16ce512c6b683f3179e07a466f544b8e925b34a258d6b017e13a42c8984ca8975cb46a78b67079e1674c2685cd0b9635946af866728956136b9694651a9e0f3c0b482890e925a849068d2509126132c80c3c52a5e35ac6a7972d079e51940b487490d2e1a646b68d252d9a1244c1e88db243e162cc7fc59d16cd60d6b8d8c5aad9b1be437d8d652ace34e2967c5910b1612342d58d0e90531b6436883df10524b3a6abc6d90da21b2c1d983d51aae60d4b668752b1fb13b41855859b0b22c441df8cb0b1f7011c022834aa50b4a14c2d58f9888a47c2c7bc237088a51a2b3ec68b2cf901863e5879900c2048ac7ac5b331e70fccbfa54978416525ca2a52b180a24ac2c78c1f103d62c62c77c60524614f9e0b993e70db21622c76c50502e6163ac75c3b7117263a694292dcb1cf1b642c745ed8dee114434585ecb15b1674c5652df8dee4b7ac65c5c731954fb633c93ecb1cb084c14b58e387722c92b52d6a50d89638687785d52155637e30198dd888a22dac6dd4b7161563661d692dcb1af0ecc1ea96c48bdb18142f651fd846e47f2c69d8d306e56356347917ab1a7184412d96e8b1a303f407c82aca71349849c458cfa34e628ac66c24b308d4f5e37983b307aa4f5ac65c66b254163263028b5a984b1a3c3488c24a7af4f5c96e58c782aa081c93ad27506e54e1e34a9386989f52dc62758c58b4605c490b58c387b24fc2c60c6fb16a162fe1d98b0cb17b0f741cb58bb87be1dc2c5cc3b916cd503e915940ea8e71dc43b7863f28e562de1418784a367))) (q (ReplayFast.packedGroup 6 0x15242304a8f8b9a174417a9927137a1b7c2e5991328a60d2408996ef2c36304c98549cb9c4a1754725460f8b9633ac2e5945e8c175ca467543718cda167c3ab421b8c0652ec0e285cb043635cc30183710f26564a1b8c5cb043635cc2e681c519d6649c6b8860d0c16648436f856702be183c24192a706660cdc60d83bd246a272c2e685cb1ae2318c3468ceb062e1bac5498a8f18360ce4337938f04fa03c45eb88d106e2201440387a705560bac3fb82208c1f0c5c2e685cb1ae21bd43758a93151e1b7c19a833104ce306c63183650cde0ef49c7974304fa1a341e788d1119e2014403888f01f20aac175871b04420dc4a30421b838a648436f85cd0cce1bbcacb831717ba2a745508d790c1e184454a8aad068e0eb427788d1100a34bc19a833104ce307463483652e8609f41e782ab24860d2c2ea821b0e2a0dc407c87a7100208f472585231c9d34be2e68bdd1af2071454f9597324226f4c938a950f260d2cac8810902b659aa54ac5cd0b96644c5568a950f263a8a657c9bd0dbe0cbc19a82c5246a64941b24bdd8c0a0e8c0e29597324e64842e68793155a32bc0f88bdc995f18142e68a9f0b96173cbc98143195e35241d98ea3322638f42ea8ec508fa110c94d84f51da211446974a9f953e181455455978c0652ee325865330fd307660f860518392a8e0248aa2838b0e040e24aa38b96173c23e965b07050716301864b0ca661fc1c09921325607142e68aad154652ecacb8ea2a977042437385cb0b9e644c1a08e3d0baa3b14024847d0886226ca5d55978b96173454ac3bf32050716301992b070209ccc9085cb0b9a17445478a931ae233ac6b9860b0c1a2a5476885eb1cb20d3c1aa824d05ee3ad46ff94ad1b86306c0e283bd1d460d046f0810d029204bc3eb80f524ed2a562e58a951522042413986df0dc6173423b92a71136565ca28592b87021e4a655c5cb152264aa5ebc5cb15220c5c199833718c6306c9c783bd11aa1e8420883d107ae32acbc98bd6955b33c43028cf495472a8c3028aaca487490c96e592baf265ca2c94cb2532122daac93c6df0b9a17441b382f52919649636f865d0c960b54c91832f066a0da41fe9917027a074c98559238cba192c16a832f066a48d2c90cd6f19ee07ec5bf591f9c760a7c6ce52c3b23e1654961591f9aa6167c685591d83aa580ac8dc1a10352377c2908ee09d670fd475959199c7a39bc14f8d9ea8bf517c6b14ea19cd6014c74285cd2ae2055407e8cf11d423342c8bc6df0b9a1744126836518260ff2c8ac6df05f60bdc1b259138b96174415f991184da08d2c87ce350baa3af2c86c47f0a51534600794d08c0f181c8f055c79c623b3c2ea8eb891270464ae345ef8dea1bb430288930bdd642e6e08eb305c639aab06c6530cba090418745f18e922df45718941128a5c6c1f483ad078e0d9c1b28b7f0496091c33784ef11a22324448889924c217c437493e524322d845aa92670cee4c8459b45f196fa2de437a86eb046e05a457189410b965e4c8e88b7332060d2cbaa85ef0be22d84b77868b0a625b84b06530187d25cb4a148941128a1c141c094f92b5a0464c8585cb0ca65e4c90a91d1014e0d2c98096ef0af64bd435f8736b2170fa4ad68247285253e408c83812e360f1c5bf972d15c60eb40b48941128a54d4281921916c2643459b990b23a20d2c095850b24a605fc0a2590d8cde166424695290b19642e33e9266b21307c40fd8ac8b20b121462d590396fa2dcc3028b78b203194432c86c4b1ff03e40a8819f040162f634d9300b167064c0d38f2cb013068c0d38f16aa63158422295309aeb120c6ba5531a4fa47fcc0454418dd6510297dc66f09dd24ee49d979327912aae01a824908bd24ee1f592fb2f3e24ec53481432836297c37c8689123262f4532971b075a29542d19901247a260a49dd8bd02860fac97d941b2f3e54c40b48aab125a24ec4a098b3111249f2555c04500861d24c7f871115564f92c80d73525f563fec5e83eb25f65e7c0a194f90f2562f697d98b9878e5c6ac59c91f1276165448c52fb87d64bec9018269246a4f22a98c3eb02865bec03e801b2a6203ac0ed588f87661d5ac2fc505273961165f380b515f95efe03b807b2d36160c384850b09555e262ca985f2ef3487c3ce933b0d9634e2ba5c59310e64cf294cc6f525315cfe3479890ae071a743838600ad9b186cbbc528984fa4a222b2c3bd0cde0f64a1a831904fa237c46d88050f3a0ab40d387568957015c02d8564854f0a9c05b44a78956129c44f56b5818e033433c80a2acd310342039120aa6316c40ef53a780b659a29c0c3b5274d4b3e0ae9608a3f71d04a9586d50f093f3e1db82811adb0f7c6b5c69111ad359637d98449a9f1a2414086712d6934e62cc933699bf19bc1e0875899430ee44104c1386ca07241b444d3846e22642694bcf836a3f3a5c3c505170d2d9e23b84608f571e3488f470d8e1615da269c6fd23f50e8e6a7870d074632845b3817109a635ac3d5922b259e5fa2386d3811a722f3c6b2870d0b9a134c6b5850b30dd2f3e1d18ca116ce337c5e78d6d09a635ac34486f90796304c14096bea7032f3c6b687ab24560e8c6508cdf16ce2a361ea86fb0a0a0ec40b8858f308a5d2a068c28301a22a348bb522d87a243b25e7c4d31ad64e045e7922d29ed4e0626998991ad5) (q (ReplayFast.packedGroup 6 0x30860be817f24293076c2c8c7d31c633da5fac1d1075107160e28c2115c60ee45fa41c5838a32c41e08b10838b0edc60e40178ba2172c00b80bf038a1e4497482350c961d8436f8cab195e1cd2697c1fb128132ae1c081c498d304142ecd629236907160e28cab198a005c0e28cab18d2176405f8ae316d61af47358319080e64247598afa94ff121c53f4ceb833e063c6e44c698bb2071400b8cab198a33ac73581fb081a29f45408c6899d7071465586bd198b194c32586c518c6543a655c5d9155b1b0c3608ef094ff09d462d4a118b961744c8845d98b9a284453f81c50b96176253fc3a30c0a35a2508c1c50b9617346b185d983f6640a0e2c017017e172c2e88cf50b9a33ac55681c50bb226c435e990504ee005c3258761017e2ffc1a5852114fd17662e68cf10dea172c67586ed002e02fc5ff866b0ca6192c73586c519c628442b38717118622442ec829d1d3e1d7477095791649284600b80bf19c6172c2e88ed70ad633445088e3b046a023caca8b25028607ac5da4a11817e2ffc50886e7053a0a7c74f8d9d0eba55d40664a118b9617440438107046a647a0e2c109038a17342e58ceb155a005c5078a130c96284465587630ec2644c241889b195f14841a54cab802e283c5098b25323631a67bf875d1d3d284636181c519ea005c5078a130dce192c3b1959304e60d041bf809108fa14aa0e2c2753209005e5088793002e071477840179422005c631c277320912062e585cd04ee12025efc1b10f9d1206240863094230e0400b47e7928207ec53e45f19c7e264a216d35926a90a6e11a833f05ad005e14d8017038a543c35e9570802f005c1a58a0d1422283c2e58ceb05360d1c4de81c50dbe2c943f38367291a17c45da97932afa0f34c92824f04d60a647428e6b1efe055429284c32b363b0c2168cbc8be31f9ca4686df06ce2c9400b834b141e0d1c4de81c5036217c41e68c7d07fa64940b583051b8a2f266f281b91b4d1f9e3f38bc917691f9e50789bd002e0d2c0899215164a048467b85cb19d61bbc333829b068e0eb432e864b24b60f3463e82d5018202cc65e85a50eb2234c3f381af02e233625e4cbc916492f6e135824c8be31b7c2e685d106ce52341ce83e9049a09ac6fe81b31c3d0a6e00b8347002e1b7c14d82c532460d942f883eb32522f6c5da990917a52f6e0f48bc983d6338a5dfc48718b517c614d801731f632ba14dc3cd324e005c4de81c50dbe0a6c4549793069617c41ce83651713099c91a45f1822622a432e85cb0b9e484c2f88b8926165134951808f04ea13d46ce8ee108863dfc76184a9166d2e26af786c11c3e37047bf81b5159117c608985f109865c7a2f8c8a926163414951429ba852649c0b4991512ea0ccc19883ad002e26f40e286df31f60d2cbc981212dde52c42bc84f90be20a6c67b81e917bd0a6ebc986e70b96318c5df829b03d22e225dfc5910b4a167421e8d0a85371734655866f0dde1d6446888c911a622443f396e9035e07a414d8bdb177e5f045e445f1a60217c2631cceb198a33645ff8b250dde12442ce858b23d6337a60ec3af19ed2a86044808718b52a3e7328e35053e365253fc6153231182e72d860b1c511856373851d098655d2305c29f1b11181e12d825f1c4d005e3038219008e26f40e286df0b96174400b83490c2a649c136815b046a2a54197923506ca2a3c0a183fd27aa13e453f860b02d25ba4446884924c2233c5508b2519b233142ce881c95434b7420599051d0929fe67b8bdf03d22dfa30ac0170c0e08644de81c50cba172c2e894bb136236c41d495c90b9633ac67b8c7d2dd2212446798e325b9005e30386530b96192c2e89913002e26c4c3f4017868a644c30381c5002e55c430a4017845a0d1437385cd18b6005c243852a910304ac1a446158b9633ac9418cf68c0f181c307c6df0e6e1af439a4607838a120c38989bd0dbe1b8c2e686071d0a1ccc36195711cd6283412f857b1d42514476746078432172c2e886c10d7a26c4a878ceb19ee5ba442488cf31b2120c1a481631835086e12f80fd065107ce91a948c838b64840e2821b0c1e181c10c86df0c061cdc24187330d861bbc33387130b9a30741a483ad25ba234446988910f3e1774214804108e2318c30a82c9110218245508a7f16d607dc0f9927710320ddcad34aa183f607fc0fe894324ee20643e68377024e3742440cd6903f62de230ac6df0b9617342e8823523a2093c1b48a9318d22a8430a8d69110207fc0fe807298d331a42078e630bd63902634ce430bd639ea631cce30ace1b9c44b852c983b011c24189bd0dbe194c32d85cb0ba2058c1a285232b92306c11a91d117fe021c1b283691526044c90a8c1d18c61484b0e80a709e657ca631c6df0cb61b9c32e9445016231f4b0d83b70a8a3a6a60ec6df0dce371404f94452c1a0ff463e81d7076e3a6a60dc0470cba192c16b822d2cb9181e36f8603038a086c39b84830e661b0c3078713137a1734c7d93ef0696058c60d8c1d0122093c29195c50c0e55ba60ec9bd0dbe021c0838103246a0d941b4811326160e74c8b4c1b8696058cc7d8483137a1974325957b012235d408398bd05aa0f32303c1551836103c07e8cf11422181a60dce270baa39825eec4bf08852f5e373852c953b0ef4ba14a958b961744023826d255a08d2549c5cd0b9e) (ReplayFast.packedGroup 6 0x3b142d4878d1d1e56942ca92e4995f044c90a43c387861af476243c3995e16a42e585cd1d860f0c75e8df11d1e56942ca8b710c0a2dda747c5cb0b9a165c2ce8d670c0a3582708d47d2a62569a6f8c3c31d7a3b0c65785a90cb6172c32585cd1be2363c26581a7165e164cad14b2f8b9617345974df1817e147405f95ef1b6601340448dd51d66384432583c30ec21d9c75e8ec3195e3b042e685cf09ea13f436185bd0b6e117c73081b11d72098407b846d068239e4b068ebb0a8a37c41a2814d0326103cae29278878702246ea85211d8632bc38980891baa3aec6b887151d8a39e4abc83431c5e571412e94590b5a02fc3ae8e8f02ae1b0c28e8e611b1e0a7c1e14caf995e3b12a98c5970b363442a52c3a30b2a165c5bd4caf8b523b043738caf0f22529475e95310b3a166c2cb85270af63444aebc4f50b6d529665787911d8202246ea8521294a16b2a98c7910b523b0432d86e70c963af4293857b0e5a16dca9884cb2b4f51f45b48593166954c673c8ebd29ba54c427a86c328fa57245915531858a398427a947d081e2c8aa6ec4f50a3932be2d480891baa192c1d1879314ce3af43b3859716421b0c730840f068239e2533c0bf0eba299c74780891baa197449b8b2115be0ebca6e8b0d195e363aa52c0450b9a173c27e84f5098616f42db845f0bae565402b811303964c2a6acc1133239175e36f86e70b7a16dc0ea85608b5302246ea85a91d7a569c2d685211d76575c0ab85d703f607e476284c31b1e00ec0d2818f1d1e38441a08e792c1a576c00b8ebb1d8a39e4b0694a501123754a268db3009a3b0436f86e70b9a1af436184f50c1e3b0c73085bd0b6e35646b8881105c2072ca98560d8e2a1af476155db9d821dec96c8cd48baf569c2d48ec10b9617346a58d4d1aa21bbc3338ec527362344464889122e6175c93e8605002e0e8c3bd92d8abaf16a4ad38b5f0b962d6433386ef0b9a2d6c762939b11a2232444891730bae49f430280170f1e2d72ad3c5a91d7a02246ea865d017e569c56b960d1d1e53746c78eb307522c141d78b18ab4f16a475e8a67817e02246ea8a671b1e3accad38e10ab63130c28e4a67834a299aad3c19114cf583474745a9811237542d48b5714ce02fc0c981a71c223acc6c74a678b5229645ab85910112375432d864b1aa2169468195a7099516a62c8865b0c9616a453380b309963424abacb5f0b3e2caa684c5a10b463422533c0891baa16a46c795750b46299cad3cdc503263842abac5a916be167c595891b011237540228d8f0ba2173caba80c1025200daabacd8f0112375448d8dc51c2257bc6d981b5157a2b5c2e58b5916be1bbc6c780891baa246c6e28b19077a5d0c7478aef2df60f322d4c5911d8202246ea864b0e9602fc3b087670b823aecac3816309063ae4ad38d8f1d6657bc28e81071c2236cc25191b5032603d4b1489170682093c73c8b190b520554207887f1cc252e4aba55a78b823aec241864b0b221d9c76080891baa011432d80b3034e132c48d96a302520f1c1a0930b1632061473c81d1080a3a9aacbcd311692168c69a544d80aa51325b3c5cd0b9e2d9aab7cc07016a33faa6ec2a3054238bc5088e6081130224aeb95b0a963159c29548a18ba2173c021984c8aab099c17b923481130224090834b2976398473c840f0aaa384408780891cf25294a6e4555914203d42aa48a1811239e4450840f2b4d22860448e7911425296131825f296122860448e7902a6565c10094a51d4e06c4aed87b511420224090834a914302240908e7902a600f42e585d106920dcca6e881902160024007810d24ee22846f8956f1b1e3b0c05b82991361576e04495db1cf1565e0448e790242565c71794bb1cc2097c3f695db902e054c1b955978fda205cac8c15304b60dcaa52c1bd0aab3b0499f8db281130484373852d2b2e398407e95db02a2564404495cf1b1e1554a52560d8eba3b12aedd5912baf067c0d18d8f2b9e3af2ad3ce612b2f1b0c76255919c220224725c7c9299d15562e585d105320a7ca408e2e81131f4c0448355069e37c475381bb105508f613b872f3209022672595911d8205441a88ea70ff600f42e585d10112565caeb8ec32ade560c11e820b1c5e011c1378235067e5cb474785551b6603dc07995a68aab015c2e685cf112638441c58b0b0bd63ae4276855508c908f6a73823d047236cc2f582dd03aa03b42768eb8abaf09dc1c09904ab4f363ca298e60ab2f094c12b94b19cc252c4761408982ba015c044959704a2094c7178a951cc1565e078808900a2172c2e687a52ade3b0c1c0961eab231f4c6f8882b1d8256440dc8db2ab2306cc99f8e10ab07014412b87a4aaf301440278e4b06aa37c2abac6bf1d8555be2338d7108da2a4c75c54bbb2260d22a58c6bf1d89518616495eea8bf03d407e8daca8a309acc8252a9836606d46d24cb199620164329865d07de4aa465853af824e014c23693aea89b01142e885cf014e045401b53d5af025d0456453598fd20802980cde91bfa17ac6f952ad9cea0684aed8dc51ba13ace6e280752d053a866ee8d9b29aa37e2712c4cd0be936c6236846b1dad35e62e585cf2b0535ce33386ef2d0e4e6a6b8c47108e63aea67bceb90baa38c2658cc212df5306e325865d2bae024419b8c1b05a532be6e283a899573bc476285d51c79))))) (q (q (q (ReplayFast.packedGroup 6 0x8e421e82f504ce474c048815b06cd10f67358dad1cc908e6044804908fa172c2e78443040e10f406d826902ae56942e683851b6e00ec2ed91f91b5224bc11c89908bb756942e585cf011211f42218269040e012406d83851b6e00ec21e81571b6239342ed87a90f6a24ba06dc2070dce14a402b802500ee26f4ad1834301b524be103826902ae172c2e7808908fa110c25195a5009217341c28db7125e02e494d80932b2a050490a443d8dce14a412785c52b6a0d0cc938057021210f2497c03b017259cc0088dc11b5658046da45db840e09a40ab85cb0b9e022423e844309461b9c29495a50092015408183851b6e03e42ed824f08790e1636f892e841f081c13481570b96173c044847d0886128c37385292b4a012436f85cd01fa12041078055020647e46d883851c9a176c6db892f87061cda2edd44d00761ea43cd87b50172024c0078011012e32bc70294d71bc90e1610385cd0112083c8fc8db10dce11f4294944d090203f413481570b96173c22184a32b4a01241c28db70bb6014c493892f126a181476745db8076172c4c787a905320a7c3da91d12c8e380a107c6e7011211f42948207090203f413481570b96173c22184a32b4a01241078da9070a36dc11c85da9b6f36746ca8dad8b82570a1c2c6df0e6e0e149bf4da98b96173c23e84430b9a014c0268ec31b69176e01d85cb0f52263c3da8299053e59cc8e88da88903098412c825f1c760d0c7424239811217346d884730bea137c774420f81fa0c5c103826902ae172c2e7808908fa110c25195a52b6a56ec107803b0472395c6d584732ef508e6ad285cb0b9e022423e844304d2081c107803b2b760c5cada80fd02ae128c2408dc11b7211ccac185c1131e1e6c95d8a9b06321ebc05c80110471120601d85cd2ce60b843da87b10f521eec6d88e2501ad083e32e8653062e0c3c6ca8d7b1b0a17041708af0840f09a40ab80892b4a1b7c329865d0d82572c106820f061e081c6c28d7b1b2a361c17085c111f60ffca9884811b02175e1b4836503920612103d5bb011211f436085cb0b9e110c25185cd0076081c7328e411b5a1704b3989230f6a120472d82551d76398c73484df0be9083e10686e70a521b7c2e6805523f212041b483652c36156c272968d07ee175a106c0591b6d081e0ab85cb0b9e022423e8443094608347288dab0b8259cc4918a9b09021fac721840f040d083632e8653011211f4360830f0c06172c2e784430946094c6fa967305c21ed43d88af315ca22cc3fe87bb04726224b55820b041a083c0de839b302e176a6fac0891b72170449184811b5e103cc634269aa6609a26dbd4510902183a134c6e7011211f429485cb0b9e110c25195a51b2603e46db8a9b2b4e00ec76b82691b62518c7278df52b0536de05c9673012e36dca268e149beb364c32e864b0b9a39f41a0834305b23a5471982a315b909a6ad28d932b4e3b5c76480f90076172c2e7808908fa110c25186e70a52012402c8df51b6e040ca268e15012e02e43da8269087937d607c803b0b9a1744b3987b50f621eec134824d05ba62240de81b91d560d6c6fa4269849e09a473e94b8ab4f02242e685f509be3b529bfc6530cba17342e88269049a47041a7810926fd56965ee80889c17382c70b818d1bb1382e0c981a31b912a8e551819303223a5a657c057195d2a8e70b81a91c15120655184808437103c10d55338d7a3b6206dc0f50b9a022423e9595253636c4ad3959917ba54cc06d8d9d1b2636546bf8d911b061704299825d00c9036e0448bdd2a6603d42e585cf08fa110c25180490ca6174404a96730f6a1ec43d487bb049e171491a805905ba00dc04880d30212036c0dc8607069e37aaad1c5cd011211f4aca929b1b6256642e585cf0886128c373852917ba01242e883432a66568c02a8103289a00dc8e98093049e09ccad295cb81fa03e46c355a5ab4e56943d28a9b017257166c985c11b2936c66d88ec908e63b3aad3c157029637d2ad2d2770f4a1fbc54d8203017235fc0d98d80ab4754ccacc8dc11b6e36e46d48d7b1b4a36d423981570b82097407c95798a660192726c05300a2393273ec15702aa39f273dce91081639eaa99c03f0076360a91ac24f246a1712a98c1b52ec65aaaa2cc6df0b9a1744126830506cd50f676b95cb1d9d4f466fe846d1be547e627085f49d8b0524a1e4ec389ea17d2760c14930e53af635e8d9e9d7711acb594eb9876e1d62753c6e70b96173cc8684429d1f199c37791f89cf3165cacb4e618dde5562717c6892a91347e68f8d1d0b3a349a68fc5a30b2e347a6f8c71507452f762e585cf08fa2f726eac3df002d36ce02b81191141363e3ae85ac9ae311e45494ce78dbe1b9c02b805b0ac1299e02a93d09013103ca9945a985c620221e1c1632c59022676283c301123af43c783c31d823b143bd8d710b521b7c45594a4811302241e1878f1d89022653385ad0986363c01d80891baa148475d859107863b04762877b1d4e35c42e586c30d7a39847618261080e11cc5018cf319ce36cc6b94a679d8a35c41e1878b14cd35c676286bd1d8a0f0c0448dd51d8637c475d8d710e2a39e4abc83431c5e571412e8db39d821dec75386c31cc203f420381572b36204414c829f05c6363caf78db29be3120c0448dd502c61c4c1e18ec10b0614842d98ebd0786) (q (ReplayFast.packedGroup 6 0x360c04486c11b3a17541078d910bd6172c2e6813f1b1a06dc5ea81d51b3504fe1a8834a81c336046be818d0aaa36143608d9d0cba362c1d4813f01c236341a894bb068d03862e6838b036e2c2c55a85eb01c211fc6c8413f8aaa36143608d9d00aa17341c28d8d071606dc47e8b0b156a48542f5813f16ce3642034c0bd01ea01a43618dc28477226cc93420f89c211fa034c0692b9e022421480551b8a2f5a035c089085233dc2f589ca80d30154021809f242a02f42aa86c10ba2172ca29805f01e201a4035927b01d60b741d583e508fe04f408580890b9a37946f38de91be64c04105841504762c2c10787fa88ff17342e7969087cb2ab405e406b8ba202f42e594530d82027c02a8043242a042c03484cd09ca1384035438583a60bec073420f811201042e585cd041617543cb81771aa901ae05e855500be03c404480410cba172c2e68e551c72386c6fc8ecd1dd2082c03584150baa17acb088bd51aaa21340e98797242605dc653406b836206dc07382fb1d5d01a603481b1036620ec2728e1a80d302f404f8055008648542aa80f100d603ac26684e509c239540858069025e02f43eb88511d9a0224b0886c11dd107b620a845280d7174405e85cb28a6027c02a8043242a155403582dd041e1f640f688011c0a59c4701420f821601a409741ed817a0bec16e809f018a15542e885cb28a601ac3ec88351002083c0f68e2d2ce23922107ce452ce238aa0f6c40107160f9206dc7ff025d02f607e945f2b96027c05e93bf1cc902f6ae5945f00aa1644021809f242a022421486e7025214b205dc1a30326373c6e28e068113022406d80bb17ba572a05dc0890176148c28f95a52ae607b40a880db041e0e141348935017909a6127826104c609741348e5a841f56940f680890176147c2918ea70946083c4978d9b2b0e3642107c0890176148c28f95a52ae6083c3e98ea703da128c2e6862908fe04343dc81b90f9a04dc3db85312ce64a6c6c8447f811202ec23f89911d9a2a4c6fc4991ab0e37ccb0e8e12870b022405d85230a3e5694ab9820f1d4e07b40a8803d0946014c22287a508da264449780bd0f6a1f2c3dc83850d7a387c774961d27a10e167768dff2c3a388205ec0890176147c2918ea7094607b44c8892f2ae6036c2e585d12ce602f414c83850d7a26c4c8c49919b3e1af46ce420f811202ec0f687c9299e147c2918ea70946083c3dc8bdd017636046bf961d1b35083e54d87c9041d07b604480bb0a4607b4ac38ddc83db022405d85231bae022405d852303da377c04480bb0a461af46f041ed811202ec2918bdd1afa00ec28f957300a6036c6e780fd1d4e128c23f80490ca619742e6826108da35e46e8816526fe26446e681030bd60c3c6d1967305c21ed43d88c590f521eec0f698889af3036c04480bb0a46373c1308bdd1afa00ec28f957301fa3a9c251815529721ed4b39820d1bba368c99f8dc89323036c04480bb0a46373c5ee8d7d0a3e55cc23f80490cba192c2e68165238237342f589911b4601546ba956b04de372c14f8adc9323022405d852308fe059402491c11b9a17ac6be851f2ae6036c6e78ea70946194c32e85cd019e59cc170830f0f6a26b43fe8091047609bc1058dca926b1ed43e581268c5302ec04485cd126a47e43148e12926b36d4ac38dbc8c5317348fc933f1d990e1670f8dc1267e3ba206dc0890176148cad286c1009217341c2805523f21554c4294bb0b8a036c99f88931dd23b342368ea081b7022405d85230d820e142aa9885297617142e691f91c9a18a436181512b4a1b047788d9f1c423b4407c80da870b18a4ad280890176147c2918ea70946263cac38935070a35ec6d3892f81f2533ca15820c870b022405d851f0a463a9cad2838508fe1b046d4862902a20424251804901ea24bc02b815f26160244085824f02460e343e687b72ce636742368d90931f1b0c77649358c52022405d847f2b4a1b0408480492b0e58744978d7b1b8236d46d2846d29aa098c12b8daf2c7236aa497c629011202ec28f85231d4e56941c284a3125e24d4b3987b50f961ee43618dfe926b1f3c6bf492f81ea054401e80890176147c2918ea72b4a1b041c284a30b9a17440dc81bd1afe4f446fe8def2ce60bd454d95831bd118a604480bb0a461b0c6f040db88da036a2edc10f036a553a21ec46d24ed0e1604480bb0a3e148cab98385310e10f46ec81a91ba510f604480bb0a3e068c0d08e96870b022405d851f0a46382a05dc0891af202ea14dc5cb0ba256d4a2985c484d319742e5864b0ba20a6c71342398f4a2a6c106420fa9a202e2106c18f2c8d081e72683552b31036e0c6810f071902ee37395a50a52036c10395c5034e069474b83410176036c10381f503f207ec37385290076069c0c78ed31dc239fc70b84730e2a098ca268db9009a4782103c0db0dce14a4103803b01f2069c0c781a51da6385c74b8157289a0d046dc8e7f009a02ec77084730e2a098c95740bb81b6069c373808908fa14a40c78e17289a36e404a81a51d2e0d0473f80f90b96173c22184a30d8208341a28e652ada39443038e3505c20a7c31480ba840f036c37385292b4a36540d48d8b06823af46c48d930dbe367439b8df081b709a4373808908fa14a42e585cf0886569402486df0b9a1744103820f01b613fc1c28db701f2) (ReplayFast.packedGroup 6 0x489c997920b24fa079441a8e3f1316497c4c048359c7e25fa0f2c307145a482c93e922703ca28dca5b860313a507964c883072dc205a43348a2d0de61bb4c2a920b24fa164c9ce932f03ca20d45178959076e5b6c92f8964945f0f3ca134959860e49f4489d25f161520d6489895883cb2644b7081690a0601fc02280490106079441a4a2d92660e8c0fd8a009323264439d8a6a93231cec4c849d38de6011402486eb277a233c464888f24c21c5c96f85670a56140c285933b147d26464fa81fb124911d6183882f008e465423a8603109a26445458605296e2a624c8c307109a011c8ca899114d6199c71f84f5130a28c44f6868f077a58524c8c30708ea213437586f3008e465427a89911c7e28b417e898713ea274c51a4a2d8cce0c1c71f89e7145e260c4e9c3bd0d1e55224c8c3070c0626443338605258e52dc51b4991860e28d453192c6909b13d44178aa7008e465454386670746213451c4475860e20bc02391951c7e13d423a83a3150e2a9c51c8667109b4b1c530447589ea20bc023919508ea0bf44268a310f5a16449128a54909b011c8ca882f09ea11d417e86eb0de6264438b85671099264637584f5117a22ec3ce91730ea216544c4d73f145d2136023919505fa1bac02280490a5e16443a888cf1192223c8b992df2e7e17c69788a2c88eb1bcc022804914f22a2c51d86ed2e7e2374447871725be159c9788a4e860f0c1c5148aa90e762a4437685f100fe01f4040808308ea28ac27a8a3d14d212444178aaf0f5a164453e8941279e2324930858b30f205a40b689d32df625b23d6c07f008a012404187ac905f01fc0228049010616ac3d6c52f29fa14b223ac3070e762a4453487ad155e29f42c9848d0be228a4554807f00860204041847510ee2194417850b14a2160c2b591f1088a45c44a08631153e02d47b3482f8e8a005c03f80450092020c295919f0b0511d6183858b02d250a423a89d28f5b0c1c39d8a9114d212345148aa90dda0114024859931f65fc41b683ad0f5a4d1446788c914a2223c930850b0b0e14ac36897648e77011c0248a6687f70a848544307905e0c1c4c883fb2c1626221fdc07f008a0124041884c860f264403f8045008e012404183fb060e1cec28585830a5e16445498a4b14722984c3e922b11a64e6c54391950b592a4e1fd83070dd60114024807f1322020c39d850b0b0614bc2c88047152628c45168a2f0ad61bdc9988a15232a28d4c7d939b06da54ea549c3fb060e1cec281850b008a012403f89910106160c2978a838b222992533c6730bcd299637597f131f60eb41b68755119e23244479261262e295451f856b0dee1c6a39dc3fb132201fc0228049010614ac2c1979f1c7e1cec2104a639c7e0bf24b5c9e12a4a279a1fdc82f1312264403f80450092020cbcf83fb0b0614ac37088aa860f2644417807f008a0124041896b14f228ec553979f07f6160c527852f0b222994c3e887710ca47c42288a99060e4a424c8c99107f64b624e5c5052a552646417898992a2257c41781fb11d1244e022804900fe020c2c1852f0e96011c2d6919503d624cc48c892512261bac333952509ea243a417c65713da195c417484d8dc21c2441ac5830a5520be0f5890290034a0432293e68fff1b84296473b87e20a3c00e801b0306484a35ac78f223d195e0f881e9123d1386531858888eb05c44a0445f9e1a063c7fb430787ee5ceca5b917104960c1c35f98fc88430f34bf8430787ee01f400d8021296e092cb6c86bf2f3e5c1a17ec6670cde261a0d5c6eb2a8101863c8876080bf016402a86630cae0c52005c00b0cee014481a8061001619cc8e8903300be3c6c82d84770d761ad4c2b903f20ca416414f85d51311018633c800a80bf002c33c804d2bde3e4a02ec10309c21402006c47530ad002e0268f9302060bf2004c05d001a002c004800700be06ac030953885fb416c028903505fa37ec0268f9309c203ac017802d015202ac2fd977108bd0bf60268f9300a240d482d8dfb1bf20c0418382fd0cca1084a5b873a8ff705f4b7d47b78386578a314c555187e0f4c616455587c20f6c61143e58366052cad443ab8a321ba21c2d27d0d222c2c92f8ae484770adc9c9413f827e02220f7c0892b9e04fe2148bd6826f137c23f40e1808617442e78a66817b0224214959e80db20bc044406980da03c404480f901ea02f40348d7b0d8215546ce8d85041e364420a85eb01c235fc1c28d81022206cc09f81ef08ae532c09b41ef841e364404484290cb614cc6cd8d9309ca120c29095f2827f01a407c80e11afe01b407a8d7b017a15546c286c11b3a083c6c885eb070a36040d9813f0112105402a80f11afa07bc2998d93090608ea1c2d33f1b3507beb2b88c481c303e403480bd0d82367407a8d7b0aaa36141078d910bd604fc02a889301c104fe04485cb0b9a011c09f8a8281c301a407c80bd01ea35ec2aa8d850d8236741078d910bd619742e68d8101c2362c1d48b0b0716363417d968d1b3504fe2ea8d8281c303840228caf00d203e405e80f51af615546c286c11b3a083c6c885eb0112172c2e699131b06175409f81d317aa07bc672413f9b021b7c329865d0b9617346c69213036e2c2c5ea81d501be1e246ea8c6081c303e40348d81017a03d46bd80f101c2644c03480f9017a03d46bd85551b0a))) (q (ReplayFast.packedGroup 6 0xa6434880390086006c00f804732325fc41e3829713760f7c3b6948b117612245148665140263ec34a836d26aa27ea215c99b054a25f43b9827d0d2210acbf883c7120626ec1ef876d100628a4b99882f13ad10ae15282fd14110a963b9897d054a1bccbf883ad085645d2152c97d0ee60f6413e82fd130e5fb446f88db100a463c4c5867b054a2a1cbf883c7075a24cc4e68935adce4e02152c2fd12fa0f643b986910632261cbf688df100e262c9448299007222a40228043008e01244788791075a42ac80590ef1e8a39b48ba82a501e602540a9819f22fe129449a80b8930f0bf44c3898b94522a9a4c3c6f9145219d433d874512fa0f643b9827d05321a4401c801b003e2a1c54b866b0b9a1a54bf883c7075a273414b901929151dce3b997f091e319d44c3477385fa23c453c8a0905fa1dca47ec19f1e9517ee47e81fb1389136634a861b25a24b6cb6682b50bf6136425a96a491e30f2c4bb88f103f626124c3c7910ec525f601c807f00fa02040419585132e07ec4d148f787be286246bc28924b10bf64cf873b05fa1d2c21042fd808a011c1a683ad05fa1cfc01c88d713ea25dc4cb827d0d22349424689e691af0114023834d075a0bf401c898712e2269c47b897d0dde235c96e88d110ae169405a86ef0cda5f1431e84ae930f63ec1b68045008e0d341d682fd1316261c4929175016a1b1cba1498b87b21a44c7d836d008a011c1a683ad0e920bf433686ef1d1e490cb6283190df6262cab38980933f0114023899f078a0d324cfc049275a0bf433680391336267c4ca89c913761a441ec86ef2d8a1bcc51489cc933f01249d682fd0cda00e44cf89f525c2265a4cfc049275a0bf43368039257a28644d388f726ea05c44d0499b875a5fc24bec039008a012437986fb135e57d44cf48d787b6252c49d899f268a2682426c6fb2a91179e34a96cc85fb285401c80470092274c2f382fd13ae266c50e897d07b21bbc33397f1075a0f14a3389be85fb011c02489d30bce0bf4bf88039075a0f1446b86390c66199c4fa89a7139224941ec876d14d623242d18a292fa61bac42648d789ea00e44e088d70506285a17ec4f505fa25fc4c192c7130928661418d6a942b1cec3378039008a011c1a683ad31f60db450a89d71336287418c83d92485285601c84f5142a285e91488f6942b1a44b0a8a291099235e6b68039132e266c95e84f511ae1a3c4ce49c3876e235a4e0c9c513824b1c4e1484d909a28924e9c6770cf225f24c4d1ab22e60f84a394973808e012433e85e680c319d4030492d851e0fa4a714885b16a4cea01cca29007120d618b92048be3013c76044758e02186c39843078dde4ce204cc48d0b324d9a01cc4750072020404189910ba602643188603143628b437683070de601fc02280490f5a28642c885f113a614acb9f858324be28522f8c6f30a06142c9c48a1711764b7a04cc4750072286c4c88a2d0dda0c1c3798045009252dc510860524fa2374447871725be159c9788a16807328b44c880390132180c30294b714bd10ae1b698fa84ff013c9a141e5ae7e48049de4099813200e41838a2d0de626440f28989013200e41838a2d0de626440f2927d0ede0f3c1838a5f12ca270c1ea89e683cb1bb446e888f25be28fc28589d2813300e452a40678b2214ba01cc9910cd228b437683070de6171c23a873f00360084246803900ce159c04c84a114621a3cb9f922711be237453c869b0cea227c447874504f61c5c33286050b9a29c204cc07f01062644516803900ce160c2b386ed060e1bcc04c8717117645cc0f2925f14e1079693e83068133180c30293fb14e1019e3768307008a01242978591091a1bcc29585030a1629049b393890b0e1a2445d922b14e22384ba74039891a26443348a2d0b8e0c1c39f82dd0072164c49681e50ace15ac2b785710be21a3cb9f88df11b6215c42e889f243e4694b4a84d109aa026499d858b031e03e421580532d5614243df87bd0f321ea454d827f00cd17c602280490be1079600d8475004224b42508307132228b40f28593008600744ac8a3b106a1eb44878885031202d44e08171076a3c8c3ae8f2c910b19d402380490102020c442926718b632ac3ae918892b3170c8cd973e910b164c18383cf110a170a496c92d079e0fa44ac492d8b26264451686ed0ba60204041892d12e618c451783070de65bc2517c307145a1bcc03f80450092020c45d93890a0614ac92f858292e725641838a2f267648ac470927d296e25ca517c307145a1bcc4c88503296e28bc4e9927d12e5274e46e888f13a525ce4b98306945f28b44c883070c0a25ce58583d513f525664ac8307132228b4379876f11ba236c447921f231e4cec28186d913a6180c30294b712e5274e3768045009252c438b4973961627ec14083af072524b64968593091a236c90f976d0b1524b64ac8593060e28b4379927d0ed618fc496828f091a007400d918924260eb40b4858b10f220140c19205062e5ccc4814965851e50a492f824b0e1e5b4c91b492d8b260c1c2468991145a1bb4379942902d2162c43b888f2de207ec4964959860e28b4379801d003638fc4ac922b11c249f43b7898b079e25944b9828f28524d4c0c149659c7e0c1c1ea897692b338fc4788593091a162c0b4816d02e2251cb7d897283cb0c1c4c88a2d0dda) (q (ReplayFast.packedGroup 6 0x6c6574a5f803635d2449c01b1125296e00d8cb094ab006c6104a51803629da527c01b274d178600d85e09497006c9ed4a4580365e42520c01b2f2510e600d84389137006c44d48238036208a51fc01b1efd28f600d94fa9477006c9cb4a3980364e5251bc01b261928d600d930e9463006c9854a2f803648621c1c01b0705127600d849c945b006c90e4a2b8036494a514c01b2429289600d91c09443006c8e24037803600da048c01b012128763a481849437053cabc4a19803619e4a7d4a178d22273250ac2a1260d283e7ab829f2165282637792ee94031d1cbfe469d8d4a1a7412649fb8036120c94649f5837a4c724f6c14d025d279e38498f493c305c48d947f1807e1fc21f2c11107c9276e0298eba93af1cf469240d187ba03424e9c03f256117b637685ec939b1becaad49c98e8262da161c6790585176e0c685da938b1d249d2455587c615524e0c66f1d7126fe2cb8d0890531a44414425184a2525a1b2c6a506c907b623481ec93770ef497d496587d22592004c2a3001126de128967085fb1e3417e49af81ea5aaa4d5c5cf3085269e07998889307142c4c1400b809e002a4d1d6a9252926863a093d2933f1bec9bb47858e821e124cec40f2ed5000e0a7800293371214a74499780825882404c25f1011265616096b0932745340de8fe893231014883498d87724cb24b1c3f70d4a4faa1b2c3f9051a091c4b1831482370dac1b2811b2de5262e0b58d0e930f06d47c8498582e64fdc940498380b6015c2bd87030ac126060ab81550e3513c699e932922d913ae27884eb0cc925fe16f8253298125de0ab81930b82080a4b9c15d2bf6528a4b1d73b0e1607541b5495f8d1e124426849518c3e47a24a5d30301da03a428080a90d365a7a4a3c01b2c85250638893e4847300ec11c4933836604c22edc0f50bb51f063e0885101aa004c2294433882a11a42194925807603cc3cd491f83d2049a48cc7830b75243e276883a9207147406382c7014522a6388855b0ac2050c2de482f88a247c2416c0e50d4e0fbc9b1420d81f208323f3c3f731991eb617182e121991dce7d98fab05be3f3239dc73b1ade16845bf473b8b3e16945b546578e0655922fdd017033e3d5a019c02f00660622210c40f22190bd608194a8854b11bc21740838d0a0a2c06082d481030684416407f807e50ca00ec18f003901f6480927880cf053c0984049904e4a2c91588d50b1a011e31b8756808b49848d591ac8087006c084882311361cca01cc6732a3500861b382f506d1007e00d80572591007601d80f92c49006ec7d82a50036283c02289bb0ee6264437786670e16007c36988a90039007ebf883ad0ee626443778667003e1d64467888f14520db400d8a01054a283c3b989910dde27b49aa871b13f615ac8de850b13c1007e51487ac803b5fc41d6801b008a26ec01c899705061dcc4c898e90725006e00e8773008a00e400d89950766019c51498fb135e0db4375873b134e4b7492188cf1192223c8d593551356007c41783930da61c64301802125ae251a00fc773008a00e400d8995076663ec1b68a29135e007439d89a724860c5c02180470cf2195c13d82d4803b00e400d80470092007453389a6803b1dcc00d8039008a265451489af31f60db403383d3129615644ce83b30cce4b74467888f26aa26ac8de8503134254ac4d1401b803601142fd401b8842007c0338a2900924eb41e882830cae24944b189250d2e011403f807d003a006c040808307f25ec40c48a5b0b064acc52281710ad6422a32bd8fb06da1dcc37580670cf20ecc34b807d0086011c024808325ba490c46788c9062e223c8d582d526aa0e4c33186d90da61c6430186570ab25ec401095f3150628da210ca29126607ec1d1401f808a007c2104067854a1f9a022c7730e7a0a9401c807f00fa0114023808101060d341d683c500ce26dc4c989410cde09f4534859d120628ac4b992a70b8e1bbc3ac88d10f0a13d451e4903808a011c1a682a500ce25043b98a690b3a0f144c98a0f007226dc1d688e9af1a20144689418912b23443ab4067912a019c32bc95f0cae23a2033c70b14520114023834d078a1dccaa1893b00ce0e8c48f89851462295452086eb0cde62b2033c07f14521c2c0418045008e0d3449d85832a860eb43b9803900fa020403389030cde22bc46881fb2b0a2464487827d23f5240e0228047069a0f143b9898d12fe260c4c0850514c91eb62c887ac912b240c34b89ed112a07ac4a848958e161dcc5148a010dd60114023834d078a25dc33795432f6222524a3c03912960c644a3495f83f607a44af497d9f6e43ac17390be80cf0114024806692d714142c648a98072265c34b83cf07ba1e244a889ed0b6616d444ac96b13b517f638583ed06c9008638386970042020c2fe97b10ab211723b9c01f112919ee96d861b0e0a1e3cab492d8803f19d400f87730ec5191e8708f45054642aa00fc647003e1e2c33d401f915200e400f801b078e0f2c14b86470e8a01f404080830e1628a462d86750d2e15dc4be94f69153191c01c83cb11520bf24bed1cd0cc925c61f992d8905f00e4141828112e1191e1528a7d1a5e283a215c7410c8d0bf633a86970d890a9617e82a51412266c21587738f225fc433dc75d0f5910ae3b9867b054a27d433586750e8a10ac18b897d04fa) (ReplayFast.packedGroup 6 0x1e3c2f04dc98b9a53ca549c7011525270e14089c29b87165c2c9967285db2014403892b055a524c1764dc18cde3f3a6dec115287536de3c696c894bf015452f4db1805604f40734daf807a57026d6c9412ddd36ae083847d2c9121b60ab886c9b530bdcb5c4da782325bca4eac3bf271223244ea4da5b16a2a326d1c6f3274136360a581570a6d35e67cb81b9204535de0d981b91f4135d632587609ae74f545d04d6d832635ae0c6901c9abf076c0ef80e50b6d35566a2909e820304040484d459a8a2afcc198b9a9a8b35147ee8b069a8b05ac0b98b569a5f015c02c83629a5b016413580909a5706348104d258fca236c93e480982aa20221fdc50523dd0a8e85883fb053a0a8c7a143fb87f63cca687cf53033e4052684c2a319ef175456d487b8e0621ea215c3b508553396020803f00763cba660c171304130162288c0499631234b614a6b82e229aa657d6292c560622653d02f03723e8a215c2810ce210aa635c67112550c0e18193030cc91f968c7921f02e22a5c2c486450fc9319e1e3968a8e9b18dc365874d0b0d3196ad691d1139d31861f0817326dd2fe68e893ee95b72b6c5fc4c4f85060f7c1cb4c0f878e5fa256dcc0f03f62b6a624c78d264930b6374852708520222615c5cf08ca3aa2612c17d0749212637688492a0d3086350828f07d2092ca1489652e12029c18a4bdd877a0a04a424bd984e209dc1a54bd78cda54a499e4bd5879e490234fc24b0d3d2d9ec28852895ef137c2db4aaf812e066c0bc4aad81f2063c1f2497f880e25fcb0b42bb820e0aec554c0a32cdd2a9e01d80fb24ed2a7e2e081572ca12a660c7986a952f165cb654a8b822206fc0bd4a6f94764962535d3850729281e7238a3a93ab1d5c3aa86330d8e49c206dc3950ede1dc491594148023094ca6087bf01a6003c00880da92bf06ec09a485f81e65d8c4d3469f8d3e51a422c80e507ea0c54148828d006e04f4bae482787be50d23a8c48d0b36161a378c26d068d0e6e1ca885f08a2257a1cac39511c2234c2ca940c80bb11dc02e43958de20e6c1ca88e10ea11bc6378839511c249046338cef24ba1dbc695919d311a07c45ec47518ede1dc437d8a968de323849f8439b872a2384a12839b248235dc54f87710d221a3c503439b91c2509446985950ea10e561ca97e911c21dc4348876f0df649741ca8061284a490454c839b03f633b21cdc8e1104e0eb4a3987710d2249741ca8061284a07ec6608c3b12ca31e21caca8b073629ac3ae875f072a1c0434a8a92872b1bc45458a6b0eba0eb42c8955d11c249045858a6f07291bc65458a6b0ebe1d741cd88e1248249743b787710de21bec34381fb15262d044988b4f13aa1b0432b4a938c364b4430087330e62120c0b2804294d70e6c4788a8a89c305c49c0439591c2209c1ca86d909c127ce36c839487372a7c47089f314d64fc41cd4a6b952650942e687710d2229ac9e48c4c9527509492093f118c927ce5458a9f11c2509492082dd07362a4c6a18b0b13e64f241f4875d1d692a4e4709425153e0b741cd85cd24ba2a4c0fd8ccd279231e21cdc8e1284a4904413925d0ede1dc4369863f073605c454cca9316e91d463b786fb0ea12a2e470941d11c2509454c859111a61d46920925d0ede1dc436386330d221d445454a998b2223844698a99153e1dbc3b886c70c661d4454b4a9f91c2507254cc8e1283a23843b8859111c2234c3198a9928161dba54cc8e124823514470924125e61a3c695988d17b207ac5bb4a978d22186c627928725a63122549cb4316a2497c57b4a8b940e35da537cb0b02e22c7a535c691184a309c9438c2a940f351c635925f1a5927ce585971b18c91386b7584e093bf0f444ef49eb82b262923ded76f0f7926360b8859d131927962c884e893bf0ecc6af49d589f21a6436284fb29d60e0c95b461f84ca5da226cc6750e8a1e4447884d900c1156e1d991b12eb10916122861f2fb5136626c94f489e71d14960445b94561ba20a0d3fb247e09ac124845b0e1e1a7c300855b307e05040af849d14be13ca4dcc671100a215c05a918a92571d04c384901887604a401b48e79456109a2eed0c7226d06be49589eb13fe06bc4ef8a970bba281c3a28703008202249f245dd93ca27ac2ee89d514d6215442b926111a24cdc365933a8bbb00fc0208d732a2627ca0d7c9eb11ce06bc2c88061140e168c48041af93e600fc0208a8b13aa19a45378a0711e21e441d68a930bba557448089e5035e26e2549c9d515322232545ca8b14de01845034a8b807e01042d58d73140d239e47389eb1516281c5498a0d0f16178254cd261267a2792549ca93152f27942cb89009527018434485ab13ca2754548c48d26cd2a2e4f289eb2a26275453591ed267929ae3368a6a950f1a249084a85877e16743ab4a838dfe1cd253ec0a1030129e61d983d52412236c8c7879d0eaa1b348cc49f9950a199c4fc8a0894ef48c48ff931a94e31a24a8e4a6f807e01046b94a6b8076010424685990961262e1dc898a8fcb1b641cc41af8d9a1b2c01d803d02e206bcac787e494d316743ab8a65a3d661f233fc67f05120f14a328233232e574a4fcd2cb14c924ae4fc8a6f03f624aa532c03f00821bbc2ee41c1838205344f6943f23c5216e37e84510d161244282885b09a1298e70889bf1aa1006e00d937e94c3)))) (q (q (ReplayFast.packedGroup 6 0xe362f8838d208d1fd6701917f1ff9088e3fa8222a07f096c12a90a29df303f477c4f17834a068478b4f739ee640fa5fec3b507725cdc5fe51cda23e09328e2c1a9202d470607a80f91e0546f682090018f9e402a65dd001197546ce0cf8f44a35b02fcb2c518ba316407c0c98ffca34b5cdc56683bd161d46760c681a12111466e34282bd0cc945de8bb91009e27101486b4bc9a5522f2205dc0bb1cc93c1e77281931c41236646c8f130326069c78351998c8e2ac28c5c18d0346427251cca39288906560ca81971ead12e636f84c9097145fe0cf8f2ca2ef43042f590f2a1d31a1414382d4802303dc00845a5a1d21694874859b178d3cbe79793090816435a84dd139032242727b6cf6d1e56069c84d4f6d831e064c7b6516da2da42440dd9030a2db06dc9b850bd80f601dc2c150a78ec21924bdd501194c63c4a7dbcabf157a164c55c4fb586821cca7cfc25f24f13e563258761217e3b927c6cf9f036a06cc7c64f8b858a5c7a6bccd791f4a06e48184f85b1c244026bcc1b503663e525ddcd79036a06cc7c24bb79f6e3ed45dd8595176d35de2079010930f3e2c83c47ada14e35dc4c347738f5a1dcc85e90e6a21b484c1e65109a016063483c50bf94c642fa875d099036641827fbc1a30352064c7fb50c7a49e0612801c59517ad3f9e2ca8abc9e7b06a48634f099e7a3c240d290029d773aec7f34011829a004279ec19f03423cf2064c0a101913fce10a947e9e473fcc7918f51031e42127f9c19103523fca874cbbb0b3a2eda869d24f07992fce1d883bf07762fca7cbc14b1f2d403686981a703463c227bdd00d1ef5434e7a0819f200d4336325865b099510de516843711cd231e8e18c25118d431e0d28f40a1870e741e650bf9c2255d45ab50bd85ce42f2531c9bf14c616942ce8d02823f1b9c08f50b18802101488150ada72200da79dcf3d08163cea03ec90500f942a60af90a89cbb013c72e50a9ae764b52853cd772059422e20391088d3b084434e4f1391b23fe40c78f12a0cb471cba24b9397260ec41df8b9e97272e4c1dc8bb2a0b7416c0fd9310a0b72e4c0f58c729afb023ca634ceb99d635f40c68d809e47069c0c98f229fe706947934f679e32067c7f941f783ee3d9a7a3c40f1e8d1eb63d687729ecf07a40fd8f66a0b307a40fd896085b3192c32e82d8a07359641ce981e858f0adc1638664a06f192c32e82d6a06b04540c44f55a06a3d540d48f6ca06b06940d391368c9f193c9dd50338c926042815cb21317e2dea786cf0d034a06840d48f129e1b5cc40d181a71e1940a61f981e2a0471d1cba2501988f2118a165c2b905953e860c68fa0897312e43ff471f8142029238ec71d0d8e1c7a806c19f03463c027b3c4071ecd38ce71987c69f3b103c20290e89ecf5df47b395ed1f394016185831100b2198c146829111cd34be697957b012140062c98cd69feb0fb41b34ff18c9e5dca473c8e7006d3f76395964a9f433bb48ed94ce871b054c1c64f9d9f423e727e7c02d30513c460a589969d8300f4020803b1e2139760298ec09c4f02241688d871cba39ac6848e269f6f2ee47db8bc49f9b57842da94c89f6f16645e84fb58b26167c5e34a298e160d9a08fc11f14513e0e0278f829f3f3e7c0dc902a9f5706cc0dd908e9f43103c203900c9953052c65482009f3b401420290009f2f01043d487b50952589c00993649e6b3cd46704f93ad5200da21ac03f0baa11c421a4f8380a201347c14f91ac8251bc78f4f8f9f7206e48204f8b836641024fac9f51fa206e482b4f818ca20a3414296bc966300f45984e6f84c63a82703ce731cde1ba2080c055020138167028e07037a06ec7c04f7f8e0a25ea7b9c1b91f693d9e81b8405207109b6136827306953be607c80f51df1176e7dc900b0bb641e279accb70b32334a799d2dd0dde51d2797c3171e5d3c6e12f8f1a9e5f103498446018d42180278dc15329b60dea187c291262a0c3a776c15104013b5e01e826101fa05449d7497f829625fa769c1b52c813b0e14f8ada9d8301347c74cf7853e33da50dc04f14353af620692789d7706e48324eb983723fd24bfc1bb12fd3abe06a87bb26b13aae0a581571fe13aa62e8864b1d4f5af41a5443d80a610f2750c4732bb1398eb2f8144800f2a6c00380b69caf0b7c1718f72838304440e04e558b2a168c5b04e4f8b0614c47624e4988f21524722c15f0b05390e02093649c831c4cb3a4e3f8dba0d9a719c7d1105538b63bd87928f8b1f140f64e259c4a434c12c90ac9c4b096c12f90a699d3430c12990d681a7080467480d29c3f0454c0f4815ae3e46d433e80a2802b096cafc8813102a1f443f98015025d386e0a4882b1c2b50fc1b948c7a78600da22fc45f034a231a705d3dd3121117e934845e9c0f40a40dc8f9c9c0b06dc0da81b31f15004617080109c07063c0c68f169bff06d40d98f929bf72bf455b8173163137e65c18b8103f62ac26fad8a1016d06fe0df87ce941f096c12f90aa8c8f191c79a8a0e90e715ac439987c9be3164c9ef4def962e4cf458c4de99626164c58c4de5820e5ad221bc437006d3766337827d0e7a12443498dd9113e21e446893170d964f3a6ecc6d50d92551a6ebd201279d3756345951c9ba714149a8987c9ba31c1c4554dcf82e649848d593b322ed26162c9848d1309373652d89c48bc3) (q (ReplayFast.packedGroup 6 0x4c1d99139225e44d436185bb0b6e2bdc27290dd099a44a47e28407223a07440eb90851cee4132009ca79002644bc0ab9135227216ec2db8af709ca1e4c0d884cd22523f642f38fc50e261af4361846b035e03d489b90dd04c2204498387a910860b8c3df946f31d5004e1dc8b2507722c641dc8a7918c2004c22a87928f83186cbbf445587722c5c1dc83b7320e1bbc56795231639004e8b491610b6e055c2668af709ca456c7f2846b01ea3abc100801301361fa43f7888910961f04543845494f316542d18b050b4616545b08595255e29e4acb83d50766168c2ca88cb217e236ca89879d25ba2d62957c79314f20ecc546c5c1226529e62d185951631061e9aa9371272a2a34897815714f234ec6518d511ade1bec28283d52f9a44d488e8187279a16ec0ec81731f8a03d4bb1946e94f32a349aa937114f2322c6528c950df614149c693890dde232464e94192a2631fa53cd371151a3a649aa9395227229e46a98b6b02e242142ad8c5f0d365dfc38286b32e8929e69bf8d310df65dfc53c861b255d4dfe1ea937f26eb0f540b88ca0951b4d549b89395151a4e849ce9374a7434ddc6a9539da6aa4dc49ca939d1a6242fc1ea88cb11b61e7496e95131a954e762ce8b4b0b3a4e541ea88cb11b61e7496e90bf272f544c5b153959992334c9ac93858a0a338c37d8ce1320e4e2437788c919b65064a898cb6a6ff447489a88210b76075c0ec904d2bfa3f129bbc59d16d54dc6c008c73306e33829a9c3b326a54d569aa9370951b34ec6518d511ade62d45468b68a6eb32542ce8b06a6e31e4c89c913d26cb16dc9b1c4f5217d4d669868b1aa6ab0e8cc009350a6a70ec45b45343877e4d0a9a8ccc919a6338c670985f0b3a2c6a9a1c3b3160d4ce65608ac50c0a2b0a924c1032f493f3e3568fce9c6319e49244435811210d44cb8e30a65b1b1427d8d2ca6534bacb418d6aa63b040c25a98a701d54c56810819f1ee14c4632f95f1217e38646cbc18f1b2d4c3e985852123d94c36669859d19c1086e0608436840b086c07e82049fff2c3c2ca8b049ef3427c0c991689e6f1a1432a86612b1a61a277ecc0b0b3630020fbc1f71e1d3bde77e82df05c63bda77ecf371df9395e72b8fff05c23de2985d30b1ff6063c78a530b833e0634794530996d62cf43478b6915b260345b552fba94a2d7297cc6770cc60a5426584ff2369453e01696ed01d5422e3568664a00f40f43e7900685db1e14176494b8206252a7eacfd508e211a47ed4fcf8d6e199265dccbb0b2a167c65a4f939fe20b5414588e6933b2674845977c83173f3c0c581191f2540962368471229d3e6681281b91f31414e82981bb03664232829d02d036e414a979c0fd01f23d0a977c4832d454b86044847108d23b3a96bc60530f54b56120836297930094011805500ae060c6758bc911d94b2e329864b0d8a1cbca8752c992a607ac48352c19fc606d484c52bda22610148a54d4f891a353a95ac85918c94ace19883330121011e2ca8046a5630cd419b8090a5274a4cc2d4b8b87aa0f645c552af8d1235323a6c7570e9a1d52954c5952445037634d80dd27d5011e6ab83d501b662d446d85870f3a011a953c3d130b54a6e50486671392234294ac05703b9488e91092230ea94a369c48882a5031f941ea927b91b6036a934c66715b5496612f92b8a19f16b48e250a19fca418c665909ca0d314848b44feba0d23fac8505061a0c206e47f14fadb2322b3a70dd0cf05be0b8c7d64d77a1ae410470d900a8f87206c3e14457882a11a422b48fd9aee103c47e51b3a366402a6ffc84b08ad329e6ff8ca69b7f38740da8dbe926704444995253823250ea7f5cccb1fd53fd61e3818494a305940af8eaa815313ac0548362851b0a345284f338cce3cca615c5cd185531862ca8c60952719d4549495f8296257a499c14b12652496026892486030eccc5840a981520c02755c70b1fe918ae0a88eaa845f18ac117469d84ca1a72449c0551125010e241804286eb634c1ba51ff8d36593211cc0f90471376e8ff8ddaa48f4be487f52438326063c6ca4629a48a06122aac6290aaa0f741eb8c7ca47f0f4cc45523783c65c2c08c8036a45357bc15e84dc9fb3014c0268fd898830854109827886470c8c621859b18a10c8e2d08597188103de17180f701b24ad41914f1388423c4c876522583a253e28d6c745079246b40c44a8b81362a2a79bc2e11e6d3f567ea846d1fa548760d38f70a4332c642ca8b22a397359c2ce8d4ca37703d407e8fb286030c048e5510b859246ec04382349f3b3e7486a84072215203e41d95e12c6257bc24b93e8840b203c1025215ab5e47b48f78852a3ff068c0c68e1898ab168c2cb8c54a3f30ea41fe51eda3da064c0d38f28a0870784196c35f03b90cae196832b0121404e02b81dd11d93fe67fc8191035242627fcd087032644d27fbd01320863fdc0c88ff8a0870684809d0431fee404a821cff7031a42126b6c1550296410a6b5cd6b1ada068c7fd4d6b9ad642628f7cedf032638728f6cf6b031e426229cc6fb0ed6491c29c51e9a3d206440d48e18a3d33a640c98e0c9a4b165c69251e395d254845784a6f94de4912117c22f29b14786081935ca3b7427c0d99066a38b62cc7b7818f213940d60509034a2ff0f34164834aa147068c8e25047b0125ef2701c3032475) (ReplayFast.packedGroup 6 0x3174c2f8c5097e70f8c5f94d0d8cce3432757d3a11add39de5b4968915b139be37b8d3c9bd31cec6894d5ba76a5272163c109058d34d613194b899df041c677851c92072b7c2b58ad4858f240c1638cefa72652ca661c4f909f6474a65ac1a503523dba64bd0a30342407a647c1072939323607e80f51f6131d607a8eae98db05647374c2787c65c6c1ff4c2388fa11dc2134bfd8cde49a229cc6910ad614e25f9c6eb27fd2fae3768718802702f40094be989f213ecb154bdd97da302c6038efd07aa5e9c9e64bd787024fbc8e88a5c95ef37a42d0859719692a361c093ef0e0a6072543c70530dd004ebf480129063102c20088310e3529e69a997ce8bbb17748b44a398cde2f724bcd52316c524961a798968f7b1ef442fcbf323491ef63de8bfd17ce0f0463d47bd95fa2b3c1db8b228e471b8439844d189fe13f4048449f83a2072ca7c4441984630f41dc8ae681330a1c01b40138026110404c849f09a244d42dd91390e4633249c28cd28e4713443a4925702fe074488e91c321621c8c22d44d18f2644e224fc099093e12c6bf08ce117ee0f0458d449f8cf2004c144809909a211043a4849f0b6e457c8b481570f261ef4200840d0816451c87d91110d5e1c8c8e384b1065e47e4b5384250dd11ef66698ce319c232dc9138cbe896306c42db867905321d24200840d228e43ec1f786af066e5ae4b5a8fe31ed653940d2885f16ae2dac50b8b4a893f004c14487491c62127c14483a924c6537c0c18a2f022a14a204cc4d10882004c3a48099225e055c89c91350d861af435686b70b7616dc2728a3921ba44dcbc581b1099a3f1413084731ea259043dd892488ab026ca3781110f7906be4bc93068133134422080130e9211542dd8a39096202640d7909b034a5fea0d7c01309a216ec51c84410d8606ba04cd719013106be3c987130b6e16ec9028099034a06440fa8a7903f21af457b84e50a3a3d542f38fd91e7a3c8c780826108e606bc40881d105c63d6a53ccf652dee425204ccb1316322c5c5918b2515ce1a4404c44b180261d2422084d108aa12c42db84cd0b76103420086c315ee13948738fb321ea43c40eb81d1207a39dc83a4a3985120ea40e8939888ab457c8b4845502ae1b0c35e86ad21f6459c1308473147237947b54a3980760a840d289052b35134622080131472575c89a84d10f26575c22a8cc919a6338c67086fb0a0a4e34377951319b513462688a3989ea1d3e2db916889a319dcaeb84550d861ab427a84ff09a21d3c58c8b1716462c545928785a44255623a7c1a51ff25a0c7b544d18e920a24bda4455881a1b0c87d44418026134485f845526b211049d0874f0f0a16746988c0b0df61594628918907de07a45e24785a74242fc5a58ad90df619bc3c283a309ea4c223c2d0bf26c6544c59e8b630d1e1bbcaa4474f8e920a24b5085b7227a1b0c3568fcf2966193a220d359217e34ec6a88d6f0df61d3c13d8289051e4be460a8c5d08825fb46b088df0b8e19ac3c284f51a4d1d3e8fa92e489a311540099359217e13441de83bf15b22d5c5b58b4b0df613d4a328505167a05a4380c49110ea628a268d0bf1a7635446708d6f16d2141437d83bb033a305427a972d1a3e0f3c24888753079115622a93651519115600984550b2a168c2688b190bba16ec2d18595077a210c56b44d188aa168c2ca8b1908aa168c2ca90bf169211541de8793002619dc2d185951caa2b5cb9684f5079e2cec465868f11be21742688b5b2f0629da268d4650e921c042f3869520ca111424484d088ab2fa43a7845517ad210ea3281d12e59115622a93650bbb17048b144558b2e2dfc3c980130b2e42fc27a8b4508aa0f3c1ec918907fd11562488505072a48ac1cd858f16ee05a43808a38830f4cf491583948027004c22a8187161e07ec63d4455830e004c22a8843225e44d42dd85b72272133427287930d861af457b8fc521ba46ec89b91290bce098453c8d3519ae356c29984070bba41341ad911c94f3055c53c8003209929e60d881cb03ae421488e817102ee101c757484390865cf466b4843908629e46674843983a1414bf288431646612c5d98a6b30420f7c344868f187a33bc34f8cc29087141437d83b107aa5f341ca8b4524564cf427a8b3488ab004c0c384551932165c7ff4455830e210c22a80130e9e2a1c5f4cd350b2e2d4a543ca8717af07ec5af4a8d8b8244c2543c59716fe0f542cb8a869087061c009874f07622d7c0c3801310861d3c1d88b7f14f20ec41ea8a87a17e13d45a2839b0f822dda421c74f108629e61d88b5290871d3c1d88b7f0df60f543b788dd111e0ec485f973725f6465c2b58b710dda558a3a7ccd70b2e2c8a22ac7931519004e0c38a79002611543a791390f2644d457b86bd0d86179c86e8b0b080e103c2ee911d069e440a3a7ca79002611541de84b10f261d3c6448c9b17d61beca918c970dde199c20093d88e9f29e4009845509621e4c60e83bd0e9e2fa4a918c8d273623248b980db24fa0f6464792d3184d1d3e0fd95590dde4694a918b0889634584200914b22d22bdc2dd85b722b607440eb81d9099a418c29990a088ab31bc6388c7d30be556463c86ef18ea11545eb951318d9115663e8c7118de55643778c750a0a1bec9c4885530be31e43a788592a26548c2148c6d091a6114258401394f2))) (q (ReplayFast.packedGroup 6 0x32ba7c9c0ad2c3a48927b2c6fb24e2144431988c9150931ae6288565181527364e6980307aa34ec6a88c151aca13824e6ccd3199233849ac8bf7117e48ac53a47299aa247cc62e46a7afc633841dc8c7286571a9c19593ea8e4b4b746a546ab9a62167469d4641875a0ed41d894b517ed13667ab81a7227104063948826815b5a6c05686ab16962d5c3208b6b0df6248c58d85810afe1c9408092b30f222b6457884d9264a5fb413e869116ca2cb446f85c918d51c965b586fb12462c6c18b81b116d204049598ad909622bc433797ed04fa1a44176c3d911be552436482ec8c8305a43558b4b16ae14145b586fb12462c6c0568317036216042bf92b125662b6457897ed04fa1a441ec88df11b6273490f85910b1e018431b864109620bb2355c725015a1e444788061264a3e2c29086ab2615040619a92b102024a52355c72500c2148428a8791264a02b44788f8b0e0a1aac78acddd033e366a355c6750f221d1492297450d563dfa695c3d9142d20263a285ab0a2a0334b1880bf101131a6c4381052a5e5272392c725015a16042bf8c690d8634148e28d0f256213d4b8f4d0f89ea56f2634c57f0b021c940568f15261e31a436192e88e4b34ac32680ad0e4a343c68284f5217e4bac76e8f518a323eaa687c10509ea5272392c57f0b0234ac0568f1509625ac43928d0e9e2b0cbc9588a7b13e2290c5408a59077e1becbe392709a571b0c0564d0f9ea2313e290897a94e34c5490e906894ab0f34114834a946734ac84f48fd91fa46ca50cc0a1235a5a0a4f7d2eb0eba25ee78a8d0e8e53464462740ad815a1ca43a2879100c219d4992851512f62c6c92392cb0e5e202436284e7249125ee3949325015a159c290930b2c6207840ee812d12f60d44923497b9992338c6698cb70df61414873875092f328646b54729815a06c4519864d12f22c6c92392cb0e52427c87f80fd07565d84810497994661934056897909ea19dc968897b0d8a194c34d89ef1ad647b4a649043075525ee2b386030e5e25ea4bcc70512f128ce2b3872d14662dac58d8b4b16d22d5c7ce86fb0a0a0f3c3b788dd24162194596853509ea111459e85e708a22d92519c721015a25e44f78d6b23de2866ad783aa93df1484261930a92f316b485f8d6b1dba47bc1d548219cce103c740480983c258dc0ee4301a5ba2d8a056c0ad16360c043c880610a2a491c3978808860302b458d8b6b02d22da418090ff1eca101c206914d10420e745834301815a2c6c39683011f3a430c20543018e421cb40568b6912462c6c5b5816906022c1c3a48a551f3a0e741d5834886030c044bc40ad8afe16042b380ad0f2223c403086750a2a4b4440486030e5e18bc4bd84fb29d632bc1ce970a92f7491c6648ce319a633745388cbe901319d43c887450d8a194c7d542058f225b22056c0ad040a12c489e8205015a428a392c7251efd0fee65b83fb17ed1c963928a18840b02b40d882990cf220244bd82050e5e64044f782d6840b3cbc9ac820502aa44424f7c0a10c9a6404c1886531f5647d4052497b8cf21604881897b3202573c16b497b8e5e53ac79789f0901302b433c92d11012148c08a8345078a00c4019818925fa008c0508f92901302b4404858114664bac06189ef097e1ffc4bd4a33991e4baa404c5812206573c40489ef8e5e53ac92389f0901319e42bf858132020b541e2822d195d02b62c081b10e5a3f7439080ad0962286440485212e223d42404c4b1101244d4205930c901312c428f90df202a4414891913b007a102c23889ef1011286686183cd2e161d2452a851707564ad2056c7210e5a02b489b8a190e920d241d58a3314a928660199147022a062401180a11431451e78680a10e3e599429651378e5a44c62908348815b19e41e29131022a0d140c480ad01420b52898c72d226245fc97551318e421cb42c085ad139e304c116805909a144a66648ce319a64f3463950a3879a428c28a8519222f5c4482350a3873a5c2c52a9534992f428c64b9138840b43ec1029110a20713fc2d64f15834a068478a50f5a11246740c990170a4244e2878d5ef08bd439e9a792729caf395c0cf8ef6880716b485f90fc8387100c12f81c2a1ab31cc67183df18694326515953494e3141453850b188a2374a761cec321b142be62f8ce307a2329224ec49d11cd42866a98171194920fe52c8a81134a20fc4e3509ba6b634b4399440b8816441420790de87cb10141f25073836a524a838c25504be4302833c56f0ad23332832ca3b2425415614a80b0a09b40dc374503d8dce30b24f1ca030ad6278a817c34305a13b0e88b90af1d863d3250ac25f1429189e1d795d48c4b189c31280909fff025c04d8f029fc74c0c35d86b12d2d070e04d81c30b513f1e98291cf2be13f1630d8bda9f6713d434c963d2b013eae38286e88817103420590d49f47437c7e382e121912f3e7d181b7179d3e8e84781bd1f452a2e5458fab205d1c9e39386e89f13043cb3d96049e8f59a4870840121d93cee79d840d1e8d3dae7b59073081641c27b5c40d2f293d9689e840d21fd2a2e0db81b320a91f8e0da81b31f11089654587e32c25085e11282169eab45340dd90669d733ae47be4f5397a216745e24f51a26a069c7a94f3d8a0a1d4273bce771e7a0f041dc8bec9e7b30541da8ca29e032a446884efd9896) (q (ReplayFast.packedGroup 6 0x617c85f8721160e5bec27a83eb24b616dcc31472187aa4f5c4658b63232e236c56c879d13751c063908a788a5b073405683a302d22da45a58b6b05622d5cc2f8505217e13d43808b3c839b02b418981cd0a5a23f43a286750ec61d9ca9785211012117c2db80cd018e1a6405f80a291fb14b40e680ad11f917de7c586c3264914b60e680ad0bee14b4241858302c645843fa4a1983b613940ef452d8bee19d43a28313217a286406691b5272616ac016802b078604fc525852c943317dc3a28313017e0af450c85ab2d420f0c2964a19ac625ad434c85b7208653144bc45f78bee1e4c241858302c6462c4e7c4c30b5923f63c990f50e421a9a2fbc7930fea14848e244b98b9248ba158c6f31cdd073605683131afa073425c82b123ea13de1479838856312e40bf817d015a42f40e68d7d09ee17dc33a87670a3e148446b92050906160c0af8165056207444bd42b1a38600dc158849c8bef0e8c3c9935109064d5c79744f7815a0c4c9319682897302b427b8675039a1d9c1fdc5210906160c0b28348839b29c41e383fb14e202b40e683131afa0fd41e5833887f729c40e6867507f61b0c3b043fb94e202b40e686751afa147c290875d07f612e40b2832f00621b0475344b9a17a35f44fd43fb98d239da0e6ca710cea02b418983fb03a207343b084b909ea120ca4e858302c627ba25cca71015a073418983c307962f520e6c0ad062629c41fd81d10066073433a8745075a05a46be85210b561d74a4e84830b060594bd286990d8a641481c835d0bee5ab4c2088fd1a42338a1fdca71015a0c4c0188033139e0fec1e184f50cea1d843a285b717aa27bc05082bd143248dc25c869b29910fee05689cf062652747a884830b06057c0b281631e1e3434072929f03ee0fea7a8c3132f49273e53880ad062614842d5875d293a5e9473b80e5253e273c1fd4e779a1a481a690d0a318e5343686a90ae94e302b41d184f70f260e749a889cf310e29c468284f5208e42fc1a092bc939f120c9ab8f128e3f12d47e7452d8b6e35aa27bc0ad139e1e4c68684f70e3e0f0c25f852c9a1b1e4c189949d09ed2f562db9328939f16b44e795cf09ea29c62db8a70939f02b43c948d78b6e25ea158c2b106c520fe68688f6901314843ae880908bd1c86a3284b089ef0f0c82342eda1423abc69e8d6f1aa650bc282952681670a0c1e8926e815b624c05982ed16362dac5a586fb1f2602b42b3879100c24c942c885b716ae2cb434c8505091a2a4c2c38b6510ee48ac344886511c249ccbf69209025a2bc41e78d5e865716442d58b5715222cb2176c0b316d22dac5a586fb015a06c42c0857f06562b6433784f70b6e2d5c8108af10d2209f458d84b12fda0c6417644f7815a02cc1958b6916962dac5838e770b6e2d5c58d98b5264213d4596432b81662da47c9832b11ae2c1a195c57f0b0202cc49192b116d62d2c37d80ad0ace16dc5ab84f50d321414596932110ee48ac43288e10a6a209c2228af10bce03949f58bd516c902ce41f80b319c63e4c1958c1700c234f42d58d531a2614143a8887910fa2014945978d18be50a465290a12ea50cae41f80b31f2602b4030857f0b02338c69e85ab0b6e354c68985050ea221f494588d71502329485083b12eb20cac62f40b3907e35bc69e8f93015a02cc27b8c1707821c8427b80ad29ba16da27bc0ad108602cc41f8d6f1a7a3e4c0568ca5077213dc390c8d90a4621646b186ef0b6e354c27a93451a2513de41f80b3002e3e4c05685b71d5e428434c84f51c3213ecb5a422f8e424712059c83f1f26148411780b308be0f3428a80172a6902ce41f8d6f045e305c1e085210a3e14542c880170166216427b9535194913de6b18a0911a2201460b866f05020abc10c89ce845f145441f80172a6a164441f8d6f015a16b465283b90afe160469e8a810b6e42846a9850509ee1624048922b045e234c5048d62907f3484030883f0a425b1c7c985ab0a2a14748084d21815a575c6908f51107e3e4c8c8851d23890fee66983fb1991464639097e711b2146452092449a433484056501199d654d27a8c83f1f26235a41fcf51015a16dc3c886991526469441f80610e8a3e4c2d585150a4214748c8483f8f2219d427c88f1075a01842c085ab20220cbc41f92b0a02313ec27c86990d8a4cb497794eb307620fa7a8c0ad0b6e13d47c980ad0b6e34147a883cd0a3a3c8a7a8c0ad0b6e3e4c27a901109ea3d42808cf93015a16dc68285810afe19e48088f231a1e4ac427d948330c20242808d0bf1f2602b42db8d050b021c84395872d0afe40442918519068a473c98883ab2486385a8e7c3ad217e548c2db8d0f058a13ec26f80910bce55ec8d290d5220a1dbcab68fab0e4a3b8c75f8e370baa3582808d17f2021435686a97c32f9546b680b818d2111469637d86f91a6d46466758faa9983334c6648cc118e5458646c875d08bd456e67f978d1895405669886fb2029451e6698cc9196e44de2cd8a90a26b30a46288da518953cf66458c7f1e7a3252891cc2918a20c8c9e68c4aa20b334c6648c7323e630d2195c3f506551c9646d87a30f3a1c92195c0e506553d462d690bf1e0e462c7738f50a2075874a7c50e787723382851ccc9186a1bec080506987aa55dc3b85021a40a20b402c92b2a02b340c6058c512fda5fccbc64fdd866a) (ReplayFast.packedGroup 6 0x336c66e860514ee13d465f441b85621acc492841b02e21124270928b1aca238cbee444997ee3694603441b9a62302c6a58d4d0b4e0a0433586ed0d12181443f97eb0eda2304422888d083611242179754924b1a6c756892502e24234ba2981f022a52fa492cd4b1a9a181435e91488d67343488291350d220a0ca1a876d2d7e236c4018c0b1a96463c49a4247818619d439483a305621d14056824709d2249434d83f508f61acc1ea8bdd139a29bc0b884e10b36359467f4a6f8502353492088db231e064c1cb49cd9d5a29bcbc58f5a924b343489186910506451c3b696bf17ba200cbc68d02848f164406186750e520e8c3a289250d360fd406e86b307aa2f745378a710eba27341234a718a3a3d7a537d56f016a4f3468146b393e2451c359868f0d3e32fa4e6ce8b279a5e2cab78f4c924b164415887451a1a448c894869105065fb4b5f876d11be237452c8d0310065e345ee80bf0796107c6a598530cd2122424588491a3a18147188d4d05160a1c5158dc8883f4eb429293e0848f334c6818c0b07aa02d4745978b1e99037e1fa96dd308e4a7c02f824701be0394515841f0a4d037633a869b07ea0cbc94f970d01ba03943ae98252959190e3a18642916b31446258c4702e22e1a23dc70f22e252dc300869f08f64a5c22e4729818602b4380c79118311ace66e8689228d187669e8d530a0a34a42489231116a163a1d3c6df2079030e35386b30186329464586fb19460fd41d383a30e02187458546b381861a9c6148ca519161bec6518c732fda159446d8bed0f3a4b7464e9523232e0e8c8bc8c7e8c3b49f43d18c948c371bec3339548839b19b43338c7f30ce3272061c6a7018634ec0e683f51ade0e9c30d8ce10f260f5475a8eb722420f3494f91ff065e465cb6e82332c623fc230dc24b308e35440b889cc874f02b4176cc190d7a5dfa0e6cd6f0d4e1ca209cc70f0c3a11dcb3f40c382720f3c06183f518be0a0c0e683b905da23248d590a1072d0bb696e8d632a2637a4a0c8d128273030c1dc82ed01862a040568ce329f23064bbf81390c06188c35f94eb2142354c7578d630ab661ec62f821901ba0f349f742ed85da0e8a061c61b01860fd48d283cf07720e9c6288c590f4649f230dc0c3015a0f3c1fa8a6f25b6186c49240c381861acc1d182b114e218e4319866f0cda199c9a896bf0a5929c61dc83a305621c043758a710d12635c9a84a719a6e35348e599068e031bacbcc824b2de2611c45e879d0e01294668c86ab244634c2380d2dd0ea619bc56d46b3818602b4a7c95ad18325dfc02b81390c4653ac35f80dd079a2fe21d3c3b911ee521c6e082830cda199c366870081870ee41d391a501860e8c37586b318b21a2441f8d0d2d8920fe337866d0cce2f8c621919718ad1ace37583b911ee37041ef8a5081870ee405694f92b5a3064bbf83811a1a015c09c862329d63f1435986bf1fe608449f783cd05aa030c41f9122874f02b43e083a314de0f7c1d34a6f87461bac1dc83a711ee3704528c2830cda199c380c98d0a5b302c68191971a950e9ea808efc839b0e8c375898d1aa502b62b380ad074607341d38b4b0dee14b41f98b5714a253dc2c8870094a30e9c5a580ad039a2d5c28283a30dee159c5b498950b6a2cf45288b6508a229bca3e8dd294a302b40e6852d26e629442c1452d839a626429647018f1a37443c38b650b6a42c459e452d874e07345a580ad0746159c5b486eb07f2625429685b5167a2d5c2828b1b0e024d145968a6f14e22d92537c68b08a259f45f7951116c514b60b480ad07460e9c0e6869716961bdc1898567312a16d4b0e8b3d16ae00cc24885052c6a163c43b88650a6a11445b287070a5928c63858a21948229ba1d3c3a731320732390c70b2e890e9e0e680ad06260e9c39083f30ab2484c147829501d62f52390c1cd07f20e9c0e680ad0ab21c841e6962d02be058c87881da8e4302b40e698950e161c8494f81d514411c8605681cd074e29c438598950e8e0c4c85e8d7d0e423014518472183b6579c3904a3183aa04f451883ab298a2362602cfcd17ab076c53ac15f2c5929c638593730b06057c0b28366894300d4339822b0cca465425043a7874e02b40e683f3312a1c2cb0e8a2186ce23f60b2962c874f07341fc8033039a02b418983a30d2e5ecc2ac870b074e5874b1a852d0dea1bdc69b43a7839a02b41d181690d2e00cc01886a7062635f42b397b30ab21c2c0e7961d2c6a23f41e6852d074e5a3c6988d3b0d56322c60384912df229d21d3c3a71aa2349c6b385050922114429a934f0b1d0e9e37583a71a3a302c6698d4d08a226ec88c88cf080a4f0247ed29f0a5a1c86126836a8a5b51a4b3f8a2106cd0e9e28286eb0b3a162443b922b10ca234c29a8cdf180a30420e6c0ad0746159c0d882b1039a2dac5a5852d0cea29c45ab8b1b089e0f1c3b383a711f9113e5b58505160e0f54a1288dd11b62194447921f231e49cc390817502ee113c3b38a798b22504c195444f8a6a1114490891d075a0f2c6c68ad9025e0a043e983930d9a0cec38b87970c06113c2258b652f0e2cf2538c52d0cea07345a58b6b015a0e8c0b48b1b16ae1c8458389e5878e4eacb8c88fd865620263488af08e430f54a128d6511b64ea490f8ad913ca22fa296c1cd16962dac056831307462da42968b1b16ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x167428298a9262d0ab637582ad065612e62ce81710872156c41f432b9a9a3474228945b0c0a180c19542ada17e5f4c4649261139a22d41568d4d0972340a270cc8b1a621aac62581710ab5123e9ac8cd32666123a23dd893074505be02f816f0e0e17343a385590dd2143423d96d90d4e02ca0b7c05f0e0e17340b7924508f7496c1f997030e0e11ea247ccc930fa32fa0b7c05f31260e8c353816e839b27ccba6416f8e0e173434b87470362156437485030dd6073428696d902de1d4c3aa917925ba19bc177c59d0a5905be37588d1119e232443292612356113c45a8d3114a6295c6698d1d07a24a9c37b97591b1a5e1419d833d02de48bc177866f0cce14b2177c69305061cf444f848f0f2e1f4c097853b31ee0bba227c1710b3a10e431b858a839b322c64a81cd089d11ee518847b1455134e2698878899f5cb4258447ba6fa09240e5836a889f62b464244398ea6232493081710b3a162c2c486450db2207a177c753119246ac467886511a2201c141898d05de5e14c2d8d311a3a227c36984cf0a750cae99a8d4a855b347468f81712b1102ce69d8ca31aa231746708d2702e2141424880b280bf017c5b58b4b055a0cac33a89e48657017c5b58b0716360f545a586fb015a2d5c3b7850511b6487c195863d0d121a442c38b6508372bc42c8847a8657017c5a580ad16d60ab45838b570df62c6c1ea876f11b6487c20d8701074606c433a844f0ada2b6428288dd10ca5e9c6c68921123a0cac21c8af108f62d946a78b2d30ee2d8c30284f5136910e63b788df100e479c944917504aa03d4b31441b8a0a29e427442ad80be2d5c20d8b6b16961bec58d82ad15b212c421c88c922e61444bf681692df62bc221ccb69288e4b744dd8e1116c6544c1d142ad80be2d5c20d8b4b12462dac05682ad078a10e44928808887351941e2816930421644009441b80be2da420d8ad90cde2c1c4918b6b16360f544e18dc10d121a3c5788b650d3e2cf220dc05f160e2da45a58b6b16ae2c6c9a983d5316a232c99088db165a1e74061d1970601017e061805f078e54bc21c405f8872017c69e8d6f09c2305c33783c11aa629a420d44e180be35bc21c80171a7a030ca32867f02d2358c6a98eaf19c6199c37783bf0eb22324930896b30fa12246948699241910e602f8d3d0186344c21c8ce309c2305c1e3971918be5e344018d5324c21414935972689c3030cb90843980be344c69e80c31ade37a421c8c170782338c6a9850509c25bec4748c5e89c335bc60b83c11bd2344c0b49727089348ac46994188873017c54080c3015a16b41e28012855b02b485f85ad1349091e24891f730f9017e061844925c6112433b80ad153a030c3a484e10962091c52d828f0ff60fbc4d598a72df65a84244849b00be05a432082ad087234ec5388d50887319bc5288f651a3a1a3c98d96150e4a0e8c3118438855b2f5460342478c7e169c50b87511aa23174282827d06325fb446f88db100a487c1238637055a069c0c7887e8ea319bc635859d150a223446445a7986a1a442d344e1815a2a74b96867f28ca0f3c0b4876f09ea236c90f879d09c21acc1df87248d6734ec6a88b871a4d18fe60a8c0b17c61a449384449815a2a7406184490cea0f1c9d597190b22271cb9090150c7e301c67f9255189518fe80a888d0a0a200c31f816907520e9413d83cf0ede236c90f8751188630041dd89348c7f22fcc10922b0c7e1a444708be318861dbc1dd8a6e8893030c0568a9d217e16b44d284b108925bec0b48a430d6634ec6038d3124ca511a359cbd5106a18fc344868f17ba14447b288031a221acc6934bdd9a3a25946a64bd5982a3d946054a4399c233246698cb70a222324a0c4449938e405450b888d089223243198691150a317250bcd3b180e159462549a5ae5a51941e283cf07de05a40098a4314b2285c4d24a9d8de646943e083a294e314142c7922b11c24c6c93e96d91a4519066648cbf2aae190249ac69107b21dc446f88db100a487c49a88bf0a0a4d9c3a886372dca3002537c4072e652736282987d0ea233e24e3cc350d22451a49ad15b180d249652d87fb07de629c8e1805f145923060c78a9c911b1bec8b9876b0d223144282938890ff21fc464944718ba608c6a8487f8df645cc288947b0ed520d637d876b0892236c6a8879d288d1ca6b8a836a8d6720d4b99464199a614142c784890922373465f461d8792495a2d3ccd324e23382270ccdb19c24d649cd4449a4e23c0206ec3b11b49030e06180ad01ba32946458c9509c254bc2d580610746169ca818c9d1916112423d88df16162264c7784f51909169e2d5952f075a31cc65286fb18521a44bf688df100a13a4a818bed193a19ac13e83192faa0ab40d3982089c303746528c7319161bec79e922b11c25fb46148449938e49f498d8b0b0d3e3212123c5870326163a06ec0c3015a1ca41d182471a7a42846a9850519c60374a9785ab0562305ca818d630b8e19ac224847b1ad2181427a861c8893343462f84e1104a272420dc4f51a510ac61e5952e81bb0ec46a980170e8a344cb93887910fa201494597532eb2305c62f80dd01bd091e0618247075a19041d883b52a5e16445fb8cc101ba1a4461a42478e520e8c15880c3048e16aca9780ad2a060f2c99286b3094619d43a5874507ea11ec20d83d51992) (q (ReplayFast.packedGroup 6 0x2a9267cc4fd0cf2150c2be97451e6e32ba674c679078a411c1a2811505aa198432c981e99bf41c46744cdd8d2e52ca66bc69719dd33066cf818f1c4129be97b8a6f07dd32d637994408c7f18fcb8b49a1934241ea5f7c69909b61992537ca6f17de0044837818f1e7132767cc81b503663e1a394c72906cd1ae63a484f70d721992642c79309b332d426c40af815e060a63fc997086a3b3a635c4c1096a273262cc4db1f9d301e52181bd1e1d290e5218f7a980b301c6024c47a0b607ac0fd8c4698af00b4011802b0516292a625d05b188f05c45d44c43a9062902615c6790d2e041cb924c298f262a1260ac9971d211de63ba877920452a168d6919d1509302e0dc8f9a980f06ec0db9026980b41240d990809803130caaa4bf988d211bc7644bf583463c125f7cfa5031e3c0a5f6c2ff04f12f8e10d85ac934b26940d281911e492f762dc969d0b79294e38a856b1fd514b6529852c97b71a5c34c85bc97ab1c441b44b878326069c7924aab89c633ba51bcf530b2e168c5e348c7946e484a0bfc8c702fe00da48ec2df12392aa637994570e352a96041818894a706440d28f2c87df41fc0c78f4a866f0fbc147929c835b2fd48c6419d9556294a0ccc3371fb9065e0cc8197033a06b47fe4a9d85124e4a0ccd089202e066489c41c3a20e43848448fc903864482549d5cf0bf52a2649990888bf73c5c2fd4a8583223ff20cbd01f213a065c89c4a79a016068c87e4a719c3643b486082e71f71158638196930ac129be818818f1e3929a6711818f1b412996235846f22a1296e84b818f1ed127e64fc8aa494af010401f90b694a717e45ed4a418cea1d145204a518512602a521c1a703463bd2520c6ad1463041c55446258c4a4cd2510c6ad19dd285e78c818f205927962e68695138d26860c881a51e410b7e16f89a093bf431486c82e11f81275618598472bdd27363a497b6938f1c4449d9744938742344dac18f1eb525ae029804d12d63f5c7d38fd315123f6a4d5cefb033e3dd24d2c9a5210521ee0a1887a934b063c7a749a185c63ea2492c0bf124922fe45f8f6a92d7014c0268fba926b470c018492585121a0c819864f0cc9248671994e0923b42ec7d7423b820a08ec26448e983f6017a465c5b7227922fe0c78f3a916b0ec494048a38f22557244fcd332502324206ecd0701ba3202446c5a10b2e33f243fc7910d2a2a4a0d5d2df035622f431b97a0907f637c96f48358c06111445b8b0a903f12447054809825a0d8a401c70f0c0659fa3f2c5970fc9119680c84648eb31d7484c47518a0a268239ec73f0d2209f491947258b46165c6ae47018b42165c68546d781ca1b3e1fa929e8d931baca9f46b38b46165c66b46ab82d25622353d0df032241da34fc40f0c851a2e34581a703263c7a345d075031e3d02321d72b034e064c79046418c82403c0cf8f488c83068c0d38f0a8c7f06440d28f1e8c431724346892a88cb4a5c2324601a81e20722f9d8cf1039169e1df989e8857511ca1794191805106e246842b076a106a2c6cd65275115b660c94f90ace5ea2247c68f0762123a2adc6231efd123e2488171091d106e364841a8a5b3d5c0c790888a23078c0f0813d2e911386370852a8487090c310971c89af1bac38b44d387061cd225cc70f0971133e37d859d0a0a275225cc6010d3d123ec5a98e720d111ee6ab83d50092461c8f581cc88371b5436786d70c8616321c8d73f06574804a1743158de650d2177c3b12ebd0ab623b8462851b1c1460c83ab282102b62e3929a80bf017c2ac80b3167a2d2c02f80ad16ae12441568b65092214141f9870b312a0a3417742ad87e64b641d18b570a0a248c2e687071ba22da42679331165a619c5b192dd119249842c7816902df419492240ad81662cf45a5805f160e02b45b2989907f24b641d18b690dd62c6c9a98b57268a2cb40b7866f0cce613c56c416f8922141437584ef119e232493083910b1d02b602f98990166017c5b483f90166017c58d8b4b015a4b641d18b570dd64cc4596986716c6199c0b789df083505be532988e81bf470c1f9870b1482496c9228e47145502ce059989900bd02ce0b780df1ace02cc02f83f31a76354428286970ab21c2c8b78d2705de1244146c1690396163c269836a81671a9c06f816f1ace017c6518d5102e234ec37e8a7b0d2e0fe42ac92d91a4e02cc35983a309221144345887910ba226426b85f331de033c11b8d61051a0c5206fc05f0e16017c06f83f3099e017c06f83f325b20e8c3759543091e0bbc0b482ad1a621aac68c97d309224ec2156c05f01be0fcc96c83a32a860bbc0b486eb091e0ab42ce850531521622177ce4714410ab602f80df07e6391c92d8a4125b20e8c3759543091e05bc34b87471a9a347492282ad145628ec46884a1113263bc6a542ad8dd61d548bc92dd13760bba06fc05f0d4e11ec3758559091e037c645844f1a61037e156805f0d4e05bc23d86eb0ab2123c1fc869722de1d1c05686f70a22113c6a68d1d08a21a2c06f832b06da0d9ca86812d03aa08dcb80929f0a060f34c0294ee81bf1cf42d690bf1a060e9c06f97d30cda122c4518c0a889f1674c54844e855b017c353816f08f61bac2ac848f07f21d1c27086f70a220ab41b683672a1a04b411b84b91a9a347462884510d160f44b808c2b0a061ba2288cc95190a) (ReplayFast.packedGroup 6 0x22342d08af70ad603720fbc1f70b822e1a0fbcce50d16097c0fd8f6d204a6292053c0d901060f343c685ba801f250406c800f014e073c8df8ff501060f343c987752489003e0fb83c701b21d6c3bc845b0eba020c0079683062640d4294400f83ee0f1c06c875b0ef2116c3ae800f0a520454356981e804f11f401a802718821344221400f83ee0f1c06c875b0eba061407b81d1036258743bc845b16ce160c0b286c3001d116e08e85a8801f003c32043ef97a62e6c1ea8baa83ef03643c983ef0396020c86181f7068228a20fbc083079a03643c98775248a14341f785b50d2e0e7c0fb845b18d616b222dc52f08b619dc259908a88b75a9cc2e958083ef020c06c879307de072c86188fd1451003e0fb800e87df020c1e680d9073e31642dc40d9810603643af83ef03b257bc22d87f50682480a22dc75f01060fbcaf780d90fea471428d845b29de16da22dc1d903aa28621f7c75f138e050c06c808307de116c2b4870b135515a666b87f487df1d7c05989c701b2020c1d689e5078e4c942db8a75142e0d041a287c3238a62cc52d83ef0a4a146c0ac8ce50dd20d8481f8a430ad215bc833889f1a91290e0fc806303f6629250bc7f509f603324f2d5d701060f343af80d92fce433a4e3c0d90ebe27940ed8083264a271a4f2c0d90ebe076c0418a1707e61dfc1e689ab13c9285e4a080830a3a27941a283410ebe02cc06c91c50a4216dc52d91c5099a137c292851b19ca29943748a5b07de055403181db06ba29bc81f86c114a60ddc40c81f924ed279606c80830a3a1fd24e3c3eb079926ae374851b29ed1df60b6816b18e11d7e092808319ae049406c87f51a06471226dcbb1174e15ac5d5445b81b2020ca0383cc82cf155c2a79244824b25042dd40d99282036408a845b024a059c1e390a70a361d7c374877d303d059e0b3812588b603640959609022a0d141a0808309b60f1c99296f7024a1d7c2d4c5b70d32607a092c0b3039e07442db81b1099a04940fd8af689b7116c0e781d101b204acb0483450682020c1e6839f0b6e133426d96a10b59136e05981b12e2204940fd819888b73fd42dd816781b204acb04834101063aac1e64125a172452c7f28f6f222616a483140d981b204941e397b90309049606c80832a960f3206cc0831486036499296f681b3285c52183c700621d7c22d81cb03a20364085c9c713ca1c4434d872881b3290c9928a1714861d7c1e385b70d32607c08597450dc25aa422d80310396073c0e8808301b214ac1e3803309f213ecac081252bee0dfc65741258696059c118962a81b306c428f8d7d0d32133426d962d0cca051c0b2829706960b747c086c11df203648d98f13057903664d580d90f7e1f2c3ea8125025e3fb2521c083079a0e7c50b85ad2d4216dc29e84bd25e1116e50b8185078e0e7c22d4a178106445a392c1d120b907060ed95ef03822e1c73c856b0e491f0e55585b683831a2c32189c320a6070450b42f183621a2c32189c30382285c1788c590b6d07060a681c11e4e41ac14f80148d6714f42c145a9ac821f0cafc44eb8d3216da264c70f2ed20d2a22dc5ad2d4216f2193c6590cc2194470f42f18aae4f9213ccef902b6097c33086bd09be13ec27c8fd91a5e02446208279052e0d8404980050b5233947ea8155314903de29e83c2801f290c787900d05c603dc12f800f0b510af612f832723b20dca10ac66104ce0bc410a8dc90499068e2a28a7481ef403412f8f0f1df2301c52183270b52203404a87d513da2fd47b340838796020c3c987470d2e068c22d82bd01ed116e0d183cb01061e4c34b8679078a1dd481187471c5a116c33285ad092e126c264982b0dd2146c51582292dbe29548748da906aa5eb222dc1a30796020c3c986970cf20f143ba90230e8e38b4143828b0b5a1324c15845a89934f94201c4f50b71068e1e580830f261a5c33c874703460af451842cf9fb256fa0d1c3cb01061e4c34b8679078a1dd481188d9068a068c36182d483470f2c04187930e8e1dd434b8679078a408c46c86e9068238b4143828b034660ac51541a39b5a0d9a0ccc6b326b103de26485ac8107020c15e80f70e8e337461540f781ee0f2c4e7808281ef33e4688894105320f2c04182c505920b3c15e81a3068233e468581b11a2216dc26684eb0332100c53191131fca389420780f72296075c5318fe520c642748dd8d6d2921342e6858d119c46064c7734d0b97de16f267cc1a301060ad61e290348347020c1e2918b2e9204740d1919f0346020c8c585b70332323a0d1cde303463b9a0ccc49709c6466a041c083056a33e40cc83cb0e8e33f2041ccf90332020c681c51b29dd020e67c81990e8e0f141e586970b5a12d425e82cb01061fd267cc3c50332411c8e281150e8e1a5c33c981e94df06c40eb81d906ba29ba041c083031251dcb2c85432c5a05941a54a6987fa0d74c1d4199879606648e28a6919f133f647c8ce9896a16b2552cd0517b9066655282b5078a0f2c67e85ad19d204ac27e819899d3340cb508ce89a07378c0cf8da099fb2a9415a8679078a411c1a0811519fa07440e586b11c7e607a67ed047022a287405788f8954b2a9433c83cb238a1fd41a282d50cc233e62d684f519d325042db4aa5879633a42d684ff09ea16dc552865512812a9628583c5097a33e42959477068a))) (q (ReplayFast.packedGroup 6 0xa4791845f0a5a1e4c3a2800101bf146ca2e40018052003c29687930e8a04944a081d90052003c4d08f230a5a1e4c22f852102aa26942db80b3099a3be44d087450c7e3c8c22f85250a361ba41ae88bf20ce0002062c77b0a5900a601482c50566003cc3685ad018a463492884f501be16e2062c7470d2e16b433b87208053003c15982c5021600a4062972d231a462428d821506c60424b9741e7987e30c4619936b1871031608a800f064e079c062952f0f261ef47528cfc818b16b433a80c483cf04540c480230cf203140cfc33502561342062c5ad0ec61d14357981e8053003c15982c50216045416f9439126a00a43a4972d066e24ec17885b7016605841a1837d1a0a149428d940330de299c6e4835719861af4259819f03ce247420089f7140a18144fe4029822a50e449a832703124a7401182f102c20df406285ad0e8a19d44a0802885e30d9c1a383630e1e5f62085c00f02161b0c2fd410b85fe0bec0078f090bf61e4c33a874505660bc40e789350692042c1a6837d06fe235c11a8443231a0cdc22d83571cae12ce27d84f9012207ec4cc445b940e5f5a221c6992d525d141ab830b31ca316217fc00f0bf61e4c33a874505660bc449a810b01650bee00782b305e2210c33c980b05a208b414581890692198449a837f02162fa446b42f1801e0b7c0c285bb023a510a162c00f058a0acc17897b901be1adc3bc42f1801e3c3408a82b305bf0614a4d918c85670acc08a82df03a228745ed89a30cea19dc2d642df801e0b143bd84d8858b5fa464242b383a22874007818517b6537c9738349069a0b7c15982c532210ace0e88a1d056628bca2e42df84de07440c283a1143a003cc058235058b19cc4d1811d28b9000612f837310261eec40c8f8313d6579455380011f1a035477f4297852e31b438a89f8852f44ac4cb912484db06440d28f2a83cf25f40f382de833f3b0c0cf826d03ce26a44d98605135909b685290e31a123cfa0f3c1a51ded067e0d28f5c818b04540c4802309a102c61d18a6d0c0a29ca010ccab32322b6a007c021001e03140cf85f7078e196c32e95cd19d60d0453080b1322a5a320cfc0c5001e02fc010819f2b62068c05e419f801e00840d180c5078e02fc329865b0cba172c32585d1017a1d740fb86c5136212141a58a61264a5a8cae680b0818b0084007865d033e079c1629887018a443401581d72c0618520f3c00f033e644c010865b0cba02a40f38a6104821b0c13680b1221a0becb46426d839616b439284f517b909060ad8057256213f42d641e78152015c136834b0b5a0574268419f8042003c0d180bd033e079cad88a61018216b20f3c021001e068c036419f8042003c32d81e7033e33ac1e68a6120aa50a4b4641e7801e00840d180bd0112010421486530b96046444981cb0b5a1c9477c818500da128c27a847f154a40141e28341068a1af491a92e112d6079c6fc860b02aa629421a957083cf4b84044804103d2079cc5284351d0902a636f86e70dc60364b0e8c2c8043003c36f80a900420d0412080bf29ee22ac39295b119d50906010834101520904007813f0dbe1b0c453872519d609e616295b08483003c01081f71c5a1b7c329865d0b9a17441209213267e0c443944241801e00840fb8341067e197432583cd05aa04fc2618d8e83ef194c3258c630d890086054800f0dbe00843c68e2d06cd070603d807918b5067e32e864b05aa0d146754021801e1b7c2e685d10042003c329864b0d8a5144a4640a9801e02a40e083410d8637840c6819f1c42621c6cf41c1801e649c05440d9a486385c0d38d808153003c05487930eba03641a0813e82df09ac1b440d9801e02a43c980bf078e1d7435e80d9001e1af407b86df0dc6172cabe89bd06d228fc8e883a7049e021c03495871afa56642d897a5022f128c21a40f7829605546f540d98dbe0d9c00b86df0dc6172c1e783fd137a0da4120823723a20e9c0448a3f08e210a475480690082561c24181632b32024408382692486416c06c81eb03ea07ec5c098a50c1503662e585cd0746509446f88db1132463c9c08c1123ca2b6a054c6530c96029e362945118c65232041c1d72ddd00be1b384c906c500a652585b6804f3d7c85a829f21d9003e041800f0e8a4aaa007c0d9005e003c3ba93e4801f00bc04180272bde003c06c8793078e1d6c8b08341068a00a490195ef0f2645840148dad257d00a60ec8dad005100be0138055001e0364041802f0eea1dec053875d02de0f32053c0d9005e1dec3ba8083004e57bc00788d906820d141d580a7016607542da878d221a56e40e040a7804e13942dc402f8106009caf7800f01b21e4c1e3875b22c20d042dd81d503b202a42db402987fa1c445ea96ed0b7a045c02c82ff1495009e4a0800f01b2009c1e38e2d0f261a5c90987752862198c922906500f2015c02c8075305616e435c8e05129a13d42d28d8f0ee5009e06c8083079a1e3406c80831442036405380b301060f343ae800f22c20d041a2802701ee16dc27a84430d86270c0ed982b0b6e190c0d8868b0d3e09e41784027801e036404183cd0eba45841a0812b068a029c3ad962d0d86075c8b0812b016616dc27a81f50c861af462c84df09f613e42f18e5d03ee1b842939581004e00a4017829717da02420fbcef9000a07da221cb870e02) (q (ReplayFast.packedGroup 6 0x1ac193c64b0ca61b12150d307053b0a741508d8280d7010c092872f069100860f7802080871b7c021806b0d821b0c7da42fb82a2052c6e340438b9a04942bd83ad0152172c021872d0f1e1e4400b82fb09ea0c9c58e8b1f162e2c8c33386ef0dfa38ba193c5b72b390bee17d80430f2242fa17fc0890852172c02995c7124d0ad603481fd0869010e17d81250906010c2e685cf0af64bf40548089008210a436f85cb0c961d8417f873302ca006c19f95b5217e128c15a80691da258840fe8cab16390bfe092857b0e5e01ac17f84a30b9a173c97e8345018a3b44044804100d258840aa8e8685ff010c3258761217e0bee02185cd0b9e04942bd92fd0e2602240208ecb1cca01a4029846905f61cb4ab692591cfd0bee0218ee480d704fc021c1250a421b7c021806b0d821b0c39942cf9dd239a47668ed71bb901ae03581250b2215ec3ae82cd8ace02a4162878f002d0b162e582c50b9a49f45b68b65169e2ddc2e186fb0dde4e2a162c8db11c21e743cf85c32fa10af616495b080d7010ca8780a90e261b7c3738e071bc23c6c7434043824a02a436f85cb0b9a173c39681650e5e0cfc15e8483003615ec2e292fd25c2010cae7872f067e1cb4010c65d0c960b5404484290b960082021c04300ae24c44948069260201ac2f88dde857b0494396872f0af6120c2e685cf25fa4b84103833f02ca006c2e280a900d23784710810f30c90ad6397833f0e5a02a404484290b9632ac5b142b38112172c6c58e2b19ee3a7a11dc5b907e616da0f9c65d0c96350488641ef811210a432585d104de5af2085cbf90111036671e89d31cb10316062860704b238a205dc053009a36d2054c125011210a436f86530cb61b9c37185cb0c9617342e885cf090607bc05480bb2bbe0454a2685210af60364396872b0d860d1c82696bd00f2021c01b95f31d26587454640d9824a07bc05480bb0a42136205dc0a903de04942908aa31b8a260c09281ef0b9a173c97e810701521484551949d094601a46e280590096022405d89950d820a6c06c80b303ea31fa06cd059259227c205dc1ef015204942908aa31b8a01e40508db3020e194c32e91b925fe0d0c0f940a9824a07bc04484290cb6192c2bd85210176132c06c810b0152505c0598061137e3b72085c0890b9a173c092857b25fa07bc29080bb047611a41a28341008201a4acc80f702161cac36182b504d20acc3d2883308650ad66ce81a71dc10ace0448429321e17540d38d82821707bc09280bb068203dc2e685cf0af64bf4acc80690112148411d8469068a1c4c36f8fb50d82543c0858e250c0e069c6c4423b9b22069c765410b811201043d3881b06f6396c3059306817707bc05d82b51d6502ee0f781250a421b7c371897905661e4409282b30e561cb40f78163090615ec29085cd0b9e4bf409480e102161e3c05992e1020e022402085b7047613d436180910176147485f824f053255b4167410b824a1cb4b77810b0b750ace0f781250a423c1a0f7c2b32b6e07bcad942b3827e0acc78a82b319d61c948818124856717342e781250af64bf42e893bf2b62008c01580bf17c50856885834a838709c41a3413d835a4b9a092c3810c1d042e3bd8a28818b181c72d402d9b26069474a4029801e00040628029005a042c0eb83a4805b072c166954a8053003c06286970e8e000402b95cd005253bc6778679014628ac9c882292dbe5b441aa802c82171d1c17d40298052117a062c001001e03140eb81cb074a000406281cb001e0b140858001018a04940a18001001e03140e5813d00ae0acc28d94a3005a0d1c160971e827b3fdc10a86490d5e1d8c6144125800203140a18001027a042c06281d50396075c00780b30566146ca5186e903f60d844ea81c30cea04943b141c38f26070c5388440827b000406281cb001e04f4a978c28827b0004062810b0286003c00080c5039630a433a80570692528c09e85b70a1a1a6405190ad2f15042e00080c50396003c162810b001e000406281cb0d8614b2085c001018a072c00781d703aa050c77c863f1e46117c29089a50a3602cca5186e903f626841b089e302b2097c15e90671dee00ec4f540c58002003c062874905f50316000800f018a042c162800f00020bee6d689730691042e08c8a7c818b061422f8f2302b6044c290851b1b5a5bbcb3b87451a0a22a2000c2fb0002031434b874705fe19dc051810b249a0adc518410b80020314007810b05fe19dc3a3832700aa3f34af793912dba12ec51681291fed0c9e062800102165eb4bdc42ff8d2e1d1c6f242fb818a1d1c34b8001020e5ad427a89410b71042e007810b2a961dd43bd92452e5a4634b41807514750b363a387750ef6596416f410b81421a5c3a39035069a5c4416682ba818b0314007810b058b1d143c98ea50322388a016c105068e0d24160812b249a1894016945282172504162800109d6042a162c00112820ace007823b00260c4c2db869909ea5ad211dcd0f0b6d0856082823b2d690496356810b820e130cb5a40c58002042c06288432e210316000810b1b7a003c1a48749014246fcae780c482170004ae79035001e5fa43c98c96818b14a45b381650d6500a66818f228003003c014852d0d86003c0148f2308be340c0078029000214b43c98745128216ec50c85b68003003c01480c5001e) (ReplayFast.packedGroup 6 0x24a449880090dd64e6c37a86050ace54fa00bc00700ee01d403c807b0042197400795df027a32ba004cce70042070402d80570b96173448a8937125224c4302943c800f001c00b898e800f01bc00480bf000e005c04484290b96192c2e880932b6201a4053875d00da0d0cb5e91d12b9239f4127802d120a006a053c06f064d024e290800680df00243258419001200842e5875d28a233140fb806f0dbe02fc2e889b11f5a0f1c2eb8cc080df02fcad8406d8cba192c16b8124803702240208ee91d063a8476a4009939e1974325801b05ae00241938007002e164401085cb0f261484036821906864744ae4835d005b577ca2695bb005901b632e864b05ae172c71382b32e0a1ef200dc021000e00241938793068a194c00b89cf0c96197416a90d280131af405386bd000e0d1401089cf00d207dca2885211cfa0224c8c8ed908de0362003c007003601bc361800900da0314a5d80a880df001cc89834b0216001a00dc0070b961744a29834d04f2001a004c02114fe01b2003c089008219742e5864b0126006c08b82d72b6e01a42008e2705660a742068adb001211c413485d51b06372c19481511016001cacd4009853a38ec6ef8d9d04b200240a8806f1b5d045e00d8093022e100405f89ce822f006c32e864b05a656c200dc09300361d7400b89cf00421b7c3c997f5023e430c08b411f823e08b409b419f8042570a09bc01b0eba00843c9811f067e005c36f85cd0ba216b403690a909a1047e00d875d0c96024c00b89cf0cba0b5401086df0f260f34bfa839d022f33ac2d684f508fe0b3a049c6bd003501ae0108aa080370c9c0108bd93209005e08f80170c9657740cf8017022e148400d806b03862844120992680d7006c09b92e1002e045c290811f06861b0c035834301260b620cfc017022e047c0f98347142202fc0cf85ac83e7005c36181170686047c00d81f300d756c403541f3822e0d0c08f82d91b8a0b320f7cad916360ebc5834117823e045c1a440c58212031208fc0170042003c00d811f06821484c8981c38d86008404484290b96564c6558b6e823f005cc89834b022f005c085c10900da0316241889a8127172c2e89453065e2e2414c835680371b0400bc0930036045c08f80bf0042172c2e68521026e56c4085806905fa005c0e195c91cfa03148e88e4d005a2b3c5908b1f163a1bcc93e866b0c0a5422016d5c900d2022402084292bbe00b4a2692ad18da382474f41c3811201042e58343040e389c24082b3081a0a7456795bf17ed047e329864b2b41045e04981170c96106208bc0bf0eba56c401085cb198a02fc2e889b1001e3eb2062c65d0c960b5c04480410852172c71380c505660a7456d930700a6571a049c01b0a42024c2c8811f022e572473e81370216070c0f995b100d207bc04480410b96031417f8e2705420aca0f9c64b2b92164432e82d303df08641ae41c3823e00840498117026e042c73e95c90036164404484290b9617441a381c3046a56c4c02824f00d2577c0168e4d0b5a513495684a31c120a5a0e1c08900820a6481b93bf1b8a027cae880bb0902566a08bc11f0126006c2c880210cba172c32585cd06da0d0c16981372b62081c713848105660a7456d811715c22b7c56e842d2735045e32e864b05a6172c71382b300d200b40d285ad02ae045c6ce411f8d7a024c329864b0d8a029e01081f703866412049c01b0a42006c0538137012600840078089068239f41a282ff018a01a46c784a318fd029e35e8093803600840078591064e33140fb83450a42514409b80c51c9a39f404485cb16462c749cd8ed91d0e234403495e5112220641ba401b8036024c05f85cb08821004ad895b71c4e0acc206829d159d024e00d875d004201b4329864b0346029a00dc01b069201b400d844302ca120c1a681ef04de306a00dc06d08861b7c00d80932c3a1c941b3409380da110c00d958725c20084007808900821b7c37386e30696068c15e806901ee566408f8a3501264bbc16284a30f4a2a6c05c8d811b0e36246bf840f2c49006e010800f064e561c329865d02ca0cfc1038e2d0f26120c0d18583003601a4b2285b32b6a0c3460085ad265607cc251818507fe0bec21a990a88870084036848718b609ac2e685cb0346587ca464441817e172c2e889b1069910060f7834886f70f54586433797260cda1aec0210b96173458f8b23163a4b5c59043579db238f472c806902ae274a19bcac7156a0ecc55b42cd9d46064471042c5849e5164ada41259d3602242e58ee91b36342471c40e18cba172c32582d5151e2b6a021ce651ca20b846dc4021870226f40108381008604942bf8349068e058c54a40a985b201ae04485cb1d463bc46cf8d091c7900860358089085200848668107024a010c166834902c6120c32587672b920d1c0548337137a0244127812901c215ec450865d075217342e792fd0ba2086c05d92e10e2601a43de82c4866f57240448429219a041c2418271120e0242166c1250ca6192c396872f0d8900860218125004244c2162c08900824ae473a402180861974325806b09860b5c092872d0e5e0082035c043024a159c054864b00d61cb4ae482cd0ece15ec3c7801716262c8c58d859f05890b3602188f1024a01ac04484290a4257d42c882cc80d73e54035852102490cd665d8f3480d7)))) (q (q (ReplayFast.packedGroup 6 0x310a2f8c00718ad178e0038c588baf001c51845d5800e30aa000c00700011746003871e8053001c01445cf800e2fba2e6c0071399172e0038a408b8b001c51045a9800e4322250c00709410a36003828c8b4b001c7f145a1800e3eaa163c007058d15a60038a868aa3001c677454d800e3f3a29ec0071c6114a6003931c8317001c0c54527800e422a28bc007245113ae003862889bb001cb1d44cb800e380a264c0072f150b2e00382ca898f001cba244bb800e398a259c00710290c3e003830e8607001c18144ab800e36b2243c007303d0aee00382ba8903001c4a0447f800e271223dc007314d116e003894a8887001ca514441800e28021d5c007075510e600396b4886b001c4b7442d800e467a20dc0071495106600392668803001cc3743ff800e5aa21d3c0072db90dd600396b6800b001c002435d800e5a82051c00701450d5e00384dc85e7001c1794329800e58ca193c00728b90c8e00388f8861b001c2a842ff800e4f9217dc00729790b66003947885a7001c92242cf800e54da166c00710a50b1600394ee857b001ca6942b5800e145a159c00728850a86003923a853b001c8ee429b800e153214bc0070a7909e600391c684d3001c3324257800e1ba2121c1692df5090649d805e847b001c9e44235b1362d4a111c3b90871083e003953c840f1dac93e86fb169d07de0b8841a83e710ec11a41c382da5ce464c41c18efa312a0ddc66f0cda2b420dccb7514ee2d0a0d1c96507fd05fe8e1817e833f1bd41b7860d0e3104fe37986eb230a5b5209ec13d077e131a09ecb8107822eca09bc115287104960b68d72823f05c4058411ba26e2e8a08bc0070e4d042e91c83fe81ef0d6cc1d83fc81c31bccc6040d981a648fc1f08afc81a72adc1ea8ab48183001cb1b40bf800e54d205ec3d907be2bf205dc00712e502c61d9847a81534adc84d40a789ea3f1a049c5950f0900560a580148113063c83940478766011a037c0fd12fd01b6370811a80d71a841214069a46e078200ac1bb0029010e07a80d2805b054448f402188d6286a00dc0552025004619191e28013165c5354007801200842e585cd0086001c49489370c0a24c2003c00900b200840e080890852001c37183a7217a14c400880430b9a172c058801b219a0a6c2518069005a016c0d481f5001e305200dc07500b6016401180890b9a006c06385a1095236146c885eb1261010e004805700d200840e0805b00b2001c04484291bfa3b3c0a580430946433414d89968087002401086e3000e0e9c85e85310022070403a80230112031c6ce80930952242a008c0210382016c970805700d201640258007011201046fb8e511d963b840a58257082a17ac6ff879a8013001c04484290022433400480210cba192c02183c31b8a01bc3b383a900d615145308e9b01821ef2035c06f0b9a004400385cf011210a403590cd00863714004848302c6041c048824f00da13d4b48847100d2128c02080a701ee265c6f98e131cf65892053d5990cba37141d480070c961d9c241810702c6024412780690686031421a82d302961ef46f6406f8b9a004400385cf011210a4010806b219a010c6e280090786120c0b181070122093c037806d09ea5a44301806909460d1417f8435056a05540a580a70a8a0d0474140a78112172c6f385d5163901be0cf806d800e01bcad7406b80d2001c04484290022433408380090906128c010804302c60f0c048824f00d63ba4ac385451d9e3c446fe406b80d2022400884a3001217342e786bd047a13d4743969102aa265c7684043800e04fa008c0210012001c008806b027e010c0448471008201a4049806d0952367c6cd86c32b0e4bbc0d182691b0e02ec6bd8d7f029606e475e92791b16103c1a08d88812700840d481a71b16003c6cd406b80220024003813f00d601a40038a3f00420f0c04480431b3a12a44848ef11dd21b0cac385451cd64b846fe84811f2d010e021851c80d7001c00886bd1aea42fa021c0bf217d0046004800700420224020842900d204fc0b180111dc211c402190cd09060f0c0838dc50a62024470b824f00d637dc027814b268224ca035c0070a8a3b72021c007001204fc0b180111dc2120c049806b0085024e00386c31dc9010e0038d950112002409f816300223b8423880690082399402183431cfe55b40aa809304ca39440288a15068a3a5a049c007027e172c32585d10b9e08d40948345147901ae0348007011210a40838c8f2aaa58c428e80911c2e13346dc8299049e08b40da946f321e088c71a4043800e0224214990f01c1004600380690042022402085cb0b9a29fc035848701263994b0f8d2d049e09c473f956d1ca205540288011260e20440538a8f05ba010c27a94c88023001c04484691d96561c1078d7120c236e40088df6814f001c72880511cca0224020930710220a6454794370085024e0108bbe80df001c010800f154501b659780211665006e01085cb0b9a289c5118605143d005e08681b92a9d002605e8007800e01dc03a802300f60084016801b017e002429085830b5646d45e485b12f49002600d80bf000e00b403a8023236a005c004401b800e006c016c0210382016c02b86df0dce172c2e684ab217a53c45268a4714921814774401b8036001c01193bf002d006e00385910042172c2e6893f126e) (q (ReplayFast.packedGroup 6 0x1fcc10f83410c8d229607c90c1012a58643df87fd29cd2286272845a887b098c21e489f81f203d47a294371f71226e29290ee91271334b09488d8a4621b63dc900a8c3f071c83c42d989be4c120e3d0ff038e58740d381651ce60b640e8829729f258b216cc1c70906069c0b28145005a23b416c8f4501425c440839665275a02444a38ac104de3e1216cc145005a2adc87e82d921fe4cfc7dc81c72c3a41040d38e730c3e1ed43e587b920160d041d583531e8d187e6e18abc86bf43bc291900a85b305141af82d88bcb3d1c55b435f838e069c0a2802d1ce6017c298835f20163b14820853f8a7e152c12b435f9ce60d0cab38523291217947c28b62838f43fc1af81c7208243f487c85c102ae069c0a2802d03a2073c7dc80f504061fac3e487b920160d047a38b1a86bf43f487c85c1028a0b660168abe838f43f487c85c1034e05140168e7305b214c418690f308d62afc87e90f90b82051401681c71f7203d443642d980be369a0d3c1a705b23cbc82e8265034d0b660d38145005a2adc132c1d121fd069e0a2802d1e262adc0d481451e2643b486b8155005a41043e7900b06ce0d8ca7c870f034e0d1485595f9002a205c14c87ed0402475c07896831e89069e87083470eca099430f98070f7a064e11991fe828b43f453c8193034e41e47a28dbd21fa064c83c8145037b41040d4c1cb21fd051653c90fd032641e40d490e106820d1485581a71e8a05141ce9034828b435c876801505325c42016c02d130e3e3c09dd33f21fd03be1a790c0805b00b487f408d81f203d47a2958b1f7100b60d8802d0a9e0d7c739813b05b100b60d8802d09ca2234b46402d81de43e444d81b12dde0d7c0a2808d1126057486b900b007a20540318fb901ea06f4876835b19be00b40f898a4913711bc23590ef21e61074b27402d807a06c440a927725761f3401648939ce629e413591b286bf046483c81b721da0d7c73982fa81df06c487f961d2c06151483c802b036a3ee427280ef111b447c2df40e981e213940744853ac3a43fa40ace7302ae05540a5815121f2435c820900b2dde0d642f8c53f04ad176e1668fb884eb39cc08384bf087109ae9df95b11802087633c85f080cb128c0c9816904ea09dc86b815504e242ac01f826b218201441278087019e03d42ed821d019a019210ec19304ea09dc86b815504e242ac13590c104160a6410e81291029087612782030fd61fcc10e481584ea39cc04380790b82609487c90ff0cf217c429185cf09be0a1c24e45db9f7241e404d900b0bb6164c7c440659e8a12a4877852321f217044bb80650fd243cc3dd841d001a3e44266949880cb11ac010966300ca41040d885312ddd1dc609d87110afa157a368c675083100260b88009072a1b4436c922b152e191431e982681bb2ccc65c83b101ba34043b888db0fca341a06eccb9071203723b8c3d50ee2490492e86911a2a33ec92f8c44902705c42cb95888c4f0ee41d98906817b02f458883df07a22c920cdc19b0c4e2aba171c1bd080e0b8c021480b8fc6409a400d1c131491f0e26f96908f4f4bb426e4785acaa23123bec1c909551b2636489ba8abb015c2ae477989d61bfc3b9c7030b75110628584408ebf16cc02f475baeea0d1a396c48908f508c611880388e1b003c3864727a35605cc1e989f31b9d15868d591730766512a247d1971659113e2d985b10722050c6718d291aa60e8ca7c83f518be113c6b783b326ee02b46b195231bb2305a227c3810e8a0a6c14b87910ac10e46359848f0b660e446b78d5319c60ecc2278b6a872316c41c88d1d1a4e32fc9ba8b3c8e4b378c7628e008723142c24787130b6612043c98391001e3a941d890e687235cfc46e888f0de62da45ab8b1b07660e449eb947d0b224e0c5b1448f8b6216cc37586b31a4e35446b78ce1091e2da2390c59510011c7e67f8cb303f62ca237ac00f05190aae46a87a111a22014155936108211ba634a88a523fa1b12008cae715de1b8c57d8af115ca011c57c801115d61d141ea839524561204576933d09ea2ba2367c50b0e06095a008c01115da2b943718afb15e2011c3598af880232b943718afb07aa2bc41ca922b008e2be4c3e80112a5e0eb436746e395e22b9445986e715de1ba43718aeb0922554455985b315da141457386f50e0316541d993330b0d1b8e57885590dc51ba637386e90deb1e3457c46e995de2bc457288b30b2a2b9c1d9875511920114c4a8ab28dcf2bc4bdc86e3aa2a2b9a36fc5051b9d1b3e2c88ae509d2546456584f529ee61dc5758afb15e61244347866b29151ace3a28480893f146c1a4428d80521accade849f2dee1b3c7fb91e90e0a0a3424083ab0f1e004a367c02911e216b224fc02911e216b435996310d9e00a424f91e91fee1c142d0838127de146452e873704523f1224fc49f00511ae635782688d6700a447885ad093e3c8a350c66f0ea51a7e37d92110a0a4b32332c0e116aa1bdc5be460b8362182c6b540998516026232ecf7d036a3fea092d3d51622049464d465b8c3e0da213cc67904f1194e1d39303253d192ec88834c8c930ecc47b4641927633322eac5d50a3918fe1d687628c534fe413e917c8c2b2a4c542460f89ee0c8a305d6ef194d0c2699583090605181e5ad896515dd059e0b68171173d001e003816681bf001c06f45f7800e) (ReplayFast.packedGroup 6 0x1f4c805810d0f2d03be0649079038e573c7a2809521fe0744876859121f2055c07580f5036239c473690e11e8e08040218c75162e2c643f582e505d2091c54d82a681d7032483c81bd019241e40a280eb21ae573c46240eb82960514064907901ea01340d880eb0a4243e4ae78f45034a43841a28a0f01de20643eb8373026a07ec29880b281df579444d40eb8362248480540c9819e06c40b4810f02b241040ee811101d6064406481a721c242ac86b800f04b63902075c159208206c4075821f0fc103ae0d881592082052c07a82650402080c088809b02f203ac087829721ae0d0487083af068642ac82081b101521f643fb945501dd0a5e0ac9041022205a406781dd021e03d40d88e7306da02a479787d7068a42ac50794af2cea1c4c2b790f9052e0f0a132c159208206c41324277829603d41fc9491047313342db415982b203ae08780eb02d2033c73990ed03b60b9c860836106aa435c0aa8f130472051428d8256847306c407a809b02d2033c0f081db01d643b417390c104721fa43dd80d5099a1fe486b8277028616dc3b483e684ef03d40878169019e076c07590ed05ce430411c87ed102e0e2c8708345141e0dca11cc1b106aa435c78981550401043e075809b02d203d40d8900b2212043c11c904111661f1c3e487dd0fd643fc0bc8eed03ae48b2132c7e90fa202a211cd00b0472392c3e94239836202a210fc7d5015103ae0d889af0f7e1f5407581cf815241020d3c191117d03ae075835b034e03ac4d787bb0fd205a407a80cf036207841b0835521ae3c4c0aa94cd040243840a2800f0a421cd20d3c0eb135e1eec3f4816901ea06c480591091dda069c1aa8f12834f0d6c075c0cf01d60fd4185415983ae43fa075d0c1135e1efc3fe89b721560044064c169221206441a290e08153052ca38408988260a92032c0eb00ca022483c80c906da093c0d88f1321fe072c6bb4065811241e413280c900ca43e40ac808920f20db41278f13038e1494877804108de43fc0e795cf00c62002045c48100bd0196044907901920db4045808f0362069c290900b00ca41040548583039314c43c240a9811241e4064836d034e148480580652082043412781b10e2602a4075c08904ca41e2054c36d1e2603aa032c08920f20194064836d010e07247248705015256b2075d041029a0de2044c08901d6019404784c3098a43f410f85c121f243fc26f854112a2118a10fc08901d612fc87780410986051410f8fb901ea018c064815500ca093c0d8805f2cc614c423792c521f21524820421f811203ac0328e732bde06a604f84b7074e0bd2044c0eb094605a4064836d03623d1404492f702aa083454d87eb23ae3c4c099c1d921fd02267dc80631e8a03ac25180650192093c0458155011208e4266867712a217d4877847108de440487c899b21fd03ae0328087011e140426f90fe80cb06c40478087049e032487980eb026641e40d48f4500ca087c7dc96a321fd087e07c803b02aa014c28084cd28de1efc3d489db043d01960d48f4501f200ec09980c902aa41e407590f3049e021c04781b121fa09dc7dc8501099a0224a3787bf29720194880427783523d1407c813320f24bdc06488a920820f9487f81d921d906a607581a921fa021c06696c9217d06a607585ad01d6021cb6480cc8267071c0d480eb21e6021ca4e8132843f11a487c851f21dd04ce82081b121fe0744099853321f2148480591b30f9d04ce0649041029a0db412790ed1e2638544af40eba1e604cc075821f035241e210fc1450192055487e84a306da093c0d8821f04ee170487f90f903ae3c4c4cb8fa106bd09de0d887b31e8a09dc13a90ee855b22a47dc427780a601042349662843f023487f40eb826643cc87f81b101920db42519041029a05140e39079043e3ee404381d91e262ab47a2809f09ca4b54075421fa082093c07a821f1266332c3e984cd1536265c10690ef1b563d1210fd0410222014c127853321f2265c877888d0a461f1c80587bb071a111ca37413389863d1425190f30192093c0aa80f9097a265c87740c9a1ae09dc10f82d904de42ac01f8087011e022c51290c100a2093c13a90ef1f0a0324aaa8c0109461314c3490fd12a21a6ca648fb901ea04ccb4882ad082614c42188a9f106643e43d2854902964102099d10121e645dc20a8613026610c2064d0d7043e09d40d884cd04de09dc7c290ef05b242ac01f8087011e022c51290c100a2440412784f50d3255fc064889f286e41e47dc946f0f7e213c44587a92c22185c0a5815721e61c4c8208e4921f109d66d5869904e90b66880847108da43bc8798dab083a3eca10fd0d704de42ac01f8087011e022c51290c100a209dc8808f45043e22ac87f81d103b241e47dc88d708e611c423690f921de43cc2a082d891af03e41278087011e1e6c11c87bb09463b4c2668500918b3d148d981a5117f0d0487048b3a99e402a455c14b114b0d44820421f9e8a09bc8558087011e022c51290c10416093c0d890ed114a3ee410f90411153075487f421f8362093c043808f0116289413b826f215643041058f4521da22947dc80f92202052c10f90f92bfe1f5c3f9d4710c8f41e40e790fe843f052c0968f4501f209dc8808087011e022c51290c104de093c10f91b32379087e855803f00a2148c87784710f4a))) (q (ReplayFast.packedGroup 6 0xf2c0c28d45210d02060468b9b01022afa046c67f17960e8c3798abf17565cd45c786912fda236c3ce808d17a2620c11e85ab17822ee489b8bc4811b199c1df84ee80cb2e0c0328b9b011a0e8c0578bd101922f2c06a8b8f157e0f04375874918422f34344861b09022f0206acb83157e1bcc2b28baa81932e0c55f80af17a20f041d1866f01922e3c3489614819319cc5c18abf015e2f441e083a30dd61a84464917311a2215c3378065173610642448a370192468499a8429095a2ee2064c61924fa2f32057c3a317062eac06480d5015e2e3a06ac6f3157e5fb446f9877100a5e345dc40c980ca2e6c5d58b83157e0eec3798bcb0cd602bc5c7827d06325fb48ba88df06da0f1c05dc8050eb502be03298b9173502360328b9b11462e0c5e8866f157e0f0451b80af1796023444a40af80ca2e6c05c80af178102e638180b18a160b4a057cabf146e2f4437799071789023655f88590072544c214821913722ee2032cabf00ca02065e88389146e35145e280b1175501961c48b830ed21d145d583ef090235145e2858d178101461f68782809b017c55f402d861a158a00bc0512699001e0329079000e43e40268e73002e4104a0b815f26da17c200bd0ff000e43e40168483010202ec290900b002e02bc7a280f9009a39cc450808d1f71005e0329079002e04ec7dc401780ca41e400390f9002e214c8204017815e3d1404a800721f202ec290900b0b2203e4040802d1ce239b428f80170f7237d487787c70ce212943dd80d5134e4a84443408d812a02e404687b48177019430f40af80ca41e40e380652b9e41e2040c06520f2001c87c81450a4246cc04090fe811b1f544154065809a39cc03280f901ea0232032c04d005a02ec0a28abf000e43e403280bb015e0f0c03080bb21fa00b402690ff015e16e427a8bb6815f02ec87e90ff000e43e4032852321de05140578fb90136013440a802d0a6215142a0904121e60444098948f082a11a43e98593268d02ee00390f90a420192057c00721f201347398483114243fa032d00b299e1f1c3dd87d100c902362ed8f4480cb001c87c802d009a39cc24190ff11423ee404d80d5099a16e42a281ce800f001c06480652b9e43f2032c0e90176402c87f808d015e00b402685c12bda229403240c9819203a605d80af069103267a290ff0176402c075802d267e3ee404a80e9019202bc075804d102a00b41a8835521da3d1c86082e7008503a602685311b4e043a05dc0af01d600b402680e920f203bc05d83431e5e2ada077c115009a50ea074c169000f013400380eb005a2b1487f808d01dd02ee1689198811b03e40748f44800f02bc07590ff005a013455f85e50ad62aec05d900b1d8a4104046813320f2001cae641339f420d4479740bb809a03ac0168abb0a162afc2e090fd015e179487090ff102a39cc25590410176044449987d30fa22a6c3ef87e902663d14074820101be3cba099c0f90336475a05dc04d20f20acc0c240af81d6013440a802d1ce602bc0998f45007603e405d8abf11d612ac562856b0ade410409a804d102a00b43eb87d124ee1fa4100836f0682435a05dd00b015e03ac87f802d009a2afc4758ac50ad615bc55d850b1d8a41042ab80bb299e13ac83c40bb82663d1407c803b01d643fc0268815005a39cc3e687c924ee1fac100836f0176435a099c133015e03ac2b3802d009a39cc55f8ac50b8243f4135848506824c4a099c0af01d6159c016804d157e2b142b58abb04ea4bc2074c04d01d102be87f804d026602bc074c0f51f72027c07441339e8a03e4057c0af01df013401680eb1ce603bc55d865725ea142c08b40ef809a41e487f8e730a6203bc80584ab021f410429994a121e503be87f802d009a533c3e387bb0b721334272946f1f7102be87f8567009a39cc3bc8185023a1c8c1cf80af057903ae87f8567009a03ac7a292f7118a0694870800f2d261de2075c14521fe159c739808120f244240c890e1001e09ac24283410e710206026943b1b7a047480581a121c201fe3bc800e80cb3d1c5d5404d809a3ee4323804d1f72040c0408f4501f203bc54d806521f203ac820814b009e06c4088818f041a128c02e90f308d6581c3eb87d10fd243fc10081d909ca3d1cc1291010f9e01fc8058345215502060268fb9010214c403290f901d6410487f853321e657ac87780ef10660174b33808989460222040c04d1f7258c404087db10e2019487c80eb2082052c13a84c321de43f423785c10ae503be3e9808181d641040a5804d1f7206c43f9406581d641040268fb900ca06c452f816302ca402c86b810d01de3c4c41587d90fa61f4440d87c90fd2564404098ff21564384a308f4481df01340998fb881d7013415640c99d8a4102026c0c920f206f40649079038e0134290900b01d62f7a026c0c920f243fc0e8804d0a62072c82080eb01ea06c40778f47195103be0268531019241e487f81cb208203ac07a81b11952032483c90ff03a2072c82080eb03623c4c1a09000809b032483c81c72b9e3d1404a90ff039641040e890f902ae03ac0d880ef009a31d4b208f130f7e0d043e5886c809b03bc0649079038e573c7a28095007643fc0e890ed0396410487c815701d6013403281b1099a16dc88f86e725220b9c8e490c121e60934299820914522d3c09a8341089a) (q (ReplayFast.packedGroup 6 0x2a7418dc3c907510ba694685c28097015402b804a85a346a43b542c3850a0cbc34d92fe85671becbef4221844252544db423989ea2552025c1dd194e256a00dc2d10096006c478893e809708e402588ff07d60fa447682b325ce0ce2159c239009623fc1f582d105124b9c1d4404b85a2241c00d893f0712012c1d788f3280252d415982c3120e24dc4a286f304720fd400897ed11b6487c00d893f0e8a248c174890b0902245499e891a85d3006c2d5893e8587006c49f82d1047201641fe97ab0585012e1c482d10472006c49f80250046015402b804b128a0fe41fb88ed0302411419c877b2801012e1c4893705a2241c11c83cf003624fc3a288e50096015402b87690de60ba41b683530802140c1b9801107fa1a4414197ed290e45d40d888390eda236c36688f3082222ec90f89810e322aa4a5a831b063a11cc2c880df16621e6c48d8fef1eee4c5ca61437385a208e4012802300aa015c1fa88ed03020d7e40587e318150ba611c82e911f60fd447696db12350ba6379890705a2006c49f805900ae5fb446d921f17aa2454a97890b12364cf449142d1920e08e41e7801b127e016402a8057075a0b4417488ff07f20fd44a280110d220c3449b86f32fda521c08088df11ba1b640b483cb100e21940ee88f3251245d41b68bd5124609dc9e2891485d30fac11c42d18472009401191b711da006c49f805500ae0b4449b835f05d223fc47683ad0472016c4a283fd22e224c437c86892696246a1afc239003624fc1e483e9067323cc483807500aa015c03c801106720c645dd430d80b2015c17ac70507020da2174c78b1af10b4602b88ed00aa329c11c82d1128a1dec6bc42d1803624fc47683c711fe0eb411c83cf284a236c8c788cd123508e611c80250046062402a80571c0a60ac4764239920e08e4476970b305605a448d82d10b220ba449b82f525b2251217ac2f512221a3c40e922b11c21dac37d893b12290ba617489450de60bd42f9891085eb016441685b1002234ac48a42ef8d1e207a174d7030b6616d44988923122a244437e856b21610b4600d962f127d08e602a805705ca381200dc23900aa015c00d82d111d9006e00d8945124608e402a805705b20774b85893102d20f3c37c93c712350b469738ca684730b44476892305de2444174823885df006c4a282d9126249f417788da8473006c11c42e98036251449d891b11fe189c95442d180b6016417482d112610ba600d8945124649f446d82e905df13d4485977912350ba600d81b10b790b960d892e685b3016c02c82d18d2a51a200dc74b05a20b6400d83f930550b663a5989505a1006e3a5892305a25c0c498801b122a1bf42da81d11236244496c859508a224dc2b58dd285a323b4973805500ae0b4200dc0250046015402b801b11da060c168ce051af2329c3c78e2c8037009401181b113ce16cc0c4801a85670094011805500ae0acc0c088ed1c0a1dec65342bd8d1e28e2159c07700ea015402b807900f632bcbd642ad8cde23dc00842a7a6f21d5a14bc4910d9a1b6438042758dfe1e2c39a42658dfe1e2c3984247a056091c1dc83bf18f1091e67983b11959087e99e8741091a09f4c1742099afa0c4c19c41f78b26524a0f7c56b2e95073e2b585c2838f1bb45b841bd8b2a1d420d3c285065e4fb441d929c8343100cb4d419ba64216642244191904a237ca394159866e512c55b4145893600ac04c852682772c9458c96db15f904ce22085bc81d72c9458c8afd130a2c4a028c0eb2d9201445838ad9050207bc58d86b3009a0f4c02f8b4b01d64c945ab8d4519622cb2028c6b300be03ac099805116d504ce0758fbf16361acc5ab80eb00be1da42dd848d283e2b643388b4b009a0f6c8a686fb1dd61cf409941358cea1d82099c3e915e103be1c880ee81d71d1404580ea823f21e446f883c81df24ec58340eb8f1a01940758b570e8a2dac077952f165a123408f8d45160e4fdc57a84811695047e58d80650f2203ac5ab80ef2a5e2cb45b583a31b465fa446d8591243e4c7c282810f847a2d2a077cb6b075a1d74b6d8c67160d03ae3c8878d00ca0e8c0c2816916ae2dac37980ef01d6303a077c591181d03ae3ae85ab165a1234613939e81d3160425d40d5a42a182a064cca70956197205cd087034206947fd8f29095602e2040cdb7010102e61668ca6810355340148c4900ca07a46698bf720b635140c28745196e02d404086871e5219d4264408da50a1d4a040c59b03ed01960328bd301025a6c1d18bab011a2e0c34b8abf0e165cec9278577171e2e6c5e8866f0dd62304c554081811a01945e98747157e258401486ff0f1e178405c88f117a202043d38a8c817301945e98abf00521e3c34b80b928122e6a05cc06517a62afc014878f011a0e241e68061015f15a428a8c18811b01945e9870b178a2afc046802907462eac0328bd30d2e15dc3c48bd1146e0efca1788c9235601945e98697157e0fdc9278b8f05de2e6a046cbab011a2f145e0806517a625842f08bcb2d362afc2dc80af17a20efc377934509ea2ee2057c0651b6e2f4a046c06517a602046db8bd0810301945e98bc52d3614c45de849112c217845e592d9079e2afc33389e1047a2e6a032cabf00ca02041028bd1146e2f145d5811f099e2e6c05c8bc08103019455f808d173602045d583b10052) (ReplayFast.packedGroup 6 0x164c8c044478d9a1b1c1d79368886f0fd40a1941a880724ec05d44018cb2194408182a0839f057c16c40e98af603a20acc431002102ee05d8ac7080223248d59173039e2b242018159156910c634898ba880702ec56381cf15921004464917308060044c618ab6880702ec56381cf15921004464917324fa100a18dc2890635100e6108ac2817702ec55883cb2d92100c14285cb27d9100e05d8ab1079613a4201841f1581100e0088403156a0a0c0e780bb15625b243c88ab715922b1437997ed11be1a442e380bb15620f2ca978ab9157a19a4495440381762ac4b648791156e073c5648ac50de60044bf688db243e01943a292e31572120455d933d1579034ea0884ab29f102ee2018ab700ca1d140e78ac901760eb44788481158a2aec332856b106102ee0698ab90ce22adc0328745039e2b242188ab5078e62e4478848100221994bf6831904fa45d446f836d017510c60698ab9156e1d140e78ac908621a245618dc90a06221455e44318502034c55c8671039e2b2455b83d52916123455e40d3839e2b2420192e301a61d1403285ab00c261dc56284811576509446e8865111e2af48f892df088a180cc099338880710c455c8403158210dc3c8855a886f10c436581cf15922b1421b86910d120044bcc8ac2886f2ae40e78ac9157a3edc98f91a73121100e0e78ac90dda2b1443f806115861a242014431b0ee2b0437695171589100e2c88745039e2b243768ac50d9e2af45488aba88032adc2008ab908062ac421888ae88072adc2008ab90cda100c55a988f0863166455e440388022ae433f8ac10dde34e455e440180ca2adc7f388af273610020e7cab7028b073c0a28ac7077a0cdcbb38ab085fb0e3416941cf957a019417e8145158e16543c78ac5285e234c3cf82c5039e142c55d42a78ad60a9a17ec2fd09ea100a20dc3192eae4a22201d52d05fa01940a28ac7156e16bc55d8abd1572400c9978337077a1bbc558867f158106ae2ca86eb03550bf622082fc88032b048cb8ab087df103c7cf42fd8b7254b20a2c70b00ca1e34a7b8591264a2ae455e86b315764cf49308883028a09a40e78ac4828b1e34a7b86970f021acc2dc8747028a095c28a84f909f60fba132c78d04ca1ccc06282fc828b2b04032878d157a4c9455c86b315764cf443b888f10ca2b148f886ed25be111430188b72671000600081448133000404c417f800205fa062c00101890fbe00084d287cf000431243bb800216a21d3c00109390e36000906487170004c16421b8002086a1c1c0010705004e000801286f30004268418b8002062a1b9c00125650d9600092b0863b0004473430d800210da172c00112010b6600089fa858700044a342698002178211cc0010835071e0008a44831300044114181800228f2048c001147501ee0008a2e80f300045164077800228aa01bc001006d01d6000809080ab0004aa5878f11ea00a43a3877b0eea0b4c33b80550312140cb96878d0d2e071c8c6835d04d2484c1d685b90912126c5178169039612841b2836b00ea1b8c11b824901be01ec37b807700f22c5203bc1810d2601dc2f78b58838f000451d82d28313000451d835d00be16e20c0c6f715ea21dc432888f105e47c403b8445116e180c96f84d7038d01ee5ae8b6f16f601ec56f40df920615ac5ae8b6f16f601ee5a1866b139501d65a48b5300ea2ce203ccad3168a2d0459f86050d9101de5bb8b5b00eb2ff4a95405580020b4c34b874713ce0154463405b8332486202cc3c30ffd015e96c800f0f0d0156289804b87fe060a012d5890b16123438f40238c2a325a00dc3ab0691000606f801b004a008c02b805500ea060c02d804b09ea000400d970b079e07ec4f4928f13b1012e02a8023004a060c025805900ee4ff492585b680ef015400d8023004a060cb8581fb00aa0f3c03b807502d2037c4f4860113b901de00d80df0b46167452c407580962a0400d81fb1425016e02a805b00be0094011893b0311016e97380558036015402b805b03ba0006186800080b7006c02a805700b608e40c0805500b225d402580df003601dc03a807900f625b44a6896912a632d42ce895c8473015c02a804b0472329c4c185ba84730dcc00d405b8036015402b830d00b606060008ca680b70b6402580df003601dc03a807900f625b44b3894f12d21a241dc86eb00b62534161980d1291016e00d83df050626344ae404b8036015402b804b00b600043c78d7905ca016e025801b00ae00043c797b906e5012ebdf855d2d365c0c02d805500ae06040ee8ca7009601944b389690ad645544ab823903de25720c0c07700ea0094011805500ae01e403d8183205232ba059c0b300c9037e06f801b141607ec53d40df804a037c011831d0302015402b838b06f21e446bc438b80360c741b943798036009406f8023063a060402a80570002329c1b9d05912a50c7600d80df0cea01dc03a805500ae01e403d8caf063a01843b3800f03b90c762d5801b00aa01d403b807901be01ec657805703ba0c74186800e86731a5c134431d8036015402b828d03b9037e00d805701be0f1c478800107d65c2a06fc0df25ce0c7206fc339078e23c400d80290cea4eac1e3807500361d14012802300aa015c03c818308be0ea465380df09ee102c4a94339878e4b9c1d2431d80ee01d403c807b0bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x2c1a247c4cb137502c6172801107762c1c1478ad91636068c1f892d924260e8c0b489bb1192498424780b11695123e5ab82e50022068c9988af50e5a2cb21ddcb1b00a25f8456c8b57009a068c1c483d302e60f3445c928b11aa26ec1d1804d03620e240c28b5702e65b6c844878f16d50b961dd82e5160e2c6c02683d7091e2dac34881a307461bac37997c515b20a2418a88df10ba1d245ab920b165a0d749dc8b3c87770b94583848f16d61a44026874916360b740d8805103462d5c8d788db24161b3c3ce8b2d0b7619dca898b6325ba4e6c1d684b10b22537ca32921b002613d41dd9349282e0004c4e448f891e2d2c58d81a305ca2c1c028976700aa5f84596819b16ad123e1728b0701631c2405842e585ca110458d81a3076601345b596db16ad0b9658d81a305ca2dac34886491472199c3368ad9091e2d8a172cb1b03460ecc1c4804d0362014406186ff0f1e1d1c60c83810cf64ba43d3801b07560da452a91cc81df468411582e4809b2c6c2b48b0701de019402685650b622cf43af8b6b16ae068c9a18561244e232459692dd272d15a6032893b009903be032804d0aca03bc1d14565809a019449d856900222c1c2b28b6b009a019458d83d507ea3ac424045698ad20e8c026887b00c915a62b28b6b160e0f7c5ab804d00ca01440d187130dd61bcc18a850b1b821c443b8814311ba236c56c855f111e1e742b385790e2e34e41b28603165a10b432a98808acb6254032455d80ca07ec05d44d58922141438044bb8b2e22d2224c4311052606a211c2c507da02448c6441782d2144a0d1c05116d10516a5b84ba81a33724a5b9171086e12e421196d6819f15ac37586f70e2614c406783ad01a2233c432888f25be180c0a299030e1e59fc22291f116c105162b586f70a62033c1d680d1119e223c37592df0c06051499a8b36828b15ac29886f7019e0eb48018b6081a33954a1740cf8e961c4c3c98b250dd6033cc2c83bd15c619fc5b980d10e3622f43ce8e5527350346a32972d0e922c941b684090692001c3be92632e365abc05d85bb3139033e3a587130f2644cc067836d07860d22067d1330e2623f488340c3808a01341d18b1b0dd6030c56c8281271e23248d5927f16ad030e58d86eb07a62d5c9a286df165a2324061404581a22d4c5818b170766033c5aa8697008a2d443c782692f762d3405d92dd11921c9c5a4404581a22d4c5818b170766033c5aa8b4b16921654a1788c9008a140c1624045a4c20ecc2ca80450aba0512068c0cf16aa2c5c58181a30022034459c8559017607c45a541a3819e1eac5aa40cf819e068c057c0610f2202ba0d1cb5316062c5c20b8b4a823f02b400840cf96a21354067871f2a5e15a41e58ad4819f2d2c0d18b0309aa2d24389873f091a261405d80cf1672047c2248ad5002219c414084b9169e1724344917d24f9068e2bb81a2889311242b28ad48aef4b8c26acb4b16922d4c58b84d50ab5068e38f80cf03462ce226ac5950de61bac9e58169162e011c58196fb00221a441ec97c528ca2b520d1cb4909aa2d4c905927d31222d3c34881a289ab2d245a58593091a2c5c2bb80bb0a2605a4705869109a915de5a48b4b09460f6c6d1839511be48ac38f80cf16922d2c26981690aee144c2ad8b168aef4cec36a8b390e262c0c6f880bb023e2b543388449050224ac26ac0110d1212e45a7411f96721b5c2b28010819f2d245a58593091a1da4266868f2e7e0bbc08f92270b6e236c0b4885d09aa2d4c90f80cf036a1d1499d80bb0a06078406081dc8ad32d2458b873f2a5e0eb41e38b0307aa0644140863b30ee2d3433584f516721a3cbce456581c213a41e58b172fda237c46d921f0b562d245a5871f09a6123420f8169169a5c8cc298b0288932d2c5a48b1701c20f642b28b4d30ee112438f456596721a44070876b11be09f42e3866b169224ac27a871e81a32c5c34b878d0cea36dc56a863f01a25eec0a240d1962e0c640688b488ac730940bf455d8ab22d2498b8b38882f011c5a4419f878e5c6204ed2dd119246acbac88cf111e234444886ef07a2199c04682830d1a18140cf89d71e665ba404e84170fe115261978285301d151624984950f29083e1f6820e8a270f1c92b44eb8a1e095a107c38d041d125e86c877b21bd11fe24b847e89a7164c012448bae76447c3c684d32f3e122c28984ea89a7447c24584eb09a616d43c68513973e07c463d44d3a23e122c28984eb0f56134c64945138f1e1e3465644eba23e122c3c68ca28917122c28987470902322a245c48b03e213aa245c5452f3e447c3c7859f0cda2e749de88d11192215c930973b0b5e2e545cc848b0b162a6405d45458a263224246911f0f1e32449de88c924c2234442b859f0cda162c2a28c8330922c0a2a2c51318de15640f88b968a27151428981fb0a91156e0f880ba8a93151488f84d70f1e2c322a2cb070d6a149e014973a8a27144c88f878f18f1144e26b8c7289d707ac57e44d78dd615ac9bd44d39932321c2c9887289a31b6429b44cf8b2a1d32265d2011b4512fe38480290aed08fe1e792d8842f08fc10b44bb96160f5458f4121a42a35ac09080c8893b0e242aa8b91093912b62aa8b8b09391296143904e89430d3c1a3449d8aaa2e345da42f187fa0bc224dd74707f9117e1be822d068d113608184ca8893) (q (ReplayFast.packedGroup 6 0x405c7528017032d008600e8023227a4cfc0069835003a405c00687cf20a1007e5a985952b2d00760398531227a007c00e800d20a2052c02781070106449c0208021012a44cc0b185410af201d4896824f132e1e6c25187d1191e2a22041c0730106007489e85230a4a36ac89991390b621704032409588de11a48998541225901ce89e80952266058c291912700e611c4234913f133644b2039c0952266058c00e8107090601d41278523224e010489e801f001a41440a5804f0f5201cc3df8837012e128cb36842f225a104cb114097812a44cc241913d003e007400690512c62323caaa8fc91126422204ac083227a00742b38021224e149489c80130b8201942da8daa8107007489e800d20a23a940d9983506524222010d13d003e007404a90e1020a008404b910702c20b0c89f825d0105007e07a8fc909ca007a04bc01d020a3a94131825b04aa44fc85990cb0582084417c84b323a1025607e802104be02548834021803a44f400690510296013c75295e50fae00842e091392b9e42241358111036611dcb03912c80430034828814b009e579443787ef08de0104010819b225a06c44879834812b0964041c3432165007689e800d20a2052c0278f57007603e404185210a4a146c899912708de0254844852d022206cc04b80fb021e001c1f79107003a44b4b0387d30fae1f4454d95e50fd202dc18f8200803b001c8e4801d04c2094c89f85f92195007600690511d4a00741938f46821f03ec041852122661494893846f1eae03e489e800d20a2052c0278109021e14cc89684df08ee1b0422e838b0a0244fc20991070946098c721410f81f63d5c04a9089012e003482881b3022214b449987d30fbe05e41c4804481f73a9424040958106148429291272266146c7ab913d001a41440a58ea5026e3f24c1a8095021e056c0a780bb03a2448417190e10d8203ec0a8410f801a414426f9685021d056e16288ca829f44f404185211d4a053c0a8c29b2259053e0068445241e1c0c014410f899a137cb2087c52259020e89c84d901061d9489e800d1d4a058c2918519224e120c08781b1114260d2087d13909063d5c25484d9001a414408790890222025c10687b50f621f5442287dd126659b40bd8531225a029c708410f89063a9499f8fc92ce61ed4422966d225a1504a5591c8810744cc2e0804c801b003489e406381f209e47ab40438906116a00fcea501fa03e407a90e11eae3f24b1894c9096e1314179401784d60652006c15b04060adc16c80432266170489c800d00c64b3c1a8908922420c04087815d02ae3f2404d82e321c2007c0c49127227e01041dd87b70f7e005c1334063808644cc0ab820302b6441c041814f211205440eb81d52242018c7e489910136080417187ed21c21b0489f97ff0e7227fcb4041518106056c05d414f85b2010c89985c122720adc0ad8ea50396053a041c2d9008644cc2e09139056e056c75281b10106053eae7933f1eae24642dc85bb029e0d6c27185fd0d76062a041c2b703625bbc16c81f1008644cc2e09139001a056c7529089036a3f24ac585a51eae24141c1404382b63a940af961d2112010c0ea95fb017606dc0f64043ac3a42240ad8fc90136020c80b815100860d4489082e3018a4382021d61d21123f240da815f02b6010c89081d701750eee1738266821f075405d4083ac3a42240af82b702b63a94b7780831ab206c48908fc9086a010e04d91071322055402182e305ce438408790ca860306dc1804383a266441c80b8157000e053c12f8aa7267e1f34a4f908886030d4489042d982b6013215bc54f0aae3a9412b420381f203d47ab958b1f9107b6060912082b707b475284ab039643d40ad41ed950a17ec0e5925282b73064014414f9f92018c8838f2f000e053c0d881b5306a44f484481192c0644cc0f690cb040644b4b3b815b0691080e170803b04be055407e846b102107b60038155012a0b8c1ad9120829f001c12f815501fa49d4100400d88de11cc2358203224e44fc896913d097a00343e186c12eed03ee0a78533224e44fc236803b009e03ec87082d90866177c42088371096115c0f685e90bd6183426690cb056e01ca16cc04f227e449c299814f08da00ec16c884b10d615d430880f90f350b6607d90e108da00ec22b81ed0bd217ac3028609099a432ca1082b7abd203cc7e440fb88da00ec07d82610f4a1e6ca108833109610cc302845684f33a9407e80f521c23f24b1895ef0d0a12dc15b835705e65322133c3552195080e235846f225a1074893417f82fa07440bf41f382ca0e0c2c141a384260ae44d84035806a07ca0cdc573040614c4059401f84e611f4084801e821f099c16c40c380ca2ea42ca8bb281630f6c1eb83d318be50a4652405199c60f8c1f08c35285231ca026c1a3009a2c6c172801116ae014405883a301862dac6d188db231e1e74a029735160d030e172801100a201340d8874701860fc432940c38e8e02c458d81a3160e4d0c24080c281630b9400880b10d6a2daa058cb57163601340d180b1160e4d0cb6d40b1821e014417280110d3609e424481a316ae013458d82852dfa141446d920b243e1e74596858f2a2605a45b198d9075101465ab8b1b009a01440d18ad92fc202c45b5848f07460eec5a596fd0336236c59695130f3a0c021ddc3bb047a) (ReplayFast.packedGroup 6 0x320adc15d02b6036c2c88161160a2b5c11e80bf1692024437d8189247a1a3cbcb8b3a83130ef458c416182c20574026815b047a0624a898bfd258e2ce47308b3e8313062c0ae416182c200440ad80db0b222b346ec817882c301340ad80db02c22b3433792c702f313d4580416182ba056c1478591047a02fcb8d83ad2446059cbcb8b3882bb056c06d804d0b2205843378189002205749638179161a2d0c3a4828f06b905e633792c70de61bacc2f817927961a240b494291602244c022415d831200445828b5d07d21bcc37593cf119e232444791732de205720c4c691031205e45ae41898d2205e458681890d8e62bc91e41898d2205e4c8393cf16a2232449d917327ea02ea0bcc6eb1bae62420b0cad715be2b3437986eb30be461490b8ad502d224eca11942901762ff45f9801082b7036c2d58591161e2d7c0b0817902b62dec379847b09125db49cf415b8b56036c587815b02f316ac06d8b0f16be16440b0801102f22dec0c48b5331362d140c5c0bf01225e5a0c4c5ab01b608f458741798d2216ac5878b5f009a16443a4814b09022d4a0a5c6f3072a21a428282b326ce15ac24a8537029604444cf817928da1f820b0c5ab01b62c3c026859102c22dec0c5801103121a445a998910ad646a20c5c5ab02c22dec1e780db161e1d245af8591051e0d745a2921302d20bba0c4c01107c6100a0b0c5ab01b62c3c2d5815b00220f64591415b8cee1d242d58b5f0b2211fc5a286cf0469036e02685ab02b62d7c5708281127224f41c487690b22128c0b0818901b60e540c888db245620148c781cd072605d436c833b0b0e151431b87b131a2591c1578219079a00349f78792831316ac0ad83d5164505862d583890f79056e0ad859102c2013463080bb008e056c1c485ab0b221ef41c48167008a0624464917308620044c468b148313511c0bdc4f515a5059e37d8505271223243ab86330c6e4d9a0b0cad716760edc1569447119245cc4c480bb0972057693e8b5a82b716ac2c8815b15ae0af458c415b87121ef491141518b2a0a5c9db414f8ab202ea085c70b0215053634784510d3d020604b80808293017c040413f86f62df2099c705026504de1938348826730641d58c6481db03b434c82a082631bbc4264123820e0b0a089c4a309a5043e3a385d4821b18fc3de40d98ed20362082c4f50a5103fe0e08dfa802f042400b40fb8dda4a6207cc6ff04c903d63b484ac8153167409f40a78e92249204dc4992a15025e220805e812b19842004089850e085a041c74909d501ce0d980a880df142c3b840638e0a2f5a02cc2bb0aa1010e2bf858100e900863a386ce802b1bcc1ef832b2869000e0018e191b76365c8f48ddb036a1d243a28c4b254a0d0441040038006005404f9661002a000c76f82cc802b00540ea91ef000600540ea80211ad6044ca3095ef2c621a1407f85170352453c10d4021800647a4166802103aa3fe2010c003002a47a41664015802a53e401481de802b000cb1895ef00b2532402186850a2e0054001802103b23fe202cc003002a0fd401040438006005401081d923dd00861e795ef05320b34af0880f0e921d1c16e8305024a007472981c1077e3a64a308e3704a23a3c110401d8386007200ac0031c32010c166400380420054001804383b2426200ac02100063c8c84c81d529f2003a001c02111b23864255902d1e4e3c8c1a2834120d641f4001804300b21a2c14f8015211a0c14995405985ee4a8a021c02100b1000e01088d91e460d0483e834520d638642558003212a010c02cc4e52131010e70c8042800740b4836825b1e4e03e40a5804f0076000c99582dd136e1ebc3cd846700b1000e79380f9205a1334001909309da426202cce1908b5008646c8f23068201cc8f6802100c6016446c8d9700de483c0ec84ed026501ce79191ed001e00840ec806300b251ac39a406f83a612aa031c0211e4647b40ec800f0efe1dca02cc6431b2e008446c85190756148c060806302220534037808300e6105423480590a62150c87581310fa61f5c41988512cda114c25184cd2491016646c85231b2e0eac11780588107120c2a380a700b901ce0c78f6280d7139c181840106ad008601088d91e460d1403583410c86096c039806303aa47b2039c1b1025a0444b3a81df0e26003a010c8d91e460d04321834500d6096c6cb84ab20a6018c4da8405004101be0c78f6080d7063c7984063831e3c62010c111029a38544f6401d82ce2f1a00bc6b1087212dc163400d802e0034828801d202e60d401187ce802f44f400b912d004244cc00690510a664cfc844801d202e0034828802300d5005e00e9017001a414400b8063267e4224035c1b31d89018e00b84ed004244cc0069051003a405c08681490a6257ac89381230f9a211c08184772cce02242804017a67e11dc00b404183d200f60f8804c804300848448483002e007489e800d20a206cc05d8063007a441c1f2912103b23f240df9016807b120c0108017003a44f40319089001a41440d99017021a05240b280c51c9e001c397913f007a041c0818f571ffe3f246fa81231f421f1c18c87bb135d00f6130800d20a206cc05d801d202e04340a4803d009e289403a90cb04de01bc8599121041607647e4809b2b560b843df801129721e64035912d08261f0a00bd089003a))) (q (ReplayFast.packedGroup 6 0x198c14a8293063906de3828749075506d613986f083670df41bf807483531a44344801101a22c7a0a0c7930f7a003209ec3cd0019046e0988b36821f0c2c538801081f3157402b40c382da02e2045c1eb00ad01fe02b807f0e8a022a03fc0570746025c3c9824119a6338c67086eb00fe0cd465b9907244e4cdc6648cbf119262348b98c351a1a0c5203fcc7319c6338403f8c3507ea030c8ca8b1b00be0ee4901833f0019030e6708c730dd6336c3338223163501fe37583df0506263417240578176030c02b807f1752043c07c8ba731362e9409e8475175e13d4344811a827b03e45d38ba900ae043c061879100ca2ecc09e816681f32ea402b810f0176030c285870302821e445d981a924461e8c07c8ba48283043c08bc50b25ea195c3268116821f015c5d880c30ed201fc5d4810f174e617c5d980650b76136c8af85ab03de2e8a087c05717621bcc0618ba90d662ecc37593cb047a03fa07cd28724fa2eba061c0bb1752165c0324057976a1d1c03f80c317661e34a7b986d264a043c05d805720ba1fd428d814101f2045c13a414181862ecc3c680bb00fe4c94087986d00ae417452d84bf09b5030e3a381b500ca2ea429880c3174606840d98bb081872ea49988bb1265e09a43778bac80ff019403f80c317662ea40db8bb5017604f40b392a90f462e9c5d2927d0af6142c5d78029028104f605d8337027a5194b968169079e4dba03fcba9036e2ed43a2807f0b5654bc0308bb10176165c01481bf21320bbc0c2839f06ba2e920dfc16918ce03fa03fc1b7176a2e8c2b38ba90b2601fc3c88bb112b22e9434c86750e8a02ec01481bf038247b44f7804b822a012a0e0c07f0f2206dc0df8bb51746159c5d48593176225645d284e929b906fe03f8791017600a43ae85210bee25ea03fc6750e8a120caaf876101761454290826b262a01fc3fa41b7836e1e34a7b986d264a148405d810f0fea417402b41b797522ecc0db8bad04d22ec40df8ba7036706cc30181aa837f06dc5d68bb30ace2ea42be9789174613fc1f341b781862ecc2b38ba926f231da0dacba70a161c2412b41b3975206ac9988ba3266a2eb463b8605119e2ebc43298f9116d06a616983368337072402f419785220c3c1ba83108323155424e8ba0831b16b4009418b9f7a41142048f7282f702ec0c28ca682bb1d1c19c40c9836236fc05c818d0191056e65380ba82a3056c5718131015a53dc57084f515a605441348adf009a05742208ad482a304c45698491015a056c57194f715c22b6c3778bfd009a165463b952511922b54930858b02d2062ca1681511599056e0ad8adb02f661dc570417b815a056c56d84f515a6544c56f86f330ce2b7499a86030dd65cfc53b88dd15aa223c285938282b702b409885d302b60184570804d17fa1bbcaac92c718ee2b5456988c9250e45cc93e8adc82b705ec026868f15be1bb4098989111ba236c432888f0f3a31dc570874502b6120456a415ba3e220bc96f844510062b72098c4f515ae02b459d815b16c21a3c0988b5f2a5e018402683ad16ba2c64379973f11ba236c432888f231e1acc5a4856b078e61dc5828b5905020f5422380fb07264b7c5ad86d90c061c3c9c3853482632b5c3378b3b02b62d843478b19057a0ef45828749026258545ae4131aa261b3c5ac81311691056e056869716320134a7b8b5f02b6013458c8ad70e960ef40c5800d0f1e2d7437589bb0dee15ac46786c9111e180c38d933506da2d641a3860523a25f6c5ad418b80aa0f320adcb492f62156a056c0ad009a16ac5af815b16c22b5c0c58b5d0b221bac9e788cf111e1d1c24082c500aa2d2428d83cd0dee15ac9d18348831702b40ad8b610e8e16ac2d083810a36127c1a583cd07da083c2fe8c650d3a084433e807b0b9902b60ad80ad0322062c5718197017e1c141c085150a361cdc30192832a262dca0cbc04d16fa164437593cf11a22324930866f0e922c941de819708f6004413e91fb168e033c1ae81c716a9065e2c88489116206562408b54832316ac0ad8b7f03170154056c15b009a16ac2c880ad16fe062c022819116f61bdc2b58195017615645a2987d2162374c43b8b77088a223cc3388b716e2180c37692de832b07c459141918b5602b40c884f5168906460c585ab015a06440ad8b7f099a16e4b4d419182b616ac0568b7f0dfe062c0228ae10e8216442ac8b45092261f443c95130f1e2dc4b4c98cb0021062e2d580ad02b611045bf40ad8e82056c02685ab0b2213d40c580ad032207145718b7d168e06243378281285e12440ae8dd901762344ba88b55002210dc5bc4191815a062c27a804d0b22064433783b7032a01141538045009a272c5a1419582e6327c05d4191815a062c27a804d15be2b4c0ae815115a9057637581ab2a4a180c99a8bfc82a31a5c02697b10176054456740ad82ba00840c584f502b616ac2c881c515c62d1c24882810cde1d04a898b73141202b446880112ea24b4c5bc415d831613d40ad804d0b561644022815d038a2b8c5a3866f13950576022850503222324930931715a60edc0ae41918f7a511c504826915b5062e27a815b0b222b345888b0108820114c3e922b11a622bc57e417385020edc0b991b10e420e6491586cd11a627020c4c173285e46c446492610e41058605d804d03e22b3a0aec3cd0f1e) (q (ReplayFast.packedGroup 6 0x612038c6b3006e0ac4341874509d20f2cb6493ed083e002c0c2803300e216dcb53808105160264052811501060464be49581062614aa041c745026d020635c82d680170f2c00596c8806f00ac15886b3006e36dc2dd85b70c3a011402580718d6600ac0228665009a0ac4341874509d20f2c252859127da08740088077083e01c45b08b5d16562c145ac88270cd254246e498c880e314140388b33166e15ac17440718a0a4cec43b922b10ca223c47097ed16fa2dcc2b591f101f619a4424844516f2180cbc3404b809a1d145898b1915ee2c9424681a926cd00de1e586b300560ac401b861d009a1a0c3b1804b15fa2c4c6f7922b0f1a4fb447081591649012e34187630096143c28686c30301012e34180370ec61d1412b804b0d8640bc205404b8e8a0d2409b835903bd00de18d802b01760134158817f1b6e03aa015c6b300e2017c04080b30b7600ac06a80c700561acc038805f010216ec059874501720c6c6a2402b80561acc038805f010216ec3418745030a0f24a0f8a5112f61abc025402b80561acc038805f010216ec05982b12c6203240c2921b018636f444e80a118d2494c1e4852b0306583c041939906a6062c01b40c98d66017c05980d50192031e1e4875d1aa900ae359807100be02042dd80b305620c4c0f09631293a031c653802b2e1d0786359807100be02042dd930f030a0f24627988280e313a41e580710a42084c27482b100e214543598521062608041e587452c625274014813703c101c61058201056201c4106963100521442106c4e9042e146c094820d2d920f2c34186c30c9e308c0c042178796084a106c3cb041a084e014897a841b00a427482b10a4a4eb40958071041608041e5845f00ea083408181e080e313a41e582b100e2107c28d820b04025b24109916103a20832109c2b103bb17dcb6440718416080415884e907961d1420f825707960a34b64820d03ba4584094807083bb0a34b18832c80e35b241e584e90d661a0c3a291610a4a1b0c6e480c10c9e06040ee8071084d0836b6483cb0d061d14019820d090e5d243579032841b51dc08a8d5b12f5082eb90820187965b24005820084071d142908515026d08060c283cb188e36dc35987450b7602e40fd805683df06142de908f03d305fc07f41e783fa07fc36c86cd0a6e14d438d81e3081e00fc01d82a911dd078e366833d25be1c6c097843d0fad074e1fa801083232d1c5bc845116a9037664080b181ba345a028c0b100a103d607a8190839b0ecc8c7879d254e1b343aa41c98b2a4c620bec70b114e5ee43a382c50702306433d817d0a32196c1a541bf897210dc2db41b78b921a2449541b58c061814c6d41ad8ce21882061c68331060f2414485ab2ba5019602680650e8a1324061804b12f506960f581fb176906366108b1e807b00f458c416fac3e05bc318402d81a237248b8824b005a01b20bfc087007b00f42ae417d8e0a0d443d391a301810596043805703d6334a0adc6fd216104f63de813c80931d543ab86cb0d9a18e4024839882af24744ef412d89560d2a038c47700e103be0b2872f2c9503b63ac909e814f45f4b9f4095876a1f92047d8190695021e0f4855c80fb05b41ed939e80bb30fc9208c39284a1dbc92e8c3b0df630bc9438c30806b02b42d640258e9206dc11e8423001655740128109036a183c6748012804b002c012800d081a001a012c025084608f40db91f507d6496c6128013039a002cc8084850526557411e87490b5a024427a830d1b92118a012c00b047a015c012971b006a264cc4e805986a25bbc1a4403582064d7404a83a8804b08f421185ba8017108c0db823d0016004c01281ad05260a54421925702fa05fc2db84df074e149421d834929020d32012c423047a16ec005c6b70d7a1b0c11e818d036e002c1a480252dde00d4205803780ae3ef47ef8ebb1ee61c5450189ff01fa31b201ac7492606040c20c80ec804b108c0c687930a26108c0db823d006a004c2c884f909ea13ecb8c81b100160d1c1a486b70d7a1b0c356818d0e9205a41ff817d191e017c528812b01de149403a91d1049e089c01b8239074e0e84222805d08b2078c0968ef90816079c7d18059004a498444185c320ce021c0ab81a500f9021e77b8f4280b33364663853919a900d600583470d6e1af436186ad047a1d2492b83ff00b229448fa83eb0526158c01a8077011e021c122846301361402005c423047a06dc3a480130016029c28d8129064e0b7c1d240a7a4ae002c21181b7047a004c3a4811502b6146c29291f5074206fc02e844303c5002e211818d0f261adc35e86c30d5a1d241a6826f00b2029c005851307fe05f40f6821323e9056e21181b7047a004c0c687930e9207242e8400b8d6e1ab41a6874900b2108c0c6879300160e948b0844d06a2056a005c6b70d5a0d343a48059084606dc11e818d0f261af43618da703de3be44f7800b03a602ea0f7d3030da247820f6c035006d074e3158eb91d763dcc7ef826108e62cc20e6c109036a13da01ac0352d790726328951e838f1e3c541418d831a0e1c44041c598321af4c4b418d836e0634317977e831b1d2436781c52d360de447881b7031907160e2807509f2070a0e2c4fb038716dc11d92d8836f06dca088483036e0d240b287490902160a0dbc749036e070624083c2837f) (ReplayFast.packedGroup 6 0x2c56b8b5d014a500c582403d810201c45b086fb009a2c64298800b15ae00dc3c88b5d0ad602b406680c9007a067c0d880a5160903360058ad716322d840988b2b06260334026876f11c21e7c46f873f01aa004418c827d0d22397c79f84a70b85035658c8b610ede236c8c7800b15ae00f40cf8483160a39149d481691abd02b6040800b163201c45b0879116ba01342b586fb0a621dbc46d918f11ba219456b8037228616dc2dd84cd0d86439419083190022067c0728b051f960ebc14083932752089426840a58ad61bec3b788db231e2374447886511be20141d7828103ce0e4a038c03700e10206052804d006e14c4005867501aa036c2b580810ec245348a281f10a420c4c05d901b264a07f409380cd0f8e3d7c3dd98150b6e1f3c26690572c8207547e8408181b601342b580d5015a029401b853100161e34040875d01ba0fec88d40dd875e61d41ca922b267a013a040c78d0a62013401b80a501aa036c2b580dd0b7606c42db84cd00161d142e286c309ca13e42f184fb04f602047e5914103ee3d62040c0d52fd20eb405680a5006e14c453a81f303b626740b480811aca0e5a06ed14306261b0c24181f31f39036e06a80ad014a14140268741006e14c40058adf075e0a04038866516fa18ec3b7888511b62cccc3b8b6f0cd613d45a1849131a9035601b80c38f22002c3a28f7f0c4604ca056c505009a00dc06180ad161a1e4443f92d916162c4437c839510d215b2056c0a50016030c56680ad00220c6401b804d0a621c4c2b580d50b22036c588878d228a032400340d5814a01342b586f7015a0044061800b159a00dca7b97e916220eb41ca91e722ea21a411b836d101249ca056c0c3009a035458686f7015a53dc588876f01b623742c9888f15fe61dc58486ed036a4b7a056c04d01860354586800b0b22036c588848b015a2bfa06dc395029648ac31e88b081ab030c026803700c221fc96c859116162c441cd868916024d9c24680c789ea2bfa061c0a50a0a013401b800b2c5e500c1e39189074a16443c68791231a470c00881690cc60a542c48d2b10ee2b8c5be8865063215ac0f891f1017611142b18c25063a147c292843b0c964392052c037014a030c57e962f078e0e942c886aa8187013401b80a5267a2c4c0388b250df600fc0058acf0e821d141c4876f11be54bcc3b84f5075a2c740f78b150c7619ac0d4979c814b01349158395164a01c63c69814807f002c567828104fa2bf400883c7231100de01b87450ed200fc0268071072a48ac99e8b130d02002c05693ab264a54bc1d6813b01762b3c57e81a90df61dbc46d918f05020e5c39f98770f222c74590866b0ad65fdc2c29322807f05fc01b804d00e20e54915933d00160fac01f804f04fa074a027c15115a100fe01f804f075a5fa2027c03f00c200dc038804d072a48ac99e86fb0ede237c402817f0362236c8c788dd111e201c434800b014a030c1c99785009e2b7c1fa80110d22272420d40c3809a4cf439f8aff09ea2c04248868f30ee45ec2e38b08814b01340388037072a48ac99e800b014a2b3457f866b30ee2c22052c037009a01c41ca922b007e018499e86fb0ede237c402817f0362236c8c788dd111e21a43b4800b0726013c06e8adf30ee19ac5b7404f8ad6079a01fc0370df601343b788df100a01c4282839510d2013c915800b0b22029406185870712191431b8675018e043401f404f80a6013c29d403f807e00ec15788ee818f002c0268037014a030c1c480710b220acc0ba8395245614142c38495092619140fe817f03621bec3b788db231e4cf443487690cea04341c9833b0f2e1f4c09792730ace15ac60c80b1809a4c9405840c380e2013401b839524561644c3e82b302fe4cf420b817915fd029601b804d00e20e54915933d0df605fc2c882b30a0a0ba40b48769009a002c2b585130f22037406d8b0c80d701ac1844071963205fc58c800b006e013437d876f11be01c45ae856b014a004446e888f10ca20140d880c307d62c140f394868187002c56b8b19075e0fac58240a587ea00f2038cb1900e2020e1fa817e80e3002c58c88f1075a01843c88ad70e8a00448ba836d0e0a029439a4037806e2d841fc803c806f0134298800b006e01c45928ae30106004418c80af16fa15ac06385b70b76075c0ec84cd0362035406180eb1f6209dc81d40eb809a120c2c184f502c62cdc2c9900681872c940058ae300220c6400381b10eba080c86d8c8d30ea030a06ac5bb03b2075c06480d501d6417c13b8fe081d716ec3ae83eb0b7607640eb8b2500162c44c3a8fc304ee412a06ac6c30269031e592800b15c6004418c80c701921b0c8b140c980160822063c04d164a05a40058745000e05fc87b8513162261d486f875d21f6164c2e283c31e8624bc80440c39f62115481d40b987d605fa059cc19014b14542d04083806e01c41fa83e9024901c603883ed07f203fa01bc0370b2253dc02680370b262c9459b952f01022c441ce851302fd02060268593166e54bc1d6800b15c61414140926f0922012e27a8b46806f1414005858910fa4a2c01b804b164a2b8c9d48b10809714142c4887d2516012c038c3f902fd012e0058afd159e0a041cb83ad30d900de1f683eb325100ae20380068017081415881dd1b6e00dc01582b10d6601c458b800b0096)))) (q (q (ReplayFast.packedGroup 6 0x1441a482bf05920ae411487050e2619e4399878f007e168415a850d0a1e145403b8ec104720004b1a85b7217e43ec888901d22a6459c8ac825f02a60ddc238805323bd00fe004837909f600fa028c03d045a1c141a2812b00a20eac2bf80430cc20d94083980a80a300f41a280510702071c0094051870214840e2403d870200f40e2403f8b5a42fc2db8ede807b0e041a58163007a15fc1b2403d80120e041a581630e0a0eac33085210c9a1cac01e865f0a461c4cc078483020e01d4094824f01120c7410d809f217e3afc7338e811dc6295c7ec847101fa103c95c403d88f20d94c078107149e0914232846109ea529a01dc0090f79000e50e800280670f14012401f801239e400f4031a32a496c3fd822b061900ae004813c802f002463783b9199d002e17d970e8013005c00580090e2600fa005c00b0076005c35988e88017005c0158031006600f4028897b0a420024389803b036201fc0188033007a0144015801712f619d43b1800b134a1af436185710ade4bcc353852500ae1c5413089a106860a8c67281ae80af09b489d4051806200cc00595b0807b00cc2c8802b002e002c3ae80ed031e56c47b84033802e00ac005874523da17147bc40318076005c01586750e8a0144bf48135275600c44f78115007900c6019803100161d14af796f701425d2481a8069023a0c9ca82821480a300ac00b800b00a20f1c3ae806100ae4c52030c75d0056002433a87450a420d0408a91150d52121a028c0510016015e2d596f680a319d400b876300561d144bd8115004a00f635684868077002401d86f30e7e00ac33a80170016021c0b2805703d62fdc01e8185078e54bc0658cb700ca02d4338848d0d0e1a6c6cc8629186900f60058017010e015c0f58bf7007605940b6802b0e8a048402885910b5659e465b8855016a19c424684ae80771acc01d867500161d1403893ab078e1644030819f00fa00f45ff8cd1187e47d492b925b04fa0a4c0b480772b1216ac6e48879197a06b4678407d802e07ec66c4071807601840d88009002e002c0fa81f903f62ffc5068cd918fa33440b88813012a0a041da85050dee15ac43e8863117a4a2c29b91f103c60e62030c1a5002d00ee00b8ce30d66017c043402b80121c4c0148016801302bc1d18017001200ac3c6803a80570024057802b002e0e8c01dc1fb19e900ae00b80af0cea1c343b14009815e0e8c0158017011600ac00b800900760ed463c819f18761a441d683a319aa165c03080170056002401d83b507d631e201dc3a30056335400b859703d6015c01d8c79078e067c61d83eb0d2201861d281693042190201dc3a319aa005c2cb874502e234942248ced01a230ea015c03d0745002633a8017001600ac00493ab2aba16443c68791183e300c5fd8c0d091a1acc60486fb226e01f43488b85033e2f92004c745001200ec1d1400980161d14004803b1819002600b800b001202bc60f803f8e1a61b201dc0610f2202ca01bd11f02f9002600b800b007600f45f38037001100f60fd80168077005c005803e805719d400b800b005600ec2d580612756307c5fd803d074500fe5fd803d89762fc201dc00b2a2e3032015c78d0d665ee400b800b034205240f58b84802f00ac00b800b0d662b52015c02b002e1d140ca80170d665534022402b8056005c3a28481162d00ae3b480170d6601145a4955d078e19d43c8952f0ece199438f85913172495400840278ad61bdc43388c3107e14d200bc0170056009c3c88b20804f00f401d8017164a2c643a08027079e00fc0058acf30ee13d458e8b150b8e19ac248868f014d00f600b803b164a2c6401383cf007e002c567804d0a621d145898af71bde19c4246887926ce06dc3488b1f005a004201dc78d0057005c58c8027079e013409a859100564a4458f86fd047e2c842b590b1162a1a8cb60402b802e009c1e79403164a03643a280bd002203440d48afd0df604d42c88b190a0a01342989367040e123446e88e110ca4c8c2b6856b0161005e01d80170056009a01dc04d0ab61e443c6803d002e009c5be83d907aa19d40088b0d007624b49028603037100f63c686bd007a0f1c012403d804e01342b580bd002252dc01e8b6116f2216c5a384f52e962cda01ec56b0dee0f540a28b050d1205341688b010b26031a01dcb7d00e20dea00bc6c3004e14c400580170d361a5434c86972d7600442db846307b206448ae4017804e0f3cb6085310e8a19d43608017004e0f3c026800b010200f408680bd247e04d4006801101760cc4047803b0ad604fa01dd4b7026a164408491652ff2458c01d85b72392133407284f922ae3f841b981b301ae03cc0a3910f1a6a1efa047c00b0a42147c06281cf26be023a040c7050e620314399407196ba2df428283d9002252dc20c942916ea12240b4887524f900f601383cf280500de1e780c2804f0134298800b0e8a00dc0408ad7163201c45b086fb0ede238c33a87a1007a45342db80a50ace15ac5ae88f1264a0eb428e8027062e10441b686c10e71009e34c86c50b9e58fc0d18026814b020458c80710a6200dc01e914d0b6e1a6433a9145014a001c36280ef0841029601e8037009a02040388b61228a14c437d876f11c21e7c05280c9112e0182052c3310666010c0388531009a020458c8b61006e00f48a685bb0362) (q (ReplayFast.packedGroup 6 0xac0508021076601341fb800901e6447420386c321b9013e06180130142003434b87470056004401083d1009e01f418c80630ce600242638079223a42141fc80ac80f302f499a86bf092d013e06180a1002200841e8951900f2030c00980a1001a004401083d1009a2b7c375804f09de023446888cf100a219444786d315be030c0108441008a240c0f881e6809f19b40274079863219bc1558035115d018e0088013014200343a3804d00420b1403191d1068e12841a682cf06aa0eac28d8441008a01e42ac80cd223644bc1e8805a80f302ec16f8c0480c70084a8c80110056004c050806301760f7405d804d0042029c0bf81c91631018e008800d0d2e5ecc1fc836b03aa1b0c0ab401380f21e3c067803b014203f41c0941127de03c48e895ad07fa018c4e8800900263a741d540fd80f2033c050803b0f1e008407e804d28224fbc0788a8d23a256b41fa800901e63a6425540fda5a601d402b807d00e20f5492088db27de463c9d480f123a256b41fa80ac81e350441c088590a460362067c0790f1e033c06dc3810af6071203cc02b022e00f2010c04d01e22c44010855901f900860788b1100f2036c586810700421bbc081410780f2199c081c2691611008658080f11622036c5868079160a5494010804481b72c0458280db01fb05fc57e40db81e22c4403c80db193e0112078c07902062c3437980f1160203f40f28afe81e3040c586807909ea2bfc9de88c922e6040c0788b0c820701e40838aff0b3e040c5808109160a2324905848d24c249f44588b0b250e0112081c079020e2bfc33681030b3e1a3c3b588df11b6215c3ce9695060e10a442c8b08821301e40838aff0b3e0c1ca0c8b092a4600ea083c0792a262c24333810309ea03f2081c0790df61be40228b0b250e2c049638b0481fb01e4580868f0ed6236c3ce8b050b2a31dc91093cf16122b34a898b0d01fa236c3ce8079232e2c2463b8b0481fb5cfc58080f180f21bac582955931220e1402240ad815a02ea047cb510746041c07e808f2e32003cb898102811f041c6268103011e168c07e810701e215646048d1b1bb234ca07ec10700be040c2ac8d1b1922023c2d182c50a0634ccaa280fc820f0e8c5e1808f021a31340838c912326149c6a44107821a313408383f1023d041e08388db021e0422086cbc3011e044c38f810d119246ac4c58c9122e64fd402a8d48821b043407e8c90821b023c2d1810c8227023c5e18d3302da044c91588d30b4e333208fc70b27c6003c8c4410f811e33341df8b5082131e7490f808f099e34ca083cbc31a9249f49fa81071a85040e0478d490212324408188c924c263146994109811e168c08488db0f3a04369cd94491a7e19fc60441098e92352493e8d43021203446264109b1863332083cc211899040e5a880fd811e168c1dc9449273650646048d3f232e1c7a07dd21f0f3a133a079c5a3006b00d405e40f187e65cb2077c671043d03b634d8679050a175c2a440eb81d62df49f98b1116c2120402b804d0146395401581891dde02bc05d85b1037e2dcc08f8b4681d715ec3e040af815e03945aa40af96fa015c37591970cfe53b459b80af0c0645e4467888f25be0132072c0570146465c24092c309e5037ea56802a81bb168ca2440db8b2a141498b887710ca06ac8f8882f10690366311989681af1c0c0a1887b2efe0e049078bd50b6218b4bad819c819f00f4051400d81460032043c057019e2df201ac04d0b2a04c200bc017077e0ec40434009801200d206ac00902810076004801c80b7002402d40cd8012037a065c009048d03260048198818f002462a40c5801245fa061c00910bd02f600490be816b002486140b380121cea058c0091c2102be0048c1c815b0024b9c40a780124b92052c0091271028e0048792814300241e6409f801230f204ac00916f5023e0048d4681170024670408980123542043c009192502060048b5e80fb0024570407b80122d4a03cc009161d01d60048b2280e300245bb406d80122d12034c00916690196004893c80c300246b7405780122dfa029c009194501460048c5c808700245b8403f801216b2017c03d008600bc01f85bb00121e4c34d802507fa03d48a6403f805e0094004802f008608a4119803d0cf21e4c01f805106925bbc17891ff065e52b4029848502dd014e36e806b14d10146004803f008600f43c9802f04520dfc1a1805307fa03d4028835920ae406c01187cf13ea45b499f914c80a74fb409194ac80a30ff407a97150e523adc0368442807f010c017803f0686002401f837f0e1e00f43c981390366008c27d8107020616fc9f68eef07fa03d426e905713ea1f3c80d403f8e1e0d24b77849b06cd00be0048043045208cc116803d068a0f1416482bf067e16ec3c9803f005e60c424286311dde3722017c69b0d321a541fe80f5005e22b41269207021d00fe1e28043045208b401f869b0d2a0ff4126806c807f1b941e2803e80871d1c16286972ece00fc38582c504521a5c3a386790a1a143c03b80990472028c2dc82d70d8649b201fc009045208cc33c834505720b24165842500f6143c03b823900f202ac2dc85ad2b022364297970f02f500f601e83810b02071201ec381038a002401e822d008600fc395864d09f602cc27f90bf006e1d3a01fc009007a08b402180f10702) (ReplayFast.packedGroup 6 0x232493080a70e3e2cac4e58b26814f4cec5a484d716b9029611e8000813f03e49fa876f24fa00441ed818c813b1a6c19780f7253d026e01580b500490216014806b830a002a02cc0a32299002e020800b010601ac25580f9010a2f3c1a8848100b203149854085808201ac04184ab059a4c2a020c00b01061204002400b810601ac005804101820bf2020c06b010612ac0058041007e026c04284bd09c102160af854b017e475418994291b610106a5f8b670a9602fc722400b8dc20bf4035808301360b34255850b012213740059429010a039c98580ab009a0274020803e813b15342ee409b81f2026c960817f00b5026e03580830956026c02e930a813700cc00440838e9207a470e4003807e02f4001406b813e03e40418ca7013602743a3806a813b03e4653808307fa027418282f4813f03e404d8749194e020c035c67700d5026e01f809a813b028c8ed409b817a43aa046c06d00322c52043d0d1229a0b9c7f440839516077c07c405d898600fa01bc08d010e00dc4b880830022168c04e88c922e601741e7972d17c20f0404d893b1861027604680830022168c04380dd27362f8433f8c36813700dc4b88087187e020c0b38c32811b30d4043c24103f60042016c595005900de0088087006e317c0fd8c3e810f009400882410ed2028c043800f00a2020c37586f3002202349e59169007e130c0c78f70811b07ec6194087810630ec00c893b0482023c2d1816718a5020e49d8082806f00dc02a86f481070044474809e80a300440638051009e314202dc0c900b6013203cc57b01ad01ce0d8819a80cb1d2409640638a1a026a027c5950b3a0132024c50b0a62050c2168e011dce1e142908de2808f046408e8e3f2ca60d8a022c70529f2306429f87a68087014c1ea80608083130403540378e1663ca017c0292fdd00b600c80fb24f5006e3c780368033006400d802d077e013401783bd15a22b5c56f93bd1192498499e8ad5127605fa016c019005a00be05c972c805b0ef41df8150803700641df83ad003602ec013c74923ea02442d0401b80321d241d681b129be5c6c38283812822006cc4b84ab1f8a0da200cc3bf000100160028044802b013402b85950166046a002c0050002008403a8b25002a004400c8dc1159d00660008b19002a0044010800100ea001459286fb104e236c3ce921f26422c4c8cb8b1d18ee013200ac005002a0cbc026800500022c64592807500b655640b386ef0031005601d80a101590016002800100ea005405d8021163203fc026805b2b1205cc9158acf11a60cbc9cd804900332c741d694fe800b00542988011009a000458c80bb00420f7414180750e8e016c8c181c911920eb401d939b0e1600bc58e8a67000a0d3200ad7b9000e0004026878f16421bdc2b58559162a2c6402d81ab02b6374c30198dd163d001e03a8001800e00042208044800301340208015005a01b40038013012a008402780430b8e1bb400c8603010201342b5804700e222dc22285ff0cf21c1c37b87470e86124428291f11ba6009c43180bd100e487c36d87e7058a092457a838f002201dc286869300021ba200cc01500260254026804f00861bb42e3802d00da1bdc2b58065014a00843a18717117a22ec90f88610102124428291f115ea49ccc7686db089605d40bb833b0032363416d404f802a004c04a802d00da01042b5804700e21864a7640478dee17b402194ed0c0648c46ea88990d965e8a020c015005a01b400387470026025402686970082020438597b1009e01142b580d110b601c2020c015014d00b6003814f002a06c40534007809a0054009809500ae1bcc01083d5014a028c0158299000e0b74bf688df11ba201c447802d0a621c4404080410c060bfc75b8eef07fa075c0e885b11c02388c088817700e607f40ff87d3153602dc6d08047008636ac9d640478dda2fac38b836f0ade09fa020c71100ae1a44a7680430cf21ba403886051de61202016c013002a025402b86f3000e5fb446e888f11be201c34880a3005600841ea80450cf200b430194ed00861814038870f0dd100b62b586f325be1c7436686ed06da521c02183ad22d5001e00880150026028c015802100ae0f5404a80df065e180c003802d008a1c4417f8eb707ea029a016c56b284a2374447840f0e3900560268013008e00540468020802b011c00a8011010600841d98047002a00440318041017600b41ea80871caa0114a17975b086e0394467836d2f1d00b602380a3002a00440318eb7005a064c07640478e8e018c162804700221a941fb96f50cf20cbc0cb8076808f0b740f880790175005601083b300c60a6400a804712862dcc04e8b79010e03ac0224047876623dc023866716b100560579197017a0052046cb7d008e2d7203cc3f900224b6434b802102fe5ebc022807907a2073445e886303620ecc16285590a0602340618b4330fa0a5c94940c383fa0ecc375856b0dee50bc8f884d524e606f40ff890d03c502360fe83b316ba245c375856b0dee18d429a853703fe078a03cc0210506018c33c83b30b2a02f42ac8b3b0d260b148cb850f0a1a2d6404c89d709120572031c0c3011a018c03c40c3814200841d980ad80260032046c0a1011a0354009c70500250236015877700c6013a03cc02100220f4405083b3009a0024079911c80c7))) (q (q (ReplayFast.packedGroup 5 0x8a004c0250022002400982ed00220024009864d27de0e0436e872b0a4247a4609852300f2468401e91d0802700a40518eee8023006c1fc802e80130024014800d0382032c00280a3264e120400b40098e0a001e1d582ec800b001404b8084800b0e8c002806100a61bcc04281b100be028c04587110902050c285839100860ec4044855f1d6e05c402483f502020142002c005194a0ee400380f902d60614005800f0b7638342404007994a06c402f80a30e22050c285844f289e157c0278048800b00140d8805f014600ac03f87110902050c28580191c020034039800f1bc601bc2af83410af20d947444005874603e40548d45192a0f846504001809a001407c800103e201d2002c001000e0004040800100ea001402b801300220f64348800900fa0134c6188df100e0bac11b893b07d656b403d8059030e16dc27a80688027000400280570e925bec0b4893b01a201ec038868924fa608446d80b1243e11ec2448af4800b000403a817f0882001402a80bd000201ec040804d12e2156404a887300d900260008033000d000600080050066002400a8769000216ec0208169009a03e4002803502fe63c458b88890df6027a004c01f000200140098033002a00243758b21003200d40b38b5c8013013400a801f2ab2005400f80130ed2028c000800500662c6401a800900b61d3a00fc015009a004c00080050066038458b808f15aa1bac4dd88c922e65fb400f8b490022090c9e540138002004c58b8019002a01340008b49005a03ec1ec88db002249f49698b4e802700540268001000a012c00980350042016c58c8167075a009a02dc0150df60004002801902ce2b5c91e86910d12181a025c001000a0a2400a804d0e92004c010853d06ba5bfc24480bd00221a44908936711b62c64595879d00320dc2010c015011a2cec027816680270054049931b1632236c00c879d06e24b74595951316b100060528b19047a0054010800101f231840264001809a00543b48013028606c40008b210dd61bcc29885952aa6028c2838509009212047738edb1c021c9401f80670a4a128c3e98ec710660a9200ac04b002a11040024015802a012c02d8b1f1632013402a8b13014e2c5c6f784f124562c544698559277a5d9c0b08b2101de1e3c08540a78882012a02dd3f30096015401f80151626016c385804d0e8e37bc91588d3277a2c844b8878f25b25a6c2f387a701f25d9c01281c309da02d43d6404b964a00560bf804d0032000449d8033002a01542ac8971058a02f40dd80a70855005600080331276013400c8b5515c6005433788af11922d84930933d1396012c59b40a78a06) (ReplayFast.packedGroup 4 0x140084013800a1d243a380f507fa383c746801181fe006400e4009800a002c0038009034e0fdc2de400980221a6c003832f050a0b7414c800501f2002494e983b069e32741af8bbb0812097c192880d102e05542a94011800e4fb4a1480050022002441d4011865e258c04e4009800a002c0719660800f001c0198005001e01aa003c0db0079001600480050e920fac92d80071b9201dc04882492dc60cfcbcd4007800a0fac92d8009078a1d24003867300221c141c095ad046200e4311829d042207b2008c007000a0fac00980110482496c49d8009078a028c00a801f087e13d48ca933508c60cfc138822b006228cc023830c800f004400480050482004c00380a3078a005400b401f807e5f9c823401794665c4498a401581460fac92d87490382177401f851b096a13fc27a847b020a095cbe4803706c2021a003c3eb078a1d24382800718c9004e1f58009001e0e04ab080bf03960e32002c0090142001403c803c800b00240508011001e028c0028015068a004c0e085dd090204a428d8dc9007e017425a84f509fa005c23180630131005e33c832305a9005600880a30012003c00a80170146120c004800f06fe160c7778480802b002400780050022028c2ee8015002f031498a401586fe0df41bc803e80130024a0880110146)) (q (ReplayFast.packedGroup 3 0x2e0018005000e03e4008800f0016002405a89932bde4c52008c0a10e920e0400880b529f2011463280e901b100463a4800b0d9e083c2dd4003800e001400180a1068a0d043a480651d560044ab0839d00161b3c2dd4011800e000c1a080a1000a0d140328eab01f2003c051800b016a3d52001c00500060044009c0290015004600181150012001400381852936026c8c64009800a028c34b8029218d000e002800909561d1c50e8083000613d42de4009800e03c45464007806600140c280050016001c00d8028800f001cb9180070012004c00283fd01a600340038009000a004c1fe80d301ea004405190908023) (ReplayFast.packedGroup 1 0x10016000ca0880050026002c0038009001a5b3c015400d8016001c00680250075)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok41523 : (runProg 6 (evenMask 217) (s41523,get4 s41523 0) p41523).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1.H2 := by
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
  have Z157 := (m.upC 3 0 [19, 35] (by decide))
  have Z158 := (m.lowC 3 0 [2, 1, 7, 11, 19, 35] (by decide))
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
  have Z193 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z257 := (m.upC 5 1 [4, 7, 21] (by decide))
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
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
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
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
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
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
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
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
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
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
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
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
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
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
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
  have Z3894 := (m.poolC true [13] [1, 2] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [1, 2] 0 1 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3981 := (m.poolC true [13, 22] [1] 0 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3983 := (m.poolC true [13, 22] [2] 0 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4003 := (m.poolC true [13, 37] [2] 0 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4006 := (m.poolC true [13, 38] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4021 := (m.poolC true [13, 47] [1] 0 0 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4023 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4043 := (m.poolC true [13, 61] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4445 := (m.poolC true [31, 49] [1] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [1] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [1] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4653 := (m.poolC true [47, 50] [1] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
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
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [2] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [13, 22, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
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
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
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
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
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
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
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
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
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
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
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
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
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
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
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
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 30] [48] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6696 := (m.poolC false [45, 51] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 29, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [29, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h16 h47 h64 h78 h90 h91 h96 h104 h106 h109 h112 h120
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u80 := (R u16 Z758 16)
  have u26 := (R u90 Z1288 90)
  have u27 := (R u91 Z1341 91)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u106 (R u90 Z2982 90) 106) 121)
  have u89 := (R u121 (R u91 (R u90 Z1265 90) 91) 121)
  have good : Claims4 f s41523 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3505,Z7107,(R u1 Z4 1)⟩,⟨(R u16 Z779 16),(R Z4458 u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R u16 Z1609 16),(R Z5131 u112 112),(R u16 Z1609 16),(R u16 Z1609 16)⟩,⟨Z2665,(R Z6232 u64 64),Z2665,Z2665⟩⟩,⟨⟨(R u68 Z166 68),Z3756,Z7353,(R u68 Z166 68)⟩,⟨(R u53 Z1032 53),(R Z4672 u112 112),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1860 68),Z5529,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2787 117),Z6520,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u68 Z366 68),(R (R Z3997 u78 78) u96 96),(R Z7687 u64 64),(R u68 Z366 68)⟩,⟨Z1167,(R Z4815 u78 78),Z1167,Z1167⟩,⟨(R (R u104 Z2078 104) u112 112),Z5677,(R (R u104 Z2078 104) u112 112),(R (R u104 Z2078 104) u112 112)⟩,⟨(R u121 Z3027 121),Z6727,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R Z646 u78 78),Z4154,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R u91 (R u90 Z1424 90) 91),(R Z4908 u96 96),(R u91 (R u90 Z1424 90) 91),(R u91 (R u90 Z1424 90) 91)⟩,⟨(R u106 Z2284 106),Z5966,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨Z3258,Z6901,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3591,(R (R Z7171 u47 47) u64 64),(R u65 Z23 65)⟩,⟨(R Z888 u26 26),Z4494,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u65 Z1698 65),Z5192,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2701,(R Z6290 u64 64),Z2701,Z2701⟩⟩,⟨⟨(R u65 Z206 65),Z3800,(R Z7397 u64 64),(R u65 Z206 65)⟩,⟨Z1090,Z4707,Z1090,Z1090⟩,⟨(R Z1919 u109 109),(R Z5569 u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u117 Z2845 117),Z6564,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z440,(R (R Z4023 u78 78) u112 112),(R Z7740 u64 64),Z440⟩,⟨Z1196,(R (R Z4835 u78 78) u96 96),Z1196,Z1196⟩,⟨(R u106 Z2175 106),(R Z5732 u112 112),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3084,Z6768,Z3084,Z3084⟩⟩,⟨⟨(R u16 Z664 16),(R Z4222 u109 109),(R u16 Z664 16),(R u16 Z664 16)⟩,⟨Z1487,Z4978,Z1487,Z1487⟩,⟨Z2363,(R Z6028 u64 64),Z2363,Z2363⟩,⟨Z3339,Z6928,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3632,(R Z7237 u64 64),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u91 Z948 91),(R Z4594 u112 112),(R u91 Z948 91),(R u91 Z948 91)⟩,⟨(R u106 Z1755 106),(R Z5250 u109 109),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u53 Z2731 53),Z6402,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z264,Z3861,(R Z7577 u64 64),Z264⟩,⟨Z1114,(R Z4745 u78 78),Z1114,Z1114⟩,⟨(R u104 Z1964 104),(R Z5605 u96 96),(R u104 Z1964 104),(R u104 Z1964 104)⟩,⟨(R u120 (R u104 Z2904 104) 120),(R Z6618 u47 47),(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u91 Z535 91),(R Z4046 u78 78),Z7787,(R u91 Z535 91)⟩,⟨(R u90 Z1326 90),(R Z4854 u78 78),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨Z2220,Z5805,Z2220,Z2220⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6825,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z717,Z4378,Z717,Z717⟩,⟨Z1520,(R Z5022 u112 112),Z1520,Z1520⟩,⟨(R u16 Z2467 16),Z6094,(R u16 Z2467 16),(R u16 Z2467 16)⟩,⟨Z3386,Z6992,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3716,(R Z7287 u47 47),(R u4 Z145 4)⟩,⟨(R u4 Z989 4),(R Z4638 u109 109),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1815,Z5298,Z1815,Z1815⟩,⟨(R u117 Z2750 117),Z6462,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z322,Z3885,(R Z7651 u64 64),Z322⟩,⟨Z1135,(R Z4766 u78 78),Z1135,Z1135⟩,⟨(R u104 Z2010 104),(R (R Z5636 u96 96) u112 112),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u121 Z2937 121),Z6694,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4096 u112 112),(R Z7845 u64 64),(R u68 Z586 68)⟩,⟨(R u91 Z1387 91),(R (R Z4882 u78 78) u109 109),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2239,(R Z5841 u112 112),Z2239,Z2239⟩,⟨(R Z3205 u122 122),Z6859,(R Z3205 u122 122),(R Z3205 u122 122)⟩⟩,⟨⟨(R Z755 u80 80),(R Z4434 u96 96),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1569,(R Z5060 u96 96),Z1569,Z1569⟩,⟨(R Z2607 u122 122),(R Z6166 u64 64),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3445,(R Z7030 u64 64),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3545,(R Z7115 u47 47),(R u1 Z9 1)⟩,⟨Z811,(R Z4462 u96 96),Z811,Z811⟩,⟨Z1617,Z5162,Z1617,Z1617⟩,⟨Z2670,Z6250,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z170 68),Z3762,(R Z7361 u64 64),(R u68 Z170 68)⟩,⟨(R u117 Z1058 117),Z4683,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1871,(R Z5551 u109 109),Z1871,Z1871⟩,⟨(R u53 Z2817 53),(R Z6532 u64 64),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R Z4003 u78 78),Z7701,(R u104 (R u68 Z379 68) 104)⟩,⟨Z1175,(R Z4820 u78 78),Z1175,Z1175⟩,⟨(R u57 Z2102 57),(R Z5685 u109 109),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z3037 121),Z6736,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z4167,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1447,Z4920,Z1447,Z1447⟩,⟨(R Z2318 u47 47),Z5986,(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3263,Z6907,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3596,Z7179,(R u65 Z27 65)⟩,⟨(R u90 Z895 90),Z4506,(R u90 Z895 90),(R u90 Z895 90)⟩,⟨Z1712,(R Z5228 u112 112),Z1712,Z1712⟩,⟨Z2706,Z6358,Z2706,Z2706⟩⟩,⟨⟨(R u65 Z213 65),Z3806,(R Z7509 u47 47),(R u65 Z213 65)⟩,⟨Z1097,Z4726,Z1097,Z1097⟩,⟨Z1942,Z5575,Z1942,Z1942⟩,⟨(R u120 (R u104 Z2891 104) 120),Z6574,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩⟩,⟨⟨(R u106 (R u90 Z476 90) 106),(R Z4028 u78 78),Z7750,(R u106 (R u90 Z476 90) 106)⟩,⟨(R Z1208 u56 56),(R Z4840 u78 78),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5737 u112 112),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3088,(R Z6776 u47 47),Z3088,Z3088⟩⟩,⟨⟨(R u16 Z668 16),Z4232,(R u16 Z668 16),(R u16 Z668 16)⟩,⟨(R Z1498 u89 89),(R (R Z4983 u96 96) u109 109),(R Z1498 u89 89),(R Z1498 u89 89)⟩,⟨(R Z2373 u42 42),Z6046,(R Z2373 u42 42),(R Z2373 u42 42)⟩,⟨Z3353,Z6961,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3641,Z7248,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u91 Z958 91),Z4604,(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1773,Z5266,Z1773,Z1773⟩,⟨(R u117 Z2737 117),Z6414,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z277,Z3873,(R Z7594 u47 47),Z277⟩,⟨Z1119,(R Z4750 u78 78),Z1119,Z1119⟩,⟨Z1970,(R (R Z5618 u96 96) u112 112),Z1970,Z1970⟩,⟨(R u57 Z2916 57),Z6634,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u4 Z548 4),Z4052,Z7792,(R u4 Z548 4)⟩,⟨(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R Z4868 u78 78) u109 109),(R (R u90 (R Z1337 u89 89) 90) u122 122),(R (R u90 (R Z1337 u89 89) 90) u122 122)⟩,⟨Z2224,Z5815,Z2224,Z2224⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6835,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z743,Z4398,Z743,Z743⟩,⟨Z1535,(R Z5035 u109 109),Z1535,Z1535⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6106,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3413,(R Z7000 u64 64),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3722,(R Z7292 u64 64),(R u4 Z152 4)⟩,⟨(R u68 Z1004 68),(R Z4646 u109 109),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1822 4),Z5306,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2759 53),(R Z6482 u47 47),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z329,(R Z3974 u78 78),(R Z7657 u47 47),Z329⟩,⟨Z1149,(R Z4772 u78 78),Z1149,Z1149⟩,⟨Z2016,(R Z5641 u96 96),Z2016,Z2016⟩,⟨(R (R u121 (R Z2945 u89 89) 121) u122 122),(R Z6702 u47 47),(R (R u121 (R Z2945 u89 89) 121) u122 122),(R (R u121 (R Z2945 u89 89) 121) u122 122)⟩⟩,⟨⟨Z599,Z4112,(R (R Z7850 u47 47) u64 64),Z599⟩,⟨(R u91 (R Z1391 u89 89) 91),(R (R Z4887 u78 78) u112 112),(R u91 (R Z1391 u89 89) 91),(R u91 (R Z1391 u89 89) 91)⟩,⟨Z2247,(R Z5846 u112 112),Z2247,Z2247⟩,⟨Z3211,(R Z6877 u64 64),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z761 16),(R (R Z4440 u96 96) u109 109),(R u16 Z761 16),(R u16 Z761 16)⟩,⟨(R u91 Z1590 91),Z5106,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2613,Z6182,Z2613,Z2613⟩,⟨Z3469,(R (R Z7035 u47 47) u64 64),Z3469,Z3469⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3550,(R Z7127 u64 64),(R u1 Z13 1)⟩,⟨(R u65 Z840 65),(R Z4467 u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1628 u64 64),(R Z5173 u112 112),(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨Z2681,Z6262,Z2681,Z2681⟩⟩,⟨⟨(R u68 Z174 68),Z3780,(R Z7369 u64 64),(R u68 Z174 68)⟩,⟨(R u117 Z1065 117),Z4690,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u53 Z1885 53),Z5556,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u53 Z2821 53),Z6542,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4008 u78 78),(R Z7727 u47 47),(R u1 Z398 1)⟩,⟨Z1179,(R Z4825 u78 78),Z1179,Z1179⟩,⟨(R u121 Z2123 121),(R Z5691 u112 112),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6740,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u16 Z655 16),Z4184,(R u16 Z655 16),(R u16 Z655 16)⟩,⟨Z1464,Z4936,Z1464,Z1464⟩,⟨Z2348,Z6002,Z2348,Z2348⟩,⟨(R u120 Z3301 120),Z6913,(R u120 Z3301 120),(R u120 Z3301 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3603,(R Z7187 u64 64),(R u65 Z31 65)⟩,⟨(R u90 Z905 90),(R Z4526 u112 112),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨Z1735,(R Z5238 u96 96),Z1735,Z1735⟩,⟨Z2716,Z6374,Z2716,Z2716⟩⟩,⟨⟨Z225,Z3830,(R Z7528 u47 47),Z225⟩,⟨Z1102,(R Z4733 u78 78),Z1102,Z1102⟩,⟨Z1949,Z5586,Z1949,Z1949⟩,⟨(R u120 (R u104 Z2895 104) 120),(R Z6592 u47 47),(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩⟩,⟨⟨Z515,(R Z4032 u78 78),(R Z7760 u47 47),Z515⟩,⟨(R u120 Z1215 120),(R Z4844 u78 78),(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2189,(R (R Z5789 u109 109) u112 112),Z2189,Z2189⟩,⟨(R Z3099 u122 122),Z6802,(R Z3099 u122 122),(R Z3099 u122 122)⟩⟩,⟨⟨Z705,Z4243,Z705,Z705⟩,⟨Z1503,(R Z4988 u96 96),Z1503,Z1503⟩,⟨Z2445,Z6062,Z2445,Z2445⟩,⟨Z3372,Z6977,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3647,(R Z7256 u64 64),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u4 Z973 4),Z4618,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1782,(R (R Z5285 u109 109) u112 112),Z1782,Z1782⟩,⟨(R u117 Z2741 117),Z6434,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z301,Z3877,(R (R Z7631 u47 47) u64 64),Z301⟩,⟨Z1123,(R Z4756 u78 78),Z1123,Z1123⟩,⟨(R (R Z1998 u40 40) u47 47),(R Z5624 u96 96),(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨(R u57 Z2921 57),(R Z6650 u64 64),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u16 (R u4 Z557 4) 16),(R Z4070 u96 96),(R Z7802 u64 64),(R u16 (R u4 Z557 4) 16)⟩,⟨(R u91 Z1373 91),(R Z4873 u78 78),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨Z2230,(R (R Z5821 u109 109) u112 112),Z2230,Z2230⟩,⟨(R Z3179 u64 64),Z6844,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z747,Z4416,Z747,Z747⟩,⟨Z1555,(R Z5040 u112 112),Z1555,Z1555⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6126,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3422,(R Z7008 u64 64),Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3732,Z7332,(R u4 Z157 4)⟩,⟨(R u68 Z1012 68),(R Z4654 u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u4 Z1834 4),(R (R Z5513 u96 96) u109 109),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2763 53),(R Z6491 u64 64),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z334,(R Z3978 u78 78),Z7669,Z334⟩,⟨Z1156,(R (R Z4777 u78 78) u112 112),Z1156,Z1156⟩,⟨Z2023,(R Z5646 u96 96),Z2023,Z2023⟩,⟨Z2999,(R Z6710 u64 64),Z2999,Z2999⟩⟩,⟨⟨Z609,Z4122,Z609,Z609⟩,⟨Z1413,(R Z4892 u78 78),Z1413,Z1413⟩,⟨Z2261,Z5856,Z2261,Z2261⟩,⟨(R (R Z3235 u47 47) u64 64),(R (R Z6882 u47 47) u64 64),(R (R Z3235 u47 47) u64 64),(R (R Z3235 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z768 16),(R (R Z4444 u96 96) u112 112),(R u16 Z768 16),(R u16 Z768 16)⟩,⟨Z1594,Z5112,Z1594,Z1594⟩,⟨Z2637,Z6202,Z2637,Z2637⟩,⟨Z3488,Z7048,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3585,Z7141,(R u1 Z18 1)⟩,⟨Z864,(R Z4482 u109 109),Z864,Z864⟩,⟨(R u1 Z1668 1),Z5181,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R u120 Z2693 120),Z6280,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u1 Z181 1),Z3789,(R Z7392 u47 47),(R u1 Z181 1)⟩,⟨Z1076,Z4702,Z1076,Z1076⟩,⟨(R u117 Z1903 117),(R Z5564 u109 109),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u120 (R u117 Z2835 117) 120),Z6556,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4018 u78 78) u109 109),Z7734,(R u65 Z424 65)⟩,⟨Z1184,(R (R (R Z4830 u78 78) u96 96) u109 109),Z1184,Z1184⟩,⟨(R u106 Z2166 106),(R Z5718 u112 112),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R Z3074 u64 64),Z6760,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z659,(R Z4204 u96 96),Z659,Z659⟩,⟨Z1472,(R Z4971 u109 109),Z1472,Z1472⟩,⟨Z2356,(R Z6017 u47 47),Z2356,Z2356⟩,⟨Z3321,Z6921,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z35,Z3614,Z7229,Z35⟩,⟨(R Z938 u27 27),Z4542,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1744,(R Z5242 u96 96),Z1744,Z1744⟩,⟨(R u53 Z2725 53),(R Z6390 u47 47),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z250,Z3854,(R Z7563 u64 64),Z250⟩,⟨Z1107,(R Z4739 u78 78),Z1107,Z1107⟩,⟨Z1957,(R Z5595 u96 96),Z1957,Z1957⟩,⟨(R u120 Z2900 120),Z6602,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨(R u91 Z525 91),(R Z4041 u78 78),(R Z7765 u64 64),(R u91 Z525 91)⟩,⟨(R Z1229 u96 96),(R Z4850 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R Z2214 u47 47),(R Z5799 u112 112),(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨(R Z3104 u122 122),(R Z6817 u64 64),(R Z3104 u122 122),(R Z3104 u122 122)⟩⟩,⟨⟨(R u16 Z710 16),(R Z4369 u96 96),(R u16 Z710 16),(R u16 Z710 16)⟩,⟨Z1510,(R Z4995 u112 112),Z1510,Z1510⟩,⟨(R (R Z2449 u109 109) u112 112),Z6086,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩,⟨Z3378,(R Z6981 u64 64),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3682,(R Z7269 u47 47),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u4 Z982 4),(R (R Z4624 u109 109) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1803,(R Z5293 u112 112),Z1803,Z1803⟩,⟨(R u117 Z2745 117),(R Z6446 u64 64),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z306,Z3881,Z7643,Z306⟩,⟨Z1127,(R (R Z4761 u78 78) u112 112),Z1127,Z1127⟩,⟨(R u104 Z2004 104),(R (R Z5631 u96 96) u109 109),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u57 Z2928 57),(R Z6686 u64 64),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u4 Z566 4),Z4086,(R Z7827 u47 47),(R u4 Z566 4)⟩,⟨(R u91 Z1377 91),(R (R Z4877 u78 78) u109 109),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨Z2235,(R Z5829 u109 109),Z2235,Z2235⟩,⟨Z3183,Z6851,Z3183,Z3183⟩⟩,⟨⟨Z751,(R Z4424 u96 96),Z751,Z751⟩,⟨Z1562,Z5049,Z1562,Z1562⟩,⟨Z2582,Z6154,Z2582,Z2582⟩,⟨Z3428,Z7018,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3738,(R Z7342 u64 64),(R u68 Z162 68)⟩,⟨Z1018,(R Z4666 u112 112),Z1018,Z1018⟩,⟨(R u68 Z1853 68),(R Z5518 u96 96),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6502,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u16 (R u4 Z345 4) 16),(R Z3983 u78 78),(R Z7681 u64 64),(R u16 (R u4 Z345 4) 16)⟩,⟨Z1162,(R Z4782 u78 78),Z1162,Z1162⟩,⟨(R u120 (R u104 Z2062 104) 120),(R Z5656 u112 112),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z3010 57),Z6719,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨Z620,(R Z4139 u96 96),Z620,Z620⟩,⟨(R Z1419 u27 27),(R Z4897 u78 78),(R Z1419 u27 27),(R Z1419 u27 27)⟩,⟨(R u106 Z2270 106),Z5867,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨Z3245,Z6892,Z3245,Z3245⟩⟩,⟨⟨(R u16 Z773 16),(R Z4449 u96 96),(R u16 Z773 16),(R u16 Z773 16)⟩,⟨(R u91 Z1598 91),(R Z5121 u96 96),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2649,(R Z6222 u47 47),Z2649,Z2649⟩,⟨Z3498,Z7064,Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3527,Z7108,(R u1 Z5 1)⟩,⟨(R u16 Z780 16),(R Z4459 u96 96),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1611,Z5135,Z1611,Z1611⟩,⟨Z2666,Z6238,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z167 68),Z3758,Z7357,(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),Z4674,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5533,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2788 117),(R Z6522 u47 47),(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),(R (R Z3998 u78 78) u96 96),Z7693,(R u104 (R u68 Z367 68) 104)⟩,⟨Z1169,(R Z4817 u78 78),Z1169,Z1169⟩,⟨Z2083,(R (R Z5680 u109 109) u112 112),Z2083,Z2083⟩,⟨(R u121 Z3028 121),(R Z6730 u64 64),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),(R Z4158 u109 109),(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u91 Z1429 91),(R Z4914 u112 112),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2293 u112 112),Z5974,(R Z2293 u112 112),(R Z2293 u112 112)⟩,⟨Z3259,Z6904,Z3259,Z3259⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3593,Z7176,(R u65 Z24 65)⟩,⟨(R Z890 u26 26),Z4496,(R Z890 u26 26),(R Z890 u26 26)⟩,⟨(R u65 Z1700 65),(R Z5222 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u120 Z2703 120),(R Z6292 u64 64),(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨(R u65 Z207 65),Z3801,(R Z7500 u64 64),(R u65 Z207 65)⟩,⟨Z1093,Z4708,Z1093,Z1093⟩,⟨Z1924,(R Z5570 u112 112),Z1924,Z1924⟩,⟨(R u117 Z2846 117),(R Z6566 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨(R Z462 u42 42),(R (R Z4024 u78 78) u112 112),(R Z7745 u47 47),(R Z462 u42 42)⟩,⟨Z1203,(R (R Z4836 u78 78) u96 96),Z1203,Z1203⟩,⟨(R u106 Z2177 106),(R Z5733 u112 112),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3085,Z6769,Z3085,Z3085⟩⟩,⟨⟨(R u16 Z665 16),(R Z4226 u112 112),(R u16 Z665 16),(R u16 Z665 16)⟩,⟨(R Z1495 u89 89),(R Z4979 u96 96),(R Z1495 u89 89),(R Z1495 u89 89)⟩,⟨Z2364,Z6030,Z2364,Z2364⟩,⟨Z3341,(R Z6929 u47 47),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3633,Z7244,(R u68 (R u65 Z62 65) 68)⟩,⟨Z950,(R Z4596 u112 112),Z950,Z950⟩,⟨Z1761,(R Z5251 u112 112),Z1761,Z1761⟩,⟨(R u53 Z2732 53),Z6406,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z270,Z3862,(R Z7587 u64 64),Z270⟩,⟨Z1115,(R Z4746 u78 78),Z1115,Z1115⟩,⟨(R u104 Z1965 104),(R Z5606 u96 96),(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z6622,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩⟩,⟨⟨(R u91 Z538 91),(R Z4047 u78 78),(R Z7788 u47 47),(R u91 Z538 91)⟩,⟨(R u90 Z1328 90),(R Z4856 u78 78),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨Z2221,Z5808,Z2221,Z2221⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6826 u47 47),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨Z719,(R Z4390 u109 109),Z719,Z719⟩,⟨(R Z1526 u26 26),Z5026,(R Z1526 u26 26),(R Z1526 u26 26)⟩,⟨(R (R (R Z2475 u40 40) u47 47) u64 64),(R Z6098 u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64),(R (R (R Z2475 u40 40) u47 47) u64 64)⟩,⟨Z3388,Z6996,Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3718,(R Z7289 u64 64),(R u4 Z146 4)⟩,⟨(R u4 Z990 4),(R Z4639 u109 109),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1816,Z5302,Z1816,Z1816⟩,⟨(R u117 Z2751 117),Z6466,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z323,Z3886,Z7652,Z323⟩,⟨Z1137,(R Z4767 u78 78),Z1137,Z1137⟩,⟨(R u104 Z2011 104),(R (R Z5637 u96 96) u112 112),(R u104 Z2011 104),(R u104 Z2011 104)⟩,⟨(R u121 Z2939 121),Z6696,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z587 68),Z4098,(R (R Z7847 u47 47) u64 64),(R u68 Z587 68)⟩,⟨(R u91 (R Z1388 u89 89) 91),(R (R Z4883 u78 78) u112 112),(R u91 (R Z1388 u89 89) 91),(R u91 (R Z1388 u89 89) 91)⟩,⟨Z2240,(R Z5842 u112 112),Z2240,Z2240⟩,⟨(R Z3206 u122 122),Z6865,(R Z3206 u122 122),(R Z3206 u122 122)⟩⟩,⟨⟨(R Z756 u80 80),(R Z4435 u96 96),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1573,(R Z5066 u112 112),Z1573,Z1573⟩,⟨(R Z2608 u122 122),(R Z6168 u64 64),(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3446,(R Z7031 u47 47),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3546,(R Z7117 u64 64),(R u1 Z10 1)⟩,⟨(R u1 Z814 1),(R Z4464 u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u16 Z1618 16),(R (R Z5165 u109 109) u112 112),(R u16 Z1618 16),(R u16 Z1618 16)⟩,⟨Z2674,Z6254,Z2674,Z2674⟩⟩,⟨⟨(R u68 Z171 68),Z3763,Z7365,(R u68 Z171 68)⟩,⟨(R u117 Z1059 117),Z4686,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1874 53),(R Z5552 u112 112),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2818 53),Z6534,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z387,(R Z4004 u78 78),(R Z7702 u47 47),Z387⟩,⟨Z1176,(R Z4821 u78 78),Z1176,Z1176⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5686 u109 109),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6737,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R Z651 u109 109),Z4170,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1450,Z4923,Z1450,Z1450⟩,⟨(R Z2319 u47 47),Z5990,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨Z3291,Z6908,Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3599,Z7180,(R u65 Z28 65)⟩,⟨(R u90 Z899 90),Z4510,(R u90 Z899 90),(R u90 Z899 90)⟩,⟨Z1718,Z5232,Z1718,Z1718⟩,⟨Z2707,Z6362,Z2707,Z2707⟩⟩,⟨⟨(R u65 Z214 65),Z3808,(R Z7511 u64 64),(R u65 Z214 65)⟩,⟨Z1098,Z4727,Z1098,Z1098⟩,⟨Z1944,Z5576,Z1944,Z1944⟩,⟨(R u120 Z2892 120),Z6582,(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨(R u106 (R u90 Z482 90) 106),(R Z4029 u78 78),Z7752,(R u106 (R u90 Z482 90) 106)⟩,⟨Z1209,(R (R Z4841 u78 78) u109 109),Z1209,Z1209⟩,⟨(R (R u106 Z2186 106) u122 122),Z5745,(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3095,Z6777,Z3095,Z3095⟩⟩,⟨⟨Z669,Z4234,Z669,Z669⟩,⟨(R Z1499 u89 89),(R (R Z4984 u96 96) u112 112),(R Z1499 u89 89),(R Z1499 u89 89)⟩,⟨(R u106 Z2391 106),Z6050,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3355,Z6967,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z88,Z3642,Z7252,Z88⟩,⟨(R u91 Z961 91),Z4610,(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1776,(R Z5278 u112 112),Z1776,Z1776⟩,⟨(R u117 Z2738 117),Z6418,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R Z279 u78 78),Z3874,(R Z7596 u64 64),(R Z279 u78 78)⟩,⟨Z1120,(R Z4751 u78 78),Z1120,Z1120⟩,⟨Z1975,(R Z5620 u96 96),Z1975,Z1975⟩,⟨(R u57 Z2917 57),Z6638,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u16 (R u4 Z551 4) 16),Z4054,(R Z7793 u64 64),(R u16 (R u4 Z551 4) 16)⟩,⟨(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R Z4869 u78 78) u112 112),(R (R u90 (R Z1338 u89 89) 90) u122 122),(R (R u90 (R Z1338 u89 89) 90) u122 122)⟩,⟨Z2225,(R (R Z5817 u109 109) u112 112),Z2225,Z2225⟩,⟨Z3158,(R Z6838 u64 64),Z3158,Z3158⟩⟩,⟨⟨Z744,Z4400,Z744,Z744⟩,⟨(R u90 Z1544 90),(R Z5036 u112 112),(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6114,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3415,Z7004,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3725,Z7316,(R u4 Z153 4)⟩,⟨(R u68 Z1006 68),(R Z4650 u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1827 4),Z5310,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2760 53),Z6486,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z330,(R Z3975 u78 78),Z7658,Z330⟩,⟨Z1151,(R Z4773 u78 78),Z1151,Z1151⟩,⟨Z2018,(R Z5642 u96 96),Z2018,Z2018⟩,⟨(R u57 Z2947 57),(R (R Z6705 u47 47) u64 64),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z602,Z4114,(R (R Z7852 u47 47) u64 64),Z602⟩,⟨(R u91 (R Z1393 u89 89) 91),(R (R Z4888 u78 78) u112 112),(R u91 (R Z1393 u89 89) 91),(R u91 (R Z1393 u89 89) 91)⟩,⟨Z2248,(R Z5850 u112 112),Z2248,Z2248⟩,⟨(R (R Z3232 u47 47) u64 64),(R Z6878 u47 47),(R (R Z3232 u47 47) u64 64),(R (R Z3232 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z762 16),(R (R Z4441 u96 96) u112 112),(R u16 Z762 16),(R u16 Z762 16)⟩,⟨(R u91 Z1591 91),(R Z5107 u109 109),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2623,Z6190,Z2623,Z2623⟩,⟨Z3470,(R Z7036 u64 64),Z3470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3581,Z7133,(R u1 Z14 1)⟩,⟨(R u65 Z843 65),(R Z4468 u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1659,(R Z5175 u112 112),Z1659,Z1659⟩,⟨(R Z2689 u56 56),Z6266,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨Z175,Z3784,Z7379,Z175⟩,⟨(R u117 Z1067 117),Z4691,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u53 Z1888 53),Z5557,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u53 Z2822 53),Z6544,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4014 u78 78),(R Z7729 u64 64),(R u65 Z415 65)⟩,⟨Z1180,(R (R Z4826 u78 78) u96 96),Z1180,Z1180⟩,⟨(R u121 Z2125 121),(R Z5692 u112 112),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3052,Z6744,Z3052,Z3052⟩⟩,⟨⟨(R u16 Z656 16),Z4186,(R u16 Z656 16),(R u16 Z656 16)⟩,⟨Z1469,(R Z4966 u96 96),Z1469,Z1469⟩,⟨Z2350,Z6010,Z2350,Z2350⟩,⟨(R (R Z3313 u96 96) u112 112),(R Z6914 u47 47),(R (R Z3313 u96 96) u112 112),(R (R Z3313 u96 96) u112 112)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3606,(R Z7212 u47 47),(R u65 Z32 65)⟩,⟨(R u90 Z908 90),(R Z4528 u112 112),(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R Z1736 u42 42),(R (R Z5239 u96 96) u109 109),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u53 Z2721 53),Z6382,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨Z228,Z3833,(R Z7530 u64 64),Z228⟩,⟨Z1103,(R Z4734 u78 78),Z1103,Z1103⟩,⟨(R u104 Z1951 104),(R Z5589 u96 96),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u120 Z2896 120),Z6594,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨(R Z517 u27 27),(R Z4038 u78 78),(R Z7762 u64 64),(R Z517 u27 27)⟩,⟨(R u120 Z1218 120),(R Z4846 u78 78),(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2198,(R Z5793 u109 109),Z2198,Z2198⟩,⟨(R Z3100 u122 122),(R Z6803 u47 47),(R Z3100 u122 122),(R Z3100 u122 122)⟩⟩,⟨⟨(R u16 Z706 16),Z4244,(R u16 Z706 16),(R u16 Z706 16)⟩,⟨Z1504,(R Z4989 u96 96),Z1504,Z1504⟩,⟨Z2446,Z6070,Z2446,Z2446⟩,⟨Z3373,Z6978,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3651,Z7261,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z4621 u109 109) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1787,(R Z5289 u109 109),Z1787,Z1787⟩,⟨(R u117 Z2742 117),Z6436,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z302,Z3878,Z7639,Z302⟩,⟨Z1124,(R Z4757 u78 78),Z1124,Z1124⟩,⟨(R Z2000 u40 40),(R (R (R Z5625 u96 96) u109 109) u112 112),(R Z2000 u40 40),(R Z2000 u40 40)⟩,⟨(R u57 Z2922 57),Z6674,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u4 Z560 4),(R Z4072 u96 96),(R Z7812 u47 47),(R u4 Z560 4)⟩,⟨(R u91 Z1374 91),(R Z4874 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨Z2232,(R (R Z5822 u109 109) u112 112),Z2232,Z2232⟩,⟨(R Z3180 u64 64),(R Z6845 u47 47),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z748,Z4418,Z748,Z748⟩,⟨Z1556,(R Z5041 u112 112),Z1556,Z1556⟩,⟨Z2560,Z6130,Z2560,Z2560⟩,⟨Z3424,Z7009,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3733,Z7333,(R u4 Z158 4)⟩,⟨(R u68 Z1013 68),(R Z4656 u112 112),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u4 Z1838 4),(R (R Z5514 u96 96) u112 112),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u120 (R u117 Z2780 117) 120),(R Z6492 u64 64),(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u4 Z335 4),(R Z3980 u78 78),(R Z7672 u64 64),(R u4 Z335 4)⟩,⟨Z1158,(R Z4778 u78 78),Z1158,Z1158⟩,⟨Z2029,(R Z5650 u96 96),Z2029,Z2029⟩,⟨(R u57 Z3000 57),(R Z6712 u64 64),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨Z615,Z4134,Z615,Z615⟩,⟨(R (R Z1415 u26 26) u27 27),(R Z4893 u78 78),(R (R Z1415 u26 26) u27 27),(R (R Z1415 u26 26) u27 27)⟩,⟨(R Z2264 u42 42),Z5861,(R Z2264 u42 42),(R Z2264 u42 42)⟩,⟨(R Z3237 u47 47),Z6888,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R u16 Z770 16),(R Z4445 u96 96),(R u16 Z770 16),(R u16 Z770 16)⟩,⟨Z1595,Z5113,Z1595,Z1595⟩,⟨Z2639,Z6206,Z2639,Z2639⟩,⟨Z3489,Z7049,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3586,(R Z7144 u64 64),(R u65 Z20 65)⟩,⟨Z871,(R Z4486 u112 112),Z871,Z871⟩,⟨(R u1 Z1672 1),Z5182,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u120 Z2697 120),(R Z6282 u47 47),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u1 Z186 1),Z3794,Z7393,(R u1 Z186 1)⟩,⟨Z1082,Z4704,Z1082,Z1082⟩,⟨(R u117 Z1907 117),(R Z5565 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u120 (R u117 Z2836 117) 120),(R Z6558 u47 47),(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4020 u78 78) u109 109),Z7736,(R u65 Z428 65)⟩,⟨Z1187,(R (R (R Z4831 u78 78) u96 96) u112 112),Z1187,Z1187⟩,⟨(R u106 Z2169 106),Z5722,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R Z3075 u64 64),(R Z6761 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z660,Z4206,Z660,Z660⟩,⟨Z1473,(R Z4972 u112 112),Z1473,Z1473⟩,⟨Z2357,(R Z6018 u47 47),Z2357,Z2357⟩,⟨Z3323,Z6922,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3615,Z7233,(R u4 (R u1 Z36 1) 4)⟩,⟨Z940,Z4546,Z940,Z940⟩,⟨(R u106 Z1746 106),(R Z5244 u96 96),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u53 Z2726 53),Z6394,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨Z251,Z3858,Z7568,Z251⟩,⟨Z1108,(R Z4742 u78 78),Z1108,Z1108⟩,⟨Z1959,(R Z5596 u96 96),Z1959,Z1959⟩,⟨(R u120 (R u104 Z2901 104) 120),Z6610,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u91 Z529 91),(R Z4042 u78 78),(R Z7766 u47 47),(R u91 Z529 91)⟩,⟨(R u57 Z1253 57),(R (R Z4851 u78 78) u109 109),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2215 u47 47),(R Z5800 u112 112),(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z3105,Z6818,Z3105,Z3105⟩⟩,⟨⟨(R u16 Z711 16),(R Z4370 u96 96),(R u16 Z711 16),(R u16 Z711 16)⟩,⟨Z1514,Z5000,Z1514,Z1514⟩,⟨(R (R Z2450 u109 109) u112 112),Z6088,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩,⟨Z3382,Z6985,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3683,(R Z7275 u47 47),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z984 4),(R Z4626 u109 109),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1808,(R Z5295 u112 112),Z1808,Z1808⟩,⟨(R u117 Z2747 117),Z6450,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z310,Z3882,Z7647,Z310⟩,⟨Z1128,(R Z4762 u78 78),Z1128,Z1128⟩,⟨(R u104 Z2005 104),(R (R Z5632 u96 96) u112 112),(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u57 Z2929 57),(R Z6688 u64 64),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z574 68),Z4088,(R Z7829 u64 64),(R u68 Z574 68)⟩,⟨(R u91 Z1384 91),(R (R Z4878 u78 78) u109 109),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2236,(R Z5830 u109 109),Z2236,Z2236⟩,⟨Z3199,Z6852,Z3199,Z3199⟩⟩,⟨⟨(R Z752 u80 80),(R Z4426 u96 96),(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1563,Z5050,Z1563,Z1563⟩,⟨Z2584,Z6156,Z2584,Z2584⟩,⟨Z3430,Z7020,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3739,Z7343,(R u68 Z163 68)⟩,⟨Z1023,(R Z4668 u112 112),Z1023,Z1023⟩,⟨(R u68 Z1854 68),(R Z5519 u96 96),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2784 117),Z6506,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨(R u4 Z346 4),(R Z3984 u78 78),(R Z7682 u47 47),(R u4 Z346 4)⟩,⟨Z1163,(R Z4783 u78 78),Z1163,Z1163⟩,⟨(R u120 (R u104 Z2066 104) 120),Z5660,(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u57 Z3011 57),Z6720,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨Z621,(R Z4140 u96 96),Z621,Z621⟩,⟨(R Z1420 u26 26),(R Z4901 u78 78),(R Z1420 u26 26),(R Z1420 u26 26)⟩,⟨(R u106 Z2271 106),Z5954,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨Z3247,Z6897,Z3247,Z3247⟩⟩,⟨⟨(R u16 Z774 16),(R Z4450 u96 96),(R u16 Z774 16),(R u16 Z774 16)⟩,⟨Z1599,(R Z5124 u96 96),Z1599,Z1599⟩,⟨Z2658,(R Z6224 u47 47),Z2658,Z2658⟩,⟨Z3500,(R Z7065 u47 47),Z3500,Z3500⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3531,Z7109,(R u1 Z7 1)⟩,⟨(R u16 Z783 16),(R Z4460 u96 96),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1612 16),(R Z5141 u112 112),(R u16 Z1612 16),(R u16 Z1612 16)⟩,⟨Z2668,Z6242,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z168 68),Z3759,Z7358,(R u68 Z168 68)⟩,⟨(R u117 Z1053 117),Z4681,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u104 (R u68 Z1863 68) 104),(R Z5535 u112 112),(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2789 117),Z6526,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R u68 Z372 68),(R (R Z3999 u78 78) u96 96),(R Z7694 u47 47),(R u68 Z372 68)⟩,⟨Z1172,(R (R Z4818 u78 78) u109 109),Z1172,Z1172⟩,⟨(R u57 Z2095 57),(R Z5681 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6731,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),(R Z4162 u112 112),(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u91 Z1430 91),Z4918,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2304,Z5978,Z2304,Z2304⟩,⟨Z3260,Z6905,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3594,Z7177,(R u65 Z25 65)⟩,⟨Z891,Z4502,Z891,Z891⟩,⟨(R u65 Z1703 65),Z5224,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u120 Z2704 120),Z6350,(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u65 Z208 65),Z3803,Z7503,(R u65 Z208 65)⟩,⟨Z1095,Z4721,Z1095,Z1095⟩,⟨Z1931,(R Z5571 u112 112),Z1931,Z1931⟩,⟨(R u117 Z2847 117),(R Z6568 u64 64),(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z464 u26 26) u42 42),(R Z4026 u78 78),Z7746,(R (R Z464 u26 26) u42 42)⟩,⟨(R Z1204 u56 56),(R (R Z4837 u78 78) u96 96),(R Z1204 u56 56),(R Z1204 u56 56)⟩,⟨(R u106 Z2180 106),(R Z5735 u112 112),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3086,Z6774,Z3086,Z3086⟩⟩,⟨⟨(R u16 Z666 16),(R Z4228 u112 112),(R u16 Z666 16),(R u16 Z666 16)⟩,⟨(R Z1496 u89 89),(R Z4980 u96 96),(R Z1496 u89 89),(R Z1496 u89 89)⟩,⟨Z2368,Z6034,Z2368,Z2368⟩,⟨Z3351,(R Z6931 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3635,(R Z7245 u47 47),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u91 Z952 91),Z4598,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1765,Z5255,Z1765,Z1765⟩,⟨(R u53 Z2735 53),Z6410,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R Z275 u78 78),Z3866,Z7588,(R Z275 u78 78)⟩,⟨Z1116,(R Z4748 u78 78),Z1116,Z1116⟩,⟨(R u104 Z1966 104),(R Z5607 u96 96),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u120 Z2907 120),(R Z6626 u64 64),(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩,⟨⟨Z541,(R Z4048 u78 78),(R Z7790 u64 64),Z541⟩,⟨(R u90 Z1331 90),(R Z4857 u78 78),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2222,Z5809,Z2222,Z2222⟩,⟨(R u121 (R u117 Z3136 117) 121),(R Z6828 u64 64),(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨Z722,(R Z4394 u112 112),Z722,Z722⟩,⟨(R u90 Z1531 90),(R (R Z5029 u109 109) u112 112),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2507,(R Z6100 u64 64),Z2507,Z2507⟩,⟨Z3390,Z6997,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3719,(R Z7290 u47 47),(R u4 Z147 4)⟩,⟨(R u68 Z999 68),(R Z4642 u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1817,Z5304,Z1817,Z1817⟩,⟨(R u117 Z2752 117),Z6478,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z327,(R Z3894 u78 78),Z7655,Z327⟩,⟨Z1143,(R Z4770 u78 78),Z1143,Z1143⟩,⟨(R u104 Z2012 104),(R Z5638 u96 96),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u121 Z2940 121),(R Z6698 u64 64),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4102,(R Z7848 u64 64),(R u68 Z592 68)⟩,⟨(R u91 (R Z1389 u89 89) 91),(R (R Z4884 u78 78) u112 112),(R u91 (R Z1389 u89 89) 91),(R u91 (R Z1389 u89 89) 91)⟩,⟨Z2241,(R Z5844 u112 112),Z2241,Z2241⟩,⟨(R Z3207 u122 122),Z6874,(R Z3207 u122 122),(R Z3207 u122 122)⟩⟩,⟨⟨Z757,(R (R Z4437 u96 96) u109 109),Z757,Z757⟩,⟨(R Z1574 u27 27),Z5070,(R Z1574 u27 27),(R Z1574 u27 27)⟩,⟨(R Z2610 u122 122),Z6170,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3451,(R Z7033 u64 64),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3547,Z7119,(R u1 Z11 1)⟩,⟨(R u1 Z823 1),(R Z4465 u96 96),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u16 Z1620 16),(R Z5169 u109 109),(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2675,Z6256,Z2675,Z2675⟩⟩,⟨⟨(R u68 Z172 68),Z3775,Z7366,(R u68 Z172 68)⟩,⟨(R u117 Z1062 117),Z4688,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1879 53),Z5553,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u53 Z2819 53),Z6536,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4005 u78 78),(R Z7704 u64 64),(R u1 Z389 1)⟩,⟨Z1177,(R Z4823 u78 78),Z1177,Z1177⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5687 u112 112),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u121 Z3039 121),Z6738,(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u16 Z653 16),Z4178,(R u16 Z653 16),(R u16 Z653 16)⟩,⟨Z1453,(R Z4924 u96 96),Z1453,Z1453⟩,⟨Z2320,Z5994,Z2320,Z2320⟩,⟨(R u120 Z3292 120),Z6909,(R u120 Z3292 120),(R u120 Z3292 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3601,Z7184,(R u65 Z29 65)⟩,⟨(R u90 Z901 90),Z4518,(R u90 Z901 90),(R u90 Z901 90)⟩,⟨Z1724,Z5234,Z1724,Z1724⟩,⟨(R u120 Z2709 120),Z6366,(R u120 Z2709 120),(R u120 Z2709 120)⟩⟩,⟨⟨(R u65 Z218 65),Z3809,Z7518,(R u65 Z218 65)⟩,⟨Z1100,Z4728,Z1100,Z1100⟩,⟨(R Z1945 u40 40),Z5584,(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z6586,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩⟩,⟨⟨Z493,(R Z4030 u78 78),(R Z7753 u64 64),Z493⟩,⟨Z1211,(R (R Z4842 u78 78) u112 112),Z1211,Z1211⟩,⟨(R (R u106 Z2187 106) u122 122),Z5750,(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3097,(R Z6778 u64 64),Z3097,Z3097⟩⟩,⟨⟨Z671,Z4236,Z671,Z671⟩,⟨Z1500,(R Z4985 u96 96),Z1500,Z1500⟩,⟨(R (R (R Z2398 u78 78) u109 109) u112 112),Z6054,(R (R (R Z2398 u78 78) u109 109) u112 112),(R (R (R Z2398 u78 78) u109 109) u112 112)⟩,⟨Z3357,(R Z6970 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3644,Z7253,(R u4 (R u1 Z89 1) 4)⟩,⟨Z966,Z4612,Z966,Z966⟩,⟨Z1777,Z5282,Z1777,Z1777⟩,⟨(R u117 Z2739 117),Z6422,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R Z280 u78 78),Z3875,Z7601,(R Z280 u78 78)⟩,⟨Z1121,(R Z4754 u78 78),Z1121,Z1121⟩,⟨Z1977,(R Z5622 u96 96),Z1977,Z1977⟩,⟨(R u57 Z2918 57),(R Z6642 u47 47),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u4 Z554 4),Z4056,(R (R Z7795 u47 47) u64 64),(R u4 Z554 4)⟩,⟨(R (R u90 (R Z1339 u89 89) 90) u122 122),(R Z4870 u78 78),(R (R u90 (R Z1339 u89 89) 90) u122 122),(R (R u90 (R Z1339 u89 89) 90) u122 122)⟩,⟨Z2226,(R (R Z5818 u109 109) u112 112),Z2226,Z2226⟩,⟨Z3175,Z6839,Z3175,Z3175⟩⟩,⟨⟨Z745,Z4410,Z745,Z745⟩,⟨(R (R Z1550 u78 78) u96 96),(R Z5037 u112 112),(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6118,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3417,Z7005,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3727,Z7328,(R u4 Z154 4)⟩,⟨(R u68 Z1008 68),(R Z4652 u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u4 Z1828 4),(R Z5509 u96 96),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2761 53),(R Z6489 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z332,(R Z3976 u78 78),(R Z7659 u64 64),Z332⟩,⟨Z1153,(R Z4775 u78 78),Z1153,Z1153⟩,⟨Z2021,(R Z5644 u96 96),Z2021,Z2021⟩,⟨(R u57 Z2948 57),(R (R Z6706 u47 47) u64 64),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z603,Z4118,Z603,Z603⟩,⟨Z1394,(R Z4889 u78 78),Z1394,Z1394⟩,⟨Z2250,(R Z5851 u112 112),Z2250,Z2250⟩,⟨(R Z3233 u64 64),Z6879,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨(R u16 Z765 16),(R (R Z4442 u96 96) u112 112),(R u16 Z765 16),(R u16 Z765 16)⟩,⟨(R u91 Z1592 91),(R Z5108 u112 112),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2634,Z6194,Z2634,Z2634⟩,⟨Z3471,Z7042,Z3471,Z3471⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3582,(R Z7134 u47 47),(R u1 Z15 1)⟩,⟨(R u65 Z849 65),Z4470,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1663 1),(R Z5176 u112 112),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R Z2691 u56 56),Z6274,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u1 Z176 1),Z3786,Z7388,(R u1 Z176 1)⟩,⟨(R u117 Z1069 117),Z4692,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u53 Z1891 53),(R (R Z5559 u109 109) u112 112),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6550,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4016 u78 78),(R (R Z7731 u47 47) u64 64),(R u65 Z418 65)⟩,⟨Z1181,(R (R Z4827 u78 78) u96 96),Z1181,Z1181⟩,⟨(R u106 Z2163 106),Z5699,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨Z3072,(R Z6745 u47 47),Z3072,Z3072⟩⟩,⟨⟨Z657,Z4198,Z657,Z657⟩,⟨Z1470,Z4968,Z1470,Z1470⟩,⟨Z2351,Z6014,Z2351,Z2351⟩,⟨Z3317,(R Z6916 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3611,(R Z7224 u47 47),(R u65 Z33 65)⟩,⟨Z913,Z4530,Z913,Z913⟩,⟨(R Z1738 u42 42),(R (R Z5240 u96 96) u112 112),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨(R u53 Z2722 53),Z6386,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z248,Z3835,(R Z7538 u64 64),Z248⟩,⟨Z1104,(R Z4737 u78 78),Z1104,Z1104⟩,⟨(R u104 Z1952 104),(R (R Z5590 u96 96) u109 109),(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),(R Z6598 u64 64),(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩⟩,⟨⟨(R Z518 u27 27),(R Z4039 u78 78),(R Z7763 u47 47),(R Z518 u27 27)⟩,⟨(R u120 Z1221 120),(R Z4847 u78 78),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨(R Z2210 u47 47),(R Z5794 u109 109),(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨(R Z3101 u122 122),(R Z6805 u64 64),(R Z3101 u122 122),(R Z3101 u122 122)⟩⟩,⟨⟨(R u16 Z707 16),Z4246,(R u16 Z707 16),(R u16 Z707 16)⟩,⟨Z1508,(R Z4990 u96 96),Z1508,Z1508⟩,⟨Z2447,Z6074,Z2447,Z2447⟩,⟨Z3375,(R Z6979 u47 47),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3671,(R Z7262 u47 47),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u4 Z978 4),(R (R Z4622 u109 109) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1788,(R Z5290 u109 109),Z1788,Z1788⟩,⟨(R u117 Z2743 117),(R Z6438 u47 47),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z303,Z3879,(R Z7640 u47 47),Z303⟩,⟨Z1125,(R Z4759 u78 78),Z1125,Z1125⟩,⟨(R (R Z2001 u40 40) u47 47),(R (R Z5629 u96 96) u109 109),(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R u57 Z2926 57),(R Z6678 u47 47),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u16 (R u4 Z563 4) 16),Z4076,(R Z7824 u47 47),(R u16 (R u4 Z563 4) 16)⟩,⟨(R u91 Z1375 91),(R Z4875 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨Z2233,(R Z5823 u109 109),Z2233,Z2233⟩,⟨(R Z3181 u64 64),Z6846,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z749,(R Z4421 u96 96),Z749,Z749⟩,⟨Z1557,Z5042,Z1557,Z1557⟩,⟨Z2576,Z6138,Z2576,Z2576⟩,⟨Z3425,Z7014,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3735,Z7339,(R u68 Z160 68)⟩,⟨(R u68 Z1015 68),(R Z4662 u112 112),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1848 68),(R Z5515 u96 96),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6494,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u16 (R u4 Z339 4) 16),(R Z3981 u78 78),Z7678,(R u16 (R u4 Z339 4) 16)⟩,⟨Z1160,(R Z4779 u78 78),Z1160,Z1160⟩,⟨(R u120 (R u104 Z2059 104) 120),(R Z5651 u96 96),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z3001 57),Z6713,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨Z618,Z4136,Z618,Z618⟩,⟨(R (R Z1417 u26 26) u27 27),(R Z4895 u78 78),(R (R Z1417 u26 26) u27 27),(R (R Z1417 u26 26) u27 27)⟩,⟨(R Z2266 u42 42),Z5862,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨Z3243,Z6890,Z3243,Z3243⟩⟩,⟨⟨(R u16 Z771 16),(R Z4446 u96 96),(R u16 Z771 16),(R u16 Z771 16)⟩,⟨(R u91 Z1596 91),Z5114,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2646,Z6214,Z2646,Z2646⟩,⟨Z3491,(R Z7050 u47 47),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3587,(R Z7167 u47 47),(R u65 Z21 65)⟩,⟨(R Z885 u26 26),Z4490,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u65 Z1689 65),Z5186,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u120 Z2698 120),(R Z6284 u47 47),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u1 Z193 1),Z3795,(R Z7394 u64 64),(R u1 Z193 1)⟩,⟨Z1087,Z4705,Z1087,Z1087⟩,⟨(R u117 Z1909 117),(R Z5566 u112 112),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2843 117),(R Z6560 u47 47),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4021 u78 78) u112 112),Z7737,(R u65 Z431 65)⟩,⟨Z1190,(R (R Z4832 u78 78) u96 96),Z1190,Z1190⟩,⟨(R u106 Z2171 106),(R (R Z5725 u109 109) u112 112),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R Z3077 u64 64),(R Z6763 u64 64),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z662,Z4210,Z662,Z662⟩,⟨Z1476,Z4976,Z1476,Z1476⟩,⟨Z2358,Z6022,Z2358,Z2358⟩,⟨Z3331,Z6923,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3619,Z7234,(R u4 (R u1 Z37 1) 4)⟩,⟨(R Z941 u27 27),Z4550,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨(R u106 Z1749 106),(R Z5245 u96 96),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u53 Z2728 53),(R Z6398 u64 64),(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨Z254,Z3859,Z7574,Z254⟩,⟨Z1110,(R (R Z4743 u78 78) u109 109),Z1110,Z1110⟩,⟨(R u104 Z1961 104),(R Z5597 u96 96),(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u120 (R u104 Z2902 104) 120),Z6614,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩⟩,⟨⟨(R u91 Z531 91),(R Z4043 u78 78),(R (R Z7767 u47 47) u64 64),(R u91 Z531 91)⟩,⟨(R u57 Z1254 57),(R (R Z4852 u78 78) u112 112),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2216,(R Z5801 u112 112),Z2216,Z2216⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6819,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u16 Z713 16),(R Z4372 u96 96),(R u16 Z713 16),(R u16 Z713 16)⟩,⟨Z1515,(R Z5005 u112 112),Z1515,Z1515⟩,⟨(R (R Z2451 u109 109) u112 112),(R Z6090 u47 47),(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩,⟨Z3384,(R Z6989 u47 47),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3684,(R Z7284 u47 47),(R u4 Z143 4)⟩,⟨(R u4 Z986 4),(R Z4628 u109 109),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1813,(R Z5296 u112 112),Z1813,Z1813⟩,⟨(R u117 Z2748 117),Z6454,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z315,Z3883,Z7648,Z315⟩,⟨Z1129,(R Z4763 u78 78),Z1129,Z1129⟩,⟨(R u104 Z2007 104),(R (R Z5633 u96 96) u112 112),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u121 Z2935 121),(R Z6690 u47 47),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4092 u109 109),(R (R Z7831 u47 47) u64 64),(R u68 Z580 68)⟩,⟨(R u91 Z1385 91),(R (R Z4880 u78 78) u109 109),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2237,(R Z5835 u109 109),Z2237,Z2237⟩,⟨Z3200,Z6854,Z3200,Z3200⟩⟩,⟨⟨(R Z753 u80 80),(R Z4428 u96 96),(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1567,Z5055,Z1567,Z1567⟩,⟨Z2585,(R Z6158 u47 47),Z2585,Z2585⟩,⟨Z3441,(R Z7021 u64 64),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3741,Z7349,(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R Z4670 u112 112),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u104 (R u68 Z1857 68) 104),(R Z5520 u96 96),(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2785 117),Z6514,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u16 (R u4 Z351 4) 16),(R Z3994 u78 78),(R Z7684 u64 64),(R u16 (R u4 Z351 4) 16)⟩,⟨Z1165,(R (R Z4813 u78 78) u96 96),Z1165,Z1165⟩,⟨(R u120 (R u104 Z2068 104) 120),(R Z5672 u109 109),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z3013 57),Z6722,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨Z637,Z4142,Z637,Z637⟩,⟨(R u91 (R u90 Z1422 90) 91),(R Z4902 u78 78),(R u91 (R u90 Z1422 90) 91),(R u91 (R u90 Z1422 90) 91)⟩,⟨(R u106 Z2272 106),Z5958,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨Z3254,(R Z6898 u47 47),Z3254,Z3254⟩⟩,⟨⟨(R u16 Z777 16),(R Z4452 u96 96),(R u16 Z777 16),(R u16 Z777 16)⟩,⟨(R Z1603 u96 96),(R Z5125 u96 96),(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2660,Z6226,Z2660,Z2660⟩,⟨Z3501,(R Z7067 u64 64),Z3501,Z3501⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3540,Z7114,(R u1 Z8 1)⟩,⟨(R u16 Z784 16),(R Z4461 u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1614 16),(R Z5158 u112 112),(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨Z2669,Z6246,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z169 68),Z3761,(R Z7359 u47 47),(R u68 Z169 68)⟩,⟨(R u117 Z1056 117),Z4682,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u68 Z1864 68),Z5540,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2806,(R Z6530 u64 64),Z2806,Z2806⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),(R (R Z4000 u78 78) u96 96),(R Z7696 u64 64),(R u104 (R u68 Z373 68) 104)⟩,⟨Z1174,(R (R Z4819 u78 78) u112 112),Z1174,Z1174⟩,⟨(R u57 Z2100 57),(R Z5684 u109 109),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u121 Z3036 121),Z6732,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z4166,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R u90 Z1436 90),Z4919,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2316 u47 47),Z5982,(R Z2316 u47 47),(R Z2316 u47 47)⟩,⟨Z3261,Z6906,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3595,Z7178,(R u65 Z26 65)⟩,⟨(R u90 Z892 90),Z4504,(R u90 Z892 90),(R u90 Z892 90)⟩,⟨Z1706,Z5226,Z1706,Z1706⟩,⟨(R u120 Z2705 120),Z6354,(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u65 Z212 65),Z3805,Z7508,(R u65 Z212 65)⟩,⟨Z1096,Z4722,Z1096,Z1096⟩,⟨Z1933,Z5572,Z1933,Z1933⟩,⟨(R u117 Z2848 117),Z6570,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨(R (R Z466 u26 26) u42 42),(R Z4027 u78 78),(R Z7747 u64 64),(R (R Z466 u26 26) u42 42)⟩,⟨(R Z1207 u56 56),(R Z4838 u78 78),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z5736 u112 112),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3087,Z6775,Z3087,Z3087⟩⟩,⟨⟨(R u16 Z667 16),Z4230,(R u16 Z667 16),(R u16 Z667 16)⟩,⟨Z1497,(R Z4982 u96 96),Z1497,Z1497⟩,⟨(R Z2369 u42 42),Z6038,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨Z3352,Z6952,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3637,(R Z7247 u64 64),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u91 Z954 91),Z4600,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1770,(R Z5261 u112 112),Z1770,Z1770⟩,⟨(R u53 Z2736 53),Z6412,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R Z276 u78 78),Z3868,Z7593,(R Z276 u78 78)⟩,⟨Z1118,(R Z4749 u78 78),Z1118,Z1118⟩,⟨Z1969,(R (R Z5617 u96 96) u109 109),Z1969,Z1969⟩,⟨(R u57 Z2914 57),(R Z6628 u64 64),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z546,Z4050,(R Z7791 u47 47),Z546⟩,⟨(R (R u90 (R Z1336 u89 89) 90) u122 122),(R Z4858 u78 78),(R (R u90 (R Z1336 u89 89) 90) u122 122),(R (R u90 (R Z1336 u89 89) 90) u122 122)⟩,⟨Z2223,Z5814,Z2223,Z2223⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6829,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z742,(R Z4396 u112 112),Z742,Z742⟩,⟨(R u90 Z1533 90),(R Z5034 u109 109),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6102,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3412,(R Z6998 u47 47),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3721,(R (R Z7291 u47 47) u64 64),(R u4 Z150 4)⟩,⟨(R u68 Z1002 68),(R Z4644 u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1818,Z5305,Z1818,Z1818⟩,⟨(R u53 Z2758 53),Z6480,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨Z328,(R Z3922 u96 96),Z7656,Z328⟩,⟨Z1146,(R (R Z4771 u78 78) u96 96),Z1146,Z1146⟩,⟨(R u104 Z2013 104),(R Z5640 u96 96),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u121 Z2942 121),(R Z6700 u64 64),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z595 u80 80),Z4104,(R Z7849 u47 47),(R Z595 u80 80)⟩,⟨(R u91 (R Z1390 u89 89) 91),(R (R Z4886 u78 78) u112 112),(R u91 (R Z1390 u89 89) 91),(R u91 (R Z1390 u89 89) 91)⟩,⟨Z2242,(R Z5845 u112 112),Z2242,Z2242⟩,⟨(R Z3209 u122 122),Z6876,(R Z3209 u122 122),(R Z3209 u122 122)⟩⟩,⟨⟨(R u16 Z759 16),(R (R Z4438 u96 96) u109 109),(R u16 Z759 16),(R u16 Z759 16)⟩,⟨(R Z1576 u27 27),(R Z5102 u96 96),(R Z1576 u27 27),(R Z1576 u27 27)⟩,⟨(R Z2611 u122 122),Z6178,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3456,(R Z7034 u47 47),Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3548,Z7124,(R u1 Z12 1)⟩,⟨(R u1 Z825 1),(R Z4466 u96 96),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u16 Z1623 16),(R Z5172 u112 112),(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨Z2680,Z6260,Z2680,Z2680⟩⟩,⟨⟨(R u68 Z173 68),Z3778,(R Z7367 u47 47),(R u68 Z173 68)⟩,⟨(R u117 Z1064 117),Z4689,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u53 Z1883 53),Z5554,(R u53 Z1883 53),(R u53 Z1883 53)⟩,⟨(R u53 Z2820 53),Z6538,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4006 u78 78),(R Z7726 u64 64),(R u1 Z392 1)⟩,⟨Z1178,(R Z4824 u78 78),Z1178,Z1178⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5690 u112 112),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6739,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u16 Z654 16),Z4182,(R u16 Z654 16),(R u16 Z654 16)⟩,⟨Z1459,(R Z4930 u112 112),Z1459,Z1459⟩,⟨(R Z2321 u47 47),Z5998,(R Z2321 u47 47),(R Z2321 u47 47)⟩,⟨(R u120 Z3295 120),Z6910,(R u120 Z3295 120),(R u120 Z3295 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3602,(R Z7185 u47 47),(R u65 Z30 65)⟩,⟨Z903,(R Z4522 u109 109),Z903,Z903⟩,⟨(R Z1734 u42 42),(R Z5236 u96 96),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u120 Z2710 120),Z6370,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u65 Z219 65),Z3823,Z7522,(R u65 Z219 65)⟩,⟨Z1101,Z4730,Z1101,Z1101⟩,⟨(R Z1948 u40 40),Z5585,(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u120 Z2894 120),(R Z6590 u47 47),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨(R Z514 u27 27),(R Z4031 u78 78),Z7759,(R Z514 u27 27)⟩,⟨(R u120 Z1212 120),(R Z4843 u78 78),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R (R u106 Z2188 106) u122 122),Z5751,(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3098,Z6798,Z3098,Z3098⟩⟩,⟨⟨Z677,Z4242,Z677,Z677⟩,⟨Z1502,(R Z4986 u96 96),Z1502,Z1502⟩,⟨Z2444,Z6058,Z2444,Z2444⟩,⟨Z3359,Z6972,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3645,(R Z7254 u47 47),(R u4 (R u1 Z90 1) 4)⟩,⟨Z970,Z4614,Z970,Z970⟩,⟨Z1779,Z5283,Z1779,Z1779⟩,⟨(R u117 Z2740 117),Z6430,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z281,Z3876,(R Z7604 u64 64),Z281⟩,⟨Z1122,(R (R Z4755 u78 78) u96 96),Z1122,Z1122⟩,⟨Z1990,(R Z5623 u96 96),Z1990,Z1990⟩,⟨(R u57 Z2920 57),Z6646,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u4 Z555 4),Z4068,Z7799,(R u4 Z555 4)⟩,⟨(R u91 Z1372 91),(R Z4871 u78 78),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨Z2228,(R (R Z5820 u109 109) u112 112),Z2228,Z2228⟩,⟨Z3176,Z6843,Z3176,Z3176⟩⟩,⟨⟨Z746,Z4414,Z746,Z746⟩,⟨Z1553,(R Z5039 u112 112),Z1553,Z1553⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6122,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3418,(R Z7006 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3729,(R Z7331 u64 64),(R u4 Z156 4)⟩,⟨(R u68 Z1010 68),(R Z4653 u112 112),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u4 Z1833 4),(R Z5512 u96 96),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2762 53),(R Z6490 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z333,(R Z3977 u78 78),(R Z7666 u64 64),Z333⟩,⟨Z1155,(R (R Z4776 u78 78) u109 109),Z1155,Z1155⟩,⟨Z2022,(R Z5645 u96 96),Z2022,Z2022⟩,⟨(R u57 Z2951 57),(R (R Z6708 u47 47) u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z607,Z4120,Z607,Z607⟩,⟨Z1412,(R Z4891 u78 78),Z1412,Z1412⟩,⟨Z2259,(R Z5852 u112 112),Z2259,Z2259⟩,⟨(R (R Z3234 u47 47) u64 64),(R Z6880 u64 64),(R (R Z3234 u47 47) u64 64),(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨(R u16 Z766 16),(R (R Z4443 u96 96) u112 112),(R u16 Z766 16),(R u16 Z766 16)⟩,⟨Z1593,Z5109,Z1593,Z1593⟩,⟨Z2635,Z6198,Z2635,Z2635⟩,⟨Z3472,Z7043,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3583,(R Z7136 u64 64),(R u1 Z16 1)⟩,⟨(R Z859 u89 89),Z4478,(R Z859 u89 89),(R Z859 u89 89)⟩,⟨(R u1 Z1666 1),(R Z5177 u112 112),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2692 u56 56),Z6278,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u1 Z180 1),Z3787,(R Z7391 u64 64),(R u1 Z180 1)⟩,⟨Z1070,Z4698,Z1070,Z1070⟩,⟨(R u117 Z1900 117),(R Z5560 u109 109),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 (R u117 Z2834 117) 120),Z6554,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4017 u78 78) u109 109),Z7733,(R u65 Z422 65)⟩,⟨Z1182,(R (R Z4829 u78 78) u96 96),Z1182,Z1182⟩,⟨(R u106 Z2164 106),Z5706,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R Z3073 u64 64),(R Z6747 u64 64),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z658,(R Z4202 u96 96),Z658,Z658⟩,⟨Z1471,Z4970,Z1471,Z1471⟩,⟨Z2352,Z6016,Z2352,Z2352⟩,⟨Z3319,Z6920,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3613,Z7227,(R u65 Z34 65)⟩,⟨Z917,Z4534,Z917,Z917⟩,⟨(R u106 Z1743 106),(R Z5241 u96 96),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R u53 Z2724 53),Z6388,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z249,Z3837,Z7542,Z249⟩,⟨Z1105,(R (R Z4738 u78 78) u96 96),Z1105,Z1105⟩,⟨(R u104 Z1954 104),(R (R Z5591 u96 96) u112 112),(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u120 (R u104 Z2899 104) 120),(R Z6600 u64 64),(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩⟩,⟨⟨(R Z519 u27 27),(R Z4040 u78 78),Z7764,(R Z519 u27 27)⟩,⟨(R u120 Z1224 120),(R Z4848 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R Z2212 u47 47),(R Z5797 u112 112),(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨(R Z3102 u122 122),Z6809,(R Z3102 u122 122),(R Z3102 u122 122)⟩⟩,⟨⟨(R u16 Z708 16),Z4250,(R u16 Z708 16),(R u16 Z708 16)⟩,⟨Z1509,(R Z4994 u109 109),Z1509,Z1509⟩,⟨(R (R Z2448 u109 109) u112 112),Z6082,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩,⟨Z3376,Z6980,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3675,(R Z7264 u64 64),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u4 Z980 4),(R (R Z4623 u109 109) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1789,(R Z5292 u112 112),Z1789,Z1789⟩,⟨(R u117 Z2744 117),Z6442,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z304,Z3880,(R Z7642 u64 64),Z304⟩,⟨Z1126,(R (R Z4760 u78 78) u109 109),Z1126,Z1126⟩,⟨(R Z2003 u47 47),(R (R Z5630 u96 96) u109 109),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u57 Z2927 57),Z6682,(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u16 (R u4 Z564 4) 16),Z4080,(R Z7826 u64 64),(R u16 (R u4 Z564 4) 16)⟩,⟨(R u91 Z1376 91),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u91 Z1376 91),(R u91 Z1376 91)⟩,⟨Z2234,(R Z5826 u109 109),Z2234,Z2234⟩,⟨(R Z3182 u64 64),(R Z6847 u64 64),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z750,(R Z4422 u96 96),Z750,Z750⟩,⟨Z1561,Z5046,Z1561,Z1561⟩,⟨Z2581,Z6142,Z2581,Z2581⟩,⟨Z3427,Z7017,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3737,(R Z7340 u47 47),(R u68 Z161 68)⟩,⟨(R u68 Z1016 68),(R Z4664 u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u104 (R u68 Z1851 68) 104),(R Z5516 u96 96),(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6498,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u4 Z340 4),(R Z3982 u78 78),(R Z7679 u47 47),(R u4 Z340 4)⟩,⟨Z1161,(R Z4781 u78 78),Z1161,Z1161⟩,⟨(R u104 Z2060 104),(R Z5652 u96 96),(R u104 Z2060 104),(R u104 Z2060 104)⟩,⟨(R u57 Z3002 57),Z6718,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨Z619,(R Z4138 u96 96),Z619,Z619⟩,⟨(R (R Z1418 u26 26) u27 27),(R Z4896 u78 78),(R (R Z1418 u26 26) u27 27),(R (R Z1418 u26 26) u27 27)⟩,⟨(R Z2268 u42 42),Z5866,(R Z2268 u42 42),(R Z2268 u42 42)⟩,⟨Z3244,Z6891,Z3244,Z3244⟩⟩,⟨⟨(R u16 Z772 16),(R Z4448 u96 96),(R u16 Z772 16),(R u16 Z772 16)⟩,⟨(R u91 Z1597 91),(R (R Z5120 u96 96) u112 112),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2647,Z6218,Z2647,Z2647⟩,⟨Z3495,Z7058,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R Z7169 u64 64),(R u65 Z22 65)⟩,⟨Z887,Z4492,Z887,Z887⟩,⟨(R u65 Z1692 65),Z5191,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u120 Z2699 120),Z6286,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u65 Z202 65),Z3799,(R (R Z7396 u47 47) u64 64),(R u65 Z202 65)⟩,⟨Z1088,Z4706,Z1088,Z1088⟩,⟨(R u117 Z1913 117),(R Z5567 u112 112),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u117 Z2844 117),Z6562,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨(R Z436 u89 89),(R (R Z4022 u78 78) u112 112),Z7739,(R Z436 u89 89)⟩,⟨Z1193,(R (R Z4833 u78 78) u96 96),Z1193,Z1193⟩,⟨(R u106 Z2173 106),(R Z5730 u109 109),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R Z3078 u64 64),Z6767,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R u16 Z663 16),Z4218,(R u16 Z663 16),(R u16 Z663 16)⟩,⟨Z1481,Z4977,Z1481,Z1481⟩,⟨Z2362,(R Z6026 u64 64),Z2362,Z2362⟩,⟨Z3337,Z6924,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3620,(R Z7235 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u91 Z945 91),(R Z4590 u109 109),(R u91 Z945 91),(R u91 Z945 91)⟩,⟨Z1750,(R Z5246 u96 96),Z1750,Z1750⟩,⟨(R u53 Z2729 53),(R Z6400 u64 64),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z257,Z3860,Z7576,Z257⟩,⟨Z1113,(R (R Z4744 u78 78) u112 112),Z1113,Z1113⟩,⟨(R u104 Z1963 104),(R (R Z5601 u96 96) u112 112),(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u120 Z2903 120),Z6616,(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩,⟨⟨Z532,(R Z4044 u78 78),(R Z7768 u64 64),Z532⟩,⟨(R u90 Z1325 90),(R Z4853 u78 78),(R u90 Z1325 90),(R u90 Z1325 90)⟩,⟨Z2219,Z5804,Z2219,Z2219⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6820,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨Z716,Z4374,Z716,Z716⟩,⟨Z1516,Z5011,Z1516,Z1516⟩,⟨(R Z2452 u112 112),(R Z6092 u47 47),(R Z2452 u112 112),(R Z2452 u112 112)⟩,⟨Z3385,(R Z6991 u64 64),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3686,(R Z7286 u64 64),(R u4 Z144 4)⟩,⟨(R u4 Z987 4),(R Z4630 u109 109),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1814,(R Z5297 u112 112),Z1814,Z1814⟩,⟨(R u117 Z2749 117),Z6457,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z321,Z3884,(R Z7649 u47 47),Z321⟩,⟨Z1134,(R Z4765 u78 78),Z1134,Z1134⟩,⟨(R u104 Z2008 104),(R (R Z5635 u96 96) u112 112),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u121 Z2936 121),(R Z6692 u47 47),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4094 u112 112),(R Z7843 u47 47),(R u68 Z581 68)⟩,⟨(R u91 Z1386 91),(R (R Z4881 u78 78) u109 109),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨Z2238,(R Z5840 u112 112),Z2238,Z2238⟩,⟨Z3204,(R Z6855 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R Z754 u80 80),(R Z4433 u96 96),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1568,Z5056,Z1568,Z1568⟩,⟨Z2602,Z6162,Z2602,Z2602⟩,⟨Z3443,(R Z7028 u47 47),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3745,(R Z7352 u64 64),(R u68 Z165 68)⟩,⟨(R u53 Z1030 53),(R Z4671 u112 112),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨(R u68 Z1859 68),(R Z5525 u112 112),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2786 117),Z6518,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u68 Z361 68),(R Z3996 u78 78),(R (R Z7686 u47 47) u64 64),(R u68 Z361 68)⟩,⟨Z1166,(R Z4814 u78 78),Z1166,Z1166⟩,⟨(R u120 (R u104 Z2072 104) 120),(R Z5673 u112 112),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u121 Z3026 121),Z6723,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨Z639,Z4146,Z639,Z639⟩,⟨(R u91 (R u90 Z1423 90) 91),(R Z4903 u78 78),(R u91 (R u90 Z1423 90) 91),(R u91 (R u90 Z1423 90) 91)⟩,⟨(R u106 Z2282 106),Z5962,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3256,(R Z6900 u64 64),Z3256,Z3256⟩⟩,⟨⟨(R u16 Z778 16),(R Z4457 u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1607,(R Z5126 u96 96),Z1607,Z1607⟩,⟨Z2661,(R Z6230 u64 64),Z2661,Z2661⟩,⟨Z3503,Z7098,Z3503,Z3503⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p41523 ok41523)
