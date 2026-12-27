import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s37672 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3408175) (lf 7305631310497920057364) (lf 90117)) (node (lf 88255274414894044227608580) (lf 14362402902) (lf 120957419880486) (lf 88255274414894044227608580)) (node (lf 14698520779) (lf 15435874388) (lf 14698520779) (lf 14698520779)) (node (lf 1908841) (lf 1022418282294476848) (lf 1908841) (lf 1908841))) (node (node (lf 1253509) (lf 3178841) (lf 999889287296352278) (lf 1253509)) (node (lf 34637904994343) (lf 117653516222508) (lf 8117540277710028996676) (lf 34637904994343)) (node (lf 1008921229187940496) (lf 693631315072991244) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 7584194661) (lf 124809469689944) (lf 7584194661) (lf 7584194661))) (node (node (lf 14027071633) (lf 3359103) (lf 101165404979226) (lf 14027071633)) (node (lf 101717107957911) (lf 139649654702126) (lf 101717107957911) (lf 101717107957911)) (node (lf 53332287348821) (lf 1022425976996937748) (lf 53332287348821) (lf 53332287348821)) (node (lf 2056439) (lf 7969849200743446724620) (lf 2056439) (lf 2056439))) (node (node (lf 6107127819) (lf 100064484294710) (lf 7969885240535582031904) (lf 6107127819)) (node (lf 1450145) (lf 13690847308) (lf 1450145) (lf 1450145)) (node (lf 53332287299617) (lf 792721501991600160) (lf 53332287299617) (lf 53332287299617)) (node (lf 2089087) (lf 7305649321597894688782) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1335429) (lf 3473719) (lf 7969822183543728963604) (lf 1335429)) (node (lf 127005338443943) (lf 1080989263955099748) (lf 114361021104176) (lf 127005338443943)) (node (lf 114912724082885) (lf 9372026971011221946454) (lf 114912724082885) (lf 114912724082885)) (node (lf 108807751488355205353373736) (lf 1130507972423172152) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 9597722763) (lf 3375457) (lf 999900282412793878) (lf 9597722763)) (node (lf 105015105872015) (lf 15301640236) (lf 999920077514702928) (lf 105015105872015)) (node (lf 14698569875) (lf 1022425976460066828) (lf 14698569875) (lf 14698569875)) (node (lf 7449927759) (lf 2056414) (lf 7449927759) (lf 7449927759))) (node (node (lf 12013756563) (lf 360453) (lf 120956614574106) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 14630469684) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1117015867454570696) (lf 792716004433461270) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 7852564533) (lf 5682263785514463297550) (lf 7852564533) (lf 7852564533))) (node (node (lf 14832377997) (lf 1008918475777507404) (lf 127554087092256) (lf 14832377997)) (node (lf 97926681115941660810297348) (lf 8412724216084984234060) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1013431976714764496) (lf 1022438072430329888) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3416479) (lf 96766553096206) (lf 3416479) (lf 3416479)))) (node (node (node (lf 303109) (lf 3227973) (lf 999913476418306068) (lf 303109)) (node (lf 3288670245) (lf 16107217008) (lf 114361557975096) (lf 3288670245)) (node (lf 8707854109071898132620) (lf 126458870415456) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 9150666052579048063144) (lf 936853182742134846) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 13758505101) (lf 3539303) (lf 8560181045397803286550) (lf 13758505101)) (node (lf 11216124826914660876304) (lf 100067235512366) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762974726246480931749908) (lf 1022401787338113038) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 13577312605488510992432) (lf 7231790286609372577804) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 118209782145171) (lf 1080959577006932014) (lf 8560036935707285307424) (lf 118209782145171)) (node (lf 16711622825) (lf 1144046255204073524) (lf 16711622825) (lf 16711622825)) (node (lf 122610245001371) (lf 10067140630) (lf 122610245001371) (lf 122610245001371)) (node (lf 16712130791) (lf 7010438366023221690382) (lf 16712130791) (lf 16712130791))) (node (node (lf 1288063580436119574) (lf 136348368306254) (lf 104464611000356) (lf 1288063580436119574)) (node (lf 963880284776317062) (lf 139651667968076) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 57731139018789) (lf 1130507971080994852) (lf 57731139018789) (lf 57731139018789)) (node (lf 3162383) (lf 7969885230639977381902) (lf 3162383) (lf 3162383)))) (node (node (node (lf 204807) (lf 3539279) (lf 999883789738131478) (lf 204807)) (node (lf 8560118009301034123428) (lf 1144009971319816236) (lf 8117540274411494113342) (lf 8560118009301034123428)) (node (lf 53331750412305) (lf 9372063008604333998182) (lf 53331750412305) (lf 53331750412305)) (node (lf 1958125) (lf 1022435875957178438) (lf 1958125) (lf 1958125))) (node (node (lf 3288473615) (lf 3482023) (lf 7231844337501482516506) (lf 3288473615)) (node (lf 31339638579221) (lf 117659421818926) (lf 31339638579221) (lf 31339638579221)) (node (lf 119311441649815) (lf 1022435872199081998) (lf 119311441649815) (lf 119311441649815)) (node (lf 974965) (lf 6493974566855176880140) (lf 974965) (lf 974965))) (node (node (lf 5973155865) (lf 117656670355508) (lf 8560118000500578123808) (lf 5973155865)) (node (lf 69823216672815) (lf 123157516910646) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101305037) (lf 1022431474957811738) (lf 15101305037) (lf 15101305037)) (node (lf 113643491687329514818043960) (lf 84671925010446) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 2617548835) (lf 131950455947348) (lf 127554355527716) (lf 2617548835)) (node (lf 13490512069) (lf 16643981390) (lf 13490512069) (lf 13490512069)) (node (lf 9003074083391570215076) (lf 1022418281623388198) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3277089) (lf 5903633724897170210836) (lf 3277089) (lf 3277089))))) (node (node (node (node (lf 90119) (lf 3522863) (lf 999887088138846228) (lf 90119)) (node (lf 1026913085091496068) (lf 14630469639) (lf 8560118009296671146032) (lf 1026913085091496068)) (node (lf 981896882577490058) (lf 17046683732) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 57731273498665) (lf 972874283179769904) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1384593) (lf 3293529) (lf 8117315072439892623382) (lf 1384593)) (node (lf 91277957943850287122169894) (lf 688172) (lf 14899773508) (lf 91277957943850287122169894)) (node (lf 8855446076609772716176) (lf 738667311346778124) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 7315693613) (lf 15235481688) (lf 7315693613) (lf 7315693613))) (node (node (lf 1543675923) (lf 3473791) (lf 8117423161029972967450) (lf 1543675923)) (node (lf 135802102669463) (lf 112155421147188) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526963769417) (lf 124809469132820) (lf 66526963769417) (lf 66526963769417)) (node (lf 2056419) (lf 107761535320076) (lf 2056419) (lf 2056419))) (node (node (lf 10805797013) (lf 1008906381149601846) (lf 7969930276531855818784) (lf 10805797013)) (node (lf 5570601027) (lf 1008918473160163404) (lf 5570601027) (lf 5570601027)) (node (lf 1585320401054597152) (lf 1022418281220735008) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 210015244632126) (lf 90169483231246) (lf 210015244632126) (lf 210015244632126)))) (node (node (node (lf 1335431) (lf 3227961) (lf 7231979442191768993812) (lf 1335431)) (node (lf 127005875298467) (lf 15301910628) (lf 14899609648) (lf 127005875298467)) (node (lf 121510062301381) (lf 123159932829786) (lf 121510062301381) (lf 121510062301381)) (node (lf 132506789404873) (lf 1022425979412856888) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3514795) (lf 7674701301061115166742) (lf 10403045515)) (node (lf 8781505959783715651750) (lf 16107044908) (lf 999920078051573848) (lf 8781505959783715651750)) (node (lf 51132995624981) (lf 990868890479984652) (lf 51132995624981) (lf 51132995624981)) (node (lf 7449731119) (lf 5682236762817187397644) (lf 7449731119) (lf 7449731119))) (node (node (lf 46732801122323) (lf 95666437521454) (lf 6789140497428692369440) (lf 46732801122323)) (node (lf 66524279136309) (lf 1144037459110920244) (lf 66524279136309) (lf 66524279136309)) (node (lf 9150593986187843141784) (lf 882787996981035030) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 2023543) (lf 6789068429939049660430) (lf 2023543) (lf 2023543))) (node (node (lf 1810573) (lf 1035940073541779532) (lf 8117315080136474017828) (lf 1810573)) (node (lf 918844288368394372) (lf 9371954907919625748556) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 1013431976446263456) (lf 1044959918857977888) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3178761) (lf 101164599672846) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1351813) (lf 3260743) (lf 999920073488171028) (lf 1351813)) (node (lf 7046832169) (lf 16644087928) (lf 120958627840056) (lf 7046832169)) (node (lf 43435743043599) (lf 139653010145376) (lf 43435743043599) (lf 43435743043599)) (node (lf 9150666052578913616040) (lf 1044959920871243838) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 5301723147) (lf 3342697) (lf 8560226081394077073430) (lf 5301723147)) (node (lf 16174686383) (lf 8486421103894734667822) (lf 16174686383) (lf 16174686383)) (node (lf 48934106488855) (lf 738668410858405902) (lf 48934106488855) (lf 48934106488855)) (node (lf 132507192074417) (lf 6493929530858903093260) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 963870386017198214) (lf 1116988374160179246) (lf 7231916398394055458848) (lf 963870386017198214)) (node (lf 172627486720026) (lf 8265060179407863906358) (lf 172627486720026) (lf 172627486720026)) (node (lf 9224362949183415074970) (lf 1022405086678351898) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 17114783959) (lf 8117243010447808053262) (lf 17114783959) (lf 17114783959))) (node (node (lf 1318945) (lf 638983) (lf 8117459195324550135844) (lf 1318945)) (node (lf 1035945575395639430) (lf 1080983764853276750) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 107598678058756990325784612) (lf 1022425978070679588) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3277077) (lf 7969930266636251168782) (lf 3277077) (lf 3277077)))) (node (node (node (lf 335877) (lf 3260753) (lf 6493974572352735019030) (lf 335877)) (node (lf 385067) (lf 426028) (lf 120959030493246) (lf 385067)) (node (lf 101553310987325458780586000) (lf 139654620758136) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1941675) (lf 1044943972181237830) (lf 1941675) (lf 1941675))) (node (node (lf 5435957261) (lf 3473779) (lf 999887088541499418) (lf 5435957261)) (node (lf 93091568007182266614972436) (lf 8486511175887282241582) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 118211661586583) (lf 1044913185855660046) (lf 118211661586583) (lf 118211661586583)) (node (lf 974947) (lf 7305631306099873546252) (lf 974947) (lf 974947))) (node (node (lf 14563877015) (lf 131950321729588) (lf 7674701306558673305632) (lf 14563877015)) (node (lf 17114325175) (lf 125356540198966) (lf 17114325175) (lf 17114325175)) (node (lf 140202833862871) (lf 1022438072027676698) (lf 140202833862871) (lf 140202833862871)) (node (lf 136905641238745) (lf 6789122473134578204686) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013838499) (lf 688133) (lf 96768163708966) (lf 12013838499)) (node (lf 14027399365) (lf 14362001492) (lf 14027399365) (lf 14027399365)) (node (lf 108203214782563847118798886) (lf 1022424878693253158) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3178789) (lf 82473304375316) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 155659) (lf 3309873) (lf 8117306064141126238228) (lf 155659)) (node (lf 56628540203047) (lf 15033171973) (lf 999903582692556848) (lf 56628540203047)) (node (lf 51132727140421) (lf 123159664394326) (lf 51132727140421) (lf 51132727140421)) (node (lf 66528037642341) (lf 122057602654256) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1646761) (lf 3440987) (lf 7010555464011580047382) (lf 1646761)) (node (lf 97318524510351) (lf 14362001452) (lf 118760544075846) (lf 97318524510351)) (node (lf 5704933443) (lf 792710506875322380) (lf 5704933443) (lf 5704933443)) (node (lf 15906676941) (lf 1044956066809143388) (lf 15906676941) (lf 15906676941))) (node (node (lf 1812127763) (lf 100064618266629) (lf 107762474844186) (lf 1812127763)) (node (lf 105015642742935) (lf 123151745400884) (lf 105015642742935) (lf 105015642742935)) (node (lf 103972048137830297449857048) (lf 693636812631130134) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 1859763) (lf 8117540246923703418892) (lf 1859763) (lf 1859763))) (node (node (lf 10403094669) (lf 1116992772072472630) (lf 8117540257918819696672) (lf 10403094669)) (node (lf 13624729795) (lf 13690896460) (lf 13624729795) (lf 13624729795)) (node (lf 123710025212065) (lf 1130511269347491872) (lf 123710025212065) (lf 123710025212065)) (node (lf 1148555360443678942) (lf 8560036925811680657422) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 1597579) (lf 3391803) (lf 8560145015501272629268) (lf 1597579)) (node (lf 8486322021408760414342) (lf 1117019160351539302) (lf 999903583229427768) (lf 8486322021408760414342)) (node (lf 121510062301325) (lf 131956025983066) (lf 121510062301325) (lf 121510062301325)) (node (lf 136905372803301) (lf 990893079735795768) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 13624369291) (lf 3457381) (lf 8560145016600784257046) (lf 13624369291)) (node (lf 8781505959233624260750) (lf 17046683692) (lf 14899970140) (lf 8781505959233624260750)) (node (lf 51133264076821) (lf 1044959917515800588) (lf 51133264076821) (lf 51133264076821)) (node (lf 17114718439) (lf 7010402336126691033100) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840614172431630340) (lf 95666571952174) (lf 7674584212968361459744) (lf 83418980840614172431630340)) (node (lf 94300641405253634983526424) (lf 15301640244) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 1558296054712647706) (lf 972859989528608790) (lf 1558296054712647706) (lf 1558296054712647706)) (node (lf 8121147447) (lf 8559955861018387841038) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228128795) (lf 13690830853) (lf 8560081973902582349860) (lf 4228128795)) (node (lf 1026932878649892996) (lf 125358016593996) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 843875) (lf 747687704741068836) (lf 843875) (lf 843875)) (node (lf 3293449) (lf 7969849201842958352398) (lf 3293449) (lf 3293449)))) (node (node (node (lf 188423) (lf 3440973) (lf 5903651740395191353366) (lf 188423)) (node (lf 12416524455) (lf 17046683653) (lf 8117450202418946539582) (lf 12416524455)) (node (lf 12322920480632667160590) (lf 131956697071716) (lf 12322920480632667160590) (lf 12322920480632667160590)) (node (lf 892971) (lf 1022425980218163268) (lf 892971) (lf 892971))) (node (node (lf 783705509597364358) (lf 3457387) (lf 999920073622388758) (lf 783705509597364358)) (node (lf 1080961229026295952) (lf 1008901980485697582) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 12618104419007622332438) (lf 828740403405979662) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 132507057660081) (lf 82472767504396) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 2214797335) (lf 11678048302) (lf 8560081971703559094304) (lf 2214797335)) (node (lf 1564735) (lf 12214452278) (lf 1564735) (lf 1564735)) (node (lf 53332555817037) (lf 792718203456716826) (lf 53332555817037) (lf 53332555817037)) (node (lf 16577650871) (lf 6493947546356924235790) (lf 16577650871) (lf 16577650871))) (node (node (lf 1319065) (lf 119855693643860) (lf 114360215797796) (lf 1319065)) (node (lf 5973286983) (lf 15033172046) (lf 5973286983) (lf 5973286983)) (node (lf 134705812644037) (lf 1022438072698765348) (lf 134705812644037) (lf 134705812644037)) (node (lf 3211543) (lf 999917874062229518) (lf 3211543) (lf 3211543)))) (node (node (node (lf 598057) (lf 3473749) (lf 7305631311597431685142) (lf 598057)) (node (lf 11745452171) (lf 112155421147180) (lf 7674737355146901635140) (lf 11745452171)) (node (lf 123709085556937) (lf 138001058127928) (lf 123709085556937) (lf 123709085556937)) (node (lf 1958059) (lf 1022435876628267088) (lf 1958059) (lf 1958059))) (node (node (lf 9731956877) (lf 3408249) (lf 90170288537626) (lf 9731956877)) (node (lf 34638441930775) (lf 125356003328046) (lf 34638441930775) (lf 34638441930775)) (node (lf 135804116066455) (lf 16845488142) (lf 135804116066455) (lf 135804116066455)) (node (lf 811059) (lf 999887087601975308) (lf 811059) (lf 811059))) (node (node (lf 12416458905) (lf 1089588) (lf 104464342564896) (lf 12416458905)) (node (lf 1564857) (lf 136351656640566) (lf 1564857) (lf 1564857)) (node (lf 1144037465621479638) (lf 10335576090) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 1121531563521933528) (lf 7969714093854136991758) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 8338730055520019054755) (lf 1026938369496236039) (lf 8117423167627042734118) (lf 8338730055520019054755)) (node (lf 15638077641) (lf 1080987063388209236) (lf 15638077641) (lf 15638077641)) (node (lf 128108608413863) (lf 990883184131145766) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309861) (lf 7674539170375017906196) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548883) (lf 3522869) (lf 6789194534027151147028) (lf 548883)) (node (lf 88859811120685952419553286) (lf 1144037459110920199) (lf 107763951239216) (lf 88859811120685952419553286)) (node (lf 59929625468941) (lf 8855473100950141190230) (lf 59929625468941) (lf 59929625468941)) (node (lf 66527500738601) (lf 11811971120) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 1812045835) (lf 3195229) (lf 96767089967126) (lf 1812045835)) (node (lf 131403519221903) (lf 1035951066443415596) (lf 127556637229126) (lf 131403519221903)) (node (lf 14698602707) (lf 855760901658624012) (lf 14698602707) (lf 14698602707)) (node (lf 8523751535) (lf 16846127196) (lf 8523751535) (lf 8523751535))) (node (node (lf 14161191059) (lf 112155286667271) (lf 114359544709146) (lf 14161191059)) (node (lf 9076653869361651925158) (lf 688180) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 136903762043081) (lf 738672808904917014) (lf 136903762043081) (lf 136903762043081)) (node (lf 8121131109) (lf 1044957168736731148) (lf 8121131109) (lf 8121131109))) (node (node (lf 14832328845) (lf 12214919222) (lf 8560280130087163756576) (lf 14832328845)) (node (lf 55531042054213) (lf 9150548943038434689100) (lf 55531042054213) (lf 55531042054213)) (node (lf 123709890961617) (lf 1022431475360464928) (lf 123709890961617) (lf 123709890961617)) (node (lf 9408965512754617893054) (lf 7674638246268285353998) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 7158066364012550996100) (lf 3522875) (lf 8117459186528457113620) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 15435874311) (lf 999907981276004408) (lf 2751782949)) (node (lf 130305886822541) (lf 8855464099248444571744) (lf 130305886822541) (lf 130305886822541)) (node (lf 136904835899561) (lf 1044959920468590648) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 9887797105876965343236) (lf 3408231) (lf 107762206408726) (lf 9887797105876965343236)) (node (lf 62125695688745) (lf 11677368366) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632900) (lf 1022398488803180558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1974385) (lf 999877191997177868) (lf 1974385) (lf 1974385))) (node (node (lf 5838921751) (lf 1008901980485435399) (lf 6789149504627947126816) (lf 5838921751)) (node (lf 12416639129) (lf 15435874356) (lf 12416639129) (lf 12416639129)) (node (lf 122610379350227) (lf 124809469149206) (lf 122610379350227) (lf 122610379350227)) (node (lf 7986798679) (lf 6051207674188580175886) (lf 7986798679) (lf 7986798679))) (node (node (lf 1812127759) (lf 117656804573262) (lf 101166076067876) (lf 1812127759)) (node (lf 98530627489893313900199942) (lf 9371981929517390020684) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1892579) (lf 828752498033885220) (lf 1892579) (lf 1892579)) (node (lf 3244301) (lf 104463134605326) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1237127) (lf 3408207) (lf 7231817313704694988822) (lf 1237127)) (node (lf 15637749925) (lf 95663149137964) (lf 108864402407486) (lf 15637749925)) (node (lf 44535523155985) (lf 139653278580836) (lf 44535523155985) (lf 44535523155985)) (node (lf 811083) (lf 15235317828) (lf 811083) (lf 811083))) (node (node (lf 95667109314694) (lf 3375473) (lf 127553416003606) (lf 95667109314694)) (node (lf 450611) (lf 11677581358) (lf 450611) (lf 450611)) (node (lf 122610110881991) (lf 1022425976594284558) (lf 122610110881991) (lf 122610110881991)) (node (lf 8892402629997261095088) (lf 8117261023746805940236) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 3825410069) (lf 100064618266676) (lf 7674674284960909033504) (lf 3825410069)) (node (lf 516143) (lf 8855401025763917086774) (lf 516143) (lf 516143)) (node (lf 1567305453124927564) (lf 1022421579353014298) (lf 1567305453124927564) (lf 1567305453124927564)) (node (lf 66527500640313) (lf 7674539167076483022862) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1843361) (lf 125351037140999) (lf 999920074561912868) (lf 1843361)) (node (lf 7047028805) (lf 15435874382) (lf 7047028805) (lf 7047028805)) (node (lf 9003074085041039229124) (lf 15235055652) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3522847) (lf 1044957168870948878) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1253511) (lf 3424599) (lf 999887088273063958) (lf 1253511)) (node (lf 11068532859376786292772) (lf 13690830892) (lf 108864805060676) (lf 11068532859376786292772)) (node (lf 132505178579089) (lf 1022395190134030348) (lf 132505178579089) (lf 132505178579089)) (node (lf 2056363) (lf 15235416144) (lf 2056363) (lf 2056363))) (node (node (lf 10805715085) (lf 3506553) (lf 999895884634652698) (lf 10805715085)) (node (lf 93696104730989123407855654) (lf 131953073193006) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076770979996205891734) (lf 1022413882368851988) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 2056437) (lf 7674638245168773726220) (lf 2056437) (lf 2056437))) (node (node (lf 1269787) (lf 139646432870407) (lf 8117450185926272122912) (lf 1269787)) (node (lf 12819308705) (lf 1008918473160114252) (lf 12819308705) (lf 12819308705)) (node (lf 1843297) (lf 1022407286104293408) (lf 1843297) (lf 1843297)) (node (lf 1121531562716496056) (lf 87970459942926) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 88253503491431971867082756) (lf 1080981567373705302) (lf 108862791794726) (lf 88253503491431971867082756)) (node (lf 6107537483) (lf 1117018059967332436) (lf 6107537483) (lf 6107537483)) (node (lf 9076870068535266394278) (lf 1044959919260631078) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3375405) (lf 6125039689778361270292) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 155653) (lf 3440943) (lf 7674566191972782178324) (lf 155653)) (node (lf 125905424130211) (lf 1144031962157006934) (lf 14899527718) (lf 125905424130211)) (node (lf 13758980235) (lf 1117024657037197396) (lf 13758980235) (lf 13758980235)) (node (lf 62129454243941) (lf 1022424879364341808) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1384581) (lf 3211609) (lf 90170020102166) (lf 1384581)) (node (lf 26941189316623) (lf 123151745450028) (lf 118760409858116) (lf 26941189316623)) (node (lf 1080978823225868432) (lf 1022401787203895308) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 7584194637) (lf 1044953867785887832) (lf 7584194637) (lf 7584194637))) (node (node (lf 14027202705) (lf 3383707) (lf 7231979445490303877146) (lf 14027202705)) (node (lf 105015777091751) (lf 918834384642424884) (lf 105015777091751) (lf 105015777091751)) (node (lf 66526426882133) (lf 1022431474555158548) (lf 66526426882133) (lf 66526426882133)) (node (lf 2023651) (lf 8117423153333391573004) (lf 2023651) (lf 2023651))) (node (node (lf 14698111123) (lf 963870384741597238) (lf 999907979665391648) (lf 14698111123)) (node (lf 12416589985) (lf 1144026463994495052) (lf 12416589985) (lf 12416589985)) (node (lf 1585320401323098192) (lf 1022413883174158368) (lf 1585320401323098192) (lf 1585320401323098192)) (node (lf 210015244697710) (lf 7674584203072756809742) (lf 210015244697710) (lf 210015244697710)))) (node (node (node (lf 1597573) (lf 3522871) (lf 8117396136133673811988) (lf 1597573)) (node (lf 127005875314855) (lf 1117018060839911524) (lf 999917876343930928) (lf 127005875314855)) (node (lf 121510062301387) (lf 136353804124246) (lf 121510062301387) (lf 121510062301387)) (node (lf 132506789404901) (lf 882806688678707256) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 10403029131) (lf 3440993) (lf 8560117995003019984918) (lf 10403029131)) (node (lf 131403384938639) (lf 1144039658134208556) (lf 120960238452816) (lf 131403384938639)) (node (lf 981902380672499858) (lf 1022431474018287628) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7449927727) (lf 15570108515) (lf 7449927727) (lf 7449927727))) (node (node (lf 14161240211) (lf 1089580) (lf 14899429402) (lf 14161240211)) (node (lf 1515577) (lf 1035951066443415604) (lf 1515577) (lf 1515577)) (node (lf 1008925627905540248) (lf 1022413882503069718) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 7852433461) (lf 5903624714399380570126) (lf 7852433461) (lf 7852433461))) (node (node (lf 1810593) (lf 1026932874152804428) (lf 6789149506826970382372) (lf 1810593)) (node (lf 125907571876035) (lf 8486511192379956658252) (lf 125907571876035) (lf 125907571876035)) (node (lf 8302034753247350751392) (lf 124809469231136) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3514795) (lf 7674674275065304383502) (lf 3514795) (lf 3514795)))) (node (node (node (lf 565253) (lf 3260741) (lf 114359142055956) (lf 565253)) (node (lf 3825541157) (lf 16107233392) (lf 999917876880801848) (lf 3825541157)) (node (lf 8707854107422429315212) (lf 9371981940512506298464) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 8855486620552901755048) (lf 972881979761164350) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 918813498284261508) (lf 3178857) (lf 108861718052886) (lf 918813498284261508)) (node (lf 11879702697) (lf 918829986730311726) (lf 11879702697) (lf 11879702697)) (node (lf 102762974726248130400518164) (lf 720654012348891150) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 111225344864161882050265136) (lf 81373255860236) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 819738705199775878) (lf 1080959577141149742) (lf 91270202834976) (lf 819738705199775878)) (node (lf 16711622809) (lf 16643981364) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675210) (lf 15234940950) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 16712130775) (lf 7231799294908138962958) (lf 16712130775) (lf 16712130775))) (node (node (lf 1288063580436119566) (lf 136348502523982) (lf 8117450188125295378468) (lf 1288063580436119566)) (node (lf 1035937878814244998) (lf 123151745450062) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 107598678076773038304280644) (lf 882795693562429476) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3178773) (lf 8117459183229922230286) (lf 3178773) (lf 3178773)))) (node (node (node (lf 335879) (lf 3178833) (lf 8559982887014198624278) (lf 335879)) (node (lf 1400875) (lf 112155286732844) (lf 999917877283455038) (lf 1400875)) (node (lf 62128917192781) (lf 139653412798566) (lf 62128917192781) (lf 62128917192781)) (node (lf 1941731) (lf 990900776317190214) (lf 1941731) (lf 1941731))) (node (node (lf 5435957263) (lf 3359091) (lf 7674566195271317061658) (lf 5435957263)) (node (lf 31339638464533) (lf 8855419035764380090414) (lf 31339638464533) (lf 31339638464533)) (node (lf 135804250415255) (lf 990869989991612430) (lf 135804250415255) (lf 135804250415255)) (node (lf 958563) (lf 6789122472035066576908) (lf 958563) (lf 958563))) (node (node (lf 10268893333) (lf 123154228576308) (lf 101165807632416) (lf 10268893333)) (node (lf 8523341879) (lf 9371954895824997842998) (lf 8523341879) (lf 8523341879)) (node (lf 123160135155916) (lf 972862188551864346) (lf 123160135155916) (lf 123160135155916)) (node (lf 136905775456473) (lf 6051252710184853962766) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 87650737709102135901454371) (lf 136348368306260) (lf 6789194543922755797030) (lf 87650737709102135901454371)) (node (lf 14027399367) (lf 1144050653250650190) (lf 14027399367) (lf 14027399367)) (node (lf 1892455) (lf 1022421580158320678) (lf 1892455) (lf 1892455)) (node (lf 3293473) (lf 6789077440436839301140) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 155655) (lf 3211569) (lf 87970862596116) (lf 155655)) (node (lf 125355399856260) (lf 14630838362) (lf 101166881374256) (lf 125355399856260)) (node (lf 1679437) (lf 8855419057754612645974) (lf 1679437) (lf 1679437)) (node (lf 66528037642343) (lf 1022435874480783408) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1646737) (lf 3342681) (lf 999890386807996438) (lf 1646737)) (node (lf 91277957943850287122169870) (lf 139646433132588) (lf 127556503011396) (lf 91277957943850287122169870)) (node (lf 1728595) (lf 1022407284762116108) (lf 1728595) (lf 1728595)) (node (lf 7315497005) (lf 122060555444316) (lf 7315497005) (lf 7315497005))) (node (node (lf 1812111379) (lf 3506559) (lf 999903581216161818) (lf 1812111379)) (node (lf 105015642841255) (lf 1008918473160097844) (lf 105015642841255) (lf 105015642841255)) (node (lf 103971162662587912732344344) (lf 9932922900) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 2056403) (lf 999907978323214348) (lf 2056403) (lf 2056403))) (node (node (lf 10805797005) (lf 1035927978779656246) (lf 8117504229121800667168) (lf 10805797005)) (node (lf 13356277955) (lf 1026932871938080844) (lf 13356277955) (lf 13356277955)) (node (lf 12986944727638820388896) (lf 1130504672277626912) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1720444884563640382) (lf 7305658328797149446158) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1597575) (lf 3277113) (lf 7969849205141493235732) (lf 1597575)) (node (lf 127005875364007) (lf 15301927012) (lf 127555160834096) (lf 127005875364007)) (node (lf 130306155323589) (lf 125358956118106) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789404841) (lf 1022431476971077688) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3375461) (lf 7969849206241004863510) (lf 11476787339)) (node (lf 8781442908838841073806) (lf 1144046255204073516) (lf 120960775323736) (lf 8781442908838841073806)) (node (lf 46734814781461) (lf 1022438071088152588) (lf 46734814781461) (lf 46734814781461)) (node (lf 16175194343) (lf 5903597691702104670220) (lf 16175194343) (lf 16175194343))) (node (node (lf 46732801155093) (lf 819750798753185838) (lf 7010501426313609642016) (lf 46732801155093)) (node (lf 66524279119897) (lf 1035953265466703924) (lf 66524279119897) (lf 66524279119897)) (node (lf 1117015867454455960) (lf 891795196235792406) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 8523817079) (lf 7674512145478718750734) (lf 8523817079) (lf 8523817079))) (node (node (lf 990879889287708812) (lf 1080976068271767559) (lf 8560036937906308562980) (lf 990879889287708812)) (node (lf 8412634141899923931268) (lf 8486529206778466173004) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013430876934635680) (lf 10738229280) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3211529) (lf 7231979438893234110478) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1613957) (lf 3293511) (lf 120956211920916) (lf 1613957)) (node (lf 7046897705) (lf 16643981319) (lf 14899675192) (lf 7046897705)) (node (lf 12322920481182758551622) (lf 8855473108646722584676) (lf 12322920481182758551622) (lf 12322920481182758551622)) (node (lf 909421) (lf 12751495230) (lf 909421) (lf 909421))) (node (node (lf 5301985295) (lf 3359083) (lf 114359276273686) (lf 5301985295)) (node (lf 132503030849681) (lf 112161863598126) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104419557713788998) (lf 1022408384407977998) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 132507191877809) (lf 7010438364923710062604) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 963870385950048390) (lf 11677319173) (lf 7674638256163890004000) (lf 963870385950048390)) (node (lf 172627486654490) (lf 112162400469046) (lf 172627486654490) (lf 172627486654490)) (node (lf 9224371956382669815962) (lf 738675007928172570) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 17114783927) (lf 999881590177972238) (lf 17114783927) (lf 17114783927))) (node (node (lf 6509830169) (lf 1105998) (lf 999907979933827108) (lf 6509830169)) (node (lf 1646665) (lf 14630469710) (lf 1646665) (lf 1646665)) (node (lf 107598678076771388835266596) (lf 1022431475628900388) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3293461) (lf 999913476015652878) (lf 3293461) (lf 3293461)))) (node (node (node (lf 204817) (lf 3342673) (lf 6789122477532624715798) (lf 204817)) (node (lf 352291) (lf 100061195714604) (lf 1044957172092174398) (lf 352291)) (node (lf 101553901350691461298487312) (lf 137998105337868) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1958115) (lf 1044959921408114758) (lf 1958115) (lf 1958115))) (node (node (lf 3288604689) (lf 3506547) (lf 8560009910810986151962) (lf 3288604689)) (node (lf 11363716796102272647188) (lf 8855446057362144362542) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 135804653068487) (lf 1044959917650018318) (lf 135804653068487) (lf 135804653068487)) (node (lf 974931) (lf 7674566187574735667212) (lf 974931) (lf 974931))) (node (node (lf 10805780629) (lf 136348368306228) (lf 7969849211738563002400) (lf 10805780629)) (node (lf 17114325167) (lf 9150620988537844842550) (lf 17114325167) (lf 17114325167)) (node (lf 140202699612375) (lf 124809469181978) (lf 140202699612375) (lf 140202699612375)) (node (lf 136905641238713) (lf 7010483402019495477262) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 11476983971) (lf 1089620) (lf 8117396146029278461990) (lf 11476983971)) (node (lf 14564270277) (lf 14630469716) (lf 14564270277) (lf 14564270277)) (node (lf 108203214782563297027211302) (lf 1022425978204897318) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195173) (lf 5903651739295679725588) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286731) (lf 3375413) (lf 8560027921910960783380) (lf 286731)) (node (lf 88858040197222780681601030) (lf 15033475168) (lf 104465416306736) (lf 88858040197222780681601030)) (node (lf 44535388872717) (lf 9371954913417183887446) (lf 44535388872717) (lf 44535388872717)) (node (lf 62129454227529) (lf 124809469362224) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 7379454317793767374980) (lf 3473755) (lf 7305703369191469744150) (lf 7379454317793767374980)) (node (lf 105015240155303) (lf 1008926169741606956) (lf 999920076843614278) (lf 105015240155303)) (node (lf 5704933395) (lf 1022413881831981068) (lf 5704933395) (lf 5704933395)) (node (lf 131957302001868) (lf 1044959922884509788) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 10134659219) (lf 1105925) (lf 108861986488346) (lf 10134659219)) (node (lf 135802505322647) (lf 639028) (lf 135802505322647) (lf 135802505322647)) (node (lf 123709622509769) (lf 1022401787874983958) (lf 123709622509769) (lf 123709622509769)) (node (lf 1728691) (lf 999917873928011788) (lf 1728691) (lf 1728691))) (node (node (lf 1269909) (lf 12214255621) (lf 999917875270189088) (lf 1269909)) (node (lf 14161600707) (lf 1144026463994544204) (lf 14161600707) (lf 14161600707)) (node (lf 123710025179345) (lf 891800693793931296) (lf 123710025179345) (lf 123710025179345)) (node (lf 1148555360443678910) (lf 91268994875406) (lf 1148555360443678910) (lf 1148555360443678910)))) (node (node (node (lf 1335443) (lf 3440955) (lf 104463537258516) (lf 1335443)) (node (lf 8486322024707362447494) (lf 1117019160485757030) (lf 8560145035292481929272) (lf 8486322024707362447494)) (node (lf 130306155323533) (lf 136354072559706) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789388489) (lf 1022438074040942648) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7453250302387237781643) (lf 3506533) (lf 104463671476246) (lf 7453250302387237781643)) (node (lf 1450033) (lf 819750793317351470) (lf 127558113624156) (lf 1450033)) (node (lf 48933972254741) (lf 9396051980) (lf 48933972254741) (lf 48933972254741)) (node (lf 16040911023) (lf 7305550241306580729868) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981059645284720644) (lf 95666437783598) (lf 8117306070738196004896) (lf 10182981059645284720644)) (node (lf 11511308765289750265880) (lf 1144039658134208564) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 1558296054712582170) (lf 990874388038123542) (lf 1558296054712582170) (lf 1558296054712582170)) (node (lf 8523800679) (lf 81373390077966) (lf 8523800679) (lf 8523800679))) (node (node (lf 2214780943) (lf 13691297868) (lf 96768029491236) (lf 2214780943)) (node (lf 1630279) (lf 8855473095452583051340) (lf 1630279) (lf 1630279)) (node (lf 811075) (lf 1022408385884373028) (lf 811075) (lf 811075)) (node (lf 3326217) (lf 8117423154432903200782) (lf 3326217) (lf 3326217)))) (node (node (node (lf 319495) (lf 3457357) (lf 6493947550754970746902) (lf 319495)) (node (lf 15637749927) (lf 17046741118) (lf 999906882167013438) (lf 15637749927)) (node (lf 1712209) (lf 9372026978707803340900) (lf 1712209) (lf 1712209)) (node (lf 909411) (lf 972885278296047684) (lf 909411) (lf 909411))) (node (node (lf 79174434898054) (lf 3506539) (lf 120956346138646) (lf 79174434898054)) (node (lf 1466419) (lf 1026916379263615022) (lf 1466419) (lf 1466419)) (node (lf 122610110882003) (lf 855762001170251790) (lf 122610110882003) (lf 122610110882003)) (node (lf 132506789224625) (lf 5903651734897633214476) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 3825410071) (lf 1144009971790233646) (lf 96767761055776) (lf 3825410071)) (node (lf 4228309039) (lf 963870381587464246) (lf 4228309039) (lf 4228309039)) (node (lf 51133398294605) (lf 1022413882771505178) (lf 51133398294605) (lf 51133398294605)) (node (lf 2039929) (lf 6789095451536813932558) (lf 2039929) (lf 2039929))) (node (node (lf 15100813465) (lf 123154228576340) (lf 999917875538624548) (lf 15100813465)) (node (lf 7047028807) (lf 1144037459110920270) (lf 7047028807) (lf 7047028807)) (node (lf 134705812644005) (lf 124809469263908) (lf 134705812644005) (lf 134705812644005)) (node (lf 3326231) (lf 118756785979406) (lf 3326231) (lf 3326231)))) (node (node (node (lf 79791760605869320014184452) (lf 3490133) (lf 7674566193072293806102) (lf 79791760605869320014184452)) (node (lf 95668988559498) (lf 112155823800364) (lf 8117459212916736180292) (lf 95668988559498)) (node (lf 132505178579145) (lf 138001460781118) (lf 132505178579145) (lf 132505178579145)) (node (lf 1859787) (lf 1022438075651555408) (lf 1859787) (lf 1859787))) (node (node (lf 10805715087) (lf 3424633) (lf 91269800181786) (lf 10805715087)) (node (lf 65425170178103) (lf 9371972905825460846638) (lf 65425170178103) (lf 65425170178103)) (node (lf 9076798002144061571270) (lf 1022401787740766228) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 679987) (lf 87970325725196) (lf 679987) (lf 679987))) (node (node (lf 14563942553) (lf 425991) (lf 7305793446681575456800) (lf 14563942553)) (node (lf 1564849) (lf 9372062982216054931510) (lf 1564849) (lf 1564849)) (node (lf 139653010940122) (lf 15234973722) (lf 139653010940122) (lf 139653010940122)) (node (lf 1121531563521933496) (lf 8117288046444081840142) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1351717) (lf 1026938371845161046) (lf 104464745218086) (lf 1351717)) (node (lf 15638143177) (lf 15033172052) (lf 15638143177) (lf 15638143177)) (node (lf 131407143297191) (lf 1022438072832983078) (lf 131407143297191) (lf 131407143297191)) (node (lf 3162407) (lf 999883789603913748) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3359031) (lf 8117360107336654782484) (lf 77978150488493595035746308)) (node (lf 96218610196643) (lf 1035953267547095140) (lf 999907980739133488) (lf 96218610196643)) (node (lf 100344827939109294114947140) (lf 9150621006130030886998) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 66528037642313) (lf 15235153968) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 2885787659) (lf 3244381) (lf 7674674279463350894614) (lf 2885787659)) (node (lf 105015105904807) (lf 1080987063388209196) (lf 8117540284307098763344) (lf 105015105904807)) (node (lf 14430134467) (lf 1022421578413490188) (lf 14430134467) (lf 14430134467)) (node (lf 7584211023) (lf 127558247841891) (lf 7584211023) (lf 7584211023))) (node (node (lf 10403111059) (lf 125351036813319) (lf 999917874867535898) (lf 10403111059)) (node (lf 9076653869361651925142) (lf 1008923970718318644) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 136903762043033) (lf 1022407285433204758) (lf 136903762043033) (lf 136903762043033)) (node (lf 8121131093) (lf 14899314700) (lf 8121131093) (lf 8121131093))) (node (node (lf 1810587) (lf 1144014369970962486) (lf 120957017227296) (lf 1810587)) (node (lf 55531042086981) (lf 117661435084876) (lf 55531042086981) (lf 55531042086981)) (node (lf 123709890961569) (lf 972865487086747680) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162371) (lf 8117360104038119899150) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1089541) (lf 3350935) (lf 999907978860085268) (lf 1089541)) (node (lf 3288670247) (lf 15436144742) (lf 108863999754296) (lf 3288670247)) (node (lf 8707854109071898132676) (lf 125359358771296) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 136905372803273) (lf 12348842040) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 9887797121270128132100) (lf 3424615) (lf 7969885235038023893014) (lf 9887797121270128132100)) (node (lf 62125695672337) (lf 1144009971319865390) (lf 62125695672337) (lf 62125695672337)) (node (lf 102762089264516544363790356) (lf 675618016075104270) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 62129856913457) (lf 78074720927756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 84023517546404981246148614) (lf 1026916381478387758) (lf 7231871362397781671968) (lf 84023517546404981246148614)) (node (lf 16711622839) (lf 1144040757645852724) (lf 16711622839) (lf 16711622839)) (node (lf 122610379350171) (lf 138003608682518) (lf 122610379350171) (lf 122610379350171)) (node (lf 7986798647) (lf 6124994650483552600078) (lf 7986798647) (lf 7986798647))) (node (node (lf 4228079639) (lf 126452897726542) (lf 7969849213937586257956) (lf 4228079639)) (node (lf 98531217821732469624815622) (lf 9150666036628746534988) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1859779) (lf 1022418281489170468) (lf 1859779) (lf 1859779)) (node (lf 3260685) (lf 999906878945787918) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1368199) (lf 3440975) (lf 7674539171474529533974) (lf 1368199)) (node (lf 12416589993) (lf 1008901980485435436) (lf 7969930293024530235454) (lf 12416589993)) (node (lf 53331750412361) (lf 131956831289446) (lf 53331750412361) (lf 53331750412361)) (node (lf 811051) (lf 16845930564) (lf 811051) (lf 811051))) (node (node (lf 1187857) (lf 3408241) (lf 6493974574551758274586) (lf 1187857)) (node (lf 12282388643) (lf 11677630510) (lf 12282388643) (lf 12282388643)) (node (lf 135804653084887) (lf 936826794463068174) (lf 135804653084887) (lf 135804653084887)) (node (lf 1085498367919390896) (lf 84671790792716) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 5972893717) (lf 8926117940) (lf 7969822190140798730272) (lf 5972893717)) (node (lf 8523341871) (lf 9150548930943806783542) (lf 8523341871) (lf 8523341871)) (node (lf 123709890977997) (lf 882790196004290586) (lf 123709890977997) (lf 123709890977997)) (node (lf 13872496543863466164312) (lf 7969687072256372719630) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 15100813465) (lf 125353386082388) (lf 8560280132286187012132) (lf 15100813465)) (node (lf 5973352521) (lf 1144040757645852750) (lf 5973352521) (lf 5973352521)) (node (lf 9003074085041039229092) (lf 792724800526483494) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3178785) (lf 14899331086) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1384583) (lf 3473751) (lf 8560009908611962896406) (lf 1384583)) (node (lf 11068532859376786292748) (lf 123151745400876) (lf 8117504248913009967172) (lf 11068532859376786292748)) (node (lf 132506252353737) (lf 1022398488668962828) (lf 132506252353737) (lf 132506252353737)) (node (lf 1663147) (lf 16846028880) (lf 1663147) (lf 1663147))) (node (node (lf 11879456909) (lf 3187075) (lf 96767358402586) (lf 11879456909)) (node (lf 93696104730989123407855638) (lf 9372026949020989390894) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 9076798002144061472918) (lf 1022418280415428628) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 2007267) (lf 8117360102938608271372) (lf 2007267) (lf 2007267))) (node (node (lf 221203) (lf 918834388467810358) (lf 999906880153747488) (lf 221203)) (node (lf 12819243169) (lf 1026932871938031692) (lf 12819243169) (lf 12819243169)) (node (lf 53332555800657) (lf 747685505717813280) (lf 53332555800657) (lf 53332555800657)) (node (lf 1121530463204868280) (lf 6125057700878335901710) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 88255274378863047984037892) (lf 1117010364258517078) (lf 999913477626265638) (lf 88255274378863047984037892)) (node (lf 6107553867) (lf 15301640276) (lf 6107553867) (lf 6107553867)) (node (lf 8781695141208057757862) (lf 15235072038) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3440941) (lf 6493974571253223391252) (lf 3440941) (lf 3440941)))))) (node (node (node (node (node (lf 286725) (lf 3457327) (lf 7969714097152671875092) (lf 286725)) (node (lf 92370051022980) (lf 14630469637) (lf 127554489745446) (lf 92370051022980)) (node (lf 14698504387) (lf 16107044948) (lf 14698504387) (lf 14698504387)) (node (lf 66527500755045) (lf 891809489886953520) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1646725) (lf 3227993) (lf 6789149499130388987926) (lf 1646725)) (node (lf 34637904994319) (lf 131948912214060) (lf 999920076709396548) (lf 34637904994319)) (node (lf 1080987069898653840) (lf 720652912837263372) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 7584194605) (lf 1044959922616074328) (lf 7584194605) (lf 7584194605))) (node (node (lf 7674638256168252850316) (lf 3408255) (lf 7674701303260138422298) (lf 7674638256168252850316)) (node (lf 105015777091735) (lf 1008906378532012084) (lf 105015777091735) (lf 105015777091735)) (node (lf 66526963769431) (lf 1022435872601735188) (lf 66526963769431) (lf 66526963769431)) (node (lf 2023635) (lf 999903580276637708) (lf 2023635) (lf 2023635))) (node (node (lf 14698111115) (lf 963870384875814966) (lf 8560181050895361425440) (lf 14698111115)) (node (lf 104465954111648) (lf 963882476215369804) (lf 104465954111648) (lf 104465954111648)) (node (lf 12986944727638820388896) (lf 1130500274231050272) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 1720444884563640382) (lf 8117306060842591354894) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 1138823) (lf 3178809) (lf 8560117993903508357140) (lf 1138823)) (node (lf 100617059360931) (lf 1117018059967332359) (lf 118759067680816) (lf 100617059360931)) (node (lf 114912724082829) (lf 139652339056726) (lf 114912724082829) (lf 114912724082829)) (node (lf 136904835916005) (lf 1022424879901212728) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 11476770955) (lf 3473761) (lf 101165136543766) (lf 11476770955)) (node (lf 131404458745999) (lf 15435874348) (lf 14899871824) (lf 131404458745999)) (node (lf 51133264076883) (lf 972854491970469900) (lf 51133264076883) (lf 51133264076883)) (node (lf 8523735119) (lf 15571116136) (lf 8523735119) (lf 8523735119))) (node (node (lf 7748434236364146507923) (lf 360455) (lf 127553684439066) (lf 7748434236364146507923)) (node (lf 31339772813353) (lf 1080987063388209204) (lf 31339772813353) (lf 31339772813353)) (node (lf 1117015867454570648) (lf 828744801452490774) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 16712114405) (lf 6051198666989325418510) (lf 16712114405) (lf 16712114405))) (node (node (lf 1220749) (lf 1026932871938015239) (lf 7231871364596804927524) (lf 1220749)) (node (lf 125907840311491) (lf 8855446073854818779212) (lf 125907840311491) (lf 125907840311491)) (node (lf 1013431976714764448) (lf 138003608764448) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3547567) (lf 999900281875922958) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3342661) (lf 999917874464882708) (lf 1155205)) (node (lf 7046766629) (lf 1144046255204073479) (lf 118759604551736) (lf 7046766629)) (node (lf 8707854109071898083468) (lf 131956428636256) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 9150634525732254580904) (lf 1022435875420307518) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 1171471) (lf 3260777) (lf 7969930271034297679894) (lf 1171471)) (node (lf 132503030849705) (lf 8043699246124900122670) (lf 132503030849705) (lf 132503030849705)) (node (lf 1761367) (lf 1022405085873045518) (lf 1761367) (lf 1761367)) (node (lf 13577312605488510795824) (lf 5682272791614206427148) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 963853893275631750) (lf 1116988374025961518) (lf 6789194540624220913696) (lf 963853893275631750)) (node (lf 1116994424628641944) (lf 1144050653250650164) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 9224371956933029675162) (lf 16845553686) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16712130743) (lf 7305586271203111387150) (lf 16712130743) (lf 16712130743))) (node (node (lf 1288063580436086798) (lf 638981) (lf 8560172045895129923620) (lf 1288063580436086798)) (node (lf 8486466154191170060422) (lf 688206) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 107598678076773038304280612) (lf 1022424878559035428) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3195157) (lf 999907978457432078) (lf 3195157) (lf 3195157)))) (node (node (node (lf 598023) (lf 3211601) (lf 84672461881366) (lf 598023)) (node (lf 3154485291) (lf 5637570604) (lf 118760007204926) (lf 3154485291)) (node (lf 62128917192777) (lf 136355548954736) (lf 62128917192777) (lf 62128917192777)) (node (lf 2056429) (lf 1022438074980466758) (lf 2056429) (lf 2056429))) (node (node (lf 2214731789) (lf 3391859) (lf 7969714100451206758426) (lf 2214731789)) (node (lf 11363716797751741530148) (lf 119858445107246) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 122609976631495) (lf 124809469083662) (lf 122609976631495) (lf 122609976631495)) (node (lf 958547) (lf 7010483400919983849484) (lf 958547) (lf 958547))) (node (node (lf 10805780631) (lf 125351036878855) (lf 7231979448788838760480) (lf 10805780631)) (node (lf 8523341871) (lf 8486529194683838267446) (lf 8523341871) (lf 8523341871)) (node (lf 123710025195735) (lf 1022435873004388378) (lf 123710025195735) (lf 123710025195735)) (node (lf 136905775456441) (lf 6125039686479826386958) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 11208532131) (lf 136347495596039) (lf 8117360117232259432486) (lf 11208532131)) (node (lf 14564270279) (lf 17046683726) (lf 14564270279) (lf 14564270279)) (node (lf 57731273252903) (lf 1130507971215212582) (lf 57731273252903) (lf 57731273252903)) (node (lf 3326241) (lf 7969669061156398088212) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 286727) (lf 3244337) (lf 6125057704176870785044) (lf 286727)) (node (lf 125355601207428) (lf 1026943869403299936) (lf 7969849220534656024624) (lf 125355601207428)) (node (lf 42336231399437) (lf 119861129461846) (lf 42336231399437) (lf 42336231399437)) (node (lf 62129454243913) (lf 990888681689284656) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 1384601) (lf 3359067) (lf 91269531746326) (lf 1384601)) (node (lf 91277957943849737030778894) (lf 1008923970718318636) (lf 114362497499206) (lf 91277957943849737030778894)) (node (lf 5839167571) (lf 747674510601535500) (lf 5839167571) (lf 5839167571)) (node (lf 16175177957) (lf 124809469722716) (lf 16175177957) (lf 16175177957))) (node (node (lf 3422724115) (lf 3539327) (lf 8560145018799807512602) (lf 3422724115)) (node (lf 105015642841239) (lf 13690830900) (lf 105015642841239) (lf 105015642841239)) (node (lf 103972048106303450790821912) (lf 15234924564) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 2056371) (lf 108861046964236) (lf 2056371) (lf 2056371))) (node (node (lf 1319067) (lf 1035927978913873974) (lf 999913477223612448) (lf 1319067)) (node (lf 13624713411) (lf 1035940071327039564) (lf 13624713411) (lf 13624713411)) (node (lf 123710025212121) (lf 882793494539173920) (lf 123710025212121) (lf 123710025212121)) (node (lf 140204310257855) (lf 8117315068041846112270) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 1204363) (lf 3309881) (lf 8117423157731438084116) (lf 1204363)) (node (lf 6715398561535624495238) (lf 1080990363332509798) (lf 7231979461982978293816) (lf 6715398561535624495238)) (node (lf 114912724033677) (lf 8855473103149164445786) (lf 114912724033677) (lf 114912724033677)) (node (lf 136904835915977) (lf 972878681226281016) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624270987) (lf 3391845) (lf 8117423158830949711894) (lf 13624270987)) (node (lf 8781505959783715651726) (lf 16643981356) (lf 14899937368) (lf 8781505959783715651726)) (node (lf 51133264076869) (lf 124809469067276) (lf 51133264076869) (lf 51133264076869)) (node (lf 17114734831) (lf 6051171644292049518604) (lf 17114734831) (lf 17114734831))) (node (node (lf 10182836929063844724740) (lf 918829990421299246) (lf 7231862355198526914592) (lf 10182836929063844724740)) (node (lf 11511025036863824265240) (lf 1080989262411497524) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1794139) (lf 1022425977131155478) (lf 1794139) (lf 1794139)) (node (lf 8121147495) (lf 8117234003248553295886) (lf 8121147495) (lf 8121147495))) (node (node (lf 2214813719) (lf 1080976069815566412) (lf 6789194542823244169252) (lf 2214813719)) (node (lf 1026930679425286276) (lf 8855464088253328293964) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 1859683) (lf 15235022880) (lf 1859683) (lf 1859683)) (node (lf 3227913) (lf 7305766415188206534670) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3342663) (lf 14899380244) (lf 1105927)) (node (lf 11342766245) (lf 16644104312) (lf 127555697705016) (lf 11342766245)) (node (lf 12322920481182758551566) (lf 126459138850916) (lf 12322920481182758551566) (lf 12322920481182758551566)) (node (lf 893027) (lf 15235268670) (lf 893027) (lf 893027))) (node (node (lf 81605370723237347941498886) (lf 3391851) (lf 999917874599100438) (lf 81605370723237347941498886)) (node (lf 16174686377) (lf 9371864819434403758126) (lf 16174686377) (lf 16174686377)) (node (lf 12618104419557713788950) (lf 792711606386950158) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 132507057856721) (lf 8117243009348296425484) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1253401) (lf 11678031918) (lf 8117360113933724549152) (lf 1253401)) (node (lf 172626681348122) (lf 9371864823832450269238) (lf 172626681348122) (lf 172626681348122)) (node (lf 1810525) (lf 747682207182929946) (lf 1810525) (lf 1810525)) (node (lf 16577781975) (lf 82472901722126) (lf 16577781975) (lf 16577781975))) (node (node (lf 6509830161) (lf 117656670355540) (lf 8117504231320823922724) (lf 6509830161)) (node (lf 4899528773) (lf 1026943867054456910) (lf 4899528773) (lf 4899528773)) (node (lf 130307766132933) (lf 972867686110003236) (lf 130307766132933) (lf 130307766132933)) (node (lf 3326229) (lf 114358739402766) (lf 3326229) (lf 3326229)))) (node (node (node (lf 335889) (lf 3375445) (lf 7010483406417541988374) (lf 335889)) (node (lf 352267) (lf 1008906378532012076) (lf 14899724350) (lf 352267)) (node (lf 101553901350691461298454544) (lf 137998776426518) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2056431) (lf 13288366150) (lf 2056431) (lf 2056431))) (node (node (lf 5436088337) (lf 3252619) (lf 87971265249306) (lf 5436088337)) (node (lf 1499191) (lf 123156980039726) (lf 1499191) (lf 1499191)) (node (lf 122609976533143) (lf 9530269710) (lf 122609976533143) (lf 122609976533143)) (node (lf 974899) (lf 7969714092754625363980) (lf 974899) (lf 974899))) (node (node (lf 12416393365) (lf 136347495333895) (lf 8117423164328507850784) (lf 12416393365)) (node (lf 140200551833775) (lf 126456051843126) (lf 140200551833775) (lf 140200551833775)) (node (lf 1144037465621479638) (lf 138003608715290) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 136905641107641) (lf 7231844330904412749838) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 12013854883) (lf 688135) (lf 8560118003799113007142) (lf 12013854883)) (node (lf 15638012101) (lf 1026943867054456916) (lf 15638012101) (lf 15638012101)) (node (lf 131407277777095) (lf 1022431475763118118) (lf 131407277777095) (lf 131407277777095)) (node (lf 3227941) (lf 6493947549655459119124) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548875) (lf 3424565) (lf 8117315071340380995604) (lf 548875)) (node (lf 88859811084653856798556166) (lf 15033171975) (lf 7305793455477668479024) (lf 88859811084653856798556166)) (node (lf 51132727140365) (lf 8486529212276024311894) (lf 51132727140365) (lf 51132727140365)) (node (lf 62129454227497) (lf 138003608895536) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1138699) (lf 3490139) (lf 8117360108436166410262) (lf 1138699)) (node (lf 97318524477583) (lf 1080983764853276716) (lf 120959567364166) (lf 97318524477583)) (node (lf 6107619411) (lf 828739303894351884) (lf 6107619411) (lf 6107619411)) (node (lf 1957999) (lf 14764761180) (lf 1957999) (lf 1957999))) (node (node (lf 10403094675) (lf 1089543) (lf 7969930273233320935450) (lf 10403094675)) (node (lf 135801968320663) (lf 125351037141044) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930391) (lf 720658410395402262) (lf 136904298930391) (lf 136904298930391)) (node (lf 9224480056518695862450) (lf 118756651761676) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14832328853) (lf 12214902838) (lf 118757993938976) (lf 14832328853)) (node (lf 8338874188302428700867) (lf 8265105227498765598796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123710025179297) (lf 1022425977802244128) (lf 123710025179297) (lf 123710025179297)) (node (lf 1148555360443547838) (lf 7010555459613533536270) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1597587) (lf 3473723) (lf 999906879348441108) (lf 1597587)) (node (lf 8486322024707295297670) (lf 15435874309) (lf 104465953177656) (lf 8486322024707295297670)) (node (lf 130306960629957) (lf 139652607492186) (lf 130306960629957) (lf 130306960629957)) (node (lf 132506789388457) (lf 138003608961080) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 1155085) (lf 3539301) (lf 7969876227838769135638) (lf 1155085)) (node (lf 26941189365801) (lf 95663149187118) (lf 15571075176) (lf 26941189365801)) (node (lf 51132995510293) (lf 15234859020) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114718383) (lf 7674485122781442850828) (lf 17114718383) (lf 17114718383))) (node (node (lf 83572884127876) (lf 963865986695086126) (lf 999889287967440928) (lf 83572884127876)) (node (lf 11511308765289616048152) (lf 1080990361923141684) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 12765561280206010400794) (lf 1022438071759241238) (lf 12765561280206010400794) (lf 12765561280206010400794)) (node (lf 8523800663) (lf 5682272792713718054926) (lf 8523800663) (lf 8523800663))) (node (node (lf 4228128791) (lf 13690830855) (lf 8117396144929766834212) (lf 4228128791)) (node (lf 56630151028807) (lf 9150621000632472748108) (lf 56630151028807) (lf 56630151028807)) (node (lf 811043) (lf 792723701014855716) (lf 811043) (lf 811043)) (node (lf 3178765) (lf 999903580410855438) (lf 3178765) (lf 3178765)))) (node (node (node (lf 581639) (lf 3490125) (lf 6789095455934860443670) (lf 581639)) (node (lf 11879653541) (lf 17046683655) (lf 7969885257028256448574) (lf 11879653541)) (node (lf 53331750412365) (lf 136354743648356) (lf 53331750412365) (lf 53331750412365)) (node (lf 909387) (lf 1044942872669610052) (lf 909387) (lf 909387))) (node (node (lf 783705509597364358) (lf 3539307) (lf 1044957169407819798) (lf 783705509597364358)) (node (lf 3691421747) (lf 1035923578652573742) (lf 3691421747) (lf 3691421747)) (node (lf 119311441748167) (lf 882783598934523918) (lf 119311441748167) (lf 119311441748167)) (node (lf 1085498367919587536) (lf 6493947545257412608012) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 5972893719) (lf 1144009971924451374) (lf 7231952427191074488352) (lf 5972893719)) (node (lf 516151) (lf 12214501430) (lf 516151) (lf 516151)) (node (lf 53332555767885) (lf 828747000475746330) (lf 53332555767885) (lf 53332555767885)) (node (lf 66528440295481) (lf 7010456380421731205134) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 1319057) (lf 123154362794068) (lf 8560262117887677497380) (lf 1319057)) (node (lf 5436416069) (lf 1117018059967332430) (lf 5436416069) (lf 5436416069)) (node (lf 128108474179749) (lf 1044925280483565604) (lf 128108474179749) (lf 128108474179749)) (node (lf 3408159) (lf 999920073085517838) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1106053) (lf 3359063) (lf 7969714098252183502870) (lf 1106053)) (node (lf 26941055131661) (lf 1008918473160097836) (lf 999907982081310788) (lf 26941055131661)) (node (lf 132506252353741) (lf 138003205611608) (lf 132506252353741) (lf 132506252353741)) (node (lf 1859755) (lf 124809469624400) (lf 1859755) (lf 1859755))) (node (node (lf 11879456911) (lf 3449251) (lf 7010555466210603302938) (lf 11879456911)) (node (lf 31339772698647) (lf 126455514972206) (lf 31339772698647) (lf 31339772698647)) (node (lf 8191327264458147414166) (lf 1022405086275698708) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 13651122103079349665842) (lf 7231862344203410636812) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 14564139161) (lf 1105972) (lf 7674728328156437577760) (lf 14564139161)) (node (lf 1564833) (lf 139650191573046) (lf 1564833) (lf 1564833)) (node (lf 139653010940118) (lf 16845586458) (lf 139653010940118) (lf 139653010940118)) (node (lf 1121531563521802424) (lf 999887087736193038) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 55528894308389) (lf 1035945570965700694) (lf 107763280150566) (lf 55528894308389)) (node (lf 1663051) (lf 1035953265466703956) (lf 1663051) (lf 1663051)) (node (lf 135805189808295) (lf 138003608813606) (lf 135805189808295) (lf 135805189808295)) (node (lf 3260711) (lf 84672327663636) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3408183) (lf 96766955749396) (lf 1138821)) (node (lf 100616656707747) (lf 1035953267681312868) (lf 8560181059691454447664) (lf 100616656707747)) (node (lf 100344827939109294114947084) (lf 126458199326806) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807751456828358694338600) (lf 16845766704) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 5033271307) (lf 3277149) (lf 7969822184643240591382) (lf 5033271307)) (node (lf 96218744414351) (lf 15033172012) (lf 999917878491414608) (lf 96218744414351)) (node (lf 14430134419) (lf 882782499422896140) (lf 14430134419) (lf 14430134419)) (node (lf 7584210991) (lf 1818723) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013723795) (lf 126452897726508) (lf 118757591285786) (lf 12013723795)) (node (lf 9076626847213796245654) (lf 14362001460) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 136904298930377) (lf 747680008159674390) (lf 136904298930377) (lf 136904298930377)) (node (lf 8121131061) (lf 127552744914956) (lf 8121131061) (lf 8121131061))) (node (node (lf 1319061) (lf 112159246368844) (lf 1044957170078908448) (lf 1319061)) (node (lf 97926090784102505085681668) (lf 8855419052257054507084) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 123709890896033) (lf 1022435873407041568) (lf 123709890896033) (lf 123709890896033)) (node (lf 3195139) (lf 999895883829346318) (lf 3195139) (lf 3195139)))) (node (node (node (lf 106501) (lf 3547567) (lf 108861583835156) (lf 106501)) (node (lf 3825541159) (lf 1144040758250029158) (lf 8117504242315940200504) (lf 3825541159)) (node (lf 8117504253868195217548) (lf 9371972933313251541088) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 136905372803241) (lf 15235219512) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9887797121270329483268) (lf 3457383) (lf 8117459187627968741398) (lf 9887797121270329483268)) (node (lf 11215841098488869093392) (lf 7527091332868290822190) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400632852) (lf 1022399588314824718) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 62129454063665) (lf 5903624713299868942348) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 100615582834835) (lf 1035923580733145134) (lf 7305658338692754096160) (lf 100615582834835)) (node (lf 136901614297257) (lf 1117024657037197364) (lf 136901614297257) (lf 136901614297257)) (node (lf 121510733373595) (lf 1044917583902171158) (lf 121510733373595) (lf 121510733373595)) (node (lf 7986667575) (lf 6493929531958414721038) (lf 7986667575) (lf 7986667575))) (node (node (lf 4228079631) (lf 131950321729614) (lf 8117423166527531106340) (lf 4228079631)) (node (lf 127008023060679) (lf 131955086458956) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859747) (lf 855774095798157348) (lf 1859747) (lf 1859747)) (node (lf 3293453) (lf 107761669537806) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1630343) (lf 3457359) (lf 7969687076654419230742) (lf 1630343)) (node (lf 15637815465) (lf 1116988373152940076) (lf 999913479236878398) (lf 15637815465)) (node (lf 62127843434569) (lf 9372026979807314968678) (lf 62127843434569) (lf 62127843434569)) (node (lf 614443) (lf 1022431477910601798) (lf 614443) (lf 614443))) (node (node (lf 1140973581) (lf 3441009) (lf 6789122479731647971354) (lf 1140973581)) (node (lf 12282388627) (lf 1144009971320127534) (lf 12282388627) (lf 12282388627)) (node (lf 122610110881943) (lf 1022431474152505358) (lf 122610110881943) (lf 122610110881943)) (node (lf 1085498367650955440) (lf 6051252709085342334988) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 3825475609) (lf 5637570565) (lf 8117396142730743578656) (lf 3825475609)) (node (lf 1040447) (lf 117659958689846) (lf 1040447) (lf 1040447)) (node (lf 15101305051) (lf 891797395259047962) (lf 15101305051) (lf 15101305051)) (node (lf 13872496543863466164280) (lf 8117261024846317568014) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 15100813457) (lf 126452763508820) (lf 120957285662756) (lf 15100813457)) (node (lf 7047094345) (lf 16107044942) (lf 7047094345) (lf 7047094345)) (node (lf 8707908163813707907236) (lf 1022413883576811558) (lf 8707908163813707907236) (lf 8707908163813707907236)) (node (lf 3211553) (lf 127552879132686) (lf 3211553) (lf 3211553)))) (node (node (node (lf 1646727) (lf 3490135) (lf 87970996813846) (lf 1646727)) (node (lf 11068532857727317475340) (lf 131948912164908) (lf 999913479639531588) (lf 11068532857727317475340)) (node (lf 132506252353681) (lf 675616916563476492) (lf 132506252353681) (lf 132506252353681)) (node (lf 9224444023323630321834) (lf 990910671921840216) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 14026940557) (lf 3219847) (lf 7674674281662374150170) (lf 14026940557)) (node (lf 93696104703966975552176150) (lf 136351119769646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 9076798001593970114710) (lf 1022421578950361108) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2007251) (lf 96766418878476) (lf 2007251) (lf 2007251))) (node (node (lf 221195) (lf 100064484245558) (lf 8560172043696106668064) (lf 221195)) (node (lf 1515697) (lf 1035940071326990412) (lf 1515697) (lf 1515697)) (node (lf 53332555800609) (lf 1022408385615937568) (lf 53332555800609) (lf 53332555800609)) (node (lf 2089211) (lf 6789140487533087719438) (lf 2089211) (lf 2089211))) (node (node (lf 88255274414891845003001860) (lf 14362001413) (lf 114360350015526) (lf 88255274414891845003001860)) (node (lf 6107521035) (lf 1080990361923141716) (lf 6107521035) (lf 6107521035)) (node (lf 9076843046387410583718) (lf 16845684774) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3457325) (lf 6789122476433113088020) (lf 3457325) (lf 3457325)))))) (node (node (node (node (node (lf 548869) (lf 3506479) (lf 8117288049742616723476) (lf 548869)) (node (lf 1026913085091496068) (lf 14630821978) (lf 8117396151526836600880) (lf 1026913085091496068)) (node (lf 14698504331) (lf 16643981396) (lf 14698504331) (lf 14698504331)) (node (lf 57731273498697) (lf 1022425978875985968) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 1253521) (lf 3277145) (lf 7305658333195195957270) (lf 1253521)) (node (lf 34637770711055) (lf 136347495596076) (lf 120959433146436) (lf 34637770711055)) (node (lf 1080987069898621072) (lf 1022405085738827788) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 7315693645) (lf 14496325720) (lf 7315693645) (lf 7315693645))) (node (node (lf 1204243) (lf 3441023) (lf 7969849208440028119066) (lf 1204243)) (node (lf 101717107859607) (lf 12214255668) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769429) (lf 1022438071625023508) (lf 66526963769429) (lf 66526963769429)) (node (lf 2023603) (lf 104463000387596) (lf 2023603) (lf 2023603))) (node (node (lf 119857170497674) (lf 981884783251111990) (lf 108862389141536) (lf 119857170497674)) (node (lf 4765294659) (lf 981896874993287244) (lf 4765294659) (lf 4765294659)) (node (lf 1585320401323032608) (lf 828750299010629664) (lf 1585320401323032608) (lf 1585320401323032608)) (node (lf 210015244697662) (lf 8560027918612425900046) (lf 210015244697662) (lf 210015244697662)))) (node (node (node (lf 1204359) (lf 3211577) (lf 101165002326036) (lf 1204359)) (node (lf 127005338427555) (lf 15301640197) (lf 120958090969136) (lf 127005338427555)) (node (lf 121509793849541) (lf 8412724223781565628506) (lf 121509793849541) (lf 121509793849541)) (node (lf 136905372803303) (lf 891813887933464632) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3490145) (lf 7231979443291280621590) (lf 13624254603)) (node (lf 7010555477762724118670) (lf 1144040757645852716) (lf 127557308317776) (lf 7010555477762724118670)) (node (lf 48933972369429) (lf 1022435872064864268) (lf 48933972369429) (lf 48933972369429)) (node (lf 8523735087) (lf 5534662810227242549260) (lf 8523735087) (lf 8523735087))) (node (node (lf 1220629) (lf 1105964) (lf 6493992592248802672672) (lf 1220629)) (node (lf 31339772813337) (lf 15033172020) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117012018962432152) (lf 1022418280549646358) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 16645005540) (lf 6493920524759159963662) (lf 16645005540) (lf 16645005540))) (node (node (lf 1810581) (lf 1035940073407561804) (lf 7305658340891777351716) (lf 1810581)) (node (lf 125907840344261) (lf 123158993305676) (lf 125907840344261) (lf 125907840344261)) (node (lf 1013431976714698912) (lf 1044923081460310048) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3383707) (lf 8560117990604973473806) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1220741) (lf 3162439) (lf 118757188632596) (lf 1220741)) (node (lf 3825606697) (lf 16643981317) (lf 8560280143281303289912) (lf 3825606697)) (node (lf 44535523106831) (lf 136354475212896) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579047833768) (lf 138003609010238) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5301739535) (lf 3309929) (lf 999913476552523798) (lf 5301739535)) (node (lf 11879702673) (lf 8265060175009817395246) (lf 11879702673) (lf 11879702673)) (node (lf 48934106587207) (lf 1130491476929937422) (lf 48934106587207) (lf 48934106587207)) (node (lf 132507192074449) (lf 5903633720499123699724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 7896026202252887867526) (lf 1116988373152940039) (lf 7010555469509138186272) (lf 7896026202252887867526)) (node (lf 172627486720042) (lf 17046683700) (lf 172627486720042) (lf 172627486720042)) (node (lf 9224371956933029609626) (lf 720660609418657818) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 17114783975) (lf 7969669057857863204878) (lf 17114783975) (lf 17114783975))) (node (node (lf 1288063580033433614) (lf 1089614) (lf 107763145932836) (lf 1288063580033433614)) (node (lf 1035945575462789254) (lf 14362001486) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 107598382910851810972958756) (lf 891802892817186852) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3227925) (lf 108861181181966) (lf 3227925) (lf 3227925)))) (node (node (node (lf 204805) (lf 3244369) (lf 6051252714582900473878) (lf 204805)) (node (lf 368683) (lf 123151745187884) (lf 999920076306743358) (lf 368683)) (node (lf 101553901350691461298487368) (lf 139654083887216) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (node (lf 1941707) (lf 124809469542470) (lf 1941707) (lf 1941707))) (node (node (lf 3288473613) (lf 3424627) (lf 8117288053041151606810) (lf 3288473613)) (node (lf 11363716797751741530132) (lf 8412724199592309817390) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 122609976631447) (lf 138003608616974) (lf 122609976631447) (lf 122609976631447)) (node (lf 958515) (lf 7231844329804901122060) (lf 958515) (lf 958515))) (node (node (lf 12416393367) (lf 126452763508788) (lf 7305766425083811184672) (lf 12416393367)) (node (lf 12819292335) (lf 9150611981338590085174) (lf 12819292335) (lf 12819292335)) (node (lf 140202833862875) (lf 990876587061379098) (lf 140202833862875) (lf 140202833862875)) (node (lf 136905775325369) (lf 6493974567954688507918) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 11476967587) (lf 136348502523988) (lf 8560081975002093977638) (lf 11476967587)) (node (lf 15638012103) (lf 1117010363385823316) (lf 15638012103) (lf 15638012103)) (node (lf 108203214782563847118798918) (lf 882796793074057254) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3457315) (lf 999881590580625428) (lf 3457315) (lf 3457315))))) (node (node (node (node (lf 548871) (lf 3260721) (lf 7231862348601457147924) (lf 548871)) (node (lf 1368103) (lf 1035951068658057312) (lf 8117423173124600873008) (lf 1368103)) (node (lf 51132458688525) (lf 8486511197877514797142) (lf 51132458688525) (lf 51132458688525)) (node (lf 62129454243881) (lf 1022438073504071728) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 1646745) (lf 3391835) (lf 6789194535126662774806) (lf 1646745)) (node (lf 97318524510375) (lf 1117010363385823276) (lf 999917877820325958) (lf 97318524510375)) (node (lf 6107603027) (lf 1022408384273760268) (lf 6107603027) (lf 6107603027)) (node (lf 16175177933) (lf 138003609256028) (lf 16175177933) (lf 16175177933))) (node (node (lf 5570207763) (lf 9060122629) (lf 104463939911706) (lf 5570207763)) (node (lf 100617327796375) (lf 5637783604) (lf 100617327796375) (lf 100617327796375)) (node (lf 103972048137830297584074776) (lf 16845537300) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 1859795) (lf 114358605185036) (lf 1859795) (lf 1859795))) (node (node (lf 14832378011) (lf 1080963975187660854) (lf 114359947362336) (lf 14832378011)) (node (lf 14161584323) (lf 1117004865827668044) (lf 14161584323) (lf 14161584323)) (node (lf 123710025212113) (lf 1022424878290599968) (lf 123710025212113) (lf 123710025212113)) (node (lf 140203773386943) (lf 999890386271125518) (lf 140203773386943) (lf 140203773386943)))) (node (node (node (lf 1335435) (lf 3359035) (lf 999903580813508628) (lf 1335435)) (node (lf 8486285992611741450374) (lf 1080990363466727526) (lf 8117423177522647384120) (lf 8486285992611741450374)) (node (lf 130306960662733) (lf 126458467762266) (lf 130306960662733) (lf 130306960662733)) (node (lf 136904835915945) (lf 1022435875017654328) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 11476885643) (lf 3424613) (lf 999903580947726358) (lf 11476885643)) (node (lf 8781505959783715618958) (lf 1144050653250650156) (lf 127557845188696) (lf 8781505959783715618958)) (node (lf 64327672078421) (lf 1044912086344032268) (lf 64327672078421) (lf 64327672078421)) (node (lf 16175194287) (lf 6493893502061884063756) (lf 16175194287) (lf 16175194287))) (node (node (lf 10182981044251920580612) (lf 95666437734446) (lf 7305649331493499338784) (lf 10182981044251920580612)) (node (lf 11511308765289750364184) (lf 1117018059967332404) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 1558296054712647754) (lf 1022431474689376278) (lf 1558296054712647754) (lf 1558296054712647754)) (node (lf 8121147479) (lf 999880490666328078) (lf 8121147479) (lf 8121147479))) (node (node (lf 2214813711) (lf 1117004866834595916) (lf 8117360116132747804708) (lf 2214813711)) (node (lf 1026932878448541828) (lf 9150611993433217990732) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 827491) (lf 16845635616) (lf 827491) (lf 827491)) (node (lf 3260681) (lf 7674701296663068655630) (lf 3260681) (lf 3260681)))) (node (node (node (lf 122887) (lf 3375437) (lf 127553281785876) (lf 122887)) (node (lf 11879653543) (lf 1144050653250650119) (lf 7969876249829001691198) (lf 11879653543)) (node (lf 12322920481182758518798) (lf 9371981942711529554020) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 893003) (lf 16845881406) (lf 893003) (lf 893003))) (node (node (lf 96216999387275) (lf 3441003) (lf 118757322850326) (lf 96216999387275)) (node (lf 16174686353) (lf 95663149400110) (lf 16174686353) (lf 16174686353)) (node (lf 12618104419557713690646) (lf 1022413881966198798) (lf 12618104419557713690646) (lf 12618104419557713690646)) (node (lf 132507057856689) (lf 999881590043754508) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1677910037) (lf 11677319175) (lf 999895885037305888) (lf 1677910037)) (node (lf 1414164371210584090) (lf 1008906378532208694) (lf 1414164371210584090) (lf 1414164371210584090)) (node (lf 53332555817045) (lf 1022408385213284378) (lf 53332555817045) (lf 53332555817045)) (node (lf 16577781943) (lf 5903651735997144842254) (lf 16577781943) (lf 16577781943))) (node (node (lf 1297089471455625232) (lf 117656804573268) (lf 999913477492047908) (lf 1297089471455625232)) (node (lf 5436416071) (lf 1035951066443415630) (lf 5436416071) (lf 5436416071)) (node (lf 130307766132901) (lf 1022435873675477028) (lf 130307766132901) (lf 130307766132901)) (node (lf 3162391) (lf 8117540248023215046670) (lf 3162391) (lf 3162391)))) (node (node (node (lf 598033) (lf 3424597) (lf 7231844335302459260950) (lf 598033)) (node (lf 11745452195) (lf 12214255660) (lf 127556100358206) (lf 11745452195)) (node (lf 101553901350691461164236816) (lf 137999715950628) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1958091) (lf 15235334214) (lf 1958091) (lf 1958091))) (node (node (lf 5436219409) (lf 3375481) (lf 7305649328194964455450) (lf 5436219409)) (node (lf 34638441930791) (lf 9371954891426951331886) (lf 34638441930791) (lf 34638441930791)) (node (lf 135804653068439) (lf 15234875406) (lf 135804653068439) (lf 135804653068439)) (node (lf 811091) (lf 8117288045344570212364) (lf 811091) (lf 811091))) (node (node (lf 14563877013) (lf 425989) (lf 999903581618815008) (lf 14563877013)) (node (lf 139650796011694) (lf 131953610063926) (lf 139650796011694) (lf 139650796011694)) (node (lf 123160269373654) (lf 1044919782925426714) (lf 123160269373654) (lf 123160269373654)) (node (lf 136904835801273) (lf 7674566188674247294990) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 12013887651) (lf 1106004) (lf 101166210285606) (lf 12013887651)) (node (lf 14564335817) (lf 1035951066443415636) (lf 14564335817) (lf 14564335817)) (node (lf 131407277777063) (lf 1022435873809694758) (lf 131407277777063) (lf 131407277777063)) (node (lf 3260709) (lf 6789095454835348815892) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 286739) (lf 3473717) (lf 91269397528596) (lf 286739)) (node (lf 88859811120682653817520134) (lf 15033491552) (lf 8560172052492199690288) (lf 88859811120682653817520134)) (node (lf 51132458639373) (lf 125358687682646) (lf 51132458639373) (lf 51132458639373)) (node (lf 66527500738633) (lf 1044959919931719728) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 1006739467) (lf 3539291) (lf 999895884366217238) (lf 1006739467)) (node (lf 105015240155279) (lf 14630469676) (lf 14899789894) (lf 105015240155279)) (node (lf 6107586579) (lf 1022418279878557708) (lf 6107586579) (lf 6107586579)) (node (lf 7584211047) (lf 15235514460) (lf 7584211047) (lf 7584211047))) (node (node (lf 12013707411) (lf 95666437472300) (lf 999913476820959258) (lf 12013707411)) (node (lf 7010591510958326464662) (lf 136347495596084) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 123709622509721) (lf 1022405086409916438) (lf 123709622509721) (lf 123709622509721)) (node (lf 2007157) (lf 120955675049996) (lf 2007157) (lf 2007157))) (node (node (lf 1269901) (lf 12214255623) (lf 999920074293477408) (lf 1269901)) (node (lf 1613893) (lf 8486466156383682871372) (lf 1613893) (lf 1613893)) (node (lf 123710025113761) (lf 1130512368859136032) (lf 123710025113761) (lf 123710025113761)) (node (lf 1148555359906676926) (lf 7305703364793423233038) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 1597603) (lf 3506491) (lf 107762072190996) (lf 1597603)) (node (lf 1384489) (lf 15436128358) (lf 8117459206319666413624) (lf 1384489)) (node (lf 121509793800333) (lf 8486529217773582450784) (lf 121509793800333) (lf 121509793800333)) (node (lf 136904835899593) (lf 1044936275599843384) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 9887652990688889487364) (lf 3359079) (lf 999906879482658838) (lf 9887652990688889487364)) (node (lf 62125695688749) (lf 1008901980485484590) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135043605) (lf 16845471756) (lf 64327135043605) (lf 64327135043605)) (node (lf 1144046262788341934) (lf 8117206980551277395980) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 1237015) (lf 963865986829303854) (lf 90170691190816) (lf 1237015)) (node (lf 12416639145) (lf 1117019159478976564) (lf 12416639145) (lf 12416639145)) (node (lf 1558295504352788506) (lf 122055857823766) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 8523800631) (lf 5903633721598635327502) (lf 8523800631) (lf 8523800631))) (node (node (lf 4228128783) (lf 13691314252) (lf 8560118002699601379364) (lf 4228128783)) (node (lf 56630687948871) (lf 126457528238156) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876195) (lf 1022413883442593828) (lf 1876195) (lf 1876195)) (node (lf 3195149) (lf 8560145012202737745934) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1171591) (lf 3359055) (lf 7010456384819777716246) (lf 1171591)) (node (lf 12416524453) (lf 17046757502) (lf 999907981678657598) (lf 12416524453)) (node (lf 62127843434573) (lf 9372063007504822370404) (lf 62127843434573) (lf 62127843434573)) (node (lf 909355) (lf 13154148420) (lf 909355) (lf 909355))) (node (node (lf 95667176464518) (lf 3285391) (lf 14899396630) (lf 95667176464518)) (node (lf 434227) (lf 1116988373153202222) (lf 434227) (lf 434227)) (node (lf 119311441748119) (lf 891790798189281294) (lf 119311441748119) (lf 119311441748119)) (node (lf 1085498367919587504) (lf 7010456379322219577356) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 2214797333) (lf 100064484048948) (lf 7305739403486046912544) (lf 2214797333)) (node (lf 8523341879) (lf 8486466144289054965814) (lf 8523341879) (lf 8523341879)) (node (lf 12839366271999406669900) (lf 855768598240018458) (lf 12839366271999406669900) (lf 12839366271999406669900)) (node (lf 66528305946681) (lf 7231817309306648477710) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 15100813457) (lf 125353251864660) (lf 118758262374436) (lf 15100813457)) (node (lf 5973286981) (lf 15301640270) (lf 5973286981) (lf 5973286981)) (node (lf 134705543946405) (lf 1044959919126413348) (lf 134705543946405) (lf 134705543946405)) (node (lf 3490079) (lf 120955809267726) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1187975) (lf 3408215) (lf 8117288050842128351254) (lf 1187975)) (node (lf 26941055082509) (lf 1080976068271767596) (lf 8560181070686570725444) (lf 26941055082509)) (node (lf 123709085556881) (lf 639588119544446988) (lf 123709085556881) (lf 123709085556881)) (node (lf 2056395) (lf 1044959922079203408) (lf 2056395) (lf 2056395))) (node (node (lf 14026940559) (lf 3473785) (lf 8117360110635189665818) (lf 14026940559)) (node (lf 34638307581975) (lf 9371981913024715604014) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061571222) (lf 1130491477332590612) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2023669) (lf 999890386136907788) (lf 2023669) (lf 2023669))) (node (node (lf 7969822190145161576596) (lf 139646903238708) (lf 7969876233336327274528) (lf 7969822190145161576596)) (node (lf 12819308721) (lf 112155823816780) (lf 12819308721) (lf 12819308721)) (node (lf 139652943790294) (lf 738678306463055904) (lf 139652943790294) (lf 139652943790294)) (node (lf 9187586568371679461560) (lf 8560009904213916385294) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 55528894341157) (lf 1035945571099918422) (lf 7969885243834116915238) (lf 55528894341157)) (node (lf 5302231115) (lf 1080989262411497556) (lf 5302231115) (lf 5302231115)) (node (lf 9076870068535266394310) (lf 1044926379995193382) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3309863) (lf 6051252713483388846100) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3424567) (lf 7674674278363839266836) (lf 1204357)) (node (lf 100617059377319) (lf 1080989262411497479) (lf 108863462883376) (lf 100617059377319)) (node (lf 100344827939107644646129676) (lf 131955757547606) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 108807751488355205487591464) (lf 1022421581366280248) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1812062219) (lf 3318163) (lf 8117396137233185439766) (lf 1812062219)) (node (lf 105015105904783) (lf 1144037459110920236) (lf 118761215164496) (lf 105015105904783)) (node (lf 14698569923) (lf 891789698677653516) (lf 14698569923) (lf 14698569923)) (node (lf 8523735143) (lf 1859806) (lf 8523735143) (lf 8523735143))) (node (node (lf 14161207443) (lf 131948911886343) (lf 999920073890824218) (lf 14161207443)) (node (lf 9076653869361651826838) (lf 1008926169741606964) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 136904298930329) (lf 1022408384944848918) (lf 136904298930329) (lf 136904298930329)) (node (lf 7852564565) (lf 5534689832924518449166) (lf 7852564565) (lf 7852564565))) (node (node (lf 1319053) (lf 963882479503720524) (lf 14899478560) (lf 1319053)) (node (lf 97926681079912863791333380) (lf 119860458373196) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 123709622460577) (lf 990879885596262432) (lf 123709622460577) (lf 123709622460577)) (node (lf 3293443) (lf 8560081961807954444302) (lf 3293443) (lf 3293443)))) (node (node (node (lf 172037) (lf 3195205) (lf 8117504222524730900500) (lf 172037)) (node (lf 7046766631) (lf 16107044869) (lf 999913478834225208) (lf 7046766631)) (node (lf 8707800064226900869260) (lf 8855473106447699329120) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 9150666052579048063176) (lf 891817186468347966) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 13758472331) (lf 3506535) (lf 999907978994302998) (lf 13758472331)) (node (lf 11216124826914795094032) (lf 8264961095818015064110) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 102762974708232082422267924) (lf 693632414584619022) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13577312605488510992464) (lf 6051198665889813790732) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 118209782161559) (lf 1035923580867362862) (lf 7674593220167616217120) (lf 118209782161559)) (node (lf 136901614297241) (lf 16107044916) (lf 136901614297241) (lf 136901614297241)) (node (lf 122610245066907) (lf 1044959918186889238) (lf 122610245066907) (lf 122610245066907)) (node (lf 17114800375) (lf 6789077437138304417806) (lf 17114800375) (lf 17114800375))) (node (node (lf 4228046863) (lf 131950455947342) (lf 999903581887250468) (lf 4228046863)) (node (lf 127008023044291) (lf 136353133035596) (lf 127008023044291) (lf 127008023044291)) (node (lf 1876069) (lf 1022421580024102948) (lf 1876069) (lf 1876069)) (node (lf 3326221) (lf 7674737325460087685134) (lf 3326221) (lf 3326221)))) (node (node (node (lf 139271) (lf 3490127) (lf 8117261029244364079126) (lf 139271)) (node (lf 15637881001) (lf 11677319212) (lf 114361960628286) (lf 15637881001)) (node (lf 62128917192783) (lf 136354877866086) (lf 62128917192783) (lf 62128917192783)) (node (lf 13355938164704931299370) (lf 972886377807675462) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 2214731791) (lf 3457393) (lf 7010483408616565243930) (lf 2214731791)) (node (lf 100067571941522) (lf 8855401021365870575662) (lf 100067571941522) (lf 100067571941522)) (node (lf 135804250415303) (lf 972855591482097678) (lf 135804250415303) (lf 135804250415303)) (node (lf 1085497268139327664) (lf 6125039685380314759180) (lf 1085497268139327664) (lf 1085497268139327664))) (node (node (lf 5972959257) (lf 5637570567) (lf 999900283083882528) (lf 5972959257)) (node (lf 4228309039) (lf 119858981978166) (lf 4228309039) (lf 4228309039)) (node (lf 14832853197) (lf 1022425977399590938) (lf 14832853197) (lf 14832853197)) (node (lf 13872496543863466033208) (lf 999883789201260558) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 1335331) (lf 126452897726548) (lf 14899511332) (lf 1335331)) (node (lf 7047159881) (lf 1144046255204073550) (lf 7047159881) (lf 7047159881)) (node (lf 9003056068993060733092) (lf 828753597545512998) (lf 9003056068993060733092) (lf 9003056068993060733092)) (node (lf 3244321) (lf 5682272796012252938260) (lf 3244321) (lf 3244321)))) (node (node (node (lf 1187973) (lf 3539287) (lf 7010501420816051503126) (lf 1187973)) (node (lf 1433647) (lf 639020) (lf 114362363281476) (lf 1433647)) (node (lf 1080987069898653896) (lf 1022399588180606988) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 1941613) (lf 1022438076188426328) (lf 1941613) (lf 1941613))) (node (node (lf 11879587985) (lf 3416479) (lf 999900282681229338) (lf 11879587985)) (node (lf 93696104730988573316399126) (lf 9372062977818008420398) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 1777753) (lf 1130507970007253012) (lf 1777753) (lf 1777753)) (node (lf 2007219) (lf 101164465455116) (lf 2007219) (lf 2007219))) (node (node (lf 745499) (lf 100064618463286) (lf 107762877497376) (lf 745499)) (node (lf 1515681) (lf 1117004865827618892) (lf 1515681) (lf 1515681)) (node (lf 53332555735073) (lf 1130494776672829472) (lf 53332555735073) (lf 53332555735073)) (node (lf 2056411) (lf 7010501416418004992014) (lf 2056411) (lf 2056411))) (node (node (lf 88255274414894044026257412) (lf 14362386518) (lf 118758396592166) (lf 88255274414894044026257412)) (node (lf 13758980291) (lf 1117019159478976596) (lf 13758980291) (lf 13758980291)) (node (lf 9076870067985174806694) (lf 828759095103651888) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3359023) (lf 7231844334202947633172) (lf 3359023) (lf 3359023)))))))
set_option maxRecDepth 524288 in
private def p37672 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4fb42c68ea0a7db1df43bf8c350cee110474c855317814d8ea03876f0da6189c31e860127ce16fc2d794050cee1ae49b185790a3e14549f694150e6a016c51d940d0d3e4fa63c593e91395505604980db01f603d4750858d08820ec474c8e7b196e33c472d803d082a025c1ea846f0172504e432941191fa1eda9f6ca0127c14d8e3bf9363141650429b1d4070ede189ca0293ed1882504c0b487330d3e0acc386870105922a74576826706b64d8c1078211063a2d82a09ca1727c14fb6a0386270e021c343b793ed28235014750877f0efa15b428d93e0a81f05cc07fc0ff01255036386870106a20d5c1ad831905922b02a05c35728130d6c56053ed80b2016c51d831d0d3e1ccc4cc89cb06ae0fec3c5890511fe223c9f689eea80f19b436b86f90e024fca6f2c2111bc95016380866d0df218ec36a940387de1dc2a00c1750ee54ffe6ba81ad1a894fd62b68ea0a7cf4fd49f347af8f5e04bc46b87c8a68701cc9a18886a7f74fec3d653fd910a4fee4768866a7f30df436b53f78cf219b4995809300ae0ac23f6c8ed0fd94fd6380866d0df218c436b93f386fa1dca9f7c0f701254fb6247854f0a5d4f9e9f3866d0efa31643bf8c2b06ba1c0437c93ed0eea1dcc300863d0c76189c62693ef27e30dcc36d53ef97ae1ccc34f85b1145628a41fd878b1212241447088ff117a223c9db8c170a36024c5fd847926de2ec29f6c37127cd4fae2a98bfaa7d324249e593b6a7cf1df462c835d1c9d4f960ba8092a7c70b241c253e1859e0b3404953df869620e429b53dd89320e4c1e053db86420c6408d816702894f6616c817f25c614c441cc839107a225a453c77d0e8e1ac43c9488d86ae229a3d0c7a111194ee639e93b890f323d443c4485890a232a9ebc69b08ae197c9d5844aa7ab22a442f53d382ea096c9e8c10301254f3e41e8838a79b20849e5c8e111794d7e32f935f10694d761ab935ca7930b641aa8346a78f1e143768346a78b0d741a34901920624043c153c38d820acc15453c1892a14ba9dfc17f0a65215e4818856a6cf16c49b353bd8e661a7c3c153bb8ce61c3c2a453b982720bfa9dbc3b70bcd4ed607a80d2a76713b419053b187da024a465c88f119a232a9d7d34300e54eb63ef882991da20a29d5c8cd11fe2162444c889105b227c41653a9892a13329d3c6990f054e9635786daa747234432f53a18d5a1e429cfc6af05514e763a48790a7374dfc33e538fa71e21e29ccc90311194e5e3528788a72b1ab43cb53938f42215a453c7370f0d1e8e3d188a6a723046c0a545258d324c1a290c501099913ee290808f0a4913d627d870509e94e3e47a8906a71b1ccc34f8784a71716c42f5538986da1e4a9c3c253049a176a9c2c5b90b7a08ba465c52f0dde197a3d3c7a71196197a44ac895257e4c1a9c1c7a311294e0647f888ea6ff100c1ff8038a6fb1e0c9bdc485111d4de630185e8a6ef4da448353758b7616f401c53738e6a1e0a429c8e110a54dc696088d8a6df123c2a9852ea6db1a643c2536b8b624b32404c0cb05191e963d288089007200c9b4c8f511754b26964865ea6cf0edc2f55365917a238443d53638f164d3414453618cbe224c9afc8e111a14d7616c8346a6b709a49acc2d9069d4d5e0b48142a6ab1234265535381ee035a9a8c3fb0a6d20164708804a69f09a41ad828d0f164d3640288e112114d2e06c80d7005a021c0a25349845a1acc1185347822604d29a2c33300e620ac9a1c8d70f5d4d0616e8715023e0c6a99fc38b0785081e024824d040d4cf647e87dca67712642a253398232045c38a533782861d440a252bd8e9e4af299ac3e309054cce383871309e54cc626984db0e294546998914504964542998c24704924582997c04702da024a275c5f107ce13aa996c5b90be619f2103c1e5040d461602e932ca2fb1a443478642a2e745cc8c283cd22f945ce1e983d922e54cb61c883c085370a6c0f58272a5774aec1e383e107c610ea000c015000212d41ce44eb80b613aa995c05b04a2024a994c5410cf94c9e200867ca64b23f440544eb846200dc1e244e589d6139438a532387c6121a990c05d07ce024a98fd1a10d7a463a98ec5b90efa1d1c38a47eb91fa1faa98cc05b26314c6e126805b03ca08c298cc2310042024a98bc05b049e08ca98ac0150012000403983b90f52211e47d8846a6271df439f930aa62311c4049530f869e071c986c83111fe1f52985c6b506d61e4a0e1c3590196070a984c3410686024a983c737260b0d8c3c5530387e2024a980c64d0ca21bd41a392ff91ce23d441952fd810e148a97dc8550cbe1e8c46952f9920620ba97bc2db066e087418c52f585b21cdc1a792f3a5b21e12978d2e10b051e8648188a0890b1e84482447f88fe022c24252ef86b61a9c134878925b20d2a968c5af0e421a2496852ed8a02160a975c5b70bb14ba63a88714a5cf1dfc2008548a5cb0fac3b852e382fe0d3a970d2c111414b7e09c81c0a5bb1e1c3c486ed25b7195c1a352d9920a4b5e47f8830a5ab0d243768786a5a70b5c1a352d183ee172a967c4550b054b363c292cb8cbe2414964c8ff11994b1e16c834ca58b0e2c1f0872507594b0e0bf834aa583240c48052bf8f46242a95ec5b90d6608ac2ff52bb87220f2295cc74b0f314ade1fb83b708951906134826714b918fe31f80910c81) (ReplayFast.packedGroup 6 0x182681482e32459181e97f86f48bd7240c3ff40d581aa01246ec80d50096232c5148e590b823a92224c2391bf107d66fe807281ab4b344a694270bd628dc0418075004208bc02588cb1452035437b844903ea50c44ca86ff010201fc00e8049010a0cec0ec8779063a034429184e11ef63e1c2f28f8083eb181c2f58a3701aa25c44f5804b119628a4023807500420124041860903ea404c8e284b323aa1db48db823d119a46aa303c6071e4a22f4966807f003a01d406848bd917a01140248ead01ca3d8a45ec045009222f2792c9710096232ca178a288c0f012c4658a290bd6181ca1694311e4a50aa7bec39b238d3c96224899512e227ac48a827f00fe011c01d801d00ea01243a9833b01a23c947be812b268950c64b8942f83ee248aa16d42728574b344a654298d5a1e4aa13c0cb138d181e51b89eb0096181c1cc928a919b4b3411748bd81be037476e45eb8892265406a86f727ce08ac35586d50bee007403a80210046021424283c10bd6294c46682730cf917ae9d088a709b20c0c3bc444985da03544b886f70096232c51485af00fe007403a80210092020c24292cd129a08b49f38a3704221cec35180d106be509c529878b1212238445e85eb0766248c132868903ee11244e354278d5a1b5c1b98792a80f4f3c1a353e78d5617e206ac48501aa294c39f86ad0ee61b5c1bb879281ab03544e352ed8aaa4bb29b5c7430a2a1dc206ac0d5259b1abc16486d681ab012c4658a2900ea0084041892301aa28dc3a086ab0bf21dcc19d822c81ab020c03a80210bc608bc042802307861a244a68265003a01fc06a804911a2265422491a783ee25c2224c7330d4a0d841088f7b234e11249b548d186761d143b948cb8b6e232a466c9c708a6020403f801d00ea012c041808507ea19ec3378673119628a42d788d10c4e1b4c4918689119a034c15682ab06ce4c62466c6a5129a099432f88cd11fe241496648bb917623d442d48d1809619cc4658a290b5e19bc1fa86a50dae0b24491894d0d12099432f88d111a62384454890910be112c1d992cd0e8217da966c94d0d4a28dc399835b0f15232e39286310bb1121624280450096501c313860127ce1dfc3be86790cee19b496684530da6509c221854d0b5e281c5298a371246271c13387330d3e1a241fd88cb11fe216445c8905089a17a43c580c5050e083c155894ca84f189c2d7877f0efa26cc3438a0714a628dc49183f904ce1a7c32f88d111c2224c9b789eaa84b238445852cd890a011402594070c4e4f9c3bf877d0cee19b436d843f0b5e281c5298a3713661ccc34f82c90d0e0fe4491894d04ce0d6c96654238d3e179a3d6c8ed0f5a01ca9fdc46d27f601caa0cc16701250a4e149822e9bcb379428747cf91f61f3aa02c51f012503fe0b880fea7eb23fc47286f48f5f1ebc03953e99c6a04bc992c8830f8b23f43e247b78f6e4c941604e3587ae14426fed4110f551c063ef81ce8adb0bd44954485a80e189c31e860127ce5014336856d0db612143804df59bea37f45d3855317e537f62a78551172137d66148b9f0aaa2faa380c7010df21dd433686790e1a1df43bf93f527d25084a0c8dfd06ce37d41558231005e00cc0c39357284537d613f87010df21dd4a10877f0efa1ae43a980f70542024c0a6851b02e605a42b88e351c2a34ec6d28df5048e03ac17a82bf06664d4e414880c9bfb1c0437c87750cda19e4386877d0efe4fd49f4942526a637f299ed33d0f6d5096a108b0115ca2bb457a869f0e661e2c48288ff111e2b6c2a7848f0a5e0fec56c4dfd8e021be43ba94190cda19e4386877d27ea4fa4a128dfd19e20a0c70e5425a8421dfc1198311045e00bc019818728471dfc3be857319ce34ec0dc8d6ca843147ca0fc47d01254fa62d7805900ae016c52b8a3b05560c7434f873312a2266410893e90bd1506638086f90eea393c9fac35127ea50640498173070950661a8940982020e12242c66d0ada1b6ca02848506764fd41a886790cda502415680f7261150263be940906ae0d4c58054098efa50245ba53f586a21df4386870100b2016c52b832106ae2662242d4070ede19b42b686db0c4e18f430093e7280a0d0c19d85bf041a1214493941f12e912162df820d0b5e1df43858701012611f423c93f5078e121409b9419283e2d1c9b18b38a8332a949b18ab0a7eb4fd409b848586461df4a0c8689283e2d1c59c87330909507e0fb83711b815076399873b16e91216a0d8267090a0bec418c81d11fe20c41a344858efe1df45af8b7516c22d2c34f878b0aa20fe4242541b85ae0b645835419954a29bc558873705b21a7ca0bc78b05f6241c40fc8f5103d4fd63bf877d0e161c049fa53f78e42239e47a88e70de94fd627c93f4910b23b444247c191f61f026f2c88511da1f7a2b6d40727ce501438086f90ada1dd41a18de4a6c71ccc34f936309f14fa69bb878aa6c70ecc3c593770bcd379631e86270e021be43ba93630c0216bc3858de505964fdc049932106a2016451d84f90d3e1ccc9f48a009bcb189c38086f90eea4d8c19d837727c24c5c51d895113320d6c6f253eda79620d29b1c77d14ae0d0c9f0456da80e18f49b194050efa295c9f68ea10efe0b3c049851b0ad950561a98b74a81b1ce426593650bcd4fb6a0294070c7a1df49b18a570da6147c0498c0901f6)) (q (ReplayFast.packedGroup 6 0x7f602081fc83f301040fc439f80860e7a1cec04307390e8602183a0817700f405d40b7807a02da05cc03d017102f601e80bc8277014409d4131807e04c2066c04f019908560298214842f014c10b421380a6084a099c03f0265080602082008433014c10c412f807e04ba1ddc05507750ee602a83b88bd316c42f448ad91fe22b23f3c9030fcd22a648188b690eb240c43a481b9206206a421c8d710851fd646b87f48fdf235c3f747bb91ae1eea434c8d71189203e46b880e9093235c434484191ae212241ec8ed10811f1e47687c6904720f44114819907a20623ecc83d0fb121f6454887c90e722a44394855915221523ebc8a90fad234e47093a283c723840f148c991c2237a457c8f511e5205647a881490df23d4437484591ea22ba41dc83b1089231e41d88c8911720ec445486b907621aa426c83b1099227e44f88c69023227c40847f7913e1fda3f8c89f0fe11e7647e879c913323f444c483f91fa20fa3cdc8fb0f351fce47d87f28deb23ac37a48cf91d21bd23f3c8e30de9197e46a865e8f67234c32f47b1919e197a0f1c7e703c501ce3d980728f571ec403947a98f5601ca3cfc7a900e5006e3cf801a8f3b1e7400d5477921a1e129bcc6970b624de2a3ac35d02fe0d24379834b0cba1bb432b8785111f241447f888f0a6d17162d785c48b9316bc2e445c78b5e171a2e5c5af0b950e4602e8390a8ab015ca2a535780b24d5a969c77d25a550a63be9428a76b015c9da53e78b724f9a9eec05d27b94e563be9394a7431df49d0539d8efa4e7299bc059266d4d2602d9348a70f16dc9c35347808e4d1a99fc05d267d4e4602c9390a6e71a949b9533b8efe4cea14dc0af053513ae12984eaa6171df4985422d80b608b2117c05b045d08c602d8230846b016c11a43c580ba0f121e4c05d07910f0e02e83c2878301741e043c780ba0f1a3cac77d0f291e4e3be87928f2f1df43cb47918efa1e423ccc77d0f314ae63be92b88467016c11945478efe151a2a2c77f0a89152e3bf854a8a871dfc2a145498efe15220f8c5bd03e10e562dd839481b3015c06c45ff8b7217fa0a2c0590289051e02c8146829701640a5414980b2052206bc05701ad034602b80d081a7015c06940c3808a030a09ac0470269050e02c81428bb716dc2ed45df8b6e177a2fec5b90bf917ee2dc85fa8bf316e42fc45f78b7217da102c04904090836024820c84130124104420b8092082a1d5c04b07550ea602583a8875f012c1d743ad80960eb21d8c04b076117762db85dc8bc316dc2f0545980ae5162a18c0492861232e34688caa7771dfc9dd538580b64e12962c04b25894eae9d5865ea8e70edc94c544b86ca512aa38c0cb076e3f1a3cdc79b00354fee07793fa905f240c41791d4a8df1ffc14653fb879e4feaa36c1af1f4151ae06880ab28d302b433e5467a1e6450c0d78f92a8cb3f740d79124a8c708443059204a8c348ac91287592415517e1e285bb07261c52a2dc715024a516aa2ec49b093a00e2a2dc67528b522c60ad80431161516e33980b326e94afe24085670811217e34f85e88f171a94226878b257e217aa2cc0f728a90e461c883c2a8af1bec3818770a8ab02b4069545380ae016c155534d8d4e032c983934d0519514639286310ee1513e34481f704f1513602e84f4a8971a8c399878aa89316bc2d88c4ca88f0fdc22a844ca88b1ccc39a8c1ca8873ee414191f2a86f0cfca1b40d581aa4a2a2ecc72525ca1762a20c74309ee1bf43ba543f8d4e1a7c57a477ba2f2170489947798ef21bdc3bd543d8ed61da40bb543b8b56501628e9404a87305a40b38774a86f0cf40495435a26a4024171915ea867400c7918447200150c603d8029041150be8208f2f088e40ea8b3d1671ed6111c8b4542d80b2016c1904f6d9eda41bc0dc90e0a857439c83b81b91ee5509e96088aaa80f16c4351873b042217a29f4c15926894f1637e84d70ee94bfe2d788ab10261714172860106461dca8e2c5b923894b4e39f9428a45b163c0d551f5902e1ff647087fca3ab09a496951c58c4e1d049f351ab8c4e469e35586d6a01b1254298485d91c22172792c01f003a15040c348b189664fa206ad1f50bca49e203ac0d50c4e28dc300804b119628a403a86af12460b249898a53234e25c434f87330d1216bc39085c51156240c41788b7201a17a410782a904c60b5c9e24075916203543138a370c02012c4658a290b5e25343518f2500ea265439d82110bd222dc48188ab0c02012c4658a290b5e25c439085c50d12248a809c2df0e2901d64b8833b0e8a2534041807501aa189c010822f1e4a180402588cb145216bc390837506320b4c13489230d1217144558903105e0d641a348e584d20d4c1a348b181aa180402588cb145216bc47289230d120b249898a5312e21c840fb85c5115622c448188e1105e205c806838506460ceca0d82e4a01b0d9c4ca8f7b84ce4d72756c2e51bfb22c4470881691cb035431380750042020c4a6822f1e4a25c406a8627146e1a8c300804b119628a42d7804700921c846fe89950e76084416a91a5201a17a445c88ff11ca1bd425589ea9bfb012c4658a290e42035430085af067637f41c2892306a21a2413285c505ae501c45a4dfd8e4216bc15989230d1209942e288af11ea1fec13c48cd915e23d43fd48bd8ce21b6a3ffc8051069) (q (ReplayFast.packedGroup 6 0x137e016802701ee034404994f7267e1acc11084df0bf157b6084812eabd7166429155e98ba60822af3c5d50c9157960968011016d578e2708144abc30bb410b55df89c253daaeec4c50a450c2618483010e29576e1878714abb307ec3dec7f10f79575e2ea8208abab13b41e055d38f8a04baae8c0110171573e3f887caab9b0bd40f08216ab9708142ed55c98ba20eb2ae3c0a101e2034aae2c7110e060c72ae1c6e90de257063c292d9068d56fe12a8208ab7b095c10455bb8e8a0c629d8c04b276156e605080c2ab6f08ec10b55b5893213da43ec87d11f12c5e38f87210e322c5aad9c495091a2faaad8c60723a956be398872f16b956b63f388eeab57038406f914aab5303b40718f6688d700fc0218041201d119e233806f08d5569e1ed8e76ab4b39846f785e51d09568e258812eab43157c2b8559f860a0522310c7ab113e188246ac733271a4ddc46a534f87c24d3aacec8af120d566e0f081f8ab330d6413481c3261a0d2aacbc6010ef123ce10888f2ab2b0ecc227559382ca0522ac8c0f301ad1f4609687c50fa1563e3538784ab1b06e47b5553985aa54e2ac5c48d2a85562609c84ccaabb1a1caae558787f2107aac1d3af2b0556163958786ab07221c28655818a0a1404601557f84560c82abec11b028955ee16a82faaaf30994a9b557782720beaabac269258521c627f8870a5ab225c9c193cf12164b52ab9c1f70e421712ab8c65d069d55be1b28786a5ab0d7496a556d86ca1a9c3c448d78e961ad446b556b8e5a239aab4c2db045d559e1ac826925c5559607280bcaac705fc1a6556183ee0b92aafc48f0a6155761cd85caaab70fec3548450aa7b0b641aa953caab308449dc555781960fdc14695558f4a197a9c3c725270d554e32c852eaaa3032c7ed94bb2245553e39f8794aa9b028401c551b8d6a546aaa5c7410bfd552634f9539120e4c1aaa3c74d0bfd55163529306aa8704e428184ccaa8304e41db84d0aa7f058c0a1553d912e4e0c9e7890b25c6195c983489582fe23ec2988657112954ee39d93cd8422501c9e682f8aa7316c439d88e6a7131aa49c44435886a19f2a9bc0cb0d520a2aa9ac1ad036242aaa99c2d9277154c6048808d0a55511e06586a9288d1bd637a84cc8a4304e439e848d0a414ea609c93a8aa5f04e439e93a8aa5b0fec06586a9089954ae16c8348aa5305a40a4552787f64efaa92c4952a4709a447d552184a208ca9a9d3530581547e0438488a19b43340d98fd0aa3b05940a1551b86d61e62a6dc48d29b554663e287a8aa2f021c29555158d220eb2a89c26705ae0d32a88c75f115e20ca25ec4010abe1522170c86f115e239c25e82e10ebd543e05580d8aa1b1574958548b8802522aa85c55d0b494e1e3a09386aa131c54a83c38f075154163a386b10f21540e39188e6a71f4b643c34875a71e1332438c6010ee121b61cd86870e3e123425c887110da509443a85c30996540630083b30bed4e1e3129386a9f34e0c29853878bee17f433086b3270e53e411654ff8d6617daa7ec1e9040953ee07b82aca9f307942ed54f787160f02a7ac6870a021c7c2468555073612e420d885310e11bd643e86f4a9e71ac43a383e507e617daa78c6b10e8e17fc2fb82530c9153be0bf8536a9db075c2d554eb835a42caa74c143005a0362a73c36b114d53968c79187088e3de2a71c253045953860f6822ca9bf12cc82654dd873a20ec03954db8a06132aa6cc8ed0eb6535e45488ee8bb318dc2ec54d583b216aaa69c691074e4baaa68c35d05ae1e149fa8904a8fb0e6ca3e54cf81520342a66c11b2997059c0a154c983ba4c22a63c25f0c85531638c86050eb922fe1fd8495117222fc9c093d510fa14dc22881b909a1530e15682af04de08c2a60c4cb10f22242a5fc35d25e651d2a5ec2d7069152ee05480d8a97346848ca875922c552de3d58811057d4f6e34393daa8fb154ca3e92fea96b24149c092fea6b74d6c95a54b3a166132493254b18ac216aaa57c13b0f9e1e7a9fdc743011a146c3bc93fb0ee952b605493b4a95702a406954a98d6a529e39f8790a9471ce448494a3120d529616382c30125528e9e5887911aa132c30084ff0ef14f062a883f92781528635a939ca93f0daca4ec6b50f2d526e0bf911ca9330b5c1a754978e924c2a470c45511c1525607b80d6a927217444954918a0a4ab2a47c5070a9e160aa46c3f90a5d522e2ad8542a913448c0d690d6a90f3de40da8f4ca90b091c9a2548384ba190aa40c48f28ff0fec297547d897221bc448547b806a050aa3cc11b028551ae38d85070eb550b63d588110581508e27a84f3093a050aa10c5650932150aa06c25d27f71c9432153db8736170a9ecc269069d4f5e12a8204a78b097432353b790b621e426553a381ea035a9c4c26511a54dbe8ff85e525214d6e925875925594d3e1c583c4a69b1e6c3cf534b8a061d6a97fc3f926dd4bd639092fea57701549fd52b787ee4f5a481c05728d523fe2d8940c91fb11eca1048fb86aa4f6247ad42d27b523ce1af934c8bb316dc2ec48ed8e724eda475c6a7269d23a602e92ba91c70d5c97a48e18d424ada42fc5b110bd237e38293c491af1df49c448d58b62508a149c05b052503fe12d80fe918b01649a548b786a64d6a2e1c5af0b8504b601f812c8bcf16c42f341ff808207fa0fdc04103f5) (ReplayFast.packedGroup 6 0x14aa59bcb3d166d5bc6122823f1b655bbe07280ed194557963d687a90f721f14af256ed886e0ebab75ce770b023a1270bc0a101a137e6b758e17047637e2b75c249047e3772740ce750b023a02b74cd050b02340ab73c6d3298d5b9608588b0adc7234c41a834cadc316dc2dc8c0317ff2fe43018bfe97172e3c5c6860517152cf63018b3cadbf16dc2de95bc987f5b7c61b8611187d5b7e302860b18715b7697c88129c4b38ac7128413192d363e2e08d8eadb701540288d2cadb303aca1656d78e061c3c2dc85bb078613e2b6acea51d121d6471e56d387e61912b5ed6d11b425af46ce56d1ada216042bf8e7eada339cc2be8e70ad9f197429a56cd8b6e16f412c8208ad9739642598e88ad93363c2598d9cad8f16dc2dd83ac913f227c3d556c59d1239e42c08dacad8710a4b60c3e907555afe17a8d16ad7b15ec6cc56bb87d20eb2b5cc5b70b7201f403d8642ad6f1e7440556b584620aa2218c0fd08615ace31d86d4a8071c0c37d83f128055ac639085c105c95aae6c48d7905c633d2b0ece671d02132469c52bb888e4aeaaedc5b70b72517e047808d0c854d0e44b93cf06914c6e0818486949f06140c1803893cb1a643958784872701441c98f4c92db4d0c28549478cc219a415645f582d213840a3439380a63e4c4a383071f520e4c02a8fc7268e3ccc4b68fd302d213841f28527258a1c943b48fbd040e17d47ee496da68e3ccc0298f93128e0c1c7d4839300aa3f1c4f284b31f7a0f844b649e580a63e4c4af82e31f12081c2e987251fba1d644f2496da68e3ccc1c980551f8e4b141c589650ba225b47ee4a25820212024b2c38b0759251e02a8fc7128e25924ecc843110d25964b2808f029125964b28fd300aa3f1c0298f9309d63f744ec814702c6059c7998fa90ef21d644f284b329ee3ef24ecc39300aa3f1c01a803302260f1479989d912db0e4c0298f932c3a3ea43ac89e512da12cc1718fbd1f12175c1d649d980aa3f1c0298f930be61bdc96287252d563ef47c484b30b8227624b2c0551f8e014c7c984eb1fba0e4c0b483e5028e149c08992c50eda1c947998fbd1f52081c2facf8905c617044b2439380a63e4c02a8fc719e233bc1c9816909c20f942938a25028e00d4b1585f50789289602c8315061e0c1c3b985f128bd13c627484f10e290e4e1c980551f8e251e2768fda87273f4c0298f9300aa3f1c1c985f10bea576c7ee8a2506220c1c1158fb9114e3ea43ac894706ca293a512ccef19e227c6b15814a87273f4c0298f9300aa3f1c6788cef269e3ef4b588393263613ac7c485df1fba17044ec89f10a0628921c9c315061e1c541c983c8ad635acc27596b102ce1de2b59c315060e1dd2b58c14709d600cc3bc96af84a208c2aedc5f10bea1dc299bd3372bb6050a9a3c163268d5ab60f28204ad57082410382590bf15aa62ff94e30bed5a9e2f0825925d55a96231845f15855a8e34883a50bc15a8607994cead3f1b44365867cad3b227c3e5569b892a14dab4cc5a903b60774b4a863b2d2f1b741c18778ad2b4c24049863d0ef15a4e0a184f4ad231cdc3c24901920223bab47c4010a855a360198208ad171aac31386d4ad131d1418d5687ad0e1de428e851f0dbf4f8436ec6df0cc21b72b43c47d0b2611ec9848778ad0b1a3c23a86d4a91f16c447647a18f42523ab41c2d50e7a1f9a3ccc56b0f315a06b3386beacff04e486554d98d3616c430594d8acfb059c0a4567b893213ca380c7ad0e0159e61fb844aacef18443ad54dfa512537c956567582fe4192b39c907115e1d6ab38c565267559be1178318acdb1594a45566b81ce0af405b941110154b6e96d8784894f205445788e705ce129c3af56698eba599e45788dcaccb1d342fb56638c461aac36a56618d5a4e72b2fc8d3119d5976a128892acb7215445952e587620fb497256598ace1e42b2bc259041959561f683b0aca718943bb565190f2228c2c146e18dce1b843728717103e21e417d84cd064613fc3ba564f876e23fab26c6990d06118c35f564b84ce0d1ab24c60105661b02b23c74f0e2959160f2822cac871a4421d844325d603f431c8637012559069b88782ac7f0b4c0bc834eac7b126425e563ba6e21afa460d4070422230441182fea9c318bca7085feac7358cc0b4814526ae135c1869630ac6f2a74544854f152d58d631e8075012558ce08e811f2c631da43b18714ac5f0b8c0fc562d828e58ae08f811d0e2958a635982a8abc705a4af156278cc219bc21f554b8c86552c3244445888a199c21e5625825a588e1969621905a1f2a3e6c3cd070e04bc3e6839cac3f002405c561d82ce09441838344aa8f13ec295808d2a8e191ab0dc5cd08560eaa2f6c5ed07855866334867b0881585e36686c70cf957d61f6868f2be958563468644ac27166436d47d3909a1f4a85fc05500a242fab08c6b10f31583e2c092ac90770e7441d87beac1b191c0468528ac17021c294536fa6de4aba218c4310911582607e8486ac0f0f9c1e34a8f8cc219bc2204a81951e141c2828a80951f2a1c2808a8e8f9b20ec3e656058d7a4ad2b01c0910112121a1cfc603073d58063b78646abff0f4c3d655fd8e9e1acc11585f8863f1094219867c862f0c7c3838316abf710b407e95f98062030aafbd3cb119d57d62e683aaabe703c4adc55f18baa0eb2af7c1210e29)))) (q (q (ReplayFast.packedGroup 6 0x1cfc3c953c38d6657f411586012785607e0bf87890f0e195c32a86eb27bd607695e976b2bf959b624c966cb033198437b879294e71a1c3448a72acd359a436057058d02180cb829818b0371de42cf86dca83f11eca0f58198c06501ab25c2d72c952eee3088bbab02f0ca4398875caaaf1aa4aab573982ae5ce2aa3c3f32a8d58d631d9634ac871c94b2144df803e137a9b1c5b126c5601e33b980693b30f5c4ec488382b6220aba1c3cd2e8502ee11c80baae4308fcb90400780aa001ab12c1592c49538638394e0a9b31ce4a6c55438e7a550a95bc683256d603639b980cafdb0584bf65647a70a591ab06c3f32c19230639d88c0ab87194cae1558b8e7a562aa3ec71f28f94fee04793fab0171ac4c0557f98e925fe2288c3df0a215f5e0ac97d6ae5f0564b9755d384a6574ab86c0f52e1960560ab812eac5f090cb17560184be5802a62c72d2989078e2da81e2b0270fac29348ed8d4223b2aebc2592bad586e1f8961aaf930fc4be455e984b257a2ba7c1732e9d10ce0788432aeab058cbaa573b8b265ceaaf3c2592bcd5dee12f977aae6f0fb4b9b577984a65de2512c59f1449566e11c959aacc705b409a45ed87ce17b2a47c6a1291d59163469662abab0f8caea55c987da5722ad5c0e32b5556a607795a8ab3f059cacf485f8e66217a149c24f052509361269644ae1f03d4b874393809e0e4a4b2c3e112c960461f596c6ac231d1cb08580f87c60e42242c66509094cfe1f0933eb01b0d5c979935cb0171d1cb5458098b624b2c9c65807abde02c40c34fa583663e92992c15b2649601639f93a0b00710042af8546b00320e41a657ff8c621c9446857fd8e9e17fabfdc3f30a555fe6358961109da17fa9d9d2bd04564ecabfbc7050a914f9612d93e48bf71acc2fd55f9abf20eaabfad3f5103a0be2bf9c3a92f1e0eb2bf8c3ef0a4d5fbe1f183c6afdb1d6419957eb8e9a17f2bf4c05102aa1eb2bf3c7250bb55f9613882a328d15f8e02d80390452050abf0c0f729555f7e28a84f4ab47042c0ad95a2afbb05843d6451182c21d6428857db808620f43d6800f07395f6607a94ceafaf0b8c099533da67a073abeac6b9090553c6a78863eafa700ac1d657d18baa595abe7c80f0fc15e4e07e9792a607097498157cd816202bc33e57cb8206097436982d0af931b4c9e257c7806e0822b84c38b2e115f1607b848090631a3c33e42ff85b220c417f49d993b20e72be1c74928515f0614897bf81ea240abdec3f708355eee37e87050ee9237e27a874311be13cabdcc5bb0b721c3c38184f32c170f8c1e142af8116582a153c2af0ce20a9abdbc69d0515197e374865eaf6b24343c457b38a8e152424c8574af63189c3bc57afaa2a110221ec43d08821a444b257ad81e652aabd5d71b2afa1522bd4c4990ad6150abd2c45f2f495e9e37f831aaf4b032c7e657a38e72140ca6c528f9fa24a74223928eaf431aac2fb579f876e181447f55ed829e57b2bcec4ed02895e6e0b3830502855e66443850eaf2f5044bb057958d1a176abc9c42d018557be09195eeaf23025c06e80b8af1f1a442ed578d80860f549d7578b87ca024abc4c7670eda4ce2bc3c0550e015e1635c847eaefb00d4bbe5783813203a40fa9762af0300b4069577f81ee034a07cc3f301f15df627083c08fa704ec3e983ba81f305cc07c5647806608b411782dd2c8d574e2f7822f0d5e191a441c50d2ba6220a4ecc9d90a155dee0ba876f06894d2611893490bed5de62f88230aeef17c4bbac3e707855dce1f683acaee30f8c1e0576f82ea1dbcbb6c3f30a4d5dae1f383c09bcb37940e7576987160f841d4576787d6148abb2c8d70d6a229cb5782a8aec703a420980b8aec3026405c575f84be024abaec0f301a55d6e318868d0dad5d66b15814486270c341898714aeaf0f941e0575582260512ba9c25926415d463a58794ae9f0fbc2cf8528abff0154aff574d803e009c049574b83d20b7aba4c01d004a024ab10d62102655d1e20b80b8ae8b58acb924a2587de2892ba1c055070e5372ba0c25f0c895cfe05280a70cf95cf626e95b8ae770fbc0b484dd0a455ce601f81cf0fba1f7c3e287ad001604bab9bc5d5075557c61f695f0ae6b0934b56573381120244061803107511ebe01f87aeab7305a4abe40f9808a03e40494433886656e2148c291053219f2b98c4b50f99109607e8425014e030a05dc0bb0f7a566ab97c10b05c604b2b96c087011e121c3478480ae57023404785f10c8d5ca61f385f10721579e1f695e6ae4f174c103572582d213740a257238f5620b4196572180a60f4c2f287ab2e3f1fdc10b571d8216056c2589325825e4c94285571b89ce047c0a2571982364d5ab8bc3c70792022c01880d0a5fb022c97e5715847207840fe484184be095c2ed400790824ebc00383b8ae27121c24097118d1e110ab87c0ab05220342a7bc3e129ed4c0e0819302ae1b0a54b85c22f005e0342b84c3e908520ea2b83c4c91a7d5c162e29703915a22e2b80c15d065d5bfe0549374adfb35942c08d60adf7016402d95c4adf3160471756e199ea056c6ce4bbb8c162fd2596c5b9165a5b841cd8bbb176b180c5da4b2d8c2218145d9839b17f92cae2db85b916562cbc3058b2c88935bc42248dd6adef057c0ab8d049c2f03c470b56f581ca026405b56f38b6e16f4adf4b3d82de) (q (ReplayFast.packedGroup 6 0xb5c30355ad8e361234ad6596d86b24752cb5c5b90c7e3a92cb4c681056e55cccb3c8cd289d6596159832307095b7616b826703ee0d34b6e82eab2c70d74b2553a585924e92c83c35d320e592c3298606b20f0d74c8389050f09658616b872b2b830d6c35382692b814df6353937cb2bf1a143418a74b2bb19ec156595b8b621a7cb2f5959869a655e97c88aab14b05fcab3989b1066629429b59558f3219bcbd45953920a4b5cb2559518c461b5aca7c33903a20e12c6cc3fb31b165363a599498ade1e5243ed94910fa0d746245949964e21f4624872b3292241496b994bac962a72c90c48f324165263c38c48b28f157cb4759458d1a4baaca1c713316a10142a559418a064992c9fc3a5072960b6c14982d0a8564ce0c284070a95089611282b0b2031a943c158bb8b6262ea9c5c69f271521f61b4887cb04b1004bd455018e5e140c2468879115e132ca80934a90fb1d2cc12871b322250a43a984fb153a2c9c608993317a20b5c24685030e5e21f457683591c86181cb25487d8e5e140c24695fd3202180443e84cab27b22bc38d872d0c165174252875ab2775254c9cc35901963ec2c9bc71b18522c9c5e88c41091e0b5cc9ad35128ba224243ec87d269560961b49824b26731145e88c112f463102c98d2f92ac5609646b992d114e6092b86c24f2e1960966148a9d164e31145e88aed18820b5c342817f07f616c4c12592f84ce0d6415b9536b25b1d2c1b49428aaeb0d64aba4b11974e2f4422b8c4496172c44585592b906622bcc2c8c10b16b0b6cc5a5929af5219bcc854b258cde648a588cb2508ae2c4243fc56b2cc1208e17d882310fd649e96b98e7259164962a1819b0a95648e24c856b0a951e663a48798b0131a7cc044f95a28e42440d98f94a6fb4df497f592182fe4b54298591fa0964aac2599286aaa74e04aa9591d87664af2c83d2d7320d630e9dd98c30a91646e96089e4b2331d3c9f355c3a32a433c0d6911ca6f74deca3f52db9066241c96d465b8cb6570ac8bc6fd09f9645627b84f509360f0ac89c4010abe5ea2c88c7490ad61e52c87d1951fa606cc867590d88e60eb2c85c56b273964263a58792b20f639c9fa59058802157c25e93bb3187127c25098c30cf9640e41c955eb2030ecc1db92bd188163fe7d990ad036645b2c7ec3e907611e8622f87a131f562aebfd83f3315563ee2a79480b1f31ac42fb55ad8e5e56b49a558f787d60ec297dd2fb2f7963d646488a4b1e7012c02485e0a8fb123ca3e58f1894212f2c77c4750d1e63b62ad956b8802110224ec141093a0492a2ec5b12ad513c602e945d09e20492238c44108e2110ac75c6730e2963a624698a2b1cf196c3788346b1cb023c2415649844e5922c71c7252d4d638630190c0aaef1cf4abb58df8e8217dac6ec6912fcd636e0dc8fd4b1b31aa446958d7842a1fd43f058d580b601742ff58758d2e61d2c69c091045d624e2479892894f1cc416a84a6b1a3504c23458cf83ca0c72c66c6970c161cb42f458cb821604b2c64c03f008613029a8c17f26a1631e34d86c0b14716c4c5158c58fee006a809c035006e404ac61c27104de00e2c60c4572f79561eb2d9586b17f20e41a558bd89321c52b3dc5652cf562ee35087a6ab0f154cac358b9827e145c0bb58b7806e0e94b5358b585ba00e29a5c71b2695616638d9858b1671a6cc3758b1875a1112c57c22b063160e6afe983925793c4694d84131e214d2e397934ab15b023cc55c08d0c9161be22b86beb0036004c3758a9abe606aac53c8330a6a629632c88e6b1471ce447358a1908a1ec2c4fc6b10e8e17e2c4ec1150269626e448889711ce4f3c32d834e894f1c6c2535899a95606aac4bc3eb075161be2a9986eb12b05fc9ef48bf876e22fca47589387f614d2c48c26f044e07c2c1fd83f030d623e35a836d2571623635885f8b1170e3cc45447188e20eb2c45c3ed0751622601a8186b10f57bc0c35885840a1772993c68f264d620e3a693e6b10345347cd81b3212961fe07d80c2b0fb140c612587b8d16234ac3cd1970962464ac3bc11b2f353e968af8fa521414d462479350b0870844c2158758c161b02c39cc6518a2181462d58718c22317a815c4b520555fd62d8873b04225fd2c37c48f07f214d2c36c2fb103623bac35c7e7115561a633098678cde10ea1c6c38d075d61961f583acb0c71a7436058618c4a1d042fc55cbad4e572c1d4585f835a4532c2ec55d2ce1616e2ed85df07c20e2c34883a8b0b31cbc281875eb0af05bc09a585580ba0efc01c585384a208bac28c0910a4d613e3018c62b09b22a446c584b82d20512b14c22b2c5155fe3a7957eb04f609c2a158498c16313a158c2a9276a0ac2999d33326ae13f2c23c03101a5611611282a6ab975a9c04883ed2b95610e39686970c1617a4a6b875c84f71a1413d58418d420edc45f938ab07f00c4251583d891e4fd2bd1c71b2f455a9e2f096a7040960ee3d388d8b073097c1f3864885130be41449837900a2082c1ac22b303a0c8418c803502ce0512b24c6b3055259242fc58338c021b02a50c56929414f76afe92bd07ce46169ee91850a9160c62ae982fb052293c2a28547094260b62038038b05708a40f85829893e10142a149df8b72277c9ba58278e1e19f2988c477262155561fd95552a6d609613486a32dc5608e132944eb043) (ReplayFast.packedGroup 6 0x15940ec85a509fe5442a86d93d089e1594a8659a5873659dac9ec2890a0e1c6ca88c2e70e622d1c558832906aa5444b2558018c46177281bc4ad206d5a060438480aa2f022ca8b52fb87ee4beab3bc4552f79599e2aa8bc0a8d723244034e9d8c2259dcb33880699db021c24148a38d2e182cb4048078d36117c35f480384ce6002227d9e71006678c14485070d5a3a743a4871b0e621d4c16c942906a20dacb30844f1bea2b945e5868f04d2032c354880708e652547e98ced09ba14ac0b78f4d03a23ccc7bc84a9035a239c419834e889f679c4018e9d33c60a24283874928520dac1a886ad0e622b945e5826901961aa445199f5089e6692451c6a908a6201c22a868f173d201e36a86db0c020acca35828b0bd623ba227c6a90a0e160c22788a30c0222bca354803b3ce3a743a487311862200c144993d15ca0d4c134869d29ae30bc5e5845f0196113c300946b11ee2174464844d0c9e1afa227c6b10bf263e410783b3051a113c9ea8806b27b679c74e88030512141cce08c310e921cc416c836b2a362f2c34d845f06aa2a5c342993d185e67c4cf99664b3e30ef427684d92156496c24381d501ee45ac0d98fb0b27b182cc9e88dd0d7d6706cf8828933ce3a74ce08c30ab2b1a7422f80cb33ea160c10788a50bfe2174aca59f58196160c14685eb1141535e398860b319a535ca3559c1b3ce3a74283871b0e62670445188af0ebe0ca459059c1b3822f2acf8d9e71d3a200e3a485692a3654149ce87950d2a0d446188c2f17962b9406598cd04d208444014e9d8e9267c42a7887d0ad2546c74e848f0e361cc416c88e71066610cab38ad8b3e71804b40d68128d567c6247871b0e6267bacf3c2e733ce30d2cf7c3552d9d67b6124966a91cb0b6447259e78e360b9c39899e6b3d723c43af99e986522d1acf3d84317c967960ba94f30a4d678e2b49660b3c309a41a35843891e610a27ac5a90e9213d41f19914b3bf0f7c4b659dd87160eaaab8d2d7270255c2cedc50517d1676692492410afe458acebc45f0d89675623186830d89674e34c86beb3a329e42aa8a88b39f1a0c53c59cd88be2ef2b3cc4552cf1672e1fb8bca8b1706b42c55571aae214daaebc1e52bad67162d78687338965f616c997cb3930fe42a893beb38f19bc22159c58d4e09a446959978e320b6419481f72c96665c41959c384ce1a1446956778e3259da5bdc45f08c62dea584c4631611619e347847507e60facc339684a96b52d43c2537ba6f666fac0bd4b5337d54f61338a5ea5b704e454847f182723032253d53d0a650b9ec0f835705b21cc496d88af103e2054ae084a714d20ca438e981705ce0b9417d82f9047e1fc43e595ec8fe307843f859b18a0a160ac0fcf7b279e24344465475a8ea4b64c0f580d88ea66c2a8cc6af0555531622b8bc48263546409847f18fee1fc410a94c503f5129e2538a6904ce60343528b12b383117c2c159b984ce66e2cdfc6a50f0966f60b781aab35b1a9ccd659bbb35e05d42d259b98d326032cdbc6670cde1b5acdac74d0d6617e2cd9c089010e0d12cd8c68f274966be2d297f10b4d66b63528ad8b35711d436e59a986ae592c9e7890d334f55145e559a5842230bacd1c5b12bee501acd0c561333f11d42d3595f981a657c5905579856e55e2ccec0bf08061102cc8c69126fe664401c56698e620ca416a9668b337058c0a35991874a10eacc2c499328d21f643e828916c16606065955aaaf70ca4abd4b25964a642ab32c6b32cc9657e1949858b2571aac3a686230bed4ea639885032751629e0d69142b11b10042af97b2b0db009ccc856cf85b205fccba98a72d9d23b635588ecb08765d49a84289b3020a246145669b0da6162471c66f05550a26cc2999b05122a7459388e306a20ca4c95964a8513238c1b584990ad6651c622995f0e920b6439888e306a21c6c54e8aed04ce0adc34e8b270652610cb34828918821804107988cb3371cc438d87530d5a642c16c84fb182212342818e8733334fd443b958ab30b238c1a89984b1e3052c9c898f0b32f20541725995b0aa17facc9c661151e110c1f48486b32301e409a555786be16c4aab598f84b64cbacc6c08705a1662e13b8f16b313654c4f244a786520d5c16c872b25b6196c253598784ce6032cc1c2111066207c17c5951920e1e12471c8e310fa0d545b0594186aa0d745b1564984de5922c9bc8b727da501ac3dc6af259a0a9c12994c291e709944794e43ab8e5f8422048e3b26e238cca048ed8d1a6542471c87d16c21cc44768c491c96238c54e4c0f87e21202471cb6117a21a943c288e3121123b6cc1887d0e36229cc888c0f16c2310460895af091a4fd443b88b91c86311430588ed17a1238e24c826711c605e425e8bd130f62e9acc2cc49153a2f44aa2890525ae592c59355578422555a721c8a718821cc4be18c110a06132c1db8bd0981f1d4c27d85b11c86140c6075937b30a1cc4cc1871b1c9630a4c1e8905326e22346245937914e64daca0c753182213ecca0598590fa2d82cc1c2d910fa0b5c58256cfad9e0d3acc0c7310e3665dacbfd411017965f613392e2b2f7099cc3dc3f730f5200e401828cb2f3094c11958cd84226332cbbc35505b2123c0bf99750a6e181e32e86590c0e4b8acbac35505b205fcc4d59738c16179acb8c72b274d1ece34487b2b2df))) (q (ReplayFast.packedGroup 6 0x32caad9480b47716bcd1d59a58d0e4f6c2aa99a4b49b693421d455b8802156c21d5a4f84ee5b62d26c1a9087d59de34393db073615545f288b310aa59dad25d2190b8246caa6dc72f29b569261448b74a8431574a105a4786d2229ad22c229310561be308986eb48709f40738278b4830b9c5a84b5385ce2d4ad1fd47d179568f6283887ca98b53145c85a3b8d124e221bbc3770db94eb60ae81cf275a0cb2d1cc6ab0d662be2d1bc6a715ad6696b2d99a4b46b099c9635a3386b20d2ad18c26706ba0d2a97dc39b25f5636613498d8b45f0f3c237589bb13614dad05c39b0d0e155420f54b188ea52c2cbbc73d32ed55b632286dca78f2424ab647d18212053c3e844c18d4a0fdc469883512124f1a20fc45525f5106e1fc8553091e1a1c1cd85af34124bfca3e88931122509442988d310de4f6c20f841b0d3e130412283dd01d2056cd0555878736561caae5a2d8fde20aad15c55d03b2169ad14c5011845689e34c8788af6f099415b97b6b44b123428086f4b447180ca475a218abe15ba37ac2d902721cf437a5a1f82724c3a45fc739117d300e60192feb43b040c24153278d5e4c9ac57c6ff0dee62bad0dc6cf0cf9556e449885d2ab5686610788eaa7170154029938ab42f08441af91f2b42b1ab4b2c4c03a92654b25ffc3ef26352ff61b4828916d12fde5fb8c030c0a2ff25ddcbbb17fd684e305860318a96846047808d0c861de2d07c73f06760da43ba858d2a9d4f4e39293d2b41b18c436e54f588aa0fdca7a53d38d5a1cfc9e95a0b913e187ad04d2ff2cba5572d03c1b71fad68161f283c4ac771d0c3bb53a78d3258ec9d353d38d1a18c4bad94510bb21b549e98772b4075f34c435a01805a0512cffc11b33fb02a40c359fb888e432acfcc475088967de1b49750aebf0fc4baf59f59fb606cc86b52ed88aa4bb2cf9d2fd25b567c619d87450ee91e0e3958782b3d707bc16f59e985aa1c8c9fa44f58a2a13d2228c85d08a1679e0a481430e8658aacf2c76d09ae1c52ce0d225203a12cc90c5999a2fe4654259900a8263056c0858130b30700c401795cab2d71254a3f444f8d1e113acafc1090f5d64f61fc88d2a8eb0d74a3a58f98b6e65aac5bc691316d4c9e3bf9326afdb092cbf658a78e6a66faaaec71f2ab94e2e399938aa7b71c7c9ed582b85b660aaab9c6892ae558061f9960085c31c74170585987f2154420e4ead8d1255cc0fb8eacb0a31a3c36b58438c0a314ac1ecae115ea0edc56c57a98d0e6692b42c2d933062392b34c5670cc2199cb30d6590e0a150a9afc26926be2392acac0d91f95562e3378542aa87511ca88d3d5106d4b6e1f78480983b1d1cc7c48f988ea11042228a8f07fe5dccb4248ef844266d2227c4750db50a2617682d90e62113c60e9511065223bc47c92db0512155458652db85da0b64398844f183a544419481d925b55446281848d0e361d4caa152db983a23bc47c844f0e360b9c3a98b47091a153416c82ed161a154c59085672a0a527c2d299af16722ae4046816931460d4c1348211046620cc1a798a72119307647788f9089e307414485551735307622788f911de2c74194854d0ea60bb496d81d92cd2159ca82949f337666bc60e8ae1011a084411991ee91df113c38d87310ea60b64a88828909f6141c743958b2a2223baaa1d85911e24fd471d8e8702ea61441a25511aa86544447c854d089e1c6c398875305b22c7419481d92b2a13fc3af88f12cc260f49fa8c0d09165b3e2b39946acc316c471d99e5183956562d285672cc14b6e227959491df0a24283844f0e361cc416c8b1d06aa0ca43af88f111de4b5c40d964b25b60beaaa1c503091a113c38d873105b20bb4aa15669981a154c5cd5661981a610c5e3558b891a6662aa1c1392b1621dc9fa8e872a523502676c08f19d95436126985a91f3550c246848f089e1c6c39887532a1a0a2427d85072556303458e83290ebe23e42af87a31736160c22a8bc6aa1b550c246848f2a1a113c3a981d9181a2c742b3855d065266ec9245543889e1c6c398875305b25984aa184fb1d0e6664b345543aa1a1c6c39882d92f52550cb6793f4aa875984227871b0e6221dc478875f0652550c58e57a9acc2113c38d873105b23a1c95593f50aba23c4cf7995ead9f16c474a858d0aba5414cf78c2eacd31cc416c8b1d06521d7c4788e8727e95986a86844f0e361cc427f85070a0621f40ec96690aba5982b34c5a50ace59861aa96cf181956561738c24a9ab11d42b094d4aa1b0b9c22795950ea6113ca8684fb051259842838e86acc30b6439882e72a1a0a24283871b27ea67aaa86c44f05ce5434acac48d18495436a86855d089e0b9c6128e950e360b9c39882d927ea23c4cf49858aa23113c1738c2506aa04e4b348b46aa1b1c6c1738731186a123ccf7458b8d362f92227c44f2a1a15ac2c5854d2f5219bc9ce54d7b21619bc2ae97a88b17113ca86856b2cc2113ca86856b0e92546c24c871b0e62651cc8595050cde5ea42ae82890a0e5654a6b84630d06228c39882d916722bd419483530ebe23c447788f925ae206c3d188b70b160beaa6bc44f2a1a15ac24c99470e922b2c1aa826929ae2edc3589510ab2b1cc45de8af9167e0ca43af88f710ba511c5ee55118a0e2ef45c094d72b2a2edaa86c71b2a1a0a242839510aa1b113ca86854d0e36) (q (ReplayFast.packedGroup 6 0x4ec42d581a703522e4a4cdd6e51aa525564aa96e735e12556d7a863b0ede16e455585bd04be08c4bba9afb2c6a2aac2dc8059133628f44aa96d70422280c6f78d1f099237aab1adaf506866bdc33586630db611f4b1a5afb8cd616e455585bd04be08c433a9af986e20aa2d7bc3710cd66bdc33a85b9155616f412f823106fa0aa2b73c5b70b720fc4b735af78b722aac2de825f04620dc4b669afb35f26bf4d7b9b011c996bde2db8af335ee3762d80c5b70b720fc4a6386d335ff0a0470d5afd8b722aac2de825f046237ead7dcaab0b72310c5778b6304220d4c6f15af9b5ea1dbc1bf96c4b5ef2aec0fb8a60b5eb16e4555825f0b6e19140478344b5e755cccab964ab5df0fcc5534dc584be2d12553c25d34cd2a8e2db85b9154e2a8a557cdcb1916104c6e24aab955e6bbc12f8aab06762d14d78c66b0cc60df436d5aef955e2aac9fcc66b0cc64fe2d76c66b0cc61b6a610c5b70b765b1c1d7856118412e4e3398663087e39e465a8e5917265b2eb658d0c9727104c5c95aeb990e360c13b8d789a270a0c6be4cc19a2633040d98d48b5b7094c1175ad9adf61c0c3889ad8955f5bec55587030e222abcd6d837535b30c6c18c816535b16b6e381871135ca0dec18c5ad98cd616dc33185b90db61b5c1f8810104a658d43224aaf968e2ac4d6c8aaf0b6e3164d6d95731af222ac97c9ad6b5d3383c6e8827719556b9e12182471b6d6b962dc85bd059a0b2411753e386ce4f8ad71c7030df61dd2160c24701d60b02d70c21f04c16b7e2dc85bb09c20f126f4cdb30b8237a2d61c53b0ae52abed6f9ac315561c0c38882cd05924e141b98318954f2abc3028aa6b5bf0df4d61c6010cc62aac33586d6ab8b1c0c38885b90b7a0c6c14995c49b1f363c6bc4aab8b6e16e45559ac3309f613c62c5ac39d4a2d1cd618aab0e061c44d6f831906ce16dc5588c5932d22c02d6fdac335816b7615b8b00b5b731640fb8ab0b5870cec2dc85b70c7e6b0ad6cc5b70b7a082ad6bc2d72c96099c0d8834cb5ab0b8cb125ac395561becd615ad38082090c3805a6b8ce6198cd355ac391a26b0aba9c2592ea66b461f9954ab09316f42dd9848b59f0b8c6e753ad81d64eb25edc6970d362f6ad66c7030e220c6cae28367358d380e67c84b31c056b2e6ec8e1b04ee32d2d64cdd91c7a0b8c6865ac784a64e12d62c5b70b7268b604580890c85566e1989a2d2b355dd62dc85bb2ee96b0ec7c8c578b72315ac24ca4f2775315e62b86110c06318262bc5b70b72612462b5abb8d7a386ac51d8a31065314e16b872104ce07dca2791f505c9308633985b70cc616ec1f48bdf88820eba5a0c77507e6520a555c5b918ba1c0c38885b70df62aac31f833b16820d9c57d9ac10eea0c741f986430112035c629814118426aec5ef4c53ae4a2f7c0658ce4968316e42db8aab0c7e0cec381871135820c62555c5b718a616e462e9ac306763194b6f8b410c0a375c0fb8aaaadff046cb7f5ac38b6e314c2dc8c5d0e061bec3b98c650c0a3a92d60c7030b6e16e437d863f04a66afe3ba9abd87e6190ad5dc5b90b76032c1db83c919b16ae6a8b9ab787de121acb4c26532d12d161f89a6696772d14599860516756ad633486710dad6ace2b48794b5630fbca0f852aa7df0fbc9f75aafa3be48a413b8f1ab55b44cc8a682771ddd6aae89b8ef304ee454ad54c87d188d6a9e8cd92ab0b024a8ad52d22123a209dc7875aa3806e08a41e15aa190fa274acc5d1dd3316489ad4fc57f0afa4a7a974d8b525d16a7639f9658b53718ec31e8092a5274a847ea844725256a669529297088e3f6ab47c4992d1d6a5e3a48499351d1e0e3528782b52b0814bf35a938d621d1cc6a5a91a8ca4682bbec62731bd5d4e02497528beb0f94bbe85f4b51f016402e84fc937b26fc4de8038a6671c1c9995a8d8ea20b6c38a550d8e4a1894a865a8b86ba55bc96c93d8b5130bd410b553f822654fabc5c05d2f155ea62aa97a8b50f15e422a847f253960de9dc98370519648ec91866f0f31687e16c9a1eb50b52ec7e553678d5208449b35a8382ce55f2d40c90525ae241c40a89090ffa5094344826705ae1c840fb957326ba69fe13c82e534860bac2e583d904924fa2d3ed82b0ba617e2a99c3552a653ed60d78fb4b4f7564c1c248b98422697c45c92d711c969e61f183c4b4ef0dac9f15a758e6a1e12d39c13905fd697e39c9a5eb1d71dfcc75854a838b04dc0e25a7184525ff2b42c73b2d0969beb259a6da5b2629aa81c48f2a054b0e13495370ffe4b0ad35c0bf088569a63778536b46709a4d195a678b7216dc3225a65a84a55cad31c8a7045d1ece2d782670f65698612f8344b4bf1a849b34f8f84223e3ac5ec77f31794bce37986eb06b64bcc9ec550d8e8e1ac460e950d0bf169767b881bf20e9696e453942918b55e7e350979eb41716bcd055a599f5242940d99162b4af0a245ae461785122dba006c241057a20343f687ad001a07e21ccc3990c2e170ad2ac605291d694e24a94ee8fb31f6429b58d982fe0fecc6c883511265b66b6c956688b70d640bf83fb0faa116c41a889334a55b66379853688b7072c06586a907f60d6413485af100a2174c6c9a3b2a6e0a34a9686810476116cb6c47d582fe0fec0e187d527024b5cd29c5370de64f62d28c0fd26451f6644b87d9038d61be34d986eaab7) (ReplayFast.packedGroup 6 0x5b0c5ef81c92d8a0eba286d7970f510ebe72c85b70b766c4472c8aa32d862f7c2db85bb075e5bb4b7743af95463964b6195a7016a20a4d8583af11162f7c0af83231842143460d8cb50f5201cca08886b2ec2325c68081951abd325eb618c97032a35ca64bcd0319e611bc22386bd197252b467c450d8a1a3962610caa31cb25b0cad380b53616222c5ef815f007e1eb43ef81cf17bd0ebe4458bdf02be0c8c72c96c3009616dc2dd96c7075e01f421b96ef18361ea4039941110d611a472e8ca32ec2358405c9791262a337426496ff1a5d306e020803d3631222e6f59b032db520a672c85b9267e2f7c72c8aa32d8639dc076815f2b4e16dc2dd8e6b00aa20a4658803d0f525044b6383af0116102c05c9791012a034c67548299cb22a8c286c5b70b765bb205ace59154616dc2dd850d016a20a4b768cb08f5f042c3d748299cb22a8c28680b50e061bec3bb8bdf2d8616dc2dd83af086e329c6518c970eb216042b08c468a1b16dc2de82370a1a092c12282091b75143611b85b70b7a38e412182091bad02d62868bdf2e0e396455196c32b4e02d45ef80e5007a39642db89652f0e39aa05ace5915465b0c05a850d17be039401e97072b4e5bf4bc38e28816b14345ef80e5007a1c0c37d87772e0e396455185b70b7602d44458d05075e25942058e612bfe1ee4414488b8eb2311c72c85b70b7615841d740b58a1a2f7c05a87030df61ddcb838e5915465b0cad396fd11161d646108c469117222c730450d97be5c1c72c8aa32d86569c2db96eb1aca5ba42868e2f11162594730488b84962f7c072803d1cb20154aff87b9007a1ea43e285b70b7a16ecb6383af0122102c05c8011025a0824d67450d97be396455196c32dd63594b748e810af2039401e87030df61ddcb8395a700961c3c2dc85811c561d6412596f90a766c2c72e80552bfe01cc3dc888b0a1a1404d8496c719ba01f404896ff1c3e13e4b648c1a8a1b1434262856eb6173964b7ec5b712c95be65ef8e5915465b0c07285b92dfa6c2c04c803d0b6e16ecaff87b9362202e26b2cbdf01ca00f4b838e5915465b0c2db85bb075e259420581952dfa026405c87b91aca57fc73085811cb93596d8b824b2df120a605c9791013233844148d64a9f719ac33a85b90b7a0944117823126560c0c08194fab633322cb6f8c96b62f092c1228e2b2dbe372ad8ac5b70b7218443058a1c91e301644784aa39cb216dc2dd977315456c1e0e797cf05796bfe02a83d10e012a8e72c9b071545324e07580e519255b460d68c8292db13244b64deb80aa014c6f55457b5fe3992551cbdf2da2072433586630b56515c62386d515463a92d89c5b70b7a0822b83c15f2d7f05747174bed97de18145f64e1f8e061c442dc85bd045e08c4150831a966f3a14b838e6a966b3784b5f8e1e965716e45958b3715f6184459a5b1188160ebad87c70f0e22065c092532f84be4cba59bc5b9166e2caa553c66b0b6e198c2dc863f154e1b6ad86ce77088e39aad85d33f1cb92f7e72c8bdf360e39e2d84c5b70b7612c41d78e73081610dcbc88ca2b2bf053ccaf5b058b6e16e4d8257dd87a25f72d83c3e92d8d6c163699482b6070c1cb1a4bdf97be36b2d80c5b70b765dca5efcbdf1cb16bfe73f84c91a692f7e229819f034619cc2db86630b762f7ad7ec6b90c856aee7529abb1cf16bd673a84471ccd6b7e1f29adeb4f305fc5cf57d78e061c3caa6c05900ba13e29c2cc411802153c6174c3f80ae5532551c5b70b7230fa478c11326e91fd60a982f535ea0ccc3fa882a9053015c55143998b7216ecd3c432d849e0a549c241fd8132039c05b41f991e21d6a086c7df10521f743f587c502b200fc12182e32fae04b419a832d0016005c087810d0e621c6c3d681f903fa1f9c34488ab07316bee04b80b6b5f30a5ca675af781a200b40a14013802602dad7ac23d05ea084ad72c72115416b6606f80eb199d6b1e335866335ca6b64d6386d6b5b36b6433192cd274a6bc61298b44b5b30b2438186fb34921dcc5b9836735b20e12d24c33b2c6932f638186fb35821dca57dc6050c063192555cafb035a06bc65e495592aa0d54555584384ee59aab5fc2f71a4d2aae5558b7492ab2aac5ba895506e639325a0c7030b6e16e437d8b410ee5315e2dc85bd049e08c259dcb3b1b1125564aa8b4695f7345c0dc8cc49547011c2de85bb0152045401c4955954625542db8c5935e62ac24aac9550e06198c37d8601259a1dcc62b4aa3954629842db8af30cd6198c55d9af30c021b5c57d4b738b7216f4129823096775afc6be4aa395460b642dc99e1106a4f2ca038c62954716e42de8aab04fe08d46fd87030df625543008773154609fc55585b70b7208445b98c4f332e2ceabbada49181125564aa8ea5155658d4b73837106fa25549fc8afb18c337ecd7f8e4c95f716dc2dc8af715f6180c5794b7398c22dcc1088afeadcf19ac33a837d35f15b26b738e5c98bb5b246ca4c5798ae16dc2dc8c6530863172ad3d5a707be0f7473855a7ab4e3a12b61c5b70b765b0ab73ce770bca37b2b64cd7d0bca36a2701ce031d4958d62dc85bd2d5d39462dc85bb0785372672885c11b91380e6fd85e51cdd354eb648cf497273a9472c85c11bb128f66c78da89407380c7054955b5ea1dbc2db85b912aa531c1f89af706fe5ae4d62825f2bb6))))) (q (q (q (ReplayFast.packedGroup 6 0x235c35a801f003a061cc858a1f010a020435a801f003a061cc8585271302235c03f80450096140c4c39aa113163c9429d9713051211144bd85551e224a024c5c0470096537a4c0c8d70d6a020400f801d010a26040c383553216149c4e689c1130e274a4bec97d1316274c04080850a56235c4c083551382525c4e649c191ae020400f81431302278c282813906d642aa4c5c8d71302020400f94a1028e273409c89872cea27424bec97d1491261e2b3949e93071c7ccbb497d92fa235c040808510fa52842938289008e012c4c18503223a4a0c82384b5323e15740bf898692fb235c0408023010a15e429589c1148a13141e0828912fa2cd4a73898a966b141c1db9290948b141c46b86b50512260cc85949b130d287e14489829383235c4c8808100fe007c0118083010a0dac98588a70e924c6451883c5028e27ec28089c1076e47dc85d82f724a926962a788fa923f0edc9aa491b8512265248cd9672ae510e61cd92d088670cec1c243e1af22111cc6843b9870e01cc42695dd07710a76029804f217e422c7a5829d087210cc76783e10d1e1a441038b6b2102435459d909704ee247c48d8b670b82431c21590b687c30a7485f83e10d1a291450f90c700a6422c14e83e10d1a081c84084331d9e104c48c89a504ee170484b86cf21a9287e029908b053a0f843468207210210cc76790bf07c61b4436699dd212e435485b82770b82246a1f0c04f1e9642fc1f090c7135703dc99a43e188663b3c85f8a1f21aa2d9c4d583e1172d287e50f84331d9e10e414e804f1e96014c84582530b9a173c85b90810826246413b8b35212d2e5e2198ecf217e26ac20990b707160ea250fc4331d9e014c84590bf040e2dac84090d516ce287c4d585c107c2677485b4b6b84a60f9c2f88642887310e42198ece88732dac0278f4b00a6422c14a909704ee5cd48404433809e3d2c14e805f00ca018caf984330352067c0d28439218e434483c8fe7216e15fc25a973887c30f8c1f090c7082642da5b5c04f1e96014c8458295212e09fc00480632cd6571c7674a45a16e17ce1f099dc853b013c7a58053211642fc69d8d3916d6022c07a80f7218e17cc14e82a1054642bc33e97290722435436c95fd2c222d9c5b78363148917ce0278f4b16d603dc86380f11d9e03d484b808900a6422c85f8b97046609342f985f12102435436c827716ce247a5cbc04f1e962dac044808b00a6422c85f8d3b172e013ca878f4a972f6a8c117932d015b02b406c4b6b809e3d2c029908b217e34ec5b58b9696cf2d9c35e9096972f0344018802f015602b499698d307852dae0278f4b00a6422c69d8d392fca034a5b3c6b900a6422c0278f4b16b70a5459dc24f166b03d416848efac5e573cb974881a67e23bca7b484b848e4eb23bbc73b3345142e1b49ab2873349f4223927480df02d41cb96ca802f005c0d2801700de065c0cf8c2115563522037c017361e01ae02285bd0b7630fa00bcc21196a039c2858881172e0e6400b8e071b06348c70584c9034602d41cb86730cc6110c6458e0e802f22042858b970732308405a83970b6e16e46498777002e0bb462b83831a2e36746d48c5d1b2a132460a96f31b1d005e3bb8cb501ba308400b832d0706331200bc7771102324c2858b9707323084035806f00da02d459a83831b3a35f462e8d95070e13241dd87d31096005cb8f4b358eee30841c18d168eef22042858c21166a571462b870319261bec3bb8b9707325bccb6a85b70b722d9c5b58b5b194e2cda59ad5c518ae2cec59a8d4305ea37ea59ad5c518ae0dec59a4b978e061c3c64184f89103220465a450b996a03a473c850b196a039c06e80db07de2e5c0b98c79199e015c2438c9b191e00740694c9b82e614aa647c66b0cc66a6c36b4c7987022e5e6108dac8a1732d4610850b1102167c2c98da2910303a473c450b996a03a4381870f0a1613e464b8e788a1732d407380dd184202d463c8c8f11022e5c2858d170b2e1674b0e8c8b1a692e5e05a85b91b3a338470585970b3a324c196961d1cfe569420b8b96910302d41cb86730cc6110c2ce8dac8a1715e407380dd184201ac03780b50b6e16e464d8cc51b063654649832d070e132462e83bb172e3054423839b1102142a64dc0b50b2e1674b0e8c8b1d2d323e63c8cb501d2308405a83970ce6198c21f8d991a5e397473884c9191e164473a4c8f9ce202d47398c8b882e12b45c24c8387c65b5a63cc5b90b760f22610c0e501be32e4b778c79184231fcbf096d09843039465c8c212dde324c65880df18f20cb46478c971942179464580572dfe320a645c0b50b6e16e40248a1b0b82322a641c0e51972320c65c80e51842037c63c96ef199606c464d4ccb852e525265cc0df2b8e33ba653c0b5072e37242f28de8992f16e42dd960a99270fc4d82439d802a0e72610cc932b8e6b6260dc249049609146108e0097bf03ac0e740b59cb2604405a4aa399ba06cc6974829879e4eba05ace59360202d21d7c5b70b7a37e4adf8448816b0ebc414823f016a2f7c55183af1052091405a82373606306a610d6df1b6d306eb1a830317be6c4c6df81b51a352a8e60d8df91a3e06b46a781b3036a332c5518de298376c0cb6f844890530ebc05a96df10512a8e07a9af890532f7c224963506060c1c72481b51a7d0ebe7448e591546) (ReplayFast.packedGroup 6 0x121c24080ab0d5e20c24a2c01d2ebd25061f595de927b00f4286493b9dfe3c743ac8f1487430e1c1e683a08c93095c38a95e90ba61924ba086ab34e124d61ea804301da05743d4492f81160224323492d8e5e1a6c1db860b1177179c45d844a92470c5cab4831a92370394bb0491787aa0f7493b4915807e00f475e46e58d021cbc2828e9c8c530fdc34d844a8bbf0a1414191f089873e6c7c682811f6512ee23193c127322284cd844b78d0a099415b8278881b0b541948ce0810b4cf4b7a408389861b9425d40819ed244e4141914480ff007404993e504ba1dca03ad1591ed2111c8ab404b8d1a18c4bf34049803a0164a0c40478062100ccce96bb0885011631486d48047010c20983d529b900860d98ea8803f00ec7ee401d99de12dc00f80450042008c00e894c8043012402585df3032177200ec0450042020c25b8cef003e229c117803b00390116677801f114e01d4010804b01060214321864730421984c71403ba4de0a1c902402399de007c4538923122e01d44e68023007628c43018a228077007c67780751281008e4d386031345007600f801d00fe12dc0688fb70042020c25b8cef003e229c117801d00fe0344206804700923e447c38f3105020b8c7cf837d1f4d007e6778369003e292448d89ea803f12dc4a689171366007c03f808500ea24b42438cef008a00ec0258c3f2c4e642c48a89c71426281c22d8a28803f0214677896306d2020400f814306a212dc01080230782602c4b3492d92c633bc1b48081003e050c1a88923128a254c4b3808500460f0c48b8075096e020c497892d127a24d461f83b7027224ec32198e092cf021401183c3081a0b5448b896713ba269c4fa91d5091a30fc39e88331382286a4b3c01d00fe12dc06889c713fe032c1db81391e89258e67783691329250603f804500960214aa798210cc219bcb1384430b1e121a491c0751481245e4e3807f010a01d42058483096e011402480831246250422b82d1354a245a491c9630196248a4b1c07508ae2902491c07f00ea12dc04182d1010a102c241801d01a201140248eb51f063e6413b892292c30adcc11495ba50e17048ee4957836e06fc834492985c6449a206c40d12c601d44b484b7125201fc00e808501a2121cbd2895a881b25ac25b8929081a25dc03f801d0042020c4b080d112b62514285822f12ce032c4ab82111f2525ae03a8969096e24a420689770042020c04287470e7e1d2c117896712d6191ca31895692c3258425b8929081a25dc03f801d00460214068895b128a0f04a38896692a71cfc0428023128a0f0c040801f0a1615a428a9692928b12dc0108023010a691c60a980a9267592c0fb92f925e901d62068945126625c449189eb010612dc010822d238a01d4347804b119601244a68995145228dc4d981f704220e6c8d24933881a24cc4a2d92d14a524ce4a98971132a24cc25b8945144623949f68cb092670b541948731051212dc024804b13ae24cc3468ca70bba0d4c4ee86012799254e4a98cef325a2652677c40d14a5254e4b88721096e008404182ed05aa08b467789450652254c756891692a7103425b89530c021814c4f893c99df25c45248353332e248a516c74b06d21e4a4e6ca2d13993386390956099970844d2f439987323eea516c6110c0a28b260ad5050ad20f0259dc3fb26c263ea206cb3b096e01fc04182d1182a103402491b2982b2cec5208cef1995103659d8a41199633bc4b8892319e62cec5208ccb0d4e12dc03f80450096020c132868503ee0b4451492191dfa38643928ce1182a236c4d9840d259133ce6658a490e56333c4b84cef856e248a670c049009663cc2ef867f30652cee6658971167665845244b3b92e2248c35c804900962cec0fb8075238e1a3c4d9839b13d5333e16b95c0999712dc4a64cb98d565df2653c68d194d32c6024804b0d1a17746538601280e28c2653c04900966002650c2d71381323e16a89c099170b241b38432987f1c9460a4a45a01241042c09044896f291425b89948f070d74d1344b792461e0c4b8833b06ce24543a984b7007630fc39298af145228dc641da81277930fe49182670f0625c44f5872306760d9c3a284b711a21dd43008c83148230fc34c851503b227fc1c28735091a0acc48c8a290c4a28dc2d894d09907248c3c184b70d722cec1ae9af2987f021404087830e8a0cec3ba85231426234430084b714821a1461f8625182a28dc4d993bd08c631e648488c933a530fe3c1874506761dd44688971010602140248a290c8607dc95e84d923bd29165228783167612dc4f58783148201d43478c3f136529165228922987f0e6c49189711ef6655c9684c158092012c5cbc6910bc12dae34c86c088371c7c20d4b67a7061eca59dc04b1452232c5204b3580a2657a522d9b9096d1e0e4918a4912e212dc3c1890525ae658a3c1c783138d287e1cd81f7238527ee259928493c70144a5749d3a59e4b843c149d1ad624b424e6c60b143527062d793f6932306c40d78fae931706e483c4987a1be563483644b7896e4c4c529498182fe14c69a185308ef71dec8cc44b7896e294a4bec15d204112de25b897c92f71d24ada44b78d6a020400f801d010a235c4c0897b1322050c0c3990b0a4e27ec25b8987355112de09c8047009614046988fe5216a12dcd12497b9302)) (q (ReplayFast.packedGroup 6 0x160cc7a86be92270adcc3147e5885a02fc840464b806608122f4c03d0082010c01f90111d7e10dc80745c783aa074485f4361946a00f4020803f12de248413382d706c209f43fd88150fca0baa1b0c9130ca219fc32586890d0a289c51f85c721565ffc9668a51283a264c4f4894b0e4617a41b099508b8f00f402080430c0218c451386890b8e233413e48ff8c621b5245ac7430a2a5142454c73f0ee921c623e94ec8bd3010401f91c68bb31cfcd0a42e98bb2541a109d48f26ee4dca002ca35000a291c513872504262944989873f138a252c17487710eea25bc30083230676264c1af85e885d31a8427f851513d227f42468739076e23fc9aa860110f623449e593671325084e5238a35000a289c399869f05d227f410984ff13d212344388601138a21d634f964e90e327a424684ff0e4a23444c98819827221d49834213946a291c0028a2705d227f434f87330e4a084c468877913260c8c40c896e84270ba44fe87250c0221c43ba874513261a7c98389092796084a438c69f0e660c8c19d896f1326206616a83630272505a174c7250a2a1d0c3ba896f06460cec4c982e9120e55144e242e985aa010401f881505d21f9639189e88e774ce4c2b45e985aa54ea2e5c5d5226d17262b085a6897f0c8c3bc440986c21022034c8c70fc900160028a4680cf1d0cb3d400580ce28d400287330e721cec52889fd0a16264a002c005132601a4390896e8427523c4e2406993d21a1c02180410b9600f46538a050426294403488aa842701042b39313300a252cb828a3e800b00f402089e9194e557450288ab116a4b044548819000a29442b383692a9d001634f80052896252a002c33b04fe0d9c00293790bd228fc30082c93036322a033ca35148e019c4d84069a5821a7c9824067897e603451f931314a21ccc3409275115622a49bc88b510324b0434f827f0f0a0d44002836313250016107800500ce01a4020803f05da0cec10995bb12de1fcc1698721104a0ccc17444bf929612fc50285c910e22944399956f1212271450283fb34762482438c569138a27f439c88bf3082180c1088a3f325a264a2e4c94b097e28142d885c914a260144e28a3f0d0263622e4c94b122616fc02085c913fa14544b7872110e2264cb828a3f08ea3c92438c043007e0ceca2088df268e259481a45c9929612fc502849528960d942e489930676528c1db89c48b9308446f489c4897f49dc528966d13fa244ca25836512124f2c25f89c51bd2688ca478211147e18044c9833b1d5912fe483886f121250940208043007e522c4f486fd09161c1438f84bf10e2172293bc0410ace553cc02836913d228fc4c9871f2e093a061a183411d023e442d552758082010c30185c6a4ab010402187210b9547deb2d92d0a3eb0bac8fa827ca38f21bc40a98c90de60baa8e1c0e7047607d40fe51a7846608d404880370785469639c83b70d420fec24a93b70895007600e94fa91e300744785199803a4fba8c5c01d309145e600e9ab0a17f0074d4d50bb803a5e2a85ac01d25d142ae00e93d28dbf007436f508b803a6652840c01d332141b600e98b4a0830074c165021803a650a7dbc01d318513c600e84f09f4f0074c824f9f803a60c27cdc01d30a93e4600e93109f1b0074c1749df803a277a7c3c01d283d3e0e00e97e29e6300749f24a4f803a293a792c01d2d313c4600e93029dff0074b4a4ead803a5a1a754c01d2c853a7600e94a49d030074a644e75803a516a72cc01d2875392600e94369c730074a024e2f803a503a07fc01d01fd23f600e88fc9c5700749f04e29803a4dfa70fc01d26e92b2600e932a958b00749904039803a00e2049c01d012525b60aa896c95872b2456188bf1589381e5058a01139622fc51d4409842237a21dcc3cd077102c605884089bd3697c9bb98a69bc708cca9082530ef1375e2d7872105aa4fd24f8c70f0e0a1c2c37e89f09b93127c24c83c89b7f235cd314db7803a0fbc9e84d65a90e06fc0db907c9a9f0d54d0f4d3b88166a1a697c74333c920a602a88289a470d7caac408581ca021268fc0552fb91fd611e87f49a370d649614d038e264cca3eac3590fa933ce340986e89eb15a427a462988ae18a225dc5510975142e3a4850a9233099c48c4cef8b7a6a32658c6a725e522fe35088be994f1a1cac34c3f86a65a12096c14f025925ee2b5897a982b1d24d59449d85ba127214ec05105392cb62b59a9694a705b40b78778843f0d9c161821f054d29261ac98a491471cb445148f98d1e23e2520c66f332528de399995a94631d3cc1a44df87c6137a514c7211d59288e39096dc94371dfcc134a138ce6601a503c74f276527fe021974293eb2cb405a49eb8d0663024eec01d07e60974a07412d821204b2011c4132fb61ee405c8009002a008a4ebc307299520a60768828939b467c93681b71fb5271ed3289089383434c7eb81b3233526ce0d78f48934f282c2a789ee934725d452b47cd896a04240a787cc932b1bdc37e84f892ef3bbc8c5841322f1116602e805908b125d64e5897506ba4e5c48292d72c96249a22cc4990e8613e2063c3f708b2031c22649718af646324b5d2ff2cba4f6a4b4c30d0e2923be0f088ee92cf1374a94430982ce5c6c1848143029213bcb154963803a4d049cd49538c56469a4a6c01d261120c6a2c80d701a6) (q (ReplayFast.packedGroup 6 0x6ec76d514b83aa0764d5b4ef9a29603940768ef8a2973b84074914aab9f573c7b380dd1dc13ad675a95e901d2038c75555e99dd603747b74eb581ca03b406f8eb4abcb43b47bc81b920f93e760d98f9cabbf3f340d990ca9fc705740a88fe2abbb61dc4e655abaa36385aad4d2690afe497aa9dd53b20153e66ad595a91f3154861f49520ab9f039406f8eaeab97074c0eb8092ab7f0fcc29455b58afe4882ad3cfa122a606cc84c552181fa5482aacc6650cee11027f8c8ef22853cae8018ff1035e3caa9e8c15327a151a688c95a7231d3fae0ab95589fbf0564b1083349e433c847f581b31fbd2bae138946905552b1e35c96a515d62b1a070c0e11edd53ee17a94faab4f06b4865559ba54e15fc9594f599eb206cc82d40bb84ee02eaac6c27701793d160278f44ab0f03840738eaaaad300b4061413b821204ea4b6c05112d955060759540aac343640d98fdca1ab06cc86a4fe783663f9a767c1b31d9d55660ad814f20e93f960a8815f1fc955060708f78aa773fa40d98f32aa435d24bc9551f8236051a126c2a1049924d63e28934a9f70564b118132a5d71c9497554f9a59a0b244a354ed82e65d9aa64c3d52f0553063be877f0ae152be3318673087d52964588142a9470c440a151ed9bea3a627b2c053009e3d9289ec05500a644f28f3d1e7240e09048da51e78486091c8d751e3a3ce478c124823b23d9478e8f391e3047e48228f3c23d0496091c8f35161a3de08ec9055141847e092c89c4ee3a28208f48b04edf9dbe08f477150df863e030a82bc4e713e13e5e0ae9ad29033123439a88189eab1414a974659891e19627a5c61135e53d0616b891932ca28a275ec3f93129262e82b90df03663d524b4c969037a06c40dd8f3692d3261c0d781ad1e8122c626b8968907720ec4c581ad1e950a7e14f950e907743a44c58f7480333b7c75e8ec71dc63b740a782f5047a0b8cacd4011916212cc008801910753ace7c08f9704ee3aca842c23b048e4212a50d88b0e293c26a5094a31e2e104478454a38826105494354a1a4fe3c3c20b92a2a9373aec2238f0ca9173ccc223903ca90f090c12391b2a8e3434c25a90b880470f5401153198a9e4dd2096c211076e04b28ccc8dd100d20f6350964e90431c1c37f87730c6e18e4049465d892a5304cb54451a63211ec23e88fd129a0b341c2420182e204044a241ff8cf619c42b39660825b032c35493b9306e208432e845080db015c8cc4013825a1f243dd87ef040207fc0368012800310441ea80e908d2219c432883d28220004ba3546f83ce0812a31c15b02be05847fe545b805a0342a1dc03f2bc917562ea97c72e6d50de0a79730a83f21343df541982e6148aa0bc6b330c1262e0d7898aa81f0234cc654098e4665da86dc8052af11bd62d7848d0de93d467a890db0366414a532ca65056e2ad2a02c033005a09ca9fbc1ef0cf94fbe2d785b11542404454c53ed8b5e0b5c39c986b0eb523360fb944f119a55729f2c48d0e7a55029f0c5b10e72140424683b727ea21dc9aa5379805e4de29e9ca6d02722a327aec137285606b40d98f5ca2eb45d420b8eeaa7a305640ae8fe0a79b115453e4b578e6e1ccc39a8b56a77b160488c4ed7a20644142098ed694f7118c53d53b78b02410a9d9c0f501254eb68058ff5035a3fa29cdd163248a1604920539981e603d41c25387af9650229bfc05900b60c5a0f7c1ef04e64de601682dea6ef4b64d13537582fe640cab1537387664e1a9b3c05b04a6024a3bbc2d50eed4cb691995cb07524cb29b0c20d2cae0d043bc52f1a5e2689a9acc1e9041524ce16b8932a3ef5ea41cd91f6a687099c9ac533d84ce0d3a56ac69d0d361a5c56a4b338e3e1c8c59951fb81961e2a8e7d60f25492bae575845715a129ee22b8a7a9bfb33846fe92d0a24b022c04882d09deb43ec88c86bd224907868fd923f239e07848634b638086010401e8ef4957f2afc5b1835315dd2afe1ad8357157d4cd6b9a820d05860aa2999c60335e54cb60f485e0a65715fc9df44bf8c0212fa4e8c2d735e6592c300883510661de4a12881506462742990c283296d48ce01a803705bd40c6048808d0a45182681885c10c1140c681882e3246507860f087f49dff0a7ca2c867c95770d6455d41dd87f2154429941db83ba076c77f90bf0a3a167c36f4eff83ba076c77f90bf08f65a5a98cc47d08f625343bc86d307091a8e06582110d460d7c13482d928de4b8a98ac0d901ae00bc988c08904594c2622b8c02a60b15a49ce5303848e1c02979c26906b60d2a3adc6032ae5179e3979369115e51742f384c70eb51d7e19487310ebd4ba639f9429114e6afc3b952e1811e547a967cef322fe104c8c74a33b1aa28ca597c62332892c5e58b8b2f0e462fe2961c7510e9e4d3a95bc2772de90e3e1f6838f075904662a48119026949f60859ad4a4ef10b41d4527581d25d828e3c5b1076e4ada840c4571259160e34d845f0b0520eebb18413107540d613399c3106a0d2a792c5b70e4a1c5232cd4f90f1119560b797668a5f1cdc3c493830a9e123c29786550cb21e14cf489048f13242c3c3890b1e4a1e22808c7410c4a403e39287729e4b195c376883725c537a619187170ee5329e3c486a517c128fec5f9892944f0584b9149fd83a605da4e2d73f0185088e111862b323124861f884888b07) (ReplayFast.packedGroup 6 0x16545d14b77970e2ddc5c288bf17192e8ebaa816f0e7e04d40169632823310ccbaa816f0caa40c497e8523217653cc1f98ef51eae06740d28df521622e8c08c94551eb12e8e7ab8f090afe2de45ca8ba3035a0edc84986bd218158ce98f930b01b13db66fa8f57a546489c35e92b29e873db47ab81af035a3d0a793d227203a12d490c4cdda1621dbcb2b916320160b8c89b4433886616342ca8cdd1ac306acaf9987f005a612c1b9896899bb10cc28f858d0b26165439f877d0356571ca5097252a525c6c01a811d1e4a5d5c79396d72c6633746cc81af1ac15b5e8588ef5035e3f32793c5930b2a15e43be96d70f1e0c4477c96dd1e4e1af4a3294672c6608ec05a8d0d02ae3e62793d6dd1df21ae4793815728da58ccd6880b5046e3e62a36d46d1de95b768588dad2c655b5e3be98210cd658cc8588ef5035e06c47dc56958eda0e12a50c1ab221b571c98f5085ad2a06aa244c3ef091110ce97e90310e7e1ae4b6894a103464bf439f930b01ae4c7ca94836908653dbe76081ad210a3b44a6490b89eb33dbc8868f58a9431ae497e90310e7e5284b68d30b05a152862b794a10d7211fc97e96d10356030c016984b28d15b4639f930b01ae06ac061802d3096426c7a854a18e7e50641f9837506fe1dcc3c986fd0cde1522996d2e5265a5282b2ec031005e5d5cc055003a39a400c81f464ba20a0964325542b84b253f298fd5e523cb44347b081b320c944360d781ad1e993d467a8910d035e06b479e510d9ece06e483450f781ea01fa84ad09530be43da7b7d0731ede06e48714f5d86ea1e4a4c0c495130126ceb2e8f5d136650aa317c0932e9a190c01482df1e49177e31780928987177c26191e5241d42c698f9152a0ef447c0d690d09ee741dc0df8f7297432e8488681ad21615b268b490730376438a86ac03f0e013f6686a8fd88147028c0614435b02210d2b61d8112d495aee222803108065ebab5ac53b0ac55ac616d81eb2b755ab69b382a1020943e61b490f8a17b014485e56a58cc619cc21d56998cc619cc22151e5850e479270fc7110e1e387ab4bc11333355a56ae38968ad2701f403c85229e8b01447a2566181225982b43c07d00f2149a838c05500a241c2b42c08b010e149ab3dd1e31e9e1eb2b3ac3f30c8e59860468526acbb3d7482f551fb05258d29fac1692a3d43e6a798c1d313e0f0401b822ca12f425c0d690f8a2db6adc21f50e782ea0d12831d07722da06ec8734ba1836206d483145df8bbe130a5bdcb7b179a2dec22b8ba09ffb0c4411841f98e3a4fd40fc4bab8c22182c5d54fe39fc63ff2b2dc3e5078d590e13396e2989f16bc2d88c4e83cf079c1054bdb8d322f6ab07d74d2c1d45660699141805e02acb5a51318d6a530a882d3592e963c92417c7210b8620bc455510387b20f4c938501982ae057480c501f82ae057480f50918e960c62801c2e324793fee848900292533fec4949144a1eb0fe4ce550a98d0a673a851da1330e23132848d15905c644c2458d62b11624d5a7c5cad915c22bd48d28ae48f5f055c3d74ef980aa014c0278f8a9d8300fc021803d1d812b1e1ac8ac69dd73be47754f4580aa3d1282dc1ad22053ff68a08fe102a63ff2585cb0b20b606c48545053a0a606c40d69090a0a743d40da9052961706d40d6910496131ae4585845f1611423e2b58186a10f421c0a8815d211e1af48515217882e485a77cc0eb1df13bae77c80ef01ce3baa75fc03f008200f475f5635806262228f5c1ed06160b7a8edd21124d61af492e401385c6004a48bc3cf122d46d68da82430496476a89cce1712d1262e17882f723d525a64c589689dbf3b7c139509b958e0adc53d8a78a10f05440ae909aa0a31d2c4915025848e08ec89c4e1f824a387a809c5bb20253cee0288f3a9eaf3d5c0d9905887bb03b41ee87009f33010c07690249e9f0144843498781d63e620f7c1ef0e2925a64c389691e9e06fc82840e181c23e62b0fc1ad036a442aa6ec0eb360d3f8e0ab8fe29f3b3e7484b51298482091c89440e181de038290bd7db242e005602187ad0f72105cba3801529b9485e3dc961ea42b485490b83cd243948561ec83d3242958bebe68038a6b34d6410585bd0e29588e11b96ad23c546c6121824b236140961ea8700a033406435e9024ac43090c1718fdea9f74de40c3543786da0c5a923c109082e50da843c05500a6421a79dc053009e3cea8dad1b5048a491a010c1ad00413cde0288f36a2ab016c1278092a27f0b8c833513b898a53da82ec49533dd3fb67f690fa9d9306b47644fff9f4243ec0dc90989fdb454c0d690989e4f3fec7f681af1e4d3c86a3c8d659aca3ee48b881b321653c7e78f8f209e6f013c79b497da8c625f27fcd05d036a441a7b2c02f1dbf00cc0c3439da6164e8a099ceb5122a3d940998fe120063ff47ff8ff902a60bd41ea823d2e4504ce8a081330f923b7c1ce913f20e6456411e94fa9dbf41bc8aa913b02120bd411e9624873b210c3dd83d52f1a0e7476f514182b2055c0a7906a9dc74504771560fae92061aaffce1d1c361c529d9c05727650e76209839d2ec53cd6ba480c29e3f3cd40d781ad1e3d3cd67f081b91e45262e4b4898b036e06d479a513da2c645fc89e90ed231e0564a6455e983aa121a198c2f506613c1e78392a707a64a32783c3dd079e4a6276dcf071da2)))) (q (q (ReplayFast.packedGroup 6 0x230420a80b90f7e21ac48b9a9908d12e3639f941907e62e3241dc83b2245577e0829a2d01b200bcc7151a19fc62a647b791012222091c7cc5097a12e453a864c3ef08893b9e55086031549046620a84111dcd03e607c81930231414ea37867c823303e40cb80f920a60464b4294aaa0a7414c08c80f90d7253c48d090c90b2613ea864d6750e8e1ac42dc877d088a5584a7b90c8aac3111434885d12ad6680aa78c56109f5468608c80f92e7a13ec2ca85931aca0dcca005103aac24682864c3f329e1414e07c95df0ace3d94b1a97570b2a15e435c811920a65cf4b778eb51e8a5984c4b8ec12df21e343c7837106d60da41b98fe32d5208bcb3a91e321621c0448b8fcd220606cc86456f98b2a3592b77d4ab2976022446b836b21ce4e62b76c3731ac9577e08c84faa9c342640da9212823303e40cb8118a80342c4ab095a70d7a5ba2099cf2530c9046608c80f90b2a04ccb9e837130421ad4a0041338232165407c973d02661ad43c79401a9763592099c1330e4a1bec08c858d0b26159c07c877d0d7258d4c32844501624c4c34997cd1dbe19f266ec2a1297504ce39f87730232165407c973d1fc6147c28e858d0b26159c2bc877d0d7258d4bab85cf1d7e50042db80b530225b6c00b9ac5168232f4d6894ab046e39748cd8cf519ba12d40994e5d816a1c047cc83cd1cb9500608c982101f21cfc3b985670efa57bc87c963106d253ea2e7c2592c1e6b14d0185cf040e6b4208cc1190d724ce697e9ab6a47b037c0728eba92b758dc4ad8aa0a43b0bd486145518aa22b924adc95b256545f60c683849d5f3ef40d990b8823303e40cb80f9023214ec2b7411982321df435c83f30a46576c07c873f0ed257bca0c8eaf21f258c41b4878f262640c4a7d8541243a55ac21e94e122f9487635c80f902320fcca0c85232626503c97e94cf2e7a47361ee96e8a1f314fcc1f4eafa6261dbca0783849ac30484a7d4b95a47a58848e648c181d203bc0718eae8deb3f5c0d990d2823304640cb80f887bb426cad34119a626046439f80f92e7a1ae481892fd299e3ad42b7853b21f2596c8288f4504661bd499c956b06a25bb43488d610eda42c478e8f5723c63f8c01e95df0afe1c041ee83cf1182487237ad031262615bc87c80f92e7a414497e94cf0a76046439f84ff28022e54b7687170e4a0dcc8588f570dea577eaef90b0addb1cfc1b88772972b4c4c07c973d25fa533c08c8d64825b0d7c09646f59e122dec2bf86f517295ba6aef918ea67365243c9853b151d2e361bc8772849f2d2c5a88b5516d253d45ae4119831a03e608c80f90b2a164c2c6824f171a1e3499c975502de149c1f5910d08894ce63be851d2d865ba4ae393392dd71da439d5339ad86424499c56e9aeaa4c7ab68d16320fa0bd48a15339888a43ae1d6803530ad424639293392cc61dca5c6c0f9049e05bc2c685930b2a04645c690912b8e4306c098444a1235d544b44b8d8b1a164cc1081a5151d093eb6880f90b2a571c12783691719093eb688119018203e42c685952b8e164c860837d21d625a412797252a52047484850c181f2229cb6895c70b26165435c83852c024302875d0eb12d144c645388d7226143aeb9281692a525d343a583eb21d55b8e88297f2adbb1af493f56d181f216342ca81aa81f31ae497e9ab709f61cfc97e9693023203e44a683eb344261a41b88792a1d761a43c940f989f64c4c81896d102321cfc70b80f921d64c7a07cd0312d2613ec07c81a10ee61bf4973856eadaf10042b756d1823254542b75647829e056485255158abe4b9c222956b093e0faca8a53d3ac8e48aa54cd17f1de6454c87690252991230646082d714ce0adc55b48c191820adc5748ab726662b9a536c933187523069e98a6d14b6230454c4e7586ea06aa660c6fb0e221c3c73a4aab95563302689cd131989561e0759586acbb05440ae90a4a1b3436484c86bd2195591e8f485e5243d58ce35e926e930f1984ce340e1930e0382a79c2f705ea48d2a32d0b3211a0bbc85250f9a1f2229a828c33b06d24142875c73f2e4a54a4019811d06760da4a3242979dea0a5c83dcfff0d7a43640dc8fdc9eef3ddc87581b920f550061f583b10a461c94a005087a8320fcc7b6c5631ed935861b582d0852f3f3488c81b9219503ee14b93a280ff03ec03f4b87a1623bd40d694691fda1af486c4119823235848438b8709f551b6a7590ed20fa06ec8b850879ac205bc35c811920a651b42bc85950b1a5db4baa816f0a4e0fac0d290b11dea3baca7994110fba073c5a48371210d53ce78e8f0912353c7677e8f1d0d7a3c3a828c8d720a153aea75910f036a4192a75c1b129d535866b0858d28db046427d54659b7e0c62294c07d00f214a298ec77d114e1d1c98e85ff0542591c8f54ba3974640726b0d46507023582a32c6b90232414c27d859528ca06ac3a395c72cea4302a32d6850d7206acae390c12cea229c98583692cba030a860d0b12dae51b435e9464a127571c0d54b49969242c2829c3ef0b26413e97085289747413c35e9042974306bc7dc4b8daa524c7a5a4cef520a62e840d886bd24bd10ce5cd8b4b32ee2e7a08cc433034e04645a48b87aeaa16541b9816f026a00b49da896896931cfc21981a702321ae481892fd2da11bd65a486f51711046635c81190b2611fa08cc4330232) (q (ReplayFast.packedGroup 6 0x256e35c85192c1244fc1c281ab2c6a580c3a187730e4a3abc270820d2e32619418883672fd6256ccc59385209e0adc9e94eaf8e861dcc39286b9227e15cc28c960921be45b4b01849b1d8208344e08fe30ae63e947ec919f0726521c75783d90f521f1481384b520994dc62b99637209e0adc7ce536dac66497a697c76d0a3634bc18099e6a04753ac8115339a232410c0858916a0f72e8c77a810b20f6245a754cea900525a9a996c51b00b2679c26b90b486934ddc1a4528baff614ac1f783eb088a3db2926d77709f9491e826815724524a5c94480eb13fd413e8278adaa43b5a3c23f52078d7258227e1c055009e3f0a8d7d20705c646ba8ced0132dc542f602a90bca2eb199433b8442a28b6044b4c4a178e4a18e43b9449bb0ca259424d84fc934f269c50b513f87de57a280fc6f7322d3516826901f249533c66d78d45036633c2894c4b520ed449e3a186fd258a13f2875c625316e0f0a86fc0f7356d43062fc83c2a12344fc7f050679d8e09dc83350899dca09dc8955077a5165b7490c507185e20bbc844504f95da153c5725027a09a57b486b50239fc6402c8b1918f20fa45c48389187007e091c07782f1079e4d1280fc2e323bd406695296052451403e18b936711a12a7e54f82b715dd3edecae8fb69fcf406480f4baba252449c121914481f32eac07c4977a6da4dc45b54119823225da761c6610cd20aa2714d73529fa0c6208cc11922e907be0f790de976b055c8114baf807e4fa25cad6410d892e36340868515412df65ca903e855f41dc8cb4195a912467a0c5c0f7299d04ce8a484171dc103e65da8bae800303e400082af09f605bc0c599af032a5d5409982af000205bc27d97f10d7203e4a829675031666bc0ca9755170d186e221867b03e238a2157c2af01f20dccaa742af8002069400081a70002064c00080f9294e19ac33786610e7e1df41578441130e0fbcb75909121d5176e01a83ac855f062c07c94a70cd600043be873f0cde151cbaa94a92dd62e342d394951075062e0ce8001800254a407c99f682672df441d4001831603e40998b7d0002065c41d41338316000409995c703324c7a099c61b07de03e400082af031604cca8286b92cb6571c2419ab71e8a3e74b3a842d0af23f648cf8eaf210e092402185db233d186e07c8001055e062ca8286b90b4e5834a00949f1c2d176e075932d0e0111de8cf8eaf25624a5c86b87cd20990abe07c80010e7e56ac0c58297832e4c7a0c5c0f903160decaa785da831703e4a82949f055e5d3c0008e170d72062c0ec960d052d0abe07c83752a9d038e07180ef1f4104ce15780fd0b4d000607c86b90266000423b81692a521d2c3c8852707d653b223bc133000253c407c8001293e04cc27d9027201e5414b2d8f45335e0534cdd85792cc21ae4b3a8ec3281e45b47f383690466478c7ec9a59233e1c0430d83d308ed409e0b9974f2181403ea4a85a69d8700fc01e8ec2800303e400099f72a51000607c949f02661ae400096612d0a0b422edc1d909f5000607c9505293e04cc35c84fb2d0a59d406b8001201e176ca00500fb35e63942d3400181f2527c099968501ae13ec2bc86b92a0a59d4b3096872cb605ccba7859b01260fac000447788ee2dc27f3d75121ce0e127eccfd923392dfe7f38f3296fb03eca4e93a28f7f3bfc48146bd87de413a000cf5717463c749528f09353200045bf8b7d0c164a2a317d24d0d7a49022edc3ef0b32413a298c48f0a6111de90e91f8826703e4aa7837301f21ae4a5387bf204e52a409994bb01ae561c0d5413381f254143df86b9294e409ca76954f02660dc41b483eb0cde1984a548ad506a21cfc3be84ff248e10a499c81ab0a3e11dc0bc951f08e2403c39285db0c0218e47c8862f09163e74aef898512fe593c4c655dfaa5620d49e595df126224dca47893eabbf0adca03891cab9f1afc46d92d728360d22923c6b901f2529c3df902729da04cc9238a8ea01f6194af8900eab0f158497e54ed8cde19844c3843f0b324ce27cecf9d229d491e0cd931ea2db561cae741338e7e1df40b48145006a047c08e8132a04f19bc330902725fa53b48b650278b36167c5474f0d87d6541cc7b98970e4a404a3dfc0f92a9e0dcc786819b0f7d3c3607c87bf2b7252a4a5d90271e1a1bd637a91969e1b1efc07c94a92a9e52ec81395052cb656e41b8951f312e3e947f18ec10d72577c2bc851d0b4e120c06d9247039e1f74a088f452b4e3abc12387011e1a0f3420b97911f8d491e778900922f6460c9239078abbf1ae423f91cc9e1b3abc1e68f0ca65b055c0a88fe8a10f0f641e99278a04f409c1f981d92831409e07c8a250f7e529c337954f0e7e0de43b986fd03b2063c2a18f6c8f7f03e4aa783730f7d23060ab815d204d1efe3df88c101f2529c33786fd0a961da4aa78b8d06d254a40d58599170d2e3635c847f1ed91efe07c94a70cde230437e872531ee152c3b4954f06f61efa48bcf092482410c951928d24fe0564b9847bf81f252a4ac88a252a0a596c8438f1d1dea15e42cd80991eae1efc95248c181f2553c1b988c103562e342cc80f92a0a147c28e94a70cd61984aa794a90e7e1df435c836906e258b43b9932d2bbe245a5c6c0f92a9e0dc446080f925fa52a439f877307e6148c0b4891781ae4c7a460c0f92a9e07645c647bf9e3a) (ReplayFast.packedGroup 6 0x44320f0d4ab0431004e35c801902120784d5c83f32a2e5fecc55808d02de05d40b485bf0c8e06ac3a6951f071e004c24c992509fa52ac33d866f2eee0aac8e641e1821200640f084d909b6137426983f30d72545cbfd98ab011a01e40b781750b7e191c0d58385071e004c3bf81830a8252ac1ee93310ba2174c8e683953122293a1eec6b907e65fec046864723d6551cb7486b307b9004e7b28df5040a434c9138f17209649248ee827700250e3eaac8a8f2ac10e36a7e933085bf11dc6d742a9a0663fd40dd8fe8843367d48cf41f5a3be0b8c826410983c204240cf819721d507b60cb8b868213078486081e12032078400c951709a613640f6817306fe06740c6852b251615241f5810883db078400c9517170e52aca0041e18032077e35c9ab8822f3f5c4e640bb89324b9a00cc5190e86146c05e801901761da43b7838503be016426e819f033a06340ea933b012608dc12c81171bea3a64cf382ed0c19045e9b3876f151e586408b82a905da18344ad922883bf006405d876f070a1da405e851b0a32067c0ce818d03aa403c0ef926921a606ec89041df8a321d0c28d81170ede1da46fa877f09326444c5e85452f66268c41084d90cce19bc1c6945526723edc84d8ffe822f1da454784452ab21e4c4d180930c720e3c8099864817702f408b90c10175045e00c851b0e86067409a8385022e1db4c5e81de817702f400c87430a322e8c05d833b06fe1db41a090b103be1dfc24c9911317a404c4d194fd2fe62d240cb818303da13647ab90d920ee3c240da87cd24b1077e3b6837f017a1d0c28c8f6d21d6065c35d40bb817a146c3a18519070a1dcc0cf818d03aa1bf439280bb3222151497397b309b263dc084d45520f502ee77a8ba31eae3db44d3963708161114049896530ca08dc01b820b1e3a00fc86c9647354a3c1c02880e903ea49d200cc0bd0e8614643a9837106ea08643b48fe70efe1264c9498bd2c721cec8458197030647ac21e90a923d60dd405e8eeb02f20b4c3b4837106a2146c3a185190ea602eca5d827f06ce192c16f901303be625c78480190212434c90087f5249100668a99aab17560062084d8971e121d0c28c8753021213641e1901103c22dec584857f126629d2084cf09021215fc1a48ba88213432c8218109122d02ee8f589a30ea60414d2c95a72dd2255c04988212136096497283671e1202ea21eceeb1fc61dfc30083510d7210045478445087a5584be885ff1e9e6194aa58ebf345a48cc11b94ab05da0d9cd2c95a72dd24d14232845d079e2a7c46a8bcea1174b9cc54931e9fcf08643b48375017a1d0c28c8fe7032e1aec6fa8e992c7257bccfe89c09fcf14643a180bd06ea08643b48fe7211613747509638a1170dd4a504fe7834a1cec35d91ec84330dd41b880bd0e8614643a987730dfe1c948758193032e422c8609929174600fc77590b11fce43ac85883512802436466e94bb00a2478c18e99b520322f6c26c8f070e02676410c959aa117422c7b650eb970e430626e9018a117065cb1a98b0a07b571c06981ab005a615a813d06d063522c63a4877d11613f9688b81b124b93f5eb1594a49f4f462c6fa402381d2008a023c0bf008d0f861e783e092fb055c4be4f9581ce563232cc54f0cb13d9e1aa997c92271a144894f3d8e7261020a7c2392b9904ee0a7813a9d5f091c8d84e8f82ae3f922eac2590ba938561f492769a070ffcc9f40678a2a019a4b1d37f12c513c601984f0801b01040064131807e04c25b2c6a92aa922ee35088ba927b039449e43e181d20f82509c77f1f4d1f3e3a6908a83db12643bf85431f1a60a43378cef03da430468146bbaab25aec39d9887035502f628c86b9017a11fcb0491448c1b4924825912124fa47722f1cfd7233606bc89044779c8e06c46b640bd8e8614643a986b9098a11fc86f9609090e580c89f84770efe1264c12921d08024b9c26c84dd032606140c180bd0e4a1da43b6820d070a3afc7f18f4522da569cd2c824722061aec2f182ed06664d1441283d30f9e430c09d903c8bc70d441b794ff04333b9c10c998718c62d1c9998c5884334d14309860d16c902f626e84d9266253f405e83711ac902f63a18753070a02f43b94019857a0064cbf880a817b47ac7f1807722da102c35c95a734b2091c4ab80bb05da42d4199993f104a209cd1687f32822178c10c82b7050602f475d40bb86de0b7c13f81df0175255e4ab914281771fd47688fe91e9a420c04b82e30175255e84681b31f251be67ca89571e7a06d47b3434986ba0d2223bc6b908fe44fc28c960921be1d0c28d84770efa4c4c37c939d0f2a261c1b48e15224e1cec50989c09c2b679c9ab8725006a6192509c1ab12b65c647ce449b893606aa37cc4dd13821374989895b2b4d126e99895ef29f511de35c847f21be1464b04913f0ae611dc37c866d0cf21c2c8ba8a131c2a256c155849b06e20ab224dc7430a320e143b983671d1e06ac9a384fd21d6126a747d6352e324932509c5731d1d256eb1b82b7209d11de2b986b921be44fc23b84d586e2273223bc5730d72437c89f847703264d1c41d44778d7244fc86f85192c120e143a181ab02f2256c3b496392bde284c0c380af13821ae489f83852c720d442b990df2c6e4dc4342836726f258c426a86010d7211fc205845308ee10ac33e86952b9d))) (q (ReplayFast.packedGroup 6 0x2f74133834b0d4a20d49e78805121a4e3462d85fd29fe083c4048af88cef004c2e7cc45167e30145548c3108ef099c16b9318871b146c3a185190ed20e3423b82592fa2595ca7e82050d221894c5e802900663aa404998570cee19bc212980f0202173c0d54477a27e11da32cc35b15f111de1c6876f0ed21464009838506a211dc2f08625316e316c32c877f093212f40c2848702f201dc85a8b6f18ce4e3448292d72a5519662168c67188a0d4432c96370ae66aba32cd38d1e2e4774913890504ee4e045428a7d31f62a522f0c601019d11de3b48b9706a2180400980ce871b1dbc3b486010816146c3a18519002610bc21184290336069c0d481a30abe3b041c28351019e285c31298b70bc25a9c03694fd2e6a51bc017916d07863be423b86b7071a19f46c28cf7198e365c6c88d8b1afe40940ac83cd264111deb9a8769055619b4996857310750e3662d86b70cfa319c38588c111aa57fc6ba8cb71cb60f341c6893c819f314459f9af3155100667018a1c8027004c06786b906fa2d042db85b900310ffe12a94fc873f5154148429985321102154c05721ed0a661ff98b0819f11dc009837307020df406786b9073e4e64af9970f16b64ed4a5693a328aa00c40168299312e615c32c8ec10efe1264325867d09ba136c26c8693062e4de47929547055119662b1903c8c971264c9242a9a9d60aa435d8eda88ef004c1b9839f0cb20df49cc8381019e1ae45ad864b07e60fac23b93b52b8e40f4017802d2a2a069c9eb8573032a4d5c17691230e1a458c8058ee324fa44da386c1b124d91aee771913c8cb31d241ce464b873e004c02b8381019e52b49d195c71d3a05a4a8a85730329172e95892a50afe467a23bc197033611121cfc39f09ba11da26bc7490f2911de009843587025bb21cfc01306e60e044e640cf8d722ffc009c013019e068c1cf819b1ae636b40d68d42873f033c21a9abb0026068c35c80b5008660442629adf034e11fc2058e1b1d4a36b46868e6f01d6306c8438157073d10f6381870f0e221becc75843d0ac510d6009819b086910f638186730e1e198c27e8c97349910d635c8013019e16e4aed83f3358a4d9c2db866b2ea658040d381a91c7a37ec6ec8d731a1a6b2c47740cf8026068c0674427a8860a041428f9287bb0f7421381bb037a3d32213cf61037e41921eecfb9216606e488740cf8026066c00981a907ba033c1f997fb02d2545c26b8427075200c4069931e884f0f741f98013019e2cf435c84d7315610f4bfd8175070a05a4a8b840b08ee4c7c21393ff053e035c152843489af10f41ee80cf2ff605d41c286b902d262aca8b801309ae158c24c931f28aa035cc9282a1054a1364aa344d78d2210fca2a931e887b033c0ef438f870e0f341dd438d848e4582067c01303360f743b4838d0026137426b80cf0a36158c02c87430efe62f41c799e6877305fc32c438d819e1ae423f875307ba1dbc00981a7019e065426c8fed204651a41dc81a90ed2146c3a183f30ac662f42b585cb07ba065426c8f4f0ed21d0c00985630efe3fb43b781a71fc606a49d6909b16120e3401f83671e1a2a647b790f105c644021dcc0cf07ba004c0d381a904b23afc31c965504a608dc775876f1fc6146c1f99469032a13647a783b91531045e42383ba819f033c1ee87690a36192c0368117019e192c009819b0a3601b435c91e50879192e06786438d72580a306c0d90209172eb56830b06dd033e1ee87690ede033c26e8ea10a361d0c30640cf80260f742e5855f0336033c35c931f07e6065426c84d30c861da42b986b12639172e1ee85cb09ba1d0c3b4876f0a363a84306cfd70709172e009819b263e0f741298259002606a4775819b034e033c3b7851b28d2065426c85cb2016458c876913735563fc22e5c54d04b217a4129823701120fcc1dc98472ee50ee67a78fed1fc63dbc8d091132222117c1dc45319b4a35b40d78ce6880705fc298438da9fa62f2067c3dd0c721da428d80cf00da045c1ee851b0ed218e400980cf0d2210a42f0806d19e20e3410c40cf8026157c0cd81a9034e1a441ee86250c721da43b7851b0e860fcc35c840300b2135c26e84e10126340c08284311d42135c28d87431fae679c9968cef019e02ac35b896288631374218440388161dbc23b8403263d11de7f18915231e454c80591631de643b483e9275048e01443dc94c90f8e45fcb9785ca88071a4423b843f08060364a75819506d615ca23bc42729d6065414f85730efa1e3c21a446586de0e12218c8b10f29045e26e84e31d42045a1eec3dd03be10c222ec19b324510c6009819b034643aa1eec01303460f7426e8431233d0e7e02a87a900e620fc426839e840f091412591e3040e46b21dcc055077110c635c845d08fe1ae428c801308ba10c41ee84e109ba069c262840b08524a5c23b92b52452421c232447782ae23046878d2e88cb092407580551d821e7c3d48847107e4a241cfc387073e0eea22ec013033643aa1eec01303361ae41ee90b1087b437caf243dd8d7243ac1ee81ad0366437c7b043dd8d7241940d790df1e990e3ec999020817b1c349fb40138d72004c05e9abb2d7202d41cb96a502133e9c74b40bd802602f42db85b90d72006685198f88027006408483f31936004c0cb838f02120064bfd816903290e3e009819709ba) (q (ReplayFast.packedGroup 6 0x23561ae964b25b25612418c0f7106122c686898db223d21ce94b92b50bca480a437cf652c6a046cb174851a0aa3d4c0d990dc90432084831483f907e06d40d98fb2907f42b40db8f48904320840da81ad2211208682f81b121591fd61e783d524e51f363e6914d01ce3bba3e6c0eb01ca3bea3d3d6232369086e15386af044e086ca6146b787de5f12351c3f307de1b72349c21b055519de1f590c88bc302d41ec83cd1cd5173e16b941b325a2cfa21ec2e716c1107e38e871b16310e364ea8a0d07362682067cc3907362e92041c0cf0e86020c37d843d0ee618f4d63866b0cea198c28d8519071a178416586db00da0aac3a180830df61dcc28c96c70ce61c4432584dd063a0dbc1c29387033e068cb89438d819e1d0c04186fb087a1dcc31e85b70a3614641c692e9300a64b4a4b835106e60dd426e86630cd61b6c03696c70b6e16e420f84912c1e2aaa21ec76f27f10e362b98083019e173c38787430b6e1c2437d93590879033e06780830ce6192c2b5838d1346462a1c6c083019e19cc325856b12aa157c1c640cf8106033c306c37d1681033e009860d292e033a306c0830e1e1d0c2db87090df64d642b9843d8a32020cb6380b50e1e1d0cd478e131ba6090421e8e8d1bea102cb4c9a6b034a065c0cf8e1f1a12368cd6f84b5248d10f604185192d8e004c0d381a3033606a421e9adf016a010c7098dd31a12399c6d18cad0482055c02a83cd349d17862b5980489a74f3cbda426b830e20ea041c4d30e8609aca148373010509ae13584d389a6020c2e7c5190a360b2e1c083731c56016402b8d64858b0b14165809289a7020c28d851907020dcc26982c31d3a4ecc02c8d6489a7020c1c0837309a613749d18d6489a7004c041837318ce196493644c185ae100a25cd089228d126e5bc839b1799124634784790182589c36d40bd85ae540a041c74301064c4c05e826b0d5a4e84a14992d2eb6642c26c83511972107a218c39b1855107e20f8adb178a2fac5aa86a31801107ea248df52836100c54b8b9f15ca2f2c61582650d161aa41cd841f185109ae9898013019f033c0f7d92903362c92067c0cf180902f6041851b002602f460289ef0d5a1a3cc2886db08f242fa05ec0832626004c05e9913019e1ab4c2840cf95f231145ee8c3104d20d642a7817f147d02f6989877d0a361d0c28c86010ed21dbc39d8431019e1ab49d09429325a1a3c135990b09a64cc41ba847926f202f40f784230935033e9898af9167e0d648ea80cf106a404450b93cb18b64144a038b6e82532aa41ae964b279e24349cb8bdc8107146c3a18519010604a436e9a0d0c021da43b7826b0b9e0e141a8849109722e9c5938a9d0d1629b225cc6dd0ede0e141a885190a361da413586270c0268343a1944909722fec58c8a8914e624ca25cc743098229e425c8a7e8983099c2f0868b09822c4cd798bd68bc32ec458686891265124660484911891173e4d185c6897366945504491978259dc62c426bb41a1b7434786db274a19bcd26870b075a075406080310c1904a61358129071b004c59f8aa9177a0d744048bdc84d7020c0098a430252146c3a18519071a25340498a170b9e6614b1e835d09b205e4135438d82521d0c00980c10b9e66142af95152ad60d7426c81790d2209ae2f086928253004c6334083871a4b6c35b838d08fe121422987430a3213fc04480db020203f433b820d31ee2d8c3d38a79124a2a2453f8a9d33a229a4550839b0d4a0fdccd297a935ca682c428884f10a609ac136884510de215c452955d010612e42258585048a055c094849107a64d323d3c7cd0f4e2f445938ba717e630ec35283f70d160e6c13385af31424b423d3c7430fea2fec5c88b19178a16bc53981f705ae1a941fb82670f4e130497a83512d291fd6c7b8b6304ce1fd45868b1316621a94d0547f5b1ee1fd45d88bd710120d441ab838506762da2404c6a50d16099cb2584c1279e1ba4a3b47f583ee3df43a989b535021fd41a88357070a0cec5a547f58d121d0c499938d0ed22edccdb8cb909b2192a3e6d8f70ac637d43e68df517f62c640fb857323b11f3627f87cd161a2c84a3e8b308f9b099c16b87cd26ea30aa3e6c2d704ce287c9ba8b9e8d6f0e3423f84850e8614642408b4718922ac46048bc1011219dc5f291f718b119de0258725119653f4a84438d8a361d0c28c838d0d1e121423c91ab0cee12642af8401097a05e40cb818308860e5c38592cd0f9a0eb4015894d0ee645f435b871706a251243fa8a5f154a29a49798cb10e6665ba3fac267069620d49e79425121a4e3459c92d118991f360258f252ffe5d2a385c6312fa642fa35bcb471562295c16b8267129a024c1a68a17106a3164a1292d08cef1a3c33b91ab0d6e4b343858bd1164e30a45f98a9d18822bb41fd82d70e46123c133873306b64c0451b470b8e160c8c19d894d133228ec61f89508e171d4c3b987170e4a0d743858c2b164230bc5048a050d762a5a385c70b13d227b45fd8c0116321aec544470b8f1221cc9c1854f091e63ecc648bd714fe2c4c5ec89c90d776a049c646b78c6242fc4d389cb1456249c4f78a0b29021a941fd8b668cef1a3c8d58c35181231246318ab114ae2f94350894d01260fecc7d8a1727061ecc62c438d871a1d0c00986770932661425e84d902f2319c349caa906ba) (ReplayFast.packedGroup 6 0x19ac33191070dad349e03e807b34cd345e6938d8902a6345a693c15102ba349a883cdc50db5251e4a3987aa1f31ab485150558802415287bd645214543b60a1931e815b1ab4347950f015943ae92f858124c943963649a1a9b4b51941788da49efb1ab47be50758d1a1a3cafa96c10db941ae2779696a0430f6c810485182ba21427b0c77f265136be6d791609e7f0a0c8f74cef99de06dc0d88f60815b02b433e485182a6058483a432190a20c847b481b920d50c860d781ad1e7d0c6e190831aa1bf06fc76350d78eb24aca868c6dd04be64b435688a7215e428a6c8cd91223943268f994f3216543064d98f4308223d62857c08f01220d12854c16520f1428e36e96150db539861e683d71cc1427e171800c9a5f34bc93249178826245a84ec68f2ad5426e36e86ab0c892ffec868eae9533306c5ff8a9922b5422e0098000a11315bcbe18572a10f0dbc117907b8ea20c7283cc145029200cc08e966e8c5b459c31650718486092c8f04da585ee47ba595d8f935922caa689d23d1b4a3bca213cd131b050a2e353828a850f109c90991e9050e3e826c5cd8b1e2941963a197bb09f1418e28a9440a0bf020ca204f03a37a483c13b8f02917b19a445e4f019e02483413b91baa0ab258c60799b6a0a70f441eb9278a00f17c4d6d498b931641c484f4bb5a00e05745da5007a2ba056480350498afa677a3bddaad0ef62a82747c241048e08ec8d14dd39d1e374a81fc3df07b245da4fdd04913f64aa281ec0b51a0e35a4b728e7ea0570f341e892809fef62dc01c8feb84065e3a7f0c03f00823fda6e9cfeb1ba605547f04d979b2e17c4497502784ee07ea4bec97d28c6409a60dc15f1835409e8ad900582b20574802502187a20f5c938462d87b611a49fe90208a33146c28c80928bbf18b42ef502584b20812811cadb05122b0230bc617180940861ed850ea02f595c12c869120a5403e0ba8522a01707dc344827c9fff69bc5a84ff9a5da4e4c4704ff18e461234c51491f8e72247a7f4d3690c9e46627f3c26731753d067a09af29faf0d6c26999e09f9f51ac41a4b4988aa67323afc71d0ebd2a2e5a48a8a91ff1a3447f4fc58e4a18dca694f078c163c1a7dbc03707893ed639e8c8e9f6309941fd8fb10dd61bbc96599be9f630feca3f937b11261ba49c44f7d8d1a1b6a7a0c3511e813dce6119a5717d13dc6851987292ab502c4aa4f6fa83a51146314f6d82ce58b27afc7391e9312347a44f5b960e0b9c5a14f53980e0b9c5aa4f4985ae1c8cad84f4785ce29ba786da4117c1254e0498e2b12a52f9e392877083f30b5c0fc4b5396a62f9a783d8cd309a244a75cc35b1d711c1e3838774969f241c48295532a050c86c2983208c231844ab948bb876e22ea109c601042512fe25f97f495a32b444728b4e9df71abc164975a9dc71234afb4edf8e821c94b294edb8e7a0b644734ecfb2f62a8275cd58f25b24bca757c4012e213aa633d81f09ccf199c33786d49cb71c1c3b94d6b8dfa1c143b942079d5e081c8db82412411331e9b69212979f2f3c663916e9a7335ac0d68d389c274dfc8134dd39d1e3fac8024daf847a091c8f44da5a47a03747bc4d9787ce5cac9b342078492081a61cc0b5072e52ba5c2d15d200e0b8c8994507970a141cd144b8f824643e25c2d9db180d2a165c2855517d214145424b85971e2e125ccc08f187102be0578ede96172c2cb644b85970a141c5cc4cb1996243948b581bb20e936469de90ec9b173bcc2c08f0e9b0b473c8cf4d758c6a18cc0494cad995a35d48b5470d8e1a467a6bfc3e92a0d35d665690e5037a3dc26b6d4590da21b2cbe04d4380aa013c7e24bcf998e2f3a697d25f0af649a2687c7450eea1bfc18e43ed87da4d9a147c1eb051e09ca5a0cb4124c12d9e5b39a5c9a135dfc0189770863f00940148273063d33c667881b11f6933c688581b71ebd331e6638cf099ef0b24bec4cf1ac3e41823b2c76b0eca1c525c7c5050a022e3a677d0ed1ef206f48b84ce79632140458e4cc7836206b48574cb7ad3e11fa658d5351ff132b66569107035e3ec2656c1b1036e3d6a651d26d036a435a54dcef11d9e3ae253dc295062d20fe41f8f7331fd29d653a8a7b1535326e3bc87750e4a5952480c6010646240263cd02b249d30fe25a90469873021c2434c1b82aa05848354bff82ba054484e4bcfa1d206ec83c4bcd86b64f625d4c57d255d2e9663c9a26972f16bc38f9a2492471d144914b7d84560c5a5bdc09d0136234a5bcd29b24f62df4259903e96cf06d40db8f4696930adc56e4b419f9e06dc8c84b09acce302254fc0fd01452a660a99074952b0a245b64a85977e15546034a7daeea31a2539c339066e024a480c71d120129b65df82e716951a4e137869292031cac480875c93ab3a5c744857d1b5915fe2bf89d493a7155428389d2924368b4490497192e26a9a4b2c9652561298e1379326946f1bf4382877093ab27548cb4a1f88f211cc0494a05811e5a024ead2a10b024aa24e4c5750a89269e932857d22e125c6d4f91950af6463a2bfc57f12e2464a2bfc57d0afe4a724d0c0fd1389223e1fd888f337d25968cf857d25591c2e31d870a92c7199c33786da92af2ef42aa8c0492ab5054580443d887a3122499cf330506405a492c6ab1229245e171827714c52456351956c91df02d420b84111945)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x33c9fc8772819f004400e806b065a06ac28f87030df6147415485790b7216ec0419a05009e5bcc05a80430ede324c2d383e11d6a5cf421f95c518ae37bc72e407f8c1a0072035c51d0a3e1c0c37d807f004a61fa00ec01d019e0044041806b07de05bc291410d834a5a62067c011065a01ac1f7801d01065a4c2918169019e02d41cb9699032e69ac70f40cf8022020c00e832d2d263e9c1968e9680d7198c335806b0db20cb405a83972d4a0074d5d8e9712ae033c5f8406b803a0044041866b0cc60fcc36d95db0a45007638186fb003a01ac3b981a52dbe1dc2035c011003a064c2bc85b90b76020cd0280b500861dbcb668d89034a1c449a38d172db66b345b9806b1b0636546a48c8735d635f41e691c280d75b6c05a80430e020f3469681ad1abd0076008851d0a3e15e419685b90b76020cd0280b5072e1c0c2db86fb00d604343b996df0bc2222c00e8df91d2e343425a899f016a010c61081570e010436335801100d6164ca53832d0a3a15e404186750ede5b3408682ab0c7a23f4b7d945308c90aaeb668d890af216e42dd9a05016a0e5c33586730cea16dc33185bd2d726b14d608deb090611c4d3580392b8e041c155833519ea5aac21384b515690cd6610843f016a010c38081cf079a1f7468087c5096a6052035c32d0022020c381866b0df601ac3b996df066a6084acf838d1bda06aa1c6c1970ee10cd619680110cd6198c36d80b5072e5a940359abb066a462c2d380830aed0cd605a85b713c226b41cd8a2080d70cb42d3806b016a19ac33186db002215e42dc85bb010668143a980430ede5b34b5c9ac5358236248c58deb0aee60841b4836b2a52035c7f183351cba5aaa086c5ad1b4238cc6838dd1176a308408681ce865b069c19640838a2a020a196c011065a1664041838d0e0619ac37d87730e12529c0cd89350d6e64b4a948aaa8d6f1664d1086b68e1300441968599010606a40cd83ef0b32148c3848169128a34e46d149458b32568435b49358b3216dc2dc90313579033e05a85b7019d0cb619687030df60e343b9443f82ae057467d432d802210fc0cd832c887f19ac2db86630b725bcc12c86db35790cb61c68011087e16e42dd832d0106681402789348e131c0c38485232d2605a46604935816a36b473c8dd91a1a35cc71e8243126a5cba21fc38d00220fcc33586630db63624aed843f0106148a21fc38d197a00442dc85bb0a2a68146f581a9087d0e360cd838c8ee302d41cb85b722110e36008838d0b320fbc041900e871b00443b796df0b7216ec1968083340a222c0d4838d2266112421fc0b5008636b473c8d0d1ae632d40ab94c8871b00443b7866b0cc61b5405a85b70b726aec6ec8ea50b82312cd248e02865b00442c68e9e809f013c1968dea826308f411d8e008093367467a8d491aa6257c09840118df61c0c3ba801102da627421f89cf00224d1cc3680b5072e19cc331838d08864eec0b680490e061bec3b889451bea03dc4d9443f8022064c0088049016a0e5c3398663071a10fc4e793bb268e37d46d08d69035a34d24e7c1a700210e360d2801081df3a4c2be8e848023273c07780110092275438186fb0ee2324c33180b5072e19cc2db819708860e348c58df51cfe341c25996cd35d22a0a077c0ef13aa273eb6f9a490022449c38185b70b721bec0d4837106fa1dc4a0194c70d7237ec0298e1b1b661c4405a80431ca2331463094b6933f28f462e8bf48e2330846c180e7190d03be024866b34920cec1b896e730422afc67e4011809202d41cb8e7101de5a94b5e8711032e00444778b89133712b425a8d048e2303bc9dd80b5072e5a9402487531bea40f2077c19b06fa03ba092c4ed029103be0359aed1ce21d4c38186fb0ee25b1412f95db358a692456296df1116266c67c406b984236640778d8280936b8c035804902da6272024d1271c8a15e405a83970e0616dc2dc86fb0ee2500c649825f298e11f464b80491116331400b96cd349233e46d98d79140636ea037c0b50b6e267c4e7839b13e501ae38186fb0eea3914035816d0e0616dc2dc86fb0ee2500c12f94c708fa3e1c0248057155501ae38186fb0eea391438185b70b721bec03581ab0b1e1dc4a01825f298e11f464b97b900925874037406b9c8a03f438787030e221bec3b8940304be0124092806b1555331673080b487c302d41cb8d99190e04646ca83e1198935e66bc82391af937be6ec82391bf536ee3a980b50086073c38087df110a38d46e782391bdd33e68938753016a010c9d78701110e36746a98e34933702d46d98e0b133633e26c4d11135ce09046dd4cd99b125afc6ce404f80aa013c66c4e71816a0f541eb8e70a2671c0c384805b065a6c0c6605127adee5b82008c753016a39fc7398d07002232aa722c5ab034e16ac2bc81a9016a3a241eb8753016a3a2473c8d0d002232d26a9c0b5072e354a6accbeb178a300445f8be899fb1d4c05a8e4519fa5b946ac43359a2e5b6c00b80b500860cd43d583cd19b234b40d98d94866b20b419a8e3ca2270964d5e4d8982c2057c6c45111b5ce3802037c6fb0e061dd44a6806f139d3396d7a8ce49bdb571c5554dcb9bda08e46e54db3848208ec6d94bed988e21f45f6510d8bca27da76ed3a312d1283e01e8edc801b09dc0064a0d988e28343028a0ea2132e4cd658aa0a20f) (ReplayFast.packedGroup 6 0x101c7c185f883cf2d44589832917c1045e395875c821b043467890e9037a3dd2086ccf122dd0426634987d181103e637f8706803b0f5400e40ef86a233ba074d06320bd033e3538fd6816b076c228401782a6005a03fc161200901be8a094c280d700fca64404d83ce4cd2011c72127d9006621b87e4802f08f41984015848649f2008c0110032109c011918b002e005405a83971bea067cb4c401d882603a4bb1941308dd005e0ec8015802202d41cb85b70b7216f400e807b00b60174693801518ba36a450e82091b1d005600e801100f201ec03e80150b6e16e42de804d141a005c2be82050a560044693805d00b602d42db85b91b9e56942e08a1c802f007400a8011019e005c2628528809b004400e8d2700b2015c69f81b319d5005e0088d2700ba178402c801700b6013401180b5008634d46f98e651d26054411f83870bca012608b879e803b00540118011016a0e5c024801d2d4a0fbc59e8023003a02d41cb9a6b00925a941f79699002a00442958169032e387a024c023002a00442dc85b7009227545f640498092008c00a80b51d2636a474280ef095a2fca024c023002a004405a83970b6e16e42dd863f003a102cb52847319263714d7883c313aa33640248c4710fa2fbc5e18e6f070e27fc1db8c2113b2367200ec0230212005600887030e1e005400e806b0b266a3cb43406b8022349c02e80590af202d42db97d700d611d403f806f166e03e41cd8a2a81f3009c01280110b6e277c4f3860513b501ae06780111a4e017402d8059016a1c0c33583e1075e01ac0869b15095a5694519406b8bc2005c05a80431d0a34fc0358e6a819f5f5c0088d2700ba016c02c80230b723a4c6f98e6528ae443200ec011002a349c33586630daa007203fc05d00b2004469397d700de2cdc02d85b9135e26a403f85032b49007600a8023016a0e5cb52805900ae109c00e80cf08222a8c6cc401d80ae017401180b5072e5a940088d271cee33ac2089b0d1339005600e80150b263a7a067c0110b7216dc07c8bad15f62eca00ec0cf0cd6198c36a8011003a63e2067c01500226bbc154407f802216dc2dc8b8a809f1044237401d802216dc2dc8f70802b008c2d285ab065a15a400a9755003a064c555401d8e064c2ca4a4015865a109c01185ab019e01fc89387030cd61e4c2d28569192e33142bc80110cc616e42de83350dae013c00e96f30526112400a959f2daa301a00ac0b50086005c55593af002a065c3e48c7b2bda31fa196c0230b56462c2d28c970e061c3c1968577268e13e2196c0230b56462c06785a5192e15e4381870f0aee131427c842700fe449c35c8cc50cd6198c19a86d7009e5bcc05a80431b5a3a24752832d18424124d8196f0866b449c662801135e25b346f58334819f02d421380cf00220e32213c0231d2d0066693805d00b616dca18801887c35f5c0088d2700ba01642db85b913f228845178afb166d008e0d1802303360dcc6d68d7303623932196d6d519b202d402183971b5a38f47528b93184241c4310413182060fbc7984049826237741238de08047069c1968023009206a400887712a626c4a196c023002201241f9953134cd0126335866300921b5c1f04049802219ac2db86630b7218fc36d8c970352068c38880110b7216dc31f91270cd6198c36d8b4504b208dcd7886b9016a010c6628deb1c366b2ca164023834e008c02485990b3a15e42db85bd065a325c662804f059a6b1c1049127066901260d380230b32167400880b5008619ac3319127065a11ec36b910734ce6bc464b823704b233146f581a90e221eb43ef80230b32325c662859d0af2449c0cd81cf00910cb62cc83e0804706a461c866b0046004405a85b70cc616e42139aef0daa3a9473c8cb513ea104c1964427835219ac01186632c2600442dc85b70c7e16f41058770804707640d3802287c3004405a83972d960e3608698f88553004433585b70cc616e436d863e804706a42bc80110cd6198c1c696f306fa0f848938e71002202d42db85b9154e18fc1f386b9358e013c1548d99190e354c6bc8022855302d41cb8c2105522abc7cb8e2487c31b54595438d835216dc2de820b002219ac2db86630b721b6c31f877080935aac024410d802216dc2dc8bbb02190cd605a80431b5a37bc6108700865b03e45d642a9855235e40e787e1109211bc6e542a9816a010c039870110d611bc6cc410d802216dc2dc8bf6803b1c0c33580fb0f250046086801d0022020c154859f2d250aa608680830552007402e805700fa004405a83972d4a067ca0c85951d1a23bc672899c85572c64586839b1661033e2568e8880d712b44b6401d802204340b98083003a167c1f78522803b1c0c37d801d00d61dca00ec10d0106004405a83970b7218043b789dd003a0aa4b52819d033e462c06788ef16ee12d468642a983460042086c06b35c5033e05a83972d4a383c7198dd11ce632ac48b8d0680ff266c05a406b86fe004200cc0b5072e16dc2dc8b9300310076381866b0b6e198c2dc86fb0db6444c3b94011816a0e5c196807f021a007438186fb27e60044041806b00fe05bc1f9852280d7004403f816f0e061bec00e851d055201ac0c986750ce602cc4788aaa80ff007419680110e061bec03f96c319264fca03fc32d0022020c03f9693021101fe38186fb00fe)) (q (ReplayFast.packedGroup 6 0x1f92557c35b101103fe359822b0bf25ff45be825f07ce03fc0b88ac501e60a9a24bc3fb0d52032caba826906b205fc68d87d5106a20dc9ef80eb100a21743eb8497051a6604a9681c704760f3c0a889e295573e1c71586da8bcf179c46e4aa78b621ce4771948e917f182c45f4a8384d21ce41089a72865b1cb41964a63a32a44740d78fd2949321dc2684a3f85b22aca519ca331faa12c47e84a33b0f206bc88d84b1223d288679781af1fe5277e28985171c5526b65e794e9021922562c6833490db5e04c25470d8e1a448a32ec2c9274a0d9c1158ec28b9f1a8c87c45ada6ca247a294cc0b179230b445c8ae2887f025c00e43198dfe0c6221bc3b70cb910ce3528fb086ef1a84b2f42e196be0a24619412d866a129c2ae85610a9a0ddc09695050b1e59143a388a70d5a678c9858f730a52107c1708beb135a2e42170d5af0e8e2ff4281886d086504b6cf186b90aba15842a682e10b1e4e84a4f87291ee616b40968437092a26b438d90230b9e2922170d9e30aba15842a688950b5a0b845c889ad180d0b8644a85ad0a9a123c7b98529087e298ccb595af0a06556c4488e87076e0b8459c4377866a129cc0292d30b1e277c313837693bf60142c7855d0ac21534c0290ab25a6678c98983770c0235642d69449087e298c09694810d5225ac7678892912b69dc1b582c921a1129e2538b4714fa129c5ba85610aba0cd42a68c09186a123c5e0889529022f9244ac72311262244a12953918c61d04a288ab10872316220dd4b50cae1a7c6268a390835129e2ae85610a9a22545f58b9107f2129a44ac55d0ac222545af8b4b25fe225c9e78b0732c629ba44ac54d13be123c44a49df8aba2c84cd48a969167498c92984b3205d1dde1b880b489eb12143a199151442059c3bc88df301e26a21bbc3771d590ba61748f2488631804c5943358eee0cd4218855d0ac22e7c6188bcb08ae0fdc2859a4711663034617892d186510c62ae8561186228cc2ae8b5f0ac22e7c5f5854d051230cc9898bcb0b5a2b9434d80cb2a1a10c42f043358eee13d419a8c050a9a235c5ee8af902fe277a19ac4f5150615742b0854d11ae0cd4d3c8b811596277e1ac8269147d0cd627a88d7150622cc341850b348e2b5497f8893112e4f2c9e789df06692a0e541854d2a4e2f12541c897279e224c2b08b910d06235c5e28adb0d36277a27ac56109ea2ef46028b6f150628cc60f4a8382724bfc44888792752319439f8bdd27ca696c1a886e132ed13d62b08a3309ea15742b0854d15062a9c5a58289177d2a9e1fc8f7325fe224444b8879279e2a9c985874715564ea45a8908116d92aae5b88f6715592a9e97f8897279e224c341852920462a8e34e89de95072a0c586872308652a0e989848f14c64c24a918b5094c72b845609409157113d62b0854d09e928f60658fca89eb2e4427a8c07146626b65aa873117d2125409c948d1122207c43c952f05b20d54cf7875705f513d698984f5178a531456d8be9135a54b2519c5690e9254142d48ced1443508c1f1960b28f6645227ac73f0ad254142d484f519da050ca1180352c1522ce989833b141a691c1b49a0f070a200e392912529051dde2ae8803186230d43bb8c3306ba2c84cc48a968eef1574401856117d615345cf8c350eee215648292d71642658c54b477786ba30c434c9a75181a1d0ccd38b5f067628343ba86010e4a30ac1cd93db116621544f58bca897f0b5425f8776943b1cc4abd48038ac2153440185b98b7264845c845b987f205fc2dc44a796aa05fc2534a0d86761de2401c56118122f040bf8b4705ae200c5584a03978230243a2833b0ef21dd4300872513eb25ac62c49f38b5e1a1c97d49e78d0e1a2c55049e191221cfc37049df84d2559c378993c93bb646c46c49db8e7222ea4eac36523f5273e12393530665222ea4a82a51115271608d947929964fea4d7c18b043107860f08194935b524ccb5401180223d824d4c0112c2d268600890e4815b0044056499f8022405a4cec0111ed90c7e008831e9337004465b476580221d92189c011062525b60088d6c928b0044531493580224c9a48bc011134121be008886e92070044bac47bf80221efa478c0112c5923be0088aea9117004477f486b8022271239dc0110e750c26008830890630044418464980221922427c01121691f9600898bc8ee30044d0144f1802213c23aec0112f991c5600897e48e230044bdf429180220a42387c0112e891c2600895ee8e0f0044bc44703802258aa37dc011266d1b6600896388dab0044b1846b78022240a33ec0112681139600884e48ceb00449984673802219f2335c0110e29198e9c68bd88c7f1a64cb8930716e118869f29365291d0cd657e8af915ea60f419a4617876e6602306c68f2d150e1e1c383ba8bc30fdc4f58457109e215c22645c182960524016808701a516f643497988b77185c63245b9a5aa14ca2dbc2d9261d16b66068bcb185e2d7c45c8ae48a5310dc61944718d1a1b62232d3911ac9114660093db189904b65cd8b4b17022b2c5db8b0d05aa04b219ac72d0669112687090e308263b4a21fcbc716a2549456c443798462dc4a928afc884f3b1c839841320dd0f8682c84131d890ebe5bf9008873f4e8c1c6c01101ea0e7a19ac69732e50cc68669192865b16c430581f885530d6457f42938cde) (q (ReplayFast.packedGroup 6 0x5fb444182ed098a564a04ec1e5244204040b28059013a024c07688b5206103b6076921902ca01640f292210202024c87d81bd0f9620b4191819d203a042c91299c107ae11a41769593098a220ca309367060647a2076c16500b207949108101012643ec0de87cb105a067480e824d244a03b40a482ed08d30054bf691b304b248aa076d0fb049a03b2181c2ef03430dd490940ed898a48940b2805903ca48840808093046e06f43e487ef0646067480e810b007e48a456484ed243e01549d780ed244e12c4441946104b24d9c8d991e9002a0b8cb8a82ed0b7e176c0a140ed9c3a2ff40d080ed1f410c063a18775258a237a126c1e524425cec91441bd833a407408581e52442059404e812f0346489c79395a307d206f491241e5833a40740b2809d031a43ec085837f241605640cf81a31dfa489c20a92750f721f1c09795a31e4e48941f581bda8320646041852a823f05940a1802d2426075408f412784ae56f43928344823f06f40698fa081db037477e40a987e24d9a04ec1d922a6026e0e480ed1fda569c0c8909924525f84910811f015225ac02894e10e1638640938301244e56d438081e5039e093477e87dd0fc21054a0888492aca02e4234846f0d0a027404d98c70d3660ea180c0ed0392066c7f6424d848a08fc8d991e9060609320f2c0ed0392571cad34127839203b47f68191024e07240768fed2b4e5f84ada8afa832300fc01e901d03223bf2093c0ed213248a40e495a71fda02a44b5870b2fc2488408f805129c21c0466e8dae823f0f6c1e783d5244a487c90c84d929ed03b69148777244a03b487d8bf70eee48944fa84ed243e4d1c80e803f024e0f4402a870b023e1c02093c0e501be3bf4ae38fa0823f27d427384ef01da43ec08f8e1d024e482c6d7824b290e48acb9386fb0cd604fcba5412793ea13bc27384ed023e3874bcd94cb13ae0c0490991e9036e08e411f8fa1236648ac3b28649011652aa076c77713ea13b490f84ef098a047c0d781b11f42484cbcd81e501da4d1c80e40ed835e3e8491283d100aa38740938a03244e03b40e685810bde1eba076d22507a2280c913810b024e1c2c70e932501da17bece08bfd2441079690582371b5e092ca4381e51ffa0a84188922b0bde5aa2076c0ed007e6bfa5fec58f07d220c2501c57d2e3927d608f81c91c3a5d540a2808f13ea488450197e12b8e48b44184a038eee48944fa922115925d5408f814502ce40740a583931f42037c0d781b721f6484c1888daf14062fde2be8afb8336489a564c3d707a2486490f8a2b87165752501c03f0e161c024fac11f028a021c4fa9213036206dc87d94ab1f4127d63bb922507b6160408f814502ce5d540a5870b062247a46d7805301da435480e411f823643ec0d78fa10392044c80e811f023a041c01680350eee489402c8e1d01a60364045808701ee48842c083db13ea131424e84ef2e3a4c9491399c1025a0eb47928b2a93eb052446b85750aee23e62ae85aa8eef1c2c3bb88f92452484cb9e972509ba259c87d8035005a0c440d791e91b5e3e8402995c701a60364bab8efd01ee235c90f92210aea0f3c2c6893d082a489a4b5c0db01a523e63bb92132b3e22d626e92288eef06c487d973d24511c2e0ae815102ae482c84c901d0226598a27ad3eb18551166435868d2bf111462bd92ac88374edc82343838b02490a12dc58d025905c636985aa80cf14543a1806726d61bf4aa6877902e21ddc36e417182e21454033877904b61d0c9b586fd2a9a28341a1812d1f0e2fda0b8c51500ce1de41c1851500ce1de40b886dd356a11ec23e859715922bec8e28e4909e9019e313863b00ce106c3068b9f083618345c8845108b2106c45a860d17621c7c3138bb70e665124352848f29a22c3222cc41b0c1a2e02228c41b33c618345e0441b91f21c2c22c87530c4e001431d863d0c0222d4cf187430a2a183424286b92b96114443885ab129a1b3436380b52f7603e41a8886b12d641941e18037210e322c20d8c0926c63002228c63d08b218ecae588f90e160fe43138601116a678c28a860d0a9a129c501835d277e224ca1284512706242c4fa496ba68e21bc0d5441b92d63164626941d083527d64f7938d13e927be604938d180123e631d862700cf019c1c894208e17189c30088b533c630d45e58c2b185e2fac9ed873311564b04c8044598c0222d428a860d08b228ac4f78a0b12d626da306d4d511f22ff423a868f0a3e18342ad80c10e15183647c8bfd0c7a18340608e388c1b2ff428a860108ea18347034c4b80b24c7a61cc73f06e650a247ccbfd0c62158447c4c218ac239621ccc399285e12cc9474bfd97fa076c23a8e670ac21a3c21d807d00563084bf383ac984300a403d820497fb11d473385610d1e10ec2d58bfd00f600ac0149865040a012a5fed9ab08ea15842d5851f0a3a38aa5fbc779070616aa5fac6b50f252fc639e8f4897df15a459e4bed9f260bd47a64bc393e215225ddc5150ad216925d9d58118892eb6ab888769727525498f4b8b85f61d5c2664a1d827228725c4c02d02952dfe39e905c96ef1c0c9ab4b7382fe0fecb6c4b458a2a000259ec12d0b492cde10890f29657311c43ec87d17e52bfea1c89028b4704b42d14afb80b25132575c70302952b56226885d278d070e134835903864c34a4c4ab38e86) (ReplayFast.packedGroup 6 0x3a023f7c0171b6d1f4600b932e8f9f005c8bc47cb802e42fa3e1c017109d1b7e00b86de8f5f005c8554729802e41b2385c017208116de00b8a128adb005c7cf4487802e3e42241c0171f1910fe00b8f868863005c52743ab802e3c421c1c0171d590cc600b93b0863f005c74e42d1802e3962135c0171c91082600b8e3883ff005c7174093802e23f201cc017007101f600b809280f7005c4a6407990a2306c8ad4077870648fa02ed2630b02497202cd0cf20fa16048654057ab5245c201dc683086100ae19886f480531ab4339401792ea005a013c6991729009684691f9099247fa00bc01714ae076402e80250bb201ec03c807d00ee583c02b8c4a804b01749898059352601ec82881d9007601dc03e84830ac207fc3e89a9300f201dc0138025005200ac03d807d2c1e159c2d28b45145e27e44c789bd1172250a0ffc07d0076017403b84830ac201640ec8057107625a43c782090755017613586ad325a1c2ccf1803b3526114c168805d0ace68542ae81ff2cd24e5450d872908d21b5c1a883f502f2180418f89bb13ee24744c6893f019604e413385b6863f0c7cc9b8937117624c218fc97f1176261202eda93141628ec4e58a0100ba3cf2168c26b0d5a1c2c01d84750efa01dc0128029005601f43688373272a4afc139867284d7076403b8027004a015c02c807b04d60dcc168949f0ace061c4b4426b80fa00ec03b84830ac2076403c831f0b4a09ac59697f084d70764135431f80fa01dc0ec807900ae016403d85672c1e0c7c1b88968863f01ec2b3807900fa01dc0ec803b09061584b07877d070a1e3c1b5831f075761b40d542098efa00ec989831e802f295c02b8017007601dc03e84871396032c385895080bb0eac4a8403b8076268a02dd0db121100ee104805b3526017401d949f33ee26ec498897f0422480a01dc9bf0f966a4c02d8027004a015c4dd8017087e06e401d897f027226e4a4b908f166e24c201dc057002e6a4c4dd805b00b201ec03e88d720a20da449886471386182c01d443f80b242cc21f836912fd10fed4989bb00b60164859908d06d60844498405d84121f2c02e43ab947608444cc405d80ba015c00b87cf0f8610fc1d580cb06f20dac1b4856d0f5d1f4602e80590ad25f7a3e5da9300ba015c03d807d0f961f443a9864706b2250c49f860b002e4a64953844712611f463e59a9300b201ec1ac894906aa414449547cb86a26a4c02e807b00fa2fd43a4873f0c8e290c51d89cb140229343059472841308244e5443f80ae005c02e8059087d0826104805d00ae016400b83ab037e10fecfd90c28757497c22392588413272c4ba8a57352601ec03e87cb12ea295c35682090d1e4fc2104c97514ae1ab447f89b700f201dc03e807b1e6a00ac1d5802904121ae421f892706e66a9221fc057002e01742238455293610fc93c47cf80ae005c02e805b23f2111c8fe47cb86e643e23e1c05700ba539400b80592dd206cc22390c28f5f4904223923a84d7015c02c8027004a09aa3bbc6912ad51d96169907a8e1764b43569a9300ae01ec164836b29851bee3b29a608c931a6cceb45ef89321dfc3a18f248bb71cacb3989e48b2b42840d690fe81fb03f406145478d0a228a273c2d7147d138e39198e888d3159c2a385450cde1c14b2c44618d4e69d21ebc69b07ee115c22643bf8d4a032c56a43a1906a242496e4331866212b41c3d17b1f7606cc85b437b82ba03ac981430382fe672441c9342849b43ac8b841e586ea0f720ded1711742443a0d0c8393391056e5bb84e32a5104ee3a893c304564af4359964904e20efc3e7906d028255fa071c11b2a39005e00b80e31f51047e1bc83dc81c70dfc7bc80171f5201647a68371036a3ee200bc05b00b23d345f6801701c661b408f8f3281c700a403d81a101c5005e02c8f4d00ba3f1c03c807d098a13247e98fdb0276005a071c2051f11005e00b80591e9a01747e384c91fa6131402d8bed1f2608f40a9807900fa079441585270ea60cca00bc0591e9a01747e384c91fa61314b43815b002e0164191805b00561d4c3a2831d30da1bfc799877305c606f47c495f11f79005e0ad801701c5079602e8fc71f9a0f3c02d805917da24447a68fdb09923f4c7c9823d02a60e4c41493af1ef216544c4846112fd038e02d805917da256200bc0591e9a01747e384c91fa613147e6968700ba3f1c1e7805900b60c8c18b8f4d1f2608f40a983930ea6005c415890f01c64eba0decfcd00b2016c19183171e9a01747e38f93047a054c1c98043037a005c415978d01c720a4071837b1ef106f602c832300b60c740d0942b1f110686171986d1e65056e02e8fc700b23d342648fd300fa01e42628fdb0277164c291411f8fa204ea04ed51701064bf204dc09b22a6027484c811f21f606ec0d0411f8136454c08f97ad1f41047e04d9153013a42640df81a081db0f9c80385f11f6d02760c681e52442067480e809d02b60564912920b07de047a04ec19d203a43ec08581e52442059402c809d24160804915811f07de03b208fd0fb06f20794910810100b229cc08f40eda44a0f7c80e809107d20f8c90c99c1243e04bc3e187c9108e210c1d085bf349603b426288830c0a0e1a076d68d028902760ce901d21f6042c0f29221064606f43e5882d013a0f2c1f783f107d24894ce0922b28c2)))) (q (q (ReplayFast.packedGroup 6 0x57c0c9824907be01446b3824b0f3d01a605080731a164d1c034829109fe067401e8d8101ce3454028807880d30a440b08323007a03940d3806906f516f66178553180101a607280690f350dee4de8e908583057407285b50b5e09dc4ba81fb08161fac3ee880b039e0b042bc86b925c10a46148819306f6108669883bb835a358a1bdc19307d206442c9948885230c8c01e8193033a351c8a88da71b02345404c824b01ce01440a987b50f3e02e41e9840b2ed2364a122c19d1b5508fe02a83d106f501a60ae857d105e01a40e74217842e0bb40a140799b4e366c0b0898880e73a8c6858079033a05bc3f7825507de040c8aa837d196600f4039823f1b26361c6c68d7b1aee064c4a08d471a2a053e04c814e847f32cc03c837d047e388c1f7810302de45546f387ef04aa370c01e81931ab602640a793471a51053e02985b50b6616c40a78111318908fe0c98d7107de06442c981ad1a6e250473640739a1632cc03c819d02de1fbc1be80731b0e064c6aa81ad268e3492039c0731b5506460b781910ca901ce1e98055007a08dc2d985b10b5e03940ae8073109a231c1dd861d098a1d4cb30407986fa08fc1228079192a329464e898f193e0584417875907be5c244348ca9110e15f489d850e80f3067403c8291034e169472b8a2b1cd90a4674380790ef20a442108c470eb238ea210ce6d09da268ca7b8d8c85231de471d8759188e069c4b24079833a00f403c8e5f1c4e34ac6c983df18360144072889e80f300f41488d8d1a2a366c6c38079071601444178989118603741258cc31a8e5dc499f818b052a66d2148c999136e16f47298d3100a231d40728999007a06cc66f89ab085610840d68291031626322dec0e5007a26ec1c59709137a15f42de8d25137226fe63889ab085610840d68291031635522dec5bd098a5dc24ddce23137634a24dece311a6626ee0288988936f039401e89a3133226ec4db8c751a6225b40d98cde937731c4692896d137306cc66849b7931216f402884c529ee34a24d1ce870afa395cb848e94931b35546b1898987be227a122c23f1caa39a40ce82448f3734f40d681b31ade5f84674424b80a200f42da85b30f3509166d381931ade06b474d8a2b1a7908fe1be8103047e32bc72a8e831c6e00f41f4816104960914072819d1b4d092e121823d1baa5cd46fb424587a201542da85b10f5601244c287f7098a34f40b1969722aa0bb410b8df6847f0df408185b50b6616c41e9898907d2263411f8c95194a092c41788c3108e1fcc1dd8951098a31f40b1969722aa0bb410b8c8c847f26641e98055020600f40728e87113e268c11f82451bbe5cd46dc49a380aa0f4c44f85b5009226142628d2502c65a5c8aa82ed2e42377a4ccc15d02be38b244fc24b113e20ba4c7c19d190926364c6819d1b3526361e985b30b6206746c3882f1186211c1dd8951098a5d5468a498987a616cc2d88e231ca620bc46188470776254426297551a51261602884c9009125fe2be8bde92eb16d42d7827703f61fb43dc8f9483ff09540ff496b8ce221aa4acc3ef0b3e50624a9c24901d62cd2050c19f12a636340cb8d5b035e3354050977e92a757ec70a4851820621424a8c5b30b6213241dd479b813204443cd40498b6616c41e8804883d70e2c2f6961b2ef217c40f5980f0ce516f63ac83df0b7a20ba12ec25d066120be2d885af0eb2092c1ef861c8f5b0fbcaf547558ade152433798210ae91ba62a28df524cd0e364b6847f292a10bc1c6458b8d32162a371ce41259114d6282925a8877052498f43fd9da23aec0d98ef285e7082419a82d084fb0d641fd817f31b21bbc37186e90de2626a0c0c27d05e615840c084750d1e16fc29681d9301a16acc3383fd33560b944b1860104be10ec1c2839706a22ac43448b47105e2c021fec56108ea07642d5999f11fa15da179cc0918922d1c23b8ab085cb11d4306909b089d06065a38c6704fa16fc6048b3315620b5c20582673262099c0fb868105ae22ac3fc881324aa55ccd2182eb14aa184c30a812b030109f64a88bc08303099c16b81f70d12123c39087ad0f7206041fe827d0ff61fe440a8ca125f20b94b25875505e62eba1fec3fd0171060613382d703ee1a243908a2323ea060405c43fd81320ff429a495198122d1c558894d83ee682229ac48f04ce0b5c511834d106a20dca12938325a212d429a421d843a07c238cc71b0e3a1c6458a4949b2c60d74269464988be1ccc9d344718c6211c212dc59104b5156e3428648874f1584243855b2ad60e9c060807c81930324cf649438d06118c451493f8dee5e9a299d55f0a660fe45c8407780ee457a3dfc0f70f7d22ee7e69591118a52eca34488390864f8a022c0450d56220c04488ba808b1aac23d8044926f076c36e85ab059e0b34104493194d60b9c543492b887e428a493c4ed0ae9247607b86b682770b3c3e54017802e04ea488c0171841096e00b825a8b47005c2d1490f802e2cf207fc01701fd23fe00b8bee91fb005c4ef412d802e04b245dc017155504c600b81308403005c10048b5802e3fda2efc0170bbd146600b85189107005c4a9486f802e35d2428c017331d213e00b8a1e9087005c539482d802e21ba162c0170589186e00b861a9057005cae540b5802e02d20edc01703b5171e00b85c68033005c00c4829802e) (q (ReplayFast.packedGroup 6 0xb442ae811304960d74a1f944504721e14a5a890915ca6714615424b98b2060461a42458aea36145f988b307320d745e9424386761d1416682c9059e23443bc893f02d2020c85d8cb920f108e65868ccf1595085e1278b60842b0d64560420186ba2aea00ad123209a492c00a91de83fb1d5437441fb87561fbc3bc41eb9b4a4322039c98b00e5064691a92650eb249ba0b5c6f7063105561ae82a882a7492486b92aa829f2a94afe8f46824b18dc3bc411397f62c6448c8a8881bf1cf417f40a986d24ae2050c2952745021627283c080f305bcc094073a3e2262c85682f5245d01c63a180830ee901a6384818680930c2437f86f72e360c1c12889d7024a1bec0199348807b0cd42d2401b8236275a001c0a11a1601a472b8003268e0fc401e801b0092064c3e882011a8e03dc0dc8cc2809301242da85b10b5e32546c3810102d602a41988ddf046e09646dc827703f61fa43f9824b042a355413f82832d423342024c0491bfe361c0b583aa809305b410083ab1b01006e01e83f1003601c402480732fa236e2039c16d07565f446da40719922214464a404983920fc4024819302da1f441d580f71ea10126072804102a237fc36983ab02de38b40d98cd1137e389c4c28239035a377c6aa82950315006e2da85af01d60124120807104ee006c0fd87ed0f7201cc0c98d5480e70fc40c987d101ee0212038c3f1192a064c3e88c8101ee06bc63b4049832606b4be88d4a807b0fc469281930fa2080468880f71a2a06bc65d401b8b6a16bc12082772bb24ada001ce570006006c01e819d1a2900f60b183ab007a06746c0403d8b6a16bc123898f07765f4401e827703f61ef40fe403d833a35da00dc3f102ba006c63e811302c60eac6488049007a32341f680f718ee064c0d78c8080931fcc3ed81a71952053c4bf8ca4807b091c06f401b82ba00f4072801b00e201cc0b183ab00f2376c11e80491c0a28ac708407982ba091c03c857d17be1f6c3ee87f32822054c0c98d4d256e246c6d8840b0ba9054e12381630226037e2da85b1042d01e60d380e5007a37c40248e6314563a2a024c0530b6a16c41e880490f5613143fb95e12d2d01ce00d815d1a3a08f40398d2100f2069c6994079847a31b401e815d0b6a16c42be8bdf047e1f6c69587f3071617b410a961b04fe0a0c48e8cba80e703940d38d330afa16d42d897cb04fe635c0e740718036039401e815d0646575c039807100f2348436983ab034e34cc2be81cf0fbe347c06f8d2a80f3575c68c80730b6a16bc13b81fb0fda1ee4b7a81931a2101c607285b50b5e058c1d583ed01ee01c40c9807904ee07ec3f687b92dea0216d7d8cbe80f333340d78d5080e3058c1f680f72bae33240d7807080e7090c1488d1902c60eaa00dc3f100360644039401b803601ce9a38d30804309dc042401b8b264d1c69b40039cae006c1228003035a064c6a640039cae000c122802102a6575c1b9829107e2094c03981ad01ca00f44c28079036607ac0aa8bde83d73544bf08ccc82ab1f743f581930b6a16bc2108d5080f315e42be81b300f2338c66e8d6680f35c2421497c519ad01ce0d681931ac605bc03681b3197d01c60c98d4a8043575c001824500e20eac1f6829101ee055403c80e5007a04dc19183f10b6a16bc13b81fb0fd21fac12587dd10160af40f581b500e631cc01041eb82a607ac142814f19bd07ae0c98d5680e7054c4c281b51c7d01c6aeb8245000601c4039829103d60e2cbbb42918486091c6da41eb81ca00f40a989851c0a0b046e3407382de38246e68247058101c60b795d7000609140388290804300846ab40718da6039401e8153064601cc423824b00e2261473680df8be2365c9fd934e80e304dc1918071048625446378d4b0042371a039c0e5007a2094039824300f306d46de40738da6054c4c2807306660bb41788c7303d638fa039c7531b2e39b2010c38b0bda07acb0d875d2586384a001c01b07e232341298003190a04040b5807c8007006c6468253000632940b7806d03260082001c01b191a575c64482430082054c0398c910da60dcc64c82f10006037c5ad8c7680e731ac0a980eb130a000c64f82ed03d5000e2d985b100e6327c1e889850992000c3e94073871617c4b05401b80f232cc03987f707e20dec00d83ba8843409c6a543bb832606746a3401b807a01442da85b30132044400d437b807a01cc3f9823d02a60144073879f0fb6209417a8333029e064c0a98137084214245ef414f832215e45ef407980f232441dd837b007a0fc4080807d04b236d40c4814f1aa10eee0b5837b9b0205560d681931aa101e61d5816b06e636ac0da8e4a80e708f42da85b1351101a672b8069014232ca034c0a100e6342c034934700f206741bd819302da05546c08d51035a34820aacd4101ce00f42da85b300a205541dd8099035a04446d3879d07be09243d443bb82aa0fa46a38d6f0366092465f898501ee52546ae888100f90dee01e8dff1c6e349460d8d8701ce09241ef80510f3e092c0d98d552fc2334203cc0790a9a0fa40ce837b0322064c2c983bb0b2a361a1ddc3e90322164c0c9816f30ae00d4c4b83ad0856121c42087253376407c26f883a86f734c46cd829183260eea03cc19d00f2069c1f48e7d0322064c2c982ae80f300f40ce81a70f9a367c7068e911a66) (ReplayFast.packedGroup 6 0x582c4938037210d0af60568574848b69647d483111e7d085e8299283079a4a4203fc09b12e24e6c0cd81a7035201fc1978d911dd6209c4e787c53556632c20d409d80e602b43518083013a50642918169042d03a62bc8073067603a401597ff015a0bb43a9814506ba4754134883510664f3ca1287fd2796243412282bd271a313215ec815271a1c8416b8a35154a1a240fb9a7f35e509169c58a38828b318c62c8ab106b2475416b89d11066020c60484e3184904f62bc8073067603a631386ab2f621b74c28808333e500aebff80730056189c355985115722bc452f8adb159647dc56c402b95725ffc056875315e2252c4a78af51602320c52f4015867603b43bc863b2f7601cc13f801501d20c0446f813f02822b1424883c3072200c4c9280d9030e158c1224015867603b43bc863b2f765ffc106807304fe04f4043801500560af40a288c5006a09141d684910ac50af619d827f1a1e08bc01780d9107500aeabe8f65045e343a00ac27f3266651c06c83b1002a55f40cd896500562fca00ac2ed002a151209ec33b0ef218ecbdd80f900e60e14bff848504fe1f2c06b813d06760bb41228015834e0052154d445199d09164b28bf3107628cc9a38a21201104f60cb8193033605dc4b2951f062204f45f983ad078a186c122882d1bea4a143639293093509163858ea9324903b603980ad04fe1a8c04180df01da021c10bc0d7023315d410c40ed810601cc351852281bf05a429140ad815a171c356807330a202b4969837900e61b745128778815b4c4c05680ed159602b4c9680df10fe03b45cd8119169609145db40ed81da04649898bd915b203b406f887f042e09145e3421781da64b45a840ed823264b498980df10fe1cfc9d08567015a1ebc0768c11042e2bb41228c40852f127c1ca4119b25a4c4c06f887f0e7e4e842b380ad0d5a01cc31398df238a1b741f183c1090200dc98840ed81da1a1c2d7811307ee4c4c06f887f15c22bd435088e127aa1ecc52f411387ee09a4a2386a9275503b698987af325a1cfc9d080df0ace2da461d8af12a86239206fc0df0a9a02b49698351325a1ebc98980ed1bea2eec08995b302322ec45a589831721046627a855307f23af42d7868716aa2b6c32b935e82272e6c2a98be881db037c056992d0f5e4c4c5728c2b16be239441985af0a9a37d45f58bbb0e3e3034ad98eda81bf02b4c96873f27421ebc98980df01da2e7c5728c0d18562d7c4728569106a2f2c6148beb10a65ea2076c0ad02fe03b4aba8837270614ca076d2d306a264b49898ac105b2100c56d40df815a64b498980ed25a60d44c96931301be56cc75e898104d2139a06fd92d26262b945af81390e7e4b4c1a8826911ca091406f8833041e1b848e28b7f185d03b65a58acb2a4a2e7a056c0730d5a1a3c36d847930a218ec03d873f0c7a213c30091ab0c1a4e849698351325a1ebc056856b0a3601c438b931301da044c08c8ab7160a2c8c0bf993682332fcc089848f052e4e1482784bf16c1044e5498b1f13a2309a076d31301da044c590848f0a9e100c273826911f62c1a089c95f17d625745878ab508b62c52076d31301da0aa45f58119209e27a40894119a6260462154c48f02e103b60768297270a413c2a784bf16bd0a5e26081719856274454b40ed97d603b408cc36115b6044e4f68bfb08b62f12076d385209e12fc5aa40ad8d5a1a3c3d7873f0c1a12149d09313015a64b4b6b856f0ce6157cc78804704e600dc14b817080e730e41668381059e0b24076837d0232044c039857506de035c0cd810c85331bfc72d42918b1e0e32142c691074d093e1aa8302848b0d7c54142438d361782027c3d5009d08e6334896a81ff1d3c07f41fd8e322c5a0fdc2dd0066046c18d417197fe42720a3c47121ed04ee2478b4e814f00b427840a596ba2dd45378fff160d01ce0b8837d022603b41678073014a05a40539569028d0296052807307020dcc0cb8820814b0b3c16480ed00e60df41c08373032e0b340b88119014a029c0b49138814f1a3c16682cb03f60facc3496b2814b121406180a5014e26846b585491be901ce0b8811301da01cc1c081ab27ea0dcc16782c9299e3592039c37302e20e0416782cd01da0df408c811305925a5c0b78655027607ec85d8d6b1cce32e40c981a52e22152498b8df500e63c245a68abd16062d5c667417187020b3c16680ed06fa046416487790da625c455f86310c761b3c3e586c902260dccbdd848502e205dc35b93910eaa04320b8c3730326069414c81fc8233082425381710ef1044e1be82cd059e14643a1945100ce03b424282c907021de4bd886c90f961b4c367863b06e6044c35b81971d6a05343a184c50ea6064c0cd895502ee25c414c8bf3193608e42768119039e1f7c442824318f22d02121d0210a1d046675a916b22d20464316423991be547c1e1411386e60b3416785190ef21b3c364848505920e0408986b70219044e1c08373059e03b4166851905921de436786d30d92121438887790f9605343a18067098a121435c8753211258f464d886b1d6a25a42768955195a0934810850f110e221442487df039e45a48b3846c81db0dcc19d83810e8a5ffc24282cd05920b3c15982430c021f2c369863b0c4e248ca1c813f02c605a40b580ed2e166b6c01b96b1075a26841fa82451222))) (q (ReplayFast.packedGroup 6 0x4d4c8f8c3f2505137e10b8700899b54a43a2890288131a644ee86be843b101c33d86ff01c6145c21f8223301e407c0a0821d007109c64b6949504e25dfa17ad6710aca0bd42044227b36a59941138f9a89970d44b2544c1aafa5d540d5449b8e6a123424d401d8132007215ec2f1057912fe2c888948973425ca5d8f9c895f64b412d44a7916e20e4b4d44a59a62689224dc72329a11246d1197030eb5016e1b2805b08c111e6bf7813c88e307642e4422d8292052c0468035006608b406f446d86b211ae1db80cb1f5910de38296ce88570dac1be976484ab095471442f58e260b6c090870a81c715942ae967101c61574b3881d90aca0bd4d1544299946467a210d04324fe12cc94f40e381c65c64487410187e2040403e441b9f9616047e844098ea21f92201c2d906aa12543039a53092a65d21f1c1750ede56fa1e8c01309f50f361738b68878b040460743bb86aa28721d6c2d70c22099ccac43a788c64f32138c6af04e10e668dc91d70eb247821c6d0550a950db63a3877d06da4af411595fd307250dc0b598ad0cfa5e721c5cfe523190dee09685aa84b3096403e409d813a3bba0dec0e7057d03be07781bc8093059c024436183663e2206ac0d5146908ee124823b24090cce05a877886371ae45cc42ad8af612c45f9427184e223bc38a82ac86332c040658be485ef406c80a82831e59091625a83d9242d084e7a98a7c80531df401441ff80e60e1202ec05d22dd04f619a85aa826b0c6cc8f40b583b60b0423e847b00f5000e001854d015a302409a86270c1a2e4449b80b506a22c645448809178904d60018135015a302209ac0031802019c5f48bc50426153449b813500ce000c5f48c010e7218345c88453178a0fdc1db86a1027a276c225860110b621743bc829910f24da448484ff34be27bc267820f06a20bdcadd8b54827b04d400180670bb260142c995971ab104d62a68318814b060ccf58010800702b4033854d03b601cc18c813506c216ac1c186270c020e141a8801503fe0ccc25784b1094a12b400180a5027a0dec1228b1c86f70dec76d890686f7629c331413d968e04f4558436189fe0cce05680670a9a076c0398319026a0e0c3138601070a0d4400a81ff0c1a02947b7944906662e6c5e38c251522202458e4333891a0ccc45699e9161a4f6c598433390ee562209ac1350b490c660ed806706860d0418c843f2ede0b02197d16520b6429a18dc4b1206d095e8538fab036645920ffc54d0c62012c0ff877904ae0c661a1843f126d0c061808b9a83ff07fc318851f0a3a164c36f43039d623b2c0d98ee486032e045e08b4b159610245db41ff8c1a232c02586310a9a0bfc1d1830103fe04d609a85a683ff012c2cf81ff34190c062d2877904ae20aa17fd89707520fa42d0413580ce164c4ac81352b720bd6bf08218826b019c1788959026a06ac2c980670c1a2564af9883b002a54a209ad3470b26147c23e806712b220ec069802d02690bc62c698050b32153427f860d00ce15741788c3518122f04612848f291a51f44488c5910f259145f2891f18c50bc6033860d09fe15342cc855d05e20bd40399a0c85e313fcad9873505e22fac5c8948d112221e426583b31972300421b8bc485e356cc27f8073341a1b74300862705e221d45c09a3f17ad0bd66068b9b17d251f460b42f1985e3134a3e8bb6858316ac15ec01502590aa603c870730ad051625c857d1e0103b639f8be681bf17fcbb585f8813b3b340d981ad1d6e5f8476c407f8d321cd4a5f402bacaa63f436e4015867602b403997ff005601fc0768351013a005455c806706a213fc2428745028a4f3c06f99e1041e0b4c18e86d930961b740198093041609820a2c90d168e118458e40dfb3c268cc37986ed163a2d1c230890711d621e40dc84cc802b03b41a8809d005601fc03986a309fe0054056833b0e8a2ca455b80831636037c2308735120e241443c92d733c24bcc37982d3099a0c740dc9a1881db01cc03f86a306760e1404181db2831027603f80730d46027430086dd028a020c29180ed2e5a46aa076c33b0e8a0274300802b002a05145f9807f053201cc36e86a32ffe02b44ac852325fa40c40b48a53041a0c74117970b006e0eb41e2846b055205a47a297ff0ea603b452d8ae70d762ba2154cc13189e310c7af8aee828b027430080730dba114c19d8d6b336e00ac03f84ff2ffe02b403382bd070664947c582a904950276015807f2ffe01cc056809d00ce051415ec6270446024c36e4145827a2ac4a2280e8827b0b5cd79964b17f631347f88c16813b00ac00a97ff18766bcc54e407f80565ffc03980ad067667c43bc97b10e2e18042e3838506a201fc033809d027a0514580413da88a04f2122ca9113a2305a09ec0e913a2333c57840e9999e297a04ec60d015a2ae45a38b3914d20aac59886890b86509ca25407f867601cc3bc85c7070a0d4401580ad2f620054bff807f164e027461e8c370e66333a04ec9d1153901fe5738a5b009b274455b402b8d5e322c1b397ff00e60cecca785c7009a1b7450694f935c201b200ac073013602b401580e9027a15e424297ff0d720cec1768753013a1de407c93610c7a171c1c2807f0d9a1b1c00a87bf07260914a4382bd058241941889347027e24cc42787cb007e3f7cb2a9999042e036c46093448583) (q (ReplayFast.packedGroup 6 0xe040a0819d0ea60dcc0fd823d165505ce08383730702503c2cd4107828206741b988a706fa0e0415982c9292e2fd446b82ef0ea611945ad81eb12ce41ac0a493910296023c0198107278a4f5ca5c8191036205ca177cb6f14de1a14a0d8b0716da2d7438e860b0d2e179cc3a4291af8664b4167838108ca33dc0688b8928d908f63be8373070219c433793a301de065c0cd8971020629044cd41fb9aca5cf4077419d86e6229c1be8381033a311c0ff931305de31120cec77d02820dcc1c0819d0592525c46b931316e231941aa908b049a269c232829124d106761b988a706fa0e040ce823d0e7e0e740fd8af905df422c45488030ef107ee39f88a706b207ec041908b2cb6307c62d846b17b907ee0fd824c847b185c632419d914e01ccbe1992d0c76308a0b9d0f322023fd488790f1047a0bbcd6a414182e605041b98381085255f43864173810e0dcc1c0870d295627320a0c38106e61c340a08373070205cccff89cc82e70dcc1c0842882830dcc1c0842902e62cac1f2819d0ea204fc0a083730c960e0420384050a7a00e44b285cb25ee1fba1f2c49906e60e041f2419d89320dcc1c0819d07cb152c20393b5021906760b98b2b0702066cb8c896482e712641be8373070207fc3a1808300e213cc3bc83e72636651c2d0406b831a067c0d1819d0c0e020c0ec801307020dfc0b98b2b0a565fec1f783eb07ca1a8c33b895722423c5c924904b25464a5494387a702b20154035460783b205cc291818d03b213ec1f9872d06ea0dfc0d1819f1ad61d544e486068e5b0dd40ec837f09f65064aa783f31ad6068c0c687548e53316c9c68c668e3f15c480c471997622e045db9a55177d133e09c873d1046133a38ac507165519ee33d88e28e27210c1c240b58ede02d2388c3bd09f11bde415890e8ddb07440ea807c830f1cfc1b4833b030e0e12289c56b33ee2c94a8289c4886f10dcb2c44f784ce1bb2149c67b006600dcc1585d305250e46337867b0ea213f427b851307226a8cd3e442d8c46691212cc42d2e665482092c77926c2049412c40f981f20fcc14c45a18dfa1bdc2d0838106e60df46c28c9b0e2264cc9da89cc8e232fcc2b18df5232e27ec93381b5268e064c0d890608b4300f40d185a08e1f10c425e46378d4a59e21d1c63707464baa385cfd30b023f32020c041141d0d6e50c835b12711c1ed0080d28e0700bc10246fb887e4e92379c3811db91bb61ab9a6d26b91ba613f9939118a52ecac88cb08dc314540ec856900791b3ea88844a8d9320dc3eb9383106621e4a97900d0afa4b7a35dc48f134906860d092e28c2f11b4556459b8b36185a354d12b20fe06cc7bf46179e4203ba2cdd40f2fb203d4d7b946c8a530dcc04d447992922d0a236cafd16860d64b258835100a64bc5f0425386d602fe23c80bf293a235c453877d059211b44a382530b2e09c4bbf9a771d8600bcb574479817e235ca4e825b0ace1ad4c1088a7182a1b3c2dd80010b863dcc17084791ab230043058c0688f305fc887911d06aa140c5b842e185c22faa236c0bf11ae1ad4453808b012245648984253817e1ad4c1088a70db643e436e82531d850cd618f8384817f305405f86ad32121b3c46294bb2b2251b205fc617017e229c60a86a9066a1aec2948c0b15c630b45b783b701966424ba884792b22165c23644798b36596c23c459b9f8e461c46294bb29d50cd660a84bf066a166c2f089cc8d5302fc5ee4617982a229c05f86168cfb0e0404d461797ba307c57c8c5b07f6185ca499a5288db19845718bc908da0d6406594f711d23ecc7d78fab08222e72236cc0b15c62f242368c2c894f05fc25343ff870a07ee3bc877507e250320c3c33b141a67c407c968902d6094c85440bf982a0004453877d0d6e0cd435d86c90e9664240ec85ab01de35940fd9a832afa023c0468ced2c6a3d940c38dbf017e23d40b5867d130e1aa41ff86472fe51b2660a80010d6e1b22367cc150d93076423246bb8ace1e543cb87052b150cd635b8c15097e0cd4ba8818f0c591ade2e3959106691aa60ec8335070a171c6b29a8301dd1a7e8cd9a0724d119f633e8afe8d2704e419490a48d0f09946668b648cfb1304d4187253421195632a8c1e8cc7076447f4657935e065232acb6f15f22f7445c8c5a8c772dc462f8afd11722f82232c46501dd18b6077959307b9187633486670cca57f44d096288c3701ccbad42f585ea038a027d7db10ce013a308cb091891181e33b8df525611646612859117c90dee0ec837a8bf31ab49f845f187e605d403e45ed826a2fca259c2d916dd0b6e3bf830884a3094416d9251096240a216dc4b3095a40b2128cc7924c1037612890e6816f0b6cc674097812e03743db80b68bc32314a5d8bce894b140409c84a48bab2c645a18289160d17263a59a148b8f5254ac885aa8b875f84bd685aa8b5b2a5462f459f87ee0efa162c6af058a1a4a228d2b108a24a922cac703309516465808b751996318a2bdd7352cae4f9a1d3ca75074e29c422f8a768a9f16b4d2f44cd82d213322a2c16911e114663b4870e89e313c4d79450f9aca52eca3644f5956602ec0c2872889e307dc344872104ce0b5c41a8833284a1ff440a92d1289e690c67082eb07b2091c5d744e78b621a7cc9e44e5a9561bd2023c04700710db61b6988e86ef16c43968376826b) (ReplayFast.packedGroup 6 0x7e3bc873f114e007c00d8bf5141a0d0c1a08de300ba026c143805f00fa03cc07b824d050247fc8fe85812285017e04580d680bb02fc05c40558036003c39f8bf525a6229cb8b83c9078e581c01b877930a64494143401f914e02fc620801b001e4b4c05f8c4517a200041db801f00aa1804a47936911ba244c54e4055a53203b43018c3a803f003c96980bf188a000439f87930cc22fd4453971707920f1cb03803707461de4c298c3b0c06007a00dc73f17ea02fc576800f0036000439f8bf5114e015457a805d0c02180c0768af080bb117c4ed8fe9291d015639f8bf515b1014ea59925880434a54bf792a280371cfc5fa92d315f1003e39f8bf5001e006c1bf850e803702fc05c800f0e7e2fd41c29591031a0f72007c73f17ea02fc05c801b0346066c1c2833b001e532a00dc0bf0172553c26e934732221cfc3c98bf525a6229c3a9801b033e0dfc0b281d500e21de40928a410e4a248464d8df516f20e9c7818ac706b22be200dc73f17ea0e1419d94cb299a003e01680d901dd0036b3e9a7a8017419c834400980a60a7400693150622036401780d7011208bcb0888c5292a564400484ff00aa003c00584e924ae16a41ad400b80a60a7400693150622036401780d7011208bcb0894952b2252ec1c5831505da2314005800909fe0284ae384f3200e1c0c03b8140801f014c14e800d262a0c4406c802f01ae02241179611292a5644a5d838b118a002c00484ff00aa160402e91830e0601da006c00d001e623c1ae8a54801f014c006822b0542015492b800f078e0f240459846801f014c006822b00aa0a8492b933f05da002c00484ff0142571c262800f00625ddcb0597350281003e92995c71e0a002427f829d001e0184bae977f24ba017420989d9268e22ca006c053054209fc00580a12b8e0a74a9f800d24624844782902f00be5cd48df400d853a54fc02982a10546002427f80a12b8e006ca8e8143011e023404394ab01a601bcb08800d004206ac09682df1061008627f85a307161604ca0400d80a609fc00580a12b8e1c0c006401b853a54fc02982a104fe002c00484ff0142571c019802d0236034cbae808901ee08c42d1838b2c2265042c097350019002e00484ff00a60284ae3829d00c2006c183816713ae59f4a9f9315006600b408e82a12d5e034cbae96110e9a03dca1185a30716002cca08581233d002e0198e4724223c14885916f00ba029c0108127237d0026029829d00120bb4188830f060e01949a3800b09c2596c51888c48017015481d923900aa014c00580632c4a0b8c0ce4065853a4d1c029829d00120c1c92182ed0016018c822962505c65cd48e9405f80be01840328277213d002602980a12b8e0a74004806300aa4c5413f823d0bea488c78982553086474a12ad73500a508f690d8f0b2cd609dc0ced7352395014e02992028283017c03092112462498c78291bf24d6476c13b8759139d01de14e84e10b520d6c03b934702822914a1a82e30b02474a0a0c35d12f1003602f806100ca3bc48a79435001a44d2083cc59156207dc5a3410398b22ac46248b4717822f948fb8c0881f31d140b5831700e22bfa05cc19d01f202e4083814106fa0dcc1c08c49047a153408181fb04aa2c04a4a835900ad095607a814128aa02e4083837d06e60b2414a8c67062e004c0b497ab0ae1040e2a68c6918920e044d3897106b2040c58082c918ce4c8c95e8c632f92182c5d494b8847b02e408380f918d231241b98381047a309428284fb24ca4aac8ca819b0362447211ec141020e02e40ce80f9168e31a41be837307021d4411e84dd04aa097405c810706fa30249a39a3d208e0b8c922425da3ae68f4604423d9aca52b4a36419d81f202e4083837d06e60e04159823d18ce2ac4342819d168d08f61be83730592255491a8c69168e0ca45ba40f987020dcc1be81ff0ea602e408382b318ce29545588b470d0a067417680f9281e2c0411e835923aa13c462c419d84ce2dd41aa93c9246a20d43fe827905c640cca9f819328d903e605c810702820df41b983810e8a03e4392807133e253040fd859514f503e61b9837d058e06741c081ff01f2517c3bc829902d25a2207cc2c707020dcc1be81ff063e03e4add968918122d6c9a381fb01de1de40cd825d026908f63a290110e4a285c491807120f1033ed13958518c902e60a080b906ba041c1be837307020acc91a83a12b0a232448292d7019e1a6411e81fb01de49940bc8759069619445b5423d9c9e0acc1cf867f0d8218040c880130ae9033e159837307020d748b8823d019e0b5c59f82c9157108f61ae83a1100a09a497781af0515033eac2890525ae033c1a3826715520b2452f40b981722ab45a182d71292033c34c8afd0592319205cc37d06e60e040a081ff017208f4554827b05ae29a213dc35d0742232415987830d320d24482817925ae51b4077834701ea194436286c108a61804126829901065c94a9495bb052a516a11eca9d01730e041b9837d03fe0d741d08e4b22e248d408382b304ce607c11e8b27039a02e211ec26706ba0e843fe99631292513c9e78699121a08f205cc8c90ffa5c044139411167e1a6434299d504f62dec05c423d8e52404462841eb88c6117c5c0419d8e8a57f45be98af2872177a0b9c0830ef1041e1b981070522041c0b993a3145a))))) (q (q (q (ReplayFast.packedGroup 6 0x1af223ed4f9017911ee35c945e88eb21c405e4473b41a02f2236c5d90179088e11180bc88d72cbc05e4465b36e02f2025c04b01791186c8c80bc889f1ae4497444bb56a02f221fc7cf017910d665c80bc880f651405e44058d7234ea1ffd85101790f9e22780bc87cb1b7c05e43dda96202f21e3d9e301790ef6c4180bc874f64ac05e43a3a74a02f21d0d9a101790e76c9680bc871723b405e4383887e02f21b2d80501790d86a1480bc86b71ae4af3434fabea02f21a5c38301790d26b0980bc8687591405e433f8d724fea19ed45101790c5e46580bc862b46ac05e430fa38a02f2049c09301790bee24280bc85e74b3405e42efa74202f2167c6b926450b3635c86468597188c05e42c98c6a02f2163c63301790b1631880bc858718ac05e42bd8c4e02f2158c6d301790a8e36680bc853b1b1c05e42998d5e02f214bc6ad01790a5635580bc85231a3c05e428f8d1a02f2145c63d01790a0623a80bc84f711f405e426f88e602f2135c47b0179097636d80bc84ab1b5c05e42518dba02f2126c46d14b908f622f844c84670da411942398ec614620a0c26f028108ce05f994c81230244162422f8a8202c2112c1db126d086ec22821a841301bc8d541db83b60af20ebc6790471074e1b28460838b01bccd5419d80de3df20c8c25f0be1061e25784be82d7101414b41658012350a0aac77f1be90506017822482630da4caa41298efe076407c41278a26020c4bd40f986761d141b3838501f20b0c163822b05e608241ff40f3b03a4af41158a310d6603ca092c195060a492a012cb2b06d20092076c7250c4a5f9cc2d866131bd033e39a82d7320d02f60768c31017a311459f8aa908ee301205ec125017a3194067850b18ce1cac0768c31297e1a945ee40bd81da30c406786e118ce2cfc0938c5b0b621ccc094938d120e02f46024129819e1b841ae8c66824f033c3708c670a2a04940938351067667c4c578658824f03b46188125019e2f741fd86e118ce1a9428a81270dd604a409e845302620ecc2258859270253ba098c125019e2f7409386eb0a2a04a401e813d08a604c40768c31257a419457c8c05067a0cfc6018487177904c60768c3107f6033c09b84ed257a2be4065817f0fb104a628a875103a6075c2ef8a370ef209ac1de8711060e17f2093c125019e2f740768c310dc2319ccdf890b0fae242442e83fb0d4a1454093813d08a62754225991d15f1049e067812517ba14543a881c903a6075c2ef95fd146e1de457c826b01960714388412596de033c2dd86e118ce1cdc28a874301da30c459f82d517ba0dec35283fb2a8a0d8c2298909120e1e2ca12885d103e112c1d9812506460bec09b81b909f2122c4474125819e2cfc3a187790eea18043928aa92ae63142076cb3f01da04a463340ed819e535c62287490ad6546c57c849917ba032cca3993308fe2d24aca40cf819e049463340cf81da2be40678b6f06d22f7405f8c1f004a2ecc27d86e8824b2cfc0768af9183e1cd466740ed983e2cfc0768c670e6a0d74554938f32c503cea7b8031006e1bfcb538669056103b606788d716dd033e17680cf18ce03cc07685ba819f033c60f8b3f180a0b541b181390e7a12343919549024a316c57c9a39024e083c9dc881d103e67a448386532d21049e3a0873d282e17fc62883b31bae2922067c363183e319459f8a1d103e241c067412585aa04e439e82ed2ade241c40f88791f6a348c2688c5126e6316a08dc355092a3d540bf8bac81e702fc079874706d61952079cbdd183e2dbc0798c310ace5964a8286b50ca903ce05f83fb06d6129c57c40ed8e7e2dbc1aa84b301e60034a82856f06d603b2079cc4517ba2dbc60f8c5b180a0edc280862127c2133c3008de881db2dbc57c85bb0e7e2f7406580ed164a15ac28984992976541427e8c5b234e3e3a076cc0516de307c32a86b12a1a6a746288b971889015e02b92690262269a068c3cf246e4724171903880df02e4068806f070211d42b088fd0b55034602e806f0d1e0b241678373070202e423a84710ac216accce986701a20b2c0b4857731da065c4b4405d86e6017206ac5ad1801029ecd6878480c74e3403140a18e561cd461140778e46301a039caaf17c101be037837305920b3c1c080d701dd01be05c819b032601bc47e82c92b725f6421a406f86e602e405f837d05920b341c085a50b561b4c21f847b02ee01bc3bf85771eca58d409f93d707522554710819119fe0944b108dc080df02e41c085a506fa0b342d5843f02ee11ec36586d10da60dcc05f82c905661d74416856500224e44131946f04e60a3c01b816b07525e54037819106b20d745308af315ba2b344668aba80df0b2403983731686055412891c10c122fe2032cf5b168d018e3958c5e80bf2f34a9e834e80ab0f7c9a2401b86c2420a007c04301a9003605f88a725a61cfc5fa800f00360034000872d15be3064029833b16b20154d0b400d8e7e2fd4453805d00be378c00d800f001a143cac8828715c1018606588ba804b009402e805e80ab40c41194025801e0092029c0b90709006e007801b004b1cb439f954f17ea02fc97e80d703f5007e3858f788037015400d800f0e7e2fd4453877d003e017404d805f1bc60a1cac883850ed600944ce828100a5017e007873f17ea229c0c340258ed60cec4ce8de30049) (ReplayFast.packedGroup 6 0x2fac3a480b105c22f2c2859a3d1852117c1b481872a3605040c781450456281cbfc82dd01fe32c4cfe8b66831f1d24a8d8bcb08be136495e8145985e151c54b414185c21ad41b4814117d602c48458bcb1852117cd1e925b0c860c6c54b8685114630bcafe92bd0c0240941d581010c3605142c14187979630a422f8ae506b2032c0c3993b24b5061ea8b81df01ae3eba08fc2192976065208ac17f0d924b1a058c0b129ce185a058c0b1017e0dac30b40b19866317c6038c470d2e16c4556868504ce2cec5f040af8d2e16c40bf868307f2118c0ee889310a62324c9e99c330b2675435f826904da183cb35402983b200a2027c55305c100a61e380bf014a0a5c3be8029030e1e3405780b10356571c037839d015a0dc41f3811512ce013c4d9411588ea030c4358031005a4de414784a30d95013e14b806f07ce0e740c385790b26259c0ce80e11e3e3d647a88fe3064263dc1238f4321820f5425a804e816302fc1e39755015e01bc1b580b117260942058c0bf06d602b41ce806f0052061c1e382970162171ca4a931501ae0364259819d011200c429e864481630f1cbaa931f015f064c01480a52c6a0f1c0c380b10b565dc40578c1d1eca16ac1358475078e02fc14b806f073a0dac12a9391046a0a3c1b8820b02ee098403e40af817e00a43be80a5030e02c42d583dd2c6a08bc2dd836b015d02c605280bf00521e340c382970efa164c0cb80b1023e3c2408a411fac6a57241a78770822b02c43008029030e065c05683c7014a58d4bab85931eca05e405f82970c4a2e6c1b9825d051e0e741b5980b158668cc41a93cb0e3102c60148593015701bc1284029878e0294360890f2a5200a4055811533fa0862055c6c1121e00a40b783c72a5254141b28297107601bca4f84b30d7a188a014c029078e1b044879529107654141b280bf00de527c70b8e752cc216642e74029878e1b044879529074202fc052877d2c6a01bca4f819b032e0dc42d380af1fc652ec25c80b1005216ec1d786f515363e948b682470bb23f641228386814b02940ec80a50ace527c037950508da17241e38297086e243c25995292cc2149c2d1816f0b3252541d7846930520bfc37a8197070e12d45c884171535029614b877d0d5e063c2b580ab0a7e150429d806f073a02b49c88b2b031a065c4b897e1023e0a441ff899f0ae202940dc883f0f1a19ac2e88726837302b4037990f150215f4d55411f815a2cac4e08a85321d02ae055811f06c21c1425e411f831e0e742b580ab0efa01bc14b829104ba0ffc1f8883106ea63c498f40ab873a01bc0c7856b0d5e0a5c055811f051e067435b8255140a0b24080843a815701bc055836100a61c140ea81a30a92119460784fc823f02b43938b2b073a1df43c6836b15d6141c0dc40ab831e15ac1ce967d0156047c98f42efa0462bf2055c0ad073a66cc06980d7005e02ac21541b9ab86433c88e959103723f4a0c7c297031e0bbc1e28369052e642c14b818f05de0f14c018543107627c40a4854b140a199c2fc4543852e063c17783c506ca2cac357836b292a361229ec74701bd0f163cc92b9071b2f3c2e0810c85df063c177806f0e0a07541c6418f8a7a1abc1b28b2b0d9a0f141b5818f0cae36121e2c36516561abc177806f0e0a25942a1840109fa0f1423246cd8d9a0da49c846cd852e642a365c7270cd51abe14b990b015a13ea1cfc667073e1aba363d6d1355629ba360c74b05dd1af604480d68d730e8c06b46b78efa222c2fc46afa8b213f22abc557113622743e387bb2ba204ba0dbc1b721bd1ab679192bb20011aae2eb87268993132461146a3978233cc5f2468f978a275456d468d95da032c5e8468788c65e142b992a48cf30dcc80c467798662efc2a98c068ce3039c0758ef28c072ce43018b308cbb2e8c1284659998e094232ac2a3111510f621e8c468ca71aa40db81b51e71193e8d7901a8c97466c86981b524d1191e3f181ce85cf29bc1738aac8c7b6b7455846358c02181412a828f16d1102661a8ab117ca2c0418c8685056e1a1a1dfc4090c9e1a1453f83bf14bd02f6a8c80bc82531ae409441278d72049a07cc6b901f110b621680bc816b02d405e406f80de02f2319c6b90d6d187630e80bc8c631bec05e462b8d721b82104c209017917e62fc80bc8123024405e45c98b9202f22bdc57b017909c613880bc807b1ae401e421d843a02f21b6c6b906d9076e0ed80bc897f1ae425f4003800602f2014c029017907fe0ff80bc827b1ae409e42c1858202f21c6c38d01790cce19980bc85e30bc405e402b805602f200ac015017902b605680bc8c4f63bc05e4625b3f202f2112c225017907160e280bc85cb0b9405e4623925602f2022c0450179188644180bc8c371ae4d28445988b202f2306cefb0179182630680bc80cf019c05e45fd8d7233b22fad3e3017917c69cf80bc8bcf197405e45cf8b9e02f22ecd075017916ee4d480bc833b067405e45ada13a02f22d1d0a30179051e0a380bc8b4322f405e459b8d7257a22cad7a10179160673380bc8ae33abc05e453da72a02f2295c61b0179146643780bc8a27251405e450f926a02f227ec963017913e6b8880bc89e7213c05e44e98d722c4210dc21b0179134649280bc899f245405e44b38d4602f2257c6b92295122635c9a1c890b1ae4244447f8d72)) (q (ReplayFast.packedGroup 6 0x55442b48b9a85630d648ea87ff325d03ce1b380f2855b159c019429386ce076414c801500de0704ca78337070616a42f384b30b4509b6149826c853f5e140fc925e85272c341498015177e235453c426d96960d5c536829f0d322c341369690853f2d2c1568ba7053e2c32156c067173629e427b8b80853f15e414f8b9f16960d5c2978b90853f1e0414f806f161a0ab430683170e4a0e2c025847307d20c042408ab3011253f2156ca7916962e043528bb10ea626d44d89a81260d0a7e5868b4b06ae1494136c90525ae09b2149cb0d0d32252453c426dac9629e2130c1c903f21622122c291088108fe7c28283235108ee0eb856e84730fc490341018c86040211ac3f135f908ae3c7800c83e31a145ba8be51f9e68d201cc1f10071087654e8aed164e65a461d420385220e8a0ebc1d7322608741018b2b014a000400683712f75080e10e82030a720294000845303ae08ac4b8422faeaa424a115c539033e1c145478f5c843b075c10e818d0979087622981d70abe029400089711656075c2af80a50002114c25e8197151e064c516931331e252ec4e0990f055a54ea101c1d7328e075c229855f30061c140cb8a8f0f2107e60f584e883af029427481eb01490706037838482bf29bc1b18ab0826f2e345528ee714fe192454e40fb83f604f204bc565006501462b48001005100861208096801f076401985650aba057cbaa805111f209ac23a80fb0af2008407781ab230a567c0eb975512fa06ac07783930efe01bc29480fd084a550401882030b760ea41768311352211848f18217001e04d453194b70e0207e40404021806615940af9755026e014407d80210af205e49c89a83032e25f4689806f002a0e1429480a106a20c443c38daf12161f5c0e081cf0fc2203c75c82be82bf014447c855d08ea03ec01080330aca14b498f89c10006028405183fd1a262704001990f1aca4c7c22980290af2064c1b8953b1ba612c42ab840f0d1e17d410940518aba03ec01080330aca14b42bc84ff0b2601440fd815f01420d4498f89c12dd21e1c4838879032e344c1fe841517222e6c9aa83cf08de219444c855881f707642ae80330aca01bc07d821d11f2170c2e3826b04f651b431085c081f700cc14f95c703b201bc04d86710efe0e7c2b2821d11f2170c2e3826b04f634242dd854904fe188415085fb047635fc4f882bf042e003cae1880d2fd203ea10ec1d90066571c2b280512cc25a1425994ab337a01f2101cbc3263d057e0b485272f560fcc2c040fba0fa434c85c8ed102be12b490b405183b2000c8cd80330aca1dfc2bc85930a3e038c1cf97ab0c96434c07d815108e60944c7b80b500a10086010855d0066159401481d900de0944232826b04f6164c199821d0456170c0c98203051e0bcc18c81091fa5080e1d88202845706ac9a3931f01ae188453e421d832e06942a49507040704d460441f98a222224bf6416fa206643c3ac9a58804300a460480330aca0084bb783f30b2613fc30081d90aba00a42bc806f03f2149cb42814d02de05a4101821d076208acaf99898845754ec25a947122fe06cc7de421d851e0d0c35c953b263e5ba4254819707fa10545c18b9b107a2ee2101c06f00a22704b2a85cd0d7107e601985652ede0fcc2c981d90aba1dfc2bc82c5000608e41d8919b2cba014604d919b254649248699287048e01447cc40218c0207642ae85ab05620a8c0fc809b0aba07642d5826b08a611d401985650af2080c3a9807b062a000c92480050042466c11f92aa840700cc2b28029184a31a40848b4705ae3a1cad641f98066159c60440e3938255f42f1401da506447478a801d253d00ce0ec80330aba0bd4c1494210ada169c2d285150a2e1c9c071821d040610fa071c0330aba169428b94210ada038c3a882f50a2a59b4393849907220a4c2d383ef28b2114c1fa985d02f2535c24497d517b6113c4e6809b06a20c4433d861703f22a9481a82b70cb62bda0fcc60b1fba0efc18c41dd800200f2019c55d006615b401780d301ee169a019c2190ada00ccc25950a83732f142808bc6815f02bc565418f8dde590a0c3c64307e20b320a0d52d2a22559a08dc17f092a1cbc16c840302720d54ab8881d10ee2e2a07fc0b1002e03fc08d80bf0282061c1b48144830f1ac43a3818726a22244a80818e830f0fec1a88be90e5e694c448881f10f20da45aa82d92aee100c3ab952e8283005c07f80b10282061c5f488bf1801061e00b811b01fe02fc0bf80b10282061c281818f86d23dca0c3c001255a447425f96350b860f247e992910196111cc1e929f11ae165c9c8990e82832f145ec8bc7091e16c430587390a0607e4589411b81fe005c0588b2b0e2a02a40a087a108be2fa48d28c008153005c59580ff016202a47b981450f422d5416c811a828b2f141448b5081531ac400b80a881ff2f2c0588beb002e3034bd18c2f348e0b82054c56f0151005e05880ff002e525c98281d90ad200f435884ff02fe061caa88bc517b20514589418795b62bd455c8145891e0cb200bc0ff01622cac0a0845f0f42005c56d952d10b24e0496b8b72802f2cac05886b507f61e8434d817f0e920dac544868504ce005c46d938134d24b2200bc6850f42117c34d83fb100e18043058c01002e17dc5aa83b30d9e3d9a0a0cb2b178a2c4c23b8a7e81ff) (q (ReplayFast.packedGroup 6 0x567c1b38f5720ee385c20896e880db0184784837f0b4e57cc07d402782ea0dfc1a0802707de01b4291859309a9009e1be834106761db43b3802700c25dbc7ab815500f61474078907731ee625c01b81b30cca6a520d9d507202503c6bb7837f2162105c2088f1d01e23f3473d899d036643620aad76f17e6403c0aa83eb0e7608ba013c06100025dbc2bc846309f64bf480784850ece1db419d83cb047a0acc951806108c61a0c5848555004e1cdc5aa423d86fe172c03084630af242c47ab95b5254e15546fa815505b61cec86c89530cb908ce222976f06fe42c41b881970cb206c477a407b8a3a01ea117d1290cb90856784806083f34a2478d8413254906e61748316834351d4590419d8e4a58ea0c7c0ef045e51b20beca6f05122ab209cc4d3068d02c60308025007602bc0588be50af215d42028c250a023022058c03b004a02c403085790d0d032e0d790fc816302bc030803b08c615e40128be52f0a4a7c06581c900c2118c2bc86111812161cd1e88a5016231a2065c463254a25c48c7854d0a76302488c9469035e4d1c1218397084102be057803b0c0e15e400940af807615e400980610076118c2bc8025015e04e423f80cb18d20f8c1be92a70136182c31e95fd18c504e6057803b0af2009419d80cb80a614a41b3863c81631d0c60480b10e4a0dfc3ba40b190a63164bd48be4815f00945ba80610076118c2bc8c250c22302428096510a4100ee012858b004a312401d802500c22d1c16b8097186a05fc1fc8683016214dc0c78ab0807700940308c2501962dd41aa80af0076207496b813880772dd41aa9533041e2f9401d8835027105ee5ba835518d228745a3403b90ba232431483b3076e318c01d85fa82732ac4b258b46815f0dbc05740cb804a30945288a5500c21a0c17680cb06a20d9c580826902722f9418c83f707ae216443092d725921e942d985b50de254dc14693d92b6e05f40bd98c4827309a48e38be4819700946128061015e032c5f283f708ae044c314885711b204a4634892d0d46318c0798c5882270ecc1db92bd18c5032e0128c2500c230d41fc817f34a60094058c897279e2d1ca898ab0815f2c0413483590d062f9418c83f708ae0f5c42c92c91c825254669402580c21a0c01280af0162032c0eb819d022630441b4800d188e5e145e883f7125a310409c868d15da0f5c13483590dc621620cec3690d3a1a6c34b8bd915b2003409c4113815e032c0eb80b1004a01841b4978511ae044a09cc0f306d9044e000800d02262f1c56c8be106b214d2089c00d00021a0c0898ae115fa141494f40cb81620da4062c00d01fd02c605780c516c2009405881d72f0a032cb3f8c1081972d8460881392f0a000406580612b26463c0a580350292023c1e085c127222d84608813917a2067488c877d132206bc3c683d719b63efc575885b098e1c5c76d419da18e4e44ac985c1222e46340d78fca81975e140ce40c5815e5e1406280af01620094065419da18a4e44ac985c1222a46240d78fc88197075c0008715253d031605780b103ae009400093132f0a4a7c45d80c503725e94570850115b502c60578025000202c45af87f100c230a423197850ade431c9c895930b82445c8c681af083502c6057802500c202c46088b5d05b2032c1a981a0819700940588ae1262603fa058c0af00c21a0c0588b61278212ec449889716e24f3c0068aa3033902c603083f906aa02c2057c02500c20ab405f8351015e032c0ce825315c22b9487a80b18e7a04e408d840301622784d29419d86d62b02065c2ad046502be01282ad04660094000827f0c66018415690f50d0606741bd85fd029202bc5e584a7178d02be134869d0d06032c13e83d70fe2216465d92c8804b0094156862b002d0096a4b80af004a2bb40308369001a2bf407f856b2c222b6c4a18af4804b0094057978503f201843418369001a044c07f8be10ad658445e2894317b1009601280afaf0a07e4a4b80af0ad61264093993305de036413640afa92e08f410a8aed015e2b9210ac0610d06067410a82dd0d0609a4aab419d96be06745a8423d83f2525c030823d059a08561af8214847b13143418aed15ca154456c8ac107f21a6cce4824f1126214c42e98592f7a18a411e80c735f6507c1c742cd80c20b3416ecbd11796506c0d042cd83f2018406583d710c21e94abc941b02822a5a0d0c269034109b651e814517c1044e1ac8e410225067613e8ac0826329a455c8f07167104566fa853280c309b45e08061014a0e745cf8b4b026204545cd413184da2f04030839d16960b640528b9f059a2e9c4da89b1292e2e04565814108b6114c0ce8bb080c309b45e0806106d20b745cf82f51736117409842f5859a09b45e0806106d22e040068bbf174e131428286e500022ec43748b0d15961c7407994d9176d0b761368bc100c20da400682dd173600041668ba7177e14140fc9785253d0b76296826d178201841b4800d002d01861368bc116960b341aa82dd1736000408a8b9f03ae0bd45658b812f0a018217ac26d17820b340eb8ba726260dac5df85052f0a496a08ac26d17820d541668ba7022a046c1348bbf26262b2a16ecb4b05b209b45e082cd292e2b2c5c081f92f0a032c0a08b9f164a15acd4242cd84da2f0415680bf34f20da41b58b4b15962e0413480cb1a9e) (ReplayFast.packedGroup 6 0x422c02e800100fe571c00b800d26260dc41b494bb292a035c06c8779262a3644043802f005a409401a401780ba000403f8017009a009418d97e101ee1c1ca364025a116005c03f804d00b215bc4b8855f0049016602e800100fe15fc2f0819b311e0e32026c05d000201fc1b4836b29761704a4a8195047651a200bc05d0002571c845807f002e0dc41b4836b29764c54a4a80d701b236440448087005a1c0c01ac1430d8e06b402c4017b222005a00fda3d00c9000603f8001017e014c6b280ef139a02bcd41400186e2007c000817306d6185c026908b26b615ac07f4001803e0dac1b4837100021de404d861705de0adc53782891511007e01a801f009b0ab407f401f806a2cac845803501360dac1b4837100fe0134054861732f2061c4b8939b003e066ca33828315820ca4098404d83de00d4845836900fe1e0405898f10e2a643a01ac60106d60da41b8807f00e21c943b4804d0cc6049c10e8035033625c418d94790a52256c4e0403586d618041b880710e4a1da402683690cc6049c10e93610e7e01fc04d895b018a36144b8931f01c24e6c6c8822b034e06a42b184ed048e25f42f48105081603e40a185df006a378cbb98ef901c503e69cd8247067e5aa401b97730726038e6c582170a19034e55c82b714d103161b4837100e21da4026866306d61c9403f877d06365e143218239046a03143588423085e19cca0290ec809b01340cb80d2809b0134069c37100e21c9439f807f263e0dac1b4814908f61ac411640c59cea4d1c98f404d86e201c43b4872526c21c5c300836b06d20d4403f9391018a0ab40eb804d003629bc54484a5152101365c68bf301a6013434e82b70d86236c46c92d70bd655e4568404d809a2b9a069d3ef14de299c5468bf114b503161b880710ed21c949b081931d7e01fc1b49391287a066c8b6836b2c6a3d94bb994e31e7603142bc81dd027a08acbb5853d046a08dc3638a9909bd03162f6990f01c615f436340718e7e01c4000877480ff0dd403f81d503b2068c0c680c52b225154a4b930b2fee15ba062c18d034601fc0e881e52e36034c516866f0a920312069c18d00fe18b4057c56b018901fe0c68375293e67dc26b95910c5901e6133826914bd019612385090afa2cd479b9067212250ec76340278c0e019405795292b72009c16f853106ce2312013c0af30960474adc952900f201b40328607099a009c1c2810d2b761784c57970c804f02bcc258027000200b4a94835106e60d9c06c818f081203d403f8b1c815f01e43038065004e08640ca84291d4267f41b9812302421b5403297e1203101e603286072d0a078427d8065004e181c0b495b92fe21c34238807880cb009c0008576804f00040138575004e01b4303877f00ca02bc06980b900a64bf4c01883b090a1b6480c40d3804e4bf443680d30c0e02bc0ca40d3804e00042ba40af804e4bf40c280d3015d02de05b8204815f009c30395b90002046200dc3fd013609dc00d9aaa80cb13ec013c027024a02bc01985930af2181c00084ff00ca080407c8b43070a0dbc17681990c022d1c2ed872b15721b9cae04199813642c4425862e824b02bc000802700ca063a07cc373274607ea057c6070efe00040578b13163a2d1c534805b09ee2ae407c8b06815f00042c5860700da147428f877f031e03e419a8351015e049448292d702ab592cc738a8909362a42092d69134ea2d72057c6070efe0004019806d031e03e4a94851d0a3e0c7c2c980af156230945ba8c0902aa049439e848d18b2323c419418f8b16063c5f28b0105622ac20c7c35d031e2f1c57082b11521063e39a9a7502f7241496b80e9ac9603a2032c0330aba000427f818f2a521754032817b18d21a4c612417b86ba18fc7868907115e1d7c6119a6f155901962ae8033031e29bc2ae8033031e00040bd8064831f181c1b3818e82f700cc2ae800109fe162c4a48c6917ca309438e94d918c60664b258f4b1066316440f80f302f506663038351031f0e140c794ad03f505562ae82850eee18e40f64125aa26592c0bc8351070a0cd437940f597d62c8461a8c0d152e1c8cad980ce8157302458c8a8917f66a044f7407b8156112403d81bb084d02ae58580ab01ea06c41f040f5865e104c76540ab836a06b476b4079800213ec03080792fe216642c981690cae4ac41b38a7d009e3d4a03cc06d09f60dccb4280f5024a02ac03c80fb312d049605180c32be600b4c25931e81f700c4b1a80c31ce903d6030858d034e06a480c924b016207e41ad81f5034102ae222821480f74594772841322d101b6013817500da01ec1f787ad0a46164c00192b080f7009cbb780aa80db009c0ba976f2fe202aa013c175004e1eb403684fb29e2604c2c6806100f606640fc407baede009c0ba87ad00da13ec1bf858d00f60c8c078c1250e1901ee1bf858d2a5219e4214406d82ea009c3d6837f2ede01b42c6807b20320dcc07a89cc80db0cec3b6876702ea009c3d6837f2ede01b42b1877f133a0df480c96b5170d01b60ba80270f5a0004bb7855f06fa1c7a013c0f1004e03ec80783eb07de01b207dc34106761db43b3817506fe5dbc03d851d090e169c0609559088a0aa40d58b8f0e124672078c1750a4e0facbf8802700db0df4119402782ea009c29383eb2fe20184784837f09f65dbc857806d06e6)))) (q (q (ReplayFast.packedGroup 6 0xcec2bc829f0abe049c02b8cc72ef634ba02bc00706765334bf0837f1ac9014e00f86990cfa026ccea837300c2157c02b4051a8ea1a640218a96807b1a6458e89491521007e00b803d003e025c1ae9a27120a4b5c34c8154807b005c00f809706ba001c5898b1d314e241496b8a6900b63dec55c8129160d007e00b835d000e51d434c8b21003e145401e9307271a2d7c617833b1dbe05c2024c9d1185500f6a3a8854803f005c0ec801e80772c4ccb18a7e803f009c077803c8027034c2ad8a688013139c59c4007800e0024057801f0242004c03282d700fe099c044803b012e01c406280492ac500ee04480a901e60294bd180c4802701942bc803b00fe15840868013075a025c0bc808901524f7424880a4809320dc9c1883310f24d4403880970152044ca6d401f801202b40a1835900fe5edc40092d72c960192004c009155a1a6423c40098e5600241ae89e5120a4b5c00f86010c1629a40a780e8803f0d744f28907115e00240039475152e025c548934b151100261ae86850e5627944848907120a232445792d700121c6c00f897733a6045c2ed824705760f6c02482ed2c9625cc4b78a26803f279448292d7003e0126b2585d4803f182c300801f33122ae4afe8b3880872524590401f93ca242440295790e56333c589401b98662c8446a8a9680270194086807f00e205fc1d64009980e031458c99891511001e00380510036038c004837f0b360fa494480430702026c18d8101256a09240ea82cf252e059425792ad0796102c9258161033e3c6c073801313fe448c0c494de8027039c28640098036038c7508051000e102c00b919f0396007c029924b0a52091c0099123035e3f6cae3883100123c6c1e5893c80270c6c00b97e10336065c10c89650026130200fc01b01c60144321831b06460d1407897e12bba086200dc01b000e01443bf812700ba01ac01a80130a7e5f842af86430636005c1a283710d3e269c6b284ed061201243938d03086202e4c22828706ba02b200dc00700a21dfc0938183030a01740358035002614fcbf084010abe0c6c00b8053032e14a407a80f90036185c3488443074a1f0c2eb85d1018d006e003805d00a603d407c8051024e5f840cb8d130efe01ac01a8013032625f4294853f0abe190c00b8727041a006c189990f138254ec00f9a5881eb001c093805d0326014c028806b006a004cbf0855f06360d9ca3c990f138254ec2588144803701740298007024e065c05c80512fc20c6c30b836728f2006c55640c7a97205bc0a9893b073215f427694a304ee4dbcbf58aa480d7157c00b81df12c90176035800680a3001c028805d00d70634093405d80a2005c07181a300d61142028c017000e01442af80e307a23612028c01700a2172a003c01700c25e142318007254602c42aa92a5006a014402e924106ba0e0404d8247098a005c0a0806108c61a0cd138ba51212242c42e87a304c205841ef8759148e292c5f080c72b050176bc2801700c2118c00380b1254a01441bc835d24bd014601a8017002625c2003c01700c2118cbc28683000e09fc0d1918f00a251a488c81af03624a947e6925f017206a401a82a505420d9c1b885291e1e13bc2768daf0bfe490404c966b03ce09d405880d507ee6022028c11f0a764a92003c1a3002e03d403081eb2f0a463c02881cb039a02e49a3819b07a2026c82191191b0a4a7c30b810b006a68f42848505302a017427681730f92167c15c80072519047e07192a481eb005c2af80e3233e0f446c294951fb606bc0cd912280bb005c03081eb2f0a463c05c819b07a2093404d9119253e68f453281b100ba2b3c4048a5880a3047c02894688193115c2cf83f70d06214c42e88c9083a113436280c933a5013e02781448003000407a40ab800202aa089c0010225061e00081f082bf00040af4181800218f20bec0010c2105ce0008a8a820f000408341038002040a0a4c0010b21051600082128287000418c41418002162a09ec001049504c60008180824f0004c46410980020422092c001309d048e00089548243000453e411d80025eca08dc001283904660008a54821b000462c40ff8002294207cc00106dd03de0008be281df00042bb40e3800215ca062c001181102fe0008b74815f000463440ad80022c02054c001184902960008c62811300045f2407f80022ac2038c001186901960008b4680bb000456e405980026234287817904c64b1a028c0013585013602686f5033620ea026c18d034622c200bc00110fa01341768c4906ba2c9cca58017142a13c454e404d96c2000454e8c491422285443e8017164e6a04aa28bd0806b00042ba40298e86020c19e40179876000400b8c490d322c9c4a48a9c804b05fcd454017851e005c5b08025041231045e88a9d005218345764029800223cc6244025800210f200bc01516550036165846b29ee1652000c001073a003400080a5015a0b8401284c5292e0bbc014817f05b2005c45b8bc5106e0fec3ea814127064caa014c993092e2d42012c001014a02b47b995b3001a141c170806f00520a5c2b7949f2a0a035431d811b028a18d441e401782fa099c35d400d800200a40568b2a8003017403f8001001a02fc1b4836b29760364319802d00a24d5c0ca400d802e2cac00b908b001a4c4c1b8877900e21804392821c802f) (q (ReplayFast.packedGroup 6 0x17ca4c82630a1d007e0068017155a274c544401994de0b54003800d02be4e3448292d7121221744298a6f14fe0064030812702f2016402f4019800e005c4708a9100522a24bd48aa080270034ac28ca6801b001c00980190a56001c009801900960034b9a830f003e008c03f80610d1602942d88695053202b40a4808904ca4da41fb87b08047001c17d82c50e4a012c147874303721dcc0f488410409007e003801900260b14392828f1f8a007c3a1833d0ee6146c42084f307c9007e003801300320b140448609002e0314025800d2e6a0c3c052828f017e02a4280854f04220bcc0564019801a0482009c007003202a4009806700ca01fc086800d017e031409e81030522157c05d820902f20294d1a8a23023620d44199425191e12ac9684013803202a4083810d000e003405f80af0e620194194872105aa01fc34485af023203fc2068dfd1452205c40986010c3218143fe881b25f202941de820f05fa0be4091801304fe099c62981110fce402cd2181e3057e0e2404c96b68033043400c800d017e01fc03280af081a204c40d83ba80330434032807f003212340624019800e01bc00680bf0e7a131439082d50b5e233c4739683284a20cc409957319c2180419187790c0e132c1c2401380ca544c03f400d818a001c00980a9001a0184044807f003202942d883b70d42005405794db32f621ea00cc019002e001c0068061003e04341cd874f03b201fc03281070af610e445592f900de00acd6b912c803f001c037838a8033001c00980a90112003403094f5021a0a3c7fc80a50e9e0b2c23085952ed25cd42ee401381120034030801f0ea2025c00b817d0206006401180a50d4216c403f868b08aa01941fb8fe732f6228441a80128047001c1478223074e0b2c21697693109006600384ff347a0cf40574013b5ae1612006c007003e0a442af8401001a12f40bc80891c86019401185ad04de004c0e486ed0386087c0564013800e007c009800d097a00642af80230b5a100427c839700de019416b80af098a0a447218089030a05e438d877f05da03fc8b6807f04ce544c41a8833106e509440287d725a204341d2870f0f86144c21686ab015a050c052960b1d660d64acc9537056a071ca2e83b502a2124c4f14023803e00340cb84bc8033001c00f800d328e12f401a81970c4d00360038013003e126408480a9093e1284382848b0dfa02bc2af8089001a02946e483b7107a5e7c300810d080e0064017851301b2050c7e081c509f50066003855f090600643138034801b001c148829501be08a40068046803f001c00a80af0e3601bc038848f00ca04f416b838b011264d40524013802a001e00980c5002601fc133801f0b7e041c058803d00e2019401380a90d02123401180a5000e1fec419896104f2592ca8980ad05660d440bc86b30b6e19a4b148355017d001e009806500fe009c054801f091a008c05282670b7e041c16b87210d0216bc08c80070ea6211440a8edb2ae60bac67080bf0c02184c30a8baf2bfa690c05687f925f265b201ec0130079009e009802700e200f6098801e804f004c058801300fe004c01380bf06aa025c00b808908be0504b1e8185030605e400f8681268620d440288c9325e02b435f801f0b7e004c30082270249009eb1e81790026007c34085bf023203fc003875305da019406282d70e4601fc083826714460d340958835106650943fe88150b8a09e4d218ce10c26521200fc0130162043400f80c500ca1c8c16b800701da029434897e70c02009c0548aa70111009e00980b100ca001c0868691003e5f9c30080c50e4a5a8c03f8051002e11dc038855f09ea58f40bc8186803f004c0328013003e01fc1338007021a1c9416b9735282e029401e94fd0086031402880a9004e138ccf88833279202fa028c01301621584003810d1f8a1c943a1851510521dd2021c01300fe001c0868725002e010c559807108ee0312021c017002602a4062801305ae1c8c9f08088807b001c009810d0c720d04392803d26d6009c3bc403d8026043405880070c7203143928feb316e01fc16b8267002e4c64038855f080210c408e401f802602b4032807f03020d6434280130d3a04340588691000e475441a87fd119212dc0f998332fcd004e009801f06ba689c48292d71212232434c80430c0200ec403864d0d0a00f4544849b14d1010e009802700a21de4003401386ba010c0298ba50c02004a029c053000e1d0c1ae9a27120a4b5ca3a86510d021a1454b80570e4a2a8202bd63d2c7e1f92021c01f06ba689c48292d708be00ea009c053003e0d74d13890525ae2424464805128ea1a64003805725e213fc0ce805b0d0a2524021803b174a004c301963d030a060c113405ba8ea2a5c029855f00b5015e02994750a9a015c54b805bad1e51d454b80532c7a060c0bc818509321dfc0038743003e0d74d13890525ae01442bc8a6905ae017c11381370e4a0674c6e88b52e7a02dc882405780a60d74d13890525ae242446494750d32001c34289490d8a2e9402180d32c7a06140bc8183044e4cf430182d30bdd014e00f869900c2014cce8855512922c62029c00700a2007c1ae9a2712122324030964d0c02118c48292d710a61a6497884ff033a00ec06489eb12920aaa028c35d06e20144003801f344e242446480530566) (ReplayFast.packedGroup 6 0x412f834503b20e0c2d583f300de0b9403096d30bce005c3008f41155e2bc201fc007002600a4000825f068a07641c185ab2da6179c00b86a51201005e53f80130052076430080171e821cac5ea403d8026001c014800104be07641c185ab0322025c0214017802607643008ccf1e822b4a000c013000e000400b800e8003004c0038017000207640e08351005200f42fa800d0cee1cac0bd80a6807b00a400b8061009e000201cc0071d1e0afa01ac16909ba5eac07740178026001c01280010a9a0764037840b0502080c1f38295151e61a40608e17032e0694be8933f01c2005c01a892900ea3fec5d58f691fc243748ab8467013e4aec431814d0f820fb404080cc806b00d40ab8f29035e3fba01ac013004a001c0ec806f01c2073c3f08849007200d491d403981963e8a00bc013000e07640378281040600042a683e7151e385c14a9869267e5f440d281970816005c01c815d1e560094009800703b201bc07081cf0fc22124a4584668073004c012800708160a0410180010a9a01bc1f38a8f1c2e07640cb81a530d25f4414a933f002e0e841ee802912523fec5d58fe128661ab419593d101ee2b5c26e8046802f004c003802503b201bc01f815905c6005c4948ffb17563d8c95d912e802f0094009800705c605640ec806f01c2073c3f08849002e474401ac025000e68ba00bd0ef035e3e02000c013000e00940ec806f00021584140820307ce0a5454798691c2e0694be8933f1f8603845da85e9170a400c8f380d10e0100060038013001e01840008013000e076416489e7058607041a88029001a43d4a2480170bea66b400d8909004f01e4469401b801a018c05340178026001c00682c9058607640e083510052180400b801b004e035200ec00d05de0b8400b8f0d0d1610ca000c013000e00040ec801d0b520fcc01a81a9034e01bc01c828f074600f4cc180d9020a01340b4807c807b174c6a2401d8026001c0ec80350352069c0cd806f01361574000825b0b1a17d4077803b003a00e414782c70596146408280d90062660c1e189948073004c006855d03b218042dc8c2b1e822a5a00ec013000e0764077803b093a13142fa897d00de3bac2d084fd00c20704bce971b29460c3401c808b020a0364018802f07524094760801d1d1e40849678025001a3794380872b1412253c9be89ec803b0094003801c8073001c19880d70a320e540599657007100eec5c8012806b001c009800103b20704014806f0b560fcc01a803b007a01f40b48013000e07640e083510052035c4d98179297a4f3c00699ad121a02843c240478142333a01ec007002601bc0ec80290382000401a803b0079010e00981d9007b5a142d5403b8026001c2d583f30b4e018404b84db09ba03e401d86610cda134401e86ff0ba20c74ae9802f1eca0364860403db306036403489b28077001c26d84d9028e168c12e85ff0e4e19941858674806b001c00981d9000216ac1f985a7038200a4037829907460d9c0a385a30cca259c01a809709b2136c39385ff0cea0a846b089b2806b004c00381d90b4e00ae00780ee8003001c00981d900de09ec14e82a3070600041a4859302d2139415740018026001c1c1806103b207041a88029005615742c7812d034e0a4c4fe813f001a66b400080a1296a008a015ce990026001c0ec8383038200ac0b18193000e19544d9402b8026001c012806f03b20a8c14e89170f9a16941c1814d04d609ec0e089fd1cea52ac3ae882d012e00449c8946f053617d48f38ebf170a193c13981cf006e1f84bb583a9101e3f0c15f870105ee08fc81582e3246d00a6003801303b202d4033860905f6005414581db03fe00a414e82a301260e0c48b8655005627f49c88e748057004c00381db000607649a38193136500a60038013004a000c0ed806f016a0b14b2b91e70ea60af400280672c0e0a2c00a82fb0c12076416082d12caa1da43b1873b0a8a036c5da9003170a42f43fa8700804f271c9c640258af2004a011c00d199e2b6a00fc41f00ee2d0a00dc00d079a315200bc2e70019004e009801b28ea0032009c0070026003400b835d1642000454b80290106012200bc007002a003400b835d0046007c1dc8b18804700341ae83b916a9007e0038017001a0d743c493830ea61cdc29782d513da27a4012817f15b604543068291041202aa00dc0130036003200cc00700de0d4438981228027006400b8013003e13ec58e8b43006a524200fc007001a005458c8ce7163a2c4c58386a51031006600980192c7a0184003800d002e2c645898a690aaa1a944e9845504ce27cc5a18029166100660038013001a05e45898a6906ba68c49e7890d2b0a55145a18015160d004e0038013002a1d4c006806f00320d7400f899732c64f3c278890d16d24e341c58b6c803f003400f8833120e551401d401f801a0d74ca98007103e205416a800d0e6e0d74983938d0d2a14ac00f82f9041e0c3c6708c4c803f001c00693070d2a14ac1ae938d2a8a1cdc40a884505aa1d4c193832517ae1c840fb8c8f2ae64b4417583d90956043c30f969d025d004e00c801f32a6004a00fc35d0019006600f8007001a0054537806f002e00644468aa512120a5415e843510ba0ffc1d98a7f0c6e018200fc00d06ba004c48292d7000e0b5c006835d14fe007c030812702f2))) (q (ReplayFast.packedGroup 6 0x9a4c93400f8002001403083f71625002e009800700020014030800d00ce025c5a18b2116322c4c3959816800b007c0018013000e00040068609038a1584140820308e20f9c1ee860109fa0a541f9803f0032064400d8b1315722ce44848905006a4f2c96b85d5291e217ccf08b1d041e1d92001c1d90025000600380130016000403781d9038a007412885f5001e0694008800d0006001c00985930e5600ac002854d001600ec12c8135004500460038013000201bc128827b038a003c061802d0146076400e81c1002e002c03080050a9a00cc2d2883b0622578c23088730b79003e0038013000201bc128801d03b2005c0e081c500c200142a6800b001e0034001893b0b2600cc54d831102d2118426084e10b7a3bdc78c85e51e15000e0038013000a000c0ec800b00de00742fa801103820d4416b8641027100463529a36801f0034009800703b201bc00e81c106a2003c41a82d70021003e009800703b201bc00e81c106a20b5c00793cf002300441a3400f8026001c03781d9001600742fa99ad0026001c486800100de003c12a828f038a01840028419081e0044469865f0b5e64045eb4011800e004c0ec806f003a002c2fa8078801f004c0038001038a01840028419081e0764037801d03820d4400585f50d2a0a5416b800d00f20d1cc938835279e2414469865f0b6264045ec4005800e000400f82510026001c002800b0b1e0a4c0098007003e000400285990666163c008800f001652544e6830506221184006804326b61ccc0244005803e007400793470026007c0ec80170bc6004c00380010016003c0ec81c10622007c3d3801708ca00841408a9f0f9a001401a92b0800b001c0098001001611845da82ed02a64acc1c992ab2492001402a4021800e007c0008250803f001c037400f800e01bc007801d8026001c005800106720cdc1c18250801f001c009800f00de076400bc007001600042fa949504a1003e003806f0026076400740118026001c2ce8250801f001c009800104a201342c789c08017001c00980010016019c001833300da08941a5800f2e325f84026400f800e004c03381d905e2000ca9482ae8017001c00981d900020714037825100160704008800f002e004c12d953f035603f401694ca802f004c0ec800b28da003e0038013000207140078013000e0004005806f04a209eca55847d038a0184027812300390046003801300de076400581c1000209440e28061089600cc487859902ea03742f889ad0316013c26182ee8017001c00980110002002c0198351038a0184027801c8023004c00381d9000201bc128800b121e166401981c500c20bcc332828f0e4e013c0ad804d2fc20aba005c00700260004037825104d6071403081d904b6164c1b880f904fe0bcc332828f00160044bf082a12efe06ac018802f012a4de4a9f85d904162a643938085002e1f340278097003e039c075893b1d8e3bb42648ee8803f04cc0728ec91da9005e0098007004a3d3c5b1806f23c6076400b9095242a59ec38087b922925d1c77040178026001c012806f23c6076401c94b71022191c8b9401180260094003837101f2002c00082f3051e09fc03782510b26112c0e281d9017a45b4b9a820700222a6400b81931ea20afc40887e3039e3cdc0208f77296e0f7c1e9903f0be6460200bc013000e0dc4000806f04a2164c0ec80f90016112c05e801115320bcc1479735040e096c1358465038a39d40bb83830122088400b80ef2fde10c429f83b10729005e0098025000e01bc22580f9017a00440ec916d05e60a3c13f825b04a209ac13d81c500c2025c07d83a9009e1dec04e9881039e5f3c0de4011802603e412d953f1cea51e49c8808d012e13b47b296650461002e009800700020bcc1478665053201bc128825b04d609ec0e28a9f2be6069407e8459005a4de4393800b20ae052c277866a8017001c00981fd00020714030806f08ca07644d98f1f1e86013c25a80970a9203142458931019e2d4a000c00106e2001c00981d90002005c0ba83dd0052023c043814d0672059c0b6800b025a4214a558061009e20fa005c013000e07641ee806106f60a8c14e825f0dee04b4037877f122e0dc40d58271030a004441f946f003e0ea401b827304fe002c18181b71d4e06d4755400b8df200840af82770ca63d8c0df800a8043001c01286a904ee090401094dd1ed5007e00f81230606105c12b401f8026001c04b82a7043613ac0b58430802f003400380130052000400b856100c201bc12f83830b420d140ec801f06ce0e8c2f8828f033606a4183965500f5007e0228013000e009c00b8029003e1584030855d21ea00f45728adb15b22bf416b894d00f2123c1bb8af105962bd2022c02732c2004c00b856100c200a40394027802600a400b855d0a9a2a5c5568a5f15121cac013403d8026001c00b856100c215742a6800104be0e0c33f868b074601145528a9714be2a24399802785ae04ecab740178026001c037800104be0e0c27e802903b216ac27f83f3032200f400b828f0596051c1d18695007e018400680270d16010c5568a5f0e66011cace956e804f00a487a80430b621ccc0248047004e23da024cccf15f9011e00083230c021c743b0404398be658457a403f800e03041224017801a00a400b803f1559005e00380130052) (q (ReplayFast.packedGroup 2 0x52342f3868b04ce002444940038002004c003800300ce003c58e40038002000c009801f000e002c2ea85f506ce0ce419b863107060a3c30e84cf0b55003e0038001001a00545838a6909ee2c4a005c00100162c740078001000a01843458a68801700341ae800a801f00040068ab90d4e003c1ae81d3120a) (ReplayFast.packedGroup 1 0x13000e00040028061001a002c001854d0aba076c5908b190baa123c149858f14d2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37672 : (runProg 6 (evenMask 217) (s37672,get4 s37672 0) p37672).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z296 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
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
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z613 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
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
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z730 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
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
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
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
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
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
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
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
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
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
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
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
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3967 := (m.poolC true [61] [1, 2] 1 0 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4175 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4183 := (m.poolC true [21, 61] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4227 := (m.poolC true [22, 47] [2] 0 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4247 := (m.poolC true [22, 61] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 61] [2] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 61] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4499 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4547 := (m.poolC true [38, 61] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4599 := (m.poolC true [42, 49] [2] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 61] [2] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 61] [2] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [2] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [22, 37, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [37, 38, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [37, 38, 50] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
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
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [5] [48, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [48, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [48, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [27] [48, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [48, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [48, 60] 0 1 (by decide))
  have Z5953 := (m.poolC false [5, 6] [48] 0 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5965 := (m.poolC false [5, 12] [48] 0 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5969 := (m.poolC false [5, 15] [48] 0 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5973 := (m.poolC false [5, 17] [48] 0 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5985 := (m.poolC false [5, 27] [48] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5993 := (m.poolC false [5, 30] [48] 0 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5997 := (m.poolC false [5, 33] [48] 0 0 (by decide))
  have Z6001 := (m.poolC false [5, 34] [48] 0 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6021 := (m.poolC false [5, 51] [48] 0 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6025 := (m.poolC false [5, 63] [48] 0 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6033 := (m.poolC false [6, 10] [48] 0 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6037 := (m.poolC false [6, 12] [48] 0 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6041 := (m.poolC false [6, 15] [48] 0 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6045 := (m.poolC false [6, 17] [48] 0 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6053 := (m.poolC false [6, 23] [48] 0 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6065 := (m.poolC false [6, 30] [48] 0 0 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6073 := (m.poolC false [6, 34] [48] 0 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6081 := (m.poolC false [6, 43] [48] 0 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6085 := (m.poolC false [6, 45] [48] 0 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6093 := (m.poolC false [6, 51] [48] 0 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6097 := (m.poolC false [6, 63] [48] 0 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6165 := (m.poolC false [9, 63] [48] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 63] [60] 0 1 (by decide))
  have Z6169 := (m.poolC false [10, 12] [48] 0 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6177 := (m.poolC false [10, 17] [48] 0 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6181 := (m.poolC false [10, 18] [48] 0 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6201 := (m.poolC false [10, 33] [48] 0 0 (by decide))
  have Z6205 := (m.poolC false [10, 34] [48] 0 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 45] [48] 0 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6221 := (m.poolC false [10, 46] [48] 0 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6225 := (m.poolC false [10, 51] [48] 0 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6229 := (m.poolC false [10, 63] [48] 0 0 (by decide))
  have Z6230 := (m.poolC false [10, 63] [48] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [48] 0 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [48] 0 0 (by decide))
  have Z6241 := (m.poolC false [12, 18] [48] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [48] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 27] [48] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [48] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 33] [48] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [48] 0 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 43] [48] 0 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6277 := (m.poolC false [12, 45] [48] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 51] [48] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [48] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [48] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 18] [48] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [48] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6305 := (m.poolC false [15, 27] [48] 0 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6308 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 33] [48] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6321 := (m.poolC false [15, 34] [48] 0 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 51] [48] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [48] 0 0 (by decide))
  have Z6346 := (m.poolC false [15, 63] [48] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [60] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [48] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6357 := (m.poolC false [17, 27] [48] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6365 := (m.poolC false [17, 30] [48] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 33] [48] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6373 := (m.poolC false [17, 34] [48] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6381 := (m.poolC false [17, 43] [48] 0 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 51] [48] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 23] [48] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6405 := (m.poolC false [18, 27] [48] 0 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6417 := (m.poolC false [18, 33] [48] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6433 := (m.poolC false [18, 45] [48] 0 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6441 := (m.poolC false [18, 51] [48] 0 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6465 := (m.poolC false [23, 34] [48] 0 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6473 := (m.poolC false [23, 43] [48] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6501 := (m.poolC false [27, 33] [48] 0 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6525 := (m.poolC false [27, 51] [48] 0 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6529 := (m.poolC false [27, 63] [48] 0 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6573 := (m.poolC false [30, 34] [48] 0 0 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6597 := (m.poolC false [30, 63] [48] 0 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6609 := (m.poolC false [33, 43] [48] 0 0 (by decide))
  have Z6621 := (m.poolC false [33, 51] [48] 0 0 (by decide))
  have Z6625 := (m.poolC false [33, 63] [48] 0 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6633 := (m.poolC false [34, 43] [48] 0 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6637 := (m.poolC false [34, 45] [48] 0 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6645 := (m.poolC false [34, 51] [48] 0 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6649 := (m.poolC false [34, 63] [48] 0 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6681 := (m.poolC false [43, 51] [48] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6685 := (m.poolC false [43, 63] [48] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6693 := (m.poolC false [45, 51] [48] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6697 := (m.poolC false [45, 63] [48] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6701 := (m.poolC false [46, 51] [48] 0 0 (by decide))
  have Z6705 := (m.poolC false [46, 63] [48] 0 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 63] [48] 0 0 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6714 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [6, 10, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 63] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 43, 63] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 63] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 43, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 45, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [27, 43, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h15 h29 h47 h62 h64 h78 h94 h96 h103 h106 h128
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u93 := (R u29 Z1447 29)
  have u30 := (R u94 Z1500 94)
  have u90 := (R u96 (R u94 (R u78 Z1538 78) 94) 96)
  have u86 := (R u96 (R u94 (R u78 Z1540 78) 94) 96)
  have u126 := (R u96 (R u94 (R u78 Z1542 78) 94) 96)
  have u32 := (R u96 Z1606 96)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u57 (R u53 (R u29 Z3123 29) 53) 57)
  have good : Claims4 f s37672 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3538,Z7075,(R u1 Z4 1)⟩,⟨Z890,(R (R Z4616 u62 62) u126 126),(R (R Z7629 u64 64) u128 128),Z890⟩,⟨(R u117 Z1905 117),(R (R (R Z5781 u62 62) u106 106) u126 126),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2666,Z6450,Z2666,Z2666⟩⟩,⟨⟨(R u68 Z165 68),Z3725,(R Z7212 u47 47),(R u68 Z165 68)⟩,⟨Z1134,(R (R Z5148 u86 86) u106 106),Z7808,Z1134⟩,⟨(R Z2078 u103 103),Z5965,(R Z2078 u103 103),(R Z2078 u103 103)⟩,⟨(R u53 Z2754 53),(R Z6678 u47 47),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R u68 Z378 68),Z3880,(R (R Z7352 u64 64) u128 128),(R u68 Z378 68)⟩,⟨Z1370,(R (R Z5312 u62 62) u126 126),Z1370,Z1370⟩,⟨Z2243,Z6142,Z2243,Z2243⟩,⟨(R u121 Z2935 121),Z6851,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u29 Z619 29),(R Z4330 u106 106),Z7469,(R u29 Z619 29)⟩,⟨(R u96 (R u94 Z1646 94) 96),(R (R (R Z5661 u62 62) u103 103) u126 126),(R u96 (R u94 Z1646 94) 96),(R u96 (R u94 Z1646 94) 96)⟩,⟨Z2472,Z6301,Z2472,Z2472⟩,⟨Z3211,Z6952,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3577,Z7123,(R u65 Z22 65)⟩,⟨Z950,Z4680,(R (R Z7677 u64 64) u128 128),Z950⟩,⟨Z1951,Z5813,Z1951,Z1951⟩,⟨Z2692,Z6500,Z2692,Z2692⟩⟩,⟨⟨(R u65 Z202 65),Z3758,(R Z7245 u47 47),(R u65 Z202 65)⟩,⟨Z1172,(R (R (R Z5181 u62 62) u86 86) u126 126),(R Z7837 u47 47),Z1172⟩,⟨(R u121 Z2128 121),Z6002,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u53 Z2818 53),(R (R (R Z6708 u47 47) u64 64) u128 128),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R u65 Z430 65),(R (R (R Z4181 u62 62) u86 86) u126 126),(R (R Z7394 u64 64) u128 128),(R u65 Z430 65)⟩,⟨Z1393,(R (R (R Z5395 u62 62) u90 90) u126 126),Z1393,Z1393⟩,⟨(R Z2289 u106 106),Z6185,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨(R u57 Z2955 57),Z6885,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z693 78),Z4488,(R (R Z7488 u64 64) u128 128),(R u78 Z693 78)⟩,⟨Z1736,Z5687,Z1736,Z1736⟩,⟨(R Z2501 u128 128),Z6334,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3331,(R (R Z6981 u64 64) u128 128),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3635,(R Z7160 u47 47),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z4714 u62 62) u126 126),(R (R Z7722 u64 64) u128 128),(R u4 Z982 4)⟩,⟨Z1974,(R (R Z5845 u62 62) u126 126),Z1974,Z1974⟩,⟨Z2714,Z6577,Z2714,Z2714⟩⟩,⟨⟨(R u78 Z269 78),Z3792,Z7276,(R u78 Z269 78)⟩,⟨(R Z1208 u32 32),(R (R Z5220 u62 62) u126 126),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2161,Z6038,Z2161,Z2161⟩,⟨(R Z2881 u64 64),Z6740,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z535,Z4238,Z7421,Z535⟩,⟨(R u96 Z1438 96),(R Z5414 u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2336,(R (R Z6229 u64 64) u128 128),Z2336,Z2336⟩,⟨(R u121 Z3027 121),Z6908,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨(R (R u15 Z728 15) u47 47),(R Z4542 u103 103),(R (R Z7538 u64 64) u128 128),(R (R u15 Z728 15) u47 47)⟩,⟨(R Z1813 u103 103),(R (R Z5707 u62 62) u126 126),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨Z2576,Z6368,Z2576,Z2576⟩,⟨Z3382,Z7017,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3688,(R Z7185 u47 47),(R u4 Z145 4)⟩,⟨Z1018,(R Z5072 u86 86),Z7787,Z1018⟩,⟨Z2039,Z5867,Z2039,Z2039⟩,⟨(R u117 Z2737 117),Z6634,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u4 Z340 4),Z3830,Z7299,(R u4 Z340 4)⟩,⟨Z1291,(R (R Z5283 u62 62) u126 126),Z1291,Z1291⟩,⟨Z2224,Z6082,Z2224,Z2224⟩,⟨(R u57 Z2914 57),Z6781,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u4 Z566 4),(R Z4278 u90 90),Z7442,(R u4 Z566 4)⟩,⟨Z1571,(R (R Z5492 u62 62) u126 126),Z1571,Z1571⟩,⟨(R u78 Z2389 78),Z6270,(R u78 Z2389 78),(R u78 Z2389 78)⟩,⟨Z3076,(R (R Z6931 u64 64) u128 128),Z3076,Z3076⟩⟩,⟨⟨(R u1 Z814 1),(R Z4576 u106 106),(R (R Z7566 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u68 Z1848 68),(R (R (R Z5750 u62 62) u103 103) u126 126),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2611,Z6406,Z2611,Z2611⟩,⟨Z3472,Z7038,Z3472,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3543,(R Z7079 u47 47),(R u1 Z8 1)⟩,⟨(R Z914 u90 90),(R (R Z4643 u62 62) u126 126),Z7641,(R Z914 u90 90)⟩,⟨(R Z1919 u103 103),(R (R (R Z5788 u62 62) u106 106) u126 126),(R Z1919 u103 103),(R Z1919 u103 103)⟩,⟨Z2670,Z6473,Z2670,Z2670⟩⟩,⟨⟨(R u68 Z169 68),Z3730,Z7223,(R u68 Z169 68)⟩,⟨Z1151,(R (R (R (R Z5155 u62 62) u86 86) u106 106) u126 126),(R (R (R Z7816 u47 47) u64 64) u128 128),Z1151⟩,⟨Z2082,Z5973,Z2082,Z2082⟩,⟨(R u53 Z2760 53),(R (R Z6686 u64 64) u128 128),(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u1 Z389 1),Z3884,Z7366,(R u1 Z389 1)⟩,⟨Z1377,(R (R Z5352 u90 90) u103 103),Z1377,Z1377⟩,⟨Z2259,(R Z6158 u47 47),Z2259,Z2259⟩,⟨(R u121 Z2939 121),(R (R Z6862 u64 64) u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u78 Z679 78),Z4344,Z7474,(R u78 Z679 78)⟩,⟨(R u1 Z1668 1),(R Z5665 u106 106),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2479 u47 47) u64 64),Z6306,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,⟨(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R Z6958 u64 64) u128 128),(R (R (R Z3235 u47 47) u61 61) u64 64),(R (R (R Z3235 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3583,Z7137,(R u65 Z26 65)⟩,⟨Z958,(R (R Z4686 u62 62) u126 126),(R (R (R Z7686 u47 47) u64 64) u128 128),Z958⟩,⟨Z1961,(R (R Z5821 u62 62) u126 126),Z1961,Z1961⟩,⟨Z2698,Z6506,Z2698,Z2698⟩⟩,⟨⟨(R u65 Z212 65),Z3763,Z7259,(R u65 Z212 65)⟩,⟨Z1177,(R (R (R Z5188 u62 62) u86 86) u126 126),(R Z7843 u47 47),Z1177⟩,⟨Z2143,Z6013,Z2143,Z2143⟩,⟨(R u53 Z2822 53),Z6715,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z450,(R Z4190 u90 90),Z7400,Z450⟩,⟨Z1398,(R Z5402 u90 90),Z1398,Z1398⟩,⟨Z2293,Z6201,Z2293,Z2293⟩,⟨Z2999,Z6890,Z2999,Z2999⟩⟩,⟨⟨(R u94 (R u78 Z698 78) 94),Z4496,Z7497,(R u94 (R u78 Z698 78) 94)⟩,⟨(R Z1760 u106 106),Z5692,(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨(R Z2505 u128 128),Z6342,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3351,(R (R Z6991 u64 64) u128 128),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3647,(R Z7167 u47 47),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z989 4),(R (R Z4722 u62 62) u126 126),(R (R Z7729 u64 64) u128 128),(R u4 Z989 4)⟩,⟨Z1990,(R (R Z5852 u62 62) u126 126),Z1990,Z1990⟩,⟨Z2718,Z6594,Z2718,Z2718⟩⟩,⟨⟨(R u15 Z296 15),Z3800,Z7281,(R u15 Z296 15)⟩,⟨(R u96 Z1217 96),Z5253,(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨Z2198,Z6045,Z2198,Z2198⟩,⟨Z2892,Z6752,Z2892,Z2892⟩⟩,⟨⟨(R Z544 u79 79),Z4244,Z7426,(R Z544 u79 79)⟩,⟨(R (R (R u29 Z1470 29) u30 30) u61 61),Z5447,(R (R (R u29 Z1470 29) u30 30) u61 61),(R (R (R u29 Z1470 29) u30 30) u61 61)⟩,⟨Z2346,Z6234,Z2346,Z2346⟩,⟨(R u121 Z3037 121),Z6913,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨Z758,(R (R (R Z4547 u62 62) u103 103) u126 126),Z7548,Z758⟩,⟨(R Z1817 u103 103),(R Z5728 u103 103),(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨Z2584,Z6374,Z2584,Z2584⟩,⟨Z3417,Z7022,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3692,Z7190,(R u4 Z150 4)⟩,⟨(R u53 (R u29 Z1038 29) 53),(R (R (R (R Z5086 u62 62) u86 86) u90 90) u126 126),(R (R Z7793 u64 64) u128 128),(R u53 (R u29 Z1038 29) 53)⟩,⟨Z2052,(R (R Z5872 u62 62) u126 126),Z2052,Z2052⟩,⟨(R u117 Z2741 117),Z6645,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u4 Z347 4),Z3839,(R Z7304 u47 47),(R u4 Z347 4)⟩,⟨Z1312,Z5293,Z1312,Z1312⟩,⟨Z2230,Z6093,Z2230,Z2230⟩,⟨(R u57 Z2920 57),Z6786,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u68 Z581 68),(R Z4298 u90 90),Z7455,(R u68 Z581 68)⟩,⟨(R u96 Z1586 96),(R (R Z5497 u62 62) u126 126),(R u96 Z1586 96),(R u96 Z1586 96)⟩,⟨Z2433,Z6278,Z2433,Z2433⟩,⟨Z3092,Z6935,Z3092,Z3092⟩⟩,⟨⟨(R u65 Z845 65),(R (R (R Z4581 u62 62) u106 106) u126 126),(R (R Z7577 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u68 Z1857 68),(R (R (R Z5759 u62 62) u106 106) u126 126),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2635,Z6418,Z2635,Z2635⟩,⟨Z3488,(R (R Z7052 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3550,Z7091,(R u1 Z12 1)⟩,⟨Z935,(R (R Z4665 u62 62) u126 126),(R Z7657 u47 47),Z935⟩,⟨Z1935,(R (R Z5800 u62 62) u126 126),Z1935,Z1935⟩,⟨Z2677,(R Z6481 u47 47),Z2677,Z2677⟩⟩,⟨⟨(R u68 Z173 68),Z3737,Z7229,(R u68 Z173 68)⟩,⟨Z1158,(R (R (R Z5163 u62 62) u86 86) u126 126),(R (R Z7826 u64 64) u128 128),Z1158⟩,⟨(R u57 Z2091 57),Z5981,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u117 Z2785 117),Z6693,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u1 Z398 1),Z3914,(R (R Z7376 u64 64) u128 128),(R u1 Z398 1)⟩,⟨Z1384,(R (R Z5366 u90 90) u103 103),Z1384,Z1384⟩,⟨Z2268,Z6169,Z2268,Z2268⟩,⟨(R u121 Z2943 121),Z6874,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u78 Z683 78),Z4358,Z7479,(R u78 Z683 78)⟩,⟨(R u65 Z1698 65),(R (R (R Z5670 u62 62) u106 106) u126 126),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2484,Z6320,Z2484,Z2484⟩,⟨(R Z3258 u128 128),Z6969,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3591,Z7143,(R u65 Z30 65)⟩,⟨Z967,Z4698,(R Z7702 u47 47),Z967⟩,⟨Z1965,(R (R Z5833 u62 62) u126 126),Z1965,Z1965⟩,⟨Z2703,Z6517,Z2703,Z2703⟩⟩,⟨⟨(R u65 Z219 65),Z3780,Z7263,(R u65 Z219 65)⟩,⟨Z1181,(R (R (R Z5192 u62 62) u86 86) u126 126),(R (R (R Z7850 u47 47) u64 64) u128 128),Z1181⟩,⟨Z2149,Z6022,Z2149,Z2149⟩,⟨(R u117 Z2843 117),Z6722,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z464,(R Z4212 u103 103),Z7405,Z464⟩,⟨Z1418,(R (R (R Z5406 u62 62) u90 90) u126 126),Z1418,Z1418⟩,⟨(R (R Z2318 u47 47) u61 61),Z6213,(R (R Z2318 u47 47) u61 61),(R (R Z2318 u47 47) u61 61)⟩,⟨(R u57 Z3003 57),Z6899,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u15 Z708 15),(R (R Z4505 u62 62) u126 126),Z7510,(R u15 Z708 15)⟩,⟨(R Z1764 u106 106),(R (R Z5696 u62 62) u126 126),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6349,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3357,Z7004,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3674,Z7173,(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4729 u62 62) u126 126),Z7772,(R u68 Z1004 68)⟩,⟨(R Z2003 u47 47),(R (R Z5858 u62 62) u126 126),(R Z2003 u47 47),(R Z2003 u47 47)⟩,⟨(R u53 Z2725 53),Z6602,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R Z328 u79 79),Z3806,(R Z7287 u47 47),(R Z328 u79 79)⟩,⟨(R Z1231 u86 86),(R Z5261 u103 103),(R Z1231 u86 86),(R Z1231 u86 86)⟩,⟨(R Z2215 u47 47),Z6057,(R Z2215 u47 47),(R Z2215 u47 47)⟩,⟨Z2901,(R (R Z6763 u64 64) u128 128),Z2901,Z2901⟩⟩,⟨⟨(R u4 Z551 4),(R (R Z4248 u62 62) u126 126),Z7432,(R u4 Z551 4)⟩,⟨Z1553,(R (R (R Z5462 u62 62) u103 103) u126 126),Z1553,Z1553⟩,⟨Z2350,Z6245,Z2350,Z2350⟩,⟨(R u121 Z3041 121),Z6920,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u96 (R u78 Z796 78) 96),(R Z4558 u106 106),(R (R Z7556 u64 64) u128 128),(R u96 (R u78 Z796 78) 96)⟩,⟨(R u4 Z1827 4),(R (R (R Z5736 u62 62) u103 103) u126 126),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2600,Z6386,Z2600,Z2600⟩,⟨Z3424,(R Z7028 u47 47),Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3712,Z7195,(R u4 Z157 4)⟩,⟨(R u117 Z1065 117),(R (R Z5127 u86 86) u103 103),Z7797,(R u117 Z1065 117)⟩,⟨Z2067,Z5910,Z2067,Z2067⟩,⟨(R u117 Z2745 117),Z6654,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u68 Z361 68),Z3859,(R (R Z7319 u64 64) u128 128),(R u68 Z361 68)⟩,⟨Z1347,(R (R Z5301 u62 62) u126 126),Z1347,Z1347⟩,⟨Z2235,(R (R Z6100 u64 64) u128 128),Z2235,Z2235⟩,⟨(R u57 Z2927 57),(R Z6790 u47 47),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z589 68),(R (R (R Z4306 u62 62) u90 90) u126 126),(R (R Z7460 u64 64) u128 128),(R u68 Z589 68)⟩,⟨(R u96 (R u94 Z1633 94) 96),(R (R Z5506 u62 62) u126 126),(R u96 (R u94 Z1633 94) 96),(R u96 (R u94 Z1633 94) 96)⟩,⟨(R Z2450 u79 79),(R (R Z6289 u64 64) u128 128),(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨(R Z3099 u128 128),Z6941,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z859,Z4599,Z7601,Z859⟩,⟨(R u68 Z1863 68),(R Z5770 u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2649,Z6433,Z2649,Z2649⟩,⟨Z3495,Z7062,Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3570,Z7107,(R u1 Z16 1)⟩,⟨Z942,Z4671,(R (R Z7666 u64 64) u128 128),Z942⟩,⟨Z1944,Z5807,Z1944,Z1944⟩,⟨Z2681,(R (R Z6489 u64 64) u128 128),Z2681,Z2681⟩⟩,⟨⟨(R u1 Z180 1),Z3743,(R (R Z7237 u64 64) u128 128),(R u1 Z180 1)⟩,⟨Z1165,(R Z5173 u86 86),(R (R Z7832 u64 64) u128 128),Z1165⟩,⟨(R u121 Z2121 121),Z5993,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u53 Z2808 53),(R (R Z6700 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4143 u86 86),(R (R Z7387 u64 64) u128 128),(R u65 Z422 65)⟩,⟨Z1389,(R (R (R (R Z5380 u62 62) u90 90) u106 106) u126 126),Z1389,Z1389⟩,⟨Z2276,Z6177,Z2276,Z2276⟩,⟨(R u57 Z2948 57),(R Z6881 u47 47),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z687 78),(R (R Z4364 u62 62) u126 126),Z7484,(R u78 Z687 78)⟩,⟨Z1726,Z5677,Z1726,Z1726⟩,⟨Z2491,Z6326,Z2491,Z2491⟩,⟨Z3263,Z6976,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3596,Z7154,(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R Z4703 u62 62) u126 126),(R Z7715 u47 47),(R u4 Z973 4)⟩,⟨Z1969,Z5839,Z1969,Z1969⟩,⟨Z2707,Z6526,Z2707,Z2707⟩⟩,⟨⟨(R Z250 u14 14),Z3786,(R (R Z7271 u64 64) u128 128),(R Z250 u14 14)⟩,⟨Z1189,(R (R (R Z5206 u62 62) u90 90) u126 126),Z1189,Z1189⟩,⟨Z2157,Z6030,Z2157,Z2157⟩,⟨Z2859,(R Z6728 u47 47),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z512 15),Z4227,Z7412,(R u15 Z512 15)⟩,⟨(R u96 Z1426 96),(R (R (R Z5410 u62 62) u90 90) u126 126),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨Z2322,(R Z6222 u47 47),Z2322,Z2322⟩,⟨(R u57 Z3013 57),Z6903,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u15 Z716 15),(R Z4520 u103 103),(R (R Z7521 u64 64) u128 128),(R u15 Z716 15)⟩,⟨Z1787,Z5701,Z1787,Z1787⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6357,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3375,(R (R Z7008 u64 64) u128 128),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3682,Z7180,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1012 68),(R (R Z5063 u86 86) u106 106),(R (R Z7781 u64 64) u128 128),(R u68 Z1012 68)⟩,⟨Z2034,(R (R Z5862 u62 62) u126 126),Z2034,Z2034⟩,⟨(R u53 Z2731 53),(R (R Z6626 u64 64) u128 128),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z333 u79 79) u103 103),Z3826,(R (R Z7292 u64 64) u128 128),(R (R Z333 u79 79) u103 103)⟩,⟨(R u57 (R u29 Z1248 29) 57),(R (R (R Z5266 u62 62) u103 103) u126 126),(R u57 (R u29 Z1248 29) 57),(R u57 (R u29 Z1248 29) 57)⟩,⟨Z2220,Z6074,Z2220,Z2220⟩,⟨Z2908,Z6775,Z2908,Z2908⟩⟩,⟨⟨(R u4 Z560 4),(R Z4256 u90 90),Z7438,(R u4 Z560 4)⟩,⟨(R u29 (R u15 Z1567 15) 29),Z5477,(R u29 (R u15 Z1567 15) 29),(R u29 (R u15 Z1567 15) 29)⟩,⟨(R (R Z2372 u14 14) u62 62),Z6258,(R (R Z2372 u14 14) u62 62),(R (R Z2372 u14 14) u62 62)⟩,⟨Z3072,Z6926,Z3072,Z3072⟩⟩,⟨⟨(R u96 (R u78 Z800 78) 96),(R Z4567 u106 106),(R Z7561 u47 47),(R u96 (R u78 Z800 78) 96)⟩,⟨(R u4 Z1834 4),(R (R (R Z5745 u62 62) u103 103) u126 126),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2607,(R (R Z6398 u64 64) u128 128),Z2607,Z2607⟩,⟨Z3467,(R Z7034 u47 47),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3719,(R Z7199 u47 47),(R u68 Z161 68)⟩,⟨(R Z1098 u30 30),(R (R (R Z5136 u62 62) u86 86) u126 126),(R (R Z7802 u64 64) u128 128),(R Z1098 u30 30)⟩,⟨Z2072,Z5954,Z2072,Z2072⟩,⟨(R u117 Z2750 117),(R (R Z6670 u64 64) u128 128),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R u68 Z371 68),Z3863,(R Z7340 u47 47),(R u68 Z371 68)⟩,⟨Z1363,(R (R Z5308 u62 62) u126 126),Z1363,Z1363⟩,⟨Z2239,Z6122,Z2239,Z2239⟩,⟨(R u121 Z2931 121),Z6823,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z599,(R Z4311 u90 90),Z7464,Z599⟩,⟨(R u96 Z1638 96),(R Z5656 u103 103),(R u96 Z1638 96),(R u96 Z1638 96)⟩,⟨Z2454,Z6294,Z2454,Z2454⟩,⟨(R Z3103 u128 128),(R (R Z6945 u64 64) u128 128),(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z885,Z4608,(R (R Z7617 u64 64) u128 128),Z885⟩,⟨(R u53 Z1879 53),(R Z5776 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2661,Z6442,Z2661,Z2661⟩,⟨Z3527,Z7069,Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3539,Z7076,(R u1 Z5 1)⟩,⟨Z894,Z4620,(R (R (R Z7631 u47 47) u64 64) u128 128),Z894⟩,⟨(R u117 Z1907 117),(R Z5783 u106 106),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2667,Z6462,Z2667,Z2667⟩⟩,⟨⟨(R u68 Z166 68),Z3726,(R (R Z7214 u64 64) u128 128),(R u68 Z166 68)⟩,⟨Z1135,(R (R Z5150 u86 86) u106 106),(R (R Z7811 u64 64) u128 128),Z1135⟩,⟨(R Z2079 u103 103),Z5966,(R Z2079 u103 103),(R Z2079 u103 103)⟩,⟨(R u53 Z2756 53),Z6681,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨(R u68 Z379 68),Z3881,Z7362,(R u68 Z379 68)⟩,⟨Z1372,(R Z5315 u90 90),Z1372,Z1372⟩,⟨Z2245,Z6146,Z2245,Z2245⟩,⟨(R u121 Z2936 121),Z6852,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u78 Z632 78),Z4334,(R Z7471 u47 47),(R u78 Z632 78)⟩,⟨(R u96 Z1649 96),(R Z5662 u103 103),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R (R Z2475 u47 47) u64 64),Z6302,(R (R Z2475 u47 47) u64 64),(R (R Z2475 u47 47) u64 64)⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),Z6953,(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3579,Z7124,(R u65 Z23 65)⟩,⟨Z952,Z4682,(R Z7679 u47 47),Z952⟩,⟨Z1952,(R (R Z5814 u62 62) u126 126),Z1952,Z1952⟩,⟨Z2693,Z6501,Z2693,Z2693⟩⟩,⟨⟨(R u65 Z206 65),Z3760,Z7246,(R u65 Z206 65)⟩,⟨Z1174,(R Z5182 u86 86),(R (R Z7839 u64 64) u128 128),Z1174⟩,⟨(R Z2131 u106 106),Z6006,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u53 Z2819 53),(R (R Z6709 u64 64) u128 128),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R u65 Z431 65),(R (R (R Z4182 u62 62) u86 86) u126 126),(R (R (R Z7396 u47 47) u64 64) u128 128),(R u65 Z431 65)⟩,⟨Z1394,(R Z5398 u90 90),Z1394,Z1394⟩,⟨(R Z2290 u106 106),Z6186,(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨(R u57 Z2956 57),Z6886,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u94 (R u78 Z694 78) 94),Z4490,Z7490,(R u94 (R u78 Z694 78) 94)⟩,⟨Z1741,Z5688,Z1741,Z1741⟩,⟨Z2502,(R Z6338 u47 47),Z2502,Z2502⟩,⟨Z3337,Z6986,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3637,(R (R Z7162 u64 64) u128 128),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z984 4),(R (R Z4716 u62 62) u126 126),(R Z7724 u47 47),(R u4 Z984 4)⟩,⟨Z1975,Z5846,Z1975,Z1975⟩,⟨Z2715,Z6581,Z2715,Z2715⟩⟩,⟨⟨(R Z277 u86 86),Z3793,(R (R Z7277 u64 64) u128 128),(R Z277 u86 86)⟩,⟨(R u96 Z1213 96),(R Z5247 u103 103),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2162,Z6041,Z2162,Z2162⟩,⟨Z2882,(R (R Z6747 u64 64) u128 128),Z2882,Z2882⟩⟩,⟨⟨(R Z540 u79 79),Z4240,(R (R Z7422 u64 64) u128 128),(R Z540 u79 79)⟩,⟨(R u96 Z1439 96),(R (R (R Z5415 u62 62) u90 90) u126 126),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2342,(R (R Z6230 u64 64) u128 128),Z2342,Z2342⟩,⟨(R u121 Z3028 121),Z6909,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R (R u15 Z729 15) u47 47),(R Z4544 u103 103),Z7542,(R (R u15 Z729 15) u47 47)⟩,⟨(R Z1814 u103 103),(R (R Z5710 u103 103) u106 106),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨Z2581,Z6369,Z2581,Z2581⟩,⟨Z3412,Z7018,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3689,Z7186,(R u4 Z146 4)⟩,⟨Z1023,(R (R Z5076 u86 86) u90 90),(R Z7788 u47 47),Z1023⟩,⟨Z2044,(R (R Z5868 u62 62) u126 126),Z2044,Z2044⟩,⟨(R u117 Z2738 117),Z6637,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u4 Z341 4),Z3833,Z7301,(R u4 Z341 4)⟩,⟨Z1302,Z5288,Z1302,Z1302⟩,⟨Z2225,Z6085,Z2225,Z2225⟩,⟨(R u57 Z2916 57),Z6782,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u68 Z574 68),(R Z4286 u90 90),(R (R Z7443 u64 64) u128 128),(R u68 Z574 68)⟩,⟨(R u15 Z1572 15),Z5493,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨(R (R Z2395 u106 106) u126 126),Z6273,(R (R Z2395 u106 106) u126 126),(R (R Z2395 u106 106) u126 126)⟩,⟨Z3086,Z6932,Z3086,Z3086⟩⟩,⟨⟨Z833,(R Z4578 u106 106),Z7567,Z833⟩,⟨(R u68 Z1851 68),(R Z5751 u103 103),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2613,Z6414,Z2613,Z2613⟩,⟨Z3473,Z7042,Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3546,(R (R Z7081 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R (R Z915 u86 86) u90 90),(R (R Z4644 u62 62) u126 126),(R (R Z7642 u64 64) u128 128),(R (R Z915 u86 86) u90 90)⟩,⟨Z1924,Z5792,Z1924,Z1924⟩,⟨Z2671,Z6474,Z2671,Z2671⟩⟩,⟨⟨(R u68 Z170 68),Z3732,(R Z7224 u47 47),(R u68 Z170 68)⟩,⟨Z1153,(R (R Z5156 u86 86) u106 106),(R (R Z7817 u64 64) u128 128),Z1153⟩,⟨Z2083,Z5974,Z2083,Z2083⟩,⟨(R u53 Z2763 53),(R Z6689 u47 47),(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u1 Z392 1),Z3885,(R Z7367 u47 47),(R u1 Z392 1)⟩,⟨Z1378,(R Z5356 u90 90),Z1378,Z1378⟩,⟨Z2264,(R (R Z6165 u64 64) u128 128),Z2264,Z2264⟩,⟨(R u121 Z2940 121),(R Z6866 u47 47),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u78 Z680 78),Z4350,Z7475,(R u78 Z680 78)⟩,⟨(R u65 Z1689 65),(R Z5666 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2480 u64 64),Z6308,(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨(R (R Z3237 u47 47) u61 61),Z6964,(R (R Z3237 u47 47) u61 61),(R (R Z3237 u47 47) u61 61)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3585,Z7140,(R u65 Z27 65)⟩,⟨Z961,(R (R Z4688 u62 62) u126 126),(R (R Z7687 u64 64) u128 128),Z961⟩,⟨Z1962,(R (R Z5826 u62 62) u126 126),Z1962,Z1962⟩,⟨Z2699,Z6510,Z2699,Z2699⟩⟩,⟨⟨(R u65 Z213 65),Z3775,Z7260,(R u65 Z213 65)⟩,⟨Z1178,(R Z5189 u86 86),(R (R Z7845 u64 64) u128 128),Z1178⟩,⟨Z2145,Z6014,Z2145,Z2145⟩,⟨(R u117 Z2833 117),Z6716,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z456,Z4196,Z7402,Z456⟩,⟨Z1410,(R Z5403 u90 90),Z1410,Z1410⟩,⟨(R Z2294 u106 106),Z6205,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R u57 Z3000 57),Z6895,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u78 Z700 78),Z4499,Z7499,(R u78 Z700 78)⟩,⟨Z1761,Z5693,Z1761,Z1761⟩,⟨(R Z2506 u128 128),(R (R Z6345 u64 64) u128 128),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3352,Z7001,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3649,(R (R Z7169 u64 64) u128 128),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z990 4),(R (R Z4723 u62 62) u126 126),(R (R (R Z7731 u47 47) u64 64) u128 128),(R u4 Z990 4)⟩,⟨(R Z1998 u47 47),Z5853,(R Z1998 u47 47),(R Z1998 u47 47)⟩,⟨(R u53 Z2721 53),(R (R Z6597 u64 64) u128 128),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u15 Z301 15),Z3801,(R (R Z7282 u64 64) u128 128),(R u15 Z301 15)⟩,⟨Z1218,(R (R Z5256 u62 62) u126 126),Z1218,Z1218⟩,⟨(R Z2210 u47 47),Z6050,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z2895,Z6755,Z2895,Z2895⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4245 u62 62) u126 126),Z7428,(R Z545 u79 79)⟩,⟨(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R Z5452 u62 62) u126 126),(R (R (R u29 Z1471 29) u30 30) u61 61),(R (R (R u29 Z1471 29) u30 30) u61 61)⟩,⟨Z2347,Z6237,Z2347,Z2347⟩,⟨(R u121 Z3038 121),(R Z6914 u47 47),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u15 Z765 15),(R (R (R Z4548 u62 62) u103 103) u126 126),(R Z7549 u47 47),(R u15 Z765 15)⟩,⟨Z1818,(R (R (R Z5730 u62 62) u103 103) u126 126),Z1818,Z1818⟩,⟨Z2585,Z6378,Z2585,Z2585⟩,⟨Z3418,(R Z7024 u47 47),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3696,Z7191,(R u4 Z152 4)⟩,⟨(R u53 (R u29 Z1041 29) 53),(R (R Z5092 u86 86) u106 106),(R Z7794 u47 47),(R u53 (R u29 Z1041 29) 53)⟩,⟨Z2054,Z5874,Z2054,Z2054⟩,⟨(R u117 Z2742 117),Z6646,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u4 Z351 4),Z3840,Z7305,(R u4 Z351 4)⟩,⟨(R Z1313 u30 30),Z5294,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2232,Z6094,Z2232,Z2232⟩,⟨(R u57 Z2921 57),Z6787,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4302 u90 90),Z7456,(R u68 Z583 68)⟩,⟨(R u96 Z1588 96),Z5500,(R u96 Z1588 96),(R u96 Z1588 96)⟩,⟨Z2439,(R Z6282 u47 47),Z2439,Z2439⟩,⟨Z3093,Z6937,Z3093,Z3093⟩⟩,⟨⟨(R u65 Z849 65),(R (R (R Z4582 u62 62) u106 106) u126 126),Z7584,(R u65 Z849 65)⟩,⟨(R u68 Z1859 68),(R (R (R Z5766 u62 62) u106 106) u126 126),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2639,Z6422,Z2639,Z2639⟩,⟨Z3489,Z7053,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3563,Z7093,(R u1 Z13 1)⟩,⟨Z938,(R (R Z4666 u62 62) u126 126),(R (R Z7659 u64 64) u128 128),Z938⟩,⟨Z1937,Z5801,Z1937,Z1937⟩,⟨Z2678,(R Z6482 u47 47),Z2678,Z2678⟩⟩,⟨⟨(R u68 Z174 68),Z3738,Z7231,(R u68 Z174 68)⟩,⟨Z1160,(R Z5165 u86 86),(R Z7827 u47 47),Z1160⟩,⟨(R u57 Z2093 57),Z5982,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R (R Z2805 u86 86) u126 126),Z6694,(R (R Z2805 u86 86) u126 126),(R (R Z2805 u86 86) u126 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z3966 u62 62) u126 126),(R (R Z7382 u64 64) u128 128),(R u65 Z415 65)⟩,⟨Z1386,(R (R (R (R Z5371 u62 62) u90 90) u103 103) u126 126),Z1386,Z1386⟩,⟨Z2273,Z6170,Z2273,Z2273⟩,⟨(R u121 Z2944 121),(R Z6875 u47 47),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u94 (R u78 Z684 78) 94),(R (R Z4361 u62 62) u126 126),(R Z7480 u47 47),(R u94 (R u78 Z684 78) 94)⟩,⟨(R u65 Z1700 65),(R Z5671 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2485,Z6321,Z2485,Z2485⟩,⟨(R Z3259 u128 128),(R (R Z6970 u64 64) u128 128),(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R (R Z7144 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z968,Z4700,Z7703,Z968⟩,⟨Z1966,(R (R Z5835 u62 62) u126 126),Z1966,Z1966⟩,⟨Z2704,Z6518,Z2704,Z2704⟩⟩,⟨⟨Z225,Z3782,(R (R Z7264 u64 64) u128 128),Z225⟩,⟨Z1182,(R Z5193 u90 90),(R (R Z7851 u64 64) u128 128),Z1182⟩,⟨Z2151,(R (R Z6025 u64 64) u128 128),Z2151,Z2151⟩,⟨(R u117 Z2845 117),Z6724,(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨(R Z466 u14 14),(R Z4214 u106 106),Z7407,(R Z466 u14 14)⟩,⟨(R Z1419 u32 32),(R Z5407 u90 90),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨(R (R Z2319 u47 47) u61 61),Z6217,(R (R Z2319 u47 47) u61 61),(R (R Z2319 u47 47) u61 61)⟩,⟨(R u57 Z3010 57),(R (R Z6900 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u15 Z710 15),(R (R Z4506 u62 62) u126 126),(R (R Z7511 u64 64) u128 128),(R u15 Z710 15)⟩,⟨Z1765,Z5698,Z1765,Z1765⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6350,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3359,Z7005,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3675,Z7176,(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1006 68),(R (R Z4730 u62 62) u126 126),(R Z7773 u47 47),(R u68 Z1006 68)⟩,⟨Z2030,Z5859,Z2030,Z2030⟩,⟨(R u53 Z2726 53),Z6609,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R (R Z329 u79 79) u103 103),Z3808,(R (R Z7289 u64 64) u128 128),(R (R Z329 u79 79) u103 103)⟩,⟨Z1235,(R Z5262 u103 103),Z1235,Z1235⟩,⟨Z2216,Z6065,Z2216,Z2216⟩,⟨Z2904,Z6764,Z2904,Z2904⟩⟩,⟨⟨(R u4 Z554 4),Z4250,(R (R Z7433 u64 64) u128 128),(R u4 Z554 4)⟩,⟨(R u29 Z1564 29),(R Z5464 u106 106),(R u29 Z1564 29),(R u29 Z1564 29)⟩,⟨Z2353,Z6246,Z2353,Z2353⟩,⟨Z3052,Z6921,Z3052,Z3052⟩⟩,⟨⟨(R u78 Z797 78),(R Z4562 u106 106),(R Z7558 u47 47),(R u78 Z797 78)⟩,⟨(R u4 Z1828 4),(R Z5737 u103 103),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2601,(R Z6390 u47 47),Z2601,Z2601⟩,⟨Z3430,(R (R Z7030 u64 64) u128 128),Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3713,Z7196,(R u4 Z158 4)⟩,⟨(R (R Z1070 u86 86) u93 93),(R (R Z5128 u86 86) u106 106),Z7799,(R (R Z1070 u86 86) u93 93)⟩,⟨Z2068,Z5918,Z2068,Z2068⟩,⟨(R u117 Z2747 117),Z6658,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R u68 Z365 68),Z3860,(R (R Z7331 u64 64) u128 128),(R u68 Z365 68)⟩,⟨Z1348,Z5302,Z1348,Z1348⟩,⟨Z2236,Z6106,Z2236,Z2236⟩,⟨(R u57 Z2928 57),(R (R Z6792 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z590 68),(R (R (R Z4307 u62 62) u90 90) u126 126),Z7461,(R u68 Z590 68)⟩,⟨(R u96 (R u94 Z1634 94) 96),Z5507,(R u96 (R u94 Z1634 94) 96),(R u96 (R u94 Z1634 94) 96)⟩,⟨(R (R Z2451 u79 79) u103 103),(R (R Z6290 u64 64) u128 128),(R (R Z2451 u79 79) u103 103),(R (R Z2451 u79 79) u103 103)⟩,⟨(R Z3100 u128 128),Z6942,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨Z864,Z4600,(R (R Z7604 u64 64) u128 128),Z864⟩,⟨(R u68 Z1864 68),(R (R (R Z5772 u62 62) u106 106) u126 126),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2658,Z6434,Z2658,Z2658⟩,⟨Z3498,(R Z7065 u47 47),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3572,Z7114,(R u1 Z18 1)⟩,⟨Z944,Z4674,(R Z7670 u47 47),Z944⟩,⟨Z1945,Z5808,Z1945,Z1945⟩,⟨Z2683,(R (R Z6490 u64 64) u128 128),Z2683,Z2683⟩⟩,⟨⟨(R u1 Z181 1),Z3745,Z7242,(R u1 Z181 1)⟩,⟨Z1166,(R Z5174 u86 86),Z7833,Z1166⟩,⟨(R u121 Z2123 121),Z5994,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u53 Z2809 53),(R Z6701 u47 47),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4167 u86 86),(R Z7389 u47 47),(R u65 Z424 65)⟩,⟨Z1390,(R Z5383 u90 90),Z1390,Z1390⟩,⟨Z2278,Z6178,Z2278,Z2278⟩,⟨(R u57 Z2949 57),(R (R (R Z6882 u47 47) u64 64) u128 128),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u94 (R u78 Z688 78) 94),Z4368,(R (R Z7485 u64 64) u128 128),(R u94 (R u78 Z688 78) 94)⟩,⟨Z1729,(R (R Z5678 u62 62) u126 126),Z1729,Z1729⟩,⟨Z2493,Z6329,Z2493,Z2493⟩,⟨Z3317,Z6978,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z35,Z3613,(R Z7155 u47 47),Z35⟩,⟨(R u4 Z976 4),(R (R Z4704 u62 62) u126 126),(R (R Z7717 u64 64) u128 128),(R u4 Z976 4)⟩,⟨Z1971,(R (R Z5841 u62 62) u126 126),Z1971,Z1971⟩,⟨Z2709,(R (R Z6529 u64 64) u128 128),Z2709,Z2709⟩⟩,⟨⟨(R Z253 u14 14),Z3787,Z7273,(R Z253 u14 14)⟩,⟨Z1198,(R Z5207 u90 90),Z1198,Z1198⟩,⟨Z2158,Z6033,Z2158,Z2158⟩,⟨Z2866,(R (R Z6730 u64 64) u128 128),Z2866,Z2866⟩⟩,⟨⟨Z517,Z4230,Z7415,Z517⟩,⟨(R u96 Z1427 96),(R Z5411 u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2325,(R Z6224 u47 47),Z2325,Z2325⟩,⟨(R u57 Z3014 57),Z6904,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z4536 u103 103),Z7534,(R u15 Z717 15)⟩,⟨Z1789,Z5702,Z1789,Z1789⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6358,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3376,(R Z7013 u47 47),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3683,Z7182,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5066 u86 86),Z7782,(R u68 Z1013 68)⟩,⟨Z2035,(R (R Z5864 u62 62) u126 126),Z2035,Z2035⟩,⟨(R u53 Z2732 53),(R (R Z6628 u64 64) u128 128),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z334,Z3827,Z7295,Z334⟩,⟨(R u121 Z1276 121),(R (R (R Z5275 u62 62) u106 106) u126 126),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2221,Z6077,Z2221,Z2221⟩,⟨(R Z2909 u128 128),(R (R Z6778 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩,⟨⟨(R u4 Z561 4),(R (R Z4270 u90 90) u103 103),Z7439,(R u4 Z561 4)⟩,⟨(R u29 Z1568 29),Z5478,(R u29 Z1568 29),(R u29 Z1568 29)⟩,⟨Z2376,Z6261,Z2376,Z2376⟩,⟨(R Z3073 u64 64),Z6927,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R u96 Z803 96),(R Z4568 u106 106),Z7562,(R u96 Z803 96)⟩,⟨(R u4 Z1836 4),(R Z5746 u103 103),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2608,Z6401,Z2608,Z2608⟩,⟨Z3469,(R (R (R Z7035 u47 47) u64 64) u128 128),Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3721,Z7200,(R u68 Z162 68)⟩,⟨(R Z1100 u30 30),(R (R Z5141 u86 86) u103 103),Z7804,(R Z1100 u30 30)⟩,⟨Z2073,Z5958,Z2073,Z2073⟩,⟨(R u117 Z2751 117),(R (R Z6672 u64 64) u128 128),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R u68 Z372 68),Z3866,(R (R Z7342 u64 64) u128 128),(R u68 Z372 68)⟩,⟨Z1364,Z5309,Z1364,Z1364⟩,⟨Z2240,Z6126,Z2240,Z2240⟩,⟨(R u121 Z2932 121),Z6825,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u29 (R u15 Z611 15) 29),Z4322,(R Z7465 u47 47),(R u29 (R u15 Z611 15) 29)⟩,⟨(R u96 Z1640 96),(R Z5657 u103 103),(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨Z2465,Z6297,Z2465,Z2465⟩,⟨(R Z3104 u128 128),Z6946,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨Z887,Z4610,(R Z7620 u47 47),Z887⟩,⟨(R u53 Z1885 53),(R (R (R Z5777 u62 62) u106 106) u126 126),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2662,(R (R Z6446 u64 64) u128 128),Z2662,Z2662⟩,⟨Z3530,Z7070,Z3530,Z3530⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3540,Z7077,(R u1 Z6 1)⟩,⟨(R (R Z911 u86 86) u90 90),(R (R Z4641 u62 62) u126 126),(R (R Z7632 u64 64) u128 128),(R (R Z911 u86 86) u90 90)⟩,⟨(R u117 Z1914 117),(R (R (R Z5784 u62 62) u106 106) u126 126),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2668,Z6465,Z2668,Z2668⟩⟩,⟨⟨(R u68 Z167 68),Z3727,Z7216,(R u68 Z167 68)⟩,⟨Z1137,(R (R Z5153 u86 86) u106 106),(R Z7812 u47 47),Z1137⟩,⟨(R Z2080 u103 103),Z5969,(R Z2080 u103 103),(R Z2080 u103 103)⟩,⟨(R u53 Z2757 53),Z6682,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z384,Z3882,Z7364,Z384⟩,⟨Z1373,(R Z5320 u90 90),Z1373,Z1373⟩,⟨Z2248,Z6150,Z2248,Z2248⟩,⟨(R u121 Z2937 121),(R Z6853 u47 47),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R u78 Z634 78),Z4336,Z7472,(R u78 Z634 78)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z5663 u106 106),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,⟨(R Z2476 u47 47),Z6304,(R Z2476 u47 47),(R Z2476 u47 47)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6955,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3581,Z7126,(R u65 Z24 65)⟩,⟨Z954,Z4683,(R (R Z7681 u64 64) u128 128),Z954⟩,⟨Z1954,(R (R Z5816 u62 62) u126 126),Z1954,Z1954⟩,⟨Z2694,Z6502,Z2694,Z2694⟩⟩,⟨⟨(R u65 Z207 65),Z3761,(R (R Z7247 u64 64) u128 128),(R u65 Z207 65)⟩,⟨Z1175,(R (R (R Z5185 u62 62) u86 86) u126 126),(R (R (R Z7841 u47 47) u64 64) u128 128),Z1175⟩,⟨Z2137,Z6009,Z2137,Z2137⟩,⟨(R u53 Z2820 53),(R (R Z6710 u64 64) u128 128),(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z436,(R (R (R Z4183 u62 62) u86 86) u126 126),(R (R Z7397 u64 64) u128 128),Z436⟩,⟨Z1396,(R Z5399 u90 90),Z1396,Z1396⟩,⟨(R Z2291 u106 106),Z6189,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨(R u121 Z2974 121),Z6887,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u94 (R u78 Z695 78) 94),Z4491,Z7493,(R u94 (R u78 Z695 78) 94)⟩,⟨Z1744,Z5689,Z1744,Z1744⟩,⟨(R Z2503 u128 128),(R Z6340 u47 47),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3339,(R Z6989 u47 47),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3641,(R Z7164 u47 47),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z986 4),Z4719,(R (R Z7726 u64 64) u128 128),(R u4 Z986 4)⟩,⟨Z1976,(R (R Z5848 u62 62) u126 126),Z1976,Z1976⟩,⟨Z2716,Z6582,Z2716,Z2716⟩⟩,⟨⟨Z281,Z3797,Z7278,Z281⟩,⟨Z1215,Z5250,Z1215,Z1215⟩,⟨Z2189,Z6042,Z2189,Z2189⟩,⟨(R Z2883 u64 64),Z6748,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R Z541 u79 79),Z4242,Z7423,(R Z541 u79 79)⟩,⟨(R Z1444 u90 90),(R Z5416 u90 90),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨Z2344,(R (R Z6232 u64 64) u128 128),Z2344,Z2344⟩,⟨(R u121 Z3029 121),Z6910,(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R (R u15 Z730 15) u47 47),(R (R (R Z4545 u62 62) u103 103) u126 126),Z7544,(R (R u15 Z730 15) u47 47)⟩,⟨Z1815,(R (R (R (R Z5715 u62 62) u103 103) u106 106) u126 126),Z1815,Z1815⟩,⟨Z2582,Z6370,Z2582,Z2582⟩,⟨Z3413,(R Z7019 u47 47),Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3690,(R (R Z7187 u64 64) u128 128),(R u4 Z147 4)⟩,⟨(R u53 Z1027 53),(R (R (R Z5078 u86 86) u90 90) u106 106),(R (R Z7790 u64 64) u128 128),(R u53 Z1027 53)⟩,⟨Z2047,(R (R Z5869 u62 62) u126 126),Z2047,Z2047⟩,⟨(R u117 Z2739 117),Z6638,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u4 Z345 4),Z3835,Z7302,(R u4 Z345 4)⟩,⟨(R Z1310 u30 30),(R (R Z5290 u62 62) u126 126),(R Z1310 u30 30),(R Z1310 u30 30)⟩,⟨Z2226,(R Z6090 u47 47),Z2226,Z2226⟩,⟨(R u57 Z2917 57),Z6784,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z577 68),(R Z4291 u90 90),Z7453,(R u68 Z577 68)⟩,⟨(R u15 Z1573 15),Z5494,(R u15 Z1573 15),(R u15 Z1573 15)⟩,⟨Z2428,Z6274,Z2428,Z2428⟩,⟨Z3087,Z6933,Z3087,Z3087⟩⟩,⟨⟨(R u65 Z840 65),(R Z4579 u106 106),Z7574,(R u65 Z840 65)⟩,⟨(R u68 Z1853 68),(R (R (R Z5752 u62 62) u103 103) u126 126),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2623,Z6416,Z2623,Z2623⟩,⟨Z3475,Z7048,Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3547,Z7082,(R u1 Z10 1)⟩,⟨(R (R Z916 u86 86) u90 90),Z4652,Z7655,(R (R Z916 u86 86) u90 90)⟩,⟨Z1931,(R (R Z5794 u62 62) u126 126),Z1931,Z1931⟩,⟨Z2672,Z6477,Z2672,Z2672⟩⟩,⟨⟨(R u68 Z171 68),Z3733,(R (R Z7226 u64 64) u128 128),(R u68 Z171 68)⟩,⟨Z1155,(R Z5158 u86 86),(R (R Z7822 u64 64) u128 128),Z1155⟩,⟨(R u57 Z2086 57),Z5977,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u117 Z2780 117),(R Z6690 u47 47),(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨(R u1 Z395 1),Z3886,Z7368,(R u1 Z395 1)⟩,⟨Z1379,(R (R (R Z5361 u62 62) u90 90) u126 126),Z1379,Z1379⟩,⟨Z2266,(R (R Z6166 u64 64) u128 128),Z2266,Z2266⟩,⟨(R u121 Z2941 121),(R (R Z6868 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u94 (R u78 Z681 78) 94),Z4352,(R Z7476 u47 47),(R u94 (R u78 Z681 78) 94)⟩,⟨(R u65 Z1692 65),(R Z5667 u106 106),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2481,Z6317,Z2481,Z2481⟩,⟨Z3256,Z6967,Z3256,Z3256⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3586,Z7141,(R u65 Z28 65)⟩,⟨Z964,Z4694,Z7697,Z964⟩,⟨Z1963,Z5828,Z1963,Z1963⟩,⟨Z2700,Z6513,Z2700,Z2700⟩⟩,⟨⟨(R u65 Z214 65),Z3776,Z7261,(R u65 Z214 65)⟩,⟨Z1179,(R (R (R Z5190 u62 62) u86 86) u126 126),(R (R (R Z7847 u47 47) u64 64) u128 128),Z1179⟩,⟨Z2147,(R Z6018 u47 47),Z2147,Z2147⟩,⟨(R u117 Z2834 117),Z6717,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨(R Z461 u14 14),Z4206,Z7403,(R Z461 u14 14)⟩,⟨(R Z1415 u32 32),(R Z5404 u90 90),(R Z1415 u32 32),(R Z1415 u32 32)⟩,⟨Z2295,Z6206,Z2295,Z2295⟩,⟨(R u57 Z3001 57),Z6897,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R u15 Z706 15),Z4500,Z7501,(R u15 Z706 15)⟩,⟨(R Z1762 u106 106),Z5694,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2507,(R (R Z6346 u64 64) u128 128),Z2507,Z2507⟩,⟨Z3353,Z7002,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3651,(R (R (R Z7171 u47 47) u64 64) u128 128),Z88⟩,⟨(R u68 Z999 68),(R (R Z4724 u62 62) u126 126),(R (R Z7732 u64 64) u128 128),(R u68 Z999 68)⟩,⟨(R Z2001 u47 47),(R (R Z5855 u62 62) u126 126),(R Z2001 u47 47),(R Z2001 u47 47)⟩,⟨(R u53 Z2722 53),(R (R Z6598 u64 64) u128 128),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨Z304,Z3803,(R Z7284 u47 47),Z304⟩,⟨(R u96 Z1226 96),Z5257,(R u96 Z1226 96),(R u96 Z1226 96)⟩,⟨(R Z2212 u47 47),Z6053,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z2897,Z6760,Z2897,Z2897⟩⟩,⟨⟨Z546,(R (R Z4246 u62 62) u126 126),Z7430,Z546⟩,⟨(R (R (R u29 Z1472 29) u30 30) u61 61),Z5453,(R (R (R u29 Z1472 29) u30 30) u61 61),(R (R (R u29 Z1472 29) u30 30) u61 61)⟩,⟨Z2348,Z6241,Z2348,Z2348⟩,⟨(R u121 Z3039 121),(R (R Z6916 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4554 u106 106),Z7553,(R u15 Z767 15)⟩,⟨(R u4 Z1822 4),(R Z5732 u103 103),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2598,Z6381,Z2598,Z2598⟩,⟨Z3420,(R (R Z7026 u64 64) u128 128),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3707,Z7193,(R u4 Z153 4)⟩,⟨(R u53 (R u29 Z1043 29) 53),(R Z5095 u86 86),(R (R (R Z7795 u47 47) u64 64) u128 128),(R u53 (R u29 Z1043 29) 53)⟩,⟨Z2055,Z5886,Z2055,Z2055⟩,⟨(R u117 Z2743 117),(R (R Z6649 u64 64) u128 128),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u4 Z352 4),Z3854,(R (R Z7306 u64 64) u128 128),(R u4 Z352 4)⟩,⟨Z1341,(R (R Z5296 u62 62) u126 126),Z1341,Z1341⟩,⟨Z2233,(R (R Z6097 u64 64) u128 128),Z2233,Z2233⟩,⟨(R u57 Z2922 57),Z6788,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4303 u90 90),Z7457,(R u68 Z586 68)⟩,⟨Z1597,(R (R Z5501 u62 62) u126 126),Z1597,Z1597⟩,⟨(R Z2448 u103 103),(R Z6284 u47 47),(R Z2448 u103 103),(R Z2448 u103 103)⟩,⟨Z3094,Z6938,Z3094,Z3094⟩⟩,⟨⟨(R u65 Z851 65),(R (R (R Z4583 u62 62) u106 106) u126 126),Z7586,(R u65 Z851 65)⟩,⟨(R u68 Z1860 68),(R Z5768 u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2645,Z6426,Z2645,Z2645⟩,⟨Z3491,Z7056,Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3566,Z7103,(R u1 Z14 1)⟩,⟨Z940,(R (R Z4667 u62 62) u126 126),Z7660,Z940⟩,⟨Z1939,Z5802,Z1939,Z1939⟩,⟨Z2679,(R Z6484 u47 47),Z2679,Z2679⟩⟩,⟨⟨Z175,Z3739,Z7234,Z175⟩,⟨Z1161,(R Z5168 u86 86),(R (R Z7829 u64 64) u128 128),Z1161⟩,⟨(R u57 Z2095 57),Z5985,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2806,(R (R Z6697 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z3967 u62 62) u126 126),Z7383,(R u65 Z418 65)⟩,⟨Z1387,(R (R Z5376 u90 90) u106 106),Z1387,Z1387⟩,⟨Z2274,Z6173,Z2274,Z2274⟩,⟨(R u121 Z2945 121),(R (R Z6877 u64 64) u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u78 Z685 78),(R (R Z4362 u62 62) u126 126),(R (R Z7482 u64 64) u128 128),(R u78 Z685 78)⟩,⟨Z1706,Z5673,Z1706,Z1706⟩,⟨Z2487,Z6322,Z2487,Z2487⟩,⟨(R Z3260 u128 128),Z6973,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3594,(R Z7149 u47 47),(R u65 Z32 65)⟩,⟨Z969,(R (R Z4701 u62 62) u126 126),(R (R Z7704 u64 64) u128 128),Z969⟩,⟨Z1967,(R (R Z5837 u62 62) u126 126),Z1967,Z1967⟩,⟨Z2705,(R Z6524 u47 47),Z2705,Z2705⟩⟩,⟨⟨Z228,Z3783,Z7267,Z228⟩,⟨Z1183,(R (R Z5198 u90 90) u106 106),(R (R (R Z7852 u47 47) u64 64) u128 128),Z1183⟩,⟨Z2154,(R (R Z6026 u64 64) u128 128),Z2154,Z2154⟩,⟨(R u117 Z2847 117),Z6725,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z4218,(R Z7408 u47 47),(R (R Z490 u90 90) u106 106)⟩,⟨(R Z1420 u32 32),(R Z5408 u90 90),(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R Z2320 u61 61),Z6218,(R Z2320 u61 61),(R Z2320 u61 61)⟩,⟨(R u57 Z3011 57),Z6901,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u15 Z711 15),(R (R Z4507 u62 62) u126 126),Z7518,(R u15 Z711 15)⟩,⟨Z1771,Z5699,Z1771,Z1771⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6353,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3372,(R Z7006 u47 47),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3677,Z7177,(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1008 68),(R (R Z4731 u62 62) u126 126),Z7777,(R u68 Z1008 68)⟩,⟨Z2032,(R (R Z5860 u62 62) u126 126),Z2032,Z2032⟩,⟨(R u53 Z2728 53),Z6621,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R Z330 u103 103),Z3809,(R Z7290 u47 47),(R Z330 u103 103)⟩,⟨(R u57 Z1239 57),(R Z5263 u103 103),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2217,Z6069,Z2217,Z2217⟩,⟨(R Z2906 u128 128),Z6767,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4252,Z7436,(R u4 Z555 4)⟩,⟨(R u29 (R u15 Z1565 15) 29),(R (R (R Z5471 u62 62) u106 106) u126 126),(R u29 (R u15 Z1565 15) 29),(R u29 (R u15 Z1565 15) 29)⟩,⟨Z2359,Z6249,Z2359,Z2359⟩,⟨Z3061,Z6923,Z3061,Z3061⟩⟩,⟨⟨(R u96 (R u78 Z798 78) 96),(R Z4564 u106 106),Z7559,(R u96 (R u78 Z798 78) 96)⟩,⟨(R u4 Z1831 4),(R Z5740 u103 103),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2602,Z6393,Z2602,Z2602⟩,⟨Z3462,(R Z7031 u47 47),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3716,Z7197,(R u68 Z159 68)⟩,⟨Z1079,(R Z5131 u86 86),(R Z7800 u47 47),Z1079⟩,⟨Z2070,Z5934,Z2070,Z2070⟩,⟨(R u117 Z2748 117),(R Z6662 u47 47),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R u68 Z366 68),Z3861,Z7334,(R u68 Z366 68)⟩,⟨Z1349,(R (R Z5305 u62 62) u126 126),Z1349,Z1349⟩,⟨Z2237,Z6110,Z2237,Z2237⟩,⟨(R (R u57 Z2929 57) u61 61),Z6798,(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u68 Z592 68),(R (R (R Z4308 u62 62) u90 90) u126 126),Z7462,(R u68 Z592 68)⟩,⟨(R u96 (R u94 Z1635 94) 96),(R (R Z5508 u62 62) u126 126),(R u96 (R u94 Z1635 94) 96),(R u96 (R u94 Z1635 94) 96)⟩,⟨(R (R Z2452 u79 79) u103 103),(R (R Z6292 u64 64) u128 128),(R (R Z2452 u79 79) u103 103),(R (R Z2452 u79 79) u103 103)⟩,⟨(R Z3101 u128 128),(R Z6943 u47 47),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨Z879,Z4602,(R (R Z7611 u64 64) u128 128),Z879⟩,⟨Z1871,(R Z5774 u106 106),Z1871,Z1871⟩,⟨Z2659,(R Z6440 u47 47),Z2659,Z2659⟩,⟨Z3503,(R (R Z7067 u64 64) u128 128),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3574,(R (R Z7117 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z945,Z4676,Z7671,Z945⟩,⟨Z1948,(R (R Z5809 u62 62) u126 126),Z1948,Z1948⟩,⟨Z2690,(R (R Z6492 u64 64) u128 128),Z2690,Z2690⟩⟩,⟨⟨(R u1 Z182 1),Z3746,Z7243,(R u1 Z182 1)⟩,⟨Z1167,(R (R (R Z5176 u62 62) u86 86) u126 126),(R Z7834 u47 47),Z1167⟩,⟨(R u121 Z2125 121),Z5997,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u53 Z2810 53),(R (R (R Z6705 u47 47) u64 64) u128 128),(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4172 u86 86),(R (R Z7391 u64 64) u128 128),(R u65 Z427 65)⟩,⟨Z1391,(R (R (R Z5388 u62 62) u90 90) u126 126),Z1391,Z1391⟩,⟨Z2285,Z6181,Z2285,Z2285⟩,⟨(R u57 Z2950 57),(R (R Z6883 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u94 (R u78 Z690 78) 94),(R Z4472 u103 103),(R Z7486 u47 47),(R u94 (R u78 Z690 78) 94)⟩,⟨Z1734,Z5683,Z1734,Z1734⟩,⟨Z2495,Z6330,Z2495,Z2495⟩,⟨Z3319,(R Z6979 u47 47),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3620,(R (R Z7157 u64 64) u128 128),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z978 4),Z4708,Z7719,(R u4 Z978 4)⟩,⟨Z1972,Z5842,Z1972,Z1972⟩,⟨Z2710,(R (R Z6530 u64 64) u128 128),Z2710,Z2710⟩⟩,⟨⟨(R Z254 u14 14),Z3789,Z7274,(R Z254 u14 14)⟩,⟨(R Z1203 u32 32),Z5210,(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2159,Z6034,Z2159,Z2159⟩,⟨Z2878,Z6733,Z2878,Z2878⟩⟩,⟨⟨Z522,Z4234,Z7416,Z522⟩,⟨Z1429,(R Z5412 u90 90),Z1429,Z1429⟩,⟨Z2330,Z6225,Z2330,Z2330⟩,⟨(R u57 Z3015 57),Z6905,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u15 Z719 15),(R Z4538 u103 103),Z7535,(R u15 Z719 15)⟩,⟨Z1799,(R (R Z5703 u62 62) u126 126),Z1799,Z1799⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6365,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3378,(R (R Z7015 u64 64) u128 128),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3684,Z7183,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1015 68),(R Z5070 u86 86),(R Z7784 u47 47),(R u68 Z1015 68)⟩,⟨Z2036,Z5865,Z2036,Z2036⟩,⟨(R u53 Z2735 53),Z6630,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u4 Z335 4),Z3828,Z7296,(R u4 Z335 4)⟩,⟨(R u121 Z1277 121),(R Z5276 u106 106),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2222,Z6078,Z2222,Z2222⟩,⟨(R Z2910 u128 128),Z6779,(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩,⟨⟨(R u4 Z563 4),(R (R Z4273 u90 90) u106 106),Z7440,(R u4 Z563 4)⟩,⟨(R u29 (R u15 Z1569 15) 29),(R (R Z5479 u62 62) u126 126),(R u29 (R u15 Z1569 15) 29),(R u29 (R u15 Z1569 15) 29)⟩,⟨(R u78 Z2378 78),Z6265,(R u78 Z2378 78),(R u78 Z2378 78)⟩,⟨(R Z3074 u64 64),Z6928,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R u96 Z804 96),(R Z4570 u106 106),(R (R Z7563 u64 64) u128 128),(R u96 Z804 96)⟩,⟨(R u4 Z1837 4),(R (R (R Z5748 u62 62) u103 103) u126 126),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2609,Z6402,Z2609,Z2609⟩,⟨Z3470,(R (R Z7036 u64 64) u128 128),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3722,(R (R Z7201 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R Z1101 u30 30),(R (R Z5144 u86 86) u103 103),(R Z7805 u47 47),(R Z1101 u30 30)⟩,⟨Z2076,Z5961,Z2076,Z2076⟩,⟨(R u117 Z2752 117),Z6673,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R u68 Z373 68),Z3868,Z7347,(R u68 Z373 68)⟩,⟨Z1365,(R (R Z5310 u62 62) u126 126),Z1365,Z1365⟩,⟨Z2241,Z6134,Z2241,Z2241⟩,⟨(R u121 Z2933 121),(R (R Z6828 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u29 (R u15 Z613 15) 29),(R Z4326 u103 103),Z7466,(R u29 (R u15 Z613 15) 29)⟩,⟨(R u96 (R u94 Z1643 94) 96),(R Z5658 u103 103),(R u96 (R u94 Z1643 94) 96),(R u96 (R u94 Z1643 94) 96)⟩,⟨Z2467,Z6298,Z2467,Z2467⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6948,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨Z888,(R (R Z4613 u62 62) u126 126),(R (R Z7622 u64 64) u128 128),Z888⟩,⟨(R u53 Z1891 53),(R Z5779 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2663,(R (R Z6448 u64 64) u128 128),Z2663,Z2663⟩,⟨Z3531,Z7071,Z3531,Z3531⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3542,Z7078,(R u1 Z7 1)⟩,⟨(R Z913 u86 86),(R (R Z4642 u62 62) u126 126),Z7639,(R Z913 u86 86)⟩,⟨(R u117 Z1917 117),(R (R (R Z5786 u62 62) u106 106) u126 126),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2669,Z6466,Z2669,Z2669⟩⟩,⟨⟨(R u68 Z168 68),Z3729,Z7220,(R u68 Z168 68)⟩,⟨Z1146,(R (R Z5154 u86 86) u106 106),(R (R Z7814 u64 64) u128 128),Z1146⟩,⟨(R Z2081 u103 103),Z5970,(R Z2081 u103 103),(R Z2081 u103 103)⟩,⟨(R u53 Z2759 53),(R (R Z6685 u64 64) u128 128),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z387,Z3883,Z7365,Z387⟩,⟨Z1375,(R (R (R Z5325 u62 62) u90 90) u126 126),Z1375,Z1375⟩,⟨Z2254,Z6154,Z2254,Z2254⟩,⟨(R u121 Z2938 121),(R (R Z6855 u64 64) u128 128),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),Z4338,(R (R Z7473 u64 64) u128 128),(R (R Z651 u79 79) u93 93)⟩,⟨(R u1 Z1663 1),(R Z5664 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2478 u47 47) u64 64),Z6305,(R (R Z2478 u47 47) u64 64),(R (R Z2478 u47 47) u64 64)⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),Z6957,(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3582,(R (R Z7127 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z956,(R (R Z4685 u62 62) u126 126),(R (R Z7684 u64 64) u128 128),Z956⟩,⟨Z1955,Z5817,Z1955,Z1955⟩,⟨Z2697,Z6505,Z2697,Z2697⟩⟩,⟨⟨(R u65 Z208 65),Z3762,Z7257,(R u65 Z208 65)⟩,⟨Z1176,(R Z5186 u86 86),(R (R Z7842 u64 64) u128 128),Z1176⟩,⟨Z2140,Z6010,Z2140,Z2140⟩,⟨(R u53 Z2821 53),Z6714,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z440,(R (R (R Z4184 u62 62) u86 86) u126 126),Z7399,Z440⟩,⟨Z1397,(R (R (R Z5401 u62 62) u90 90) u126 126),Z1397,Z1397⟩,⟨(R Z2292 u106 106),Z6190,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R (R (R Z2998 u90 90) u106 106) u126 126),Z6889,(R (R (R Z2998 u90 90) u106 106) u126 126),(R (R (R Z2998 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u94 (R u78 Z697 78) 94),Z4494,Z7494,(R u94 (R u78 Z697 78) 94)⟩,⟨Z1750,(R (R Z5691 u62 62) u126 126),Z1750,Z1750⟩,⟨(R Z2504 u128 128),Z6341,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3341,Z6990,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3642,(R (R Z7166 u64 64) u128 128),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z987 4),(R (R Z4721 u62 62) u126 126),Z7728,(R u4 Z987 4)⟩,⟨Z1984,(R (R Z5850 u62 62) u126 126),Z1984,Z1984⟩,⟨Z2717,(R Z6592 u47 47),Z2717,Z2717⟩⟩,⟨⟨(R u15 Z290 15),Z3799,(R Z7280 u47 47),(R u15 Z290 15)⟩,⟨(R u96 Z1216 96),Z5251,(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨Z2191,Z6044,Z2191,Z2191⟩,⟨Z2891,Z6749,Z2891,Z2891⟩⟩,⟨⟨Z543,Z4243,Z7425,Z543⟩,⟨(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R Z5417 u62 62) u90 90) u126 126),(R (R (R u29 Z1469 29) u30 30) u61 61),(R (R (R u29 Z1469 29) u30 30) u61 61)⟩,⟨Z2345,Z6233,Z2345,Z2345⟩,⟨(R u121 Z3036 121),Z6912,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R (R u15 Z731 15) u47 47),(R (R (R Z4546 u62 62) u103 103) u126 126),(R (R Z7545 u64 64) u128 128),(R (R u15 Z731 15) u47 47)⟩,⟨(R Z1816 u103 103),(R (R (R Z5723 u62 62) u103 103) u126 126),(R Z1816 u103 103),(R Z1816 u103 103)⟩,⟨Z2583,Z6373,Z2583,Z2583⟩,⟨Z3415,(R (R Z7021 u64 64) u128 128),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3691,Z7188,(R u4 Z149 4)⟩,⟨(R u53 (R u29 Z1032 29) 53),(R (R Z5081 u86 86) u90 90),(R Z7791 u47 47),(R u53 (R u29 Z1032 29) 53)⟩,⟨Z2051,(R (R Z5871 u62 62) u126 126),Z2051,Z2051⟩,⟨(R u117 Z2740 117),(R Z6642 u47 47),(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u4 Z346 4),Z3837,Z7303,(R u4 Z346 4)⟩,⟨(R Z1311 u30 30),Z5292,(R Z1311 u30 30),(R Z1311 u30 30)⟩,⟨Z2228,(R Z6092 u47 47),Z2228,Z2228⟩,⟨(R u57 Z2918 57),Z6785,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z580 68),(R Z4294 u90 90),Z7454,(R u68 Z580 68)⟩,⟨(R u96 Z1584 96),Z5496,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨Z2430,Z6277,Z2430,Z2430⟩,⟨Z3088,Z6934,Z3088,Z3088⟩⟩,⟨⟨(R u65 Z843 65),(R Z4580 u106 106),Z7576,(R u65 Z843 65)⟩,⟨(R u68 Z1854 68),(R Z5758 u106 106),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2634,Z6417,Z2634,Z2634⟩,⟨Z3483,(R Z7050 u47 47),Z3483,Z3483⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3548,Z7087,(R u1 Z11 1)⟩,⟨Z917,Z4656,Z7656,Z917⟩,⟨Z1933,Z5797,Z1933,Z1933⟩,⟨Z2673,Z6478,Z2673,Z2673⟩⟩,⟨⟨(R u68 Z172 68),Z3735,Z7227,(R u68 Z172 68)⟩,⟨Z1156,(R Z5162 u86 86),(R Z7824 u47 47),Z1156⟩,⟨(R u57 Z2089 57),Z5978,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u117 Z2782 117),(R Z6692 u47 47),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨(R u1 Z396 1),(R Z3910 u90 90),(R (R Z7369 u64 64) u128 128),(R u1 Z396 1)⟩,⟨Z1381,(R (R (R Z5363 u90 90) u103 103) u106 106),Z1381,Z1381⟩,⟨Z2267,(R (R Z6168 u64 64) u128 128),Z2267,Z2267⟩,⟨(R u121 Z2942 121),(R (R Z6873 u64 64) u128 128),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u78 Z682 78),Z4356,(R (R Z7478 u64 64) u128 128),(R u78 Z682 78)⟩,⟨(R u65 Z1694 65),(R Z5669 u106 106),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2482,Z6318,Z2482,Z2482⟩,⟨Z3257,(R Z6968 u47 47),Z3257,Z3257⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3589,(R Z7142 u47 47),(R u65 Z29 65)⟩,⟨Z966,Z4696,Z7701,Z966⟩,⟨Z1964,(R (R Z5830 u62 62) u126 126),Z1964,Z1964⟩,⟨Z2701,Z6514,Z2701,Z2701⟩⟩,⟨⟨(R u65 Z218 65),Z3778,(R Z7262 u47 47),(R u65 Z218 65)⟩,⟨Z1180,(R Z5191 u86 86),(R (R Z7848 u64 64) u128 128),Z1180⟩,⟨Z2148,Z6021,Z2148,Z2148⟩,⟨(R u117 Z2836 117),Z6719,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨(R Z462 u14 14),(R Z4210 u103 103),Z7404,(R Z462 u14 14)⟩,⟨(R Z1417 u32 32),(R Z5405 u90 90),(R Z1417 u32 32),(R Z1417 u32 32)⟩,⟨(R (R Z2316 u47 47) u61 61),Z6210,(R (R Z2316 u47 47) u61 61),(R (R Z2316 u47 47) u61 61)⟩,⟨(R u57 Z3002 57),(R Z6898 u47 47),(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u15 Z707 15),Z4504,Z7508,(R u15 Z707 15)⟩,⟨(R Z1763 u106 106),Z5695,(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R (R Z6348 u64 64) u128 128),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3355,Z7003,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3671,(R (R Z7172 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1002 68),Z4727,Z7771,(R u68 Z1002 68)⟩,⟨(R Z2002 u47 47),Z5856,(R Z2002 u47 47),(R Z2002 u47 47)⟩,⟨(R u53 Z2724 53),(R (R Z6600 u64 64) u128 128),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z310,Z3805,(R (R Z7286 u64 64) u128 128),Z310⟩,⟨(R u96 Z1228 96),(R (R Z5258 u103 103) u106 106),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R Z2214 u47 47),Z6054,(R Z2214 u47 47),(R Z2214 u47 47)⟩,⟨Z2898,(R Z6761 u47 47),Z2898,Z2898⟩⟩,⟨⟨(R u4 Z548 4),(R (R Z4247 u62 62) u126 126),(R Z7431 u47 47),(R u4 Z548 4)⟩,⟨(R (R u29 Z1473 29) u61 61),(R Z5457 u103 103),(R (R u29 Z1473 29) u61 61),(R (R u29 Z1473 29) u61 61)⟩,⟨Z2349,Z6242,Z2349,Z2349⟩,⟨(R u121 Z3040 121),Z6917,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R (R Z784 u14 14) u32 32),(R Z4556 u106 106),(R Z7554 u47 47),(R (R Z784 u14 14) u32 32)⟩,⟨(R u4 Z1825 4),(R Z5733 u103 103),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2599,Z6382,Z2599,Z2599⟩,⟨Z3422,Z7027,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3710,Z7194,(R u4 Z154 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z5100 u62 62) u86 86) u126 126),(R (R Z7796 u64 64) u128 128),(R u117 Z1062 117)⟩,⟨Z2056,Z5898,Z2056,Z2056⟩,⟨(R u117 Z2744 117),(R (R Z6650 u64 64) u128 128),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u4 Z353 4),Z3858,Z7313,(R u4 Z353 4)⟩,⟨Z1346,Z5297,Z1346,Z1346⟩,⟨Z2234,(R (R Z6098 u64 64) u128 128),Z2234,Z2234⟩,⟨(R u57 Z2926 57),Z6789,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R (R Z4305 u62 62) u90 90) u126 126),(R Z7458 u47 47),(R u68 Z587 68)⟩,⟨(R (R Z1605 u79 79) u93 93),(R (R Z5504 u62 62) u126 126),(R (R Z1605 u79 79) u93 93),(R (R Z1605 u79 79) u93 93)⟩,⟨(R (R Z2449 u79 79) u103 103),Z6285,(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3098,Z6940,Z3098,Z3098⟩⟩,⟨⟨(R u65 Z854 65),(R (R (R Z4584 u62 62) u106 106) u126 126),(R (R Z7587 u64 64) u128 128),(R u65 Z854 65)⟩,⟨(R u68 Z1862 68),(R Z5769 u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2646,Z6430,Z2646,Z2646⟩,⟨Z3493,Z7057,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3568,(R (R Z7106 u64 64) u128 128),(R u1 Z15 1)⟩,⟨Z941,(R (R Z4668 u62 62) u126 126),Z7665,Z941⟩,⟨Z1942,(R (R Z5805 u62 62) u126 126),Z1942,Z1942⟩,⟨Z2680,Z6486,Z2680,Z2680⟩⟩,⟨⟨(R u1 Z176 1),Z3741,(R Z7235 u47 47),(R u1 Z176 1)⟩,⟨Z1163,(R (R (R Z5170 u62 62) u86 86) u126 126),(R (R (R Z7831 u47 47) u64 64) u128 128),Z1163⟩,⟨(R u57 Z2102 57),Z5986,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2807 53),(R (R Z6698 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4122 u86 86),(R Z7385 u47 47),(R u65 Z421 65)⟩,⟨Z1388,(R (R Z5379 u90 90) u106 106),Z1388,Z1388⟩,⟨Z2275,Z6174,Z2275,Z2275⟩,⟨Z2946,(R (R Z6880 u64 64) u128 128),Z2946,Z2946⟩⟩,⟨⟨(R u94 (R u78 Z686 78) 94),(R (R Z4363 u62 62) u126 126),(R Z7483 u47 47),(R u94 (R u78 Z686 78) 94)⟩,⟨Z1712,Z5675,Z1712,Z1712⟩,⟨Z2489,Z6324,Z2489,Z2489⟩,⟨(R Z3261 u128 128),Z6975,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3595,(R (R Z7151 u64 64) u128 128),(R u65 Z33 65)⟩,⟨Z970,(R (R Z4702 u62 62) u126 126),Z7714,Z970⟩,⟨Z1968,Z5838,Z1968,Z1968⟩,⟨Z2706,Z6525,Z2706,Z2706⟩⟩,⟨⟨(R Z249 u14 14),Z3784,(R Z7269 u47 47),(R Z249 u14 14)⟩,⟨Z1186,(R Z5201 u90 90),Z1186,Z1186⟩,⟨Z2156,(R (R Z6028 u64 64) u128 128),Z2156,Z2156⟩,⟨(R Z2857 u103 103),Z6727,(R Z2857 u103 103),(R Z2857 u103 103)⟩⟩,⟨⟨Z493,Z4220,(R (R Z7410 u64 64) u128 128),Z493⟩,⟨(R u96 Z1425 96),(R Z5409 u90 90),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨(R (R Z2321 u47 47) u61 61),(R Z6221 u47 47),(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,⟨(R u57 Z3012 57),Z6902,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u15 Z713 15),(R (R Z4508 u62 62) u126 126),Z7520,(R u15 Z713 15)⟩,⟨Z1782,(R (R Z5700 u62 62) u126 126),Z1782,Z1782⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6354,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3373,Z7007,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3680,Z7179,(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1010 68),(R (R Z4732 u62 62) u126 126),(R Z7779 u47 47),(R u68 Z1010 68)⟩,⟨Z2033,Z5861,Z2033,Z2033⟩,⟨(R u53 Z2729 53),(R (R Z6625 u64 64) u128 128),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R (R Z332 u79 79) u103 103),Z3823,(R (R (R Z7291 u47 47) u64 64) u128 128),(R (R Z332 u79 79) u103 103)⟩,⟨(R u57 (R u29 Z1242 29) 57),(R Z5265 u103 103),(R u57 (R u29 Z1242 29) 57),(R u57 (R u29 Z1242 29) 57)⟩,⟨Z2219,Z6073,Z2219,Z2219⟩,⟨(R Z2907 u128 128),Z6770,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),(R Z4254 u90 90),Z7437,(R u4 Z557 4)⟩,⟨(R u29 Z1566 29),Z5476,(R u29 Z1566 29),(R u29 Z1566 29)⟩,⟨(R Z2370 u14 14),Z6257,(R Z2370 u14 14),(R Z2370 u14 14)⟩,⟨Z3068,Z6924,Z3068,Z3068⟩⟩,⟨⟨(R u78 Z799 78),(R Z4566 u106 106),(R (R Z7560 u64 64) u128 128),(R u78 Z799 78)⟩,⟨(R u4 Z1833 4),(R (R (R Z5741 u62 62) u103 103) u126 126),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2606,Z6394,Z2606,Z2606⟩,⟨Z3465,(R (R Z7033 u64 64) u128 128),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3718,Z7198,(R u68 Z160 68)⟩,⟨Z1088,(R Z5134 u86 86),Z7801,Z1088⟩,⟨Z2071,Z5953,Z2071,Z2071⟩,⟨(R u117 Z2749 117),Z6666,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R u68 Z367 68),Z3862,Z7339,(R u68 Z367 68)⟩,⟨Z1358,Z5306,Z1358,Z1358⟩,⟨Z2238,Z6112,Z2238,Z2238⟩,⟨(R u121 Z2930 121),(R Z6815 u47 47),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z595,(R Z4310 u90 90),Z7463,Z595⟩,⟨(R u96 Z1637 96),(R (R Z5653 u103 103) u106 106),(R u96 Z1637 96),(R u96 Z1637 96)⟩,⟨(R (R Z2453 u79 79) u103 103),Z6293,(R (R Z2453 u79 79) u103 103),(R (R Z2453 u79 79) u103 103)⟩,⟨Z3102,Z6944,Z3102,Z3102⟩⟩,⟨⟨Z882,Z4604,Z7613,Z882⟩,⟨(R u53 Z1874 53),(R Z5775 u106 106),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2660,Z6441,Z2660,Z2660⟩,⟨Z3505,Z7068,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3575,Z7122,(R u65 Z21 65)⟩,⟨Z948,Z4679,(R (R Z7672 u64 64) u128 128),Z948⟩,⟨Z1949,(R (R Z5812 u62 62) u126 126),Z1949,Z1949⟩,⟨Z2691,Z6498,Z2691,Z2691⟩⟩,⟨⟨(R u1 Z186 1),Z3756,Z7244,(R u1 Z186 1)⟩,⟨Z1169,(R Z5177 u86 86),(R (R Z7836 u64 64) u128 128),Z1169⟩,⟨(R u121 Z2126 121),Z6001,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u53 Z2817 53),(R (R (R Z6706 u47 47) u64 64) u128 128),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4175 u86 86),(R Z7392 u47 47),(R u65 Z428 65)⟩,⟨Z1392,(R Z5390 u90 90),Z1392,Z1392⟩,⟨Z2287,Z6182,Z2287,Z2287⟩,⟨(R u57 Z2954 57),Z6884,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u94 (R u78 Z692 78) 94),Z4480,(R (R (R Z7487 u47 47) u64 64) u128 128),(R u94 (R u78 Z692 78) 94)⟩,⟨Z1735,(R (R Z5685 u62 62) u126 126),Z1735,Z1735⟩,⟨Z2498,Z6333,Z2498,Z2498⟩,⟨Z3325,Z6980,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3633,Z7159,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z4713 u62 62) u126 126),(R Z7720 u47 47),(R u4 Z980 4)⟩,⟨Z1973,Z5843,Z1973,Z1973⟩,⟨Z2713,Z6573,Z2713,Z2713⟩⟩,⟨⟨(R u78 Z263 78),Z3791,(R Z7275 u47 47),(R u78 Z263 78)⟩,⟨(R Z1207 u32 32),Z5215,(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2160,Z6037,Z2160,Z2160⟩,⟨(R Z2880 u64 64),Z6734,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z529,Z4236,Z7417,Z529⟩,⟨Z1430,(R (R (R Z5413 u62 62) u90 90) u126 126),Z1430,Z1430⟩,⟨Z2334,Z6226,Z2334,Z2334⟩,⟨(R u121 Z3026 121),Z6906,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u15 Z722 15),(R Z4540 u103 103),(R Z7536 u47 47),(R u15 Z722 15)⟩,⟨Z1805,(R (R Z5705 u62 62) u126 126),Z1805,Z1805⟩,⟨Z2560,Z6366,Z2560,Z2560⟩,⟨Z3380,Z7016,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3686,Z7184,(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5071 u62 62) u86 86) u126 126),(R (R Z7786 u64 64) u128 128),(R u68 Z1016 68)⟩,⟨Z2038,(R (R Z5866 u62 62) u126 126),Z2038,Z2038⟩,⟨(R (R u53 Z2736 53) u61 61),Z6633,(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R u4 Z339 4),Z3829,Z7298,(R u4 Z339 4)⟩,⟨(R (R Z1282 u90 90) u93 93),Z5281,(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2223,Z6081,Z2223,Z2223⟩,⟨(R Z2911 u128 128),Z6780,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩,⟨⟨(R u4 Z564 4),(R (R Z4275 u90 90) u106 106),(R Z7441 u47 47),(R u4 Z564 4)⟩,⟨(R u15 Z1570 15),(R (R Z5486 u62 62) u126 126),(R u15 Z1570 15),(R u15 Z1570 15)⟩,⟨(R u78 Z2383 78),Z6266,(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨(R Z3075 u64 64),(R Z6929 u47 47),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z811,(R Z4572 u106 106),(R (R (R Z7565 u47 47) u64 64) u128 128),Z811⟩,⟨(R u4 Z1838 4),(R Z5749 u103 103),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2610,Z6405,Z2610,Z2610⟩,⟨Z3471,Z7037,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3724,Z7206,(R u68 Z164 68)⟩,⟨Z1129,(R (R (R (R Z5146 u62 62) u86 86) u103 103) u126 126),(R (R Z7807 u64 64) u128 128),Z1129⟩,⟨(R Z2077 u103 103),Z5962,(R Z2077 u103 103),(R Z2077 u103 103)⟩,⟨Z2753,Z6674,Z2753,Z2753⟩⟩,⟨⟨(R u68 Z377 68),Z3875,(R Z7350 u47 47),(R u68 Z377 68)⟩,⟨Z1367,Z5311,Z1367,Z1367⟩,⟨Z2242,Z6136,Z2242,Z2242⟩,⟨(R u121 Z2934 121),(R (R Z6838 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u29 (R u15 Z615 15) 29),(R Z4328 u103 103),(R (R Z7467 u64 64) u128 128),(R u29 (R u15 Z615 15) 29)⟩,⟨(R u96 (R u94 Z1644 94) 96),(R Z5660 u103 103),(R u96 (R u94 Z1644 94) 96),(R u96 (R u94 Z1644 94) 96)⟩,⟨Z2469,Z6300,Z2469,Z2469⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6950,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨Z889,(R (R Z4614 u62 62) u126 126),(R (R Z7626 u64 64) u128 128),Z889⟩,⟨(R u117 Z1903 117),(R Z5780 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2665,Z6449,Z2665,Z2665⟩,⟨Z3536,Z7074,Z3536,Z3536⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37672 ok37672)
