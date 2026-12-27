import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s32744 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3260675) (lf 8191345250811324891172) (lf 90117)) (node (lf 12013854883) (lf 1144026464464650316) (lf 12013854883) (lf 12013854883)) (node (lf 140200551833759) (lf 7896125300132025040954) (lf 140200551833759) (lf 140200551833759)) (node (lf 14564368537) (lf 8117450174931155845132) (lf 14564368537) (lf 14564368537))) (node (node (lf 1384601) (lf 3211569) (lf 8117504250012521594950) (lf 1384601)) (node (lf 11611234467) (lf 927841589400289334) (lf 11611234467) (lf 11611234467)) (node (lf 118211393151171) (lf 9371972923417646891086) (lf 118211393151171) (lf 118211393151171)) (node (lf 14967087313) (lf 693635709696950292) (lf 14967087313) (lf 14967087313))) (node (node (lf 1812127763) (lf 3473755) (lf 1812127763) (lf 1812127763)) (node (lf 33538661720085) (lf 7084387488397454164012) (lf 33538661720085) (lf 33538661720085)) (node (lf 8707854109071898132620) (lf 15234105376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 811083) (lf 972859988789952534) (lf 811083) (lf 811083))) (node (node (lf 1270046982567772170) (lf 112160790339660) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 864792845361676440) (lf 7527091336166825705524) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 46734814781461) (lf 1022424880303865918) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007267) (lf 990883183660941344) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1335431) (lf 3244301) (lf 8191345251910836518950) (lf 1335431)) (node (lf 99517413531813) (lf 1144031962022789206) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738221944865) (lf 119859250413626) (lf 35738221944865) (lf 35738221944865)) (node (lf 9224371956933029675210) (lf 7305586271203111387150) (lf 9224371956933029675210) (lf 9224371956933029675210))) (node (node (lf 11476885643) (lf 3326265) (lf 11476885643) (lf 11476885643)) (node (lf 90673421238059478307651620) (lf 963875883977457728) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973352521) (lf 139652339056726) (lf 5973352521) (lf 5973352521)) (node (lf 1859779) (lf 6125057704176870785044) (lf 1859779) (lf 1859779))) (node (node (lf 83418980840614172431630340) (lf 3539303) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 9002839869819446395028) (lf 9371900847131911159852) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 131405666967751) (lf 1022424878559035428) (lf 131405666967751) (lf 131405666967751)) (node (lf 2056363) (lf 972859988790083606) (lf 2056363) (lf 2056363))) (node (node (lf 120407194820747) (lf 105562042269742) (lf 120407194820747) (lf 120407194820747)) (node (lf 102816351084699) (lf 8412580087702768582708) (lf 102816351084699) (lf 102816351084699)) (node (lf 119311307415701) (lf 1044959922884509788) (lf 119311307415701) (lf 119311307415701)) (node (lf 958517) (lf 936849882931986464) (lf 958517) (lf 958517)))) (node (node (node (lf 1613957) (lf 3211543) (lf 999906875724562480) (lf 1613957)) (node (lf 127005875314855) (lf 94568603566124) (lf 127005875314855) (lf 127005875314855)) (node (lf 13356277955) (lf 116561118134336) (lf 13356277955) (lf 13356277955)) (node (lf 14832804045) (lf 1044913185855111182) (lf 14832804045) (lf 14832804045))) (node (node (lf 43433863553039) (lf 3211591) (lf 43433863553039) (lf 43433863553039)) (node (lf 61027123601455) (lf 963886879093735508) (lf 61027123601455) (lf 61027123601455)) (node (lf 6107553867) (lf 1022407284896333838) (lf 6107553867) (lf 6107553867)) (node (lf 9003074083391570215076) (lf 882786895388868628) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 118208171548823) (lf 3424627) (lf 118208171548823) (lf 118208171548823)) (node (lf 135802102669463) (lf 864791188308672558) (lf 135802102669463) (lf 135802102669463)) (node (lf 1513254010252525584) (lf 124807320944688) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 1957999) (lf 738675004505620506) (lf 1957999) (lf 1957999))) (node (node (lf 120956615032972) (lf 1144013269854748679) (lf 120956615032972) (lf 120956615032972)) (node (lf 4094074925) (lf 126455917625396) (lf 4094074925) (lf 4094074925)) (node (lf 52232641470487) (lf 693631311650439180) (lf 52232641470487) (lf 52232641470487)) (node (lf 17114783959) (lf 972891874627551264) (lf 17114783959) (lf 17114783959)))) (node (node (node (lf 335897) (lf 3260709) (lf 8191237175415384080440) (lf 335897)) (node (lf 7046832169) (lf 1294382) (lf 7046832169) (lf 7046832169)) (node (lf 125908377182403) (lf 8486466156383682871372) (lf 125908377182403) (lf 125908377182403)) (node (lf 17114587351) (lf 8117396132835138928654) (lf 17114587351) (lf 17114587351))) (node (node (lf 3288473615) (lf 3260753) (lf 3288473615) (lf 3288473615)) (node (lf 12282405043) (lf 17046945918) (lf 12282405043) (lf 12282405043)) (node (lf 44535388872717) (lf 1022438071625023508) (lf 44535388872717) (lf 44535388872717)) (node (lf 8781695141208057757862) (lf 7674737328758622568468) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 2214797333) (lf 3408255) (lf 2214797333) (lf 2214797333)) (node (lf 94298575369917379513745432) (lf 13825065006) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 5839167571) (lf 1130524465097834552) (lf 5839167571) (lf 5839167571)) (node (lf 15973843176) (lf 8117396139432208695322) (lf 15973843176) (lf 15973843176))) (node (node (lf 999903581552459926) (lf 918839886025949248) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 35738356211759) (lf 112162400469046) (lf 35738356211759) (lf 35738356211759)) (node (lf 135804653068487) (lf 7674593209172499939340) (lf 135804653068487) (lf 135804653068487)) (node (lf 8523735135) (lf 7231952429390097743908) (lf 8523735135) (lf 8523735135))))) (node (node (node (node (lf 155659) (lf 3482023) (lf 936839987327270950) (lf 155659)) (node (lf 55528894275619) (lf 13825531982) (lf 55528894275619) (lf 55528894275619)) (node (lf 1144019321196298398) (lf 8043708259921224646714) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 52233044189211) (lf 666610812324053006) (lf 52233044189211) (lf 52233044189211))) (node (node (lf 1138699) (lf 3375413) (lf 1138699) (lf 1138699)) (node (lf 12550758539) (lf 12215107638) (lf 12550758539) (lf 12550758539)) (node (lf 7896134315035445444742) (lf 117661971955796) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 122060556402896) (lf 738671705165398036) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 14161191059) (lf 3318163) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 8043618180232095678508) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 44535523139599) (lf 124807186710560) (lf 44535523139599) (lf 44535523139599)) (node (lf 1958125) (lf 6936714444521079078934) (lf 1958125) (lf 1958125))) (node (node (lf 10671579283) (lf 126454441500774) (lf 10671579283) (lf 10671579283)) (node (lf 33539064422427) (lf 100067638165556) (lf 33539064422427) (lf 33539064422427)) (node (lf 51132995510293) (lf 1022435875822960708) (lf 51132995510293) (lf 51132995510293)) (node (lf 2023635) (lf 103358119936032) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1597579) (lf 3211535) (lf 891813885987192880) (lf 1597579)) (node (lf 6641602578041397330052) (lf 1144034161046044762) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362543153) (lf 126456320278586) (lf 4362543153) (lf 4362543153)) (node (lf 9224371956382669815962) (lf 7010456380421731205134) (lf 9224371956382669815962) (lf 9224371956382669815962))) (node (node (lf 9887652990688889487364) (lf 3473723) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 103915460059277) (lf 927853684028194892) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027399367) (lf 9371981937213971415130) (lf 14027399367) (lf 14027399367)) (node (lf 57731139018789) (lf 7674584206371291693076) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 14295408787) (lf 3309929) (lf 14295408787) (lf 14295408787)) (node (lf 34638441930791) (lf 119858310889516) (lf 34638441930791) (lf 34638441930791)) (node (lf 131406606491847) (lf 124805710217254) (lf 131406606491847) (lf 131406606491847)) (node (lf 893029) (lf 7231952421693516349462) (lf 893029) (lf 893029))) (node (node (lf 8043618172539877081226) (lf 376837) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 9224218816401005428890) (lf 9371864822732938641460) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 134704470204565) (lf 5534689831825006821388) (lf 134704470204565) (lf 134704470204565)) (node (lf 16443547861) (lf 990895278289027104) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 581639) (lf 3162395) (lf 990906273405468720) (lf 581639)) (node (lf 8486322021408760414342) (lf 864785697058848812) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161600707) (lf 9371909865326282195008) (lf 14161600707) (lf 14161600707)) (node (lf 1826911) (lf 7674584203072756809742) (lf 1826911) (lf 1826911))) (node (node (lf 9961593105863934074886) (lf 3342663) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 61027123585063) (lf 981902377114878038) (lf 61027123585063) (lf 61027123585063)) (node (lf 13758980235) (lf 1022420479036063758) (lf 13758980235) (lf 13758980235)) (node (lf 65427989127239) (lf 999880487445331988) (lf 65427989127239) (lf 65427989127239))) (node (node (lf 118209782145171) (lf 3449251) (lf 118209782145171) (lf 118209782145171)) (node (lf 135802505322647) (lf 864793387331960878) (lf 135802505322647) (lf 135802505322647)) (node (lf 14027448525) (lf 124809065988144) (lf 14027448525) (lf 14027448525)) (node (lf 8523735119) (lf 8117315074638915878938) (lf 8523735119) (lf 8523735119))) (node (node (lf 87421577519247) (lf 12214919222) (lf 87421577519247) (lf 87421577519247)) (node (lf 103916399665325) (lf 7600896327959819272246) (lf 103916399665325) (lf 103916399665325)) (node (lf 122610110882003) (lf 828739301008474124) (lf 122610110882003) (lf 122610110882003)) (node (lf 16577650871) (lf 6936723459416915230756) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 1106053) (lf 3227943) (lf 8117504242315940200504) (lf 1106053)) (node (lf 15637749927) (lf 864790095105359924) (lf 15637749927) (lf 15637749927)) (node (lf 8412634141899923931268) (lf 9371927886321861476428) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 17114587295) (lf 8117423154432903200782) (lf 17114587295) (lf 17114587295))) (node (node (lf 5435957261) (lf 3473749) (lf 5435957261) (lf 5435957261)) (node (lf 12550856883) (lf 6715425585324827770924) (lf 12550856883) (lf 12550856883)) (node (lf 100344827885064449117683724) (lf 137998776008726) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 13282128667113555558440) (lf 693636809208578070) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5972959257) (lf 3539327) (lf 5972959257) (lf 5972959257)) (node (lf 11511056563710483300376) (lf 1144030862041055278) (lf 11511056563710483300376) (lf 11511056563710483300376)) (node (lf 6107586579) (lf 1022421581634715708) (lf 6107586579) (lf 6107586579)) (node (lf 15839592656) (lf 90163174998048) (lf 15839592656) (lf 15839592656))) (node (node (lf 158331889188880) (lf 981890280809250880) (lf 158331889188880) (lf 158331889188880)) (node (lf 69823216705591) (lf 7896161326730020814902) (lf 69823216705591) (lf 69823216705591)) (node (lf 8191327264458147414166) (lf 936825693676109836) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 140204310257855) (lf 7010609514903689986084) (lf 140204310257855) (lf 140204310257855))))) (node (node (node (node (lf 548883) (lf 3178761) (lf 7674674288259443916838) (lf 548883)) (node (lf 88253503491431971867082756) (lf 1144030862041055237) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 35738356228129) (lf 7896161328929044070458) (lf 35738356228129) (lf 35738356228129)) (node (lf 12765570287955625000986) (lf 7231790287708884205582) (lf 12765570287955625000986) (lf 12765570287955625000986))) (node (node (lf 1812062219) (lf 3424567) (lf 1812062219) (lf 1812062219)) (node (lf 33538124898341) (lf 954865386187817018) (lf 33538124898341) (lf 33538124898341)) (node (lf 1646665) (lf 9371927890719907987540) (lf 1646665) (lf 1646665)) (node (lf 14765719760) (lf 846758097832902676) (lf 14765719760) (lf 14765719760))) (node (node (lf 12013756563) (lf 3424613) (lf 12013756563) (lf 12013756563)) (node (lf 103916265447589) (lf 9371810775139363586092) (lf 103916265447589) (lf 103916265447589)) (node (lf 52232238784527) (lf 124809334456352) (lf 52232238784527) (lf 52232238784527)) (node (lf 1941675) (lf 7305658333195195957270) (lf 1941675) (lf 1941675))) (node (node (lf 12550627475) (lf 139648581017726) (lf 12550627475) (lf 12550627475)) (node (lf 11584834534455803985946) (lf 7822257255745224917044) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 121510599237843) (lf 1022435875957178438) (lf 121510599237843) (lf 121510599237843)) (node (lf 2056371) (lf 114354578391072) (lf 2056371) (lf 2056371)))) (node (node (node (lf 7158066364012550996100) (lf 3326223) (lf 855787287454646320) (lf 7158066364012550996100)) (node (lf 8412526040113757855876) (lf 15436128358) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115624304824) (lf 8043699256020504772672) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241869901) (lf 78068547059726) (lf 6241869901) (lf 6241869901))) (node (node (lf 9887797121270329483268) (lf 3547567) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 1062952877763674276) (lf 1026932875830526028) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 14564270277) (lf 138001326563388) (lf 14564270277) (lf 14564270277)) (node (lf 130307766132933) (lf 7231871355800711905300) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7822230218758660702340) (lf 3441003) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015777091763) (lf 126455380754476) (lf 105015777091763) (lf 105015777091763)) (node (lf 8781587041621250719886) (lf 1022424878693253158) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 892973) (lf 8191183113528157863958) (lf 892973) (lf 892973))) (node (node (lf 12684845197) (lf 139646903238702) (lf 12684845197) (lf 12684845197)) (node (lf 35738222026797) (lf 8043735278220454035508) (lf 35738222026797) (lf 35738222026797)) (node (lf 9002984002601856041108) (lf 7305577262904345001996) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 999903577189629984) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1630343) (lf 3277089) (lf 999920069864292400) (lf 1630343)) (node (lf 2751782949) (lf 981879287370694700) (lf 2751782949) (lf 2751782949)) (node (lf 55530505150531) (lf 9371972915721065496640) (lf 55530505150531) (lf 55530505150531)) (node (lf 69825364418639) (lf 8117315068041846112270) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 711647915559436422) (lf 3490125) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 91880723694654925561987088) (lf 1026940572411920474) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14698504387) (lf 124804502257684) (lf 14698504387) (lf 14698504387)) (node (lf 108203214782563297027211302) (lf 7674674278363839266836) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 7896026202252887867526) (lf 3391869) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9076653869361651925142) (lf 1144016568389681198) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027448465) (lf 124809468690480) (lf 14027448465) (lf 14027448465)) (node (lf 2089199) (lf 891797393312710682) (lf 2089199) (lf 2089199))) (node (node (lf 122606218076303) (lf 864793392096739386) (lf 122606218076303) (lf 122606218076303)) (node (lf 12953559221) (lf 102266795671606) (lf 12953559221) (lf 12953559221)) (node (lf 135804653084887) (lf 990868890009731084) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056379) (lf 828752495148138532) (lf 2056379) (lf 2056379)))) (node (node (node (lf 1646727) (lf 3375405) (lf 8117450201319434911804) (lf 1646727)) (node (lf 1400875) (lf 963869286907691060) (lf 1400875) (lf 1400875)) (node (lf 43435608825923) (lf 139651667968076) (lf 43435608825923) (lf 43435608825923)) (node (lf 122610245034143) (lf 675621310113693716) (lf 122610245034143) (lf 122610245034143))) (node (node (lf 9731956877) (lf 3211609) (lf 9731956877) (lf 9731956877)) (node (lf 6863008549520194945170) (lf 7822230229749414133804) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 112713566560397) (lf 1022438071759241238) (lf 112713566560397) (lf 112713566560397)) (node (lf 15638257833) (lf 8117261029244364079126) (lf 15638257833) (lf 15638257833))) (node (node (lf 14563877015) (lf 1089543) (lf 14563877015) (lf 14563877015)) (node (lf 106115288719529) (lf 1144034160575987758) (lf 106115288719529) (lf 106115288719529)) (node (lf 14295916691) (lf 1022425979681292348) (lf 14295916691) (lf 14295916691)) (node (lf 974931) (lf 891802890870751264) (lf 974931) (lf 974931))) (node (node (lf 1297071879269580816) (lf 1144019867394883648) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 106115691405471) (lf 117659958689846) (lf 106115691405471) (lf 106115691405471)) (node (lf 9076798001593970114710) (lf 7231952416195958210572) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1148555360443547838) (lf 8191201135623248773156) (lf 1148555360443547838) (lf 1148555360443547838))))) (node (node (node (node (lf 1335429) (lf 3293449) (lf 7231970444888118886438) (lf 1335429)) (node (lf 125905424130211) (lf 1035945571099918422) (lf 125905424130211) (lf 125905424130211)) (node (lf 4362592289) (lf 8043744288718243676218) (lf 4362592289) (lf 4362592289)) (node (lf 122610379350227) (lf 675618011578810382) (lf 122610379350227) (lf 122610379350227))) (node (node (lf 13624254603) (lf 3211577) (lf 13624254603) (lf 13624254603)) (node (lf 59926672416805) (lf 12483543098) (lf 59926672416805) (lf 59926672416805)) (node (lf 7047028807) (lf 139652204838996) (lf 7047028807) (lf 7047028807)) (node (lf 811075) (lf 972858889278324756) (lf 811075) (lf 811075))) (node (node (lf 46732801122323) (lf 3359079) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702322458773) (lf 8043708252224643252268) (lf 134702322458773) (lf 134702322458773)) (node (lf 100949364644899552838074382) (lf 124805575999524) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1958059) (lf 855766396733620246) (lf 1958059) (lf 1958059))) (node (node (lf 14698373275) (lf 1144008871808172037) (lf 14698373275) (lf 14698373275)) (node (lf 105016045559979) (lf 9371783757939645825076) (lf 105016045559979) (lf 105016045559979)) (node (lf 117112149942421) (lf 1022438076188426328) (lf 117112149942421) (lf 117112149942421)) (node (lf 9224480056518695862450) (lf 846777889042399264) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 565253) (lf 3277077) (lf 990896377800671280) (lf 565253)) (node (lf 88859811084653856798556166) (lf 17046683653) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 12953551032) (lf 8043708263219759530048) (lf 12953551032) (lf 12953551032)) (node (lf 1810651) (lf 891790796242812942) (lf 1810651) (lf 1810651))) (node (node (lf 11611021453) (lf 3260741) (lf 11611021453) (lf 11611021453)) (node (lf 1062952877763625100) (lf 963883580558852174) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 15638143177) (lf 846753702403866636) (lf 15638143177) (lf 15638143177)) (node (lf 134705543946405) (lf 8560036929110215540756) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 84023517546404981246148614) (lf 3285391) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 105015777091735) (lf 864790088797028398) (lf 105015777091735) (lf 105015777091735)) (node (lf 1712209) (lf 101161713991728) (lf 1712209) (lf 1712209)) (node (lf 1941677) (lf 8117504223624242528278) (lf 1941677) (lf 1941677))) (node (node (lf 14832279693) (lf 954862082686615559) (lf 14832279693) (lf 14832279693)) (node (lf 4094124077) (lf 117659824472116) (lf 4094124077) (lf 4094124077)) (node (lf 52232775721031) (lf 675616913140924428) (lf 52232775721031) (lf 52232775721031)) (node (lf 7986798679) (lf 990899676335603744) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 598021) (lf 3457315) (lf 8117423177522647384120) (lf 598021)) (node (lf 3288670245) (lf 98966650126382) (lf 3288670245) (lf 3288670245)) (node (lf 97926090784102505085681668) (lf 113263388508236) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 14967070927) (lf 990869989521489934) (lf 14967070927) (lf 14967070927))) (node (node (lf 927828394254614662) (lf 3490127) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 1466419) (lf 15302115428) (lf 1466419) (lf 1466419)) (node (lf 51132458688581) (lf 1022424877485293588) (lf 51132458688581) (lf 51132458688581)) (node (lf 135805324288167) (lf 7674692292762348781588) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 1677910037) (lf 3506557) (lf 1677910037) (lf 1677910037)) (node (lf 1515577) (lf 1144026463994478638) (lf 1515577) (lf 1515577)) (node (lf 14027432081) (lf 891813887933464632) (lf 14027432081) (lf 14027432081)) (node (lf 17114718415) (lf 999883785980215322) (lf 17114718415) (lf 17114718415))) (node (node (lf 122608365592727) (lf 12483354682) (lf 122608365592727) (lf 122608365592727)) (node (lf 1564735) (lf 105565330604086) (lf 1564735) (lf 1564735)) (node (lf 135804250415255) (lf 7231862344203410636812) (lf 135804250415255) (lf 135804250415255)) (node (lf 1711431637323710524) (lf 936838887815643172) (lf 1711431637323710524) (lf 1711431637323710524)))) (node (node (node (lf 1646725) (lf 3408175) (lf 8191345265104976052286) (lf 1646725)) (node (lf 3959808043) (lf 1144013272002838580) (lf 3959808043) (lf 3959808043)) (node (lf 98531217821732469624815622) (lf 8043744299713359953998) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 140202699579551) (lf 6789077440436839301140) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 1204243) (lf 3342681) (lf 1204243) (lf 1204243)) (node (lf 33538930286629) (lf 6863008545114027376684) (lf 33538930286629) (lf 33538930286629)) (node (lf 121509793800333) (lf 1022420479841370138) (lf 121509793800333) (lf 121509793800333)) (node (lf 893027) (lf 828744798566613014) (lf 893027) (lf 893027))) (node (node (lf 972878684850667668) (lf 100066162434102) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 864792845495992488) (lf 1144040757645852718) (lf 864792845495992488) (lf 864792845495992488)) (node (lf 14698569923) (lf 999902478013808700) (lf 14698569923) (lf 14698569923)) (node (lf 679987) (lf 1044925280483049504) (lf 679987) (lf 679987))) (node (node (lf 11208532131) (lf 981896878013235276) (lf 11208532131) (lf 11208532131)) (node (lf 140200686117023) (lf 139650191573046) (lf 140200686117023) (lf 140200686117023)) (node (lf 14564384981) (lf 8191183108030599725068) (lf 14564384981) (lf 14564384981)) (node (lf 25770836032) (lf 8117450188125295378468) (lf 25770836032) (lf 25770836032)))))) (node (node (node (node (node (lf 155653) (lf 3293443) (lf 846767993437683750) (lf 155653)) (node (lf 8338730055520019054755) (lf 963883579015348302) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 864796144299327646) (lf 112162668904506) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 977398781112287384) (lf 8117459182130410602508) (lf 977398781112287384) (lf 977398781112287384))) (node (node (lf 1646745) (lf 3244337) (lf 8560289170271767347292) (lf 1646745)) (node (lf 12550774955) (lf 954863187164561462) (lf 12550774955) (lf 12550774955)) (node (lf 127007486173379) (lf 126457662455886) (lf 127007486173379) (lf 127007486173379)) (node (lf 14967054545) (lf 6789095454835348815892) (lf 14967054545) (lf 14967054545))) (node (node (lf 10134659219) (lf 3490139) (lf 10134659219) (lf 10134659219)) (node (lf 64324987297813) (lf 7600896322462261133356) (lf 64324987297813) (lf 64324987297813)) (node (lf 8707854107422429315212) (lf 16844718112) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 811051) (lf 990874387567869974) (lf 811051) (lf 811051))) (node (node (lf 1270064574753816586) (lf 113260301967438) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 1531963) (lf 7600878312461798129716) (lf 1531963) (lf 1531963)) (node (lf 51133264076869) (lf 999903577525436478) (lf 51133264076869) (lf 51133264076869)) (node (lf 2007251) (lf 999890383049900064) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1597575) (lf 3260685) (lf 846777889042399280) (lf 1597575)) (node (lf 125905692598437) (lf 1035947770123173978) (lf 125905692598437) (lf 125905692598437)) (node (lf 4362575921) (lf 9371927876426256826426) (lf 4362575921) (lf 4362575921)) (node (lf 9224371956933029675162) (lf 8117243010447808053262) (lf 9224371956933029675162) (lf 9224371956933029675162))) (node (node (lf 13624369291) (lf 3359035) (lf 13624369291) (lf 13624369291)) (node (lf 90673421238059478307651596) (lf 1035933478015516736) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047094345) (lf 125358956118106) (lf 7047094345) (lf 7047094345)) (node (lf 1859747) (lf 738671705970737172) (lf 1859747) (lf 1859747))) (node (node (lf 10182981059645284720644) (lf 3178857) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 9002857884217955877012) (lf 8043744281021662281772) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 114912858267791) (lf 1022425978070679588) (lf 114912858267791) (lf 114912858267791)) (node (lf 1663147) (lf 990874387568001046) (lf 1663147) (lf 1663147))) (node (node (lf 120409073901723) (lf 112159246352430) (lf 120409073901723) (lf 120409073901723)) (node (lf 9224227824150620029098) (lf 105565196386356) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 134704738771093) (lf 5460875833932270125068) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852564565) (lf 972878680487821344) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 122887) (lf 3227927) (lf 936857579513495600) (lf 122887)) (node (lf 127005875298467) (lf 810742501530304556) (lf 127005875298467) (lf 127005875298467)) (node (lf 13624713411) (lf 9371900858127027437632) (lf 13624713411) (lf 13624713411)) (node (lf 1810645) (lf 738668407435853838) (lf 1810645) (lf 1810645))) (node (node (lf 9961448974183116652550) (lf 3227975) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 61026184060943) (lf 981901277603250260) (lf 61026184060943) (lf 61026184060943)) (node (lf 13893214411) (lf 124804099604494) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 891794094777827348) (lf 1892455) (lf 1892455))) (node (node (lf 118209782161559) (lf 3473779) (lf 118209782161559) (lf 118209782161559)) (node (lf 105015642841239) (lf 981884780365135918) (lf 105015642841239) (lf 105015642841239)) (node (lf 1513254010252492816) (lf 124807723647024) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523735143) (lf 7305649328194964455450) (lf 8523735143) (lf 8523735143))) (node (node (lf 120958896783508) (lf 864791192939266102) (lf 120958896783508) (lf 120958896783508)) (node (lf 106115557187765) (lf 139650057355316) (lf 106115557187765) (lf 106115557187765)) (node (lf 65427317907527) (lf 7674539165976971395084) (lf 65427317907527) (lf 65427317907527)) (node (lf 17114783927) (lf 990906273405468704) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 598041) (lf 3309861) (lf 7674737348549831868472) (lf 598041)) (node (lf 7046897705) (lf 139648580960302) (lf 7046897705) (lf 7046897705)) (node (lf 125908377215173) (lf 117661435084876) (lf 125908377215173) (lf 125908377215173)) (node (lf 14967038111) (lf 8191183109130111352846) (lf 14967038111) (lf 14967038111))) (node (node (lf 5435957263) (lf 3342673) (lf 5435957263) (lf 5435957263)) (node (lf 12550840499) (lf 864785690750468140) (lf 12550840499) (lf 12550840499)) (node (lf 51132727140365) (lf 1022439171136667668) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076870067985174806694) (lf 8117459186528457113620) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 3825410069) (lf 3441023) (lf 3825410069) (lf 3825410069)) (node (lf 11511056563710617616408) (lf 1144027563506122798) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 6107603027) (lf 1022439173552586808) (lf 6107603027) (lf 6107603027)) (node (lf 130857723298000) (lf 8191183115727181119514) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 999903581552459918) (lf 918839886160166976) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 69823350956087) (lf 7822347328837284118582) (lf 69823350956087) (lf 69823350956087)) (node (lf 122609976533143) (lf 828739301008605196) (lf 122609976533143) (lf 122609976533143)) (node (lf 8523735103) (lf 7305739405685070168100) (lf 8523735103) (lf 8523735103))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 990883183661023270) (lf 286731)) (node (lf 29140078370853) (lf 1144027563976278094) (lf 29140078370853) (lf 29140078370853)) (node (lf 1581121) (lf 8412643141396086767674) (lf 1581121) (lf 1581121)) (node (lf 51133398278171) (lf 6051198666989325418510) (lf 51133398278171) (lf 51133398278171))) (node (node (lf 1006739467) (lf 3424565) (lf 1006739467) (lf 1006739467)) (node (lf 837764100167843978) (lf 1144014371514466358) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 8486430125394151096454) (lf 9371909876321398472788) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 14899970264) (lf 747678904554356756) (lf 14899970264) (lf 14899970264))) (node (node (lf 10403111059) (lf 3342687) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 102266124582956) (lf 101716973740197) (lf 101716973740197)) (node (lf 52232238784583) (lf 124807723647008) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941731) (lf 7010501420816051503126) (lf 1941731) (lf 1941731))) (node (node (lf 10671579275) (lf 1294469) (lf 10671579275) (lf 10671579275)) (node (lf 32439015923739) (lf 7084387492795500675124) (lf 32439015923739) (lf 32439015923739)) (node (lf 102762974726248130400632900) (lf 1022438074846249028) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2023603) (lf 104457765781536) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1335443) (lf 3244303) (lf 936849882931986480) (lf 1335443)) (node (lf 8412490009117514285188) (lf 15301910628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362543137) (lf 139650460008506) (lf 4362543137) (lf 4362543137)) (node (lf 1810525) (lf 8117261024846317568014) (lf 1810525) (lf 1810525))) (node (node (lf 9887797105876965343236) (lf 3506491) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 103915460010125) (lf 954875281792467020) (lf 103915460010125) (lf 103915460010125)) (node (lf 14564270279) (lf 139652607492186) (lf 14564270279) (lf 14564270279)) (node (lf 107598678076773038304280644) (lf 8117306064141126238228) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 12147957909) (lf 3342697) (lf 12147957909) (lf 12147957909)) (node (lf 31339772698647) (lf 9371927868729675431980) (lf 31339772698647) (lf 31339772698647)) (node (lf 122609439662223) (lf 1022418281623388198) (lf 122609439662223) (lf 122609439662223)) (node (lf 7315693645) (lf 7305739397988488773654) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094669) (lf 1089582) (lf 10403094669) (lf 10403094669)) (node (lf 9224227823600260169882) (lf 8412643138097551884340) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 9003002018649834406084) (lf 666609712812425228) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443547829) (lf 891817184522125344) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 1171591) (lf 3178785) (lf 999913472794427440) (lf 1171591)) (node (lf 1035927981128999046) (lf 918828892587393068) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 14161633475) (lf 119859653066816) (lf 14161633475) (lf 14161633475)) (node (lf 52232909938767) (lf 8117306060842591354894) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 87420906365067) (lf 3375437) (lf 87420906365067) (lf 87420906365067)) (node (lf 91277957943850287122169894) (lf 1026938373388664918) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 13893198019) (lf 1022424877082640398) (lf 13893198019) (lf 13893198019)) (node (lf 57731273252903) (lf 1044916484390125588) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 118209782210711) (lf 3187075) (lf 118209782210711) (lf 118209782210711)) (node (lf 135801968320663) (lf 927843783054671918) (lf 135801968320663) (lf 135801968320663)) (node (lf 14027448521) (lf 124809334456368) (lf 14027448521) (lf 14027448521)) (node (lf 8523735087) (lf 828746997589999642) (lf 8523735087) (lf 8523735087))) (node (node (lf 105014032031895) (lf 1144014369836744758) (lf 105014032031895) (lf 105014032031895)) (node (lf 12685107381) (lf 7822257256844736544822) (lf 12685107381) (lf 12685107381)) (node (lf 119311441748167) (lf 882782497342226444) (lf 119311441748167) (lf 119311441748167)) (node (lf 1144050110474928310) (lf 7305658340891777351716) (lf 1144050110474928310) (lf 1144050110474928310)))) (node (node (node (lf 1187975) (lf 3260711) (lf 8191291218610912624696) (lf 1187975)) (node (lf 12416524453) (lf 918833290633904180) (lf 12416524453) (lf 12416524453)) (node (lf 8412670170696942895236) (lf 125358016593996) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 122610245099727) (lf 8117459183229922230286) (lf 122610245099727) (lf 122610245099727))) (node (node (lf 3288604689) (lf 3490133) (lf 3288604689) (lf 3288604689)) (node (lf 12282388643) (lf 6862999537914772619308) (lf 12282388643) (lf 12282388643)) (node (lf 100344827939109294114947084) (lf 846759199962005526) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1621353597059530792) (lf 7231817313704694988822) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 5973155865) (lf 3277185) (lf 5973155865) (lf 5973155865)) (node (lf 106115288719541) (lf 981902372551442478) (lf 106115288719541) (lf 106115288719541)) (node (lf 14430150867) (lf 882808887701962812) (lf 14430150867) (lf 14430150867)) (node (lf 958563) (lf 828752495148040224) (lf 958563) (lf 958563))) (node (node (lf 158333969637400) (lf 981890280943468608) (lf 158333969637400) (lf 158333969637400)) (node (lf 69823216705583) (lf 8043735279319965663286) (lf 69823216705583) (lf 69823216705583)) (node (lf 9076798002144061571222) (lf 990868890009862156) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 140203773386943) (lf 7231970443788607258660) (lf 140203773386943) (lf 140203773386943))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3211529) (lf 8117396146029278461990) (lf 77978150488493595035746308)) (node (lf 88255274378863047984037892) (lf 1144030862511161428) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 4362592313) (lf 8043735281518988918842) (lf 4362592313) (lf 4362592313)) (node (lf 12765570287955624935450) (lf 7305577264003856629774) (lf 12765570287955624935450) (lf 12765570287955624935450))) (node (node (lf 9597722763) (lf 3473719) (lf 9597722763) (lf 9597722763)) (node (lf 24741897609229) (lf 963872585442574394) (lf 24741897609229) (lf 24741897609229)) (node (lf 4899528773) (lf 125358553464916) (lf 4899528773) (lf 4899528773)) (node (lf 1859683) (lf 882786895388737556) (lf 1859683) (lf 1859683))) (node (node (lf 14161240211) (lf 3457381) (lf 14161240211) (lf 14161240211)) (node (lf 101716973625493) (lf 8043699245025388494892) (lf 101716973625493) (lf 101716973625493)) (node (lf 52232104501263) (lf 138003473989664) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958115) (lf 8117315072439892623382) (lf 1958115) (lf 1958115))) (node (node (lf 14698111123) (lf 139648581034110) (lf 14698111123) (lf 14698111123)) (node (lf 11584825526706189451290) (lf 7896044232040197341236) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 119311307530437) (lf 1022438074980466758) (lf 119311307530437) (lf 119311307530437)) (node (lf 1859795) (lf 118753161773088) (lf 1859795) (lf 1859795)))) (node (node (node (lf 106501) (lf 3178773) (lf 990895278289027120) (lf 106501)) (node (lf 1368103) (lf 15436144742) (lf 1368103) (lf 1368103)) (node (lf 106115624304824) (lf 112163071557696) (lf 106115624304824) (lf 106115624304824)) (node (lf 6241820749) (lf 828740400520101902) (lf 6241820749) (lf 6241820749))) (node (node (lf 9731940491) (lf 3359043) (lf 9731940491) (lf 9731940491)) (node (lf 1062944631225090188) (lf 1035940075085283404) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 15638012101) (lf 138003474047068) (lf 15638012101) (lf 15638012101)) (node (lf 134705812644037) (lf 7305658332095684329492) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 1237015) (lf 3457387) (lf 1237015) (lf 1237015)) (node (lf 101717107957927) (lf 9371981911925203976236) (lf 101717107957927) (lf 101717107957927)) (node (lf 8781650092566125297806) (lf 1022425978204897318) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7315497005) (lf 7969849206241004863510) (lf 7315497005) (lf 7315497005))) (node (node (lf 14832328845) (lf 139647037456430) (lf 14832328845) (lf 14832328845)) (node (lf 4362575931) (lf 8412670159695316156468) (lf 4362575931) (lf 4362575931)) (node (lf 9003002017000365523092) (lf 8191020978444014092300) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523800679) (lf 891820483057057824) (lf 8523800679) (lf 8523800679)))) (node (node (node (lf 139269) (lf 3293473) (lf 1044956066809086000) (lf 139269)) (node (lf 3288670247) (lf 1035922482899238956) (lf 3288670247) (lf 3288670247)) (node (lf 46734412161093) (lf 126456722931776) (lf 46734412161093) (lf 46734412161093)) (node (lf 1576312102422495310) (lf 828740400520232974) (lf 1576312102422495310) (lf 1576312102422495310))) (node (node (lf 7600770206283894702214) (lf 3408207) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11215841098488869093392) (lf 1035947771666677850) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 14698504331) (lf 1022418280415428628) (lf 14698504331) (lf 14698504331)) (node (lf 131407277777095) (lf 8117396136133673811988) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 7896026205551489900678) (lf 3416479) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9076626847213796245654) (lf 12885426222) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14027432137) (lf 846777891659677752) (lf 14027432137) (lf 14027432137)) (node (lf 1958095) (lf 936833390257504282) (lf 1958095) (lf 1958095))) (node (node (lf 122608365592731) (lf 918836587625283642) (lf 122608365592731) (lf 122608365592731)) (node (lf 12953559213) (lf 9371783759039157452854) (lf 12953559213) (lf 12953559213)) (node (lf 122610110881943) (lf 999876089398689804) (lf 122610110881943) (lf 122610110881943)) (node (lf 958557) (lf 846766893926055972) (lf 958557) (lf 958557)))) (node (node (node (lf 1187973) (lf 3440941) (lf 8191237177614407335996) (lf 1187973)) (node (lf 3154485291) (lf 981883685417205812) (lf 3154485291) (lf 3154485291)) (node (lf 56630687948871) (lf 8043735292514105196622) (lf 56630687948871) (lf 56630687948871)) (node (lf 140202699612319) (lf 6051207677487115059220) (lf 140202699612319) (lf 140202699612319))) (node (node (lf 14026940559) (lf 3227993) (lf 14026940559) (lf 14026940559)) (node (lf 1482805) (lf 7896017206044386557996) (lf 1482805) (lf 1482805)) (node (lf 121510062301381) (lf 124804904779802) (lf 121510062301381) (lf 121510062301381)) (node (lf 15638241481) (lf 738672804677025814) (lf 15638241481) (lf 15638241481))) (node (node (lf 12416393365) (lf 94568604295212) (lf 12416393365) (lf 12416393365)) (node (lf 106115288719513) (lf 15301640238) (lf 106115288719513) (lf 106115288719513)) (node (lf 14698602707) (lf 936852083230507068) (lf 14698602707) (lf 14698602707)) (node (lf 974899) (lf 936838887815544864) (lf 974899) (lf 974899))) (node (node (lf 2617548835) (lf 1144019867529101376) (lf 2617548835) (lf 2617548835)) (node (lf 140200686117051) (lf 119858981978166) (lf 140200686117051) (lf 140200686117051)) (node (lf 1777753) (lf 7305739392490930634764) (lf 1777753) (lf 1777753)) (node (lf 1148555359906676926) (lf 7969849213937586257956) (lf 1148555359906676926) (lf 1148555359906676926))))) (node (node (node (node (lf 1597573) (lf 3326217) (lf 8117414160427787976742) (lf 1597573)) (node (lf 99517413499043) (lf 14362001413) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738222010417) (lf 117660227125306) (lf 35738222010417) (lf 35738222010417)) (node (lf 122610379350219) (lf 6124994650483552600078) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 10403045515) (lf 3227961) (lf 10403045515) (lf 10403045515)) (node (lf 33538393350157) (lf 1144016570537721914) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416069) (lf 119861129461846) (lf 5436416069) (lf 5436416069)) (node (lf 811043) (lf 990873288056242196) (lf 811043) (lf 811043))) (node (node (lf 46732801155093) (lf 3408231) (lf 46732801155093) (lf 46732801155093)) (node (lf 6936804533563976614036) (lf 113261241024556) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 114912858300615) (lf 1022418281489170468) (lf 114912858300615) (lf 114912858300615)) (node (lf 1859787) (lf 882787994900496406) (lf 1859787) (lf 1859787))) (node (node (lf 102815008776339) (lf 1144008872278605868) (lf 102815008776339) (lf 102815008776339)) (node (lf 105016045559963) (lf 7527136372163099492404) (lf 105016045559963) (lf 105016045559963)) (node (lf 121510599237829) (lf 999920070199853148) (lf 121510599237829) (lf 121510599237829)) (node (lf 2007157) (lf 855785088431357984) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1155205) (lf 3293461) (lf 999903577189630000) (lf 1155205)) (node (lf 88859811120682653817520134) (lf 17046741118) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1597507) (lf 113262583201856) (lf 1597507) (lf 1597507)) (node (lf 121510733455565) (lf 936826793187606542) (lf 121510733455565) (lf 121510733455565))) (node (node (lf 13758505101) (lf 3293509) (lf 13758505101) (lf 13758505101)) (node (lf 34637904994343) (lf 981897979068366926) (lf 34637904994343) (lf 34637904994343)) (node (lf 1663051) (lf 1022424876948422668) (lf 1663051) (lf 1663051)) (node (lf 9003074085041039229124) (lf 828743699055116308) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 10256777044238889312262) (lf 3482023) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 135802505339063) (lf 12080021550) (lf 135802505339063) (lf 135802505339063)) (node (lf 44535523156041) (lf 124806918242352) (lf 44535523156041) (lf 44535523156041)) (node (lf 15906676941) (lf 8191345243114743496726) (lf 15906676941) (lf 15906676941))) (node (node (lf 14832607381) (lf 12080685108) (lf 14832607381) (lf 14832607381)) (node (lf 35738221977645) (lf 119858847760436) (lf 35738221977645) (lf 35738221977645)) (node (lf 65427317923927) (lf 6789077436038792790028) (lf 65427317923927) (lf 65427317923927)) (node (lf 7986798647) (lf 936857579513495584) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 204817) (lf 3178789) (lf 7305793459875714990136) (lf 204817)) (node (lf 3825541157) (lf 105563719991342) (lf 3825541157) (lf 3825541157)) (node (lf 97926681079912863791333380) (lf 9371873843126332932172) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 17114587355) (lf 999877188910448654) (lf 17114587355) (lf 17114587355))) (node (node (lf 1187857) (lf 3178833) (lf 1187857) (lf 1187857)) (node (lf 3691421747) (lf 1144039660281905252) (lf 3691421747) (lf 3691421747)) (node (lf 42336231399437) (lf 1022425976996937748) (lf 42336231399437) (lf 42336231399437)) (node (lf 128108608413863) (lf 8117414150532183326740) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 2214797335) (lf 3539325) (lf 2214797335) (lf 2214797335)) (node (lf 35737953558581) (lf 963883575726948398) (lf 35737953558581) (lf 35737953558581)) (node (lf 1712329) (lf 1022425979412856888) (lf 1712329) (lf 1712329)) (node (lf 16040927441) (lf 7010591495007622332442) (lf 16040927441) (lf 16040927441))) (node (node (lf 122608365592719) (lf 1144016568389681157) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738356244535) (lf 9371810780636921724982) (lf 35738356244535) (lf 35738356244535)) (node (lf 122609976631495) (lf 7305649320498383061004) (lf 122609976631495) (lf 122609976631495)) (node (lf 2089087) (lf 990882084149395492) (lf 2089087) (lf 2089087)))) (node (node (node (lf 1253521) (lf 3440943) (lf 8117459212916736180292) (lf 1253521)) (node (lf 3154468875) (lf 837769596852715574) (lf 3154468875) (lf 3154468875)) (node (lf 98531217821735768226848774) (lf 117661569302606) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 140202699514015) (lf 7674521155976508391444) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 1543675923) (lf 3359067) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286613) (lf 7084369473998944649260) (lf 33538930286613) (lf 33538930286613)) (node (lf 8707854109071898132676) (lf 1022424877887946778) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 893003) (lf 855766396733489174) (lf 893003) (lf 893003))) (node (node (lf 1269787) (lf 102265185673274) (lf 1269787) (lf 1269787)) (node (lf 864792845495992472) (lf 17046683694) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 14698569875) (lf 1022439173821022268) (lf 14698569875) (lf 14698569875)) (node (lf 13651122103079349665842) (lf 91262686642208) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 11476967587) (lf 1035940073541779532) (lf 11476967587) (lf 11476967587)) (node (lf 105015911309471) (lf 105565599039546) (lf 105015911309471) (lf 105015911309471)) (node (lf 14564384969) (lf 8191201122429109239820) (lf 14564384969) (lf 14564384969)) (node (lf 3162371) (lf 7674737337554715590692) (lf 3162371) (lf 3162371)))))) (node (node (node (node (node (lf 90119) (lf 3416479) (lf 882796790993518630) (lf 90119)) (node (lf 1351717) (lf 981897977524863054) (lf 1351717) (lf 1351717)) (node (lf 1144019871287689398) (lf 7822347331036307374138) (lf 1144019871287689398) (lf 1144019871287689398)) (node (lf 1794139) (lf 8191345237617185357836) (lf 1794139) (lf 1794139))) (node (node (lf 1646761) (lf 3260721) (lf 1646761) (lf 1646761)) (node (lf 11611234443) (lf 963870386419318838) (lf 11611234443) (lf 11611234443)) (node (lf 127008023044291) (lf 139651802185806) (lf 127008023044291) (lf 127008023044291)) (node (lf 14832836817) (lf 7305604288900155785236) (lf 14832836817) (lf 14832836817))) (node (node (lf 10403094675) (lf 3539291) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337380) (lf 7822257251347178405932) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 8707854109071898083468) (lf 124806918242336) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 614443) (lf 999881586956828694) (lf 614443) (lf 614443))) (node (node (lf 1270064576834265106) (lf 117658348478550) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 34638710399027) (lf 7896026217641687826484) (lf 34638710399027) (lf 34638710399027)) (node (lf 51133264076821) (lf 1022425980218163268) (lf 51133264076821) (lf 51133264076821)) (node (lf 2007219) (lf 1044926379994693664) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1204363) (lf 3326221) (lf 855785088431358000) (lf 1204363)) (node (lf 125906229469349) (lf 14630821978) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575905) (lf 125356808634426) (lf 4362575905) (lf 4362575905)) (node (lf 9224371956933029609626) (lf 6125012664882062114830) (lf 9224371956933029609626) (lf 9224371956933029609626))) (node (node (lf 7453250302387237781643) (lf 3391803) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 90673421238057828838834188) (lf 12886196288) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 7047159881) (lf 9371972930014716657754) (lf 7047159881) (lf 7047159881)) (node (lf 1876069) (lf 7231862348601457147924) (lf 1876069) (lf 1876069))) (node (node (lf 10268876947) (lf 3211625) (lf 10268876947) (lf 10268876947)) (node (lf 9002857885867424645268) (lf 117659287601196) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 122609573945487) (lf 1022438072698765348) (lf 122609573945487) (lf 122609573945487)) (node (lf 9224444023323630321834) (lf 999881586956959766) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 120409073868947) (lf 113258757996590) (lf 120409073868947) (lf 120409073868947)) (node (lf 9224227824150620029082) (lf 9371810779537410097204) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134705007206597) (lf 639588115048153100) (lf 134705007206597) (lf 134705007206597)) (node (lf 7852564533) (lf 990893079265738784) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 188423) (lf 3277079) (lf 990900775847247920) (lf 188423)) (node (lf 819747502366670982) (lf 819749700785061932) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 14161584323) (lf 8043744292016778559552) (lf 14161584323) (lf 14161584323)) (node (lf 1810637) (lf 6789140487533087719438) (lf 1810637) (lf 1810637))) (node (node (lf 9961593089371192508422) (lf 3260743) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 34637770743847) (lf 14228373588) (lf 34637770743847) (lf 34637770743847)) (node (lf 13758980291) (lf 828740403405979662) (lf 13758980291) (lf 13758980291)) (node (lf 65428391796839) (lf 936830091722620948) (lf 65428391796839) (lf 65428391796839))) (node (node (lf 100615985488019) (lf 3506547) (lf 100615985488019) (lf 100615985488019)) (node (lf 100617327796375) (lf 12214255662) (lf 100617327796375) (lf 100617327796375)) (node (lf 1513254010118275088) (lf 124807857881136) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 7449927759) (lf 747682203760377882) (lf 7449927759) (lf 7449927759))) (node (node (lf 120958896783500) (lf 981884783385329718) (lf 120958896783500) (lf 120958896783500)) (node (lf 106115557187757) (lf 7084387493895012302902) (lf 106115557187757) (lf 106115557187757)) (node (lf 52232641372183) (lf 738667307118886924) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 999920069864292384) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 598057) (lf 3162407) (lf 8117459206319666413624) (lf 598057)) (node (lf 11342766245) (lf 819754098831573044) (lf 11342766245) (lf 11342766245)) (node (lf 125908377247941) (lf 8412697194487219961932) (lf 125908377247941) (lf 125908377247941)) (node (lf 17114587343) (lf 8117414147233648443406) (lf 17114587343) (lf 17114587343))) (node (node (lf 2214731789) (lf 3375445) (lf 2214731789) (lf 2214731789)) (node (lf 12148170915) (lf 11543101484) (lf 12148170915) (lf 12148170915)) (node (lf 51132458639373) (lf 124804636344342) (lf 51132458639373) (lf 51132458639373)) (node (lf 1908841) (lf 8117504222524730900500) (lf 1908841) (lf 1908841))) (node (node (lf 5972893717) (lf 3473791) (lf 5972893717) (lf 5972893717)) (node (lf 11511025036863824265240) (lf 981901273039798318) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 6107619411) (lf 1044959920468590648) (lf 6107619411) (lf 6107619411)) (node (lf 15973843152) (lf 8117459189826991996954) (lf 15973843152) (lf 15973843152))) (node (node (lf 999903581552427150) (lf 927847085414924352) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 69823350956079) (lf 8043708257722201391158) (lf 69823350956079) (lf 69823350956079)) (node (lf 135804116066455) (lf 882782497342357516) (lf 135804116066455) (lf 135804116066455)) (node (lf 8523604031) (lf 7674674287159932289060) (lf 8523604031) (lf 8523604031))))) (node (node (node (node (lf 548875) (lf 3547567) (lf 999890383049981990) (lf 548875)) (node (lf 55528894308389) (lf 14228168788) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738356260897) (lf 113262180548666) (lf 35738356260897) (lf 35738356260897)) (node (lf 52232909905947) (lf 666610813397794830) (lf 52232909905947) (lf 52232909905947))) (node (node (lf 1812045835) (lf 3473717) (lf 1812045835) (lf 1812045835)) (node (lf 1417261) (lf 864793393640243258) (lf 1417261) (lf 1417261)) (node (lf 8486466154191170060422) (lf 8486484175180238897236) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 14899970256) (lf 81367081943060) (lf 14899970256) (lf 14899970256))) (node (node (lf 12013723795) (lf 3514795) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 9371783753541599313964) (lf 101716973740181) (lf 101716973740181)) (node (lf 44535523106831) (lf 124807857881120) (lf 44535523106831) (lf 44535523106831)) (node (lf 2056429) (lf 7674584207470803320854) (lf 2056429) (lf 2056429))) (node (node (lf 12550660251) (lf 1294343) (lf 12550660251) (lf 12550660251)) (node (lf 11584834534455804051498) (lf 7527109350565335220276) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 102762974726248130400632852) (lf 1022439174357893188) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056419) (lf 107756703318048) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1597587) (lf 3260687) (lf 990893079265738800) (lf 1597587)) (node (lf 8412526037914533249156) (lf 1144039658604183652) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4362477601) (lf 7600977398250670227520) (lf 4362477601) (lf 4362477601)) (node (lf 51133398294605) (lf 738668406630514702) (lf 51133398294605) (lf 51133398294605))) (node (node (lf 81000834017446539126980612) (lf 3522875) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130303739076749) (lf 963882481047224396) (lf 130303739076749) (lf 130303739076749)) (node (lf 15638012103) (lf 139653278580836) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076773038304280612) (lf 8191093040436098662420) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 14295441557) (lf 3359083) (lf 14295441557) (lf 14295441557)) (node (lf 93696104730989123407855654) (lf 125355869110316) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8781650092566125297862) (lf 846767996055027750) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7315693613) (lf 7674674279463350894614) (lf 7315693613) (lf 7315693613))) (node (node (lf 12684845205) (lf 376839) (lf 12684845205) (lf 12684845205)) (node (lf 1548349) (lf 113261777895476) (lf 1548349) (lf 1548349)) (node (lf 8117540287063797563540) (lf 6051198665889813790732) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16443416757) (lf 972881979022753824) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 1237127) (lf 3211553) (lf 990910671452045360) (lf 1237127)) (node (lf 1035927981061849222) (lf 954857689606422572) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8338874188302428700867) (lf 9371927879724791709760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69825364451415) (lf 7305658328797149446158) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 113810124972175) (lf 3440973) (lf 113810124972175) (lf 113810124972175)) (node (lf 91277957943849737030778894) (lf 14362591318) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 14698537163) (lf 124804502126612) (lf 14698537163) (lf 14698537163)) (node (lf 108203214782563847118798918) (lf 7231952420594004721684) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 6715326495144419672198) (lf 3219847) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 7010591510958326464662) (lf 954865381221548078) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1712335) (lf 138003473989680) (lf 1712335) (lf 1712335)) (node (lf 7449731119) (lf 855768595756875802) (lf 7449731119) (lf 7449731119))) (node (node (lf 122606218076311) (lf 1144014369970962486) (lf 122606218076311) (lf 122606218076311)) (node (lf 12685107373) (lf 7896044233139708969014) (lf 12685107373) (lf 12685107373)) (node (lf 119311441748119) (lf 891789696731185164) (lf 119311441748119) (lf 119311441748119)) (node (lf 2089211) (lf 7674593222366639472676) (lf 2089211) (lf 2089211)))) (node (node (node (lf 1253511) (lf 3309863) (lf 8191345261806441168952) (lf 1253511)) (node (lf 15637749925) (lf 927840489888661556) (lf 15637749925) (lf 15637749925)) (node (lf 8412670172896167501956) (lf 9371972922318135263308) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 140202699612375) (lf 8117504219226196017166) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 5436088337) (lf 3424599) (lf 5436088337) (lf 5436088337)) (node (lf 12550824099) (lf 7084360466799689891884) (lf 12550824099) (lf 12550824099)) (node (lf 100344827939107644646129676) (lf 1022420479572934678) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15638257893) (lf 7305604289999667413014) (lf 15638257893) (lf 15638257893))) (node (node (lf 10268893333) (lf 3309953) (lf 10268893333) (lf 10268893333)) (node (lf 101717107974313) (lf 14362001454) (lf 101717107974313) (lf 101717107974313)) (node (lf 14698586323) (lf 1022424880169648188) (lf 14698586323) (lf 14698586323)) (node (lf 958515) (lf 846766893925957664) (lf 958515) (lf 958515))) (node (node (lf 158333969637392) (lf 12885991488) (lf 158333969637392) (lf 158333969637392)) (node (lf 69823216672815) (lf 116560447045686) (lf 69823216672815) (lf 69823216672815)) (node (lf 9076770979996205891734) (lf 999876089398820876) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1148555360443678942) (lf 7674692301558441803812) (lf 1148555360443678942) (lf 1148555360443678942))))) (node (node (node (node (lf 1138821) (lf 3227913) (lf 8191183122324250886182) (lf 1138821)) (node (lf 88255274414891845003001860) (lf 1144030862041055239) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356162593) (lf 116560715481146) (lf 35738356162593) (lf 35738356162593)) (node (lf 12765561280206010400794) (lf 7674512145478718750734) (lf 12765561280206010400794) (lf 12765561280206010400794))) (node (node (lf 10403029131) (lf 3522871) (lf 10403029131) (lf 10403029131)) (node (lf 33538393350181) (lf 981886983952089146) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416071) (lf 126458065109076) (lf 5436416071) (lf 5436416071)) (node (lf 827491) (lf 891794094777696276) (lf 827491) (lf 827491))) (node (node (lf 7748434236364146507923) (lf 3506533) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702591025317) (lf 112161729380396) (lf 134702591025317) (lf 134702591025317)) (node (lf 100949364644900102929465414) (lf 124809468690464) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2056431) (lf 828744798566744086) (lf 2056431) (lf 2056431))) (node (node (lf 12550627467) (lf 11543814188) (lf 12550627467) (lf 12550627467)) (node (lf 11584834533905444192282) (lf 8043618184630142189620) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 119311307530389) (lf 1022439174492110918) (lf 119311307530389) (lf 119311307530389)) (node (lf 1859763) (lf 120952453464096) (lf 1859763) (lf 1859763)))) (node (node (node (lf 172037) (lf 3195157) (lf 999902477677985840) (lf 172037)) (node (lf 56628540203047) (lf 1144040758115811430) (lf 56628540203047) (lf 56628540203047)) (node (lf 12953567420) (lf 9371864829330008408128) (lf 12953567420) (lf 12953567420)) (node (lf 14832853205) (lf 846754799298019342) (lf 14832853205) (lf 14832853205))) (node (node (lf 11610988683) (lf 3178821) (lf 11610988683) (lf 11610988683)) (node (lf 1062952877763674252) (lf 13691502668) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 14564335817) (lf 124803965255692) (lf 14564335817) (lf 14564335817)) (node (lf 134705812644005) (lf 7674593213570546450452) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10256632912558071889926) (lf 3506539) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 101717107957911) (lf 139649520484396) (lf 101717107957911) (lf 101717107957911)) (node (lf 8781650092566125265038) (lf 1022438072832983078) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941733) (lf 8117423158830949711894) (lf 1941733) (lf 1941733))) (node (node (lf 14832607387) (lf 864790093561856052) (lf 14832607387) (lf 14832607387)) (node (lf 33539064504365) (lf 116560312827956) (lf 33539064504365) (lf 33539064504365)) (node (lf 9003002018649834291348) (lf 675616912067182604) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8523800663) (lf 936856480001851424) (lf 8523800663) (lf 8523800663)))) (node (node (node (lf 204805) (lf 3326241) (lf 7969840217733447778360) (lf 204805)) (node (lf 3825541159) (lf 11544018988) (lf 3825541159) (lf 3825541159)) (node (lf 55530505183301) (lf 9371981922920320254016) (lf 55530505183301) (lf 55530505183301)) (node (lf 1576329145188270158) (lf 891790796242944014) (lf 1576329145188270158) (lf 1576329145188270158))) (node (node (lf 927820697673220230) (lf 3440975) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 11215908654132681310224) (lf 14631026778) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 8043708269824413548682) (lf 846758100450377748) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 131407277777063) (lf 8560117993903508357140) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7896026205551422750854) (lf 3441021) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651826838) (lf 1144019866924613678) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1712333) (lf 1022420481854636088) (lf 1712333) (lf 1712333)) (node (lf 17114718439) (lf 972862187813339162) (lf 17114718439) (lf 17114718439))) (node (node (lf 105014031999119) (lf 927843786880041018) (lf 105014031999119) (lf 105014031999119)) (node (lf 12685058221) (lf 7527136373262611120182) (lf 12685058221) (lf 12685058221)) (node (lf 135804250415303) (lf 1044912086343483404) (lf 135804250415303) (lf 135804250415303)) (node (lf 893021) (lf 882795691481890852) (lf 893021) (lf 893021)))) (node (node (node (lf 1253509) (lf 3457325) (lf 8560289152679581302844) (lf 1253509)) (node (lf 3959791659) (lf 1035926880945750068) (lf 3959791659) (lf 3959791659)) (node (lf 98530627489893313900199942) (lf 116562057658446) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140202699579599) (lf 6124994653782087483412) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 14026940557) (lf 3277145) (lf 14026940557) (lf 14026940557)) (node (lf 33538930286643) (lf 98967589650476) (lf 33538930286643) (lf 33538930286643)) (node (lf 130306155323589) (lf 124804904910874) (lf 130306155323589) (lf 130306155323589)) (node (lf 15638241449) (lf 747680004065984534) (lf 15638241449) (lf 15638241449))) (node (node (lf 14563877013) (lf 10604306478) (lf 14563877013) (lf 14563877013)) (node (lf 106115288703145) (lf 1144039658134208558) (lf 106115288703145) (lf 106115288703145)) (node (lf 14430134467) (lf 972880880249536572) (lf 14430134467) (lf 14430134467)) (node (lf 811091) (lf 990882084149297184) (lf 811091) (lf 811091))) (node (node (lf 2885984291) (lf 927853682484691020) (lf 2885984291) (lf 2885984291)) (node (lf 106115691372703) (lf 125356540198966) (lf 106115691372703) (lf 106115691372703)) (node (lf 12691760790363645214744) (lf 7674674273965792755724) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 9408965512754617893054) (lf 8117423166527531106340) (lf 9408965512754617893054) (lf 9408965512754617893054))))) (node (node (node (node (lf 1138823) (lf 3178765) (lf 8117423167627042734118) (lf 1138823)) (node (lf 125905692565667) (lf 14362386518) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738222010401) (lf 9371909862027747311674) (lf 35738222010401) (lf 35738222010401)) (node (lf 122610245066907) (lf 6789077437138304417806) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 11476787339) (lf 3277113) (lf 11476787339) (lf 11476787339)) (node (lf 59927477755949) (lf 918839887703670848) (lf 59927477755949) (lf 59927477755949)) (node (lf 5973286981) (lf 125358687682646) (lf 5973286981) (lf 5973286981)) (node (lf 1876195) (lf 999880487445200916) (lf 1876195) (lf 1876195))) (node (node (lf 10182836929063844724740) (lf 3424615) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 9002857885867424759972) (lf 9371873825534146887724) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 122609573945547) (lf 846766896543399972) (lf 122609573945547) (lf 122609573945547)) (node (lf 1859755) (lf 891795194289455126) (lf 1859755) (lf 1859755))) (node (node (lf 120407194820755) (lf 1144008871808172039) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911276715) (lf 7600923348458071916596) (lf 105015911276715) (lf 105015911276715)) (node (lf 134705007239381) (lf 1022439175968505948) (lf 134705007239381) (lf 134705007239381)) (node (lf 958565) (lf 882806686598234144) (lf 958565) (lf 958565)))) (node (node (node (lf 1220741) (lf 3326229) (lf 936856480001851440) (lf 1220741)) (node (lf 88859811120685952419553286) (lf 17046683655) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 4765294659) (lf 7896161332227578953792) (lf 4765294659) (lf 4765294659)) (node (lf 14832853205) (lf 990869989521358862) (lf 14832853205) (lf 14832853205))) (node (node (lf 13758734477) (lf 3342661) (lf 13758734477) (lf 13758734477)) (node (lf 26941189316623) (lf 13825720398) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302231115) (lf 1022438071088152588) (lf 5302231115) (lf 5302231115)) (node (lf 9003074085041039229092) (lf 846758097833033748) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 10256777044238822162438) (lf 3359091) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 101717107859607) (lf 1144013269854748718) (lf 101717107859607) (lf 101717107859607)) (node (lf 1513254010252525640) (lf 103360737280048) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 15906676909) (lf 84665616826394) (lf 15906676909) (lf 15906676909))) (node (node (lf 14832607373) (lf 12080701492) (lf 14832607373) (lf 14832607373)) (node (lf 4362575925) (lf 125356405981236) (lf 4362575925) (lf 4362575925)) (node (lf 52232775720983) (lf 7010438364923710062604) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986667575) (lf 990900775847247904) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 335889) (lf 3195173) (lf 7674728341350577111096) (lf 335889)) (node (lf 7046766629) (lf 112160789856302) (lf 7046766629) (lf 7046766629)) (node (lf 97926681115941660810297348) (lf 116561923440716) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 14967070879) (lf 7305739393590442262542) (lf 14967070879) (lf 14967070879))) (node (node (lf 1140973581) (lf 3211601) (lf 1140973581) (lf 1140973581)) (node (lf 3959857203) (lf 15436333158) (lf 3959857203) (lf 3959857203)) (node (lf 51132458688525) (lf 936830092997951508) (lf 51132458688525) (lf 51132458688525)) (node (lf 9076870068535266394310) (lf 8117423157731438084116) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 3825410071) (lf 3359103) (lf 3825410071) (lf 3825410071)) (node (lf 31339772813353) (lf 981897974504865838) (lf 31339772813353) (lf 31339772813353)) (node (lf 1712273) (lf 1022435875017654328) (lf 1712273) (lf 1712273)) (node (lf 15906709713) (lf 7305739400187512029210) (lf 15906709713) (lf 15906709713))) (node (node (lf 855771350710796430) (lf 1144016568860000314) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 35738356244527) (lf 7600977392753112088630) (lf 35738356244527) (lf 35738356244527)) (node (lf 122609976631447) (lf 7969732107153134878732) (lf 122609976631447) (lf 122609976631447)) (node (lf 8523800671) (lf 999889283538354212) (lf 8523800671) (lf 8523800671)))) (node (node (node (lf 1384593) (lf 3457327) (lf 8560181070686570725444) (lf 1384593)) (node (lf 3959775267) (lf 864791194616987702) (lf 3959775267) (lf 3959775267)) (node (lf 98531217821735768159698950) (lf 119860592590926) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9371950412022486253726) (lf 7969669061156398088212) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 1812111379) (lf 3391835) (lf 1812111379) (lf 1812111379)) (node (lf 31339638464533) (lf 7527091331768779194412) (lf 31339638464533) (lf 31339638464533)) (node (lf 8117504253868195217548) (lf 1022438072027676698) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 892971) (lf 882787994900365334) (lf 892971) (lf 892971))) (node (node (lf 50031738707987) (lf 102265185689658) (lf 50031738707987) (lf 50031738707987)) (node (lf 833265998702641304) (lf 6863008549512073887796) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 8043744303020015894674) (lf 1044938474623098940) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023669) (lf 828753594659684384) (lf 2023669) (lf 2023669))) (node (node (lf 12013838499) (lf 13691297868) (lf 12013838499) (lf 12013838499)) (node (lf 140200551866551) (lf 9371810782835944980538) (lf 140200551866551) (lf 140200551866551)) (node (lf 14564384921) (lf 7969849200743446724620) (lf 14564384921) (lf 14564384921)) (node (lf 3195139) (lf 8117459195324550135844) (lf 3195139) (lf 3195139)))))) (node (node (node (node (node (lf 155655) (lf 3449251) (lf 891803990382477350) (lf 155655)) (node (lf 29140078338083) (lf 13825515598) (lf 29140078338083) (lf 29140078338083)) (node (lf 1144019871287656606) (lf 7896134307331279798330) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 52233044189267) (lf 5534689832924518449166) (lf 52233044189267) (lf 52233044189267))) (node (node (lf 7379454317793767374980) (lf 3309873) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 12550758563) (lf 981884784928833590) (lf 12550758563) (lf 12550758563)) (node (lf 127008023109831) (lf 8043744303011894837332) (lf 127008023109831) (lf 127008023109831)) (node (lf 122060556402896) (lf 7674539170375017906196) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 12013707411) (lf 3244383) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025198314593337364) (lf 7896044227642150830124) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1695823) (lf 103360737280032) (lf 1695823) (lf 1695823)) (node (lf 13355938164704931299370) (lf 1044917583901622294) (lf 13355938164704931299370) (lf 13355938164704931299370))) (node (node (lf 1270064576834265098) (lf 119857371734106) (lf 1270064576834265098) (lf 1270064576834265098)) (node (lf 33539064487979) (lf 8043600170231632674868) (lf 33539064487979) (lf 33539064487979)) (node (lf 48933972254741) (lf 1022431477776384068) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 101158828245024) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1335435) (lf 3162383) (lf 882806686598234160) (lf 1335435)) (node (lf 125906229502117) (lf 14630838362) (lf 125906229502117) (lf 125906229502117)) (node (lf 35737953509409) (lf 9371972912422530613306) (lf 35737953509409) (lf 35737953509409)) (node (lf 9224362949183415074970) (lf 693632411162066958) (lf 9224362949183415074970) (lf 9224362949183415074970))) (node (node (lf 1155085) (lf 3440955) (lf 1155085) (lf 1155085)) (node (lf 95119232770189) (lf 1144019869072605248) (lf 95119232770189) (lf 95119232770189)) (node (lf 13490512069) (lf 126458467762266) (lf 13490512069) (lf 13490512069)) (node (lf 59930430971941) (lf 7305649324896429572116) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 12147925139) (lf 3260777) (lf 12147925139) (lf 12147925139)) (node (lf 1499191) (lf 9371909854331165917228) (lf 1499191) (lf 1499191)) (node (lf 122609439695047) (lf 1022439172210409508) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941613) (lf 7010591492808599076886) (lf 1941613) (lf 1941613))) (node (node (lf 120409073868939) (lf 119855827861550) (lf 120409073868939) (lf 120409073868939)) (node (lf 9224227824150619963546) (lf 112162266251316) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 121510330671253) (lf 639588116121894924) (lf 121510330671253) (lf 121510330671253)) (node (lf 7852433461) (lf 999900278654697504) (lf 7852433461) (lf 7852433461)))) (node (node (node (lf 319495) (lf 3326231) (lf 999907975236206640) (lf 319495)) (node (lf 1035920284480454790) (lf 837764099294576684) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13624729795) (lf 117660629778496) (lf 13624729795) (lf 13624729795)) (node (lf 14832804045) (lf 7305649321597894688782) (lf 14832804045) (lf 14832804045))) (node (node (lf 81605370723237347941498886) (lf 3293511) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 34637770711055) (lf 1144030864188883028) (lf 34637770711055) (lf 34637770711055)) (node (lf 14698520779) (lf 846754801915494414) (lf 14698520779) (lf 14698520779)) (node (lf 61029942616103) (lf 990873288056373268) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 118208171532435) (lf 3252619) (lf 118208171532435) (lf 118208171532435)) (node (lf 105015642742935) (lf 1144014369366392878) (lf 105015642742935) (lf 105015642742935)) (node (lf 14027448525) (lf 124808529051696) (lf 14027448525) (lf 14027448525)) (node (lf 7449927727) (lf 7010510430214329516058) (lf 7449927727) (lf 7449927727))) (node (node (lf 120958896734348) (lf 12214902838) (lf 120958896734348) (lf 120958896734348)) (node (lf 12953559227) (lf 7527109351664846848054) (lf 12953559227) (lf 12953559227)) (node (lf 103367511432038939215151174) (lf 76969035431948) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 6789149506826970382372) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 79791760605869320014184452) (lf 3211559) (lf 8191246182614638837816) (lf 79791760605869320014184452)) (node (lf 12416524455) (lf 837768497341087796) (lf 12416524455) (lf 12416524455)) (node (lf 7822338331541218279556) (lf 119860458373196) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 14966972575) (lf 7969849201842958352398) (lf 14966972575) (lf 14966972575))) (node (node (lf 3288473613) (lf 3424597) (lf 3288473613) (lf 3288473613)) (node (lf 12148170899) (lf 1144008871808188460) (lf 12148170899) (lf 12148170899)) (node (lf 100344827939109294114947140) (lf 124804636475414) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13282128667113555558440) (lf 693636808134836246) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 3825475609) (lf 3506559) (lf 3825475609) (lf 3825475609)) (node (lf 11511056563710617518104) (lf 14227767342) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 6107586627) (lf 855787289937690684) (lf 6107586627) (lf 6107586627)) (node (lf 15973810384) (lf 747687700647411744) (lf 15973810384) (lf 15973810384))) (node (node (lf 1297071879269580816) (lf 963875882433953856) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 34638576148527) (lf 113261912113206) (lf 34638576148527) (lf 34638576148527)) (node (lf 9076798002144061571270) (lf 891789696731316236) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 14093884494345342271550) (lf 8117396144929766834212) (lf 14093884494345342271550) (lf 14093884494345342271550))))) (node (node (node (node (lf 286739) (lf 3383707) (lf 7231952430489609371686) (lf 286739)) (node (lf 55528894341157) (lf 14228185172) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738356228145) (lf 9371873833230728282170) (lf 35738356228145) (lf 35738356228145)) (node (lf 12765570287955625001034) (lf 6789068429939049660430) (lf 12765570287955625001034) (lf 12765570287955625001034))) (node (node (lf 2885787659) (lf 3408183) (lf 2885787659) (lf 2885787659)) (node (lf 26941055131685) (lf 918836589168787514) (lf 26941055131685) (lf 26941055131685)) (node (lf 8486466157489772093574) (lf 119860995244116) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 14899937488) (lf 828743699054985236) (lf 14899937488) (lf 14899937488))) (node (node (lf 14161207443) (lf 3375461) (lf 14161207443) (lf 14161207443)) (node (lf 99517816152213) (lf 105564659515436) (lf 99517816152213) (lf 99517816152213)) (node (lf 61029271347279) (lf 124809065988128) (lf 61029271347279) (lf 61029271347279)) (node (lf 1941707) (lf 8117306065240637866006) (lf 1941707) (lf 1941707))) (node (node (lf 14698143899) (lf 1294471) (lf 14698143899) (lf 14698143899)) (node (lf 11584834534455804051482) (lf 7600896326860307644468) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 102762974726246480931749908) (lf 1044959921273897028) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056403) (lf 108856349163552) (lf 2056403) (lf 2056403)))) (node (node (node (lf 1597603) (lf 3293455) (lf 999900278654697520) (lf 1597603)) (node (lf 8412526040113556504708) (lf 15435874309) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421881) (lf 7822338327135587500096) (lf 106115691421881) (lf 106115691421881)) (node (lf 6241869909) (lf 747675606019473422) (lf 6241869909) (lf 6241869909))) (node (node (lf 9887797121270128132100) (lf 3350935) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 130304812884109) (lf 981896879556739148) (lf 130304812884109) (lf 130304812884109)) (node (lf 14027399365) (lf 139653412798566) (lf 14027399365) (lf 14027399365)) (node (lf 107598678076771388835266596) (lf 6936723450620822208532) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14295670933) (lf 3391851) (lf 14295670933) (lf 14295670933)) (node (lf 93696104730989123407855638) (lf 9371972904725949218860) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8191291231262545068174) (lf 1022420480646676518) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 893005) (lf 8117396137233185439766) (lf 893005) (lf 893005))) (node (node (lf 14832328853) (lf 1105966) (lf 14832328853) (lf 14832328853)) (node (lf 35738222026805) (lf 9371873829932193398836) (lf 35738222026805) (lf 35738222026805)) (node (lf 9003002018649834406036) (lf 6789068428839538032652) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 134705476960436) (lf 990896377800671264) (lf 134705476960436) (lf 134705476960436)))) (node (node (node (lf 1368199) (lf 3244321) (lf 999917870841004080) (lf 1368199)) (node (lf 1384489) (lf 963864888861179948) (lf 1384489) (lf 1384489)) (node (lf 1613893) (lf 125357211287616) (lf 1613893) (lf 1613893)) (node (lf 69825364451407) (lf 7969741115451901263886) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 113810124955787) (lf 3457357) (lf 113810124955787) (lf 113810124955787)) (node (lf 35737416622125) (lf 1144031963700510806) (lf 35737416622125) (lf 35737416622125)) (node (lf 13893197963) (lf 1022407285298987028) (lf 13893197963) (lf 13893197963)) (node (lf 108203214782563847118798886) (lf 7305739396888977145876) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 7895918115861830975622) (lf 3375485) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 9076653869361651925158) (lf 12482723886) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14027448465) (lf 122052435230768) (lf 14027448465) (lf 14027448465)) (node (lf 1958119) (lf 882790193923751962) (lf 1958119) (lf 1958119))) (node (node (lf 105014032031887) (lf 864793391962521658) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115557138605) (lf 8043618185729653817398) (lf 106115557138605) (lf 106115557138605)) (node (lf 122610110881991) (lf 936825693675978764) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056411) (lf 8117315080136474017828) (lf 2056411) (lf 2056411)))) (node (node (node (lf 1384583) (lf 3326247) (lf 8191210156016643063868) (lf 1384583)) (node (lf 15637881001) (lf 954862087652933684) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 126457528238156) (lf 1630279) (lf 1630279)) (node (lf 122610245099679) (lf 8191345238716696985614) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 5436219409) (lf 3178841) (lf 5436219409) (lf 5436219409)) (node (lf 12550824083) (lf 7600869300864496861228) (lf 12550824083) (lf 12550824083)) (node (lf 100344827939109294114897932) (lf 1022424877619511318) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 15638257865) (lf 7674539171474529533974) (lf 15638257865) (lf 15638257865))) (node (node (lf 12416393367) (lf 3342721) (lf 12416393367) (lf 12416393367)) (node (lf 101717107974297) (lf 14630469678) (lf 101717107974297) (lf 101717107974297)) (node (lf 14295916739) (lf 891816086956720188) (lf 14295916739) (lf 14295916739)) (node (lf 974947) (lf 882795691481792544) (lf 974947) (lf 974947))) (node (node (lf 1297071879269580816) (lf 12886007872) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 106115691405495) (lf 9371900852629469298742) (lf 106115691405495) (lf 106115691405495)) (node (lf 9076798002144061472918) (lf 7010591487311040937996) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1148555360443678910) (lf 8117414159328276348964) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 1204357) (lf 3260681) (lf 8560118003799113007142) (lf 1204357)) (node (lf 99517145063587) (lf 981902375571374166) (lf 99517145063587) (lf 99517145063587)) (node (lf 4362592305) (lf 9371900854828492554298) (lf 4362592305) (lf 4362592305)) (node (lf 12765570287405265141786) (lf 8117234003248553295886) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 11476770955) (lf 3178809) (lf 11476770955) (lf 11476770955)) (node (lf 26941055082509) (lf 1026922980225876026) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 9371981933915436531796) (lf 5973286983) (lf 5973286983)) (node (lf 843875) (lf 936830091722489876) (lf 843875) (lf 843875))) (node (node (lf 1220629) (lf 3539301) (lf 1220629) (lf 1220629)) (node (lf 134702591025301) (lf 9371864818334892130348) (lf 134702591025301) (lf 134702591025301)) (node (lf 100949364644900102929465358) (lf 1022408385884373028) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958091) (lf 846759197344661526) (lf 1958091) (lf 1958091))) (node (node (lf 14698111115) (lf 11543830572) (lf 14698111115) (lf 14698111115)) (node (lf 105016045559987) (lf 102266661453876) (lf 105016045559987) (lf 105016045559987)) (node (lf 121510330785989) (lf 1044959922079203408) (lf 121510330785989) (lf 121510330785989)) (node (lf 1728691) (lf 122052099309600) (lf 1728691) (lf 1728691)))) (node (node (node (lf 303109) (lf 3227925) (lf 972881979022753840) (lf 303109)) (node (lf 88858040197222780681601030) (lf 1144040758250029158) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953567416) (lf 7896134310629814681664) (lf 12953567416) (lf 12953567416)) (node (lf 14832853197) (lf 882783596853854222) (lf 14832853197) (lf 14832853197))) (node (node (lf 13758472331) (lf 3195205) (lf 13758472331) (lf 13758472331)) (node (lf 8707709974640019669132) (lf 1144026466142371916) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 15638077641) (lf 124803965386764) (lf 15638077641) (lf 15638077641)) (node (lf 128108474179749) (lf 8117315071340380995604) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 10256777027746147745798) (lf 3539307) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 105015777091751) (lf 837768490630152238) (lf 105015777091751) (lf 105015777091751)) (node (lf 8781650092016033906830) (lf 1044959919260631078) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941709) (lf 8117459187627968741398) (lf 1941709) (lf 1941709))) (node (node (lf 12684796045) (lf 918833289090400308) (lf 12684796045) (lf 12684796045)) (node (lf 4094124085) (lf 9371900851529957670964) (lf 4094124085) (lf 4094124085)) (node (lf 1761367) (lf 6051207673089068548108) (lf 1761367) (lf 1761367)) (node (lf 8523800631) (lf 972885277557686304) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 335877) (lf 3359011) (lf 8117414170323392626744) (lf 335877)) (node (lf 7046766631) (lf 1144008873956327468) (lf 7046766631) (lf 7046766631)) (node (lf 55531042086981) (lf 139650862661696) (lf 55531042086981) (lf 55531042086981)) (node (lf 14967070935) (lf 936826793187737614) (lf 14967070935) (lf 14967070935))) (node (node (lf 927828394321764486) (lf 3457359) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 11215908654132547092496) (lf 1144034162723766362) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1679437) (lf 1022420479438716948) (lf 1679437) (lf 1679437)) (node (lf 135805324288199) (lf 7231970434992514236436) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1253401) (lf 3473789) (lf 1253401) (lf 1253401)) (node (lf 9076653868811560468630) (lf 13690830894) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 14027432081) (lf 1022424879901212728) (lf 14027432081) (lf 14027432081)) (node (lf 16040911055) (lf 990876586591256602) (lf 16040911055) (lf 16040911055))) (node (node (lf 122606218043535) (lf 12483338298) (lf 122606218043535) (lf 122606218043535)) (node (lf 864795044787683500) (lf 8412580088802280210486) (lf 864795044787683500) (lf 864795044787683500)) (node (lf 119311441649815) (lf 6936714439023520940044) (lf 119311441649815) (lf 119311441649815)) (node (lf 761917) (lf 891802890870849572) (lf 761917) (lf 761917)))) (node (node (node (lf 1384581) (lf 3522861) (lf 8560181067388035842110) (lf 1384581)) (node (lf 3154468899) (lf 12080889908) (lf 3154468899) (lf 3154468899)) (node (lf 98531217785703672605851654) (lf 9371900865823608832078) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 122609976598687) (lf 675621311187435540) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 114358941237388) (lf 3293529) (lf 114358941237388) (lf 114358941237388)) (node (lf 31339638579237) (lf 9371756731943835041836) (lf 31339638579237) (lf 31339638579237)) (node (lf 114912724033677) (lf 846761398985261082) (lf 114912724033677) (lf 114912724033677)) (node (lf 1049465172316979368) (lf 82466593570838) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 14564139161) (lf 100066162417718) (lf 14564139161) (lf 14564139161)) (node (lf 106115288703129) (lf 15435874350) (lf 106115288703129) (lf 106115288703129)) (node (lf 14430134419) (lf 990895278759051324) (lf 14430134419) (lf 14430134419)) (node (lf 811059) (lf 999889283538255904) (lf 811059) (lf 811059))) (node (node (lf 87650737709102135901454371) (lf 954875280248963148) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 140200686117047) (lf 126456051843126) (lf 140200686117047) (lf 140200686117047)) (node (lf 1549287205854838808) (lf 8117396131735627300876) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 1040449) (lf 7674728330355460833316) (lf 1040449) (lf 1040449))))) (node (node (node (node (lf 1204359) (lf 3195149) (lf 8117504232420335550502) (lf 1204359)) (node (lf 125906229436579) (lf 14362402902) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362575929) (lf 8412697184591615311930) (lf 4362575929) (lf 4362575929)) (node (lf 122610245001371) (lf 7010438366023221690382) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 13624270987) (lf 3309881) (lf 13624270987) (lf 13624270987)) (node (lf 33538124849165) (lf 927847086958428224) (lf 33538124849165) (lf 33538124849165)) (node (lf 7047028805) (lf 126458199326806) (lf 7047028805) (lf 7047028805)) (node (lf 1892579) (lf 1044916484389994516) (lf 1892579) (lf 1892579))) (node (node (lf 10182981044251920580612) (lf 3457383) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9002857885867424759956) (lf 116559775957036) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 122609573945543) (lf 1022420480512458788) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056395) (lf 936831191234248726) (lf 2056395) (lf 2056395))) (node (node (lf 102815008776331) (lf 100064484048942) (lf 102815008776331) (lf 102815008776331)) (node (lf 105015911211163) (lf 7822284277342989189172) (lf 105015911211163) (lf 105015911211163)) (node (lf 134704738771141) (lf 1130525567025397852) (lf 134704738771141) (lf 134704738771141)) (node (lf 958549) (lf 891813885987192864) (lf 958549) (lf 958549)))) (node (node (node (lf 1351813) (lf 3162391) (lf 990899676335603760) (lf 1351813)) (node (lf 100616656707747) (lf 17046757502) (lf 100616656707747) (lf 100616656707747)) (node (lf 97322144410151951708749891) (lf 8043735284817523802176) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 14832853197) (lf 999877188910317582) (lf 14832853197) (lf 14832853197))) (node (node (lf 7527046280383705464964) (lf 3162439) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 34637904994319) (lf 1144027565653999694) (lf 34637904994319) (lf 34637904994319)) (node (lf 6107537483) (lf 1022439170599796748) (lf 6107537483) (lf 6107537483)) (node (lf 8707908163813707907236) (lf 855765297221992468) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 100615985504407) (lf 3391859) (lf 100615985504407) (lf 100615985504407)) (node (lf 135802102669479) (lf 837769590141796398) (lf 135802102669479) (lf 135802102669479)) (node (lf 12396576851988690042896) (lf 124807186710576) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 15906480301) (lf 828746997589868570) (lf 15906480301) (lf 15906480301))) (node (node (lf 103364428988556) (lf 1144013269854748677) (lf 103364428988556) (lf 103364428988556)) (node (lf 4362575917) (lf 9371972909123995729972) (lf 4362575917) (lf 4362575917)) (node (lf 48934106488855) (lf 7674521151578461880332) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114783975) (lf 999907975236206624) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 598033) (lf 3227941) (lf 8117450199120411656248) (lf 598033)) (node (lf 3825606697) (lf 116558836432942) (lf 3825606697) (lf 3825606697)) (node (lf 117111747289283) (lf 9371900864724097204300) (lf 117111747289283) (lf 117111747289283)) (node (lf 14967038159) (lf 7674674275065304383502) (lf 14967038159) (lf 14967038159))) (node (node (lf 2214731791) (lf 3244369) (lf 2214731791) (lf 2214731791)) (node (lf 3959873587) (lf 1144040759793533030) (lf 3959873587) (lf 3959873587)) (node (lf 51132727140421) (lf 1022435872601735188) (lf 51132727140421) (lf 51132727140421)) (node (lf 9076870068535266394278) (lf 8117450179329202356244) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 5972893719) (lf 3383707) (lf 5972893719) (lf 5972893719)) (node (lf 31339772813337) (lf 1026933971449659438) (lf 31339772813337) (lf 31339772813337)) (node (lf 1728595) (lf 1022438074040942648) (lf 1728595) (lf 1728595)) (node (lf 130857723298000) (lf 7674674281662374150170) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 999886538786652302) (lf 1144016568389681159) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 69823350956091) (lf 7822338321638029361206) (lf 69823350956091) (lf 69823350956091)) (node (lf 118211661586583) (lf 8191093036038052151308) (lf 118211661586583) (lf 118211661586583)) (node (lf 8523800639) (lf 6936804524210208047140) (lf 8523800639) (lf 8523800639)))) (node (node (node (lf 1646737) (lf 3522863) (lf 8117540277710028996676) (lf 1646737)) (node (lf 3959775243) (lf 918834390145531958) (lf 3959775243) (lf 3959775243)) (node (lf 127007486189767) (lf 125358150811726) (lf 127007486189767) (lf 127007486189767)) (node (lf 14967087321) (lf 8117243013746342936596) (lf 14967087321) (lf 14967087321))) (node (node (lf 5570207763) (lf 3440987) (lf 5570207763) (lf 5570207763)) (node (lf 64325255864357) (lf 100067101294636) (lf 64325255864357) (lf 64325255864357)) (node (lf 8707800064226900869260) (lf 124805575901216) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 909355) (lf 936831191234117654) (lf 909355) (lf 909355))) (node (node (lf 50031738707979) (lf 105563720556608) (lf 50031738707979) (lf 50031738707979)) (node (lf 864792845495894168) (lf 7084369478396991160372) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 1744981) (lf 1044959920737026108) (lf 1744981) (lf 1744981)) (node (lf 2056437) (lf 846767993437601824) (lf 2056437) (lf 2056437))) (node (node (lf 11476983971) (lf 13691314252) (lf 11476983971) (lf 11476983971)) (node (lf 140200551866527) (lf 7600977394952135344186) (lf 140200551866527) (lf 140200551866527)) (node (lf 14564368585) (lf 7305793435686459179020) (lf 14564368585) (lf 14564368585)) (node (lf 3227907) (lf 8117504231320823922724) (lf 3227907) (lf 3227907)))))))
set_option maxRecDepth 524288 in
private def p32744 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x26ec17682ef213a448c89b8bbb0c9e2eb284ec7d1220a2eb484e8a76a20b29dc0c68797220a2ee417782ed0c9226f44dd9139006212042a6913b8ea614b289cc649226229dc06781e2a20b19243e8864d220a18a45dd5137899e132c01851058c9a44145dd46d18d2e1b4289ac69f0eae121c3e286e2a247134426987230fa226f44dd912300620bbc1d5912f22672f0c898ca7707e24422897c3ff14ed44b63e087ec900f09a413286bc853b1a7c3518246848b2eec1228711051244243a4864f100e0a741e387650a0e26f44dd855d0aaa035405f8a7707e206340f186810389445e407892d0e0d091688b824490f31c1c165892f12a621e288bc3c72211442e3ec90958e0e253c4af892c859b0f1c5d1424597761d24260864f100e2bd43e88233137a1fdc5d1910b048a2f0439887b3222e2ef484a83a307b22cec13982cca12b1a743c282e9212a431413486bca22f1f4414e8fbb074e0e8c0bd8795222e1c92885c7d10fee2e8c39b8735174e2ef43188fbb22160e9c0bd8612848b1a7c3e88bbb0982193c3a4880715ea1fdc5d1829d137a26ec392824502f6445c5de912b8dda1d8288bc7d1137a26ec7dd83a304020bbc88f8ba70c62442c30942458fa21c941d48785040209141348760a2171cb434a8901101224cc88b4fbb87e229da403c29d0506442c403873905621d843768324900f0a0c39c910b1f761f4414e8233137a2f0484a86970f660e8c1ec87e712c6201c48e86cf12071b943b0480b9016240a894c601010d449e05e82b691fb254c47e512589a64482891c0a3034a44862688030a23f13242628030a16742cc47e42458fa2091c12287c705d20ea43cc911d8146112c0898030a23743e44b151198d421a8c01848cf9276233a88bc70704e62cea886c18d075521fe3e4814b06a10a7638a87190ea22f0c14e83d9221a2e8c88b8b9716760fb45c482e910fd4276324864f0ca22eec5dc81a32139445e14e8751178644561f58b3a853b1c24389829d04d2099438c91150e621ca43978af5177a2e9c15986bf09ee1da288ac29d0ea22f0c88a82690e821c6438482330fee2e8c3a9874f0ed22cec5d68bc10aaa2e9c25e82cd04f209cc5cb8af5078a3eea166c6970e0e24bc40288791236258416686d10a261f9a43fc3c707452036406887ea22b1ecc3db8bc104822e22886c3e5167543fe20d832c90f721ec87cc949123921f613c82ca853b2cec14e875117850dee1bd87068cdb11cc368429d8cda2eec14e864f10f90a7614e887d8ea62eb214ec66d1776130487f820103f21d0411989bd0e9e2f0412586970f66443457a8273053a21f45cb83c717460f9416787e721f20b2a889c61322231c1c4808fe9927624ca43ec27307d61f9c4b08805125e1cc4383429d84e61d048888b9707d61f9c4b0896514ee2014404892f10fa1c1c165829d05320b3c7f483f51745444638c871507460fec53b510d8e321c2488682b0a21f0fec1d1510d87a64422885c3c522131fdc5d1466d8cda1d3c5e0510785be0e32882c1a314ed1b0e13c839585be0e52336d0ff0d8644143d887bb0f661ee45c48bc3177219b438a8573221619b438a85730eb200bc4de848b095644242f551058d8643fc01789bd220a19243a8875304962f0c5d68651177229dc3e485730296441c2f584ab0915442e2f89109868e1fc2882c6c30d2e43fc1008741046626f43a887531676092c5e18bad220a1f9c4b18807123a1b442378473177229dc883c5730f9219bc0a585f0a20b1c6438a83d907d629dc5cb81a30755440e30784eb220323ec4af88caa1ff26f43a78246a1fb23ec4af894ea1f724ec43e50f990fa24ec4b250f7820604c287ac04f048943ce2078360a1e3227440bc939102d43be220848a8dab013c36a8246864b00fc13281f904590c6e18d8785064943b641a90eb929a21320c3c5730c4506160c38009030943a607281e6820f04240838798a1cf0b8c1d150e5829a1f240a750e385c20d42870c78b0f2e179a86fc5c90ba21e6286ec03d02e6021a86dc1f9045608a43d5831ea1b307e41154fbb84ca0ac27d9cfb3092a124c7da4fb39f76126c7d945278a4e111c24450d7873e07fc14550d58fa20a0c39250d382ee12e48684f6784a609647b350d1809e099c04350cf8c3e1c92866c94d1101176e2f085db0f31432e02884ad010d432634f87cd0f7e1e62863c7770ee61c1c367892f12a6246a42ec94d10b94316132804f03f20922861c0f51f2122fe4a588be8aa7154c04350c18cd21a2a85fc283056e06cc1d450bd8f3e1ed42b090bba1721f644a7880f114624f41c687030ef542e637c86fd0ef60e344a08949114d42be1f890aea16f15b431a90a78f9e196485341a191a21c1c4058934833b06740d08030a16b257c45150b3900a2582858c7970c5142268448628a15f1f4414183c5074d428634a87a50e5a4282856c14b0bd542ae17183228d771a7435d50a9825e070a335c7cf0ae619ac853c4cd0c4142964b088a592a62292851c2dd0719428610786aea13f0a0c1d3509d8ae618a284dc70712c20dee4a9892e86f30dec0408378a1331f341fc87f2a12f0b7c1c9509585d20bb412450938ac618bc307495d92be2572848c12f063d423e4058966a11b189c3cb83a8a117189c844c5790af600c2843c7c30fe9421613c827515c9) (ReplayFast.packedGroup 6 0x235a2e5c5cb0f3121ce1078872a35b0bc43cc51ab84f20f9c1c651a5912646928d4c03b007e46628a6c03d007e0b8c1e5832292270c14446c913127622321d8c275076245328d3c3d1063521ce3d286950e5a0b3c13983bb0d5a0a84488894910e5469616d835b0659468e38c8764a1f743ec45451a18c8616b28cfc2fd1f3946761078d1ea2ef45dc033519b80ce45dc058519985060f3415b51978aaa1d7a8cac7510fdd464e1fa8436a32300ec01f90178ec21c64159500f807e01047e390170d52403a8c7c74f0dbd463633c9158a3171d4c2a6875e923b15b431e85b291ab24744a488d4a31324ec48951878cce1a3a413c043104d031602180c48d9b1d0c36648279296209c0624815928e2054033518591c607a44578854a13f150c84f8066a30724444a48954a30305bc04348ef91de20fe4a5883e92a7247c480493f92a624fc3bd517f97162c041db8aec97170ee41e08b8aa2fb07a48b3d167108545d607581f0a19b23c441ac94d106923ce479894722e9207e40f90cd05ad45ee57b83b7161945e603380a922ef454c4095175909e07c28b9c0fb026d45c60b8814ca1d743ac40f4891929222428b7c7a5128325244a0877aa2db212c8b5c94b104d45a64799167928e213a8b2c91f1151458e021916180ce20544a3884f03d1457e46e9153929a207a897c0b90569441e1f38b74a20b0b5c85fc88703e22424429481780ce205c47a509f902a251c46f485f928e217a84bc0f3010d16d62ae80868b5b16b43c185b4925b0634476c3cd213d22b645688b1120919ce3e687bf0eaa1fba122c673172e41e45e187110e1a1c2447688fb07e62e8c39c910d048923ee85f87ee91db0eb412245ef929223b2122d105177619cc5cb9079178609143308bb90aca19945d684c10bde1cdc84b8ba7129e24b44af88fb0c1d44163398b9720f22f0c32d8244a13322c445646738ce61ce457a492d8c62196c5dd48939126247e49d891e8ce70ee4339895f129e24b45e190978e4e1c3c38687370e6a2e9c5de879d0fb218ac3198631176a2eec2b6865b0c413fa63349098925b4454339895f129e09d41dc87270e1e1c3439b8735174e2ef434a879d0fb218ac318863317762ed42b690b70c4e2eb40bd8749097a0e443bcc7071fd222a2339ca770772228c3bc8bbb0ce62f0c88a877917761974451827507720e440bd877917761c3c386912e8fc70fa4883467384ea29dc339909722a62e223bcca77114609d41dc870d0e121de45e186690fe6454c1ec910717111de613a8779125a1c9c3f187370e6a2e9c5de84bf22091de649688fb114609d41dc8727071a1de43bb8737174e12fc31887070fc2183a465c695121e232c357829f09dd456e85a894ea12f0b7c387870d0e12425c1c6817b07b218a43c487f4a2a71c343848401210d45361ed9106a2834464392466d8d2e19b2899c71b0f26189a892c4730d99117e22f8030a247130c27d510f8966021a83cd07914ed441634a8706a11b1f446c183a9211a0bb41779124a117159430750798fee2e8c1e387f7174641be1f88434a02b212c424c94b10913eee4288d9b902e019a6c1c7d10e460a1c144908a925f213c44dc947113520261e39138848b091438c892f17861fdc5d18b3b1b0620241f68b8914ee0f1c8874d83925e44ca404c92f17862cec40485ef1f7641e2497c75104890b36300868a858b12e40434245a2462f0c40482cd177617bc59d874b1b063eec6cd90790d1a14e42aa854d174e2eb425f872f048a408416282c70e0e145c497895311a53eee3e89141174617bc3eb83c7229a41ba6c1d1232265227e484889e90131f446c18809220a2f0a404c8092211360e4048ba30ea2456a438c6db0ded203e407887092671cdc3af4809878e0b345dd85ef202a2bd4398915f17861fdc5d18fbb22a6240440489330c8a2e9c25f8b3b0e9609cc8a68d830e0d454e2f782cd22a62eea8afc5ef0fa21d4459d87f307e62e8c1df82cf206942fe3c583a2a02b1ce42f782cd1776454c31588fb101e253c3228ba70e5e190c5da879f22c22f0c59d87d90fa2457c8ac8ba30f161efc3e1841f217e2f048628b8906f208d480a51618fee2e8c8afcfbb086945764998706a2b31d443f642cd83320b328a0c7f722810b363e882cd09a644be31c8624859b1f444de89bb224245641d482cd137626f489087d122b20eac3fb912f1785456e3fb8bc2a2b31f443918287211144863e8879705da0bbc8908628a2af1f443118797075525463cf8bb4900b20144a8515585d221fa8a9c6430c8a2ed45d39151897e424a8a7c46509f545361f68a77171244e60c69138a2971e143cb85aea28f1cfc8a3514985060f348a3c0bd056945164af88faa2871f4414481a7075145065e1913f8ea21fca878c06721e20da289ec10b02a9443e3e882e9221d44e63e882e907f60e92858c56f0ae200c22f7c5ef05120a1c39186490fa226f44dd90b11776066484450b18bde42c45e187190e22193c5d691318a9a1d92858c5ef0e3244c22f7d0b10bde2f0c898c64922471f44882ca7707fe1fca858d105177217bc5e186490fa21c5c3ac8bad0c962eec53b81a307fe42c41d55105a20a29da886c3bf15e944162f78bc30f8219243e883ff0fe142763e4814b06ad17be53b87d12262427488645e98bde1e242f4509d937a)) (q (ReplayFast.packedGroup 6 0x5ec1d5522d8e7e02f4280522b8f4e2502914c6430d21489e0cc908ca44b07f41145223898e18dc0cc8626a4431104244445f825e0b9422f85b2a43f15ac2d5521d836603da90dc26921e9439608590e4a433258447e91ea8ef7202c3bd521788ae466290ac10b242705bc0a6521185060ea2907c3cb075148363be87890bdf190c2d745c78b8e17bc47f520ba1fa184a904c09b01b143ce39590f2a33318b48cc9150a40f089c18e520592c223f48a852038c821a4287ed0fd0fb1480639887d8a3ff191434851fd878e0e8a8fdc02901a147e63fe8828a29f1904232856b0bf21ea42d5473b8e76453a8fbc09b01a518ee31d856d0c4147d6355858b23e723ac48a51f18e761ea423286baa3df03cc06b51ed8eb244b28f5c5650c6247a625f860ea3cf18dc31051d98eb247628f2c7170fd947564ab87d8a363158c8cdc4c10c1d46662c5918d91ce23fa8b9c80b21254576085814ca24f204c44382d6a24b195c2b98620a1e7115c35550db8e521f62856c7590fd9422613989108a5f1c5c2974b8b888212324b7c37b123525b602491d492bf00cc8cd48cb8e5a232a04fc04b013d25363e79088929700fc86d49498f72449247dc7cd11f5251e12f90f2928b12842a149438f9242b249ec3bf171524ee3e691b0927301148b946cd8d2e1b3249bc7cd231924d639c82b8924f1ce48cc49198e7e449a361c3e70d851aae34a86aa823b00d408e4213806e084a10ac0370429084601b821088b700e422d44598072116222ec03908b902b601980ac815f00cc05740a9806602a2055c033015502c601980b08273011409c4137808a04da09ec045027904ee022813a826b011409a4121806a0482061c0430185031e02180c68193010c0644239808e08e211dc047047508de0238236824700d4091423d808e08f208fc035023d11de024847688f3012423c4475809211d223ec04908f911ee024847a8d9f1a5c367485992be216221fc95f087d20664af8818921b257c48c40139272004a45cc939117121ae49c886a90c324e443048239272208a470c939124d221649c8884905b24e441648c592722382461c93911891ffe4a387fe90d3251c4344843928e210a41bc947106d22c64a388c2912b22c444a4877916221da475c90d11d5234648688d0922324ec8ae41f7927607da445c9491115239e4a488e69217252448848af915e242a45ec8af117924ae457892a91f322bc47c48e3915e238a494c8af12dd232645788c89213242449448879212221a436c90910d9218e4848862926324244b647fd929a1ff245bc94d116d1fee4a587fa90cb252c432477b928a1dea459c9430ef5216649e877a8e0f24dc3834857926a1c1a40dc9310e0d10fe459843e83ef21640fb481990ae07da033c81b00cd204e40c80669023204c03348019022019a009c8010025200e40180128fff1ffc00947fd8ffa004a8f1c4570e561e8c27680a7056e478610286aea3bf25a43f346ad8d2a1ab2357c6950d5d146e028851aa2e301348b851958f9a46528c7c69f231d46e639b91b8a2931cfc8a451b78e6e46da476c7d111d924b63e8892ca27f1f3489f51598f9a4562896c7cd2259439602690e4a3bb099487a48078d3a201a87bc03d21ed43be02890eea27b013489e41878f9e061a873c7d121cd149e0288526a1b3099486c50d78142435a123c04f048d09260278248849b013c126448d80a21232245c051091512260288488891f014424747f18f9a1fc23f7c7cd0fdd1fce3e687f28fdb1f343f647f58f9a1fd2843c7cd210d092e027824a845700fc11546258f9e1892311c7cf0c450eae3e883aa8c531f3c31446218f9e1882313c7cf0c4d080e3518202889b1a8422640d58096035206cc04b01b11b8e34f86e2829f01340a74151809a05420aac04d02a9054e026815281af012c06b40d180960342069c04b01a502fe01d80be826300f4098414d809a053235ec69d0d791b8634f86e08dbf1a7c36f46dd8d3e1b72114c03f045108c601f8230845b00fc116422f807e08ba234c04108d1119e020846688d70104235446d808211b21d1c7d107450e963e883a4874f1f441d343a98fa20ea235fc69d0d7d1b0634e86c0a2671f3c899429d809e0a728edc3ad087147663e691d88ff71fec00951d581de47528ecc6650fd9475e2838542a3ab125484f409f81a2027404f8724a3a7019c08e88351025474624686a108921e628e7c71d05120a1c3cc91cd8aea15dc01851cb8e3a1c6c0529118a0070d3c0ec83529e2f400c811832b1e2d47268e48f9908523e228e4c42b085a408a847c02d004a1352225c44b09aa00942be48d9838e070c04a80be8a2f1d2428b87e7211e236228dc51b088e122a28ec51d0cf9471e396820f0541471617483fb2139470e02885e8a38310ac7ca51bf885210b47d350ad8cc642b28dece971c12143474a51bb809a013c1ab51b98ea615243b2510b8ea615443b24fdf9c6210a471948a38d2e1d1c3dd88a29f9312f488548a3846a1b3a407c80f114522263ce87290d2a243c444894f0d5e0c242c487d89e133f7c784832b1f9121d649d8874a36f00ec02085550a0946d62609092a01f0f8416d835b0d2a1d1c3dd8235201e0cb437288950d9e22c449050a384f2428a898c753226146ce3a78760a3630ff48ca51af8aca193430848d79276) (ReplayFast.packedGroup 6 0x12ac9cb53b1908a04da9d7c91111520e4a9d6c8cf09d52e7e03e807b070123be09b88ef0be92e6e5cf8ba108ae2e6a9d5c0e5011a02a49d4d0eb03d14cae995884aa74f056c09b53a582ee0e029d1c0cd0a654e8634e86a304da08b29cfc26d056547d6395845723e94e7668585871a1d4e6e29280d2a733242440953978d3e1a842e7848c85a70af416951a58f760f84451823523494e562578468a72709bc3b04197807a065a9c8c7a50d520c1267fcd0519fe0bf4666538fa71e34142148d00a71f10ac2168d3a92db14344b64197820a025488c4193832e064c01852698f5649a2438c4ad10e1205e40b85f4a71b204c44f8946a717230c47a53898e7a1aea9c3c1710bae05429c2c1710bae4e0e255860290e309a44385381888211aa9bfc5df0bca1e629bec84d106a047287bc16d21ed4dee0fc8228a6f30bb414383a2a6ef1b8c90d86dca6eb1b0413686ba9bf737ec7f8829720694dce26386370c4944863cb9120929b1c8c14382891299185e2b28616a10f0ff4843534f88ae4d3a9b8c26b04614a16015822ca4db1d9c10292848ed347ac318926c8ecf1da43848766a32f1cdc8cb49498d2e25229b7c7970c3218746c183aaa6db0b6c3de8858a6d705bc0a951218c52134c89053698ae6179a9b3c4870f8a179a9b2c61d21194b7622786aa850b0a0414292dca6c7195c0c353618cae479a440c0e705a202a48a98880a6bf0b9c0838322a6bb0ba41d1535b8dda1d3c3af53598bfa1a3a9abc751225922ce48888b2a6ab19949185353a466119c22085e6a6a34624480534f8d56139c9a6c8d112294d2e32d87eca69309b41185347896611b29a2c2e10f314d0e13a838ca4771e5c997923b0751448e2a39122a683089c39e82b0a67f0b9c093831e85730ae415a821b050a00c299ec56d0c7a49628f0c44f23c149a639e9268a677053c2008150a6034c04233533985fa084299bc151266b043c0868798a66711d4998c8c9106114160b885d7029d13f6282870f09f9461607691850a7d4cbe176828707514cb61b0883b913e20ea162c26f05894cae41f813489eb1ac427a8468a5db4bb440853298e221c8c28042c5804200640bb82c4a64f1d743ad872491e710940f8405d80ca018402e88f30be94c961898130a64712e437b93210d814c1e2598737260d4c8639a86f6a63f1a143b2531d8f561b0229ac8c9108d14be2978534910f1d543fa42d39026221c169530587ca0f741f08bd290b74c1442d531b88b222f44125319826a003c11b5317895a123a31dc4c70c754c563be87890b5d4c4e38487170a014c4645e883c904f0244413530f89322052986c70f0e460ac21aac37508610d361aa878b06994c2e2c9859f0f3120de0ac80fb023e20dc0625309923e22ca983c6b108d14c164328238a5a703c49694837906e20aa981c44108ce17e491053018a8e122297fc6b708d54bf6079852301a94bee07d811ea5f307f411652f78d6a08b297ac341066a1e6242fc85f104202a2979c0fd023d4bc649c92ef90824bb641a811ea5d7155423452e9801202aa973c21525cb08ec971c86510b54b86431883aa5bf0cac0f9823aa5b7022c96d4829a2a620a295ac11d256a04da96ec2e700614b6e062882922a602aa069c09301e2034a96cc7950f0e0d4a96bc26b0455443e020910ea5ab1adc23652d3812602fa916c64524594b4658783b917f54b3e16f90baa59b040409a52cb81c2037c7c852c981220312963c0ed01c638c22a0c035007200dc752453d8a7a017c2a052c582e60c8a961c32706fd4b062c2811ea57f218c40952bd8672054a95dc3bf07662c2a457c8af108d4ae63cb85eaa2ff04540184b8b894e2e2a575c1f3042124f68bf893d07660ef457552b7823a4ad641a8840a5671d2c3f352b191160c1a957c2db24c54ab617e8dc8a55709746cd52a98f3e49ba953c2e907de0e92952c3f3078e4a92900c79f24014a961d283a70f161c643f752a38e564a0a950c82310714a7e224857ca53b12fc276529b8216053a94cc35b05b60cba94bc283079a0e8a94ac7c307fa1fba949c2e907de0e8a948c7570f8a121c36e528f841e1e94356528d878e10ca945c7730fcd4a261db90a2a50f0fbc1b583c30865491e1e29246a50b1b94356509186d60b843d683d1212149d61fe82e90f8649d43f746118ac61842941c4570d5d4a061138322a4ff0f2c873527d87964982929c12f24a51466260874d0a3149ee89b8724a40f1eac9035279881210ca93bd1cf0751069e1f983c70fe21fcc3c581a6a46f1d5c91b47018e02183a932c7a10e62499293ac719075606d41d1527381da07c2938c2db0f42498a937c72f0fb149b639790fca4d705b40a65269844e1af2933c7bb046a228c449c893065949961e087d8a4c71a5c3dd8940a4c30b8c1d250898e9a422292fc289074d497642c894e9f773eec0f3438f85be0e3a92dc17102a54506133824a834f1c641d141a5834e06941cf9140a4b31eb409785aea4af16bc2d692558f5211a2929c7ad063d4946171831ea4230f34908524f822e06fa926c8351021492e113873d0d8149262b0858aa48f0a0c1d15245898e18fc313524385c61e62920c375010d48fe14190e6a47b0a1c91dc289216148e610d82b0a3cf131c8f35237890e14b291ac3c321cd48ce2228466a4631efc3aa87eca45f))) (q (q (ReplayFast.packedGroup 6 0x712a66c7b717d91ab6394879d0d59532e32e94c98c72532248cc7390c8a155405e89190a02086c88f54c98af2064c31186250af6531e26980308af315e42688620a98b4b1418e54c3805e1124a5454c18436080aa5fc7930e4952f60c691e185c648422abc555017a4ca427e91e11231154e2ab8552a9771ce414182b087770eec1678273238d52e694a871926b952de2568488a96b18e491353618ae64d82905c4bf0c62482a2dac55b0b694d0e16e83b526851b4634b86d0a7f305849fc52778fa249da0d2c7d1034952060b09480a7ff12d49ff53e382d24f8a18bc173062d4f360b093cca60312a498051cf8fa2473a8e8c05123a1440e25f9102a4931e7c924541b8202506a22cc0e508b14d960ad81e8a64709bc99146198c324d92981c4af260546662b19198a42f1e8c90b494b84ca252aa55c2df295552a63aa94a8a90b058ca4253e582c64f929f8c0e327e102b607380aca7eb038c9fa46d584d21b529d5c15b27554e4e39c9392a967058408f52db81ba4b6a99cc25b267152c625c9320a6b3198c9ac443f8d3210fa0fbc69b03ed206634d8818928b03bc4a2549d82e25272a1ac26d2869523e256948ea91309b4a4444f5896e13d2290c4ad0a414bde13692f6a80709aca0154af84de50ca9fbc4b327ed50c6134943095d70944575532582e64c924a4c74512914d6e39a935aa597038c96552c781de4b1a95ec16f257924e60ac89388d9b1ecc36649378f8224da49dc7c312754e062539380a95b03c49d948878f7e221a925c7ab2495488625392208a3712a428d51dd83f24772877c4a721dd436601f90d8a95709d41f4838ca9531efc9bb535d87fa4d72a36c2e728d943360b290cca94f508436e54a585060f1447dc3f311f5528e85987e6a9431f1c371549f88d200a405f549d8bb20542447c93f111e0cb2a4dc4a101de2002a4cc4b50c05525e254851f091d50d62599434a92b16642d48798a92707248fb538ba71617d2a48c1f30425523e36d848aa91b03cc29281d183a247daa45c70f0a654b5625992d4a9131adc11652c181fa059496054878e721d8aa42c2fd0245520e87581f0a90316249e6547f88520b52a3ec42d03e151ee21581f0a8f31c2438c82b0a8ef218c4295475804611a2a39c88510a151c607980d4a89703d4a25546f81460284392544d8f525132290c6d30a42122aa36c2e5006151ae017822a8b4f11042d354698e5e12fc31884e6a8cf1f048ca52438fa2490aa32c19503224462924c6332491518e25e84e68bcf1a8434f87930f0e179ca30c4a909152afe5678abf0c962b5aa2fc0df109e20ac0f783e5019151763b78706a7cf0fec93e524785d20fbc92345dd8bba4f9c313545b8e9e1b729dac0fb2769516624d843d0a160cea97dc15925f5515e0b78339029951566cd945391ea17daa28c4672842110c296544f8eae4ddaa26c7350d79512e27b80bea893138ca23c08b01ba02aa153c2a70e495076285941ca88b366c4228938a88700e424d8d9aa88312ac04353f181224fc29d4d3a901554e6e0eb939aa87f12a42918488a87b21440f4543b909607a2a1cc53508f150de3e386f6a86b1adc37b543382ee0df29f5c47927d61172a18c6db04914df69be81e8a85f12a428f8488a85b50a449c542b909607c2a14d16703dd509e259846aa71308a49c4822ca84b05dca11c4b90c054cae99581e6a84311042538466a83f03a427080aaa813023405547f582c2502233ac7c10cea1fd2a0ec49508e9506e0ad917d026d50661378086a82f18f4a0ac56d0c4d4ed60ac92ef2769504e045941181ba0312a07d335029d24be0f3892f06cd50361a183490f31502e2558488a81303ec9e6433b8b8a11d2198c33b06621e6222cd153116e1162a03c56d0c45264e4c98991010d11662728459001a02aa987c049261d501600b801f010d0c5600a801d010d0c2e18a830b0f314fee24a850b0a7d4c6e0e693fa907720ec091401180220024272931b01551b4649f891b0da1500e185822ca80309bc37b431782620c3418b8798a7ff09b402080f509ee4fdc96a802322514ff60b092f2812f025c04c8724a7f7174c94d53f9806a07c4426884f106a2054003811ea7ef1adc23453f58a22031297fc4b325fd4fce16380c2a6f709949bd53f18a1a03129f7c07d010a02fc0148466a5db00d497653ed8e721d9294dc17125354fae45b88c08feb1d643fa43af875e0f7485151ed8cea47b29f4c73523154f9e0e6929aa7cb03f417e811c815b0a5c05653e38b0a45a60f491690be94f8635a8324a7bf05c42e9814ea7bb056c080917d02694f6e07e81650b0a433608f90cd0be917762ee810f029d4f660859170a7af00a406a53d584a207cc10a53d384de09ac35e52f182b203ec97853d180f601fc30153cf81d63eea9e6c1e921da047a9e5c4a70a5648829e4c039093a366a2d3c4af09e6169c23344218122030a206c415081a34fa20ec41d1a7e109c6aa436382ce0d8a20ec41d084234ea9e3c09b22314f16026804f25b14f0e6678d1b1aaa0c0466953c1999a059468753bf917e11da9dec159276b03ec09a4d97a76a363c24d8d96a77705a40b08cdea77320e408f53b781e2024c0684d1f81ca335e04680a8999f347c66b82f9199d347e17d82fd1a3d4b161bc92c506fd4ed6251849f1b0d4ece04980d4a72f) (ReplayFast.packedGroup 6 0x194462249338ea624caafac7490c9e1f9aaf9c7490ca21f9aaf8c6590d1957be9f687610de216d2af6c6390cba063c407868b02ea070aaf5c80f02ee1a2aaf4c70f0e2e1d82af3c07d00f60df2407c68b29321a32151c80f0545579618981c6abc70414a7155e18aaa1d9a370c74f0dc1577e34b93091145577632295db8aaa1a32aecc7492b75575e31c8670899306240a381e0816f02dc2648500ab971f142f546bd82da054230fc7350f561af20d2c61f0349423613c915a803f0664aab908d003e071400e806b23c202fa00fc1992aae070c846801f2b9557560cc9557038a423403580beaba7212c0f54559a28e1c642ac55d18e721d828adc38d22b61f62895c74f2255156639c876127da12dc1e985590871573e0988081045957364458304ab9701b409852a583324a922acc37706ea021c2ac8764ab93120422655c7809a012c0ee52b1a5622552ae2c26b28f24e4aae1c235114e0cb6448832c8e03258c3f341ed92aa253c4a091450e0107ae0f5805b03d9570610282a49267152449955bfa66a0552361c6c322ca228a895c735225556f613c95acab7709d4a7dc4bd29f556e6134824aaabb1f1caae55b786b210da446c20f251e223418455b587ea21fa8c6c58d231a183a941c72b250643cc10286e528f21d82ad9c6970e8622caad8d0b5121d56be0da8434ab5b1d3425e9116ab570dcc21b55a99202553e260954eab4f0f4c21a5167a2ce04eaad2c71905691aee39a86baa98f15e4a638620ab471ce415a551b8d2e546aabac3c72ae956861e8836b0865567e0cc92a7878e4a9aacec2dd04f20e4a10fc7ab043e0c829c6c25f2719566e87b81beab33070c0e38095035147963e183f7232922be0cc92108ce3063c0c3466f81be07a2329c8af0ca5133626686710c49061e33781868c47188c312878923c91af6a7386bcab2f2294381837aab2b1c8c3135593807e00f419154d182da5342a27c4870f8a513aa53c74f294d49de3e2927690f31a5c3a3823510f1544646791890d2a1caca8891e2a6e71cf49b9421f844a087c12354a78dda529c35d55918c9e46c2abfc8a52afd563e3e3918eab1b0994123558ba166466aac4c1e503c2026c06a53e7831a4f9aac3c189022956163c185f0ab0717ac2f4857509151fc6a5681de8cf319e43f855818f8610048ca557f8e0624faabec4af08d955ee08b817b03854ade07d8159256d55e6170812b06de0c7aabbc4b108d906860d09462910f19ec44354e7808200fc36046bda9ce1af2abac18d074955ce1ff927caae30ffc49652178ac6485a916c4c7245955be34b874509822442ab6c1e321ee4b4c0df5373844e4c749b99280aad71e1c17483fb29aa067c8dd819b223155a63e491ceaacf01448e6937f022955960c68406a02b40540f4527d831a49f2634c6330c5e31a2ab1c71b0f31553616f879f2a99068e1fd81a2833b18dc0ce556183c6078487b94ad0381557e08b81c0aabb1d5c36e520787aa481aaadc79f0ac221ea381c7030eee0e32aa6c5612a99556632591b4aaaf00ec01e81c08c2318bc30854e18c5e5382907c2e3241d3ebe7d7839b1f51555622b9462aaa7128c29f553188ae54c2aa8c4bd1221553e3a68910aa9b1ef485d486b90d62142aa5c04f00a21b8aaa4c23710d62112a3bd4770429551e0bd9518aa8b12fc2755543879a52d2aa0c1f9048d54fe1e594b4aa7b18e40cc9362aa7745b40f453a9811a03949d4553981fa047295bd2b702694df607e816126f954de87681e890f71a5c43d5535899a196431251ad805a00bc8d65533a3c632b28f9d1f30d5d54c62c7929d022e029c0df552f827e05e2a96c91f129154ae39686aaaa530f5405e9329228d0e3e1ed838eaa4f1d3ca43534da69a4a72a92c36f0256050c0bc5523a8f21d8aa90c18f0cba188aa8fc6970e8a24424a5c94b063554762b98798aa371d1488b529d8c5a4a729e9c3d50f56492c93482272502481c9e984b3126a02e486e55198cc6052c0f05373889e045c2c74df59bea137c6f8419d8cba4dcc2bc819caa2f063c9b9487b8f722502367c2cb10f61b3aa67c645299d54564318802a9830b94a6055138eaa1efc36f551184e22442a87c105026154362588466a9df18b4a77545582ca5152a85c0b5038953de1ea812b29ed530614094c0a9b353640d45509807e00ec49a5503835204140e346bda63a540c35e5507888a540aa82d24b24d2540e2598466aa03151c2618500a9ff00b40d452818f564a02a7ed06909c237daa76c62d29d953ee3998910a9f3086c15b54578216515a221c44309a953de32280bd038d48fe1e4923ea9eb01f403d837ea9e71a5c3dd8235111d53b63d1845729da53be2b194eea9e3462446791e2a9df12fc30a54eda6a21abaa75c70929d31c5c27d54e7843e00c2a6dd4d729b6119aa72cbc306b62fe2a71c17502611216028848500614716174887f238a099c123414f82e2053aa5fd4bf0c4153862b18614a9bf013402581e4a2af455c3918624a9bb32ac642864b1941201e403937b0db21af2403c8070491536ea6b8085096608a435e511f89fa1404020911ea9b300a42be494d86fe0c820d1c1a30cba253489083aaa9af1b049ba8228a9ab0ba41fd83aaa4730a0491c54d38fee326204ed20901b202741d454d18206053a95ed2bd02a605b418f54cf817a)) (q (ReplayFast.packedGroup 6 0x5aba4a5cb152d3658022abd34b2d2e1ca43d587ad0f361e143c1877d0e6e488c92291e726c2155c8ff942724f24c6c0d5836b12955aee3d68c41141a283c1d687830f021dfc3be953f182a0ee458f969b2d755b26b4b87290d2a1eb431796bf141e2834620855916ce2c7cb63c2732a9e46e463a56c18fee5b02b62c64f15795b0e5078a0d2a7d5b06b60934b147628fc61596c32a7e32aab61d34b2d8230ac57087ad26963264317840b2d2e1ca434a879b0f0a4f9c0c6956516f6483c59a8271077e48044ab8955119e553c4738c850cce5b0ab60d34b2d2e1ca43d6879b07665b043fb8c99195618bc2b187d912ae25544a788cf11ce451457096c30c92199c8cd8c84ad87158caee8c71097e115cb5896290b155b069a587830fee5484570551184f2553a9a5c7512d2e1eb43cd877d2c964d2c8ac91d90c925442b5fc62f0c623172b00c7392c015af624a8544ad771ce45078a0d188258061e79600ad7346d431790fcaa231ca434a8ac5157a2b548da862f09822404405918912b21f641d696b914aa1ce4530874d2a22155c55a56b9a11229822abc6450aad5ade1f99194a3ff15548ff56b58a5a4e0432284faad671bdc3b354cf897e22ca48cc0bd0aaa533c322932903122462b58c56308ae18b42c756af8e7251e43b256ad8cce14ba31fc63f09f54a2e3a484bd122222a44b2928b07194e6625f862d0ac61cac22b86952d16454490b890111fe4624467891111ce43cc27684e70e86163c12e84a301d205949cc534d88ae4d3495156ab8c721a32b54c3ed16cd5a9e566936115695a961dc8a54870b23fc405894112b2259c3ec83850fcd5a8e3db958aad4318e4853569f8c6643cc8c187d8aa63158ca9856998cce151e2a386450d195a5e3d5969719465a64b4ec7832a415a6eb4a830b28f15a663d58ad89297252c1a956978f562b64b4c87ab2d2e32b43fb8c4f0f5a324c31787852d3631fcac8880b12b25a7459683cf08695a7690083b92aea3092b4dc7ab2d2e32b43fb8c4f2d321eb4649879b0f0a1d4c2a693ed165a5684aba8bf5184a2dcc1f687310c5e09d41dc915b05be56845fa56998f565a5c65687f7189e1eb4649862f0ac61e6c1ec8ad907ea0fc45fa8c250f6e0b7cac590bb18fe0ee43a9854d27da2cb2b4bc7ab0efa45643348ad8ad2b0f4421c569387ea5682aead2232ba95a461e88432ad1f0f0c1d2568d8c8a02f439f9426ab6b1d449a554a386d656d28d7c64d294646ba149c29309d94e669cc86eaad1745449a892a2a45b15549165689895612328a3c3d3228d44be39c912ea5434a8497d5687825a16b2b42c55509f9506625b9418ad0715b431a8620ad0319748f3567f8ada5482b3ec6e5251d59ee2fc856b128559e60ff90f4a6331cd43b24843908621a498c56778116030a81dc42d083240eab3ac0e522c159ce22785aca49b059407e924cace343cc22b934cac5317cc2c39628acdf25bc451566d846a3152b35c6e50ecd59a60cc9534aacb4a5cab29210accf1cd489856658e0a13aab31c5650c96466aafcc6352bf11d8e39684c30a921d4c3b15177a2ee347ab2cc8ef0006205a925c64b0ed10a161ea812f2496596494084610509598607d92ecacbf12fc488565d876e0ecc5d2485b84a2216aa90c6392a4157ce3da95f2a5471e8c951557587e255d2ab5c71d2ad543ce3d190f2a51f1cb4947540383fa500a22fc78508bd596e33195f0acb31cf41ea812f2496089c15b928108c202d4a3649138e5a4a3c1078912acaf115c92455c385be570c8d556558cb61c243879653a6961e24310565182ee0dfab27c2790ef246aa896c66122595936931881aac9719a48ac560188721d941ba9600ac93241484c83b0ac8f10140f056458cc61a2ab21c5630c5e07b43ec86f90df6250447f9092a84f155428084fd26261314a139196ac830f9c531563f8962180ab1ec65b22b21e248f352798aaa49e4b058690ac0f1554b03563b8cd25772b1cc26d063558de3a896358aaa1cdc3b256338cc65772b18c62f189958be2aa962d8ea24fb2b15c077007e00f403a837f063515661e88558a4f30f4493c530d8dda1afa0d0c4bd034108761e9821d2619200e1f38b3c8f83242440146798f820fe433c562989ce589e29c868ea3570b7c8d55625831e077a9abc66126ad4ad607d92b4ac4709e41c656218bd212a4ac155f78f8a57dab0fc44108d158763a98530a5bb1d24a7d47638ec613ec37292dca20b03ac882527b8ea649eaa03c63d280d545632190a891df057c47753d5806e54549ea51298f5216cc2d784632251586e2d785b30bfe11a2b0cc1f9291155463979550ac2f1a54395960eac2b195caf8561388d216cab08c7392261581e34686910cc653a4b038602ac1f1d2c13c8910ab9b5734453560d8a9a199c346560ba9d2180ab04c4b10b65581e0bb8175086658160e981c2a9d31cdc2aa84b9096253a48cb5205a40a1f9aac5d5f50c9e562aa58c54d0d1e10e489887670e1e52c2afdc26f0ecd52c691b826f296157c632195faabdb1534af846718c72063c32e8671280e57b2b01c44f0b6549e61bb9278ac030ddc2da55ff8bf2197c34346cd8c8657fa237c46f0d9957fe2b585f924b157f62f587c521dd57ee2fc868aa49b493409055f18c7257c242dc1f310b60852afcc65d280d57de24385f0988b) (q (ReplayFast.packedGroup 6 0x5ad21c2d6970e521a543d683852be618dc6208b0f188e4d8462584c10c9e46d4480908916a518deaf984d70f0618dcb4096a68c6f1d24283873726965a5c39486950f561eb41e886452c0e47fcaee91b7284e53a4324867d0ba602ec3f385fd0f6e1ecc31b9085299a2bfc5a287e1236918de3c2877d144e2fcc653808706d609041a9438987a210d21c2c7ad07b218dc1c483850c5e3104b5495a117d918de1ec87832d022a9431b878326c25a049a587ad2446568493c438998962dbc1f583ed18424a1c5f9438587b21d24b4b87290d2a1eb43cd87850982193c3ef83850712232c1f58b6715ca0ee4b5c48cb982a2c2c5a795910fc309ccad44389a46a5a3c138817b22250e1632784c10e925a5c39486950f5a1e6c3c28c410ac65644b5c8901070a0eb44888bfb04e20e8a18cc01f0f561eb4b464277a066399415e901a834302f449a401fad821eb400f8c4107a21eb462086110f5a317458f81a1191e0c641dc827686331eb46208785182a55d45624277ad2e1ca4318879b0fb2255c25f87ad2c2e2d9a0d0c7ad0f065484562401fad825a5c39487ad0f361e0c13b88a911d224044ab838907a2007c0d087d90f061eb40d08611132e26543f094b506322c2a3f0c611162a2ca492291510a9a19243f046118f561e0c3c0877f0efa1ce4a84843906160dd41bb96af28f216d42ad87612a961bda18cc783269654841c18a552b4e10e4148c36b08110686b5f95d8803f5a5c39487ab0f5a1e6c3c2894b0a72156c2ae854d08da184400f88cb0c5e564462c8c0d22a255d4b62401fad2e1ca43d6879b22861f643d69143051a5a5c39486950c72007c6018c0d13ae115c3a488d903420c641488ff8a28718ac319801f180518461dc82750fc61f643198610a10b0dacb4a494bad2e1ca43d6879b12961f64b5f863318ce19c455a494b851a1eb41dc894b0c565afc3198c03003e319a4a5c94b2d561a3c46585f32d35252eb4b96cb1196195c4a592410c7217cc348494b8f0a1e0c8a186392ba9232e3c296cc8fc35a5c34785f32d36319c22b92492962326a1c4d6970e521e6c4f789ed186618cc22b87d907120ee45fd953f1896158c25f95912126162c61d86490be613be2a6868e87132c3c39c9131186618cc61d959118965a745524277ad8209da149cb4507d22d3a13bc8cf23125a5c3948695071213bc22b92a304ee2a9446582930c262af48c49697254600dc39486950f061f8448884bf2d422b523f0d6970f361e0c3a587e1135a4e64b508b6e91971e6cb4b9189119629522abd085161509de13b85568527233c25e829325b9155e8c496970f362d4c2ab8ae511971ce41e792828aaf4624b4b92a308ae233c39485570c271c141494557935a4624b4b92a3006e1ca434a879b0f0654845b784bf27321f844884277a3125a5c95190f304ba1b9422b87290d2a1e6c3c1874b2a4209dc13994fb122212fc63e827b8a9a1d9a13bc8cf0e520bcc2ab870504f609dc27384ed042203a442f4557a3121ca434a9551122212fc2ab854d18f9155e62591e7165113be1c48c330f0a595c4fe89ff2d2e1ca434a879b0f06155c2778c590ea6580458a83b90fb2253c85a94ab0c232f84b498ab489df1d2448884c124d90e263c196c92bb10e1eb6096970e521eb43cd878312ca25844ae9189119e20141c385390a9a15541c487d92d925764277455784f22d5a277c7290d2a317463a8c8f097a5b0c60a960f16cd0e2647e96970e521a543d687d709de3174b5d8c75097a323c3a4864f0c260dec0bd82710712483c60a44ef875a5a5c394879b0aae184462c84572546232c277820516361d8e05389348c230eb4b4b879b0f061e043bf877d2b22184422b89ff13fa319ca9f8c030772252a308c3ad0e521abca31820513fe27f4633953f18060ee458a94792c01155e619955518750e1eb60896512c223f44b188e70f561eb43b187d7070e1914b4691b72cd6155c4f78b0f07722feca9f8c4b2b2246e461d45578f5a19141d691890f36581c8ff95dd0aae17cc324861115a959ae3d687ab2d1a5a5c39486952d762c7c64796c716cd0e1eb60896512c21d8c8c496970e521a543d6879b070e310462e96bb23ce323c58f84bf16ce1d2cabdc27306f50e1eb60896512c21d8c3eb896311ce5a5c3cd957b1866115c1c3868f0be6162c2b196ab18950e1e4f689ef11fa5a5c34a879b0f0619248a88c4b2d42195ca9f8c3b188e2fec3a495510f6a15841c3893eaaf75b044b289610ec61f5c47e896311ce4624b4b87290f5a1e6c3c291e72af618e4b35868f2d962ca41dc96cd984255d456a56cb8c9256448a88c590cce2ad2b35c79b0f5a5a5c39491e72af618e42f9966b2d375a5c3cd87850ac6162c22b8b150772595e6019575156955ee1d6868d0d2219242f996572cd618462b186112af61632b35cc672cd643cab2bc3ad003e195c92083b9162a595c59252419806595c60d4763900a4624b4b87290f361e0c3ec862b2d921d8c92095d98c6649b66339521156949068c496970e521a543d6879b0f06283c5068c4118ba323c8f390a72a7e2c7c63a95d918291d8e3c187631896548455247638f561cdc3d69427017646dcb46934b2d2e1e6c1e8960723fe57742ab94e91652289c3b1867d0bfa4904b4a51e7879e479a922cb1b1652193c8da51e7a4da) (ReplayFast.packedGroup 6 0x93469496cb0d3e1a8c20d824d18a210a469556cb98ae59b6628966d2d530f1c21c566dacda30aab4fcced065634bab36c69f2d82314465788a3123622948ed91aaac630f9cad8cc29046a2d42ab5c6631129257e14b895ea78b122c6c24c5198a25aea51bc9cd146e08d44d9539da73a33329c7c423084a34028bfc19b033e4462899d17f16a92e963d18ba49a9344cc6a446938e3a1e54349480390062e628cec1d3075145feb368bdaa2f72ff41f38bda9a3321dc1524ce3a51e56c49a14cc18e261c2c3b08765271e32f613796a6992332ec2718d8698ab45ec1e083b91731106eb5d841b18a309bc389870b2d512e96394969e90f726c44d9946488374e3c20d454999c6358c17e8d2688375b2c2a4841b278a1e543c089f110f60c841ea812f037606dc5888c43032658c465e4af784d2091a43dc54913e25b2c20d93c510f62bdc3c9871d0f2a1c2c35186a1056606dc05a81b122fd21ee2a48ba50d3a31443ce89f10d3e3154b65841b075a4f1438e870b0d461a8464882b3017a0f340de80b5186a2ff40c9803105ba31340a493d3189221ec4aa4c918a9227c4b65841b15ef0f5cab58aa688371e5434e8781063a106c8ce8c508d2751941d44549ad965b0421c854915ee0eb49e287130d3a1c2c1e3843707b20fd4b5d876519220d1c3498c2716a2083c68c8d17057a33042a691ee8d271e8439886930d3a1c2c16e82752686456c454862b23124a3c5168b75032632948989511190134961f7843695ef2bdc21c4cbd9a96349414b8cbcad9b096c12f8d1895ef10dc1e883f514f1152621c854907a60f4457b454988720f1c2a483d9086d152621c83d30a912cbe389870b0ec915263d08439075a4f14b60871b0d261a74385869f165e266c5998b0d0e522b9c3a3928904f222a4aea9189122218ac3558193089e13645958b17098213ec2a48b1cad971c4c38596bb04da5aa2b64c3cf08715b1e12f80eb05ad467638e870b0562106c5d2919d16215b0e34f86a10bae1232b60c6e52d771c4c3858760a33b0f048ce53df806e096c7dd41938d461a840c952d983ae4f7a648cc9125b15ad616e83b7060944ce66885871a853246134829c8327064c899441d991631dc3258c90883710746848d05083634028bbcd0b197633ec072816122ed4f1e08593c6ad531d94b53c4b72a115a8638887190ec15a7607290ff82c2079a5cfc80921fe2e7aa6ac289033e5352616c4bf098230b284bc4b5212d5a6e7ba8f95052e3742121c02f0486122aa45c0cd03c94716384948aa3770634a6a50ff831a43fa8aac6632b1143fe1fd814b00e6005487f969a973f0fec8aa87c905d246ec0a593e7031a2e7c1d591c505125a6e06a81dca5634ac43ec56978eaa1efcaa554a18e9e5282b47c4ab096a14b2abdc7312af557de25593870bae00b4244544184ce43d2090c121001e08528e2c14b0cee0feca6a926d051247148e695f6899b18e4266526b809a01442f851f9a3f2031287fc67703c12486195823a912b040c935487d80a25102406c74d05be0f6c3de82350cda246c49088a5101a22548d590ff10f95a06af38430acd72a241f68a60acaf0b8cb47517383964f62455c9530cd921ee2b2887a85971d1c16546fb91561bec8b95617a28a1dd48cd560787a25452af7c34f03960d4aaecc65b2991557e053955e895312a424655d585ba1e848ad55638dca2522336c7b90cd918a63e795630c5157363d987e6ab871e2430e87ecab53090ca5055a18f76570aacad3432a8b4294af9522b8ac648aa267c4cf019e14daa2ac0e928a942a61e890a8a8bb5174afa553f8eea1dac3b78777217554761ec9622aa131a7c34e86f6a9af1cbc3189544a947255c8c4928ea8c70ee4a5553d38e561e749b0c6310fb1111e37186df088e52da87dc4610f521cd4a6b42cb87ce46ac11a90fb05954d2e16e9289076e1e84ae6528384de0df293cc26d045549b6176828707553c2e14b8f0aa4930c7413392c4a48b09cc1678878a48311842d9466d8e8a19b247dc75111f548d61f8892ca3cf025401851d58f9e54728a1c01f007e00f41905113831a483a80dc01f267e049c96b90aa929b007c03b803f007a01d44a64e658e7a4f4a5b5cc052cc630425aec76919152d2e3a7937689031a54240494b83f60a2a465c4fb037a13fa3f0d0f50c7f0dd421c44c7898e1cdc2aa863e8f5b18e489243f787ee19ca3d5c3eb07da2f123cdc3ad0dca5a7a308cb6b0ca22d722acc2a501ce0a82240c72d21110e26240852c870f1d243a58b4a870b0664aca920e85230f44b4a829108690c663a787392a1257ba00fd34b2d2e1ca43d6879b0f0a5b0400f8c9918ae0c646388633070e2cd457083d10ce255d46558c2b097e0e141dc94e10fb205ec4ab8955119e239ca984387a696007cb608c57079e18421c2c4570c661ca4480880b2312233c4ac92a3253a0a7c3ec4319a696007cb608c57147e28ec18c855916690c6600f934b15c2007c9a5831918565b0462b87852ae90c6600f934b16f646e464287ad19325a5c39486950f361e0c1dc83192d0232ac317951123a90c6600f934b15c1007eb608387003e0c641c287ab23720e243efc6492bb90e261c48b610e961e1455e87e70f6e1ed45f394a318f50e261ec83888f570e143d587ad187618dc3338aa48c6f130c3a985550e6e))))) (q (q (q (ReplayFast.packedGroup 6 0x32ec072829d19de1c6c38585030c4e362c479868a853b0b4467d8d171a16362414e941a91e7075c69042d19b12342c0b4800f19b20b440d681ab199635b465d80df0272022c0549153109a23ca690cd210c6618c45614d21955e18bc5554d17967e1a4214ec5b70b7e0a7259fc00f19b206bc0dd81b919f635b46858cbb0272347c8a9884d084a07aa59ec0e5283521ee3c38793009a01442f644a9884e4f3a248cc29183611cc60642d382064b62168c04b12050a766c282498d3e1a84254422da2a6335a09cc29b1a85003e007887b05a2355a007c22d10f6355c0b1800f19de03ec1248cbb053a047468b8138853b21ec6ab869d0d460bcc17e82fb1a4235b4155822e8493003c67780fb008a08b46c3887b1aae058c01a869d0d4603a409c811d05e60bf469093a1045e350c6cb828d0852449a09cc0fb008a361c43d8d5702c600d434f86a1106620e441f8d9b0922365c24a8d85091a16dc09c832706560924698400f845a361c43d8d5702c600d40268b3d053a20e46618b3f1996010c408915310ba0b4c69082fd27ca047467d80f9001e08446978cbb288e0a7c6488d2b1ad934be35186a10076479a169c22d1b0e330c01a8b3d10f6355c0b18b3f1996010c4089153053a20e402681170f2a1a8c3508781007e0b4c179831f023a03e407e803119f6025465d8d2f288d0b4e43d8d430086355c0b180350d3a1a8c192822f1a620a341694b3f845a361c661829d10722cf4026887b1aae058c01a869d0d46350c6b28d21007e4f1c67d80fd023a0bcc17d8325274208bc6b68d311b1e0a341558b3f1976454c6aa4d65853a20e46a1822d1b0e330c59e804d10f6355c0b1803505fa4f9408e8cfb000e003c9e388110076217465d829704210a761168d17045a361c59e887b1aae058c01a8d9b008e34c46b280850539359601a822d1b0e2cf443d8d5702c6366c0248d85118a1a7c35091d709152cf624884a1092a2cf46c44d55811a039c054422d9a1608b469bc0eb1a8508b643d8d57085608b2168c25f1a8508b643d8d5702c607c443d8d5702c6213c428889b110a34a46908d4304be08b41798368845b21ec6ab8d4304be058c01a869d0d3e1a8c35093a1045e0c941168d8f051a34c4042930f05a2361415e848b0a46332a694c84f1136058c12d82fd06d133b6075947c90f733b443d4cf9811602a2676c7130e1632f43b048df8fee27b2441c0eb085a3eea43dc117006a1e4c3ca86a30d42361c67c8d291a62011c68b8d4304a6342c0b08ced1b02220c15e8ccb0096237c69b803b01e2024c018887b01a134de46f8d291a62350c129804719f200d465d8d3722ed237e6a18d291a6200d40238d1704a6342c0b08d8719f233b46c08883057a332c40a88df039e475c904488399f22054441842d05a933b61298047102a220c15d8cec9a6f1a74351828d052e4b5c6904a3781fa28da697cc911a5706d46c54cf9892233e2694c2670539345e6618d8699f31a7434f8cf89a130374b3b4cf9a802365a676c0ef082e0b52661c0ed1a152f6e07681e896f316dc34f86a10b7a17146c496891b092cfe023825710212cf6b618d84954f03ec8e94a3782c204724f9c08b0d3e1a849fa94111b0e141c28994611b09273602691ca9397062c88c49b387c62cfa401c0df01d6330a20dc2692d4d0d7e673810319a1051e35189f30d3a273411789cb028e106c34f824d146e345c4d9838307ce0d7c4014a378d4627cc34e89cd045e272c0a38c510652346c553869f083628dc59e89cb028e0f6438e87952c6208d41d58a3522fd26ce5bc869f0d46106c12689f30d3a273411789b31396051c68b83c710062f6c1078b0c96f31a7c351841b049a27344f989cb028e0f6438e879507463154ad88d2e939b051c4f989b31396106c62896c10d3e1a8c12689cd27421c743858b7897b7441c6134b3d828e272c59e964115352de61e982b0967b26cc0a383d90e3a1e548fe4aa786be2cf24d9c9b31a52272a4f9c9cb028e0f64628871d0f2a450c5bc8bdb07ce0f845538bfd13e645fc1d54bdb93662de60a383d918a210da4e6cd65065234da4e5c14707b2106c62889cb086e2f6a4e5c41b168e106c4e589cd028e0f6438e8795260a0eac8bf8a8a828f106c0a38bf8920700f435186a1013604140184147828e2de41e98902999f0b7c664c27522b5240e5bc8d2b15ce1a745ba81470e261c2c1e383d116a22cf44818ce296f334ac4d9ccc116a921ee0ea811486bf2dd41078ae684931a7c35182690491051e6958b7910f635a46288d551366106c3ca878106be33b4667814722860c7c44a810303aa44646848cc90112059c06f91330185051e0a38b3c999f31446aa842b1a110d7e0a38c511aaa106c3ca869f0f020cac69790c5063a2f0a0a3c41b0d3e1a8c0a3824d1a5d051e6288d5506be0d6c179841b0d3a1a8c1958ced028e33e4040816d045a333a0a3c2f318a2355434e869f0d461a840818ccf274208b46bf80850d9635c4246814715c133e60a681cb03aa33e46848cc901be1084899d16b285526ce026804f2d3d21ee4d98d2b0e3a1e5459e83b716a221ec1d449b39a5626cc5aa8c51087126ce69589b30f2a34ac38e913307520ecc5a8513398a21e548a183b328ca2d425bcc69f16f234aeb368d299a521a7c20d8cc1226534a634f86a30836) (ReplayFast.packedGroup 6 0xb2e13c82ca8b6328ac4eb8ce31329137611a866c89b748c4330848889b3138c81e435f803e42aa00ac35f141a354426b84d9002a007c51585b1123a1e746978a1d1a62289226ccd5109b2345c26e84db1355137601d803f11be0f4c49a44db937626543a58273145601a61e0872f0d2a01a226cc35f141901a610784db21421364932895710ea01a448844d989b2139468c870689b70f04397890f122e242c88b887712aa0a9426e926480d3136c152401580d2005c00a801b1a2e187a6a8c35f141a19044fe4a078f4226ea1afcd5106be237a3cdc3c7252519663cf864f2d710d7e4e38ccb13760d7c66889fc86bf26ac3a586330e5e1e6c51886971ada28ac39a8d7f132a09cc1e0920112ae247c96e8911140e12ec25f835f0cb228926bfc9ab007600fc49a892705660eb44eb827107d657526b6c79b007600fc03b80790d4a352437b89950e72405a3cdc72f0f3e00ec01f874f1ad228ac6a489950e7224d43cd87609ad31cd46b44d6587d64a226a8c7f713da35944d583ed0f3e01046a889d705be09e426389fd0c661cbc667915b1aba0edc4dd4d519aca26ac01d803f0082249c6b689bb132a131c4fe863324ca255c48f8d711aa228aa6b8c03f00821cd435f8d690dca228c5184d6d807a00fc00f83c3215535a601f8041261935965128d651ad20b6c4dd4d699aca26ec31785630f3e35a493287b7135626541f687392b1644c45034d6980320c9c3db895503da498c327864d140e2874a278a309acb237c3cf8d5d0e623594667862f144935966b283c313ad359600f803d007e42ac4eb4d5d807600fc4ca83cf1269355e317879f0e5e43f48a84d55831e555a6a8c4571a85352622b86331a85351e2b1958a9a8b21d48e34ccf87d20ee46674d43a4ca460c8504d418f464e6269fc79d0ed134de1e38434905301144144d338e6a1afa665c2e1199516c601e80410ad617e42d8491d807a010448e4d318c9a1da2697c03d00760eb4695c643038d190632091b69a2f00fc02087a90e6a1b02685c69522dd0a6e14d8fdc99f71cbc9054bb1976258aa67acf6b06023e62678c9bb06b6271a677c77d0f1216ca664c7311991339e04580dd0a0659da66cc7a323e9334632291b699970dac8a14bb1803e0b84ac94b3f930a19444c144a7894e587a401c1c103860abc05f465382b64caa292d0f70b2a168c3cc446f8f864762206c7bb2bbd0d7e9f487530a9a1b94237852c84931cac9a741978a3e04d20c2c58727690516a1c8938826b1a7c3509460825310f423a4093aa9204d202dc0eb01da1e4c3ca8803167e351c0258093007644640a2813300b6352c0d981b90229016e0758803167e03b46a38145009600ec049911901f2016c00781290b1233440cb8cf5030a141c29285231aa2351430485c50ca604da0c2cb3f1006036c9d94129967e200c025862b0076024c88c800f089e1e4c3c08185025216ca0c2c0eb167e200c0768d4701b606140a2804b0076024c88c80f90492354429280d4849307ac425883f274e16dc2e282491a89061631580eb10062cfc0768d47028a003c22787930e16061406990a722462b0c3188aaa830b18ac099804b0076024c88c871b0f261e540c28d41039e076c67a81150c4e354430481b7024e34fc1de8bb0830b10340c281b719a1061609987930f2a045cac34145809600ec0499119001e113c3c387930f2a1e041af8ce7022e04e49cd8cf50c52354466593fd106620d4424884d03d633642d98d4b0c122b0c0c2814503aa2fac1ed8d4099b306f49c78d3e9997012c01d809322320d7c08b800f089e16246a486851a95330e07e93cc997712546cd4cb784de443a648c2631abd22363d2888c96f3109c7dd4b3f81d6039465b48178b7e205a577c049008e34ca412c8251b2527ce0b38d5c939b54ec21049cb820223ba007c00f12072cbc34e86a1095e4baa479c26f21b9220615e888091c7056495a48318312272a2f7c7930f0217ba414c1592cc1209e436882e904b36642df8cf08a7f0ee43ec42d3971e0ee457742d18a7e209c46d429d9b3a364c2e28cf0827301340858d2e801f342c1698d8d053a33ec1688ccb001e336406f81ad035635b465d8139011627cc281c82901510b4e0078cd9053a33ec0d582d2853b0b44665829d0a061a0c9cb8d0b1b0e361406f849527e2143441888e30a85140e1688ccb053a1e1c389869f0d4236346858503096a1fb40a388250a0e144c9e2482581be4b248b5884b0fee07aa281cb3f0d190b4e65d82d119960a7459f8d8b0d064e5c6c38c911b0a143496d42d1967e362c0078cd90096240c67d82d105a633bc685815b0a0632ec64893a88a070b442818d8d0096003c66c89030e162cfc38d84fb0f26189c6c5803d0d461a8404980310252348433394ac8a070b446c38cc305a633bc5bc804b001e33644818cfb2836342a169c2d11b0e012c0078cd9053a2cfc6c5803d02060b4c88c8d8d0112024c65d8c9101d202ac41288e327f6361425596c285a32cfc3c9871b0096003c66c89030c4e33ec14e8d8b0f0e1c4c34187ed1b1a051c30487e51b020b4467781d515a90b4614e8d0b0096003c66c890319f61a0c6c68b791a6e506a14ec00f19b20a740db8d6d167e1f5c6c5429d85a2342c0078cd9007a32ec072829d19de040c4e682d1167e1e043c985ab1a16)) (q (ReplayFast.packedGroup 6 0x4491d4d558022448230cc0110c31354600891cc88bf004422f4d458022473a46cc01111b134ce008911c9a5f00446c14d1f802244da68cc0112161345e00890d099e300448694cd18022432a018c0110061021e0088086902f057c40b4a2d8e9628b226cccd109b24124270903e89b3139426c4cd19bd637a426f8de4998708d46614ccf84a6097c808429385260fb41f58bd099971e4cb01800e8f231e7486d42ed80221e4417782ed050649ea661c66d223657ca3c7c7930f121e3c3c195be8447021427b93ef044611b265dc65f2961267e024899e815b0964056435181ca0d42329c1010ca52ec63988cce80f30b7403c4a4981ca4d9251dc3b72ba928d639595548c271bf43094a318056406a516c7b5235d28ae3cf96b883e7011c0f9488d8e5a2232263c049098d28a621396c6944b1e84b5a453f8e6214fa223c717088d28863d196b0943b1cacb384a138e564d32506c3e72b41282e39594ec823b056408e4129892604a2039c4ab00e5108606f84208aeb15d4ae44a078c7259a2500c01f2af127f600f925093e3007c92149ed803e4cfa18ec01f06390c8e00f8322863f007c18f47af803e1eba4f4c01f25ed1dfe3bf87810f061df42d1831693c30f14a5d41f383e64f524eec737284d275e3d995b2900f1df440349cf803e4af2489c7a51225273639a94a6938f1f3ca5f49c3803e4d7a4ddc441260112a612f84a8823b03ec08e49b1934226ae36d91d09343007c9f0499f81da32ea4cdc4e10b6126560ac80fb0b8a00349d8499393260ecc1df8a4693272a341dc8a488a631c243878530932337447e184e11f711eae1f287aa931712cc23286f692ff45449a890f292f70d0c3cc4321803e0c824bbc5d324b525c60b481e892a31bc48d9494d8022506248ec5c5283502b614b80ad0016084a263c499098d237e06f8cc2905b037c4e6447582c634a4874400d905a230c062800d08e923560b182fd06c11c1e21e849308b90c2e3cc830b25ee1ad4a00874f2b511afe1358313250a4c9233cc49b007203b40b388108cc316840ba963e8c83235428a42b3a6524c4c27e82b30d6e521a31ec7a112a1187e3288ac88bc7059ca3d45b181ca50222c0c49b094641f22acc2bf057a4072293ce591ca20aec73444db8396515a263c03725550ff600f82e706450fde0af813686a3520c68f42c19c663df415e8f8685473e84719850d1f3d01de008804d230101d6071850d019101ce2eb9387005a1232020c79f0c5e43f4a70403f84ea0a8c8d5403d8022191c097801f063e4cfc3cb845e802b1bbc3af401180e6004400f801505b20f44ac940178ea23fa200ac015007e00440398ccb00821e7439489ab138e09e41f3915b0772357200ac7d7002201cc66589c7007e00f41ac8073002a28ec4d5801707ce5684518403f80e60b0400a89dd0ea23fa44bd403d802201cc01f803d234d01ce03982c1002226844e7807522860b643c582e106a20f9c4e14075802a01cc4f8807700ea0dfc3e1964b12fd0d460088bb1075a01cc16089cf134209e400a89f100821e74394915b0c5656d48db89e90c622782020c011007e01041a8931d1455005e9aa801686a31cd4515407386a201cc160840b07ee100c1a88011129a1e2cb2543f786a2102c00891950f1625321a8c01514750b06008801f2299091e71882c71ef501e63d083b7211900ee289904280371d6433287f280330bf47b440178032006c03c83f709b652a2008c9bb002a28ec00889ed007e010400b8d33002201dc03a8381002e00ec5188019048e26ac515900f138e01ceac0898a807726ac1de87a10ea2006403b80790d3e35a43df918f0dba28ac87a82c112ae253c43a90b507760ebc4ca89d70e7243541fe908705d2149c2f18350802f004403b8075070226ac1de87a100f21b9400b8a2b0dee00ec1608cf1129e42d41d7893b13ad005e4d58075002e006401f804100ee1cd46b486c1048e28c43be8785234a01cc4e3403b93560ef43d0807700f21a9401d86f7132a1ce4160894f216a0ebc8d489d685831ca43ec862b246246dc32d89fd27a62892039c353069e4d5c99d403b807e0b3c1078fd0802300ec1e389bb00760eb400a801900ee004416091e5145a27743d08d170e6a35a4a7382dd1426091c51a8785098e28a4317807307a6266a263d1e5064e15643a3869704f21e841d68015008244c42638a0b14021cbc3198fc88583004401d83ad138e26ac4eb8a2b235645946b8401180220b048f287511fd225da160c0110ab226ec01d83ad002a27741e9899b0b02284c1608a290c7a35544c842c184f200543948641140218c49e98069058257522c0c0151a9233445004559802a26c48f2899e802326ac19389bb05b61e94352803b075a005451d897113ae1ca42c0827923560f9caea89951152229c85a85b1041e462443a888b11121abc184934b054a156424f816306ba004497645818ea21a9400c801b00ee01e439c93ed23221bdc3df93772462147c9ab8488807700ec01f8935002a01d400b801900ee28ec4dd899523ca0f0450390f506fa271c16d85811456083c78481510cf205322c0c9ab007a00fc0208d170e6a35a435f8a0d14621b943dd82352bbe40642c08eae80e700544d882730e6201d4039807700f248048ad895507b2556c4c9909d14410b064ab82c11a89) (q (ReplayFast.packedGroup 6 0x1ea492041a9a80a0c540d446a19fa6408c17e8ebc855b0f041de8afa854f0ab415344698b261a8423452d9876e30a296bc3b716154b2e01a81611f754b1e0188d1908994af60b081671da13a46213917699eb33d47448e8f05f23a42876d0ff21da4ff295bc2fd20d13dce7b98e9680333a3400c8f8696070edc1e08b02a5570bf48c34ec59d8a40ac17e8fd89ee73e8417e8f72925f059c4974e4d8092011c0218e4c9bd3009c9554dcf9bd2373a710c0491c4147f68fe8e7102ba3a3a786d2fb290a3c326f2c49b1bc937a60758de89b9f37a407780e71b9d4ad693d84d4a56700d401b80331b5949ee01494fe8a5f14bc255927a99971e0466552ad85164aae01581a8a54315c42b69598a50b056c0b38f2ca35b024406246a18d4246b2777d3fd25f63bba940c0ed008a056ca21943c9dcf47f47734e1b808a386a773d2ed105203f4773527b8eb214cc29784cb0919160607681e9109e214440a899f0b0148ee01c80ed24753c460228f10a4ef144c83151d381d6474a1d0c3c70742070a71dce3b23a539e60b08e78a2cf056c8b381e6a4a3096412f8f6a9c7703bc71d52438172021a91ed46f006148ee24d8fba9e2301240238f109c37011c0218e1aa417217410a4f6d808a482a6e2d2ad1b8933d667a82fb05fa3db2913c0431c45480e78d84e11e3d1f868ee92030fc1482e0218e18a4070b9419151fd82c605840ac8ef8a3eb126c22e4e319c623b128f3c17704ce0dfa804c315017d30c62d98c3128ea021a718d02b1e3e3c248044de99c6203940768de89c63371c0748f909b4f369c71880dd1b8d475e0ad90869cf3059c0ad8e7881e3012c0788086a3a74b2c9638e56a34f12bc8d351d18246131c41c4da781ca037c6d351cd816647328d3c0f5234d121617282e71ae2121422651cf8e1a1c7c28051cd831607028e5c4232391443e0ae910e9e030584780483b82c620ec1b44e3b81c238ea8e3c4f727ed46de0128150a353013c8d440b1852e02c2710c0431c41369607080e71b49140e2819412a36b0584a9b8122a35f48842448449889216ca40bc045102d46a66b8803103f20c8a780c16502b23c02062d133018939f60ad81691cf9469e18a944aa34b03ac0738dc8a323042c0a8518f96822d528c3c163265a048a5a1c3e907d62d0a27fc70b0e3613fa1a4c349293904a628693f1266204a24bdc525003e25ea8c1c01f061e1e622d2c6b90b4a11b28c0d181205a3f9e12c8fe6a303096c12f8fdaa2ff4c44383517782ce4f7a8b7d25f006136261748d88a2d31f142f6491385ba0ed4adb891280170af4005497b8b9a25ea4cac51313294596215842d1d7537fe2868542906314e46ff883120f537fe27184df1bfd453695080a8a287058c97651278a26449a870c44121c1171e2b285c72cc544de00f869f0f8e4d12894c7230e32196cb294eaf80963aba893c0dd13290cee24a833a83f707ec114412182c60bf409051218d6e51ac9fb4883808a220a88ec16922d1429e35b94030f3215ac855505981e6012c0bb894c9feb477413490a69dbb3fd482c82fd1db9446e4679664a2333ed42728dcea21f058c0b38e70a20f1adc9a450fd809e09a40434dfb85b61032360c2f129b6119c3604ddfa6da23923d3c167095107f60fe822e8a9f0b745ca439584ea0e522a5c54f0a96021a14dc7a30f4e2efa14acdfb05360a5414f8dec85370a6c6ef50e9853e37663548b2c978f00e401b80331bb11b060fe86c09447166cabb42f1805a00bc17849c581aa077a4d3c9a7138a28345114b8d978e0b6c5c64b95972a0b6c5e750db85ca08aa5bcc25f16f1434e13c83eb0721240e3cc89030b55434631f822a83370bbc0cd83a4a19709b413783208a6314c43b250c5893a1172858c3e700f130c6b0485ae985f30c461f8631185d30c63178633186142ae259844508d50426a0a8627021204c2853c843063a0b9487a509d88ce11a43d485aea12f13dc2334d8f8066039c6cd4b4987524cbc3ca82ef1b1d2d063d58b4107d22d220c1c1010305210e170831c812700d40b080eb1001002e12988431056030c004800b0125423628880c8a10f0374a9d8d08a1030fac959507d984a2e5c9478b0aa0e31d0cae6504384ca5502755c55127453a9604b80be84830904378958e856f0f248f0828305c64a0439e822703560ada210c6d9218908de2108827046d377619586529bb700cc01b8039006a3aac6d684f91d4936de01980371bb637742df8db6a07b1574348501d92aa1f627ccc7291f321e4280dc3ff20331d4433487f29c0300e47009070a02f1d6485395c32a6940462aa9202a01f0f649444107820e538a7e4c54d230d1dee2b1877b23693ee63d08d3099870fb46614edf83de24ac42a4e01806600e401a8e01036e3b7a7ccd183006e00e43ce86ae9efb0afc2104f0986564ada418d08109c2380a008c01110613abe00890968d27004434941938022064a734c0112bb121f6008887c9ca300449134919802224626cec0112c010a1600882849b2f00448944d8f802249ea0d2c0110349363600894c69b17004493b4d89802255a26c3c0112acd0676008819c9b0b0044aa14d83802253220d1c0110345121600884848aa700442a94d818022532a6bfc011296916d600885b49ae30044a364d6d80224dba15cc011057135a6008923c9abb) (ReplayFast.packedGroup 6 0x1cdc28050c78f6e2fc2608c7a11785103613990c70819301625f8eac97971d2ca2b491387b2244a5b5cbbb06b62fca5a6cc11180a2d345e588ab16d551aeb318901123e2d3c26e8bd0a8cb130425f8bfea8af1ed432692048bc7212c2f1545185c20c825a0c1e52322078a23fc6ef08fd26ce3cf8bb08f571eac4d98b40a89f0f7c5a054418596327a28cc2c70a3150f63fb8c4aa51754fc94554398fee2feaa15c7f7186542961f590a4a84f32143fb8c3aa833254404348ab846a22aa64ac80d19292d964068b648e0742d41ee87032b794e5e34a939691271ef411a83e1112619b2888c4c12222598aa08c7a119f525be25e896e8597283421482ca92071e1c48153098ac24c2223fc47f2ab950269d88764a80b0fc4b2b53fbaa3e22a29fac35b05b60f84a7953ad8f7a0b7c4a0537787d64ddc85151c1814e4eb2852d0a52be5434e1ee8078a14b42948694feb885247026ebcdd709c23faa070c7150e3e14b2005c0e100152e2e38787170ebd1126b448b8b08914fc6a2084389d3339f47808e98a287097c0709142a7cb0d6c5444d6d9ada189a9f0cfa51d360bf47ba502582264092481c7810f2a1e4c48152ad88824fda050c0a1255929a653483b3077a299a379c6f50de6021a667c25904be333c9bd8fe4a7bf12bc919439da65e0e74144811500612ef65de8bbb176a25fc5d352578b5a12bc92b53d5896643f29e3c2e1063d41de24b84a520ed2a36086834302a929a653483b71519140e0458502a78b070c35e93ae972b0a0cad14ab195622e528b6d16d259110c61fa90bf0861393e15f82bb1c9d4f0e0ad81e6a76b4b4c0ee5345803e4d129d9cb1508ae2c7a062c0df0189477e07a930c97671e7c3ce87a117652e461dc83c11721252e39891de812f1c9404b894aa35b02e407b50bf86e60dc40434a439486299c1e08a4694870edc1dc8a4287170e2c4a04f4781be46b2714c0f51d4928a651480eb217d389671482bb057e3892714ce29057a3d1a9d8c74f24794ebe1f881e0a47b4e94b594fe784be3f9a253c4a726b643ba6f4cde924f6042c91e46dd8e9e1bc436e507b892a126c83d53a981d603946f64deb9bd63e540738dd09bd703ac0728deaa74b12e425a87669f6340ec7d8518d8ac646329d1d623071a09d452051bfa37e40bc2158f96a73f1c3c38b8764a7330f74b11510b9d561c3c88553978f221ca4a888956970f2a445378aab14be1cbc03c4ab185be0b745c34aa99aae2aa4558938f8e5228aa9bbd0a521014dbe664915b23bf1ca4596518f8e921ccc13a9343251642643b791dea2f70fac03c50638e6228aa0a2c495028916c66dc92030b613fee5a0917b231d3b868318ee105fa3fea77ace19057a3bd29b6c939026e04047405203a40636e29afc8bf08f14d469d48ee8a69f10bc9d252e99096213441f915325d204da9a6c101274d4cfe41f95d285db1e541765225a2824892058c0e70161153e179854e9d571d4c755508d81c6423230fc64f0c3d235612d88d4a5bf094496f4a31879628c218ac56f062939f60b08e7ca24309b48905097895e425a2bac2512921132e2658574a6771caca9852b18b0a58a2926c15f2cb1361e0158d868e7b00d4926445f8f2e117a159c73d056549163d092b09d5b0f849224db39d5a0a5c6d9532d907e24e27b5cf6b052e3722785cf0b1b7939ae02480431cd54cae4cf8f369fb740b417e8fdaa65303ac07690489caf012472b531d84da080a97cd233284217c297bc4b128a149463be95849c87000c9d341838122060a4cac499132938367068e5305fa390a88cd2511ed2096c7c3505d8526417461583e717f141761498b7a9b9753746e5864f0c9a31ea6e5cc7d0ca2326a4c8cdcb132137d66fa84e309ca41726e5cdcb22310d260f1834903bd41a607b9068a56f059c0ad8f2ea44b477412682e5063947ee0b08ed28463436c11851cb84d650ca81cd053207237aa874d0e91f89107e8e5841ea15b190c34647598736100a04fc09f23f65a2204fd0ad0f0e1d643e6852d0e1e027a1caca4b151e0e5453f51d3823a3c5219dc50b0675369e0e792089b4b36946d351c9897e0102874cfbd0a2638f220fc41f239120de2898836a0d34e7c0435039a0663f6c874903e9e5b124c8bb4dcb89c6137c6e546a1861e09b497c42f985f21a82786d2fb1e1a3cb2812c61d29b12b8e5718b0100f22bb2811d4c30af9407e00c8ef71f0e402e7bd8f091d1939b63cf964285f34bdc75d82f91d4536960758da49c77474c71d415da09205740708e6c883f109420f8f868fd71fac392415d82ba41227ffc7a10ed107ce77b8f3d1b8e3da47bd8101011a07ca718cfff256e3b92665c26d244915667628e308a4f1564293900b2071167620c842b204913fe665859d0b22166c27f87989997332c811415d9e7241a480f8e6d00170574005530f83964a6a986c095017d4c2e2e288e29caf011479b42018dc652a410090c8807700ec72b50dba1b60c7a8b7d379033645ba86dd0db0635402e163900aa60335c418f46bd82061af297bc6a106020bec7e852eda7862e6a005c32b001538860228e20a5d702140408602a5b705c48c845598ab2149a717c2bb057e38ba878c16721e118ee2b685790c76584a8fec7092b4939e673c91fca48312ac2475023a61613f27e9c35b17cd2bee13a93ae862b)))) (q (q (ReplayFast.packedGroup 6 0x20943654011ad7604e43898011165e1e1c34187ed0e361e4c2a486210e1632f4b53963522623304040824f04da04d402d8d15028e17e46e541479a0a1e1c341871b0f261524310800f293230bc2f8969521ee333467f85891075016e597841b0e160044898813515de5a9c1368cc10e2658d465e81390f0e1a0c3f6871b0f26152431081470bf2372c02d800f1b2a349c7968d62828f016c20d8aef2d4e09b41278081198232f438d87930a9218843c3800f007252640b58c2f0be20f4487b89f31f7607c42498d231ab634a466d41398e262cbc385854d0ec2003c2a481351b26124c0248d11007232f46a587a71abd017626f854480231e342a489030d161a440cb8193207a15542ad8011218204e4690805c8273152400890c10d22064c345819702721e342a4890321821a442aa8d20827315240c98d1b001e36646708587028e1a4c0e181c72b3204e407c88252199051e2a48d99001e33842c385e68023152434881930a9a155434581970f1a240c3c387130f261c2c00881470cfa17b40b689d121ee16d4179824f06da17bc15390f707a2330461745ef9a36152400780391a22364c6af8b9b00b6012487841478022152434881930ab6155481e868b032e1e3448187130e1601740a382a78ec205ae65e8439083e30ba0a3c7130e161d840db85490d161a440cb8d1b001e00e43c38795197a106c3518cc1196a05ac153900315de337c4e88d0f1a1a205c672405d9a36152400780390d3a1a7c6888d931b32016c024816922c2093c37b90dd19223682008c1470a921a440c9854d0d16065c3c38793002219f42db85ed00ba070c09c81c680bb017466985e78e261c2c2f7405d8a92003c6888d9919c21fdc02e4011828e1524348868b032e1c4c38580110386179c66985ef8ec24e7468d8cbd08361a8c66082a715de337c6668d0519fe20ea2f3c549001e34446cc8ce119fa016c3fb858721d901762c3805d001e161c24e805b27f115263898b2f0f0e1a043f681470d0a1e4c38e87950e161e042a4855b0ec233048988c512a12179c13685ef13720ac421c831d0c520ea45ad893d1af517be0dd8549965e1a04342800f00721c4c3ca869d0e1617bc9ce855b0ec23304b1a913118a2542420d81350bce093c865826d1a362bbc2a48cb5102a213c39e843925d91cf65978685026a346c9ce81b503e21cf22a4c7130f0e1fb40a387930f2a1e040d98629037a10e42a4473d8f2a0c8467f873c91bf161c46f4cf387824b5a66fc00f0072016c7dd4cc98772332240bc583102d334e66f800e973710ac6af49f382c2059c66945498f2a0c84007869d17362d6c2a449b98f2a0204136831d13e51cf62f78d0f199a33cc87189b90e7932d602d8d0101ce32d266fc5830b12337a68dcd91001d27ce082878d026206bc48149d1aad61af24dac9d1076e26d2153c2a72d9a096468d416b82d627cc68746a38d3a1a8c9d083d524f14e769dd93c0a1c7003c227939c9a7709b418e416b82d605a468242a7ad9a34ea04bc2a7012d28668718843069a1f1cac646cb8d962862a6cc07100de5422a65c751264153269ad9320a98f2fe41ed8c2aa9871d4498c50cf9a3216ba3e7c7cf219d1fae3e8839f0fd54f9655293e514ed52fe54487b715c10216041808506f952d61349678a6431d9c99087649b23124c24e8d90a9631d94a43c7670e9e1bdaa39c7c906a54ae65308ae107da0fac53d419fa2de067c0185283a8e60b5290dc37d07ea0e028fdcf6918ad46768ce83a2a3e3090c57b51c589ee50828d1d511115113c6278906ca1c33c7ca0e8f1ca0eb1c448d14e538ea647143b24129a05640a47a58e530252409a7f9cdfd206e0a5c7f950738eca1d9c3a795b8a0430bf47b84ff98a264b22737c039006e3fe257bc6db15ed13c673790511e76002c810444389e2110a7f8cff102ce47ea7f8cfa502c63a6a126d21b2a4e0932715ce2b1ec13f1e37991f09ef700d40198dae9ed31edc5ec4bf78f6e2fda6ecd0751fe241cc14a8dd89ecf096412f82531f8d39f60b992829ce339f47384f499ece3dec1288f68855f0aa41578724874b0e94870916e9de31df43c185ea9c573bc47158f5700163d22926d48717692fde3d98bf6a0ff01149264fd39fa62daa2eac493092e41fa2e5c5d50b95390e022884b109e20fc72188149fa73e0c3278fc1a9ca315a7c1cbad1fa630ea782ce3d1f023c0c7d2800b1f293c0601a80371d113a660a583f503c938fe7828f971f4e3e0c0058e3e9ce33c0474c815f1ce13ede14b82129f6b3edc7e0849d1f693ede250849b1f6d21fe3e4887e9cab14442858e5490ff052c95c887ea953052c3f85403a8060ea2a27c26d04511eaea2787aa9b8b37146d554a78092010c72e5491894217daa43cc4106b62fb27bfc35b17e138d671a82bd1efd0a96107872d05490f7661583dd16f5520e13a951a9227244c6714c45983635945b64c3d87b2562a61bc5650ac630f25adcc450c9e193461b46118c2219343278b5a988b311461c441988323e5aa3ecdc11e9e13847a9547b8d2e1d1cb2f5263805e12325b5cb6b1895431e3da90c6a3371ee4657488f8d2e0b6c11a835b07c2223a844c273098242243b88775213657d2844c4c12336562c480876f21110a86167827305411c063a583ed05b6498c38054758e624222a36c5550a03) (ReplayFast.packedGroup 6 0x28f46428bc3166a12fc1de82db248a4994515811b12ae255432488cf11ce222c34792b1060a14e42c58fa30416535c22996748f2b31c458292a9129e42d462b8bc318560ebc5bd43e787c6190c3ca8ac707c6190c3ca8bef0eaa18ac3b98c1705be21ec5bd83e719922c846ce96c913661d3c1ac87670dca2e7243dc6430c8a1dcc60b8c5f0e5e18ac54f479587c61e54570483b902e5a523e7c649197d1e56322864307c61dcc638872f0c5212fc7e48c850ac618ac6158bf905be1d5482e8b7b199209e43a68aa1166a30046ce874f195d18a631c8cab07c70f8c31486ca8dff1fdc5ec43e38f9e1e5431486430c8a1bfc41d8bed07c6310241dc3d924fa24b43fb87e5221230cc67f8b0e8dff1f3c31486430c561bfa3e7c6390c5250f23cac6290c72190c315943d0d961eac37fc6ff0ac61fdc7e491fb2b1630ea37fc7f7188118a631c86430c5618a43b986ff0e72569c34e83d9226244ac5fb8ad5158a158cac58abc8dff190c3b98ac50c8a190c3b986390c561dd4b3587730f2a153434786490cbe431c37f874b240a2ad237fc9a919a626b45ab86ff0e8635045bb935b16e51e562b18abd0e92193cac58cdb0f6e1e5457f47758c722b523b9c3c720dd18a631c86430c8a18ac31487392b4e44c41ec8773191e533460a8c7518ba2d9c26087492b1657d439782790eea426a3b9c3d308720d64ad383d90c8a18ac3b9873922621f3c2b1879f0e7244c441d8b6118b22f9c39782df216253cc5d68c51190520ee2b184c12b22562c480876f0f6e2d145518be08f9f158c5c88c0c8ee718e4322862b16de1ce48988c7d0e9230846338bf30e5e12f48588bbb136636743b3874f0dca1f3c65346298c72190c322862b0c52323c3b98fc915891dce60a8bed07d22c7c63a8c5d0e620ee413a864f251518a631c86430c8a18ac41d887b0c521dca5c8d6a317a11dce2b1879f15321dcc2a6868f0c92197c8638ab51aae48141dc874b15c921ee3cf8b509077190c322862b172241742b18fc90f3e20ec3b9c87b2b161dcc3db8cc915fd2e463cf86390c562d466108bf317622ca25a3cb4707b62d42582d65d17fa0ef45cc4af197222c141db8af0973b2fbc5b49267192d2ce6acd81e089032e7459c8481174130e61df8a2a8bcf1b941d685e696271cc43978b1285db0bb4ab24c0984e601a234ec53703661a72600c6972c992ffe5e183b718552f960c693af078e0fc485794052ad92e1e6ab8a2b18b52a8e397960e954342c45e14a9f97de2da48588bb694b72f9461c8c79199a30224a9c3cb13f919b65518a5b153e2a8433689532ab12d366008bff28d630a2548cb4d18512a0e1e991fc94bf2a445418b8707ce297a2bbc757246e4d9c24395a90aee347a680c3ed240933fe1e08d5699fb1cac3998b2c99cb1924b134ce18cca1a3a66fc6970e8e215a66dcb450f6e334eb358b5716de48145b34ccd87665532660c09b28e129f655e864b1599296e5518a7d046a296a65fc8cf256126ce40b96c890f72f9c63a8c0d13662c6a2f5c5730a9a156c3e493690bd6122c0a1887a997b50f46554cb58c3e2aea648c0f323ed31463a78d9c8f9f1a5c13c966e801f003c3e747eb801e1faa5cdc00f264d172e00785ca855f003c1574b95801e50325a4c00f23052cbe0078e2895df003c9a24097801e025a56dc00f1bd12ab6007940e951f003c99b497b801e25ea546c00f214d29c60078ea4820f003c083430b801e0c2a52cc00f25e91496007852493e7003c8ea49f1801e361a4e7c00f28dd270e00794949373003c4f84331801e0cc218bc00f062d26c6007937e9233003c99a4903801e270a2edc00f0bb5238600790de9107003c86a4725801e1c923ccc00f0f3121ee12085b4907730346018b0b070e2d3c327872f21112096398872f162d205e1ba83770b691fb61f790bf086d1e5639890888f2729c453a8a6509ba2962380c7b70e0110f621e84788eab1e7c64c41ed83da1f62100c7bf0eaa08023c6cab514ee2b547dc8acc8f0f11841154781801e10d421c833108111dee47094528e7b003c872940e888f0f0c4fe424d801e1ce486a8447049a00bc01384d48e3b09e41398a468d3f1a7c56a471b876e2e92389d67d0ecd067e9bc819e8e172b84365c7f715491b06a7d89568d472ad45628ba515b11a7e56c8ab51a7e2b322f7cab714ba29ac5478aab155a0fac2f7469d93c20f14141940308711a4e3d0924a8c8f46a4a60462995320fa4544462186d64f1a2f7c2dd2179179e55b8ac7174a2b6a02dc49b00b5171e7bf8bb88b3b35b48ab4549951a273a09cc6470271140e06e8502888710b42ce42ed8e720bb204cc099088514de1e28b9488d312c423444858f464cea22fc9352071106e3c286c085cf056c44142a78f2e121214ec7d1169108be3cf877a832f43441174193895a26c20b5c02f21f5051e1ea891882730b9c22f40a381464ad209ac64b0b8d048612d812080b71384074941f22be1512008d35f1001003e597855500222cbc02d8683026a1c4c3c387ed00a21c6c02585370f2649ac2a48621001e27fc27281391b9632fa09cc01129b21c4c035801d2ba202fa09ac7930f0e49aca6c8051009e01342a4869f1b4234d46c9829d0d95016e2a4878d1206016c2aa89ff0c66283a02dc87b29b20144027804d0a921a7c6d08d351b26)) (q (ReplayFast.packedGroup 6 0x17be315824c87c730a4a3290712166424a172c649023618e432282e52d264a1c1b5867d2d92599c54c96a50d3d0b9631586450c8618e408d86810c920b941f1867d0ea64fb41af81968a932e5c6018cff16150f8e7e4880907ea569c1f14491904a31545c343e388a615241f187310e5e2c521f1c3e307d6124403c8bb88a932ffc6ab8c7089231ed43a583eb00f248145d3445396ae2cec67f8ae487c730345cb8b0b078228aa172c62b0c8a18e408d82e50c8a18e4340867d0ea64fb4589862b034e0d7e83a879a834f069c61042e587ea569c404824d98422c4c0d3ccab177645ec5b741979486355c2f7411b834e046c15693570c72190c32283e30f7e48c4339964b0d02065c20189b90f7e007c4e68751049a0d7a100c01f2989065e33992310d021efcb2586430c8a007c4e682ad26ae1f343ed863908160f44b16854908a6408c864820105ca50849f881972a261bbc244802901b2386cb4a8e3b062e39c42a087f912d624a442a81f11e923ed46cd44538056065c48143e3834e046c15693570c72190c31583e30a721a042ad9159227e123c3c587b11076114c56283ff092232245488bed18822d9c64a8c74892330fc6468c8717d631cc5b28c1288a718e4322862b08a62b5453e8acd151212065308abd15ba22ac8d844538f3e0f641ff84530ac612042488c4718362fc41d992ce8923192c61d8c0d199a2f9a240c45309020f543af8c470922318a3afc45309021d7c2488b4d199a2f82248cd57076610942488fbe8ebf158c3cf8c2d1866424c48088ff119e239ca34937308ae313a240c481188e1d7c631448189021d7c5a68ccd07662bf48318bdc8ebf4aec6ab4481985a30cc5a990931aae2404240891f1876137462944539896114c64d43e382361a3c1f18669060d120657f83bf07722f121f1c6450c8618e408d9357055a069c347866907c62b5432487510ebe12043f489b9089619b424087e913721d4498c835e8ebf2ad46ab93ed132519b639c888286bf0f2c518857d005e1d9c83a9279241e06bc1af4481a0ea49fa229cbf3199a30821f1c11b0d1e19a432481a70c8a58b41f184812d6e530c229448187a21fa421a44539296298455a871d097e454440587ce87c7046c34782ad2c5a19a49ab86390c8a0f8a1f3c7350de61d7a1f1cb1314c22b4c55d8aaf15922a1c528874d04e6137434b896e87630ecc6ab41a7834e046a156c54d19c1069e0d38643055a18ac32287750f2a0c1e3218ac4855b18ac3228643034e1dd43ca863d26ae0ab4918868f22b244fc2a6855b0f62123c18383b114fe2a149258a80860f0f6429c856306f218f431591ef07620f8c336830714d629744478ab2860f4aa44ab8955119e51a4a6b845314ee224444582db06b648ac94c8307198a449c6ac43e39aae0f9a1d8c66d077a29da156d3570c72191431586490d0219941f182ad0762355c5f043b187621202156c7bf0ce64d6c156448197020ef45ea43e38cca1a04324875126ae18e432186450c5626a44d687bf26b6093455483e30ac612fc8f48901090228e61de89b387822c3a240d10d09022bb24d6c6490c7a0f9c4d68d5687cf158c530866d156629ac1f3888e935b18ac32483b18ac647a4480891f076126a620191950f6229a47368d5705be2e323cac63d26ae19a4b258fc9246244fc3d883d907fe1e544d48bdf17d22f8c4d6924a93531e54548863d05be26a485d856519111e5631e85630f2a26b44d990bb05ba2e9c5c1924b170926ce5a68bcd1792192c6ab49ad935a2e8c1d98b7c935b0ef41db8bc48f2b158c31e89a90f2a2e9c9548957123e4b3c6148b93166e13745c749a986f20eb4449841f1745224e1de887b876e2fea3cac56305b642ec5a68c2925524abc4aa47758c56190c31c81a715aa2dac31e93570cd2592c7e49231227e1ec41ec83ff18962ac464d8bbb077a323c52d8b6f0ac242ec5e788931851069e32187510c8a18ac7f487750f2a21ec0d38a5e90f71d447f486430c7a4d5c32286490d0258b45558ac114de29341e087688f2b190c31c87511fd22b0a3bac7511fd24d5c32186450c561dd43ca85390d0215340d3923114fa158c55a8a61097e1cbc8a88d572206202c1d68a43014e568c13887cf99be2b723cac7511fd218f4347962d0c9219943ca879314862aa23cac7510e6a4d6c3af86e50f2a29fc5328cff14891e562b18a610f2a29ac6fd8ab28f2b4544480891f11462b723bac7511fd21dd23c9c3f31a6d0ab653f87510c5612fc8a88d571202100c8c488cf123e0ab45bf83bf0762093457442ad875a0ab41de87390506478c5eb462985b60ef473643e78f7a1eec63043e3953a2aa41de8a6a876319b41de879314d90e2668f83890061082e3db874b1a01046e32183e307ce315ca6983e315c20f8c1f38c570c52190c31c86450c56046c10594bd17f20f5400f856318e212fc638872f0e721d54a638c2b05be0ecc95490bb22b6255c3d887bb04e232bca7889cd1959082e5fc801f1f92315c105818d05c60f2c4128c71190a2cd45bd84bf077e3ab45158caf1b16372a105cc5718e22cd41df92a9129e42d41d88c2a82373f2462b86450c560de47e0879502360f34ab282d918e232145e184bf0e5e0ef492292a9145641543e7895682373f041bc8c570c861d54322862b17f220942b18c711472) (q (ReplayFast.packedGroup 6 0x1b4035806f00e20f1caba867d115e0664911900903892aee025804d2c492ace5599046809f014402794a095730714af181c6925350ac63847578fee313a2bbd4d31881152e3e28757226a4a44aa582690bfa152c9cf852c82874a4489a82691252050c2a585769567396c286904a95630d6c1224a7781ea02fa33dd60d0c86599c8f6867b24620ab42a692eb247929a62b190ba937b007c6b887988b8f171c623488391060c72311c65b0c4515ee5348639075a1974a90818f2bf2070c2bd94e30d151f4e4d087988a3309e428c462587722ba2122c245177629dc32e95172a4218e4338967f031e2e9c2bd868b075a2ed434686250e5e18cca718a350a7212ec0e091c112ad09163e98bb9048a44249ab8bc2848b1f4c5dc8245174e58cc53b4245848a26f48988bac937b1f4c5dc935717862ac4318872f137a1d243278b3b21122bd41e995a70872571453b866307ea50cc4b74ab1956244545cb47d395622e5c5598bc30c9a1ed43e98ba723d6202c4b3908116751f4e3e98ab317861ed42b28ab1172e2cec1f5958b175a5a6453b47d395662f0c3da864d0aca2ac45cb86310fae1f4c3ea8ba723722cec5d683eb210213044b289612c1e1ddcabf4ab394ee2acc00b8ba295672ac45cb83b30cd2560459d923117120b2c5e04ab1956241e45e14ab1a03629da557c6012d0d2aae2f48ef10ad657f490f49199232176492d4aa987b248ba551c72f23910c3e35b830f1692270c8554aa18d221a34470942494ff040c0a8949d14fd25ee8bf811e868705d49ec929b21ca0d0c4bd46d3a6664b22294c6d30a524c5a29ac53526992a7ea2f86548ef31de49a14a9d86562a460ad92cc950b12b457b86db24c52a0e024803909264582540c169094a458253fc5cd062d29f65ad8c4d0c963122537c0df22da19ba536c4b721f929962b5925694c7026c97e451f8a3e488252fd49d14bd1dfe44a810329a20d0419a877f14bf17343cc4a5d94e21cd4a4f4a5b84de3342526cf9d1b9213847d045118a22398c835850d20cd14462888e5d0a16397a288c51124ed291617781912421290e3988c38947b19fc08d4a358c664aa2518d15111fe239cb458301144128666eb8fec939b1cbc5d987d8846b1eec11a49ad8b0a17d2367c4b9010e09bcb1c42358e8e08d43674919923245c24d4c54d0cca1a324c9c79f116525be08d868a8d13046c344496b803e36244554929809a470a481c95511ce255c46791890ac618cc397879f08ae4a8c8798a2128d24a742c5825d09465152469c6330e5e1e7c16e83b724564072459c4c10c5e4632455c3c32525221e3a6964e8a331ee428c488383760c82413d10114691fb61da83eb231d182e3a2869709821cc413a8afb290622cc4a7860b0a7d1eae0f181df02961012368c7bf2b69114e229864317c91a7e0c69404899b063c26646758b6a1d9228cc4730d2e1594260893f0da222cc4698519217114be34b87b926122522206c235081912461b58a1885cb3fec98282e48887209c68444138886124420984171f0d12462218f9b08523e2a15ac73905060f34a5d82b504da490a246c33106f1114e40483c7031a4f12183c8870cea1232172c7ab168e3fea123ce2f048d0036071850d001909360af80fb12721614977409d813a18ac32286430c724214126854d0aba156c85f87ed086e10e41ec83d30d3e1242126c09d0a5e421431c8645013e18ac347835f0c920b9432f874f27da093422983068a5f027404f862b0d0a17e483a8639210a1e6c297869f15c1124654d8825092114be342809f0c8a1d9c29791308d3f2b545628abd14c22a64327869e813b1c2c04f811b0bfa17ec342876720ea17bc1e38439197652bc13782e3241e021c04e921c8bdf0a4420488828a5f1cd437285f90a5e32ea1d8c3b91669027e04f85ef24ea18e432186450f86065c8ac864915aa2a6455a8ac507622a923c6d43907722c3a2f7c1970e15120625c8b8b2d1d069e0b893850c0644ec25c8b8a832f027c8f286390c86191404f862b034e15342ae855b217e421421c83c70c3e0eb41e9824d0c7a065c2f741a7813e42141af84810d1e0b943a793ed26b6252c31c862b034e120434782e50e9e4fb432486430c8a18ac0cb83068d471ebc3cc44818c861a1431c8645090114ce3a9853289031204447452f875a1a8a240c3ad07a21e34570409f8236190c45586390cfe48c49e886850c56027c2978ad515122b145668a7d090122ae3858855823621543218685078e223e3b394250871220ea57843690ab190c08d867f0d0a21549758ae124621f3a04fc09f01ad215656287db257218e43228acd14c22b545e58ab48f9f4e94a65479587b633323bac58d02f6493a3afcb59175231b41dd8b16826b11cc09a461f957e32d455f861f0c9a2ae237dc283079a48440d995a285cb046c17283070c72190c322866310120fd4b4995a70c7a2bc464785ef9932152662e8d3119110b9608d908505c90f8e3a4908885cb190c08d868105ca18ac32286390cc6197c1af86490bde114cad383d327da5abc541876707b210e410280b90dca0d641b986f307c51246531807914f10f8e5de849107c630aa248d34b14c1114e248854908a61a7e1f58a771aca1bec03c45ef8d0218e4322862b0bde0f4c9f68a830ece10e40d380b906e61cbc39486f318c9) (ReplayFast.packedGroup 6 0x1cac3168457097e462446792a309ce4a7412e80e909460a7c047861310be07d214fcbb708ae1cac467929d097e18b427380e923124a8c10886a5053626fc4e086952cbe143c2a1909f11ba454c0b288e511ce45144aa94e10fb20a7c66b41658ac618b422b8a2102ca162a108c72b176e18b422b84bf137e27048a8897f242e5a2c48088ff04ba129446788e709ce4a7451080e902ca2044033885d125607d484f956f0dd507d60fa8613042108fe11f820282ab534492d815502a61e3c2d785ad005a020c92a49f98bfe012a31dc12f0c86007c32d933d0bfe18ea4fac66312dd26de55283df15310a0614094f8857300a401280b505711e8e3d191f30b15140e2898502866f0cdc421496baa060712116c22d11e11cf61b68221108519d63e48aee853b0634141829c832f065c3484015802a1d3c4db807d0ce900563a7855b0029124600f87d10f364a9c1f7896b14020a1c39e849093df19a44b7448787f624b20a1c4870cbe152c0a185e893d7198c1fa814b1d321a3407991548a97197c2a549e78a624c824f2c15b22fa04ea2a5c4870a95278e9d48f9701ce374a1dac3b526ed26f631a868a803b00744de46cf803a1b3a4ecc01d14791a2600e868892df00744b7496b803a25aa04ec01d0139215600e8854832f00740cb4389803a0e221f3c01d07cd0ad600e82b4902f007440b45eb803a17aa08dc01d023519d600e867485db0074176483b803a20ea04fc01d013d067e00e819e93ab007486743a5803a0e924e9c01d1f8d26de00e9418873b00741ce46f3803a1bca2cec01d0b3926d600e90be8863007421849af803a2b6a4d3c01d20d1269600e911e93470074980498f803a45ba4c4c01d258d0a9e00e82a6853b007414e4987803a32da01ec01d0079253600e894c91e700744794985803a39a24c1c01d1ca10c6600e8318828f00740a34981803a3672142c01d050925f600e8d96834b00740d24979803a36324bac01d1b11067600e819c92e700746c248b3803a360a0d1c01d0345154e00e8552901f00747324619803a36022dac01d1afd14c600e85b489ab00746b842b9803a0ae21c8c01d1ad10e0600e8d5c835300746aa4139803a1862043c01d1aa101c600e813880df00746a2406d803a34ca035c01d1a5d014600e8d1e809f007468c404d803a4372018c01d0061012e00e808680431d44392401d809e1534035804f0aaa007402887b5009a00844d2898313ea1d2c298865d0fce4864502402180d6013c2aa801d00a21ed40268021009626044d18ac10cba274c4fc83eb210213042b2958b12c2275447e88a50c2e35940bd9607136d012e0358051009a007402595f312c223f48f5898f0cba289a025c06b0096008400e87db00da19f44ba806f07da25f4acf897880db008400e8ac1135e0fac4ec406b80d60f64a6f898e80d7013c2aa801d00a2013450489ff2be6258447e91eb131e2aec51340518096287a026c04b003a013c026854d00d5013600e804f009a1944028854d14090146025804f0a9a01b2026c6490096285c55d89848097012c2b99521131d012e028804d15a617a400e85f90be616dc010840b009e012c3428a0f144e15343cf862f1412193c45990e91e764cfc49c406f803a0fac4ba406d803a192455d8b3e80d719343278a02804749343178b6a80432b0c00eca3f0ea2013c2a6801d004615544c78669157613543e680210e721c94138913f07b2012c02681df02f6592c3c5806f03525604036837f20364d5cb4b853900e2574437286f7240e01ac40789d907020eb40d6839119de22a422788cf123e27eca348b6b134d0e0620f8ba30f420e02035c98f2c961e2c010806f03525604036837f00e25a5c3a895d10dee481c0258669009a077c55d901b26ae013c2aa854d0c8606d44b94021809e153400e80230aaa263c3348abb09aa592c3c5806f03525604036837f009601340ef901b26ae1d443e6802105161c9439a822b00d6190c0da888312e718f41c0406b8ea2013c2a6801d004615544c78669157613543e6901b00420a2c392873500de01ac0d4964b0f121df4ac0806d06fe012c02681df26ae203c61881ad083e27ba361c6390c450e06036806f0702107c4f589e713c627944da924a8353013c2a69697009e01b4035802300de01c42aa875123ca3fa436195d107a6529437b843906fa4d04a8286432a2a44a40d446c38ea23fa48f29357009e1554b4b89730c72595495286230ec227640bd86e5131225e4361897492e75a5c4c18989130e25d44b98981130a1d1434b82730e6627de318911093ab18c431789f6932f0edc85d453187ca0fac4f2898315822752027c5310a0e013c035804d132e45544c7499794662b2451995a7147e287c4c789af132e2b04ae389d902f60ee48524abf8be647fa519d4671466263a027c04f2d2e01bc03894ca946701b403886690d1a1a3c4e4c6430c05013e2988ac9147e141c1ec8051004226bc02786430d221a342fc8a1f2be625844528ae91392330c519874f16964fb455f899728c62762574c3ef212227646b28244809f0f645078ae90c56191431c89ff144e193c2b1958b04161ecc4e4804f14652ba603680710d221a343018ad38cc6263a564ca3f15871fdc4f745319412012c02887530a6127ee63189fb129227d2560c3f1031a571a55fc7890f16)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11c9e88d6b10fa3474a129499007209446b985811a0d0186658869b0d2e0184683816102d2059c0ad8cd51aea354c6758209064e0cd419e83410a4a34b497281f68413341c0ad8ceb02c2335408181671aa605a46ba806302ae32c434c86970d2a1af453f93870b6e15fc2d08d6f27d635aa0fec5130da507de34d869505e60c4c10a8d1c833f0f0c248417f8c5a209cac8417da1d62f6a08cd2bf042903fe0cd819e80271a9400987370aaa191407f84c32a02448c31b93810cce4edcb0e40ff8232004c32285550e6e326435280ff2bb61a4432485f329d25784047939f0dca09bc27d8439089e0eb40be938f163905f62b186a5053654ac48a88eb0c5e162a07fc01301fe155432281658e6e4e7c27d4115822a00c207fc0131932113c3178bc30ac61a9414d80ff157e162a08cc0130d4a5a3207fc8e712aa1e44582914924ca0ef4588408f8aaa521cb1a401383fa004c0748c17011e121c563408f81d231740098c1703fa046404780ff246a2b1a07fcbef05b618c439584bf0f4a310c1de835b27a6255c4aa88cf11160c149c8820509da029c49340e983fa03a404787a518e218b42b1845702ca162c2f984bf05060f3407f91510c9253bc0bd921105d225ba07fc0ff120105961e682830c5a12fc47480ff8e7253c2074c1fd18e2115c3958013051a046404789db13be09745fe83d301d223a48c488cf25464a74102876281d331c404785630c5a07f400980ff29de05ec08c89db051a277c12e8bfd07a6115c3d286a50b1e059446688cf1216255c07492a282cb18b424240ff88ae1e94352890111fe202c8c488e712b24a8c2c780e986022732009c119011e1e9430280130d4e03a44a780ff18be31a41db87d881ff03a44a7808f0d4a0842074c11900261aa404782090d4e00dc0fe828d0d4a451463884bf01fe28540b28631076e0844a0891e912ae05f40bf856701d1059607f8a15011e04640fe801318e242d435482090d4e00dc16e828d0f4a1a9434a81f702ca21642b385690c1a181c25f82dd076e08441c9895704fe03a646787ff09ce13b441080e90151059650a84bf228a1dc431882110c2a255c0be817f119e139c27684a301d2059466b41f781fe2854047811903fa004c63884bf228a1aa410486a7006e0b7414687a50d4a1a542b288590c6208442e1861512ae10fc0be817f119e1ffc27384ed104203a466b40ff811e04640098c710f4a158c31686a90d4a03fc2c588e712aa08420b2c82111621ffc21f850b0d9211ea07fc08f0232004c35386a918e245148a8862d097e1a9407f84e7119e255c10840ff8be63392009c1f704f22d64106914503ee09f413f87050dfa023c16e81fd051a1e943528165142a284431883b70422255c4aa918911161abc184830508a2058c00980ff01fa1852009c0132771059634a856308ae18b450592a314265a2c42c87a3122a16ec46888eb09ce0594074822d292107de04786a503ee158c62e8233129e0842119c1f70ac6317439584bf142228542b48567011e0b7408c87a50d2a42d488b8631076e28ec3ec839312aa05fc4458a250612098c0b1811f106621943fd88190d8e0ca4164823c83ef023c16e87a50d2a08340fb8858841b023c352894f041a084631883b71399083662f82dd076e22220fbcc710f62046434a84bf0e56445c362872b0d2a12fc88b8741011e451416e81190dca1e943528631076e273430a8f9912ae25540be817f2312222c95186af06120c1450a8c9708a2058c08f86df106608cc0fb87fa83fb31c464c808f1a9207f464c862d08ae1cac25f8119011e1e944cc899d18aa08320fec29f04220f1c04787a503fa2c841588a310c922f9452b42b18c5a1cac3ec8aa312ae25540bd88cf11ce12120fec08f0782023c107829f04220f1c35286311f3235246a18a1508aa07f404e8fef1f524dc481987a720ad07f61e381fc853f023c3528c5f162e083c14f8c35078e18bc1e08ab703fb44e4aba8be503fa27647f7429f962e023c62f86a50c5e49944ab88750ebd084604782111642310c318926512ae21d41dd8b688423023c1088d491621084608c808f042226644ce825d8c5a115c39584bf0f4a0ef4106c7d91546255c4aa9189119e239c95184ed28d20594106808d094603a48bc42119a92023a08cc08f0f4a046462e872b0c6207d41088c43077a1f644ab91890d5a081462e863118860ef43ec894f216a2c841248c17075e2da2124c3cd2975084631881f5164208441db8c1713c214dc9238205014e2fbc356890f122a243446894d716d214e445193ed0e9e325a108c63103ea2c841e987390e561e9434a87d912ae253c8c490b50d5a08144f082b1126a305c13880b916d256b48d5947b18ee2b1c5f78c9708fe10c208cc11918e107d6a5192648233023c879862d1216255493290f3122a23ac5108119143a243c8a294ef011a18b43d284bf049203a466b881d10921c6c0c0408f8d4a1a545d48bb7097e18b4395829b0ac608440478a1d21e6336412480e9121e2454250914511d653bc5108165011a03f4a9c88331072212446288230152150c287818104ea445a047cba9176e18b422b86a50536158c04788e90b1617cc108864903ea13bc5d741f5976e023c48094ef11d22884352829b02ca54e441e88f908ae158c316858b094a598c2fb408f976e) (ReplayFast.packedGroup 6 0x40c4e190f7264a0bcc68e825125cd064e04a8d2d045a335413e8192845b001c6ba849d012a34b4193869b0d2e048c45d886d04fa08ea057c0951a5a001c6ba83270d361a5c6a982550476219c45b822d19aa02bc6b5811f893a048a057cd53012a34b412a83270d361a5c11d886710ba08b466a823d1a3a4f1c0038d7510de24ac0ce8d7d106a454c03084b3220e1adca44828d005e11ac9fb857f09ae02f408f8cb9001202ba11ec69b0d2a0bf410a422d800e35d46a983270d361a5c04a8d2d04aa08ec437892b033a35f4432884b1962064c6b5820921ee16642d48b951ace341c030841122ea34f2104c4b310860c3c13686b7286d064e193869b0d2e0254696823b10ce22dc4328047000e35d403086990d2a00e424e880108ba160c6bb81b90243341c087c0e5197102560038d7519621a6434b8695067a0d141a58d53021e15fc04a816d138635ac24e845d117622d445b8909117e21340ce8d7d024226843cc856b155a064c6b784790b7235e40eb8d07198e037c4b84121800e35d419e8d53021e15fc34a8699068a0d2c6588095138635ac24e845d117624240ce8d7d116e21340b683471ace018468e825b1a0e104409080db03cd04861348cd114da35bc6b980490cf1025608783471ace0cf46a9834b068a001c6ba832719aa4f1c04a8899124a04846b5819d1afa58641168d1c833b1a5c34a8263094a1ba2090c007021e113c8d0409599aa15fc6a98d7519621a6434a883510ba22dc0908d1d03f20c943d48799009e02548628d6a812b33546ba85971aee4b0467b8095038d043e1a38d67067a354c0038d75064e018434b8695021e35f413184a50dd224ac450820906cd048e34c86950b0e1172087c3471ace0cf46a9834b068a0c9c658869b0d2a043c69e840f02461e6457789a121ee347466a88d505fa482c44c412386960d146588783047a067469e810f068e359c19e8d53000e35d419380610092125c12b8d7301de048c6b5844525fe210c68e90f7006e335417e938c84af001c6ba84970092018468380eb024635aca83844525fe135c27b8d1d12be32e211ecd3d021e0d1c6b3833d1aa6001c6ba832700c21a6434b85b70bbe35bc024849708f2231c45f889f128e0bcc87b8cd50126341a116c8d504131044683419d9ade12b44d54123800e35d424b8049064e018434c869500724f24033889d117a11742c3836519aa0bcc87b410f867a08ca003c171000e043c0918d2d067a354c11682630b9a508c6be4123821e001c658825504a2095c0918d531a3a35f43e485cd0bae0cd425c830a8247095412b8d53284a35f2087c19d1a0e0c9c34d8697021e34b411d88651096001c0b8806117b6048a0cec3270d361a5c0878d2d047621bc46482090d3216dc2e9814b0bae35e46b7941d08fa35cc2838513198e034c64881be821f341c1a38d6704120cf49e38d53000e33541938411046e043c6b584b1033a43fc425884f117e226c46a8d1d042208f20cec1710c05043e0b8810f067a354c1a38d670822001c1048cd5006a16246bb819d04ba09fe02493851add097611b806128463eec24f8d7c846f03ac69e419d8412335401a80610bae35bc02484931f7603b411b410f867a354c1a38d67082208249e3834b068a001c66a8171064e32c434a829b230e0bf468e810f0f32268435c93851afa35ac6b780490e0e22d445b88bf0cf20844091d4991ae5043e13281f902e21e0c08785cd155a508c9c484b1088a48cc0ce857c800f082466a832719621a6c34b857f1a0e001c2cf859314b22e546a993c71ace08b4208918705fa3474091823b04ba34b411ed6191af9048e43295d2800f341c2bf820919aa0c9c34d86970d2a35ac003833d04fe34b413e823b10ce20d445b94b30e0e03e42828d6e800f35ac00381231a0e15fc1048cd5064e1a6c34b86951aa608b411e877d0f0a1ea414d8d2d069e08ec4338835116e4ff43838cf71ade175c987429b864e0d1c1928d671a3a1044955423d9ad6001c116857f04120c9c658869b0d2e16cc11e86990d2a219c45b91f5046f1a146b9422d99620954131825b1a5a35f468e834506961f4a003c10f0b9a053c13f8d53045a1734087814f04fe16442b787890f2e1e0c683857f0412335401a80610d321a5411b845d116e22f441e93fd296633dc00381c91022037c6634237864e1a6c24d849f092635cc6be8d6f089250fc69e86db198e34b4af782bd046e33da13fcd070afe082466a83270d361a6434b869506720cf46b38d2d04fa08ec4338869106a22dc41593fd2966117467b800900be07249f98cc684fb094c69e41238afe082466a832700c21a6c34c86970d2a0bcc9e3833d1a5a048c419883910ca22e411d806508b909761938cb10d361a5c2cf859314b2354c131823d847634b41a2834b0f31084634c86970b6e175c6b7849908f1082610482111a0d082610482339aa608b612f8d3c842308246a9832700c232c434d86990d2e1a5410890f70afe168c2ca85a1172a35ac6b38411045a34b411d886710ca22dc425845d00be079a116c34506961492108c2091aa60c9c030869b0d2e0bcc1088865047634b41a38d6708220d8444d884f03d5084610482f31aa60c9c030889706c2109c69e420d97b635ca104c17100c232c43bf8335067a0d040a585251a5a19841b68313025e)) (q (ReplayFast.packedGroup 6 0x75c66388df13a23352023c0051a0e00046b58039000e01840b88093232233dc0238d7903ae331c02180df012202ba023c171000e024c8c88cf71a0e1af466a815101f200ac0168005000235ac01c8061012a35bcafb84ab0a0e29bc66381d5287e03346b3819b060e35cc02582e5093603b41279161008e4fc4696409580c21a6434b8695092625ec2c48d770d0a35cc5ed850b277e212a049c171000a341c0008d6b0d2e16dc2e985d90bae35e46b78493087a22c4415890700ea33dc0498cc703aa359c04a87e50ca902566b38cf71ade1a5c2858d731d5e465436e86851aee061c30487e51951024e06f8ff880eb00046b584930d2e10f44588907000a341c03081c90396331c6b38513153d001668380011ad6001c0308697112a00146ba93d924b6175c2db8d6f092610f445f81c310961a141064005800e225466a80011ad6018424e8587024622dc45e88f1107a17d49fe85b7227a33da000cd3d00c2341c000885119d9000600280011ae6001c34c88c300ea496c4bb85b70bae35e4a0e8d6e80eb230c0038005112a33546838035000235cc69e80610d321a5c6ba84a100ea35bc12a84791aa616dc9b54075800235cc6ba84a1118a01d40038005112a34f404985b72442141c4a240939aea335467b80fd27b643346bb857f284213e40df4075800e001444a8cd5006a34f40008d7301de018490a93d9227a341c6a98d750b6e097c250823b11ee23d44318909133e366c11e819d1ade011c68e8d7d1a5a07e4a1840059a7a00046b980ef00c200140e481cb039a341c6638d671af20afc20a91332119001669e80011ae603bc0308cf7000a35e40eb81d91a0e331c6b3841522663df2002c001000a19240038688800b34f40008d7301de001c65881711a0e01d467b800519aa040c35e85a121ee4e1ca4e85cd14fe2d246b78d531a3a012424a8e9080eb00046b98d3d000e1a6498d810b22e64b6c0e48d79270e359c2db8cc71ade0afca0e933100e9001601a8d07096205c469e80011ae603bc03080fd01260014048808d198e32e40ea80f11ace093c20a8fbb279a125404a409381fa341c01a8d3d000235cc07780610d361a645ed93cd109615fc13f87fa8003341c0008d75000e32c404993d922e2246444a802d0b3e425c0df40939a7a03ac0008d7502e2001c0308cb10d361a540498cd502061af42d0949d0b9a29fc87b8d5305e62d2412f81e928ee3472049c0931ade012469e80eb000235d40b8800700c200d40f4884b117e21940a6857f0d0635e40618151232202bc0168cf7212e023465c40c382e21a6434b85b7042211e423e8d7d00ca144c0618cc71a5a09a4757414d80c207a44268835109622fc0b880070d321a5c9e693fd01f233dc0a8931b039216dc6bc8cc70a2611f2049cd3d01d600046ba8007270e175c4dd80f9020615fc9e68cd4800312bc69e800700c2341c0758093029a000444a8cd502a605bc6a9825f084e07fc27b82551ade47142bf825127f2347425292ad1af909560758049092e2de20ffc4af0be6024c0a68001000e225408d81c680231a6434b84970021054e00388950096457407a81be829b00d40198cd5197205b4086c0f5009500060008d7d094a34f413080931a0e03ac25781531ade11040868141009603cc663804315010436030943f22c6331a000cd071a7a001c658810d000234b40688d6f029a054c12f82591aa634740b781f913d210845468a8e829b32c434b8035006e28bc0a68cd51a3a1b64017830f2911054e02480eb000e018434c86971b36200442888bf08f216dc2dc86bd1af233540ec8d67082a43fa0a6c037006634748e38cb881a3110429084f501a100061298000821b34f468380eb000e01846588065092e35bc220852109ea034469680c310ca50ea068d4310db607fc28d872481871a6c34b80d0812734f468380eb00c21a6c34b807d0102093c04980c31afa09bc5368d531a5a109c0f7884b10ca034611c82bb057a359c0ea8cc68187093c0758061094a000469682671aa6109c76f819c800303ac030869b0d2e000466381d51ace0aec20a823910d607ba000c0470d361a5c15e823910ca21a4400882b0002030a049c24f010201f468384af1a7a001c34d869922ba05340a9889519ee009407c810d19aa095401a8d53130e345c6be8d2d094a011c0688093198e02443fd425599aa009412786970d2a09546be826d14da347469682fd10b60af40688cc684ab335401285b719ee12bc65886990d2e12940ce8923124a22fc41a885d08f24b0411e8d6f1aee34744f884f30b49094612d823d25c2521211dc5f300c226b40c9422d894a1dec0ce4193823635da057c69b0d32054407c87fb287502566b7857f270901de87b857f2239001e04a8d2d04fa34f4057825104d60c9c34d8697012a34b411d8865109608b466a8035032635ac19c8d67008e001c6ba8061293635cc25780771a0e03d420a969d19710946193869b0d2e0254696823b10ce21740c98d6b015e05bc0038d750d2a34742ba828d04a212842528d731afa09bc69e91a7052e32e2056c85d22a61a548e294211972135c0564251864e1a6c34b80951a5a08ec34a80af045a21bc495886d19aa00d40c98d6b02de011c030881301b6261c3748d7c845b064c6b580af06820cd404a8d2d064e32c434d86970d2a) (q (ReplayFast.packedGroup 6 0x2343e0819c818708cc056d325020a0712008c01104b234f2008c05300c200446be84a528a60004675804500c2363c69e4011815a354c6838053006600140038d6b000233ac02280611962039400889e51ade0c9c19580d11a5902b602b80530066001c6b58005095e0004675804500c223cc68380db1a7a00440f48d6f015a213202bc053000a001c6b5800119d60184658869b0d2e1a542bf80c31972341c0728057223a27940f48d6f00ca1294193884b109a4ba42208d7d01a2219442e84d727ee34b468e92df042a354c1798e7c818715fc029800119d606ac67b80c31a0d014e2db80528187506c02f89ca80af125c9c5803880a700140038d6b000203b46754033800a001c6b5800119d600d401b803300ae01640298cd51a3a32e40238d75018615fc83f85b701db16f42df8d790a3e35ba061c0071ad6001401a8cd5006e34740198cb9008e35d427b8697145e000467591c527be35bc8b485bf1435011e07a84af02ea1684111804a800b001c6b5800119d635cc0028d750962341c0768047006a00cc66a8cb902ea16840d58cf7283616dc30140678f8a180a023cd731a0e03b40028d75000e35ac0008ceb00c21a640238d790186335407d93cd03d215fc425884d10a222fc41f885d118a0cec9d38d6f0b6e019a061c047018606bc3464047808e32e46b98d0701da001c6b580051aea12c40008ceb00c219fc6bb84e317b64ba40e385b702ea168430140479ae6341c06180071ad6011c0028d75035633540008ceb01f603b40308bdb279a212c42688510afe20fc42e88c5274e16dc0878d6f00cf110491094210a0e135c8c2955300ca35f497f942500cd011e0618cc7021633540008ceb01f6341c6638d7301da001c6b5806117b64f3442588510afe22fc41f88c5274e16dc0238d6f2442508428384d70a79011e24a80468217341c6b98061035606bc65c8d7702fa5122061cd73000233ac67b81010216331c04880c28217341c0008ceb19ee35cc07680071ad6047c0468cb9021618aca0d85b7021e35bc9e5868c821f35cc683806117b6212c45f86990d2e12540878476821700046758d73000e35ac0028d751aee166c27c81b9284233546b7810b0b8a19fc6bc411f800233ac08080450d361a643fe884d1a0e35cc0308bda823300049788cea821f141ca56410b8d321a5c0a24005800a341a061c0e3000e35ac0008ceb008a018434d86990ffa024c42085070a1a04dc6b785b72441024e34d869923f100166b984a1000233ac076800519aa024c6bc85bd0185024e0038d6b000233ac0498cb9018616fc6b7810b0afe1614a1084f91aed042e00087f519d5030e0008ceb01f623bc9f189390afe35dc04a88468127000467580fb006a0114030869b0d3207a4425883f0ff624e40458093198d02560038d6b000233ac46480391ade1914a104093800e35ac0008ceb0b6e16fc9e58d6e800b35cc07685f3000233ac0028d790d1216f419389e4800b03b425080071ad6000467580930afe44742db85bf1ade4f2c9108cc70a0e00148b5884b12e1001696494130009024e07684a1000e35ac0008ceb00c207a442588bf007235bca1084d7230a141c91085b728364ba4002c00519ed00e634c86970b7e11e2003c0391aea1a5434c8007093a11742c18d77023e33540008ceb035e33dc683811b064e06e408793dc807300e468340679aa608f468e4039807235cc0008ceb00ce335407d80070d321a543428d770b12520402f845c8073019c66a80391aa6341c07686990d2a001c24d845b09c232e48fa85891aee000467581b319ee4df49ee835d250100e668386990d2a001c24d845b09c232e40338cd523ea16246bb803901da05dc0008ceb008a01840d98cf7012620d451b82f303d2212c427883f102a2a44127832706f9024e022884d1082204487f8a91049e102c96140678072024c6be849f1a0e0004675804500c21a5c34a8d3d04c203ac033892b0dcd024e01c80931a7a02546a98d07000233ac0228061095102be0d78cf6812b02546b986990d2a001c049845b02ea253434280f51aee139465c40958d2a1a64003809308b6138426f8cb9037235da049c06500be126c2498d731ade341c005c4b90016331c82c80f31aa601d443285e2801705d469e84b9000233ac04988f321fa354c0058d2c81271a6c34b80f51972024c69682bd088608e2049c55100ef523c0178af680eb0004675869b0d2e05d447990fd1aa6248469640478d321a5c03a40079a0e22dc4268047000d01d62868476808f08dc683400780024d946754005835632e2000c005000e024c67b81cb039a359c6bc800119aa1af403b85b700ea35ba000c005012633dc0e48cc7000235ac0238d75093a341c0308123116e21343374093800235ac0238d75093a341c0498cd50b0e048c98893fc812700046b580471aea127400280070d321a5c34a86bd0b6e024c66381d51ace01dc6b7843d118222dc22e8583032501de6838237000e1af42ef85e50b6e00046b580471aea1274683806119621a6c34a807705e6007c5a489b11a3a0c346a9841104b651dc0f74093800e1af42db80931af200046b580471aea1274683803900c232c434d86990d2a010c06f807705e6007c0fe8d6f0bca177c4d88b49061a34746a9825b0231024e0008d6b008e35d40028d07000e) (ReplayFast.packedGroup 6 0x176cb508413130e113207fc06f0a6203441aa8aa481a3042c00f897513e901be171801f010207f43918289050e25d403780870f8a09340a080ff073e0fc410096a1286a08f40b980d109961134a3885e103bd03fe0a082e3003e01bc3e28289050e021c4ba872300f603fc12a8251063909560a087c50e4601ec040801f06ee4b14128d6a1286a132c22685e12b110936171801f03fa01bc3e28289050e021c4ba87230102042c1269261047a0ddc96296a1286a0644018844d0bc225ba126c1fd003e25d420383770256111a0fec07b0102020c17190e7075209340fe825104660cdc4fe90430356568c89590d884a347742038377063907f6171801f173e07f41f894c4849b444c128824d21cd094617183a921ce136c0b689fc849b01ec04182e304a220ec203423d825627f2085c2e302160c7c191817704d614c2085c1750a620b8c08596a104de34ea085c175096a042c9ab823c847310b47d7410b8c7e08e417183a90fa2439c085824d00fa05d425a8407047a09461199472849b099c132831c847b04bc301423b94ee071211cd27d07f60ffc1f882e30fa21a142aa9113031a55940e287110e322cba11bc7cb0f3108ce1b6836f009501160228035154d08b637a82008447196c4de42158e161f0cada42138d2e1d0c3d9838b12210846afd808e841b38947a642099d8e3adc15e8e1683ff06340e241fd87f647720fbc1732a1d07be18d832305c25942010c7cd0041075e022922683730af48eb419f825a14c20cec4170831066e04f868c832726e40cf87ca830f11cc32084dc82fb3eb477d85bf1f55054e0a989d902fa315c321815313b205f40c386450c5619242bb8929097e45446ab8901075a0efc1de83b32312233c59a8bc318561ce415b82832a65061e4ec817d02a618e4655417dab024d5c04f415382a618e4a1e41538fee054c33186ca82a719140a68c2d0fb618e44ec86430c56192433e8c370c1e202c4b385771866311c61d8d572be60eb489c8bfb07d62d4a0a6c67f0cbe3f2404f414595c25b1456a413f8dc652dc36f4123a68e55f43b341218c662e946648b2c823f3bd477b411d897a221a074c57f01d104661e6829c81df03bca3f405d89360172068c39901a1030e21380c2812b1ea404a40058e220012087c3d50571042e0e5834281eb1d44ae840f3926a3762076c59f08d1039e0ad8e4281a30e7c1ce40438086450a061c167145102be31087e0815b2cb45af8c0b1756320413982dd07d64dba055c0ab07820edc57c40ab8c4a2df204ac4630de61aea049c3b7153501d62fc8aaa80c312e487e400d892a003202fc96f027e090429840578a0e29f2029c4af272a51342334047852e0d4201cc62f18cd00ce31880118c66323a005c5f914c9001e0178786800b1c641548a70800300146ba800119d6014c0058cd501f60fdc41f884b108e018412692f11a0e35dc2bf81e900be0252002c00b19aa00146838011197203940038d6f000233ac030868303d235e442585c52659001e02380071ad611040088cb9000a00cca0585b72606135c01c40478022048201cc00119d6018497480ac80670004675800b19aa03ec0198005008a141c2918cc701ba022c04940118072001c6b580110afe001427b800b19aa000467586831a0e35e42e287f51ade037c9818523198d00e6008857f0016046466a4011801633540008ceb002223244238939000a001c6b591c51ade000401c8cea8023001c6b58005238a35bc84b8029002235f424c800119d61a6434b8479007317140574011800a001c6b5944b051a03d40058cd5000233ac9ff8d1d0022218441c811d05fa354c0bb894c8023002c66a869b0d2a15d499c8d2d19e2354a005c0071ad60014257869b0d2a00440ba85a10072002c65c84f701ea011c84b846d0096347401693ef29c60a34934821325c601d2005cd3d00ae017c0038d6b002216840008ceb001635f424c8d6f2842135c0559153109a02b65248d06815700140559447011a331c5318cf6801700e40088175000e35ac00284af0d361a54056882f0016012c03a826d10ce347442e8fb6815b015c02f8039000e35ac00885a100660014257800119d6011434d869910da218c03a80f31a0e331c04580ad1096002c41587ff01f2538c0fb8d53084e4f0a005c01100ae017c01c800b000902b600280071ad612bc01c801110da01d40798cc70116218c2d08033000233ac0228cb10d361a648b587fb1a1203e415e94e31a5a07dc1048ff480af00e40088033000e35ac00284af000233ac022806100ae45ac4328d3d01ce204c48480ad1afa01d4005c0f31a0e331c00594131ade144c057c6831af102b601c86970d2a1b9a02bc03900660004675804500c220040728d068073001c6b580110b4234f412f826104b2354c6be8d1d0d6e1afa008c005000e35ac0008ceb1aea014c02b8cb9002235dc2d38d6f092e00e44648d07108e4d34057405780ae014c00280071ad6000467591c5035635bc6838cf7092e14d401c40118c56015c05380111a3a02b402b862b014e004468e80c3000e35ac0008ceb19621a6c34b8d5301a203b46be92ff0d6e00bc22284410d42573c4f48d6f0f32082424b80390842231c696886d124103b602980610459034602b8033000e35ac0008ceb008a1a6c34c802d01f2041497f8cf71afa)))) (q (q (ReplayFast.packedGroup 6 0x3d4ca0e8f50860b02b406d86430c8a0c0418381410b6e1a143b393a5081610dcb4a8439036a06ec0de83d301ee075473c8305061e048ca8692f90d6e1ac4017880706250c3e187805b9f22371c79e8f8d011a016a187c30f03d50c4e73c901f0ab20c4c0f594212a1a212c21d88bf107e50749b68f1c815b190c322863906020c1c342814126b216dc9cf8767274a2f9415f862b00c2012c379826f04da048c21b969508722ecc1d681b5037606f41e992b306264e140ea913b00763934056879118b231f44818c74862739e42ac901f17b60c3e425883f26da36e49019350860f1a3c08d855d0ab60c0e4da919282830c0420586450c8618ac34293a5111e4f449758767273e180c0da81bb037a0f4c1e8942502ae05c46e79193060a0c1c18181411b823a047a084751e950c0e00c901f1d1a3bdc54288e30b8a3e3a0a0c40b284a373c18285f303d6212c426883f22a620d40a08d392056378c75d8f151fa24bcc4cd95391272194c2e083031bbe162a0a0c40b03d621444628dcf284a0504283875322764bdc54285590a8614f424d92031bba40120a0cdcf0816271401480270112502ca8690f50282377448e9006860f4d241148735004e44c44e243059f2e3d647648ded205e3c9423a8ddd1fba4774806430185d20afc38542eb82361a3c3e4855b26a50ba615f809c85c713846f6850b1bcd00ee01d8ab285931d9c25686db04d2523c990802f0da900ee72a803a857f190c15f82c782a647944ec42bfa6ae48c48ac82b90f86046a15cc68525d61f3a15bd317091e156c3b341358f7204d2158c26f0f9d0aa64568616853f09d426093432b2e42644b0945c853b12f484a8a34808312fc31785630f3e01043ec817b12ae255446788e709d6557c2c6429bab0227ba144c27304f22c02143c27316a504463cb82eb022225e213fc14318a5098e3d48031009e11842d5937513f1098632b86392bae4d8c13086390cae22ccb55855d224a1c3c32b85790cd615cc13185fd0a6209fc3c5895128c217c213fc7232bd229b498e427d8eae32b2132c6ff17f1098e32b85790cd615ccae585e928c21a1a130d3d912dd097609791a084af070c0e290f70fe109563e489f284a3062ca85424d87aa1cf4a7b873f017a154c14089a4847b06b498a423b8206297c35e423982c250a49de4127824e06fa11ac69504e6206c4858712845b2cb40098b2a8457041418b40e981d232b2112cc9319c62c7a10dce251e8a0b1c71341f983f20994821912b0455085e13a8b2c84031d4432d94070eb21fca0fec3ab03620e8a0c9c65f0286152c34441419e3e36e402d8f1a812b089404a804a815f0c741378200800f01bc0039075015e22ac07f40af80de04e4003c007025e050202ec04b11e634ea003c06f20ea439c00394b911560fec385404582b20112003c06f028242b4171831f00de1d9c8659651032602bc83a90e707e223ec20581410bf24e940bb804b01b60ea426d857f02f60f6400f82f30c86001c8d785930ada14ac56a805d03fa298410b8e351f11085e530811f11c62b843eb8a2c83fb38247458e8d057a298202ed1b503d62144462805d0fae0824530405d9db63b6402e8ed6832702bc037907521ce0fc447d81410bf20b8c3b390cb274a0c7c0bb90ad0c86001c3c4856d0cfa1d4c3719320800f0b8c8658323003e064c2d980150632001c9834141a74a0b8c03790750752439c3b3939f003e1f440a0831f02ee509447085cb154244ec865804b0323369c90e414182ea06bc30188e10d19044e16781128273046c348411384e608d2085c3312ca103fe34881530d1d01be08980ff107601b403796a121ce107c2ae855b0466101a037c0ff083e044c036806f021612dc2ae823312de046c06881390709044e41d81132d4212dc14193e701fe042c20f94f511e6046c2aa88d882274f9c08582e3233a25ba07fc11301fe4f9c085811a822703fc3e894bd031a444c3888719038a15742aa8a7081ff20ec55240d18a9a19f2036c06d07e6205c219406daae601b43e187bf0f120b8cb1b806f0216034407f8105022625bc3f4949721ce4de439182892d4200c4097844d2afa448411641138f8648fc3f4896e81ff01b4171832301a21efc3c4806f01fe1fa4a4b90e726f21c8c14496a1286a11340c8803081ff01b43e1810b12dd034603687c305c61d44b1b87d123c20ea438896a1165e12dc552841f29ea23cc0df406d8fa2007c171879901a20e4487383ff154a1f4400f82e30f3203441c8935d2c6e0e043a8806d083e53d4097864311b103463e8801f05c61e6407f875101a20ffc3f740ff82724562068d6370fa2007c171879927be01bc06880ff0e221ce439a875d21ce0ea49ae83d9022615f401781fd0282107c55241fd845608020a0d63723be09ac690845f154a108c11c40ff80de007cb1b87d105c61e6406887510a9a45648ca844b0fd600843368289047503460a9915880df4d5c037406d85c6007c336806d04364924a60406f81fe05040fe82e301a20ea403787d10cea09342988217047909363e8867505c60ea48738337040608f60ca808683fb034420390e682830b8c068810b233a2e7c4b740ff8c7e01bc29840d180de007c07f80d112ea101c31f853081ff0a241439261032200c407f806f003e25d417180870e46042c3e8855d12de) (ReplayFast.packedGroup 6 0xe2db870b0bf217ec69085fd0352051434685c90ba6174432f85cf020e012c06d8105081607ac4258851107e000c09b802501f24e9c79c8f37001a036471141378e1604dc0c28290826f16dc38585f90bf617f40d481450d1a17242e985d10096036c08285cf1cae41d420594af29c60c9c3cd959922ce29841e9934f1e7239fc79a8f370576125401a81611e264f3c9bd82591e1d000e20581eb109620fc4288e572d2a10e495b83ad07a604dca7181b3285a4e9c7728ed31dc6000c24a87a68367395c79c8e7f1e5e3cdc24a80350f4d04de95b802d005603e4a868229026e38047f3932b1e7106bea7181b7004a036407b4105881635347918f952836056ca168f571d8e04140d683170871041e72b868d081601f412786f504d209b413787af08da39bcb4a810703d64ca495b81af10a24124a21903e820f344c782810701a607440e041af9cae4adc9e7907b01ae05720a2c54d0d0615542ae86850eb61d74298894d1a4209b421c814507a6367c8288fc520da400453880c3052e38120d4c5f308161d9caf0854d0d061a142988d21049e2af456a898d158a051455a879f20a23f144c99083233203ac24f92ca833b09848928579007e1a34af487af0bd615742fe86f2832313049328957129e585ca3a41858786001a0a6d1ef0d2105260c786c282832ac45a2413ba3464e62094d28f17e9049e0ce8fb0824719dc1c4411182e22a3a085c983115e066430d81a881e31bb48d940ad84360832046c6970e86597a043c175293101863a4829e80bf0f7c1f28b4e80af134c391878504c217f429882410a3649440a4823f006101266fa94fd20bd00fe9b186570222095201dc643057e00ec0a6815313b21a0483a879b0ece1b9431c90850c8a18ac024809d0c7a0fd421a95a7075a2c4c3ec895723122c4c31e8245165231f46108c67007e09d425e951f194644ac653404982a6276484286450c92027431e866307ea10d4ad383ad009215246ab8b1520c63162024c825170e2d7462e403f83ea4ecc355403b857e190c31c8301007e00ec342854d0ab6046c0248cbd00ae372c0a587c92b0644ac12085312a4a016e02d87f70025016e3fb8cac80af0c9c7cb91bf2076109419c90351e4a06d40de89e301190126180803b0d0a046c193855b0a9a157401f86390c8a0afc321862b125232f461d804900ae16dc175814b0f92560c1208531009a055c03081eb109620fc09d8f251e423c6c73b864f0b0e310a02bccbd097e30dc02b91e91202235c62b85390e921454623904f0b7e11cc792805f18a5012615f803f0076153461d8639197a191449483010d0a046c193855b0c86012402b8d4f1f2e40bc0f5884f18ae311c620889b0f6a1e7c117876905ea0d8a024c11b0c56250c0a58b9f0f9221fc3cb83530bd2560c1ec91f104861d3c89595d1010e1d8486c8c5703161c9c441864f29522b8c1eb8294807700fc18086390c8a0afc321805b015a4e940b893850ece4e7c4948603197a44ec0a580f1020200ec0ea80890826373c62b8c3b0c9e3e5c8259047205e0b8c29d804922ee410496a8fdc80771d9c08093a50c0616dc9cf913b20ea00ec61d841f237e06f407b86f302461eac09491131fa50406137965081e341d43b38171035e06d40d981cb03920634ad180f705ca1b3c49e903080b7016c056c03f01fd02369ee89e51eb216f47aa40619f263bdc74681851f19016e01f83010c8a0afc32193a50ece41d403093d125d6180ca12817500b606d40d9818b2b46107c056808d22560adc06a803b1875023611890db011902b63b3875301e253244d19349011b0be45d1405b83be02246e7805a81134b4c9f687532959016e9e892eb03be02b40f093a50c0605d40ab8767284a24a483a939f037e016c901947d020210141c19113072e1bec04480d50a0e1d4c89d94c9150a4d2480f855903d2212c4288849118a06042a1808d1bc90226013808921ea08a40c09015203d03c69cf87532276120c99040ada73e02b202dc1df064e016c056d4212a1a44ec9eb405ba40651f49ee805a80c3191401f82bf12524e94180864326b201840ef80f11b9e02b408540f18ece06f496980f104da5aba085c3010c860afc322803f26b201840f085b712521d9c9d286390282049c6818f911b8e13847c681232a1a4be491986b30d6e1ac437a802d0f16042c441907329c6407a0a0d39f0ece4e947928ce92406048ca1092f924661acc35b86f522761e2c08588831fa63c52093c15b283607a47ac947d10965084a8688bf08760c3a030c5b7125241d43b393a5035e06d40d9818d1b9e568c056812700c2012c37986cf04de09b4091893d083e407c9018f1704723af2093cdcf00fa03dc0e782e506fe3e2c78c8ebf1cf2107ca1640ad9b9e16dc19387c925f2480c4f2805b9f22371c2708f8c807f0c041838141007e052c1fa95af03c100fe18080ad2216036c03e86430c8a0c1c0a0868517ca0c14a1983d1086a00fc0c8805a807f4e140ea803b235a03dc5b080a718b21cbc6068b1b17ce0ee401f405b87a2007c17993590b6e1d9c20587f1037e049c992830d03e64c8c00a870d0b96016c0f5884b109a22fc8a983131eb23d4c7748f4f28b23d42189d41b0b6107ce3b381232842543435886a5087641cc0f981eb109622fc1878f5928363c92187d0e12836)) (q (ReplayFast.packedGroup 6 0x39cb48814d1152518c5f883f51599053663d80550002028c60d8b6d014209d4398954f0299057e0518c1b002e32841f580a10e620154030814d993619c456640e786b2005c65087f7188e01540518c1b06d60ddc5f88015141a327a050c017194201540518c1b164a1fdc39c8c4701420f4cad38245000210e489883d906b231ec3a48b6d188a09e49a588a92aa208140d08c62815b446c4ab40558146306c1db83b90766091402a8c46802f2b3400b8c470146306c1d995810cd22db45f892312881005e00b8acc81472b340518773188d028e051801b07fe2b32051c7f7194102861468054810b19240cd405590762c9439c83cf2d5e1d9411082272762421409c40218772182a00dd01900361f0c8ca401b8036519c3399195032e06a48ca913f058e519c339801b056e1f6c2058437086a4dac8a08f110042028c0168a610afe02b41e895e7010a028498a81b71cfa0134127826b00aa039c12381eb10a624c43fc40e79b4a039c0a68e671bfa3fcc0549036829b41dc4e5817d1b6e3eea073cf191c3e36f478580a880ab018c02a80e7029a05a40af8efa829b3eb479982e7206d039e123815b02d2393c79040a18d060282051c14d23de02861588766804319cc21b9467086a46540cb87890efa44fc32d82c70ea258d400d927b035a028c1e983d10142021401087352802586c07341a9954a298456e8acd15322af44068a88833b0edc3d082dd0a31027e0cb83ff0f860fcc3c5800706f22a940ce9211013d06761cd841e832f406c0cb87931549065e3e181970816001c1bc41978f861e2c0cb901b252e027e205809f1511065e80d928d1549027e5528a55013e29820bfd5b92bd105163188190827b330c5a7403f807e098209bc13d086a190c348868b2022034409b843881a710e418c87392b8a279c89885310096486c06991ac827b04f432181c3038e10d40e995dd0d1a477c29895c5087104f6321807b0c0204b43459011038623640e995a6800f0f2c003410da8f224d4b5795c52ba212dc08640e78ece00b40684011ad7e0044633406f8e1615742ad89b50aaa2ad41308ad50c6204f4385855b0aba26d421a86830a9a47bc204806f01cd04f6001896e81cf16dc40b855d0ab6155420589d90d0610d40068137112a39f4026824f1f2a3964791904d20a607ac06f80e6826f15ac0a2406f80de04dc2ae855b136a25bc324811b0b6a15342aa8539086a0fcc8f7867d001a15ac09e8117028b070c98a85ad14ca110426d85ec827b04dc4da843507e62a24a5f8a6107b20d642da8ad5157a130409e8ab714f218c40c88a57049257148ee804d041104f63a687e70a2e09144b182bd05b60cb209bc70b12760de2073c4a501cd04463e8818d0222077a089c4b902ee012a083c3112bc901ae035926d0b3a0eac26884d305de00c2049c09314f1034e06991fc81bb099ca1940a98116037440f80a8820b29841fc8b52813f102c0828ad5013e2ad4b1e870a813f027c55e810515aa0f841398731059e12f443c81130da22b7204fc10515aa102c3a9870b225a027c80b41058e62102c0838abd020a1c2a083c1070227102c3854107859e09cc1f08731098221e456e8327081619cc2019357159a1d441398731077e4a5454487bd020e2af403686312c6e2ad2083c751252a2a243988105a3724d5455a8c0515b901b62b2874d0c9644443b5877703d900b69ab87512c6a00b4552806d15322b345628ab507661e7c319872f0fb21e544a78a8908de2af43818a6080db24ec5628a8900da2af42a6866526aa1d9cb16913f15ba1b9452a83d902262982036c7512c6a2ad43979357159a15843cf893b151212f4036923115ba298475693f514aa091407cc3c9000d01b69ab8acd12762a243de879f0ea258d455a86490cb62b543b4862914860eb41228a5500da58b2016d1e50ea258d49ab87db0f2600b404f8acd202e196c89489850c46595455e868b227e48c44e3817b0ec24bac9d28a6107b21bdc25d821d0dca1d3438e8add0d2e252448d88a506f61cbc1ca402d801a027c01689a90a9a44c40cb87670e6a179c447402d958a003456a879f1a4200b45668abd156a192c3e68563013e1cbc6ab83ad086a10e41f995eb0fd203e405391030a72223c0cb40f9838a071c812822a805b027c5678ab70c3e19f43b495eb23b500369ab800323fe003432486571a4202743488539005a2b5c5638ab71aae158c39783ad220610e40538817038a07dc0e3402da6ae000c00686570cbe47fc04e86910a72192455e8ad509822b1455a90931aae05fc40583ad15b2259c21a912b07b241c456e400d813a1a2a001c5f90006195c31c819c80071c2c2fe85f903521b940a2939f20ea000c32295dd28da58d48a385c90ba2029c05d871529d62984379844f130e2b643d79695086e10e43ce879907b20eb41e382d90e3a2954a95890f122e42d443b93a3054a299a001c70b013a17e4690870b0bfa06a40a285fb0b6e1a3432f85c90b9e174c2e88e57020e012c06d810500063f0c7de8f03092a0034b4a84391f4a06bc12f910f1d3600d4a22400d8b9e3ef424a85d31e06344c72b85d10b9217ec2fc85b7001a0c5c74d80351272238c0ac884505e6366ca57825304b23e047ba8333061500362e885c90cbe16dc016802501f20074a578327027a0364422800d1c79) (q (ReplayFast.packedGroup 6 0x158c62b80550c8a31c46ab875502a606345bd8007048a03a40348bf902364fd4342935b195d01a61fd8b9f03c2372c2a681a71f91003662b8055002a32ac003960d182232140348017001a492c6388555028d01a633195f12c8a1a34aee8c990be614e4638802d8e5e0102006cbf9002e1ef462b8055002a32ac5bd80072c1a30441228c851b96492c31484c10e9a31c464c9149021e15540068b35046a32b200acae10c7254f432e81a30c3254844b7868d004e1e0c3c48111140e51c2006c72f0e5231c40878cac8007000c552870b0ea244b400b80552c6a2ad400a854d157a00b456a86312cc600344808ad9123e1cd489587612ac62b72016c0030e162a943a8802d002a190c2ae82150446595410086010ec2253420f401580062a9438587512c6a2ad4016912d002e01549cf87650e6a2b640068ad50cb65a0a006c79d0d2a492c2b293d3157a25548ec846f0f62027c544894105be2a62001c069078e000c3b3800d00d20054049800314c24fa455e96a1225610e49498add00de2a24661801681270054570406980d2000c00693e9157a0054530874d153209e43b3912b0ab6157404e8ab715be12f439786972a3e22a4148809314f2593c9448a8b07b226d421b409d802a0a44006912b0006298454c827900d24fa455e8ab5048a359425e872f27f62b72034c0032bc1003600195e100061d9c2a68abd0ab600540348a9915b20f1c2da80071a6e10e4530874d013a034c34e817702e61a2c09b800d0cf902765308ab5048a302452a4069802a000c03496112ba22af43a0838315b22ad4530869504f25544454829107a60914807843480d32ad41c18a5504ea005456c8a5500060a44122806904f62af43a68a60802b000c3a891e50f2603d489696350ec21d9c01687270e6a15343218abd2caa005455a8a6102161c7404e410b8d2a1dac5968acb15a20ee4925409d8e9a12f4ade8857129e202c08586312cc602743ce8aca8217294454383b92c9d027631896630a7e293a00acc0315262d3c54b8a950e3a1d3434a89f680071b94085810d00061d448f29635005a00546018a47169e29ec38e809d2256530c614854d0d2e1d1c4518abd123612f4abd409d952e1a543978b4f0c8626a455e874d2b5a01a44878a670d5a04bc1e8863b040a0ff4acc4015800600b43a8963523ca042c00a84b90c0202744a5864313522af452a8a8915b22ad453083b90d2a047204ed12b0dea279a00ac003005a1d44b1a810b029a006c5208751225a293c8f28aff1496190c09c903d055a1a2c0aa85390eba2af4324809d097a1d3400a818714a50536001801b07b200b43a8912d2c6a479408583b9033606942ae854d0eba190c55e81550d16027432d8015129a2984b4a874d14ea29ac5398697029906968f28138833709d4398800300360f648f286e519c628ec09c80030ea244b48f29635005a18ac0aa801b0216157404e855d0de62b6204ec12d11b210bc0bc4003821a042c3728a551532066c122809d12262b6437a81a5000600342b58691207a067c4be41a5802e1b940858a55021a2a640cd824512262b64895873522622af40d28a6107d62b820d2d3432b2a22a4a968ade83374214b4a8817033504363c9810d033604341af41a1a73e1cec108410d8ab6157408689b51a49043669b8185021a25bca5796a8821b0f1c0c2875b0aaa042c3e8875d0aba29c43c9843900de39f406881a5037d042e0d0810d0fa21e4c9238283078a10e40cd806f295e2e6c4b7810b0a39066e0cd8138821b0f4c0d08435087204343a891e52c5e58b4896802d10aa52bc73e896f0cb64a840e1927b24ad04361ac83d9153229842048373021a08149a5824483430f3c0c296c9130210d41b587510811057e1b9815e83371c2c0cd8185295e5aa4385419b8bde1c2a0cccfeb1f4a10b481641978c9225ba09dc2dd027501ae0cc806a82d3583c4b2908082bf569c1e980d281cf09d40734147a0ea46ea05aca5500aa02d4ac0866920362bfc572923116160b2c598410f8c861194b428aaf0176274a05ac7f71669015602a800702d1013e321812f0c0234ac92c80b5009d02e639c8643050a04bc00f92392a52043c02789d51a5602e461886cf0442548a02ac055076604d63fb8c2a809f04bc2b785710c8e013a02ac16907660eb400d92bb028e300c0af86690cf61004918896f244a30a42f994c1130a4d5c61083b30c62303409a805482bf0ecc54c4147a57605a41d6873f017a0a044c2814702bd05a61de824482bf1ce432280bd0aaa02dc4b5414182822d4a078c1d5270a5ab2073c3e92a8a1f8a051c54d0325028601294d502a1005e00b86950d2e32748958c9e802f028c60d801719422db41f580a10fee311c07383d1048a4d0c454874b04ea1cc448884bb01e2318c96e965f18f657b464d40f18146306c00b8ca116da0fac05087f7188e039c1e88245268642644b488a923121cdcaee85551196192422790712142327c0788c9c81cf005c6508b6d0e96028c60d83eb0142015400080e72bda326c0a68c632bba199c566414d84ea1cc4b2f86311152255cb11876d0a7d039e02a8001002e32845b6874b0fee311c0518c1b014209d43988c7b01ce1cd439b8c9d18c612f414e80692c9e3224122909117e1039e63d80a31836005c6508b6d0fee311c050815f048a) (ReplayFast.packedGroup 6 0x7a44268853106a24c43fc9165085a474a004c00320364d5c00d80970382073c0e581c70cd21a3414d964b0f7e58ec33d83f9080205243a883d7004600241468e790afe180429895d11b4a09a410e81e9109a454c04c8cf91c1e1fd470e40999b5e1fd46dd4009838e0f5c73c924125d6092c146821d002213c40cc8e6120ca00247974097800619a480d935700361a342ae964b0f7e19ec14d878b2c760fe420081490ea21f34a56823f04860a3439c8247039606c473c831f012e02640bf8cef048a107c617809f0209025e04b872503ee107ca5a8ba319ea0be47b39104848f0d240e1908f055d090e98680bf004a0d2211fc68d0ab61574af5965119de4e4c52e4239804a29da11bc55507ce277211ac57f006508c637886ef009507de0fb95d107ae071a115c055076e2e8a113c7a7009105260a48002843b372471982c119cd082e1eb88d884033a3c9788ef8823310b4941927282230cfc10140f9a7a203fa06ace0912da3a52060c0f9000603543248973043a45241e68487125a0fc40c6805b023208540ec81db00460de465e8929284e04442bb862d20ae39847d28f2f1ec2030421293dd0416315a088c92d07e203541e6818d090e016c0e183790e724cbc141919d05b2087408c942712e632f41ec866304a244bc522812d04c6107c62b91fb1746005cafa856512c6342c13e40d5843a0a0c1e6912f0402000c243818d00b60464128896f2aca035412b87850f1657c4088420193c2491c21c91cb04010876ab88002843718d42b685ff044e086c10e93ed0ece5abc3a7826d0dee50d43d481ab0b65089e30085ff0cba42dc11394170e2e4fb2113d3ed0e721d9c38c9209134d08760d8821ba73e505a0f0c1e1000507de8cb87672ba2477a0d9cfdb1d8d04a60948afe831f07dc1ea89ec828315f411b40238046063a078c72f26c1008e07893e52cb6008a078c5c7044e03c411581411f8247ec03791090c9a051e9bb8b528283089c078822b00360874619963b080503c65588147043a58dc5f04023a7ca493410d814100462dac2b180f11f8208c43fb91092bba09948fd8929036650e402d818d2c1a095c1d680f483670b6c0d940f1a49a05045b58563043624dc33d901b0b8e089c7c182452ab2192c11a88ff120a28ac16e90990dfa1be41c693ad07b203c45ec423597f62ac45e842319f821fdc884826523f60b6c9f286490cba198ca1e82271cd9063e5b58141828213349f24141828209842e38f830e9a4f9432e81490c72545c0c7967f1f82095cab0924d218e19441d683d90fce25844028a35125108be1d685b50af508ae2e393e50aca181480d805b174658347e98fc123f608543d08f831a621d2c260826512521c041f691490aaa314cac58b0f26b61f5411a8c4e844f171c2b2805504461f5c9f2901b00b62e8cb068fc123f628e47c18c3d1259087610e901b27c908761119357043a171a111c05510f62e8a10ec01b080619ec7c1924b04371e8412242158ee6406c0858b5284230f1c1d39575101223b422989d90742071435e93b4832b065492f420da1ea149a100d24712dd07de322824c83e71d4c240404f87aa013a08cc739023103be12f80ee800b1c8400241ed8f6a466a089c26f0225079e3a3840c81db03b4abb41cd8c9e0f8a0e4c67b0fe106fe333818d07e20f1c229898f0bf20e9426541bd8ac649c20d9c3e9132d06be33381e0835312548328ffd05fa3b8a0d3c4bf0982316a0d2c7b5002d068e32e800283371da46ab8c8a83270fd44fa418787ea000a0aac68d23be2ae2062c0c501bf0f0412240c5a5ae0912004c0df03ce212c41f85130b8a031400493a6829b4aec968414788160992078c01b021603c209bc54d0d0651c40f1410b8fee0032078c01b081601bc1ef83dc81075a0406a405b831a190c4ec811b0c8a18e45f28685000e406c1bc810b07b2016c176875301e2120497b81df019a4b4c4948cbd0aee020c526813725d600eca64842d18ae048c5d14137a03615dc3a982ed000e17f41f3800d2212048e3fb87571a922c3a041c5770ac612fc7e0814122121d2c31e87f70e5e0994587945705b609cc00b89d70326314a02dc62b0c86276408d86450c721a1408583d917ca001c1bc901b031a048ca56805b010601ec0ba80d5037e00a41d68467026e00ea091c1df270a0de465e85770ac6509c2888fc12b161fdc7b4405b8c86276408d86450c721a1408583d917ca001c1bc901b031a52b40ea811d0b6e17ec02d80d500fa00ec3b382b5125232f42bb8147029a0554216841f149a06eca86802f0245055662b864f187505367d38df91ec62cf47984147997a3f040a08fd308521d2c8fd9204826f24a465e857701ea10b42148a4c824706fc1d68379045224a465e857701ea10b42148f6b0169016e08d818d0c8619144ec8be50c721a14a56811d0bf6001c80d80250196538c02581bf075a1d9c37a8929197a15dc02d80f4823b4e94301410b831a078c0f0817102164f440d380a101a9042e003818d125a078c9698b3924da406c5f284c9021604363a980cf0245042e1d68379125232f42bb841301eb315c61d864f1aad034e31881f4813f09dc10482fb1cc2404c15e902c813b0004b274093960e0edc579406f826a50e45fe4069839a485200acdcf291a3692006c773002a32ac00686431932))))) (q (q (q (ReplayFast.packedGroup 6 0xc321960c83ef464c00141e383c63ffc0fb42bb83ee4d0c0e342b9832e2fd40dc90b103450886156862d055102e61ea804f0172013c09783d50a620884a3c939306350ad63188c4a8563013c1ea855501710556205862b05521fdc03782ad0ada055492c824504370ebc11e415580361a0c10d40098012055208ac009022901b6004806c828300240a041a78012069a006c009001903d600480f482170024085406f801201ba09ac00902690abe00483b084fb002413e42ad801232f2116c009045909960048264855300242bb42a58012509a068c00901a103a600480e880270024009429f80122c1214dc00917850a5600487aa852300243aa42898012591a141c00923f507b600481ec850300246e5427780124172134c00905c9098e0048c5484c30024a69425780122c3212ac00917dd094e00487ca84a30024204424d80122d52125c009183909260048b62848f002460742438012101a11fc009080908f60048b7a84770024642422f801230aa10ec009195508660048c56842f00246574211801219f2100c00917f907fe0048c4883ef002461141e980122dc20f1c0091731073e0048b348397002457341c980122c720e3c009165506fe0048b26837b002459941b98012309a0d5c0091901068e0048b7483370024652419780122efa0cac00919310146060805082ff06d411e415f96060b4a049c09307820ee45c9415b806a00dc7544159805249ec05f81c082ab323c20e819a823b05dc08e414f9bc2370c54e8dbe82934b4c729414394b614b208acbd3182e06f4614410dacb6000a041c2a9071d00e6004803918e101860af80e48073000c01c818d28560fc41088663031a02c41e3869f07e22f940ca81e3037e020a01cc03928564214a15803918062d5c12283eb1aca42644b480610c921f7400d8c672bea19340018c5918c60fd421b814b09921534a458fc91d321d9c162810c80c300e45ab8c031aca42644b488a9076e0fac9bb90710ede06946378097028644ac6338c5918d61ca4a8840398072300c3ed824512522f841db87b700c22c541e980e52b8a2d5c9bb9433032d01866018be107d200e412283b7022a3164398959500c2318c04b8c66822b00e4601824517c21534b0883e922621d9c58a87350dca338c635403997c21f6c4948c03022a5a5421a8817027241d43b38113225e2c541dc94ab2132256c0a48c5d111e480404b80388293190ca8a868d0267074c001411587a250aa081c1b50d19016e0aa868a80a324f40c691390292016c0e1805107b2078c4e881dc80a324f489c8009029201441178023031a099465e942700aa2e8c62b91fb05b657d44b18961112223f4197813303be198c00b87d72cc5014649e8149031a199c0ef932f2272016c08a81c3020601420a4c93d000644e40a494ad00b607fa0a4d1390cce016c0ff854725a5047e3b287670e6a4d2208ac54d0a65025602980952729041626a811481c7038c16841019c960af47e740e587a610e206bc68d263603fa064c311264502c61f78d368133197400d40978cae006a045c01b0cba195caf6920901ae505c9e8406d80fa1bdc3d487812412015e0d880f6808b2e94a9f8217053900fe0d1801a8057432c3b3401b803618e401f85790f5a22cc346868b2c2a17f43d78057043214c200dc01b2bda22cc01396ab28e25894001401bad56006c31c868b02e259fca4c401b8c7222cc015814f0d1500269ab80032c961efc14d80090c860ae2004d3570006592c3df867b2036006c14d92410f161df4b1d866907f210041ec87cd0d1a002411d866102ea021c298857f025e093c0118379008a01b40458dbb1bc637c46f9815b234a2a0a045c08b1e2a3cbc7948f2b085a124c0f584591099022e072815b03d221344289153110a022c814906520b610b42728ba305aa300c058934a811703940ad8a8320c2171400b406d9f4e3be47d28f9f1f3a37242e284e518c501160d581c88013000c33493570036592c3df867b053649043c4877d07f210043e680970382071c0e581cf001257ac24696510202479c188857f05e6093c6d2806d008a3ddc7b88ef31d1238b44ca8f78808b369404c8045020a03240458f971dee20dc7c741059c8238e470c815923a101166da8dcd1baa126402240c9852e022c673914d023d026674e8dab1c123a5474682970a0501b68da806d0132056c6d48e751c0e39dc21682970116220204cc1e910a2032404c8ecb098e3b0a04cc1e9109a21745758099052e368a064ceb9098e3aca04cc1e9109a2174425916b057a2bac84380c91b66144c6d8406d9b5a3a847518e730372382a004c01b00064d5c04b81c1039e592c3df867b053649040e58e21038e19a4346878b2c760fe420081491cf20024179832107aa47746d2806d0afe180467785312242093c04c8f7b020a46d48b08ecf09323b52082cfa71df23e7c2e28200813339e404c8e3f020a027c2148fdf1dee3a344ca8f8e820b3a7c7838f091f09027e00b8c3b0c96312a04cc42b03d2213c44d836880db025c001901b26ae006c0e081cf0cd20fe40e3800907aa592c3c583211b4a10048ee82f3075a072c3df867b053649043d8963b02921f6c04c809f085630bc0828c3b188e312c61982890e5e01b204fcf05185e10a48058ef6813339e404c8fa71df23e7c9858e8e8133) (ReplayFast.packedGroup 6 0x36c346869108720f1c1d6843708160034179919303a607640ed81d701ee06dc7f88e3127c206cc0f8923b10a2221416a809700ee1b640768e0120f61e9c82f4097881638ac876820880db1a449e8857f01b61a3421c83c7086e102c384806d2326074c0ec81db20e6057407b8e2b1e0a06dc87692b71da63b1c104825f023101b63a787150d224f4425c868d273e0844a0a856d00d9011e346800f8cc6000a004c0390a721d6c3ae8531001e17cc98f86830c0217f400d806b08720f1c1d6843707b2039400687a10e5e1f644a790b5008e0aec0208008808f1cbc3ec894f12ba0a0400b87692be631f2007c06b001e07dc08d400f8a62055c01c806b08720f1c1d6840b001a003c6598d131a9a358407581f104be030c427885110a61ccc44d888512620d9c16a87f9216209cc3d087d9070e1b04606400f80d61a2c29881570eba1d6c21c83c7075a039421b800d05e62cbc007816d025a04940d681f7000602640c981db03ae02a470080df2302025c02382b7285e1b5c94f86ed05e21a8a06fd349199608a435a86ed005e0502054c75d0ab655f49ef86ed0d66106c1298798812f102cb4d8e3d1ba202a47ca40479bd6102c8b085d51ffa411470180471ec9003e03580e50eba1d6c5978deb0d1614c40ab855b0aba10e41e3843708160034179817903820764a4989cf135e025c30e800f03f6435c8c092b327c206cc14581f1005e2144a5b909d110a39ac16a8fbb041204042ea82fd20c901ae00682a501be01ac13e87f70dca040c01c823d0e521a543fb805510e602d4060922d026a04ec10e410380d6040c02a87a1249603a2081c0df00d61fdc179827d002e025c10e810d0025037e03587f700aa1e8400686e50dea1bb4152821701be02d4060813505ba048400b8103129e42d410d412180aa2524297891b04c223f44528805021e04840aa926f0071037e3fb82170f42037c00b8949123623f4074812180aa492caac8039021e098206fc7f7042e1d1434b82f301be18ac32292650072255cadd8003021601ba06fc7f7012e0874146816b0552290c324868d0d1617f4298406b801a0bcc10c8143028e1bd41528b0f01be1cc40358017012e312c32c819f188101ae0a382190dda314c34b800d054a1d240a18b0f0dca252448d90f9100a258c93281212be618ac1ec806b18961304abd82c4828f06bc0a1894b04321e8400686e5054a005c587875703ea4a3c315890f12ba57cc1ec8147055a026403589b6828f4a3c48786950e9213040a3911704ea01ba0d7c1431296086400686e5012e0a946258b0f0eae1d242608695251e243c1439116833f190c0b5c16b229e17e4914819f14c9051e2b284c10ca21ed43a48695251e1cb4487914512ba445c42c86172be609c416c8aa8828703040068c3b0286253c85a821900de35945a94143843204840a186510f6a0bcc037822b028d050e3d081430072224c0788187855a025c00b4143ad1a005c2fc91fe824308643d086e505e61bb40378c5305ba08ac3d98121002e025c625864f01e239b401c914f055104863d986971292246c87c893f12c61594af982ad013226da081c097055a03c401c86450aaa02f415940e9807e0ab203fc07f00f6157407f89c90d190216209841f03a6040a01dc55501fd0036090854d028603fc0a184b900761e84af6854d01d20304156800d1a621fdc4d9400d8f4216dc165800d010a1da2074c7a12bda15343a982f301d2190c34693ed0c9224f43b482ac81d31cbc3d085b72bda15340198603000605c4b0680e9075a06d40d783d9055a34c4169806e81d30ab4154806f0f42135c179822b000234c446981ed26b603a20a1c54d0ea60b449cf8187086e56ac00186672216050a0dcc0b105e603143d080b1045a2cb416d8c1f1a6206e216dc27519461e842db87690c62192451d868d0d1e0f64321811d086d08b63d082f3044a244c5948d310ed208b432490ac839f1e846718b291a62073a168d1310e6a15343a993ed007657b437282f3027252bc21b843907b20eb41e3825715fe2fd40fa8ce30c622f3a12bc7a10f7a0b6c15f8ca31a62095c0dc42bf85b61ef43d0822519c62ca412bc5650c6242ea112c7a1044a2c246988256844b07d43188c20807700ec090d1b9007100ee01d854d0ea61b9417982bf02724fb4898939f295e1c3439a843708720f641d683c70f4257b42a6875305e6005c2fc865f00661ebc4e6852d12ae172c8c482d920fa048411242bf8e5e57b41798023055a0994318801701460afc060806f04d20b44169c07904790afe00b80a304ca0b6caf682ad0f420b4c14182bf0552314c58785630d2e497493242d385b657b415687a10fee01543ec821712aa1a5c3dd922b057e0aa2168c2db2bda0ab43d082bf0fee0aa45a98c530ac60fb4a7942bf8c861534aff801680770afc01d428f8c620ab201dc03b0a9a41d48dd8002807758442a6875305e658d4898939f023e00e43938735268e000cb068fc90cce442c315803b274a044c0a4852d060621c49c2893d07ae0d3420f8a1900de0f64571828f147507960018b4102de0792167c0a7036e59cc27441978356065c0c88b2c80a30eb4003805085970edc1e0822f0182073a14ad3a504ba12bc25987668223198c14a410585c2007c52c810502220072163c12b06410b1610a8002857f)) (q (ReplayFast.packedGroup 6 0x26c0e08175026204242fc8210802300340358437001218ac9cf86910d1a006425c80130072039417980112692441c665826d26f608a408f86b50dda00bc01387150916238401a807b02ea015a01ace3b086e18ac9cf86910d1a006425c84390816180c379857f01ee06c40db803509be00dc0f5884d10a220d444280431d9a38447608eb1057a03ba021d3fd25f63baa01bcfb31dfa3e7471b8f8d1d2603ec0214035887206dc0d880e5081600d477f8fb321863a5c6678828806b07ac42688351dde3a1c7688e7b1bba3ad200cc171008d0046179806b01ca00d402c80111c7600243158691002600e421c840b250a07c4425884d10a220fc4248835110a00dc76282d505ae1ccc13980190362000c04c82351e1a3aa47438e1519ba3b4473d82ff05ee506c329818305861ef42b294ce803301ac01a8e3b0022102c94281f108720024009862b0d22212c41f80370d1a006421b4037897200e43158175036e06b401b80f70092136487e80c3029e139414b8ff680b3333c7ec825b205500d6008806b1c760024315868d0d224e7c0098039087210dc00684df00b201dc023808b1c4200d40318065036e39e40364065978e089a01ac62b0872019424a8035036e20c2045c00d00d610dc004862b273e1a4434680130022016403b80470072137c71d8439078e0eb4072840b0dca0b242e78e1b27060adca5b86ed046215bc07b81b1036e189c73c854103d62144442808b1f7614ec04882d718fe244c1128c068123409c76082fd1fa9022e0328f6700c501de71d862b0d1a1a4401c843700f6055c2fe817102ea01b4a5b852900521d94099880280db150426f8e21006a019403184a904b23f82031c40b204e45dc7ea405980260024035862b0d1a1a44072843700c6003403580090026004402c84a71c7618ac3468691273e00e421c84370816011c01b8e211cf200d470681f100ca214446285430a1a40a48bb8fd680b3129c01c8e3b0c561a34348939f087210dc205806d008e00dc73c803503e2019412c825f10a239147f188c51bfd00de0db85a101ee1bcc9a34035881639e40f88851118a01dc01a803700b23a9c6ff8e0a80ef102c73c81f1109a20d44288e210c5610e421b8fbb133e14ec00c81b10006026411a80771d0a3d1c70940778fea4ff4776406d8d221a34072843700c701ec30081752a1a00a402bc0bf003304cc0e0401180d600243158691002600e40728439001a4464008805700323dcc78084e309be3714031807700da01ec30080bf0052543203bd19f1edd01b6035800d086e0024315939f0d221a340238f6d00264464008843900ae00647b98f010072137c03184e31b8a06c471d84a700da15fc773849520423e7a036c62b0d221a3425c800f0c05018e74984a701a9015e01c8175036e03dc4c886f30b424d1a008c06b001218ac3468691273e004c01c8439086e00341798157008e39e40db81ad132204242d08010808f07642e985dd0421004e004862b00d6039421c800d05e6135c39b85552c6a1d043a7931329d602eca5681b1036e441c8778e3b00ae004c00c82a31ee644647198f011e7e3e7c29e809112da236c0ab916b27aa0b0406340138026018c0b092bd1c1e3b3c741850d01c5004e71d843707b2102c0f8884b10a22124462888500da14f42a296bd002601946ac8f5d008e40a472e80fd02320b5c0488509030209cc14c877880db38ec20581f110a22214427884b294e03941798e5f20563f947af815b1dc2333c76880911e8e0b5c07e8815040e11c43fd405780d6155400680090c5658d498994ad1c761d3ca7590ef05e603948838439036e06c439b84d70816015c036816703e2214444280131d8a333c70a82d500060af48c990731d69004e71d840b03e2214446285452d7a01947098ec302320af400180131d6501b603584d70e6e155400680090c5658d498994ad087206c40db82f301ca53ac883874f21de015caee864923fe0f1c00c8f7322323c048de80d5221e08ec6068b1b16c2174c0d283b480af00d40b182fd00ae00647b991191c5a25b47b8405785fa058c71d80e508160bcc0f88851118a221402396bd1d8a333c724947f057a000c0098fcc808f3d0c7238fd7105a0af40018fcb0027464c839400980d6039421c840b001a0bcc00486450aaa58d43a7931329d652b40db910721de39ac71d8ff11bb64f84718918103523eea004c00300d6464c04c803901ca002437a8cfd08720f1c1d6843707b21b943d087d912ae462409482570026596c00b401380d610e41d6803901ca002437a8cfd0f421f644a790b5232602641e3843707b20bcc02382bb00260ae2004c03900d610e41e383ad086e0f6407282f3001218e4321800323261e8439787d912aa253c85a8047057608f4009807905721bb408a404780d610e41e3843707b2011c5b780791841011e0358439075a03940068047163e196458d404780d610e41d687a10fb2253c85a83c7086e0f640069343169e07346064009801201ac21c83ad01ca10dc205800d05e61a4434684b9008e015c02581570c0205c40ba800303a6076c0e081d7017e00a401394b708ce513c70091811c624f840d9907b279d015e179800d00d6039421c8009008e1a4425c868d273e4f442bf806d29924c843b2811f0e1a01dc10894150116015a03bc06b2302) (q (ReplayFast.packedGroup 6 0x2642aa92d3038a0eb420980118aaa00e42a68c3b18961a4c00b400b807e0024af08767001610dcad380130022006434189d90c9210d41d68d37007200540e08117000609dcb22802080331a0c4ec816f13a2070453b8025242659140a84015a76a000a008c0092bc2002c3b380130d0610dc034855d2b4e4c342a68015086a06b473880191a6e003c4ec85ad244200fc0bf945b0c920eb401c840b05e609dc00b817d03da07c442989310ff21e8401b93770021006601f82f30012002c3b3855d0a9a004c0e8843713b234dcaf0803900660064293914122562eccad38cfd086a003c0bd8649075a33ec008821d168601e200cc00b0012578401c8767002610d4007854d075a1e8401b40138016569c21b8d3700121d9c2a695e100720bcc00d896f0d0a05dc06e800d198207942fc80330a4e08f4149802e801b1a142a681e10006558409b85f9236d002e00487670aba1534af082f3002625bc342800b286610bcae288d9003217e402d90f7001900660048767002625bc342800b085e57842ae82f32866571446c826b0a9a047435e8661289a003498680030ee60bcc062800900361d9c2a6828101e5003600c81c4801700243b3801312de1a142a695e10872039400691df036e00d42fc8601001600663f88002801b00243b3801312de006c2a680350bf20064006828113c50066009896f006a17e421c83c701ca006c1ec80090ece1534af08039169e0b743d080430032184466481ca80870024af0803908720f1c009896f006a17e41d680e50ece1a1400d83d90042045c0e0817b28222dba01bc28116de1da400b400d802625bc01a85f90036003400487670a9a0a0421c83c7075a0394af0803905e61e843188011165231f43f6821c801b00243b3801312de00d43008531049e17e43428439078e0eb400d80090ece1534af0803908160a0400b8fc520da07ac49788530f7a24c43fc93770f42003201ac439078e0eb407280090ece004c00d83d90a9a578401c80330f421cbc3ec894f216a00bc8518c15184208bc32c8c0c805f1e845a782dd19922b92009c00300121d9c34189d90c920f642ad855d0a9a578401c82f30ee60264b2281d30026045c0178439038a013413395c514ee00a424486e100420edc049826302be02ac09e92d8805f004c08b809913b200243b386832c8a1dcc32483d92bc200e41d683d30043002417987a100220b740108cc9268618c401988a711160c24102820f289a328a010c72f004218c4594402185ba1e842ab915a8027074c4ec80090ece1a0cb2280990ee619241ec855b0a9a14e4af0803905e6070c0e083ad07a6029c53b802909121e84397801105ba004c57f802100661f64056915a80430024af083d30ece29dc014854d0a7200e4906925728b6157c01088cd24e22cc2010c72f014e0b3ca6b84bd1631004eaf080390e5e1d9c13a8cc9071a00cc45485ad10ea57040294011801a078c125400d802e34c46104009807e01ac004801102ee0dcc4b7800f00220024035837302ee25bc08d813902e6034400695a707a65812006c01700d60044004837302ee25bc09c80d10ee61e8432491ff0072003467987691652087463e8c2101ce2fca008c2f3001a01ac00480110026191401c86430c7218ac137853106fa1b9401087a105d20fd421a83ad036a1f64a8c8957023a247c3478649002e1da40dc8c7d0dda2524653401384de004a010c0110c8a1cbc01c4013ab4e486c001401180d600241378531273e0bcc1be80b10d221a3425c81130c92018401f80110dda009c01c80130e5e00bc0108ca716ee05145984021897a00845858b4f028a3082010c7b30d2e1e8416e816915ca00845b7402f801a2c6c6068c8316c21ecc1da4013801a004c11d402781761402009c00d001201ac179826f06fa02c429886910972018401f80110dda53243a0822f0d1a192400981c7037a072c0ce800313d606fa009c23d007e0874006800900d60bcc137837d0a621a4425c868d0c92044c0c880030c6227ac01c81a127a1004601f806b05e60024137837d0a621a4425c80610d1a1924058800d0dca52c404787270072004c13180110372009c5d2802f032a17e4125402f80d61b9448981c7005e072a013c19b034618c40cb4013801209bc29882f306fa01ac34884b9011e00e401f80610162004c0138b2d165233cc5858ae5005f18c49cb402780d60bcc004826f06fa02c4298868d0c921a4425c8061011e00e400986e5004e244c3f68b72804f0024137806b0a621a4425c808f007200fc179837d01621b9461080d31849004e0068b1b181a01ac00686e5122631fa008c06b001a1b940e48247122606aa004c03f00d607dc004400ba61e054411c81c0801301ac21c83c7002600e400480330022157431580e5004e00d40ac800b006a004c01c80090066004431580d1059a00ba01ac02700d6004c01c8009006618ac21b965b005e18040bc81d90d1500be008855d002600e4004806b08720f1c07286e50de618c4651802f1646244c60c402f802600e4004863100d610e41e383ad086e0f6407286e5057e073c5e7402780d610e41e380130072002401980110aba0eb407286e5022e04b437986310a9e328c4468b288033184431881e88023004c004862b00d610dc00682f3273e1a44346801103b6022406c81db004a) (ReplayFast.packedGroup 6 0x200a008c70d0e1200fc00782ad0c860034004807d13ce44dca7a86310331003e01f8003002200340048055055a004c154800f0cc6577401c872f0a7214c400a85f30d0a010200ac66312de1f240a582412c41003e1548013000600240078005000e004433195dd007200cc14882ad002a0f5405a80ff0be6002402a80f112aa239c4a784bf0e5e158c2c5845700de0a9413e948326b6085a00ac2910012015407889570e5e000403782a52a2208f2009c0030012003c00282ad00220a4402a86632bba00e4078895511ce00cc3a9854d1f9217cc97b93ed0996052400982a91546158c3ba40138a9a3f242fd960d000e00340da81bb02220334067804b09aa00aa008c00904c200241568055002200e40068d570c920a042a680031f9207cc3014011801a1914b05803a801b00fc006400f8fee0022006c0090fee0024002800d14020f5405a8731001e05dc17082c7040a01543008291055a065431787d912ae21d4150823c801f0014006812b06de54bc001400d800a003400491ff0072003c319863104c24cf4156400f801a47fc01c872f001203fc1328005000e04d42a682a5097a25bc324800f04c21b3499e804f002e0ab405a96492115003e004805507b628acaa68186800b0014122400d800a0034884829a801b05d40bb895302e200340078153036a08fc0f0400f8c02002413085fd0c0205d40bb8953001a0eb4007868d0c92005c00182650f7a002409a82df013239b4156400f8be614e42aa86830072006c154802d055900360bb800b883e002600583ad001200341708a01001e1ce439e8531101e502407f400f80160024003814c801b002410c800728720024003803f18960864141800d00720ad400780170d9a31042b1800b07722c3c39c826507d2562c8988c3a801f003401c84bf0c9a422c5fd880b12ce42045a9400d8016002410c8007001a02f43c6400d801a1cdc2aa8645016e002c1d6800928da13f42628b8b09aa02bc083925325fd00362aa864500160eb4004801f05c22804008800d2626473c11b868d01f2238481e400d8012002c1d68a0105c2155405d800f001a01743b3400f8c8a53a48ff400b801603a2006c233278d002e0068009001601bc00782190506099416f83e90026310415891b90d9a2c3c61d80e7002d004e3cf862f14d1003e004800b0aaa19148dc82a500220aa400980150be6003c343401589821f7c84988ff11ce158c317879f0aaa19142c5844f02c9004e004800b0c0a004401d809f023a28ac0c78731161d004617085550c8a04bc01d802b0c0217fc025802701761c7c5c584fd09fe1f1c4c5400d800e0022005c009000e002c01c872f001200fc10c8c4b17f619346988d5723d61e7413e82a912020a148958b0f001a314a005c00b00721cbc01f80090432005c6258bfb0d9a12fc620879f146a1964551856312ae255461d821304fd003613a808c8017002c00b8009007e001c0068c410c86312c01c82b5050608642b2826517f60fa4001958b2c1a30ea006c00b007e312c10c80390f3e34c4623400b807e00240038c4b043200e439786cd188219646ab8aa31876000c324817b0ea61534051896f05124bdc03985d90b9a132c07084cf003900265d18005801200140014009801200fc156800b0aaa18c401c400980060024002c005001a464a004c00301320bcc00c82ad0f42005414f80090b6e198caee803901e2253c85a806f05ba0044126951d002500460018019002a002403786632bba00e439790d30479002600b801905e6005414f87a10006026415680090042577401c872f0ed2492c13d80150032000c04c8011013d008600c82f3002a0a7c3d0800301320ab400486490ed2578401c40198006026415687f70006008400c82a480430024b0693e9231624cc32187390072048c15440198032008400180050c9e005c331967b2bba31046ab803880330064010c00305e600141d69139044500660018099055a19342b280150f6a0024037937704f62d4c152805f2b150056001800500125a848dd401385e60a7c002824d040207fcaa3959c802309248698246801b0014004837306e214c43b34005800a002e0048766800b0014342811a800b1534002800d0c9205ec2aa803900160a9413284bd000602640c68663055a01bc1db801701060042006c00312de17cc005801b055a153415280050aaa00e429c82f300460de40c6800d20da0a04327965b032a0a7c016400d8aaa00e4005828e800b004c00682f300160de400286632cb6077c87b855503860eb404c80390a9a0ab411082a9033203d2002c00d0016001402880990216002c0084005800a002c11f40138a9a52b4006800503aa076c04c82f30016008c1bc81c1002a25bc2d08012802b003400281d503b602642aa803905e6002c0118379002a1534140896f00ea004a00acdf920da139483040138382155401c8087044216dc6fb8f2f1f4a2cf47b0400d800a002c1214005800a0784179896f02e20032002c55500721574179800b06f21a0c00989d103860704002939b00060264b228015041629dc10a926d03fa02848a58413010230bc10640158382070c179800b06f20304155826908260ad476e40138a9a0bcc005802306f2000c0ee8013051a030413494ad1eb637bc79393ab1f35004e179800b06f2000c0ee86832c8a)))) (q (q (ReplayFast.packedGroup 4 0x205c3b3813902264e7c1748eab04760f4421a823d0e9a191401c872f0c5641d489786e507b208bc0ca82af0089001e001908507a210d40c2825100065a5440b868d210a04e41e884350cc6074c854888e800700140078643000649642b7812f2296097481e800d052a012c01590cb00760252001c00f025e1b3400f86430bfe000c004800b000e02e4a8a8d2b11b2477c3b3807d00fe53d406b81ef05c207e489085b319de4a840e983568017000c00540098c861cdc2aa80b7034200f2001c00f0bfe04bc32180030e6e155405b810f00e200ac047400380061a0c2a6800f0d9a00fc00480110502049a008c03f001e000c2ff854d0aba1a0c36683cb00120a048df8233047d000e3b39075273e0f541e5800f0bfe04bc00f8643001200443b280030e2a1d3c00985b32242005ca00841328a208fa00bc00f025e1b34321800d062a1bcc00a84d5003e1e641908253067e080c01881890209005605980cb03160292009c00f0c861a341e5812f003e00243cb87890b2600ac064923d0826087c801823e8023003c9cf83d50bfe04bc00687090e6a00443cb87890b2615bc2b8802b13ce000c006804b001e04bc366801f0c8658348d7813f21b20c841bf95a9239a2622008c735001e00e42ff812f003e190c004961b0052000c0088113010a) (ReplayFast.packedGroup 3 0x2f9c64181e71635002e001879f2d2a205c3b380070c560f4431c9075210a04e4089912f030a2d42004c003000e191401c872f2d2a205c9cf90750ece421409c811305d200544ec8eab07a210d4321888f0c7218ac89784b90be61b941ec837706ea007c3b289e729921c340338a23054e1e642af80090016336463f8b73165a0734651400b8006002400f9695102e1d9c84281390972001c321837706ea279c03387650e1a4e7c83a811305d200541e8888f0c8a532451182a70f32157c4ec8eab0c7218ac21a83d9299a323cac58c748013000cb4a88170ece421409c84b906ea532400180070c86061484289d92d2a)) (q (ReplayFast.packedGroup 2 0x18acb4a881720ea1d9c8428139022644bc1ec800b191e2c7c00681cd16cd0036001800b210a001c4ec9695102e1d9c09c8113273e0ba4755864318e9002e001908500121d3c5fb80070c8a00e439789d92d2a205c3b3813902264e7c1748eab07a210d43159075225e1b941ec879f001612fc6a3856316c2) (q (ReplayFast.packedGroup 1 0x18e4321864505d2276401c8eab0e5e00243a0800b043a08f40d3823b045e09e4157809d00020a7412a400b8006001c32280390e5e0f4421a86430c72) (ReplayFast.packedGroup 0 0x500060f448429695030a205c9cf876720ea04e4089912f000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32744 : (runProg 6 (evenMask 217) (s32744,get4 s32744 0) p32744).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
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
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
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
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z688 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z697 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1138 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1147 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1613 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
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
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2606 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3217 := (m.upC 62 0 [63, 58, 46] (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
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
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3963 := (m.poolC true [59] [1, 2] 1 0 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4111 := (m.poolC true [14, 59] [2] 0 0 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4180 := (m.poolC true [21, 59] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4241 := (m.poolC true [22, 59] [1] 0 0 (by decide))
  have Z4242 := (m.poolC true [22, 59] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4244 := (m.poolC true [22, 59] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 59] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 59] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4417 := (m.poolC true [28, 62] [1] 0 0 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [1] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4460 := (m.poolC true [31, 59] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4544 := (m.poolC true [38, 59] [2] 0 1 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4580 := (m.poolC true [41, 59] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4609 := (m.poolC true [42, 59] [1] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 59] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 59] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [1] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [22, 38, 49] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [48, 60] 0 1 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6057 := (m.poolC false [6, 27] [48] 0 0 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 27] [48] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6481 := (m.poolC false [23, 46] [48] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6505 := (m.poolC false [27, 34] [48] 0 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [48] 0 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [6, 27, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 45] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h60 h62 h64 h78 h80 h87 h88 h112 h120 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u62 (R u57 (R u53 Z3110 53) 57) 62)
  have u126 := (R u62 Z3158 62)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s32744 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3323,Z7561,(R u1 Z4 1)⟩,⟨(R u65 Z851 65),Z4510,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1598,Z5523,Z1598,Z1598⟩,⟨(R u112 Z2281 112),Z6859,(R u112 Z2281 112),(R u112 Z2281 112)⟩⟩,⟨⟨(R u68 Z171 68),Z3546,Z7819,(R u68 Z171 68)⟩,⟨(R u117 Z1056 117),(R Z4955 u15 15),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1802,Z5742,Z1802,Z1802⟩,⟨(R u112 Z2482 112),(R Z7056 u88 88),(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨(R u1 Z398 1),Z3738,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1305,Z5102,Z1305,Z1305⟩,⟨Z1974,(R (R Z6302 u80 80) u88 88),Z1974,Z1974⟩,⟨(R u53 Z2731 53),(R Z7197 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4076 u15 15),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R Z1446 u124 124),Z5315,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨Z2145,Z6570,Z2145,Z2145⟩,⟨(R u121 Z2932 121),(R Z7419 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3375,Z7627,(R u65 Z26 65)⟩,⟨Z901,Z4618,Z901,Z901⟩,⟨Z1620,(R (R Z5563 u60 60) u124 124),Z1620,Z1620⟩,⟨Z2342,Z6910,Z2342,Z2342⟩⟩,⟨⟨(R u65 Z218 65),Z3587,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1098,(R Z4982 u15 15),Z1098,Z1098⟩,⟨(R u4 Z1836 4),(R (R Z5815 u60 60) u124 124),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7082,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨Z464,Z3792,Z464,Z464⟩,⟨Z1338,Z5156,Z1338,Z1338⟩,⟨Z2009,Z6370,Z2009,Z2009⟩,⟨(R u117 Z2750 117),(R Z7233 u88 88),(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z640,(R Z4202 u87 87),Z640,Z640⟩,⟨Z1490,Z5346,Z1490,Z1490⟩,⟨Z2177,Z6694,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2953 57) 62),(R Z7438 u80 80),(R u62 (R u57 Z2953 57) 62),(R u62 (R u57 Z2953 57) 62)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3424,(R Z7664 u88 88),(R u68 (R u65 Z65 65) 68)⟩,⟨Z952,(R (R Z4904 u15 15) u87 87),Z952,Z952⟩,⟨(R u65 Z1689 65),(R (R Z5614 u60 60) u124 124),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u112 Z2385 112),(R Z6944 u80 80),(R u112 Z2385 112),(R u112 Z2385 112)⟩⟩,⟨⟨Z291,Z3644,Z291,Z291⟩,⟨Z1138,(R Z5012 u15 15),Z1138,Z1138⟩,⟨(R u53 Z1885 53),Z6046,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2611,(R Z7110 u88 88),Z2611,Z2611⟩⟩,⟨⟨Z526,Z3837,Z526,Z526⟩,⟨Z1377,(R Z5209 u87 87),Z1377,Z1377⟩,⟨(R (R Z2054 u48 48) u56 56),(R Z6458 u88 88),(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨Z2806,(R Z7308 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),Z4311,(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨(R u62 Z1518 62),(R (R Z5409 u60 60) u124 124),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2202,(R Z6767 u88 88),Z2202,Z2202⟩,⟨(R u121 Z3037 121),(R Z7474 u80 80),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3493,Z7709,(R u4 Z155 4)⟩,⟨(R u4 Z989 4),(R (R (R (R Z4934 u15 15) u60 60) u87 87) u124 124),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1746,Z5675,Z1746,Z1746⟩,⟨(R u112 Z2433 112),Z6988,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3692,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R u121 Z1265 121),(R (R (R Z5055 u15 15) u60 60) u124 124),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z1937,Z6154,Z1937,Z1937⟩,⟨Z2662,Z7152,Z2662,Z2662⟩⟩,⟨⟨(R u4 Z557 4),Z3882,(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1415,(R (R (R Z5265 u60 60) u87 87) u124 124),Z1415,Z1415⟩,⟨(R u57 Z2086 57),Z6520,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u120 (R Z2907 u88 88) 120) u128 128),Z7349,(R (R u120 (R Z2907 u88 88) 120) u128 128),(R (R u120 (R Z2907 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z754 u80 80),Z4422,(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z1558,(R (R Z5451 u60 60) u124 124),Z1558,Z1558⟩,⟨Z2232,Z6812,Z2232,Z2232⟩,⟨(R u64 Z3219 64),Z7514,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3335,(R Z7572 u88 88),(R u1 Z12 1)⟩,⟨Z873,(R (R Z4544 u60 60) u124 124),Z873,Z873⟩,⟨(R Z1605 u87 87),Z5534,(R Z1605 u87 87),(R Z1605 u87 87)⟩,⟨Z2299,(R Z6886 u80 80),Z2299,Z2299⟩⟩,⟨⟨Z175,Z3563,Z175,Z175⟩,⟨(R u117 Z1069 117),(R (R (R Z4963 u15 15) u60 60) u124 124),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1813,(R (R Z5758 u60 60) u124 124),Z1813,Z1813⟩,⟨(R u112 (R Z2502 u80 80) 112),(R Z7068 u80 80),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩⟩,⟨⟨(R u65 Z422 65),Z3756,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1313,Z5107,Z1313,Z1313⟩,⟨Z1981,(R Z6310 u80 80),Z1981,Z1981⟩,⟨(R u117 Z2737 117),Z7205,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u78 Z626 78),(R Z4104 u15 15),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨Z1455,(R (R Z5324 u60 60) u124 124),Z1455,Z1455⟩,⟨Z2154,Z6610,Z2154,Z2154⟩,⟨(R u121 Z2937 121),(R (R Z7424 u80 80) u88 88),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3384,(R Z7636 u88 88),(R u65 Z30 65)⟩,⟨Z911,Z4646,Z911,Z911⟩,⟨(R u64 Z1624 64),(R (R Z5578 u60 60) u124 124),(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨Z2347,Z6923,Z2347,Z2347⟩⟩,⟨⟨(R Z249 u14 14),Z3594,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1110,(R Z4991 u15 15),Z1110,Z1110⟩,⟨(R u68 Z1851 68),Z5831,(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2576,Z7089,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z473 78),Z3799,(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1346,(R (R Z5169 u60 60) u124 124),Z1346,Z1346⟩,⟨Z2020,(R Z6402 u88 88),Z2020,Z2020⟩,⟨(R u62 (R u53 Z2758 53) 62),Z7240,(R u62 (R u53 Z2758 53) 62),(R u62 (R u53 Z2758 53) 62)⟩⟩,⟨⟨Z651,(R (R (R Z4241 u60 60) u87 87) u124 124),Z651,Z651⟩,⟨Z1498,Z5362,Z1498,Z1498⟩,⟨Z2182,Z6731,Z2182,Z2182⟩,⟨(R u121 Z2980 121),(R Z7449 u80 80),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3441,(R Z7674 u88 88),(R u4 (R u1 Z92 1) 4)⟩,⟨Z967,(R Z4908 u15 15),Z967,Z967⟩,⟨(R u65 Z1700 65),Z5624,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2401,Z6953,Z2401,Z2401⟩⟩,⟨⟨(R Z306 u15 15),Z3651,(R Z306 u15 15),(R Z306 u15 15)⟩,⟨Z1147,(R Z5021 u15 15),Z1147,Z1147⟩,⟨(R u117 Z1907 117),Z6062,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2621,(R Z7115 u88 88),Z2621,Z2621⟩⟩,⟨⟨Z535,Z3861,Z535,Z535⟩,⟨Z1386,(R Z5222 u87 87),Z1386,Z1386⟩,⟨(R u120 Z2059 120),(R Z6474 u88 88),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u53 Z2820 53),Z7328,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z742,(R (R Z4360 u60 60) u124 124),Z742,Z742⟩,⟨Z1531,Z5420,Z1531,Z1531⟩,⟨Z2216,(R Z6782 u80 80),Z2216,Z2216⟩,⟨(R u121 Z3041 121),Z7491,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),Z3501,Z7719,(R u68 Z159 68)⟩,⟨(R u68 Z1006 68),(R Z4939 u15 15),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1761,Z5686,Z1761,Z1761⟩,⟨(R u112 Z2437 112),Z7005,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R u4 Z347 4),Z3712,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R u121 Z1274 121),Z5073,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z1947,(R Z6188 u88 88),Z1947,Z1947⟩,⟨(R Z2690 u60 60),(R Z7176 u88 88),(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R u4 Z564 4),Z3886,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1420 u60 60),(R Z5276 u87 87),(R Z1420 u60 60),(R Z1420 u60 60)⟩,⟨(R u57 Z2102 57),Z6534,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R Z7399 u80 80) u88 88),(R (R u120 (R Z2911 u88 88) 120) u128 128),(R (R u120 (R Z2911 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),Z4438,(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z1566,Z5464,Z1566,Z1566⟩,⟨Z2237,(R Z6823 u88 88),Z2237,Z2237⟩,⟨Z3256,Z7522,Z3256,Z3256⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3351,Z7582,(R u1 Z16 1)⟩,⟨Z885,Z4585,Z885,Z885⟩,⟨Z1612,Z5542,Z1612,Z1612⟩,⟨(R Z2318 u61 61),Z6893,(R Z2318 u61 61),(R Z2318 u61 61)⟩⟩,⟨⟨(R u1 Z186 1),Z3575,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1081,(R Z4969 u15 15),Z1081,Z1081⟩,⟨Z1818,Z5767,Z1818,Z1818⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),(R Z7072 u80 80),(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z430 65),Z3778,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1325,Z5126,Z1325,Z1325⟩,⟨Z1986,(R Z6334 u80 80),Z1986,Z1986⟩,⟨(R u117 Z2741 117),Z7220,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨(R u78 Z631 78),(R Z4118 u15 15),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R Z1471 u61 61),Z5330,(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2163,Z6634,Z2163,Z2163⟩,⟨(R u121 Z2941 121),(R (R Z7428 u80 80) u88 88),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3390,(R Z7643 u88 88),(R u65 Z34 65)⟩,⟨Z916,(R (R Z4698 u60 60) u124 124),Z916,Z916⟩,⟨(R (R Z1653 u80 80) u88 88),Z5590,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u62 Z2356 62),(R (R Z6934 u80 80) u88 88),(R u62 Z2356 62),(R u62 Z2356 62)⟩⟩,⟨⟨(R Z254 u14 14),Z3620,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨(R Z1124 u88 88),(R Z4996 u15 15),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R u68 Z1859 68),Z5914,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2598,Z7099,Z2598,Z2598⟩⟩,⟨⟨Z490,Z3805,Z490,Z490⟩,⟨Z1368,(R (R Z5184 u60 60) u124 124),Z1368,Z1368⟩,⟨Z2026,Z6418,Z2026,Z2026⟩,⟨(R u62 (R u53 Z2762 53) 62),Z7245,(R u62 (R u53 Z2762 53) 62),(R u62 (R u53 Z2762 53) 62)⟩⟩,⟨⟨(R u78 Z686 78),(R Z4250 u87 87),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1502,Z5374,Z1502,Z1502⟩,⟨Z2186,Z6741,Z2186,Z2186⟩,⟨Z2999,(R Z7458 u80 80),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3472,(R Z7682 u88 88),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u4 Z973 4),(R Z4913 u15 15),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1718,Z5642,Z1718,Z1718⟩,⟨Z2418,Z6967,Z2418,Z2418⟩⟩,⟨⟨(R Z328 u87 87),Z3677,(R Z328 u87 87),(R Z328 u87 87)⟩,⟨Z1203,(R Z5030 u15 15),Z1203,Z1203⟩,⟨(R u117 Z1914 117),(R Z6122 u88 88),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨Z2639,Z7122,Z2639,Z2639⟩⟩,⟨⟨Z543,Z3874,Z543,Z543⟩,⟨Z1390,(R Z5234 u87 87),Z1390,Z1390⟩,⟨(R u120 Z2066 120),(R Z6482 u88 88),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z7336 u88 88),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z746,Z4372,Z746,Z746⟩,⟨(R u78 Z1538 78),(R (R Z5428 u60 60) u124 124),(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨Z2221,(R Z6789 u80 80),Z2221,Z2221⟩,⟨(R u121 (R u117 Z3149 117) 121),(R Z7501 u88 88),(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3527,Z7744,(R u68 Z163 68)⟩,⟨Z1023,(R Z4943 u15 15),Z1023,Z1023⟩,⟨Z1766,(R (R Z5706 u60 60) u124 124),Z1766,Z1766⟩,⟨Z2442,(R Z7038 u80 80),Z2442,Z2442⟩⟩,⟨⟨(R u68 Z361 68),Z3726,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨Z1282,Z5078,Z1282,Z1282⟩,⟨Z1957,Z6218,Z1957,Z1957⟩,⟨(R u120 Z2699 120),Z7184,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z3963 u60 60) u124 124),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1425,(R Z5291 u87 87),Z1425,Z1425⟩,⟨(R u121 Z2119 121),Z6542,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2921 57),(R Z7404 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),Z4466,(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨Z1582,(R (R Z5478 u60 60) u124 124),Z1582,Z1582⟩,⟨Z2241,Z6831,Z2241,Z2241⟩,⟨(R Z3260 u128 128),Z7528,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3357,Z7589,(R u65 Z22 65)⟩,⟨Z894,Z4604,Z894,Z894⟩,⟨(R u64 Z1616 64),Z5551,(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨Z2322,(R Z6902 u80 80),Z2322,Z2322⟩⟩,⟨⟨(R u65 Z208 65),Z3582,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1089,(R (R (R Z4976 u15 15) u60 60) u124 124),Z1089,Z1089⟩,⟨(R u4 Z1828 4),(R (R Z5787 u60 60) u124 124),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z7077 u80 80),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨Z450,Z3784,Z450,Z450⟩,⟨Z1334,Z5140,Z1334,Z1334⟩,⟨Z2003,(R Z6354 u88 88),Z2003,Z2003⟩,⟨(R u117 Z2745 117),(R Z7229 u88 88),(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R u78 Z635 78),Z4185,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1475,Z5339,Z1475,Z1475⟩,⟨Z2171,Z6674,Z2171,Z2171⟩,⟨(R u121 Z2945 121),(R Z7434 u80 80),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3417,(R Z7656 u88 88),(R u4 (R u1 Z39 1) 4)⟩,⟨Z940,(R (R Z4725 u60 60) u124 124),Z940,Z940⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5600,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u112 (R u78 Z2378 78) 112),(R Z6939 u80 80),(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩⟩,⟨⟨(R u78 Z268 78),Z3637,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R Z1128 u88 88),(R Z5003 u15 15),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R u68 Z1864 68),Z5989,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2606,Z7105,Z2606,Z2606⟩⟩,⟨⟨Z517,Z3823,Z517,Z517⟩,⟨Z1373,(R Z5195 u87 87),Z1373,Z1373⟩,⟨Z2030,(R Z6449 u88 88),Z2030,Z2030⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7279,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨(R u78 Z696 78),Z4275,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨(R u62 Z1509 62),(R (R Z5387 u60 60) u124 124),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2194,(R Z6752 u88 88),Z2194,Z2194⟩,⟨(R u57 Z3013 57),(R Z7464 u80 80),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3483,Z7701,(R u4 Z151 4)⟩,⟨(R u4 Z982 4),(R (R Z4921 u15 15) u87 87),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1734,(R (R Z5660 u60 60) u124 124),Z1734,Z1734⟩,⟨(R u112 Z2429 112),(R Z6978 u88 88),(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨(R Z333 u87 87),Z3686,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨Z1235,(R (R (R Z5044 u15 15) u60 60) u124 124),Z1235,Z1235⟩,⟨Z1929,Z6138,Z1929,Z1929⟩,⟨Z2648,Z7131,Z2648,Z2648⟩⟩,⟨⟨(R u4 Z548 4),Z3878,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1394,(R Z5257 u87 87),Z1394,Z1394⟩,⟨(R u120 Z2072 120),Z6505,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u117 Z2846 117),(R Z7340 u88 88),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z750,(R (R Z4412 u60 60) u124 124),Z750,Z750⟩,⟨Z1553,(R (R Z5440 u60 60) u124 124),Z1553,Z1553⟩,⟨Z2225,Z6798,Z2225,Z2225⟩,⟨(R u62 (R Z3183 u61 61) 62),(R Z7506 u88 88),(R u62 (R Z3183 u61 61) 62),(R u62 (R Z3183 u61 61) 62)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3538,Z7791,(R u68 Z167 68)⟩,⟨(R u53 Z1038 53),(R Z4951 u15 15),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1789,Z5717,Z1789,Z1789⟩,⟨Z2446,Z7042,Z2446,Z2446⟩⟩,⟨⟨Z387,Z3732,Z387,Z387⟩,⟨Z1299,Z5088,Z1299,Z1299⟩,⟨Z1968,Z6254,Z1968,Z1968⟩,⟨(R u53 Z2722 53),(R Z7191 u80 80),(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R Z595 u80 80),(R Z4064 u15 15),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨(R Z1442 u124 124),(R Z5306 u87 87),(R Z1442 u124 124),(R Z1442 u124 124)⟩,⟨(R u121 Z2126 121),Z6557,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2928 57),(R Z7409 u80 80),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z840 65),Z4484,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1589,(R (R Z5507 u60 60) u124 124),Z1589,Z1589⟩,⟨(R u112 Z2269 112),Z6836,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u64 (R (R (R Z3289 u48 48) u56 56) u60 60) 64),Z7542,(R u64 (R (R (R Z3289 u48 48) u56 56) u60 60) 64),(R u64 (R (R (R Z3289 u48 48) u56 56) u60 60) 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3325,(R Z7568 u88 88),(R u1 Z5 1)⟩,⟨Z859,Z4520,Z859,Z859⟩,⟨(R Z1600 u87 87),(R (R Z5529 u60 60) u124 124),(R Z1600 u87 87),(R Z1600 u87 87)⟩,⟨(R Z2292 u124 124),Z6865,(R Z2292 u124 124),(R Z2292 u124 124)⟩⟩,⟨⟨(R u68 Z172 68),Z3547,Z7849,(R u68 Z172 68)⟩,⟨(R u117 Z1058 117),(R Z4956 u15 15),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1803,(R (R Z5744 u60 60) u124 124),Z1803,Z1803⟩,⟨(R u112 Z2485 112),Z7057,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R u65 Z415 65),Z3739,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1308,Z5104,Z1308,Z1308⟩,⟨Z1975,(R (R Z6304 u80 80) u88 88),Z1975,Z1975⟩,⟨(R u53 Z2732 53),(R Z7198 u80 80),(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4080 u15 15),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨Z1447,Z5316,Z1447,Z1447⟩,⟨Z2147,Z6589,Z2147,Z2147⟩,⟨(R u121 Z2933 121),(R Z7420 u80 80),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3376,(R Z7633 u88 88),(R u65 Z27 65)⟩,⟨Z903,Z4632,Z903,Z903⟩,⟨(R u64 Z1621 64),Z5565,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2344,Z6913,Z2344,Z2344⟩⟩,⟨⟨(R u65 Z219 65),Z3589,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1100,(R Z4986 u15 15),Z1100,Z1100⟩,⟨(R u4 Z1837 4),(R (R Z5825 u60 60) u124 124),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z7083 u88 88),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R Z466 u14 14),Z3793,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1339,Z5157,Z1339,Z1339⟩,⟨Z2010,Z6374,Z2010,Z2010⟩,⟨(R u117 Z2751 117),(R Z7234 u88 88),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z641,(R Z4208 u87 87),Z641,Z641⟩,⟨Z1495,(R (R Z5349 u60 60) u124 124),Z1495,Z1495⟩,⟨Z2178,Z6713,Z2178,Z2178⟩,⟨(R u57 Z2954 57),(R Z7439 u80 80),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3425,(R Z7667 u88 88),(R u4 (R u1 Z89 1) 4)⟩,⟨Z958,(R Z4905 u15 15),Z958,Z958⟩,⟨(R u65 Z1692 65),Z5616,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u112 (R u78 Z2387 78) 112),(R Z6947 u88 88),(R u112 (R u78 Z2387 78) 112),(R u112 (R u78 Z2387 78) 112)⟩⟩,⟨⟨(R Z302 u15 15),Z3645,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨Z1139,(R Z5013 u15 15),Z1139,Z1139⟩,⟨(R u117 Z1900 117),(R Z6054 u88 88),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2613,(R Z7111 u88 88),Z2613,Z2613⟩⟩,⟨⟨Z529,Z3839,Z529,Z529⟩,⟨Z1379,(R Z5214 u87 87),Z1379,Z1379⟩,⟨(R (R Z2055 u48 48) u56 56),(R Z6462 u88 88),(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u53 Z2817 53),Z7313,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),Z4318,(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1527,(R (R Z5416 u60 60) u124 124),Z1527,Z1527⟩,⟨Z2206,Z6773,Z2206,Z2206⟩,⟨(R u121 Z3038 121),(R Z7475 u80 80),(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3495,Z7712,(R u4 Z156 4)⟩,⟨(R u4 Z990 4),(R (R Z4936 u15 15) u87 87),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1752,(R (R Z5677 u60 60) u124 124),Z1752,Z1752⟩,⟨(R u112 Z2434 112),Z6989,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3696,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨(R u121 Z1268 121),(R Z5060 u87 87),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z1939,Z6158,Z1939,Z1939⟩,⟨Z2665,Z7154,Z2665,Z2665⟩⟩,⟨⟨(R u4 Z560 4),Z3883,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R Z1417 u60 60),(R Z5267 u87 87),(R Z1417 u60 60),(R Z1417 u60 60)⟩,⟨(R u57 Z2089 57),Z6522,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 (R Z2908 u88 88) 120),Z7350,(R u120 (R Z2908 u88 88) 120),(R u120 (R Z2908 u88 88) 120)⟩⟩,⟨⟨(R Z755 u80 80),Z4424,(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z1560,Z5454,Z1560,Z1560⟩,⟨Z2233,(R Z6818 u88 88),Z2233,Z2233⟩,⟨(R u64 Z3220 64),Z7515,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3337,(R Z7574 u88 88),(R u1 Z13 1)⟩,⟨Z875,Z4550,Z875,Z875⟩,⟨Z1606,Z5536,Z1606,Z1606⟩,⟨Z2302,Z6887,Z2302,Z2302⟩⟩,⟨⟨(R u1 Z176 1),Z3566,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨(R Z1070 u87 87),(R Z4965 u15 15),(R Z1070 u87 87),(R Z1070 u87 87)⟩,⟨Z1814,Z5760,Z1814,Z1814⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z7069 u80 80),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z424 65),Z3757,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,(R (R Z5112 u60 60) u124 124),Z1316,Z1316⟩,⟨Z1982,(R Z6318 u80 80),Z1982,Z1982⟩,⟨(R u117 Z2738 117),Z7206,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u78 Z627 78),(R (R (R Z4110 u15 15) u60 60) u124 124),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨Z1464,Z5327,Z1464,Z1464⟩,⟨Z2157,Z6614,Z2157,Z2157⟩,⟨(R u121 Z2938 121),(R (R Z7425 u80 80) u88 88),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3385,(R Z7637 u88 88),(R u65 Z31 65)⟩,⟨Z913,(R (R Z4682 u60 60) u124 124),Z913,Z913⟩,⟨(R u64 Z1625 64),(R (R Z5585 u60 60) u124 124),(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨Z2348,Z6928,Z2348,Z2348⟩⟩,⟨⟨(R Z250 u14 14),Z3595,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1119,(R Z4992 u15 15),Z1119,Z1119⟩,⟨(R u68 Z1853 68),(R (R Z5836 u60 60) u124 124),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2581,Z7091,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z478 78),Z3800,(R u78 Z478 78),(R u78 Z478 78)⟩,⟨Z1349,Z5171,Z1349,Z1349⟩,⟨Z2021,Z6406,Z2021,Z2021⟩,⟨(R u53 Z2759 53),Z7241,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z683 78),(R (R (R Z4242 u60 60) u87 87) u124 124),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1499,Z5367,Z1499,Z1499⟩,⟨Z2183,(R Z6733 u80 80),Z2183,Z2183⟩,⟨(R u121 Z2981 121),(R Z7454 u80 80),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3469,(R Z7675 u88 88),(R u68 (R u65 Z115 65) 68)⟩,⟨(R Z968 u87 87),(R Z4909 u15 15),(R Z968 u87 87),(R Z968 u87 87)⟩,⟨(R u65 Z1703 65),(R (R Z5629 u60 60) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2412,Z6955,Z2412,Z2412⟩⟩,⟨⟨Z309,Z3671,Z309,Z309⟩,⟨Z1151,(R Z5023 u15 15),Z1151,Z1151⟩,⟨(R u117 Z1909 117),Z6070,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2623,(R Z7116 u88 88),Z2623,Z2623⟩⟩,⟨⟨Z538,Z3866,Z538,Z538⟩,⟨Z1387,(R Z5224 u87 87),Z1387,Z1387⟩,⟨(R u112 Z2061 112),(R Z6478 u88 88),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u53 Z2821 53),(R Z7332 u88 88),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z743,Z4366,Z743,Z743⟩,⟨(R u78 Z1532 78),Z5421,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2217,(R Z6785 u80 80),Z2217,Z2217⟩,⟨(R Z3050 u124 124),Z7494,(R Z3050 u124 124),(R Z3050 u124 124)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3503,Z7720,(R u68 Z160 68)⟩,⟨(R u68 Z1010 68),(R Z4940 u15 15),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1762,(R (R Z5695 u60 60) u124 124),Z1762,Z1762⟩,⟨Z2438,Z7018,Z2438,Z2438⟩⟩,⟨⟨(R u4 Z351 4),Z3713,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R u121 Z1276 121),Z5074,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z1948,Z6193,Z1948,Z1948⟩,⟨(R (R Z2691 u56 56) u60 60),Z7180,(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨(R u4 Z566 4),Z3890,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1421,(R Z5277 u87 87),Z1421,Z1421⟩,⟨(R u121 Z2112 121),Z6537,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2916 57),(R Z7400 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R (R (R Z781 u14 14) u15 15) u48 48),Z4440,(R (R (R Z781 u14 14) u15 15) u48 48),(R (R (R Z781 u14 14) u15 15) u48 48)⟩,⟨Z1568,Z5465,Z1568,Z1568⟩,⟨Z2238,(R Z6825 u88 88),Z2238,Z2238⟩,⟨Z3257,Z7523,Z3257,Z3257⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3352,Z7584,(R u1 Z18 1)⟩,⟨Z887,Z4586,Z887,Z887⟩,⟨(R u64 Z1613 64),Z5543,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨(R Z2319 u61 61),Z6894,(R Z2319 u61 61),(R Z2319 u61 61)⟩⟩,⟨⟨(R u65 Z202 65),Z3577,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1082,(R Z4970 u15 15),Z1082,Z1082⟩,⟨(R u4 Z1822 4),(R (R Z5776 u60 60) u124 124),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2507,(R Z7074 u80 80),Z2507,Z2507⟩⟩,⟨⟨(R u65 Z431 65),Z3780,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1328,Z5130,Z1328,Z1328⟩,⟨Z1995,(R Z6336 u80 80),Z1995,Z1995⟩,⟨(R u117 Z2742 117),Z7223,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨(R u78 Z632 78),(R Z4120 u15 15),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1472 u61 61),Z5331,(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2164,Z6638,Z2164,Z2164⟩,⟨(R u121 Z2942 121),(R (R Z7429 u80 80) u88 88),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3412,(R Z7648 u88 88),(R u4 (R u1 Z36 1) 4)⟩,⟨Z917,(R (R Z4700 u60 60) u124 124),Z917,Z917⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R Z5595 u60 60) u124 124),(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u62 Z2365 62),(R Z6935 u80 80),(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u78 Z256 78),Z3621,(R u78 Z256 78),(R u78 Z256 78)⟩,⟨(R Z1125 u88 88),(R Z4997 u15 15),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨(R u68 Z1860 68),Z5938,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2600,Z7100,Z2600,Z2600⟩⟩,⟨⟨Z493,Z3806,Z493,Z493⟩,⟨Z1369,Z5186,Z1369,Z1369⟩,⟨Z2027,Z6422,Z2027,Z2027⟩,⟨(R u53 Z2763 53),Z7260,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u78 Z687 78),(R Z4252 u87 87),(R u78 Z687 78),(R u78 Z687 78)⟩,⟨(R u62 Z1504 62),Z5376,(R u62 Z1504 62),(R u62 Z1504 62)⟩,⟨Z2187,Z6745,Z2187,Z2187⟩,⟨(R u57 Z3010 57),(R Z7461 u80 80),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3473,(R Z7683 u88 88),(R u4 Z148 4)⟩,⟨(R u4 Z976 4),(R Z4916 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1723,(R (R Z5644 u60 60) u124 124),Z1723,Z1723⟩,⟨(R (R Z2423 u15 15) u48 48),(R Z6971 u88 88),(R (R Z2423 u15 15) u48 48),(R (R Z2423 u15 15) u48 48)⟩⟩,⟨⟨Z329,Z3682,Z329,Z329⟩,⟨(R Z1205 u56 56),(R Z5031 u15 15),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u117 Z1917 117),Z6126,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨Z2645,Z7124,Z2645,Z2645⟩⟩,⟨⟨Z544,Z3875,Z544,Z544⟩,⟨Z1391,(R (R (R Z5244 u60 60) u87 87) u124 124),Z1391,Z1391⟩,⟨(R u112 Z2067 112),Z6493,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z7337 u88 88),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z747,Z4376,Z747,Z747⟩,⟨(R u78 Z1540 78),Z5430,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨Z2222,(R Z6790 u80 80),Z2222,Z2222⟩,⟨(R u64 (R u62 Z3170 62) 64),(R Z7502 u88 88),(R u64 (R u62 Z3170 62) 64),(R u64 (R u62 Z3170 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3530,Z7745,(R u68 Z164 68)⟩,⟨(R u53 Z1027 53),(R Z4944 u15 15),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1782,Z5709,Z1782,Z1782⟩,⟨Z2443,Z7039,Z2443,Z2443⟩⟩,⟨⟨(R u68 Z367 68),Z3727,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨Z1288,Z5079,Z1288,Z1288⟩,⟨Z1961,(R Z6234 u80 80),Z1961,Z1961⟩,⟨(R u120 Z2704 120),(R Z7188 u80 80),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u68 Z586 68),(R Z4052 u15 15),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1426,(R (R (R Z5300 u60 60) u87 87) u124 124),Z1426,Z1426⟩,⟨(R u121 Z2121 121),Z6545,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2922 57),(R Z7405 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u1 Z814 1),Z4468,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1583,(R (R Z5485 u60 60) u124 124),Z1583,Z1583⟩,⟨Z2242,Z6832,Z2242,Z2242⟩,⟨(R Z3261 u128 128),Z7534,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3359,Z7593,(R u65 Z23 65)⟩,⟨Z895,(R (R Z4609 u60 60) u124 124),Z895,Z895⟩,⟨Z1617,(R (R Z5556 u60 60) u124 124),Z1617,Z1617⟩,⟨Z2323,Z6904,Z2323,Z2323⟩⟩,⟨⟨(R u65 Z212 65),Z3583,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1090,(R Z4978 u15 15),Z1090,Z1090⟩,⟨(R u4 Z1831 4),(R (R Z5793 u60 60) u124 124),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z7078 u80 80),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z456,Z3786,Z456,Z456⟩,⟨Z1335,(R (R Z5145 u60 60) u124 124),Z1335,Z1335⟩,⟨Z2004,Z6358,Z2004,Z2004⟩,⟨(R u117 Z2747 117),(R Z7230 u88 88),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z637,Z4186,Z637,Z637⟩,⟨Z1476,Z5340,Z1476,Z1476⟩,⟨Z2173,Z6689,Z2173,Z2173⟩,⟨Z2946,(R Z7435 u80 80),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3418,(R Z7657 u88 88),(R u68 (R u65 Z62 65) 68)⟩,⟨Z941,(R (R Z4726 u60 60) u124 124),Z941,Z941⟩,⟨Z1659,(R (R Z5605 u60 60) u124 124),Z1659,Z1659⟩,⟨Z2379,(R Z6940 u80 80),Z2379,Z2379⟩⟩,⟨⟨(R u78 Z269 78),Z3639,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨Z1134,(R Z5004 u15 15),Z1134,Z1134⟩,⟨Z1871,Z5998,Z1871,Z1871⟩,⟨Z2607,(R Z7107 u88 88),Z2607,Z2607⟩⟩,⟨⟨(R Z518 u15 15),Z3830,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨Z1374,(R (R (R Z5205 u60 60) u87 87) u124 124),Z1374,Z1374⟩,⟨Z2031,(R Z6450 u88 88),Z2031,Z2031⟩,⟨(R u117 Z2785 117),Z7287,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u78 Z697 78),(R (R Z4302 u60 60) u124 124),(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1511,(R (R Z5394 u60 60) u124 124),Z1511,Z1511⟩,⟨Z2195,Z6753,Z2195,Z2195⟩,⟨(R u57 Z3014 57),(R Z7468 u80 80),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3488,Z7705,(R u4 Z152 4)⟩,⟨(R u4 Z984 4),(R (R Z4924 u15 15) u87 87),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1735,Z5662,Z1735,Z1735⟩,⟨(R u112 Z2430 112),(R Z6979 u88 88),(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z334,Z3689,Z334,Z334⟩,⟨(R u57 Z1239 57),(R Z5046 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z1931,Z6142,Z1931,Z1931⟩,⟨Z2649,Z7133,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z551 4),Z3879,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1395,(R Z5259 u87 87),Z1395,Z1395⟩,⟨(R u120 (R u112 Z2073 112) 120),Z6506,(R u120 (R u112 Z2073 112) 120),(R u120 (R u112 Z2073 112) 120)⟩,⟨(R u120 Z2891 120),Z7344,(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z751,Z4417,Z751,Z751⟩,⟨Z1554,Z5442,Z1554,Z1554⟩,⟨Z2226,Z6799,Z2226,Z2226⟩,⟨Z3211,(R Z7508 u88 88),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3539,Z7799,(R u68 Z168 68)⟩,⟨(R u53 Z1039 53),(R Z4952 u15 15),(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨Z1790,(R (R Z5722 u60 60) u124 124),Z1790,Z1790⟩,⟨Z2447,Z7047,Z2447,Z2447⟩⟩,⟨⟨(R u1 Z389 1),Z3733,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1300,Z5089,Z1300,Z1300⟩,⟨Z1971,Z6262,Z1971,Z1971⟩,⟨(R u53 Z2724 53),(R Z7193 u80 80),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨Z599,(R Z4066 u15 15),Z599,Z599⟩,⟨(R Z1443 u124 124),(R (R (R Z5311 u60 60) u87 87) u124 124),(R Z1443 u124 124),(R Z1443 u124 124)⟩,⟨(R u121 Z2128 121),Z6558,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R u57 Z2929 57) u61 61),(R (R Z7411 u80 80) u88 88),(R (R u57 Z2929 57) u61 61),(R (R u57 Z2929 57) u61 61)⟩⟩,⟨⟨(R u65 Z843 65),Z4496,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1591,(R (R Z5518 u60 60) u124 124),Z1591,Z1591⟩,⟨(R u112 Z2273 112),Z6845,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3317,Z7546,Z3317,Z3317⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3331,(R Z7570 u88 88),(R u1 Z8 1)⟩,⟨Z864,Z4524,Z864,Z864⟩,⟨(R Z1601 u87 87),Z5532,(R Z1601 u87 87),(R Z1601 u87 87)⟩,⟨Z2295,Z6878,Z2295,Z2295⟩⟩,⟨⟨(R u68 Z173 68),Z3548,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨(R u117 Z1059 117),(R Z4957 u15 15),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1805,(R (R Z5751 u60 60) u124 124),Z1805,Z1805⟩,⟨(R u112 Z2491 112),Z7061,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨(R u65 Z418 65),Z3741,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1310,Z5105,Z1310,Z1310⟩,⟨Z1976,(R Z6306 u80 80),Z1976,Z1976⟩,⟨(R u53 Z2735 53),(R Z7199 u80 80),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R (R Z622 u14 14) u15 15),(R Z4088 u15 15),(R (R Z622 u14 14) u15 15),(R (R Z622 u14 14) u15 15)⟩,⟨Z1448,Z5318,Z1448,Z1448⟩,⟨Z2149,Z6602,Z2149,Z2149⟩,⟨(R u121 Z2934 121),(R Z7421 u80 80),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3380,(R Z7634 u88 88),(R u65 Z28 65)⟩,⟨Z905,(R (R Z4638 u60 60) u124 124),Z905,Z905⟩,⟨(R u64 Z1622 64),(R (R Z5574 u60 60) u124 124),(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨Z2345,Z6919,Z2345,Z2345⟩⟩,⟨⟨Z225,Z3591,Z225,Z225⟩,⟨Z1101,(R (R (R Z4988 u15 15) u60 60) u124 124),Z1101,Z1101⟩,⟨(R u4 Z1838 4),Z5827,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2560,Z7087,Z2560,Z2560⟩⟩,⟨⟨(R u78 Z467 78),Z3794,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨Z1340,(R (R Z5162 u60 60) u124 124),Z1340,Z1340⟩,⟨Z2012,Z6386,Z2012,Z2012⟩,⟨(R u117 Z2752 117),(R Z7235 u88 88),(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z644,(R Z4212 u87 87),Z644,Z644⟩,⟨Z1496,Z5351,Z1496,Z1496⟩,⟨Z2179,(R Z6716 u80 80),Z2179,Z2179⟩,⟨(R u57 Z2955 57),(R Z7440 u80 80),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3427,(R Z7669 u88 88),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z964 u87 87),(R Z4906 u15 15),(R Z964 u87 87),(R Z964 u87 87)⟩,⟨(R u65 Z1694 65),Z5617,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u112 (R u78 Z2389 78) 112),Z6948,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩⟩,⟨⟨(R Z303 u15 15),Z3647,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨Z1140,(R (R (R Z5018 u15 15) u60 60) u124 124),Z1140,Z1140⟩,⟨(R u117 Z1903 117),Z6057,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2618,(R Z7112 u88 88),Z2618,Z2618⟩⟩,⟨⟨Z531,Z3840,Z531,Z531⟩,⟨Z1381,(R (R (R Z5219 u60 60) u87 87) u124 124),Z1381,Z1381⟩,⟨(R (R Z2056 u48 48) u56 56),(R Z6466 u88 88),(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u53 Z2818 53),(R Z7320 u88 88),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),Z4340,(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1528,Z5418,Z1528,Z1528⟩,⟨Z2207,(R Z6779 u80 80),Z2207,Z2207⟩,⟨(R u121 Z3039 121),(R Z7483 u80 80),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3498,Z7714,(R u4 Z157 4)⟩,⟨(R u68 Z999 68),(R Z4937 u15 15),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1755,Z5681,Z1755,Z1755⟩,⟨(R u112 Z2435 112),Z6997,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨(R u4 Z345 4),Z3707,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R u121 Z1270 121),(R (R (R Z5070 u60 60) u87 87) u124 124),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z1942,(R Z6174 u80 80),Z1942,Z1942⟩,⟨Z2666,Z7159,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z561 4),Z3884,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R Z1418 u60 60),(R Z5269 u87 87),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨(R u57 Z2095 57),Z6526,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z7379,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨(R Z756 u80 80),Z4428,(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z1562,Z5456,Z1562,Z1562⟩,⟨Z2235,(R Z6821 u88 88),Z2235,Z2235⟩,⟨(R u64 Z3221 64),Z7516,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3339,(R Z7575 u88 88),(R u1 Z14 1)⟩,⟨Z879,(R (R Z4578 u60 60) u124 124),Z879,Z879⟩,⟨Z1609,(R (R Z5539 u60 60) u124 124),Z1609,Z1609⟩,⟨Z2308,(R Z6889 u88 88),Z2308,Z2308⟩⟩,⟨⟨(R u1 Z180 1),Z3568,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1076,(R Z4966 u15 15),Z1076,Z1076⟩,⟨Z1815,Z5763,Z1815,Z1815⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R Z7070 u80 80) u88 88),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z427 65),Z3763,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1317,Z5114,Z1317,Z1317⟩,⟨Z1984,(R Z6322 u80 80),Z1984,Z1984⟩,⟨(R u117 Z2739 117),Z7209,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨(R u78 Z628 78),(R (R (R Z4111 u15 15) u60 60) u124 124),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨(R Z1469 u61 61),Z5328,(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2159,Z6618,Z2159,Z2159⟩,⟨(R u121 Z2939 121),(R (R Z7426 u80 80) u88 88),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3386,(R Z7639 u88 88),(R u65 Z32 65)⟩,⟨Z914,Z4690,Z914,Z914⟩,⟨(R u64 Z1626 64),Z5587,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨Z2353,(R Z6932 u80 80),Z2353,Z2353⟩⟩,⟨⟨Z251,Z3596,Z251,Z251⟩,⟨Z1121,(R Z4993 u15 15),Z1121,Z1121⟩,⟨(R u68 Z1854 68),(R (R Z5861 u60 60) u124 124),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2582,Z7092,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z479 78),Z3801,(R u78 Z479 78),(R u78 Z479 78)⟩,⟨Z1363,(R (R Z5180 u60 60) u124 124),Z1363,Z1363⟩,⟨Z2024,Z6409,Z2024,Z2024⟩,⟨(R u53 Z2760 53),Z7242,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z684 78),(R (R (R Z4243 u60 60) u87 87) u124 124),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1500,(R (R Z5370 u60 60) u124 124),Z1500,Z1500⟩,⟨Z2184,Z6734,Z2184,Z2184⟩,⟨(R u121 Z2982 121),(R Z7456 u80 80),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3470,(R Z7678 u88 88),(R u68 (R u65 Z116 65) 68)⟩,⟨(R Z969 u87 87),(R Z4911 u15 15),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1706,Z5631,Z1706,Z1706⟩,⟨Z2413,Z6964,Z2413,Z2413⟩⟩,⟨⟨Z316,Z3674,Z316,Z316⟩,⟨Z1155,(R (R (R Z5026 u15 15) u60 60) u124 124),Z1155,Z1155⟩,⟨(R u117 Z1911 117),(R Z6110 u80 80),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨Z2634,Z7120,Z2634,Z2634⟩⟩,⟨⟨Z540,Z3868,Z540,Z540⟩,⟨Z1388,(R Z5225 u87 87),Z1388,Z1388⟩,⟨(R u120 (R u112 Z2064 112) 120),(R Z6480 u88 88),(R u120 (R u112 Z2064 112) 120),(R u120 (R u112 Z2064 112) 120)⟩,⟨(R u53 Z2822 53),(R Z7334 u88 88),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z744,Z4368,Z744,Z744⟩,⟨(R u78 Z1534 78),Z5422,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2219,(R Z6786 u80 80),Z2219,Z2219⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7495,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3505,Z7727,(R u68 Z161 68)⟩,⟨(R u68 Z1012 68),(R Z4941 u15 15),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1764,Z5697,Z1764,Z1764⟩,⟨Z2439,Z7023,Z2439,Z2439⟩⟩,⟨⟨(R u4 Z352 4),Z3719,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u121 Z1279 121),Z5075,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z1949,Z6194,Z1949,Z1949⟩,⟨(R u120 Z2693 120),Z7181,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z574 68),Z3891,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1422,(R (R (R Z5282 u60 60) u87 87) u124 124),Z1422,Z1422⟩,⟨(R u121 Z2115 121),Z6538,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2918 57),(R Z7401 u80 80),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R (R (R Z782 u14 14) u15 15) u48 48),(R (R Z4458 u60 60) u124 124),(R (R (R Z782 u14 14) u15 15) u48 48),(R (R (R Z782 u14 14) u15 15) u48 48)⟩,⟨Z1571,(R (R Z5470 u60 60) u124 124),Z1571,Z1571⟩,⟨Z2239,(R Z6826 u88 88),Z2239,Z2239⟩,⟨(R Z3258 u128 128),Z7525,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3353,Z7585,(R u65 Z20 65)⟩,⟨Z888,Z4587,Z888,Z888⟩,⟨Z1614,(R (R Z5548 u60 60) u124 124),Z1614,Z1614⟩,⟨(R Z2320 u61 61),Z6895,(R Z2320 u61 61),(R Z2320 u61 61)⟩⟩,⟨⟨(R u65 Z206 65),Z3579,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1087,(R Z4971 u15 15),Z1087,Z1087⟩,⟨(R u4 Z1825 4),(R (R Z5780 u60 60) u124 124),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z7075 u80 80),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨Z436,Z3782,Z436,Z436⟩,⟨Z1329,(R (R Z5135 u60 60) u124 124),Z1329,Z1329⟩,⟨Z1998,(R Z6338 u80 80),Z1998,Z1998⟩,⟨(R u117 Z2743 117),(R Z7227 u88 88),(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4178 u60 60) u124 124),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨(R Z1473 u61 61),Z5332,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨Z2166,Z6642,Z2166,Z2166⟩,⟨(R u121 Z2943 121),(R (R Z7430 u80 80) u88 88),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3413,(R Z7649 u88 88),(R u4 (R u1 Z37 1) 4)⟩,⟨Z935,Z4706,Z935,Z935⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5597,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u112 Z2375 112),(R Z6936 u80 80),(R u112 Z2375 112),(R u112 Z2375 112)⟩⟩,⟨⟨(R u78 Z262 78),Z3632,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R Z1126 u88 88),(R (R (R Z4999 u15 15) u60 60) u124 124),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R u68 Z1862 68),(R Z5970 u80 80),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2601,Z7101,Z2601,Z2601⟩⟩,⟨⟨(R Z514 u15 15),Z3808,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1370,(R (R Z5191 u60 60) u124 124),Z1370,Z1370⟩,⟨Z2028,Z6434,Z2028,Z2028⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7261,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u78 Z688 78),Z4264,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1505,(R (R Z5379 u60 60) u124 124),Z1505,Z1505⟩,⟨Z2188,(R Z6749 u80 80),Z2188,Z2188⟩,⟨(R u57 Z3011 57),(R Z7462 u80 80),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3475,Z7692,(R u4 Z149 4)⟩,⟨(R u4 Z978 4),(R (R (R Z4918 u15 15) u60 60) u124 124),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1724,Z5646,Z1724,Z1724⟩,⟨(R (R Z2426 u15 15) u48 48),(R Z6975 u88 88),(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩⟩,⟨⟨(R Z330 u87 87),Z3683,(R Z330 u87 87),(R Z330 u87 87)⟩,⟨(R Z1207 u56 56),(R (R (R Z5033 u15 15) u60 60) u124 124),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨Z1919,Z6129,Z1919,Z1919⟩,⟨Z2646,Z7126,Z2646,Z2646⟩⟩,⟨⟨Z545,Z3876,Z545,Z545⟩,⟨Z1392,(R Z5246 u87 87),Z1392,Z1392⟩,⟨(R u120 (R u112 Z2070 112) 120),Z6494,(R u120 (R u112 Z2070 112) 120),(R u120 (R u112 Z2070 112) 120)⟩,⟨(R u117 Z2843 117),(R Z7338 u88 88),(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z748,Z4380,Z748,Z748⟩,⟨(R u78 Z1543 78),Z5431,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2223,(R Z6791 u80 80),Z2223,Z2223⟩,⟨(R u64 (R u62 Z3172 62) 64),(R Z7504 u88 88),(R u64 (R u62 Z3172 62) 64),(R u64 (R u62 Z3172 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3531,Z7766,(R u68 Z165 68)⟩,⟨(R u53 Z1032 53),(R Z4947 u15 15),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1787,(R (R Z5714 u60 60) u124 124),Z1787,Z1787⟩,⟨Z2444,Z7040,Z2444,Z2444⟩⟩,⟨⟨(R u68 Z373 68),Z3729,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1289,(R (R Z5085 u60 60) u124 124),Z1289,Z1289⟩,⟨Z1962,(R Z6246 u88 88),Z1962,Z1962⟩,⟨(R u120 Z2705 120),(R Z7189 u80 80),(R u120 Z2705 120),(R u120 Z2705 120)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4056 u15 15) u87 87),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1431,(R Z5302 u87 87),Z1431,Z1431⟩,⟨(R u121 Z2123 121),Z6549,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2926 57),(R Z7407 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z817 1),Z4472,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1585,(R (R Z5496 u60 60) u124 124),Z1585,Z1585⟩,⟨(R Z2264 u48 48),Z6833,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3263,Z7535,Z3263,Z3263⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3372,Z7601,(R u65 Z24 65)⟩,⟨Z897,(R (R Z4610 u60 60) u124 124),Z897,Z897⟩,⟨Z1618,Z5558,Z1618,Z1618⟩,⟨Z2334,Z6906,Z2334,Z2334⟩⟩,⟨⟨(R u65 Z213 65),Z3585,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1091,(R Z4979 u15 15),Z1091,Z1091⟩,⟨(R u4 Z1833 4),(R (R Z5804 u60 60) u124 124),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z7079 u80 80),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R Z461 u14 14),Z3787,(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1336,Z5147,Z1336,Z1336⟩,⟨Z2005,Z6361,Z2005,Z2005⟩,⟨(R u117 Z2748 117),(R Z7231 u88 88),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z638,Z4187,Z638,Z638⟩,⟨Z1484,Z5341,Z1484,Z1484⟩,⟨Z2174,Z6690,Z2174,Z2174⟩,⟨(R u62 (R u57 Z2951 57) 62),(R Z7436 u80 80),(R u62 (R u57 Z2951 57) 62),(R u62 (R u57 Z2951 57) 62)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3420,(R Z7661 u88 88),(R u68 (R u65 Z63 65) 68)⟩,⟨Z942,(R (R Z4727 u60 60) u124 124),Z942,Z942⟩,⟨(R u1 Z1663 1),Z5608,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u78 Z2381 78),(R Z6942 u80 80),(R u78 Z2381 78),(R u78 Z2381 78)⟩⟩,⟨⟨(R u78 Z274 78),Z3641,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1135,(R (R (R Z5009 u15 15) u60 60) u124 124),Z1135,Z1135⟩,⟨(R u53 Z1874 53),Z6014,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2608,(R Z7108 u88 88),Z2608,Z2608⟩⟩,⟨⟨(R Z519 u15 15),Z3833,(R Z519 u15 15),(R Z519 u15 15)⟩,⟨Z1375,(R Z5207 u87 87),Z1375,Z1375⟩,⟨(R (R Z2051 u48 48) u56 56),(R Z6453 u88 88),(R (R Z2051 u48 48) u56 56),(R (R Z2051 u48 48) u56 56)⟩,⟨(R u117 Z2786 117),(R (R Z7295 u80 80) u88 88),(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R u78 Z698 78),(R (R Z4304 u60 60) u124 124),(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u62 Z1513 62),(R (R Z5405 u60 60) u124 124),(R u62 Z1513 62),(R u62 Z1513 62)⟩,⟨Z2196,Z6755,Z2196,Z2196⟩,⟨(R u57 Z3015 57),(R Z7470 u80 80),(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3489,Z7706,(R u4 Z153 4)⟩,⟨(R u4 Z986 4),(R (R Z4925 u15 15) u87 87),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1736,(R (R Z5669 u60 60) u124 124),Z1736,Z1736⟩,⟨(R u112 Z2431 112),Z6985,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨(R u4 Z335 4),Z3690,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R u57 Z1242 57),(R (R (R Z5048 u15 15) u60 60) u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z1933,Z6145,Z1933,Z1933⟩,⟨Z2660,Z7141,Z2660,Z2660⟩⟩,⟨⟨(R u4 Z554 4),Z3880,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1396,(R Z5260 u87 87),Z1396,Z1396⟩,⟨(R u120 (R u112 Z2076 112) 120),Z6514,(R u120 (R u112 Z2076 112) 120),(R u120 (R u112 Z2076 112) 120)⟩,⟨(R u120 Z2897 120),Z7346,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R Z752 u80 80),Z4418,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z1555,Z5443,Z1555,Z1555⟩,⟨Z2228,Z6801,Z2228,Z2228⟩,⟨(R u64 Z3217 64),(R Z7509 u88 88),(R u64 Z3217 64),(R u64 Z3217 64)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3540,Z7801,(R u68 Z169 68)⟩,⟨(R u53 Z1041 53),(R Z4953 u15 15),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1791,(R (R Z5729 u60 60) u124 124),Z1791,Z1791⟩,⟨Z2453,Z7048,Z2453,Z2453⟩⟩,⟨⟨(R u1 Z392 1),Z3735,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1302,Z5090,Z1302,Z1302⟩,⟨Z1972,Z6278,Z1972,Z1972⟩,⟨(R u53 Z2725 53),(R Z7194 u80 80),(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨Z618,(R Z4068 u15 15),Z618,Z618⟩,⟨(R Z1444 u124 124),Z5313,(R Z1444 u124 124),(R Z1444 u124 124)⟩,⟨Z2131,Z6561,Z2131,Z2131⟩,⟨(R u121 Z2930 121),(R Z7412 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z4502 u60 60) u124 124),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1592,Z5520,Z1592,Z1592⟩,⟨(R u112 Z2275 112),Z6851,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3319,Z7548,Z3319,Z3319⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3333,(R Z7571 u88 88),(R u1 Z9 1)⟩,⟨Z869,(R (R Z4542 u60 60) u124 124),Z869,Z869⟩,⟨(R Z1604 u87 87),Z5533,(R Z1604 u87 87),(R Z1604 u87 87)⟩,⟨Z2296,Z6884,Z2296,Z2296⟩⟩,⟨⟨(R u68 Z174 68),Z3550,(R u68 Z174 68),(R u68 Z174 68)⟩,⟨(R u117 Z1067 117),(R Z4958 u15 15),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1808,Z5753,Z1808,Z1808⟩,⟨(R (R u112 Z2501 112) u128 128),Z7062,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨(R u65 Z421 65),Z3753,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1311,Z5106,Z1311,Z1311⟩,⟨Z1977,(R Z6309 u80 80),Z1977,Z1977⟩,⟨(R (R u53 Z2736 53) u61 61),(R Z7200 u80 80),(R (R u53 Z2736 53) u61 61),(R (R u53 Z2736 53) u61 61)⟩⟩,⟨⟨(R (R Z623 u14 14) u15 15),(R Z4092 u15 15),(R (R Z623 u14 14) u15 15),(R (R Z623 u14 14) u15 15)⟩,⟨Z1452,Z5319,Z1452,Z1452⟩,⟨Z2151,Z6606,Z2151,Z2151⟩,⟨(R u121 Z2936 121),(R (R Z7423 u80 80) u88 88),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3382,(R Z7635 u88 88),(R u65 Z29 65)⟩,⟨Z908,(R (R Z4640 u60 60) u124 124),Z908,Z908⟩,⟨Z1623,Z5576,Z1623,Z1623⟩,⟨Z2346,(R Z6920 u88 88),Z2346,Z2346⟩⟩,⟨⟨Z228,Z3593,Z228,Z228⟩,⟨Z1108,(R Z4990 u15 15),Z1108,Z1108⟩,⟨(R u68 Z1848 68),(R (R Z5829 u60 60) u124 124),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2573,Z7088,Z2573,Z2573⟩⟩,⟨⟨(R u78 Z472 78),Z3797,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1341,Z5164,Z1341,Z1341⟩,⟨Z2014,Z6390,Z2014,Z2014⟩,⟨Z2753,Z7239,Z2753,Z2753⟩⟩,⟨⟨Z645,(R Z4224 u87 87),Z645,Z645⟩,⟨Z1497,(R (R Z5360 u60 60) u124 124),Z1497,Z1497⟩,⟨Z2180,(R Z6719 u88 88),Z2180,Z2180⟩,⟨(R u57 Z2956 57),(R Z7441 u80 80),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3430,(R Z7670 u88 88),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z966 u87 87),(R Z4907 u15 15),(R Z966 u87 87),(R Z966 u87 87)⟩,⟨(R u65 Z1698 65),(R (R Z5622 u60 60) u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u78 Z2392 78),Z6952,(R u78 Z2392 78),(R u78 Z2392 78)⟩⟩,⟨⟨Z304,Z3649,Z304,Z304⟩,⟨Z1146,(R Z5020 u15 15),Z1146,Z1146⟩,⟨(R u117 Z1905 117),Z6061,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2620,(R Z7114 u88 88),Z2620,Z2620⟩⟩,⟨⟨Z532,Z3854,Z532,Z532⟩,⟨Z1384,(R Z5221 u87 87),Z1384,Z1384⟩,⟨(R u112 Z2058 112),(R Z6470 u88 88),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u53 Z2819 53),Z7323,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),(R (R Z4358 u60 60) u124 124),(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨(R u78 Z1529 78),Z5419,(R u78 Z1529 78),(R u78 Z1529 78)⟩,⟨Z2210,(R (R Z6781 u80 80) u88 88),Z2210,Z2210⟩,⟨(R u121 Z3040 121),Z7490,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3500,Z7715,(R u4 Z158 4)⟩,⟨(R u68 Z1004 68),(R Z4938 u15 15),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1760,(R (R Z5684 u60 60) u124 124),Z1760,Z1760⟩,⟨(R u112 Z2436 112),Z7004,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3710,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R u121 Z1271 121),(R Z5072 u87 87),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z1945,(R Z6186 u88 88),Z1945,Z1945⟩,⟨(R Z2689 u56 56),(R Z7173 u80 80),(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u4 Z563 4),Z3885,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1419 u60 60),(R (R (R Z5274 u60 60) u87 87) u124 124),(R Z1419 u60 60),(R Z1419 u60 60)⟩,⟨(R u57 Z2100 57),Z6533,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u120 (R Z2910 u88 88) 120) u128 128),(R Z7398 u80 80),(R (R u120 (R Z2910 u88 88) 120) u128 128),(R (R u120 (R Z2910 u88 88) 120) u128 128)⟩⟩,⟨⟨(R (R Z779 u14 14) u15 15),Z4436,(R (R Z779 u14 14) u15 15),(R (R Z779 u14 14) u15 15)⟩,⟨Z1564,(R (R Z5461 u60 60) u124 124),Z1564,Z1564⟩,⟨Z2236,(R Z6822 u88 88),Z2236,Z2236⟩,⟨(R Z3237 u61 61),Z7518,(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3341,Z7580,(R u1 Z15 1)⟩,⟨Z882,(R (R Z4580 u60 60) u124 124),Z882,Z882⟩,⟨Z1611,Z5541,Z1611,Z1611⟩,⟨(R Z2316 u61 61),Z6890,(R Z2316 u61 61),(R Z2316 u61 61)⟩⟩,⟨⟨(R u1 Z181 1),Z3574,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1077,(R Z4967 u15 15),Z1077,Z1077⟩,⟨Z1816,(R (R Z5765 u60 60) u124 124),Z1816,Z1816⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R Z7071 u80 80),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩⟩,⟨⟨(R u65 Z428 65),Z3775,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1322,(R (R Z5124 u60 60) u124 124),Z1322,Z1322⟩,⟨Z1985,(R Z6330 u80 80),Z1985,Z1985⟩,⟨(R u117 Z2740 117),Z7211,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨(R u78 Z629 78),(R (R (R Z4112 u15 15) u60 60) u124 124),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1470 u61 61),Z5329,(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2161,Z6622,Z2161,Z2161⟩,⟨(R u121 Z2940 121),(R (R Z7427 u80 80) u88 88),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3388,(R Z7640 u88 88),(R u65 Z33 65)⟩,⟨Z915,(R (R Z4697 u60 60) u124 124),Z915,Z915⟩,⟨Z1633,Z5588,Z1633,Z1633⟩,⟨(R u62 Z2354 62),(R Z6933 u80 80),(R u62 Z2354 62),(R u62 Z2354 62)⟩⟩,⟨⟨(R Z253 u14 14),Z3613,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1122,(R Z4994 u15 15),Z1122,Z1122⟩,⟨(R u68 Z1857 68),(R (R Z5867 u60 60) u124 124),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2585,Z7097,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z485 78),Z3803,(R u78 Z485 78),(R u78 Z485 78)⟩,⟨Z1364,Z5182,Z1364,Z1364⟩,⟨Z2025,Z6410,Z2025,Z2025⟩,⟨(R u62 (R u53 Z2761 53) 62),Z7244,(R u62 (R u53 Z2761 53) 62),(R u62 (R u53 Z2761 53) 62)⟩⟩,⟨⟨(R u78 Z685 78),(R (R (R Z4244 u60 60) u87 87) u124 124),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1501,Z5372,Z1501,Z1501⟩,⟨Z2185,Z6737,Z2185,Z2185⟩,⟨(R (R Z2998 u124 124) u126 126),(R Z7457 u80 80),(R (R Z2998 u124 124) u126 126),(R (R Z2998 u124 124) u126 126)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3471,(R Z7679 u88 88),(R u68 (R u65 Z117 65) 68)⟩,⟨Z970,(R Z4912 u15 15),Z970,Z970⟩,⟨Z1712,(R (R Z5640 u60 60) u124 124),Z1712,Z1712⟩,⟨Z2415,Z6966,Z2415,Z2415⟩⟩,⟨⟨Z322,Z3675,Z322,Z322⟩,⟨Z1184,(R Z5028 u15 15),Z1184,Z1184⟩,⟨(R u117 Z1913 117),Z6114,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2635,Z7121,Z2635,Z2635⟩⟩,⟨⟨Z541,Z3873,Z541,Z541⟩,⟨Z1389,(R (R (R Z5232 u60 60) u87 87) u124 124),Z1389,Z1389⟩,⟨(R u112 Z2065 112),(R Z6481 u88 88),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u120 (R u117 Z2833 117) 120),(R Z7335 u88 88),(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z745,Z4370,Z745,Z745⟩,⟨Z1537,Z5423,Z1537,Z1537⟩,⟨Z2220,(R Z6787 u80 80),Z2220,Z2220⟩,⟨(R u121 (R u117 Z3148 117) 121),Z7497,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3506,Z7738,(R u68 Z162 68)⟩,⟨(R u68 Z1016 68),(R Z4942 u15 15),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1765,(R (R Z5699 u60 60) u124 124),Z1765,Z1765⟩,⟨Z2440,Z7031,Z2440,Z2440⟩⟩,⟨⟨(R u4 Z353 4),Z3725,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u121 Z1280 121),Z5077,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z1950,Z6202,Z1950,Z1950⟩,⟨(R u120 Z2698 120),Z7182,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u68 Z580 68),Z3892,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1423,(R (R (R Z5289 u60 60) u87 87) u124 124),Z1423,Z1423⟩,⟨(R u121 Z2117 121),Z6541,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2920 57),(R Z7403 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R (R Z783 u15 15) u48 48),(R (R Z4460 u60 60) u124 124),(R (R Z783 u15 15) u48 48),(R (R Z783 u15 15) u48 48)⟩,⟨Z1580,Z5472,Z1580,Z1580⟩,⟨Z2240,Z6830,Z2240,Z2240⟩,⟨(R Z3259 u128 128),Z7527,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3355,Z7586,(R u65 Z21 65)⟩,⟨Z892,Z4592,Z892,Z892⟩,⟨(R u64 Z1615 64),Z5550,(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2321 u61 61),Z6897,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u65 Z207 65),Z3581,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1088,(R Z4973 u15 15),Z1088,Z1088⟩,⟨(R u4 Z1827 4),Z5782,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z7076 u80 80),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z440,Z3783,Z440,Z440⟩,⟨Z1330,Z5137,Z1330,Z1330⟩,⟨Z2001,Z6350,Z2001,Z2001⟩,⟨(R u117 Z2744 117),(R Z7228 u88 88),(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4180 u60 60) u124 124),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1474,(R (R Z5337 u60 60) u124 124),Z1474,Z1474⟩,⟨Z2167,Z6666,Z2167,Z2167⟩,⟨(R u121 Z2944 121),(R (R Z7431 u80 80) u88 88),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3415,(R Z7655 u88 88),(R u4 (R u1 Z38 1) 4)⟩,⟨Z938,Z4708,Z938,Z938⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5599,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u112 Z2376 112),(R Z6938 u80 80),(R u112 Z2376 112),(R u112 Z2376 112)⟩⟩,⟨⟨(R u78 Z263 78),Z3633,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨Z1127,(R Z5001 u15 15),Z1127,Z1127⟩,⟨(R u68 Z1863 68),(R Z5982 u88 88),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2602,Z7103,Z2602,Z2602⟩⟩,⟨⟨(R Z515 u15 15),Z3809,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1372,(R Z5194 u87 87),Z1372,Z1372⟩,⟨Z2029,Z6442,Z2029,Z2029⟩,⟨(R u120 (R u117 Z2782 117) 120),Z7274,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u78 Z695 78),Z4268,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u62 Z1507 62),Z5381,(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2189,Z6750,Z2189,Z2189⟩,⟨(R u57 Z3012 57),(R Z7463 u80 80),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3477,Z7693,(R u4 Z150 4)⟩,⟨(R u4 Z980 4),(R Z4920 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1729,(R (R Z5651 u60 60) u124 124),Z1729,Z1729⟩,⟨(R u112 Z2428 112),(R Z6976 u88 88),(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z332 u87 87),Z3684,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R Z1208 u56 56),(R Z5035 u15 15),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z1924,Z6130,Z1924,Z1924⟩,⟨Z2647,Z7129,Z2647,Z2647⟩⟩,⟨⟨Z546,Z3877,Z546,Z546⟩,⟨Z1393,(R (R (R Z5255 u60 60) u87 87) u124 124),Z1393,Z1393⟩,⟨(R u112 Z2071 112),Z6502,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u117 Z2844 117),(R Z7339 u88 88),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z749,(R (R Z4410 u60 60) u124 124),Z749,Z749⟩,⟨(R Z1548 u126 126),Z5437,(R Z1548 u126 126),(R Z1548 u126 126)⟩,⟨Z2224,Z6796,Z2224,Z2224⟩,⟨(R u64 (R u62 Z3174 62) 64),(R Z7505 u88 88),(R u64 (R u62 Z3174 62) 64),(R u64 (R u62 Z3174 62) 64)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3534,Z7780,(R u68 Z166 68)⟩,⟨(R u53 Z1036 53),(R (R (R Z4949 u15 15) u60 60) u124 124),(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨Z1788,Z5716,Z1788,Z1788⟩,⟨Z2445,(R Z7041 u88 88),Z2445,Z2445⟩⟩,⟨⟨(R (R Z384 u80 80) u88 88),Z3730,(R (R Z384 u80 80) u88 88),(R (R Z384 u80 80) u88 88)⟩,⟨Z1290,Z5087,Z1290,Z1290⟩,⟨Z1963,Z6253,Z1963,Z1963⟩,⟨(R Z2716 u124 124),(R (R Z7190 u80 80) u88 88),(R Z2716 u124 124),(R Z2716 u124 124)⟩⟩,⟨⟨(R u68 Z592 68),(R Z4062 u15 15),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1432,(R (R (R Z5304 u60 60) u87 87) u124 124),Z1432,Z1432⟩,⟨(R u121 Z2125 121),Z6553,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2927 57),(R Z7408 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨Z833,Z4476,Z833,Z833⟩,⟨Z1586,(R (R Z5500 u60 60) u124 124),Z1586,Z1586⟩,⟨(R (R Z2267 u48 48) u60 60),Z6835,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨(R u64 (R u62 Z3268 62) 64),Z7540,(R u64 (R u62 Z3268 62) 64),(R u64 (R u62 Z3268 62) 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3373,Z7619,(R u65 Z25 65)⟩,⟨Z899,(R (R Z4612 u60 60) u124 124),Z899,Z899⟩,⟨(R u64 Z1619 64),Z5560,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨Z2336,Z6908,Z2336,Z2336⟩⟩,⟨⟨(R u65 Z214 65),Z3586,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1093,(R Z4980 u15 15),Z1093,Z1093⟩,⟨(R u4 Z1834 4),(R (R Z5808 u60 60) u124 124),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z7080 u80 80),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z462 u14 14),Z3789,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1337,(R (R Z5154 u60 60) u124 124),Z1337,Z1337⟩,⟨Z2008,Z6362,Z2008,Z2008⟩,⟨(R u117 Z2749 117),(R Z7232 u88 88),(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z639,(R Z4194 u87 87),Z639,Z639⟩,⟨Z1487,Z5342,Z1487,Z1487⟩,⟨Z2176,Z6692,Z2176,Z2176⟩,⟨(R u62 (R u57 Z2952 57) 62),(R Z7437 u80 80),(R u62 (R u57 Z2952 57) 62),(R u62 (R u57 Z2952 57) 62)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3422,(R Z7663 u88 88),(R u68 (R u65 Z64 65) 68)⟩,⟨Z945,(R (R Z4728 u60 60) u124 124),Z945,Z945⟩,⟨Z1680,Z5609,Z1680,Z1680⟩,⟨(R u78 Z2383 78),(R Z6943 u80 80),(R u78 Z2383 78),(R u78 Z2383 78)⟩⟩,⟨⟨Z277,Z3642,Z277,Z277⟩,⟨Z1137,(R Z5011 u15 15),Z1137,Z1137⟩,⟨(R u53 Z1879 53),Z6018,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2609,(R Z7109 u88 88),Z2609,Z2609⟩⟩,⟨⟨Z525,Z3835,Z525,Z525⟩,⟨Z1376,(R Z5208 u87 87),Z1376,Z1376⟩,⟨(R Z2052 u48 48),(R Z6454 u88 88),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u117 Z2789 117),(R Z7296 u80 80),(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4309,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨(R u62 Z1515 62),Z5407,(R u62 Z1515 62),(R u62 Z1515 62)⟩,⟨Z2198,Z6758,Z2198,Z2198⟩,⟨(R u121 Z3036 121),(R Z7471 u80 80),(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3491,Z7708,(R u4 Z154 4)⟩,⟨(R u4 Z987 4),(R (R Z4927 u15 15) u87 87),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1743,Z5671,Z1743,Z1743⟩,⟨(R u112 Z2432 112),Z6986,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨(R u4 Z339 4),Z3691,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R u57 Z1248 57),(R Z5050 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z1935,Z6150,Z1935,Z1935⟩,⟨Z2661,Z7148,Z2661,Z2661⟩⟩,⟨⟨(R u4 Z555 4),Z3881,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1397,(R Z5262 u87 87),Z1397,Z1397⟩,⟨Z2083,Z6518,Z2083,Z2083⟩,⟨(R (R u120 Z2906 120) u128 128),Z7347,(R (R u120 Z2906 120) u128 128),(R (R u120 Z2906 120) u128 128)⟩⟩,⟨⟨(R Z753 u80 80),Z4419,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z1557,Z5444,Z1557,Z1557⟩,⟨Z2230,Z6803,Z2230,Z2230⟩,⟨(R u64 Z3218 64),Z7512,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3543,Z7808,(R u68 Z170 68)⟩,⟨(R u53 Z1043 53),(R Z4954 u15 15),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1797,(R (R Z5740 u60 60) u124 124),Z1797,Z1797⟩,⟨(R u112 Z2481 112),Z7049,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R u1 Z396 1),Z3737,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1303,(R (R Z5099 u60 60) u124 124),Z1303,Z1303⟩,⟨Z1973,(R Z6294 u80 80),Z1973,Z1973⟩,⟨(R u53 Z2729 53),(R Z7196 u80 80),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨Z619,(R Z4070 u15 15),Z619,Z619⟩,⟨(R Z1445 u124 124),Z5314,(R Z1445 u124 124),(R Z1445 u124 124)⟩,⟨Z2136,Z6562,Z2136,Z2136⟩,⟨(R u121 Z2931 121),(R Z7413 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z849 65),(R (R Z4504 u60 60) u124 124),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1595,Z5521,Z1595,Z1595⟩,⟨(R u112 Z2279 112),Z6856,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3321,Z7553,Z3321,Z3321⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32744 ok32744)
