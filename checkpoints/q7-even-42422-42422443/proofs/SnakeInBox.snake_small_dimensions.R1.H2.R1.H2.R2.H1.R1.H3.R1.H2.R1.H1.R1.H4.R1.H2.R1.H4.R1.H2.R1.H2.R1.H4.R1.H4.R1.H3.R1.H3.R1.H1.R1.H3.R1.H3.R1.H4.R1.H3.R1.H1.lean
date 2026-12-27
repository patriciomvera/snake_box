import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s39228 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 2023655) (lf 107761535320076) (lf 90117)) (node (lf 2214830105) (lf 94566925828126) (lf 114362497499206) (lf 2214830105)) (node (lf 140200551866543) (lf 136347495645212) (lf 140200551866543) (lf 140200551866543)) (node (lf 104576584825608357357961290) (lf 1080989262411497562) (lf 104576584825608357357961290) (lf 104576584825608357357961290))) (node (node (lf 1384593) (lf 3195149) (lf 8191345238716696985614) (lf 1384593)) (node (lf 12416589993) (lf 1135006071070359604) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 136347495645214) (lf 15638012103) (lf 15638012103)) (node (lf 107598678076771388835266596) (lf 15234875406) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 10805715087) (lf 3293511) (lf 96767089967126) (lf 10805715087)) (node (lf 3288719405) (lf 136348368306266) (lf 3288719405) (lf 3288719405)) (node (lf 122609439695047) (lf 8486466139891008454702) (lf 122609439695047) (lf 122609439695047)) (node (lf 1941731) (lf 1022439171941974048) (lf 1941731) (lf 1941731))) (node (node (lf 1269787) (lf 3424633) (lf 8191237162221244547104) (lf 1269787)) (node (lf 855785096216887446) (lf 1080958476085461020) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 16443285653) (lf 9298185936127558189114) (lf 16443285653) (lf 16443285653)) (node (lf 132507192074417) (lf 15235334214) (lf 132507192074417) (lf 132507192074417)))) (node (node (node (lf 1204359) (lf 9187586568371679461560) (lf 5682272792713718054926) (lf 1204359)) (node (lf 88253503491431971867082756) (lf 138547391594526) (lf 127558113624156) (lf 88253503491431971867082756)) (node (lf 13356277955) (lf 1144050653250650140) (lf 13356277955) (lf 13356277955)) (node (lf 1826911) (lf 9372063007504822370404) (lf 1826911) (lf 1826911))) (node (node (lf 13624254603) (lf 3227927) (lf 84672327663636) (lf 13624254603)) (node (lf 11745452171) (lf 927853682350473292) (lf 11745452171) (lf 11745452171)) (node (lf 13893198019) (lf 8412499018511429255212) (lf 13893198019) (lf 13893198019)) (node (lf 131407277777095) (lf 15234924564) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 12013707411) (lf 3359063) (lf 127553416003606) (lf 12013707411)) (node (lf 1080961229026328720) (lf 1135032459483644004) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 62127843418185) (lf 9298194936729743179822) (lf 62127843418185) (lf 62127843418185)) (node (lf 8389533805) (lf 1022413883576811558) (lf 8389533805) (lf 8389533805))) (node (node (lf 102264984453258) (lf 3506559) (lf 127554355527716) (lf 102264984453258)) (node (lf 136901614280873) (lf 837768490630152220) (lf 136901614280873) (lf 136901614280873)) (node (lf 103367511432038939215151174) (lf 1117004865827717196) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 111830139851395718072385586) (lf 16846127196) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 1351813) (lf 139105000128732) (lf 7969687072256372719630) (lf 1351813)) (node (lf 56628003282983) (lf 1080958477495304236) (lf 56628003282983) (lf 56628003282983)) (node (lf 8412634141899923931268) (lf 1080959575597105182) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 140202699579599) (lf 1022401787203895308) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 112711552868493) (lf 3178789) (lf 104463537258516) (lf 112711552868493)) (node (lf 8707655931444491223180) (lf 1144026463994478597) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 121509793849485) (lf 7896134299634698403884) (lf 121509793849485) (lf 121509793849485)) (node (lf 66528037642341) (lf 15234940950) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 810731505810817156) (lf 3244381) (lf 8191147086930162090010) (lf 810731505810817156)) (node (lf 12550824083) (lf 1144046255204073477) (lf 12550824083) (lf 12550824083)) (node (lf 132505178579145) (lf 9298077846437966217268) (lf 132505178579145) (lf 132505178579145)) (node (lf 16980484301) (lf 1022435874480783408) (lf 16980484301) (lf 16980484301))) (node (node (lf 6241394717) (lf 98964972404764) (lf 120958090969136) (lf 6241394717)) (node (lf 483373) (lf 1035930175722176540) (lf 483373) (lf 483373)) (node (lf 135804653068439) (lf 8855401038958056620110) (lf 135804653068439) (lf 135804653068439)) (node (lf 9224480056518695862450) (lf 7010429357724455305228) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 598021) (lf 9408965512754617893054) (lf 7674638246268285353998) (lf 598021)) (node (lf 3288670247) (lf 1135002772535476270) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 963883575726948382) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 122060287901856) (lf 1022399588314824718) (lf 122060287901856) (lf 122060287901856))) (node (node (lf 927820697673220230) (lf 3359035) (lf 7305604289999667413014) (lf 927820697673220230)) (node (lf 97318524510351) (lf 1026938369496236037) (lf 97318524510351) (lf 97318524510351)) (node (lf 1695823) (lf 9372080991117006307372) (lf 1695823) (lf 1695823)) (node (lf 136905372803241) (lf 1022439171539320858) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 2214797333) (lf 3457387) (lf 8560289133987883630618) (lf 2214797333)) (node (lf 1098977826827436180) (lf 6040043548) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 14430134419) (lf 9298239976024551850036) (lf 14430134419) (lf 14430134419)) (node (lf 17114734831) (lf 1022435875420307518) (lf 17114734831) (lf 17114734831))) (node (node (lf 34636696870935) (lf 125353251864604) (lf 8191291221909447508030) (lf 34636696870935)) (node (lf 8389042205) (lf 1026933971449659420) (lf 8389042205) (lf 8389042205)) (node (lf 14564384969) (lf 9298239990318203011150) (lf 14564384969) (lf 14564384969)) (node (lf 16443547829) (lf 7010483400919983849484) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 90119) (lf 66527500640313) (lf 8191345237617185357836) (lf 90119)) (node (lf 2886000675) (lf 102263507337246) (lf 122059079008326) (lf 2886000675)) (node (lf 516145) (lf 1080989262411497500) (lf 516145) (lf 516145)) (node (lf 104576584825607806998102042) (lf 1144040757645852762) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1646761) (lf 3162383) (lf 127552879132686) (lf 1646761)) (node (lf 3154485291) (lf 102263507599418) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 1117018059967332382) (lf 14564335817) (lf 14564335817)) (node (lf 128108474179749) (lf 1022405086275698708) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 11879456909) (lf 3440973) (lf 101165136543766) (lf 11879456909)) (node (lf 3288719377) (lf 139646903238746) (lf 3288719377) (lf 3288719377)) (node (lf 122609439662223) (lf 1035923578652672046) (lf 122609439662223) (lf 122609439662223)) (node (lf 1958115) (lf 16845635616) (lf 1958115) (lf 1958115))) (node (node (lf 50029859659787) (lf 3219847) (lf 114359947362336) (lf 50029859659787)) (node (lf 1107989974287171734) (lf 810743593928343580) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1098997070428668052) (lf 9298276008120105762874) (lf 1098997070428668052) (lf 1098997070428668052)) (node (lf 1085498367919587504) (lf 1022439175163199568) (lf 1085498367919587504) (lf 1085498367919587504)))) (node (node (node (lf 1597579) (lf 1040507) (lf 7231799294908138962958) (lf 1597579)) (node (lf 125905692565667) (lf 139647037456414) (lf 125905692565667) (lf 125905692565667)) (node (lf 14161633475) (lf 94564040146974) (lf 14161633475) (lf 14161633475)) (node (lf 69825364451407) (lf 9372026979807314968678) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 11476885643) (lf 3162395) (lf 8117288049742616723476) (lf 11476885643)) (node (lf 3020251149) (lf 112159112249420) (lf 3020251149) (lf 3020251149)) (node (lf 51132727140421) (lf 6862999537914772619308) (lf 51132727140421) (lf 51132727140421)) (node (lf 135805189808295) (lf 1022407285433204758) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 14161207443) (lf 3490135) (lf 7674566195271317061658) (lf 14161207443)) (node (lf 3959857203) (lf 1080990363332509798) (lf 3959857203) (lf 3959857203)) (node (lf 101553901283135817486237712) (lf 9372026949020989390894) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7315693645) (lf 1022425978204897318) (lf 7315693645) (lf 7315693645))) (node (node (lf 51129505521691) (lf 125353251864583) (lf 104464745218086) (lf 51129505521691)) (node (lf 4228341787) (lf 98962086723612) (lf 4228341787) (lf 4228341787)) (node (lf 119311441748119) (lf 8855464088253328293964) (lf 119311441748119) (lf 119311441748119)) (node (lf 2007251) (lf 15571116136) (lf 2007251) (lf 2007251)))) (node (node (node (lf 188423) (lf 69826975096895) (lf 6493974567954688507918) (lf 188423)) (node (lf 10847144904496058220550) (lf 1135001673158066220) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 56630687883331) (lf 98962086723614) (lf 56630687883331) (lf 56630687883331)) (node (lf 14967087265) (lf 1022413881831981068) (lf 14967087265) (lf 14967087265))) (node (node (lf 918828891447050372) (lf 3309861) (lf 8191291198819703324692) (lf 918828891447050372)) (node (lf 1433647) (lf 113258623877198) (lf 1433647) (lf 1433647)) (node (lf 121510062301325) (lf 1026915279752085548) (lf 121510062301325) (lf 121510062301325)) (node (lf 66528037642281) (lf 1022407285701640218) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 10256524826167014998022) (lf 3514795) (lf 104463939911706) (lf 10256524826167014998022)) (node (lf 3825639461) (lf 1144050653720461432) (lf 3825639461) (lf 3825639461)) (node (lf 16174948553) (lf 1116991671688183860) (lf 16174948553) (lf 16174948553)) (node (lf 1957999) (lf 11811971120) (lf 1957999) (lf 1957999))) (node (node (lf 6241361933) (lf 112155286536197) (lf 8191237175415384080440) (lf 6241361933)) (node (lf 8389091381) (lf 1144016568389681180) (lf 8389091381) (lf 8389091381)) (node (lf 9076798002144061571222) (lf 1026933971449757774) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8121131061) (lf 81373255860236) (lf 8121131061) (lf 8121131061)))) (node (node (node (lf 335897) (lf 3326211) (lf 7231979438893234110478) (lf 335897)) (node (lf 3825541157) (lf 837768495663366196) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 1117005965339246622) (lf 5436416071) (lf 5436416071)) (node (lf 843875) (lf 1022407284896333838) (lf 843875) (lf 843875))) (node (node (lf 1187857) (lf 3277117) (lf 84672461881366) (lf 1187857)) (node (lf 131404458762415) (lf 1080981567239487574) (lf 131404458762415) (lf 131404458762415)) (node (lf 52232104501263) (lf 7896044228741662457902) (lf 52232104501263) (lf 52232104501263)) (node (lf 9150634525732254580904) (lf 16845586458) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 5972959257) (lf 3408241) (lf 91270202834976) (lf 5972959257)) (node (lf 12416606359) (lf 136347495153692) (lf 12416606359) (lf 12416606359)) (node (lf 14832787653) (lf 9372080995515052818484) (lf 14832787653) (lf 14832787653)) (node (lf 16040911055) (lf 15235268670) (lf 16040911055) (lf 16040911055))) (node (node (lf 52231030431771) (lf 126452897726492) (lf 122058542137406) (lf 52231030431771)) (node (lf 4228341807) (lf 1135020364117164060) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 1080981565830021206) (lf 16711885015) (lf 16711885015)) (node (lf 8121147479) (lf 8560009903114404757516) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 286731) (lf 136905775456473) (lf 5534689832924518449166) (lf 286731)) (node (lf 12013838499) (lf 117656804573214) (lf 118761215164496) (lf 12013838499)) (node (lf 4228259873) (lf 1080990361923141660) (lf 4228259873) (lf 4228259873)) (node (lf 68725718605853) (lf 1135043453861691482) (lf 68725718605853) (lf 68725718605853))) (node (node (lf 1812045835) (lf 3326223) (lf 7969669061156398088212) (lf 1812045835)) (node (lf 3154468875) (lf 1035930177937129530) (lf 3154468875) (lf 3154468875)) (node (lf 5302231115) (lf 1135033558256893982) (lf 5302231115) (lf 5302231115)) (node (lf 8707908163813707907236) (lf 1022418280415428628) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 14027202705) (lf 3440975) (lf 8191246163922941165590) (lf 14027202705)) (node (lf 7583703081) (lf 1080989262411497477) (lf 7583703081) (lf 7583703081)) (node (lf 8191291231262545068174) (lf 1144009971320176686) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1859787) (lf 1022421580024102948) (lf 1859787) (lf 1859787))) (node (node (lf 85232590831888008332066826) (lf 3441021) (lf 120957017227296) (lf 85232590831888008332066826)) (node (lf 66524279119913) (lf 963865983540641820) (lf 66524279119913) (lf 66524279119913)) (node (lf 48934106587207) (lf 8855365009061525962828) (lf 48934106587207) (lf 48934106587207)) (node (lf 1085497268139327664) (lf 1022438076188426328) (lf 1085497268139327664) (lf 1085497268139327664)))) (node (node (node (lf 7158066364012550996100) (lf 2089211) (lf 8559964868217642598414) (lf 7158066364012550996100)) (node (lf 125906229502117) (lf 918828890909671468) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505183301) (lf 1135001672419213342) (lf 55530505183301) (lf 55530505183301)) (node (lf 52232641437727) (lf 9298276037806919712880) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 42333143932939) (lf 3408159) (lf 90169885884436) (lf 42333143932939)) (node (lf 3020201997) (lf 1035940073407561804) (lf 3020201997) (lf 3020201997)) (node (lf 51132458639373) (lf 7527109346167288709164) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870067985174806694) (lf 1130507970141470742) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 3277145) (lf 87971265249306) (lf 1220629)) (node (lf 1482931) (lf 1135033558256893957) (lf 1482931) (lf 1482931)) (node (lf 14027448525) (lf 7527109350565335220276) (lf 14027448525) (lf 14027448525)) (node (lf 7315497005) (lf 1022439172344627238) (lf 7315497005) (lf 7315497005))) (node (node (lf 1946378253) (lf 2013495301) (lf 101166881374256) (lf 1946378253)) (node (lf 94905178124557991190806554) (lf 1116991671687872540) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 135804250415303) (lf 9298194953222417596492) (lf 135804250415303) (lf 135804250415303)) (node (lf 2023635) (lf 6124958620587021942796) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1237127) (lf 14093884496544902398014) (lf 8117288046444081840142) (lf 1237127)) (node (lf 15503532199) (lf 927837185984806917) (lf 15503532199) (lf 15503532199)) (node (lf 98531217821732469624815622) (lf 918836583665713182) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 14832836817) (lf 1022431474018287628) (lf 14832836817) (lf 14832836817))) (node (node (lf 43433863553039) (lf 3260711) (lf 8560280123490093989908) (lf 43433863553039)) (node (lf 34637904994319) (lf 1080977167783411717) (lf 34637904994319) (lf 34637904994319)) (node (lf 130305886822541) (lf 8486529189186280128556) (lf 130305886822541) (lf 130305886822541)) (node (lf 128108608659625) (lf 1022418280818081818) (lf 128108608659625) (lf 128108608659625))) (node (node (lf 14429659287) (lf 3457381) (lf 8191246166121964421146) (lf 14429659287)) (node (lf 101716973740197) (lf 1144052852877934716) (lf 101716973740197) (lf 101716973740197)) (node (lf 6107619411) (lf 8855464075059188760628) (lf 6107619411) (lf 6107619411)) (node (lf 7584210991) (lf 1022425979412856888) (lf 7584210991) (lf 7584210991))) (node (node (lf 52229017165851) (lf 113258757996572) (lf 114361557975096) (lf 52229017165851)) (node (lf 434221) (lf 1026932871938015260) (lf 434221) (lf 434221)) (node (lf 1777753) (lf 1135020364117262414) (lf 1777753) (lf 1777753)) (node (lf 16980582645) (lf 8191029985643268849676) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1253511) (lf 3383707) (lf 8191210130727875624974) (lf 1253511)) (node (lf 7046897705) (lf 963869285229969460) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 1026938369496236062) (lf 5973286981) (lf 5973286981)) (node (lf 1859747) (lf 1130507969604599822) (lf 1859747) (lf 1859747))) (node (node (lf 5435957263) (lf 3195205) (lf 7969714098252183502870) (lf 5435957263)) (node (lf 131404458745999) (lf 1135024762768031830) (lf 131404458745999) (lf 131404458745999)) (node (lf 100949364644899552838074382) (lf 9371783754641110941742) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 893003) (lf 1022418281220735008) (lf 893003) (lf 893003))) (node (node (lf 12416393367) (lf 3506545) (lf 8191147090228696973344) (lf 12416393367)) (node (lf 12416508055) (lf 810742494416699420) (lf 12416508055) (lf 12416508055)) (node (lf 16443482329) (lf 9298086856935755857978) (lf 16443482329) (lf 16443482329)) (node (lf 16040714415) (lf 1044959921273897028) (lf 16040714415) (lf 16040714415))) (node (node (lf 52231030431759) (lf 136347495137285) (lf 114362363281476) (lf 52231030431759)) (node (lf 8523341871) (lf 1035945568885194780) (lf 8523341871) (lf 8523341871)) (node (lf 2040025) (lf 9371981935014948159574) (lf 2040025) (lf 2040025)) (node (lf 17114800375) (lf 7010510422517748121612) (lf 17114800375) (lf 17114800375))))) (node (node (node (node (lf 1138821) (lf 136904835801273) (lf 7010429358823966933006) (lf 1138821)) (node (lf 55528894275619) (lf 125353251864606) (lf 120960775323736) (lf 55528894275619)) (node (lf 3825606689) (lf 1117024657037197340) (lf 3825606689) (lf 3825606689)) (node (lf 1810637) (lf 9371981942711529554020) (lf 1810637) (lf 1810637))) (node (node (lf 5033385995) (lf 3277077) (lf 6493947549655459119124) (lf 5033385995)) (node (lf 12550774955) (lf 1135009369605242938) (lf 12550774955) (lf 12550774955)) (node (lf 6107521035) (lf 1135043453861691422) (lf 6107521035) (lf 6107521035)) (node (lf 57731273252903) (lf 1022435872601735188) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1812127763) (lf 3211601) (lf 8191345243114743496726) (lf 1812127763)) (node (lf 132503030833321) (lf 1117018060839911524) (lf 132503030833321) (lf 132503030833321)) (node (lf 8781650092016033906830) (lf 9298185929530488422446) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1663147) (lf 1022439172210409508) (lf 1663147) (lf 1663147))) (node (node (lf 10403070090) (lf 3383707) (lf 96768029491236) (lf 10403070090)) (node (lf 12416622745) (lf 1080959575597105180) (lf 12416622745) (lf 12416622745)) (node (lf 48934106488855) (lf 8855401037858544992332) (lf 48934106488855) (lf 48934106488855)) (node (lf 974931) (lf 16846094424) (lf 974931) (lf 974931)))) (node (node (node (lf 303109) (lf 8389501021) (lf 6493947546356924235790) (lf 303109)) (node (lf 8412526040113556504708) (lf 1026915281966759980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 125907840311491) (lf 927837185984806942) (lf 125907840311491) (lf 125907840311491)) (node (lf 12913288357382577635358) (lf 127558583541864) (lf 12913288357382577635358) (lf 12913288357382577635358))) (node (node (lf 81000833945388945089052676) (lf 3211553) (lf 96766955749396) (lf 81000833945388945089052676)) (node (lf 97318390243469) (lf 1117004866834595916) (lf 97318390243469) (lf 97318390243469)) (node (lf 100344827939107644646129676) (lf 9371783753541599313964) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 57731273498665) (lf 1022438071759241238) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 10182836929063844724740) (lf 3440987) (lf 7674593216869081333786) (lf 10182836929063844724740)) (node (lf 1532083) (lf 1144040758250029158) (lf 1532083) (lf 1532083)) (node (lf 16174948559) (lf 9297996781644673400884) (lf 16174948559) (lf 16174948559)) (node (lf 16175177901) (lf 1022418282294476848) (lf 16175177901) (lf 16175177901))) (node (node (lf 2214830101) (lf 94566925828124) (lf 108863462883376) (lf 2214830101)) (node (lf 1126004372998078618) (lf 927843783054671900) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 122609976631447) (lf 9372081008709192351820) (lf 122609976631447) (lf 122609976631447)) (node (lf 2056371) (lf 78074720927756) (lf 2056371) (lf 2056371)))) (node (node (node (lf 204807) (lf 140203773386943) (lf 90169483231246) (lf 204807)) (node (lf 15503581351) (lf 95666437832750) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 1135009369000722462) (lf 127008023109831) (lf 127008023109831)) (node (lf 122060556402896) (lf 1044959917515800588) (lf 122060556402896) (lf 122060556402896))) (node (node (lf 81605370723237347941498886) (lf 3260715) (lf 5903651740395191353366) (lf 81605370723237347941498886)) (node (lf 91277957943850287122169870) (lf 1144027563506122757) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 8707800064226900869260) (lf 9371981911925203976236) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 136905372803301) (lf 1022431474957811738) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1677910037) (lf 3457383) (lf 8560262112390119358490) (lf 1677910037)) (node (lf 828761849185206420) (lf 102258473943068) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1761491) (lf 8855473082258443518004) (lf 1761491) (lf 1761491)) (node (lf 8523735119) (lf 1044959920468590648) (lf 8523735119) (lf 8523735119))) (node (node (lf 34636831121423) (lf 6040027141) (lf 127555697705016) (lf 34636831121423)) (node (lf 1024045) (lf 1135019264605519900) (lf 1024045) (lf 1024045)) (node (lf 12691900403601495359512) (lf 9150621001731984375886) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 16980549861) (lf 8191048000041778364428) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1253509) (lf 3260681) (lf 108861181181966) (lf 1253509)) (node (lf 15637749927) (lf 1080962875541815348) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 1144031961552699422) (lf 7047159881) (lf 7047159881)) (node (lf 107598678076773038304280644) (lf 1022438071222370318) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 3288604689) (lf 3342661) (lf 87970996813846) (lf 3288604689)) (node (lf 8781505959783715651726) (lf 1144031962157006934) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 131405666967751) (lf 927837186790375470) (lf 131405666967751) (lf 131405666967751)) (node (lf 811083) (lf 1022425977802244128) (lf 811083) (lf 811083))) (node (node (lf 14563877013) (lf 3473779) (lf 7674701306558673305632) (lf 14563877013)) (node (lf 12819161239) (lf 963864884028997660) (lf 12819161239) (lf 12819161239)) (node (lf 16443449493) (lf 1116994970223067194) (lf 16443449493) (lf 16443449493)) (node (lf 13577312605488510992432) (lf 1022435875957178438) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 1318945) (lf 138547391594524) (lf 127556503011396) (lf 1318945)) (node (lf 69823216705567) (lf 1144031961552699420) (lf 69823216705567) (lf 69823216705567)) (node (lf 16711885001) (lf 9298276023513268551766) (lf 16711885001) (lf 16711885001)) (node (lf 17114783975) (lf 8191183108030599725068) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 155653) (lf 2023639) (lf 108861046964236) (lf 155653)) (node (lf 10625473221738958618640) (lf 95660598870021) (lf 8191327255104513048646) (lf 10625473221738958618640)) (node (lf 17114325167) (lf 138546787336220) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825608357357961242) (lf 1144039658134208602) (lf 104576584825608357357961242) (lf 104576584825608357357961242))) (node (node (lf 1646737) (lf 3244301) (lf 120955809267726) (lf 1646737)) (node (lf 15637815465) (lf 1135006071204577332) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 138546787336222) (lf 14027399365) (lf 14027399365)) (node (lf 130307766132933) (lf 16845488142) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 11879456911) (lf 3342663) (lf 7305739397988488773654) (lf 11879456911)) (node (lf 62125695688749) (lf 138546787336197) (lf 62125695688749) (lf 62125695688749)) (node (lf 113813078204559) (lf 9298122879135705120814) (lf 113813078204559) (lf 113813078204559)) (node (lf 2056429) (lf 1130525562998865952) (lf 2056429) (lf 2056429))) (node (node (lf 32437673631771) (lf 3449251) (lf 107762877497376) (lf 32437673631771)) (node (lf 1107989974287270054) (lf 1116987273641295900) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1098999269854691524) (lf 9298194943326812946490) (lf 1098999269854691524) (lf 1098999269854691524)) (node (lf 132507057856689) (lf 16845946950) (lf 132507057856689) (lf 132507057856689)))) (node (node (node (lf 1597575) (lf 1121531562716496056) (lf 5903633721598635327502) (lf 1597575)) (node (lf 88255274378863047984037892) (lf 138546786844679) (lf 127558247841886) (lf 88255274378863047984037892)) (node (lf 13624713411) (lf 1144052852273938460) (lf 13624713411) (lf 13624713411)) (node (lf 52232909938767) (lf 9372081021903331885156) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 10403045515) (lf 3277079) (lf 6493974571253223391252) (lf 10403045515)) (node (lf 12550758563) (lf 963882476215304197) (lf 12550758563) (lf 12550758563)) (node (lf 13893197963) (lf 9150368781461153497132) (lf 13893197963) (lf 13893197963)) (node (lf 135805324288199) (lf 1022401787874983958) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 14161191059) (lf 3408215) (lf 6493974574551758274586) (lf 14161191059)) (node (lf 1080961229026295952) (lf 1144039658134208517) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 62127843418129) (lf 9371981913024715604014) (lf 62127843418129) (lf 62127843418129)) (node (lf 7584194637) (lf 1022418281623388198) (lf 7584194637) (lf 7584194637))) (node (node (lf 18143888236565) (lf 3539327) (lf 8191147093527231856678) (lf 18143888236565)) (node (lf 136901614280857) (lf 918833285130780700) (lf 136901614280857) (lf 136901614280857)) (node (lf 103367511432038939215151126) (lf 1135019264605634636) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2023669) (lf 1044959923018727518) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1613957) (lf 139105000063196) (lf 8117261024846317568014) (lf 1613957)) (node (lf 56628003266595) (lf 1116987274514333740) (lf 56628003266595) (lf 56628003266595)) (node (lf 1630279) (lf 1135002771930857502) (lf 1630279) (lf 1630279)) (node (lf 139652943757518) (lf 1022405085738827788) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 774698310208405636) (lf 3195173) (lf 107762072190996) (lf 774698310208405636)) (node (lf 1062946280693907596) (lf 1144026464464650316) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 121510062301381) (lf 963864884297777196) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129454227497) (lf 16845553686) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 1237015) (lf 3342685) (lf 96767358402586) (lf 1237015)) (node (lf 1482805) (lf 1144046255673950320) (lf 1482805) (lf 1482805)) (node (lf 16174948557) (lf 927840485325258804) (lf 16174948557) (lf 16174948557)) (node (lf 16980484269) (lf 1022438073504071728) (lf 16980484269) (lf 16980484269))) (node (node (lf 1946329101) (lf 98959536390151) (lf 122057602613296) (lf 1946329101)) (node (lf 483357) (lf 1080966172666970140) (lf 483357) (lf 483357)) (node (lf 135804116066455) (lf 9150548944137946316878) (lf 135804116066455) (lf 135804116066455)) (node (lf 2007157) (lf 8117234002149041668108) (lf 2007157) (lf 2007157)))) (node (node (node (lf 204817) (lf 3162371) (lf 8191147080333092323342) (lf 204817)) (node (lf 3825541159) (lf 1144009971319816197) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 113255738097694) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 120960776274080) (lf 1022401787338113038) (lf 120960776274080) (lf 120960776274080))) (node (node (lf 7600842263877932630150) (lf 3391803) (lf 8117261029244364079126) (lf 7600842263877932630150)) (node (lf 105015240155303) (lf 1026938371710943318) (lf 105015240155303) (lf 105015240155303)) (node (lf 52232238784583) (lf 9150395804158429397038) (lf 52232238784583) (lf 52232238784583)) (node (lf 9150666052579048063176) (lf 1130525562596212762) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3825410069) (lf 3506539) (lf 122056126218266) (lf 3825410069)) (node (lf 1098979476296204436) (lf 125351036698652) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 14832836819) (lf 9372026952319524274228) (lf 14832836819) (lf 14832836819)) (node (lf 16175194319) (lf 1022439173955239998) (lf 16175194319) (lf 16175194319))) (node (node (lf 52228882915351) (lf 125351036682247) (lf 114361960628286) (lf 52228882915351)) (node (lf 8388976669) (lf 1035941170838618140) (lf 8388976669) (lf 8388976669)) (node (lf 16711885015) (lf 9298276019115222040654) (lf 16711885015) (lf 16711885015)) (node (lf 2007221) (lf 7674566187574735667212) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 155655) (lf 13872496543863466164312) (lf 120955675049996) (lf 155655)) (node (lf 3422871587) (lf 112155286552581) (lf 127556637229126) (lf 3422871587)) (node (lf 516129) (lf 1117018059967332380) (lf 516129) (lf 516129)) (node (lf 1810525) (lf 1117024657037197402) (lf 1810525) (lf 1810525))) (node (node (lf 7379454317793767374980) (lf 3211535) (lf 5682272796012252938260) (lf 7379454317793767374980)) (node (lf 3959791659) (lf 1026922976333217797) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 1135032458745249822) (lf 15638077641) (lf 15638077641)) (node (lf 130307497435301) (lf 1022407285298987028) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 14026940557) (lf 3457357) (lf 8191210135125922136086) (lf 14026940557)) (node (lf 7583703087) (lf 139647037456474) (lf 7583703087) (lf 7583703087)) (node (lf 131405532684431) (lf 1080959575597465646) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056431) (lf 1022408385884373028) (lf 2056431) (lf 2056431))) (node (node (lf 50031738740763) (lf 3375485) (lf 118757993938976) (lf 50031738740763)) (node (lf 1107989973884518550) (lf 837765192095219740) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 1098999269451923604) (lf 9372062984415078187066) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 8892402629997261095088) (lf 1044959922079203408) (lf 8892402629997261095088) (lf 8892402629997261095088)))) (node (node (node (lf 1335443) (lf 1007707) (lf 7305586271203111387150) (lf 1335443)) (node (lf 125906229436579) (lf 783720902088310828) (lf 125906229436579) (lf 125906229436579)) (node (lf 8338874188302428700867) (lf 1026915279751708702) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 52232909873183) (lf 9298276032309361573990) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 13624369291) (lf 3195163) (lf 8191075026037589147668) (lf 13624369291)) (node (lf 3288703013) (lf 1026932871938015237) (lf 3288703013) (lf 3288703013)) (node (lf 44535388872717) (lf 8412526040109193527340) (lf 44535388872717) (lf 44535388872717)) (node (lf 9076870068535266394310) (lf 1022408384944848918) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 12013756563) (lf 3178841) (lf 8117288053041151606810) (lf 12013756563)) (node (lf 3557187619) (lf 1080990363466727526) (lf 3557187619) (lf 3557187619)) (node (lf 12396716465226540220432) (lf 9298276001523035996206) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7315693613) (lf 1022431475763118118) (lf 7315693613) (lf 7315693613))) (node (node (lf 15944730714125) (lf 126452897726469) (lf 8191246172719034187814) (lf 15944730714125)) (node (lf 3959840795) (lf 1026919677798285340) (lf 3959840795) (lf 3959840795)) (node (lf 122610110881991) (lf 9150611993433217990732) (lf 122610110881991) (lf 122610110881991)) (node (lf 2007219) (lf 16846225512) (lf 2007219) (lf 2007219)))) (node (node (node (lf 319495) (lf 69826438225983) (lf 7010483402019495477262) (lf 319495)) (node (lf 10847144907794660253702) (lf 1144008872278605868) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 56630687948871) (lf 1080962874132037662) (lf 56630687948871) (lf 56630687948871)) (node (lf 14967054545) (lf 1022418279878557708) (lf 14967054545) (lf 14967054545))) (node (node (lf 918828891648401540) (lf 3162407) (lf 114359142055956) (lf 918828891648401540)) (node (lf 34637904994347) (lf 1026933971449659397) (lf 34637904994347) (lf 34637904994347)) (node (lf 130306155323533) (lf 1080958476085837868) (lf 130306155323533) (lf 130306155323533)) (node (lf 132506789404901) (lf 1022408385213284378) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 84023517438318590189256710) (lf 3375461) (lf 8560172040397571784730) (lf 84023517438318590189256710)) (node (lf 3825639445) (lf 1144050653250650119) (lf 3825639445) (lf 3825639445)) (node (lf 16174948497) (lf 1135006070466101300) (lf 16174948497) (lf 16174948497)) (node (lf 7584211047) (lf 15235153968) (lf 7584211047) (lf 7584211047))) (node (node (lf 18144022454295) (lf 112159112134684) (lf 7969885253729721565240) (lf 18144022454295)) (node (lf 3959791645) (lf 927853678659469340) (lf 3959791645) (lf 3959791645)) (node (lf 9076770979996205891734) (lf 1035941170838716494) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8389566565) (lf 5682272791614206427148) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 598041) (lf 3416479) (lf 7305766415188206534670) (lf 598041)) (node (lf 7046766629) (lf 837768495797583924) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 1135020364117164062) (lf 5973286983) (lf 5973286983)) (node (lf 1876195) (lf 1022408384407977998) (lf 1876195) (lf 1876195))) (node (node (lf 1140973581) (lf 3350935) (lf 6493974572352735019030) (lf 1140973581)) (node (lf 131403519221903) (lf 1080981567373705302) (lf 131403519221903) (lf 131403519221903)) (node (lf 100949364644900102929465414) (lf 837765194242801710) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9150666052579047833768) (lf 1022407286104293408) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 5973155865) (lf 3441009) (lf 7010555469509138186272) (lf 5973155865)) (node (lf 12819308711) (lf 138546786844700) (lf 12819308711) (lf 12819308711)) (node (lf 14832787605) (lf 9298077849736501100602) (lf 14832787605) (lf 14832787605)) (node (lf 16040911023) (lf 16845881406) (lf 16040911023) (lf 16040911023))) (node (node (lf 34636696838159) (lf 131948911755269) (lf 127556100358206) (lf 34636696838159)) (node (lf 4228341791) (lf 1144027563506122780) (lf 4228341791) (lf 4228341791)) (node (lf 14564384921) (lf 1117010363385856086) (lf 14564384921) (lf 14564384921)) (node (lf 8523800679) (lf 87970325725196) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 548875) (lf 136905775456441) (lf 5682263785514463297550) (lf 548875)) (node (lf 12013854883) (lf 8926216222) (lf 120960238452816) (lf 12013854883)) (node (lf 466993) (lf 1117019159478976540) (lf 466993) (lf 466993)) (node (lf 68725718491165) (lf 1144050653250650202) (lf 68725718491165) (lf 68725718491165))) (node (node (lf 5033271307) (lf 3178773) (lf 8117243013746342936596) (lf 5033271307)) (node (lf 90067113590792198824411146) (lf 1080966174076698682) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107537483) (lf 1117024657037197342) (lf 6107537483) (lf 6107537483)) (node (lf 9003056068993060733092) (lf 1022421578950361108) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1204243) (lf 3457359) (lf 8191291199919214952470) (lf 1204243)) (node (lf 97318524526761) (lf 1080989263820882020) (lf 97318524526761) (lf 97318524526761)) (node (lf 8781587041621250719886) (lf 8486529190285791756334) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 1859755) (lf 1022425978070679588) (lf 1859755) (lf 1859755))) (node (node (lf 85232590957989897477251090) (lf 3473789) (lf 8560289137286418513952) (lf 85232590957989897477251090)) (node (lf 8120639529) (lf 95663551791132) (lf 8120639529) (lf 8120639529)) (node (lf 52232775721031) (lf 9298086866831360507980) (lf 52232775721031) (lf 52232775721031)) (node (lf 974965) (lf 1022439175700070488) (lf 974965) (lf 974965)))) (node (node (node (lf 1089541) (lf 2056379) (lf 82472901722126) (lf 1089541)) (node (lf 6641602578041397330052) (lf 927836090164428844) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953832472922519257092) (lf 1144008871808172062) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 69825364418591) (lf 9372063014101892137072) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 42333143965709) (lf 3490079) (lf 7010510426915794632724) (lf 42333143965709)) (node (lf 97318390292645) (lf 1035940073541779532) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114947140) (lf 8412553061706957799468) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1908841) (lf 1022425977131155478) (lf 1908841) (lf 1908841))) (node (node (lf 29139004465171) (lf 3342681) (lf 8560027925209495666714) (lf 29139004465171)) (node (lf 12550840499) (lf 1135033558861054054) (lf 12550840499) (lf 12550840499)) (node (lf 132505178595533) (lf 8412553066105004310580) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175177957) (lf 1044959919260631078) (lf 16175177957) (lf 16175177957))) (node (node (lf 51129237069837) (lf 2013495303) (lf 104465416306736) (lf 51129237069837)) (node (lf 105015911276699) (lf 1135006070465789980) (lf 105015911276699) (lf 105015911276699)) (node (lf 119311441649815) (lf 9298239989218691383372) (lf 119311441649815) (lf 119311441649815)) (node (lf 2023603) (lf 7010402336126691033100) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1368199) (lf 14093884496544365527102) (lf 8191075022739054264334) (lf 1368199)) (node (lf 11745419427) (lf 963865986695086126) (lf 11745419427) (lf 11745419427)) (node (lf 98531217821735768226848774) (lf 1026922976333217822) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 14832836769) (lf 1022435872064864268) (lf 14832836769) (lf 14832836769))) (node (node (lf 43433863667727) (lf 3309863) (lf 120956211920916) (lf 43433863667727)) (node (lf 34637770711055) (lf 1080977169192976462) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306960629901) (lf 8855464070661142249516) (lf 130306960629901) (lf 130306960629901)) (node (lf 136905372803303) (lf 1022421579353014298) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 14429642899) (lf 3359079) (lf 108861986488346) (lf 14429642899)) (node (lf 101716973740181) (lf 94560953024540) (lf 101716973740181) (lf 101716973740181)) (node (lf 5839151171) (lf 9150611980239078457396) (lf 5839151171) (lf 5839151171)) (node (lf 8523735143) (lf 1022431476971077688) (lf 8523735143) (lf 8523735143))) (node (node (lf 18144022421519) (lf 117653515763717) (lf 8191327247407931654200) (lf 18144022421519)) (node (lf 434205) (lf 1035940071326973980) (lf 434205) (lf 434205)) (node (lf 66526426882121) (lf 1144027563506221134) (lf 66526426882121) (lf 66526426882121)) (node (lf 16712114405) (lf 82472767504396) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 1384583) (lf 3178761) (lf 104463134605326) (lf 1384583)) (node (lf 11342766245) (lf 1026919680013271092) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 1035945568885194782) (lf 7047028805) (lf 7047028805)) (node (lf 1876069) (lf 1022425976594284558) (lf 1876069) (lf 1876069))) (node (node (lf 2214731789) (lf 3227973) (lf 8117288050842128351254) (lf 2214731789)) (node (lf 7010555477762724118670) (lf 1135024762902249558) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 114912858300615) (lf 918829987535618094) (lf 114912858300615) (lf 114912858300615)) (node (lf 892971) (lf 1022421579755667488) (lf 892971) (lf 892971))) (node (node (lf 14563877015) (lf 3359091) (lf 96767761055776) (lf 14563877015)) (node (lf 16577405079) (lf 837764092583575580) (lf 16577405079) (lf 16577405079)) (node (lf 14832836757) (lf 8855401027962940342330) (lf 14832836757) (lf 14832836757)) (node (lf 1974385) (lf 15235317828) (lf 1974385) (lf 1974385))) (node (node (lf 86441664369572614550798358) (lf 136348368306204) (lf 118760409858116) (lf 86441664369572614550798358)) (node (lf 8523341855) (lf 1080981565829988380) (lf 8523341855) (lf 8523341855)) (node (lf 1777817) (lf 9150666042126304673878) (lf 1777817) (lf 1777817)) (node (lf 16712130791) (lf 7674638245168773726220) (lf 16712130791) (lf 16712130791))))) (node (node (node (node (lf 1204357) (lf 1121531563521933528) (lf 8117234003248553295886) (lf 1204357)) (node (lf 55528357437477) (lf 126452763508766) (lf 122060286967896) (lf 55528357437477)) (node (lf 1441185969377509408) (lf 1135039055815114780) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 2072797) (lf 9298240002412830916708) (lf 2072797) (lf 2072797))) (node (node (lf 9597722763) (lf 3326229) (lf 8117261028144852451348) (lf 9597722763)) (node (lf 11611234443) (lf 1135009369739460666) (lf 11611234443) (lf 11611234443)) (node (lf 13893214411) (lf 1144052852273938462) (lf 13893214411) (lf 13893214411)) (node (lf 108203214782563847118798918) (lf 1022438071625023508) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 3422773267) (lf 3244369) (lf 120956346138646) (lf 3422773267)) (node (lf 132503030833297) (lf 1117018059967332359) (lf 132503030833297) (lf 132503030833297)) (node (lf 1712209) (lf 9371972905825460846638) (lf 1712209) (lf 1712209)) (node (lf 9224444023323630321834) (lf 1044959919126413348) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 12483518610) (lf 3408255) (lf 104464611000356) (lf 12483518610)) (node (lf 16711622837) (lf 1116988373152940060) (lf 16711622837) (lf 16711622837)) (node (lf 65426915254295) (lf 9298122895628379537484) (lf 65426915254295) (lf 65426915254295)) (node (lf 974899) (lf 1022439175968505948) (lf 974899) (lf 974899)))) (node (node (node (lf 565253) (lf 14020088513050675347548) (lf 7010456380421731205134) (lf 565253)) (node (lf 8412526040113757855876) (lf 1026915282100977708) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15369543875) (lf 963865983540641822) (lf 15369543875) (lf 15369543875)) (node (lf 14967038159) (lf 1022395190134030348) (lf 14967038159) (lf 14967038159))) (node (node (lf 81000834017446539126980612) (lf 3244321) (lf 8191183112428646236180) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 1135019264605519877) (lf 130304007577741) (lf 130304007577741)) (node (lf 114912724082829) (lf 7896125292435443646508) (lf 114912724082829) (lf 114912724082829)) (node (lf 66528037642343) (lf 1022439171270885398) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10182836931263069331460) (lf 3473755) (lf 91269800181786) (lf 10182836931263069331460)) (node (lf 1466531) (lf 1135039055815114757) (lf 1466531) (lf 1466531)) (node (lf 14027448465) (lf 7896125296833490157620) (lf 14027448465) (lf 14027448465)) (node (lf 16980484325) (lf 1022424879364341808) (lf 16980484325) (lf 16980484325))) (node (node (lf 51129505521685) (lf 95666437472284) (lf 8191291214212866113584) (lf 51129505521685)) (node (lf 1126002723126591642) (lf 963872580610506780) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 118211661586583) (lf 963883575995449422) (lf 118211661586583) (lf 118211661586583)) (node (lf 1859795) (lf 5682263784414951669772) (lf 1859795) (lf 1859795)))) (node (node (node (lf 335879) (lf 1148555360443678942) (lf 8191102044336818536462) (lf 335879)) (node (lf 8486285992611741450374) (lf 1080959577006932014) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 1144016568389681182) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 999920078052524192) (lf 15234859020) (lf 999920078052524192) (lf 999920078052524192))) (node (node (lf 96216999387275) (lf 3359023) (lf 6493947550754970746902) (lf 96216999387275)) (node (lf 91277957943850287122137102) (lf 1144027563976278094) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8707854109071898132620) (lf 9150666019036560490540) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 136904835899593) (lf 1022435873004388378) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 2214797335) (lf 3506535) (lf 118757591285786) (lf 2214797335)) (node (lf 1098979476296319140) (lf 112155286552604) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1728707) (lf 9150620987438333214772) (lf 1728707) (lf 1728707)) (node (lf 8523735087) (lf 15235219512) (lf 8523735087) (lf 8523735087))) (node (node (lf 52229017165839) (lf 8926216220) (lf 107764890763326) (lf 52229017165839)) (node (lf 1024029) (lf 1144026463994478620) (lf 1024029) (lf 1024029)) (node (lf 12691900403601495359512) (lf 9298194954321929224270) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 2072821) (lf 8559982881516640485388) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1384581) (lf 3293449) (lf 114358739402766) (lf 1384581)) (node (lf 11879653541) (lf 1116991672560844852) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 125351037190174) (lf 13490512069) (lf 13490512069)) (node (lf 107598678076773038304280612) (lf 1022439170734014478) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 5436088337) (lf 3162439) (lf 7305658333195195957270) (lf 5436088337)) (node (lf 8781505959783715618958) (lf 125351037190149) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 114912858267791) (lf 8855364992568851546158) (lf 114912858267791) (lf 114912858267791)) (node (lf 614443) (lf 1022431475360464928) (lf 614443) (lf 614443))) (node (node (lf 12416458905) (lf 3252619) (lf 8117423164328507850784) (lf 12416458905)) (node (lf 16577454247) (lf 94564040146972) (lf 16577454247) (lf 16577454247)) (node (lf 16443482309) (lf 1135009369000984634) (lf 16443482309) (lf 16443482309)) (node (lf 13577312605488510795824) (lf 1022438074980466758) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 2214846493) (lf 139646432673797) (lf 7969930297422576746566) (lf 2214846493)) (node (lf 69823216607263) (lf 125351037190172) (lf 69823216607263) (lf 69823216607263)) (node (lf 16711884953) (lf 9372062999808240975958) (lf 16711884953) (lf 16711884953)) (node (lf 17114783959) (lf 101164465455116) (lf 17114783959) (lf 17114783959)))))) (node (node (node (node (node (lf 286725) (lf 2039929) (lf 114358605185036) (lf 286725)) (node (lf 10805772432) (lf 95666437472286) (lf 8560262136579375169606) (lf 10805772432)) (node (lf 139650796044462) (lf 139646433181724) (lf 139650796044462) (lf 139650796044462)) (node (lf 104576584825608357357895706) (lf 1080990361923141722) (lf 104576584825608357357895706) (lf 104576584825608357357895706))) (node (node (lf 1384601) (lf 3260685) (lf 8560289127390813863950) (lf 1384601)) (node (lf 15637881001) (lf 1144013270325116980) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 139646433181726) (lf 14564270277) (lf 14564270277)) (node (lf 130307766132901) (lf 1022399588717477908) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 14026940559) (lf 3375437) (lf 7969822184643240591382) (lf 14026940559)) (node (lf 3288719401) (lf 138547391594586) (lf 3288719401) (lf 3288719401)) (node (lf 122609439694991) (lf 9371909855430677545006) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941707) (lf 1044959918857977888) (lf 1941707) (lf 1941707))) (node (node (lf 50029859676187) (lf 3473785) (lf 108862389141536) (lf 50029859676187)) (node (lf 1107989974287270038) (lf 1135001672419213340) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 990910679371776148) (lf 9150666026733141884986) (lf 990910679371776148) (lf 990910679371776148)) (node (lf 132506789224625) (lf 1022435876628267088) (lf 132506789224625) (lf 132506789224625)))) (node (node (node (lf 1204363) (lf 1121530463204868280) (lf 6493929531958414721038) (lf 1204363)) (node (lf 88255274414891845003001860) (lf 138547525812254) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13624729795) (lf 783720896249823262) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451415) (lf 9150666050922397696102) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 11476787339) (lf 3293463) (lf 7010483405318030360596) (lf 11476787339)) (node (lf 12550758539) (lf 963882479369502796) (lf 12550758539) (lf 12550758539)) (node (lf 927853687049044106) (lf 9297942734051098345516) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 128108608413863) (lf 1130488178931875862) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 10403111059) (lf 3424599) (lf 7010483408616565243930) (lf 10403111059)) (node (lf 1080961228892078224) (lf 1144039658604183652) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 12396716465226540220488) (lf 9150666020136072118318) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 7584194605) (lf 1022421580158320678) (lf 7584194605) (lf 7584194605))) (node (node (lf 18143888236557) (lf 98964972404743) (lf 96768163708966) (lf 18143888236557)) (node (lf 1116994424494424216) (lf 927840484519739420) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 103367511432038389123694614) (lf 1144026463994593356) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056437) (lf 15235530846) (lf 2056437) (lf 2056437)))) (node (node (node (lf 1105927) (lf 1139548161054703836) (lf 8191048001141289992206) (lf 1105927)) (node (lf 10846892702916925472774) (lf 1135001672419213317) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 56630687899719) (lf 1144009971319816222) (lf 56630687899719) (lf 56630687899719)) (node (lf 14967087321) (lf 1022407284762116108) (lf 14967087321) (lf 14967087321))) (node (node (lf 918813498284261508) (lf 3227941) (lf 8191246162823429537812) (lf 918813498284261508)) (node (lf 1062944631225090188) (lf 963883578881130574) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 130306155323589) (lf 8412679162496524402732) (lf 130306155323589) (lf 130306155323589)) (node (lf 66527500738601) (lf 1022405086678351898) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 47830836387863) (lf 3318163) (lf 101165404979226) (lf 47830836387863)) (node (lf 31339638579237) (lf 1135043453861691397) (lf 31339638579237) (lf 31339638579237)) (node (lf 14027432081) (lf 8486430114392524308532) (lf 14027432081) (lf 14027432081)) (node (lf 15906480301) (lf 1022439173015715888) (lf 15906480301) (lf 15906480301))) (node (node (lf 51129237020685) (lf 98965106622492) (lf 127555160834096) (lf 51129237020685)) (node (lf 1024059) (lf 1116994970222805020) (lf 1024059) (lf 1024059)) (node (lf 9076798002144061571270) (lf 9298122896727891165262) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389599349) (lf 8191020978444014092300) (lf 8389599349) (lf 8389599349)))) (node (node (node (lf 335889) (lf 3195139) (lf 96766553096206) (lf 335889)) (node (lf 7046766631) (lf 1144009971790233646) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 1035941170838618142) (lf 1646665) (lf 1646665)) (node (lf 1859683) (lf 1130488178395004942) (lf 1859683) (lf 1859683))) (node (node (lf 927837190414786694) (lf 3506491) (lf 8191048005539336503318) (lf 927837190414786694)) (node (lf 97318524477583) (lf 1035945570965700694) (lf 97318524477583) (lf 97318524477583)) (node (lf 44535523106831) (lf 9297969756748374245422) (lf 44535523106831) (lf 44535523106831)) (node (lf 9150666052579048063144) (lf 1044959918455324698) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 5972893717) (lf 3285391) (lf 127553684439066) (lf 5972893717)) (node (lf 12819308723) (lf 126450682544156) (lf 12819308723) (lf 12819308723)) (node (lf 14564352197) (lf 9298276004821570879540) (lf 14564352197) (lf 14564352197)) (node (lf 16175194287) (lf 1130525565012131902) (lf 16175194287) (lf 16175194287))) (node (node (lf 34636696870927) (lf 126450682527749) (lf 118760007204926) (lf 34636696870927)) (node (lf 11658900732827557789724) (lf 1080977167783411740) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 14564384921) (lf 9372062995410194464846) (lf 14564384921) (lf 14564384921)) (node (lf 8523817079) (lf 8117288045344570212364) (lf 8523817079) (lf 8523817079))))) (node (node (node (node (lf 548871) (lf 13872496543863466164280) (lf 122055186694156) (lf 548871)) (node (lf 11208532131) (lf 113258623778846) (lf 8191327260602071187536) (lf 11208532131)) (node (lf 4228325425) (lf 1135032458745249820) (lf 4228325425) (lf 4228325425)) (node (lf 68725718605901) (lf 1135039055815114842) (lf 68725718605901) (lf 68725718605901))) (node (node (lf 1138699) (lf 3244303) (lf 5903633724897170210836) (lf 1138699)) (node (lf 3154468899) (lf 1026922978548154426) (lf 3154468899) (lf 3154468899)) (node (lf 15638143177) (lf 1080990361923141662) (lf 15638143177) (lf 15638143177)) (node (lf 9003074085041039229124) (lf 1022408384810631188) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 11879587985) (lf 3490125) (lf 104463671476246) (lf 11879587985)) (node (lf 62125695688721) (lf 1035953267547095140) (lf 62125695688721) (lf 62125695688721)) (node (lf 131406606491791) (lf 1116988373153300526) (lf 131406606491791) (lf 131406606491791)) (node (lf 1958091) (lf 1022413883442593828) (lf 1958091) (lf 1958091))) (node (node (lf 50031738707979) (lf 3391869) (lf 8191345248612301635616) (lf 50031738707979)) (node (lf 1515577) (lf 918829986595848220) (lf 1515577) (lf 1515577)) (node (lf 1098999269854576788) (lf 9372080998813587701818) (lf 1098999269854576788) (lf 1098999269854576788)) (node (lf 1085498367919390896) (lf 15235416144) (lf 1085498367919390896) (lf 1085498367919390896)))) (node (node (node (lf 1597587) (lf 1007675) (lf 8117243010447808053262) (lf 1597587)) (node (lf 99517413531813) (lf 810742499852582956) (lf 99517413531813) (lf 99517413531813)) (node (lf 1613893) (lf 1035922479140667422) (lf 1613893) (lf 1613893)) (node (lf 69825364451359) (lf 9372063008604333998182) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 7453250302387237781643) (lf 3244315) (lf 8560009907512451268628) (lf 7453250302387237781643)) (node (lf 26941055082509) (lf 1026932874152804428) (lf 26941055082509) (lf 26941055082509)) (node (lf 59929625501773) (lf 9150395803058917769260) (lf 59929625501773) (lf 59929625501773)) (node (lf 9076870068535266394278) (lf 1022413882503069718) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 14161240211) (lf 3211609) (lf 8191075029336124031002) (lf 14161240211)) (node (lf 3959840803) (lf 1117019159478976517) (lf 3959840803) (lf 3959840803)) (node (lf 12396716465226540187664) (lf 9372062977818008420398) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8389501005) (lf 1022435873809694758) (lf 8389501005) (lf 8389501005))) (node (node (lf 1946378261) (lf 138547525812229) (lf 8191291208715307974694) (lf 1946378261)) (node (lf 3959775259) (lf 1035926877187244060) (lf 3959775259) (lf 3959775259)) (node (lf 135804653084887) (lf 8855473095452583051340) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056439) (lf 5460875833932270125068) (lf 2056439) (lf 2056439)))) (node (node (node (lf 581639) (lf 14093884496544902529118) (lf 7231844330904412749838) (lf 581639)) (node (lf 10847144907794593103878) (lf 810743599364210734) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 98530627489893313900199942) (lf 1116991671687872542) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 14967054497) (lf 1022421578413490188) (lf 14967054497) (lf 14967054497))) (node (node (lf 1171471) (lf 3211559) (lf 118757188632596) (lf 1171471)) (node (lf 34637904994343) (lf 1026933973664432206) (lf 34637904994343) (lf 34637904994343)) (node (lf 130306960629957) (lf 1135001672419590188) (lf 130306960629957) (lf 130306960629957)) (node (lf 136904835916005) (lf 1130494776270176282) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 10256777027746147745798) (lf 3391845) (lf 107762474844186) (lf 10256777027746147745798)) (node (lf 31339638464533) (lf 1144052852273938437) (lf 31339638464533) (lf 31339638464533)) (node (lf 8855378520966094717072) (lf 1144013269855060020) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 8523751535) (lf 11812167728) (lf 8523751535) (lf 8523751535))) (node (node (lf 18144022454287) (lf 112159246352412) (lf 8191246182614638837816) (lf 18144022454287)) (node (lf 8389091373) (lf 963882476215304220) (lf 8389091373) (lf 8389091373)) (node (lf 9076798002144061472918) (lf 1080977167783510094) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8389566517) (lf 5903633720499123699724) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 79791760605869320014184452) (lf 3514795) (lf 7674701296663068655630) (lf 79791760605869320014184452)) (node (lf 3825606697) (lf 918833288956182580) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 1144027563506122782) (lf 7047028807) (lf 7047028807)) (node (lf 1892579) (lf 1022413881966198798) (lf 1892579) (lf 1892579))) (node (node (lf 2214731791) (lf 3522881) (lf 7010483406417541988374) (lf 2214731791)) (node (lf 105015105904783) (lf 1117010364258517078) (lf 105015105904783) (lf 105015105904783)) (node (lf 100949364581849158054887438) (lf 8412553062806469427246) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (node (lf 9150666052578913616040) (lf 1022408385615937568) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10268893333) (lf 3457393) (lf 7674638256163890004000) (lf 10268893333)) (node (lf 12819308695) (lf 139646432690204) (lf 12819308695) (lf 12819308695)) (node (lf 14161584277) (lf 927843783860142138) (lf 14161584277) (lf 14161584277)) (node (lf 17114718415) (lf 1022425980218163268) (lf 17114718415) (lf 17114718415))) (node (node (lf 52228882882575) (lf 131950321729564) (lf 7674737355146901635140) (lf 52228882882575)) (node (lf 8523341883) (lf 117653784674332) (lf 8523341883) (lf 8523341883)) (node (lf 136903762043033) (lf 1135024762163773526) (lf 136903762043033) (lf 136903762043033)) (node (lf 8523800663) (lf 8560027917512914272268) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 548883) (lf 136905775325369) (lf 5903624714399380570126) (lf 548883)) (node (lf 8338730055520019054755) (lf 9060433950) (lf 122059750096976) (lf 8338730055520019054755)) (node (lf 466977) (lf 1135033558256893980) (lf 466977) (lf 466977)) (node (lf 1567303803656044572) (lf 1144052852273938522) (lf 1567303803656044572) (lf 1567303803656044572))) (node (node (lf 1812062219) (lf 3195157) (lf 82473304375316) (lf 1812062219)) (node (lf 11745468587) (lf 1116994971095728186) (lf 11745468587) (lf 11745468587)) (node (lf 6107553867) (lf 1135039055815114782) (lf 6107553867) (lf 6107553867)) (node (lf 9003074083391570215076) (lf 1022425976996937748) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1543675923) (lf 3490127) (lf 114359276273686) (lf 1543675923)) (node (lf 132503030849709) (lf 1080989263955099748) (lf 132503030849709) (lf 132503030849709)) (node (lf 8781650092566125297806) (lf 8855464071760653877294) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056395) (lf 1022435873675477028) (lf 2056395) (lf 2056395))) (node (node (lf 85232590957989897477251082) (lf 3506557) (lf 122056528871456) (lf 85232590957989897477251082)) (node (lf 11511308765289616048152) (lf 1026916379263352860) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 52232775720983) (lf 9371873843126332932172) (lf 52232775720983) (lf 52232775720983)) (node (lf 958547) (lf 1044959922616074328) (lf 958547) (lf 958547)))) (node (node (node (lf 106501) (lf 2072701) (lf 5903651735997144842254) (lf 106501)) (node (lf 8412490009117514285188) (lf 963864887183458348) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 11953940561512800755716) (lf 837765192095219742) (lf 11953940561512800755716) (lf 11953940561512800755716)) (node (lf 69825364353055) (lf 9372081028500401651824) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 42334217805837) (lf 3522847) (lf 8117360107336654782484) (lf 42334217805837)) (node (lf 97318390292621) (lf 1080976069681348684) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 8486340038001930223660) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 62129454243941) (lf 1022431474689376278) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 83417800140907063963435012) (lf 3359067) (lf 90170288537626) (lf 83417800140907063963435012)) (node (lf 12148170915) (lf 1135033558995271782) (lf 12148170915) (lf 12148170915)) (node (lf 14027448521) (lf 8855274923874838855732) (lf 14027448521) (lf 14027448521)) (node (lf 16980517101) (lf 15235072038) (lf 16980517101) (lf 16980517101))) (node (node (lf 6241361947) (lf 9059942428) (lf 107763951239216) (lf 6241361947)) (node (lf 105015911211163) (lf 1144013269854748700) (lf 105015911211163) (lf 105015911211163)) (node (lf 135804250415255) (lf 9372026965513663807564) (lf 135804250415255) (lf 135804250415255)) (node (lf 2056419) (lf 7674485122781442850828) (lf 2056419) (lf 2056419)))) (node (node (node (lf 1630343) (lf 115457101795695841518534718) (lf 8560009904213916385294) (lf 1630343)) (node (lf 127005338427555) (lf 963865986829303854) (lf 127005338427555) (lf 127005338427555)) (node (lf 118211393167559) (lf 1080966172666970142) (lf 118211393167559) (lf 118211393167559)) (node (lf 14832771233) (lf 1022438071088152588) (lf 14832771233) (lf 14832771233))) (node (node (lf 81604190059559036492267526) (lf 3326247) (lf 122055723565076) (lf 81604190059559036492267526)) (node (lf 91276186993368266130636814) (lf 1135020364117164037) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 8707854109071898132676) (lf 9298185928430976794668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 132506789404873) (lf 1130507970409906202) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 963853893275631750) (lf 3408231) (lf 8191291202118238208026) (lf 963853893275631750)) (node (lf 99517816152213) (lf 95660598870044) (lf 99517816152213) (lf 99517816152213)) (node (lf 6107586627) (lf 9298185932829023305780) (lf 6107586627) (lf 6107586627)) (node (lf 7449927759) (lf 1022435875017654328) (lf 7449927759) (lf 7449927759))) (node (node (lf 34636831121431) (lf 117656670355484) (lf 120958627840056) (lf 34636831121431)) (node (lf 1024053) (lf 1080976068271767580) (lf 1024053) (lf 1024053)) (node (lf 66526426882073) (lf 8855464089352839921742) (lf 66526426882073) (lf 66526426882073)) (node (lf 2040053) (lf 5903651734897633214476) (lf 2040053) (lf 2040053)))) (node (node (node (lf 1646727) (lf 3211529) (lf 107761669537806) (lf 1646727)) (node (lf 11879653543) (lf 1026919677798285319) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 1080981565829988382) (lf 5973352521) (lf 5973352521)) (node (lf 57731139018789) (lf 1022431474152505358) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 3288473613) (lf 3260741) (lf 8191075027137100775446) (lf 3288473613)) (node (lf 8781505959783715651750) (lf 1144031961552699397) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 122609573945547) (lf 9298077843139431333934) (lf 122609573945547) (lf 122609573945547)) (node (lf 909387) (lf 1130507970812559392) (lf 909387) (lf 909387))) (node (node (lf 10805780629) (lf 3391859) (lf 8191183119025716002848) (lf 10805780629)) (node (lf 12819259543) (lf 918828887084204060) (lf 12819259543) (lf 12819259543)) (node (lf 16443449541) (lf 9298122885732774887482) (lf 16443449541) (lf 16443449541)) (node (lf 62129454063665) (lf 16845930564) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 86441664369572614550798350) (lf 136347495137287) (lf 120959433146436) (lf 86441664369572614550798350)) (node (lf 34638576082975) (lf 1117010363385823260) (lf 34638576082975) (lf 34638576082975)) (node (lf 16711885001) (lf 9298239994716249522262) (lf 16711885001) (lf 16711885001)) (node (lf 16712130775) (lf 8117360102938608271372) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 1597573) (lf 1121531563521933496) (lf 8191020979543525720078) (lf 1597573)) (node (lf 55528894308389) (lf 136348368306206) (lf 127557845188696) (lf 55528894308389)) (node (lf 1597507) (lf 1144046255204073500) (lf 1597507) (lf 1597507)) (node (lf 16980353229) (lf 9372026978707803340900) (lf 16980353229) (lf 16980353229))) (node (node (lf 10403029131) (lf 3162391) (lf 8191048004439824875540) (lf 10403029131)) (node (lf 11745452195) (lf 1144016568860000314) (lf 11745452195) (lf 11745452195)) (node (lf 13758980291) (lf 7527055302971760164908) (lf 13758980291) (lf 13758980291)) (node (lf 108203214782563847118798886) (lf 1022439171136667668) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 10134659219) (lf 3260753) (lf 8560289131788860375062) (lf 10134659219)) (node (lf 797232803100295312) (lf 1135032458745249797) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 62127843434573) (lf 8855473078959908634670) (lf 62127843434573) (lf 62127843434573)) (node (lf 1941613) (lf 15235055652) (lf 1941613) (lf 1941613))) (node (node (lf 12483518602) (lf 3441023) (lf 107763145932836) (lf 12483518602)) (node (lf 16711622825) (lf 1135002771930857500) (lf 16711622825) (lf 16711622825)) (node (lf 52232641470535) (lf 9371909871923351961676) (lf 52232641470535) (lf 52232641470535)) (node (lf 811091) (lf 1044959922884509788) (lf 811091) (lf 811091)))) (node (node (node (lf 1155205) (lf 1139548161054703836) (lf 7231817309306648477710) (lf 1155205)) (node (lf 1368103) (lf 1035922479140667397) (lf 1368103) (lf 1368103)) (node (lf 13758963909) (lf 95663551791134) (lf 13758963909) (lf 13758963909)) (node (lf 17114587351) (lf 1022398488668962828) (lf 17114587351) (lf 17114587351))) (node (node (lf 81000834017453136398098436) (lf 3277089) (lf 101165002326036) (lf 81000834017453136398098436)) (node (lf 792728653582860428) (lf 1135019265209892940) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 121509793849541) (lf 8412634126500250615852) (lf 121509793849541) (lf 121509793849541)) (node (lf 62129454243913) (lf 1130525562327777302) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 12147925139) (lf 3490139) (lf 7010555466210603302938) (lf 12147925139)) (node (lf 1466515) (lf 1135039056419192944) (lf 1466515) (lf 1466515)) (node (lf 132505178595473) (lf 918833286070501428) (lf 132505178595473) (lf 132505178595473)) (node (lf 15906676941) (lf 1022425978875985968) (lf 15906676941) (lf 15906676941))) (node (node (lf 2214830093) (lf 95666571690012) (lf 114361021104176) (lf 2214830093)) (node (lf 9224227823600260169882) (lf 102260621656092) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 135804653068487) (lf 8412679181188222074958) (lf 135804653068487) (lf 135804653068487)) (node (lf 1859763) (lf 5903624713299868942348) (lf 1859763) (lf 1859763)))) (node (node (node (lf 598023) (lf 1148555360443678910) (lf 91268994875406) (lf 598023)) (node (lf 1384489) (lf 1116988373152940039) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 112156226453534) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 122060556402848) (lf 16845471756) (lf 122060556402848) (lf 122060556402848))) (node (node (lf 113811198713999) (lf 3457327) (lf 7010456384819777716246) (lf 113811198713999)) (node (lf 91277957943849737030778894) (lf 117656670388310) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 8707854107422429315212) (lf 9298239971626505338924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 136904835899561) (lf 1022438072027676698) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3825410071) (lf 3359083) (lf 8191345245313766752282) (lf 3825410071)) (node (lf 1098979476296319124) (lf 113254932398108) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1728659) (lf 9371981916323250487348) (lf 1728659) (lf 1728659)) (node (lf 7449731119) (lf 16845832248) (lf 7449731119) (lf 7449731119))) (node (node (lf 52231030448159) (lf 6040027143) (lf 8191246185913173721150) (lf 52231030448159)) (node (lf 3557138461) (lf 963883575726948380) (lf 3557138461) (lf 3557138461)) (node (lf 1549304248486395928) (lf 9371981930616901648462) (lf 1549304248486395928) (lf 1549304248486395928)) (node (lf 16980549813) (lf 84671790792716) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1646725) (lf 3326217) (lf 8191327224318187470862) (lf 1646725)) (node (lf 12416524453) (lf 1116991671687872519) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 126450683035678) (lf 14027399367) (lf 14027399367)) (node (lf 107598382910851810972958756) (lf 1130525561790906382) (lf 107598382910851810972958756) (lf 107598382910851810972958756))) (node (node (lf 5436219409) (lf 3227975) (lf 7010555464011580047382) (lf 5436219409)) (node (lf 8781505959233624260750) (lf 125353251864666) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 131406606508239) (lf 9298086850338686091310) (lf 131406606508239) (lf 131406606508239)) (node (lf 109412288176133264657432618) (lf 1022435873407041568) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 14563942553) (lf 3375481) (lf 8191210140623480274976) (lf 14563942553)) (node (lf 16577454231) (lf 1026915279751708700) (lf 16577454231) (lf 16577454231)) (node (lf 14832672917) (lf 1144016568389943354) (lf 14832672917) (lf 14832672917)) (node (lf 13577312605488242360368) (lf 1022439174492110918) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 2214846489) (lf 139646903238684) (lf 8191291226307494019142) (lf 2214846489)) (node (lf 12819325103) (lf 126450683035676) (lf 12819325103) (lf 12819325103)) (node (lf 52233044189211) (lf 9372081014206750490710) (lf 52233044189211) (lf 52233044189211)) (node (lf 2089207) (lf 8117423153333391573004) (lf 2089207) (lf 2089207)))))) (node (node (node (node (node (lf 548869) (lf 66528306077785) (lf 118756651761676) (lf 548869)) (node (lf 2617548835) (lf 98964972404766) (lf 120959567364166) (lf 2617548835)) (node (lf 516153) (lf 1035953265466703900) (lf 516153) (lf 516153)) (node (lf 104576584816600607743361050) (lf 1135033558256894042) (lf 104576584816600607743361050) (lf 104576584816600607743361050))) (node (node (lf 1646745) (lf 3326221) (lf 122055320911886) (lf 1646745)) (node (lf 1400875) (lf 1144013270459334708) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 1035953265466703902) (lf 15638012101) (lf 15638012101)) (node (lf 134705812644005) (lf 1022401787740766228) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 10805715085) (lf 3391821) (lf 8191183113528157863958) (lf 10805715085)) (node (lf 62125695688745) (lf 138547525812314) (lf 62125695688745) (lf 62125695688745)) (node (lf 131406606491847) (lf 1026916379263713326) (lf 131406606491847) (lf 131406606491847)) (node (lf 1941675) (lf 15235022880) (lf 1941675) (lf 1941675))) (node (node (lf 50031738724379) (lf 3187075) (lf 8191291205416773091360) (lf 50031738724379)) (node (lf 1107986675349635222) (lf 1144008871808172060) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 1098999269854691476) (lf 9298239979323086733370) (lf 1098999269854691476) (lf 1098999269854691476)) (node (lf 1085498367919587536) (lf 1022438075651555408) (lf 1085498367919587536) (lf 1085498367919587536)))) (node (node (node (lf 1335435) (lf 1024123) (lf 7010438366023221690382) (lf 1335435)) (node (lf 99517413499043) (lf 139646903238686) (lf 99517413499043) (lf 99517413499043)) (node (lf 14161600707) (lf 963864884028997662) (lf 14161600707) (lf 14161600707)) (node (lf 52232909938719) (lf 9298240003512342544486) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 13624270987) (lf 3326231) (lf 7969714097152671875092) (lf 13624270987)) (node (lf 1417261) (lf 963882479503720524) (lf 1417261) (lf 1417261)) (node (lf 1679437) (lf 9371729710346070769708) (lf 1679437) (lf 1679437)) (node (lf 131407143297191) (lf 1022405086409916438) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 12013723795) (lf 3473751) (lf 7231844337501482516506) (lf 12013723795)) (node (lf 1466419) (lf 1144039658738401380) (lf 1466419) (lf 1466419)) (node (lf 12396576851988690042896) (lf 9298239972726016966702) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8389501029) (lf 1022424878693253158) (lf 8389501029) (lf 8389501029))) (node (node (lf 2214830107) (lf 125353386082309) (lf 101166210285606) (lf 2214830107)) (node (lf 1531963) (lf 963869282075574300) (lf 1531963) (lf 1531963)) (node (lf 122610110882003) (lf 8486529206778466173004) (lf 122610110882003) (lf 122610110882003)) (node (lf 2007267) (lf 16846143582) (lf 2007267) (lf 2007267)))) (node (node (node (lf 122887) (lf 2089087) (lf 84671925010446) (lf 122887)) (node (lf 88859811084653856798556166) (lf 1135001673023848492) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 47834057990211) (lf 963869282075574302) (lf 47834057990211) (lf 47834057990211)) (node (lf 14967087313) (lf 1022408384273760268) (lf 14967087313) (lf 14967087313))) (node (node (lf 7527046280383705464964) (lf 3260709) (lf 108861583835156) (lf 7527046280383705464964)) (node (lf 1062946280693858444) (lf 963883579015348302) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 114912724033677) (lf 9371909854331165917228) (lf 114912724033677) (lf 114912724033677)) (node (lf 66528037642313) (lf 1130491477735243802) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 47830836371475) (lf 3342687) (lf 8191210137324945391642) (lf 47830836371475)) (node (lf 3557187605) (lf 1135043454465704056) (lf 3557187605) (lf 3557187605)) (node (lf 132505178579089) (lf 963869282344288308) (lf 132505178579089) (lf 132505178579089)) (node (lf 9298240007367613317292) (lf 1044959919931719728) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 6241361941) (lf 102258473926661) (lf 104465953177656) (lf 6241361941)) (node (lf 3959857181) (lf 1135009369000722460) (lf 3959857181) (lf 3959857181)) (node (lf 8191327264458147414166) (lf 9371909873022863589454) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8121131109) (lf 8559955859918876213260) (lf 8121131109) (lf 8121131109)))) (node (node (node (lf 598033) (lf 3227907) (lf 101164599672846) (lf 598033)) (node (lf 3288670245) (lf 1144009971924451374) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 1080977167783411742) (lf 4899528773) (lf 4899528773)) (node (lf 827491) (lf 1022405085873045518) (lf 827491) (lf 827491))) (node (node (lf 927837190347636870) (lf 3522875) (lf 8559982887014198624278) (lf 927837190347636870)) (node (lf 105015240155279) (lf 1035945571099918422) (lf 105015240155279) (lf 105015240155279)) (node (lf 52232238784527) (lf 9371756733043346669614) (lf 52232238784527) (lf 52232238784527)) (node (lf 8855486620552901755048) (lf 15234973722) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 3825475609) (lf 3375473) (lf 90170691190816) (lf 3825475609)) (node (lf 12416606375) (lf 131948911771676) (lf 12416606375) (lf 12416606375)) (node (lf 14564352149) (lf 9372062981116543303732) (lf 14564352149) (lf 14564352149)) (node (lf 17114718439) (lf 1044959920871243838) (lf 17114718439) (lf 17114718439))) (node (node (lf 52228882915343) (lf 126450682527751) (lf 120959030493246) (lf 52228882915343)) (node (lf 1564735) (lf 1117005965339246620) (lf 1564735) (lf 1564735)) (node (lf 14564384969) (lf 9372081009808703979598) (lf 14564384969) (lf 14564384969)) (node (lf 8121147495) (lf 8191075021639542636556) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 155659) (lf 13872496543863466033208) (lf 127552744914956) (lf 155659)) (node (lf 11476967587) (lf 117656670355486) (lf 8560262142076933308496) (lf 11476967587)) (node (lf 4228325409) (lf 1144039658134208540) (lf 4228325409) (lf 4228325409)) (node (lf 51133398229021) (lf 1144046255204073562) (lf 51133398229021) (lf 51133398229021))) (node (node (lf 1006739467) (lf 3260687) (lf 6789077440436839301140) (lf 1006739467)) (node (lf 3959808043) (lf 1026922978682372154) (lf 3959808043) (lf 3959808043)) (node (lf 1663051) (lf 1117019159478976542) (lf 1663051) (lf 1663051)) (node (lf 9003074085041039229092) (lf 1022413882368851988) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 14027071633) (lf 3408207) (lf 107762206408726) (lf 14027071633)) (node (lf 7583703085) (lf 1035953267681312868) (lf 7583703085) (lf 7583703085)) (node (lf 8781650092566125297862) (lf 1135002771931217966) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958059) (lf 1022418281489170468) (lf 1958059) (lf 1958059))) (node (node (lf 85231410240267290920763402) (lf 3416479) (lf 8560280130087163756576) (lf 85231410240267290920763402)) (node (lf 8120639541) (lf 927837185984806940) (lf 8120639541) (lf 8120639541)) (node (lf 1761367) (lf 7896134317226884448332) (lf 1761367) (lf 1761367)) (node (lf 1085498367650955440) (lf 16846028880) (lf 1085498367650955440) (lf 1085498367650955440)))) (node (node (node (lf 1597603) (lf 2072827) (lf 8191029986742780477454) (lf 1597603)) (node (lf 125905692598437) (lf 837764097751072812) (lf 125905692598437) (lf 125905692598437)) (node (lf 55530505150531) (lf 1080958476085461022) (lf 55530505150531) (lf 55530505150531)) (node (lf 69825364418639) (lf 9372081023002843512934) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 1155085) (lf 3277083) (lf 87970862596116) (lf 1155085)) (node (lf 3288702989) (lf 1026932874287022156) (lf 3288702989) (lf 3288702989)) (node (lf 51132727140365) (lf 9297969755648862617644) (lf 51132727140365) (lf 51132727140365)) (node (lf 9076843046387410583718) (lf 1022418280549646358) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 7748434236364146507923) (lf 3227993) (lf 8560009910810986151962) (lf 7748434236364146507923)) (node (lf 3959840787) (lf 1117019159478976519) (lf 3959840787) (lf 3959840787)) (node (lf 12396716465226405969936) (lf 9372080992216517935150) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 8389500973) (lf 1022438072832983078) (lf 8389500973) (lf 8389500973))) (node (node (lf 51129237069845) (lf 139646903238663) (lf 8191183127821809025072) (lf 51129237069845)) (node (lf 34638576115739) (lf 1080962874132037660) (lf 34638576115739) (lf 34638576115739)) (node (lf 122610110881943) (lf 9150621000632472748108) (lf 122610110881943) (lf 122610110881943)) (node (lf 2023651) (lf 5903597691702104670220) (lf 2023651) (lf 2023651)))) (node (node (node (lf 1171591) (lf 14093884496544902529086) (lf 7674566188674247294990) (lf 1171591)) (node (lf 127005338443943) (lf 837765197128482862) (lf 127005338443943) (lf 127005338443943)) (node (lf 98531217785703672605851654) (lf 1135006070465789982) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 14966988961) (lf 1022425976460066828) (lf 14966988961) (lf 14966988961))) (node (node (lf 25840603766799) (lf 3227943) (lf 8191345242015231868948) (lf 25840603766799)) (node (lf 26941189316623) (lf 1026933973798649934) (lf 26941189316623) (lf 26941189316623)) (node (lf 121509793800333) (lf 1144008871808548908) (lf 121509793800333) (lf 121509793800333)) (node (lf 128108608659657) (lf 1022413882771505178) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 118207768879251) (lf 3424613) (lf 7674737332057157451802) (lf 118207768879251)) (node (lf 3557072917) (lf 1144052852743716988) (lf 3557072917) (lf 3557072917)) (node (lf 1728595) (lf 8486529193584326639668) (lf 1728595) (lf 1728595)) (node (lf 7584211023) (lf 16845766704) (lf 7584211023) (lf 7584211023))) (node (node (lf 34636831121435) (lf 113254932381701) (lf 8191291218610912624696) (lf 34636831121435)) (node (lf 8389091357) (lf 112156226453532) (lf 8389091357) (lf 8389091357)) (node (lf 9076798001593970114710) (lf 1117005965339344974) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7852564533) (lf 8117243009348296425484) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1187975) (lf 3547567) (lf 8117423154432903200782) (lf 1187975)) (node (lf 7046832169) (lf 927840488345157684) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 117653784674334) (lf 5436416069) (lf 5436416069)) (node (lf 1859779) (lf 1022418280012775438) (lf 1859779) (lf 1859779))) (node (node (lf 3288473615) (lf 3547567) (lf 7231844335302459260950) (lf 3288473615)) (node (lf 105015105872015) (lf 1135024762163740677) (lf 105015105872015) (lf 105015105872015)) (node (lf 100949364644900102929465358) (lf 9297996778346138517550) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 909421) (lf 1022413883174158368) (lf 909421) (lf 909421))) (node (node (lf 10805780631) (lf 3482023) (lf 8117360113933724549152) (lf 10805780631)) (node (lf 16577454265) (lf 783720896249823260) (lf 16577454265) (lf 16577454265)) (node (lf 14832836805) (lf 8855364999165921312826) (lf 14832836805) (lf 14832836805)) (node (lf 17114718383) (lf 1022431477776384068) (lf 17114718383) (lf 17114718383))) (node (node (lf 52231030431767) (lf 131948911755271) (lf 108864805060676) (lf 52231030431767)) (node (lf 4228243487) (lf 1026938369496236060) (lf 4228243487) (lf 4228243487)) (node (lf 1777865) (lf 1144031961552732246) (lf 1777865) (lf 1777865)) (node (lf 7986798679) (lf 90169349013516) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 77978150488493595035746308) (lf 136905641238713) (lf 6124985643284297842702) (lf 77978150488493595035746308)) (node (lf 1351717) (lf 125351036698629) (lf 127557308317776) (lf 1351717)) (node (lf 401441) (lf 1144040757645852700) (lf 401441) (lf 401441)) (node (lf 1567320846287601692) (lf 9298194966416557129828) (lf 1567320846287601692) (lf 1567320846287601692))) (node (node (lf 2885902347) (lf 3227925) (lf 5903651739295679725588) (lf 2885902347)) (node (lf 11611234467) (lf 1135009369000722437) (lf 11611234467) (lf 11611234467)) (node (lf 6107521091) (lf 1144046255204073502) (lf 6107521091) (lf 6107521091)) (node (lf 1892455) (lf 1022431474555158548) (lf 1892455) (lf 1892455))) (node (node (lf 1812111379) (lf 3178833) (lf 118757322850326) (lf 1812111379)) (node (lf 132503030849681) (lf 1117018059967332357) (lf 132503030849681) (lf 132503030849681)) (node (lf 8781650092566125265038) (lf 9150611976940543574062) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056363) (lf 1022438072698765348) (lf 2056363) (lf 2056363))) (node (node (lf 102264984453258) (lf 3359103) (lf 127554087092256) (lf 102264984453258)) (node (lf 12416622761) (lf 1035923578652311580) (lf 12416622761) (lf 12416622761)) (node (lf 65426915254343) (lf 8486466156383682871372) (lf 65426915254343) (lf 65426915254343)) (node (lf 958515) (lf 15235481688) (lf 958515) (lf 958515)))) (node (node (node (lf 172037) (lf 8389566557) (lf 6125012664882062114830) (lf 172037)) (node (lf 8412526037914533249156) (lf 94566926204972) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13758931139) (lf 918829986595848222) (lf 13758931139) (lf 13758931139)) (node (lf 12913148743045081579550) (lf 9372081032898448162936) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 80999653353768227677749252) (lf 3178785) (lf 8191147083631627206676) (lf 80999653353768227677749252)) (node (lf 95119232770189) (lf 1117004866700378188) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114947084) (lf 9297996777246626889772) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 66527500755045) (lf 1022435872735952918) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 10182728842672787832836) (lf 3391835) (lf 7010510430214329516058) (lf 10182728842672787832836)) (node (lf 12148170899) (lf 1144040758115811430) (lf 12148170899) (lf 12148170899)) (node (lf 132505178595529) (lf 9150422829054728552500) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175177933) (lf 16845684774) (lf 16175177933) (lf 16175177933))) (node (node (lf 18143888187405) (lf 94560953008133) (lf 8191246178216592326704) (lf 18143888187405)) (node (lf 1126004372998078634) (lf 918836583665713180) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 122609976631495) (lf 9298276018015710412876) (lf 122609976631495) (lf 122609976631495)) (node (lf 2056403) (lf 8117206980551277395980) (lf 2056403) (lf 2056403)))) (node (node (node (lf 139271) (lf 140204310257855) (lf 87970459942926) (lf 139271)) (node (lf 15503515811) (lf 95663551791109) (lf 15503515811) (lf 15503515811)) (node (lf 118211393151171) (lf 1116994970222805022) (lf 118211393151171) (lf 118211393151171)) (node (lf 14564335777) (lf 1022439170599796748) (lf 14564335777) (lf 14564335777))) (node (node (lf 81605370651179753903570950) (lf 3162411) (lf 127553281785876) (lf 81605370651179753903570950)) (node (lf 91277957943850287122169894) (lf 1135020364855738446) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 8117504253868195217548) (lf 9371972904725949218860) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 132506789404841) (lf 1022425977399590938) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1253401) (lf 3424615) (lf 114359544709146) (lf 1253401)) (node (lf 101716973625493) (lf 98959536406556) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107586579) (lf 9371972909123995729972) (lf 6107586579) (lf 6107586579)) (node (lf 7449927727) (lf 1022438074040942648) (lf 7449927727) (lf 7449927727))) (node (node (lf 52229017165847) (lf 117656804573212) (lf 122058139484216) (lf 52229017165847)) (node (lf 368669) (lf 1117004865827602460) (lf 368669) (lf 368669)) (node (lf 1549287205854838808) (lf 8855473096552094679118) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 16712114357) (lf 8117261023746805940236) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 1187973) (lf 3227913) (lf 8191246159524894654478) (lf 1187973)) (node (lf 12416524455) (lf 1035926877187244037) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 1135024762163740702) (lf 7047094345) (lf 7047094345)) (node (lf 64328208785445) (lf 1022435872199081998) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 5435957261) (lf 3293509) (lf 8560009908611962896406) (lf 5435957261)) (node (lf 8781442908838841073806) (lf 1144031962022789206) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 122609573945543) (lf 9371864819434403758126) (lf 122609573945543) (lf 122609573945543)) (node (lf 909355) (lf 1022424878290599968) (lf 909355) (lf 909355))) (node (node (lf 12416393365) (lf 3424627) (lf 101165807632416) (lf 12416393365)) (node (lf 12013854871) (lf 927836086473162780) (lf 12013854871) (lf 12013854871)) (node (lf 14564237461) (lf 1080966172667232314) (lf 14564237461) (lf 14564237461)) (node (lf 13577312605488510992464) (lf 1022431477910601798) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 86441664369572064459407374) (lf 138546786828293) (lf 122058944790596) (lf 86441664369572064459407374)) (node (lf 69823216705583) (lf 1135024762163740700) (lf 69823216705583) (lf 69823216705583)) (node (lf 16711884953) (lf 9372026971011221946454) (lf 16711884953) (lf 16711884953)) (node (lf 2040055) (lf 96766418878476) (lf 2040055) (lf 2040055))))) (node (node (node (node (lf 1138823) (lf 1121531563521802424) (lf 81373390077966) (lf 1138823)) (node (lf 55528894341157) (lf 138546786844677) (lf 122060555403356) (lf 55528894341157)) (node (lf 4765294659) (lf 1135043453861691420) (lf 4765294659) (lf 4765294659)) (node (lf 16980353229) (lf 9298276031209849946212) (lf 16980353229) (lf 16980353229))) (node (node (lf 11476770955) (lf 3211543) (lf 8559982885914686996500) (lf 11476770955)) (node (lf 12550791339) (lf 927853678659469317) (lf 12550791339) (lf 12550791339)) (node (lf 13758980235) (lf 783720899202629676) (lf 13758980235) (lf 13758980235)) (node (lf 108203214782563297027211302) (lf 1044959918052671508) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 10403094675) (lf 3342673) (lf 122055857782806) (lf 10403094675)) (node (lf 1080961229026328744) (lf 1135032459349426276) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 62127843434513) (lf 9150620984139798331438) (lf 62127843434513) (lf 62127843434513)) (node (lf 7584194661) (lf 16845668388) (lf 7584194661) (lf 7584194661))) (node (node (lf 102264984453258) (lf 3473791) (lf 122056797306916) (lf 102264984453258)) (node (lf 16711622809) (lf 1144009971319816220) (lf 16711622809) (lf 16711622809)) (node (lf 52232641372183) (lf 1080976068271882316) (lf 52232641372183) (lf 52232641372183)) (node (lf 679987) (lf 15235514460) (lf 679987) (lf 679987)))) (node (node (node (lf 1220741) (lf 139105000128748) (lf 7674539167076483022862) (lf 1220741)) (node (lf 25841275035683) (lf 1035922481221517356) (lf 25841275035683) (lf 25841275035683)) (node (lf 15369609413) (lf 1035923578652311582) (lf 15369609413) (lf 15369609413)) (node (lf 17114587343) (lf 1022399588180606988) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552835723) (lf 3326241) (lf 8117423157731438084116) (lf 112711552835723)) (node (lf 1062946280693907620) (lf 1135019264605519879) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 112713566560397) (lf 9298077842039919706156) (lf 112713566560397) (lf 112713566560397)) (node (lf 66527500754985) (lf 1044959918186889238) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 12147957909) (lf 3539291) (lf 8117360110635189665818) (lf 12147957909)) (node (lf 12550824099) (lf 1135039055815114759) (lf 12550824099) (lf 12550824099)) (node (lf 14027432137) (lf 9150503893848021368884) (lf 14027432137) (lf 14027432137)) (node (lf 15906676909) (lf 1022431476434206768) (lf 15906676909) (lf 15906676909))) (node (node (lf 51129505521677) (lf 98959536390149) (lf 118759067680816) (lf 51129505521677)) (node (lf 483381) (lf 1026922976333217820) (lf 483381) (lf 483381)) (node (lf 122609976533143) (lf 8486466157483194499150) (lf 122609976533143) (lf 122609976533143)) (node (lf 1728691) (lf 6493920523659648335884) (lf 1728691) (lf 1728691)))) (node (node (node (lf 335877) (lf 1148555360443547838) (lf 7010555459613533536270) (lf 335877)) (node (lf 2751782949) (lf 1135002771930857477) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 1135019264605519902) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 122060556337312) (lf 1022398488803180558) (lf 122060556337312) (lf 122060556337312))) (node (node (lf 783705509597364358) (lf 3326265) (lf 7231817313704694988822) (lf 783705509597364358)) (node (lf 105015240155307) (lf 117656804606038) (lf 105015240155307) (lf 105015240155307)) (node (lf 8707854109071898083468) (lf 9372026947921477763116) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 136905372803273) (lf 1130524463084568602) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 5972893719) (lf 3391851) (lf 120956614574106) (lf 5972893719)) (node (lf 9002839869819446395028) (lf 117653515780124) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430134467) (lf 9150666023434607001652) (lf 14430134467) (lf 14430134467)) (node (lf 16175194343) (lf 1022431477373730878) (lf 16175194343) (lf 16175194343))) (node (node (lf 17044242358287) (lf 125351036682245) (lf 108864402407486) (lf 17044242358287)) (node (lf 8389042221) (lf 113255738097692) (lf 8389042221) (lf 8389042221)) (node (lf 1777879) (lf 9150666037728258162766) (lf 1777879) (lf 1777879)) (node (lf 2007269) (lf 6493974566855176880140) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1253521) (lf 3178765) (lf 118756785979406) (lf 1253521)) (node (lf 15637749925) (lf 1135006070465789957) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 131948912263198) (lf 14564270279) (lf 14564270279)) (node (lf 107598678058756990325784612) (lf 1044959917650018318) (lf 107598678058756990325784612) (lf 107598678058756990325784612))) (node (node (lf 9731956877) (lf 3260743) (lf 8191147084731138834454) (lf 9731956877)) (node (lf 1450033) (lf 131950321729626) (lf 1450033) (lf 1450033)) (node (lf 122609573945487) (lf 9371873826633658515502) (lf 122609573945487) (lf 122609573945487)) (node (lf 1958125) (lf 1022438072430329888) (lf 1958125) (lf 1958125))) (node (node (lf 14564139161) (lf 3408249) (lf 104464342564896) (lf 14564139161)) (node (lf 16577257623) (lf 1035922479140667420) (lf 16577257623) (lf 16577257623)) (node (lf 16443482261) (lf 8855464078357723643962) (lf 16443482261) (lf 16443482261)) (node (lf 13577312604388730732592) (lf 1044959921408114758) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 2214846481) (lf 139647037456412) (lf 8560226107782356140102) (lf 2214846481)) (node (lf 17114325179) (lf 131948912263196) (lf 17114325179) (lf 17114325179)) (node (lf 51133398278171) (lf 1035953265466703962) (lf 51133398278171) (lf 51133398278171)) (node (lf 16577781975) (lf 104463000387596) (lf 16577781975) (lf 16577781975)))))))
set_option maxRecDepth 524288 in
private def p39228 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e226c0c7ad0e161e9436f87871643122440d4a8fa6be1c5c385883326c61e345478d81163e2c84045810b05864d82547c8331e9e0f1420b8a8f151a3c249b2c10f01154d8e9af883326c60f641e28cb3151e2a349a85363a6be20cc6c08b1f1642022c18d936187823352567d35f0f5a1e9440e86e10dbe3d7420a84131e123d3c3c28acea6bf1eb441987a5269e4d7c40f8f5d02fa1054784535f8db20e8c9af8d81077e35529afc3a30db234ce1ea83c51a654d3e3d687a5103605fc40e4acf8e2a1c2c3c68f8f269e04340459269009e3e0c2898e8309ca2b3a9aec5f7103d4d6e31286291b79230e4618874a6b31edc3d28586a52b01b494a8930a6af01b42979353a6a621da9aac92f26a725ec48d53518636022a43cc06d10f2259449885dca69f3e3c38a8043007a13647ba8e5d09562ab2462c97b11892c9e5928b2701154d36082808aa69705fc045419d8bc617220cdc19d004a066a9a4c6291b894d1e31d84590bd6171c0b786608b1b0e2c1c1812502e205522c2c5850f5216329a2c4270842160a973c8310ede4b9a9a1c8310ff21d9c42e52a3905e4a8a492c98312494d064a48914a67f47dc33a919ea45f1d3431287ed245d4cf60bf82812677044404548e791de239a98cc7030dfe4c624acc96f12b14ce63bc82ff05e94aae33492aaa5b70a7c419833925b54cde3f5875310994cd612c82f6a667040c070533188961a6a967c997259d4cbe3d5833f0b0610dc018532d8d6a1de2995c28107494ca62df838aa64f14cc289532589361352991c48701154c8645b88a9930e22a298fd29500d94c7613f86eaa63715442d153058bbe4c1298cc7fd10b54c5e39b878690e31d3443853158e9a2132989c7650f1925864b086fca6231d8442d530f8ff6216a986c44b2411263641387ed10a121ae435898ca61714743bd52bd9056124c39692bca6130a7c38d5307887e1352438c82b132e21c496753058ab2172249ac7ab0f7e161a438c935109a21c43c9898b10750ede419829f08021dbc43087b3076d4c0e4cc8934a59f20ac30286030dea4b3a429c82910a54c0622c9226a5ff1d644294997904e265c4cd887110d6262c49b86050c061bc43ca883aa5fb04940cc52fb8fb6161a918c83324614be62ad855d00610c86141831c863f0c84040831ea5ef20cc1ff86e4a5eb20cc1ff8860a5e7177c2e345cd90060e2a2e3c5cd0f62171a978c7630e354bbe25184a100614bb6414883b253a213e41487eb0ea6213a34fc6690d3d4bae336876908b21ffc35852e989364afa973c40110b94b96201885ca4f319b4338825aa45f48bc426495d90e2257437e493d8e7249e415f831504b521b6436893ca5c71cb430692e18c5220a4970883b131621c449a899711d94b8631484950eb220a43c98795109a492c30052df931e24da96ec49f093a00c296dc3fd076d492e9258936a5b300b40cc4429815610a40968030a5af1d0c15f52d5861e1de2969c3d717614b46957899ca59f1e6442652cd8cde19c401852cb90660ce41de490b8fda18bc426484392de242a30ec61d0e82210a964c7250a3a124405a84b6a58f4a8425c52c58ef24b0e4c6898f12d14b069158966a57f1d1493a52bd933621ac49b899710e2262c306883b0f2a180295dc74d257320a442752b7861e1dea95ad17f218206dc7ff52b390660eda958c66b0e7e49d294ed29d132d4a9e41492a6a55f260c4ab52ad85120c0c16b495f92be1bf2955c44b0d3d4aa60848322a54f0a241f88301254b215494d82d6909b20a442652a38c362112950c935133224128b5d16b21fa072c89e529f926a4a764cc898a91bb25bc46e529b91ba25bc4cf529981ce0394012807f02a94a5e01e812102814a564b28878a5270cf43e0812907094a46210845c86c70104139820d046d0d661ac87ab06c5065644a8193931222e2091c195001e064a090c12302421f02947c333076d4a36401815481871d9406580c30e6e0284150871aa5170cc41c25289807e0cc419e8140a44f2004913528788fa13e42a652858b4e16b43e05283807e05dc04552818cda1a9c38d527f841a08d293ec7e306b949ee02a84250936116a93cc27504e60afa280c501084a116a912d22524ee118422f84f70842135293bc47b08fa1352912c501244949d641982990e3549ce3b4849b0e3549c60098001086549be0298277011549b608f81408b7b047c0bb81408b6f16f42db87c0a4d705ec102526980aa12040455267a32e1dd48c45265825a0662931c66d10621fe43e05261823e0d5c0a0525fa4b603143a282bea4bb041c102525b807a030a461c98911854966008800104421cac11248fb930e23ea92bc53f011549561fa80d303e9494e14c82c5057e0eec04e925182120312927c82f0e761f6441f524d8916022a470c99911c1492e435899aa4930ccc1b052478cd61a32922c8a112f62232921c8030f8123b64148759092a21343cc860090df21bc4765241890a206a91fc18b076148f619c87c0a47708c491cc66b087e1a5291bc83306720eda471c98f11c548d64148935126e21c4435898b133620ec377884ca46722244c38916a4630ce41dc522f8dfa266c4afc98f12bd48b63e4838f101d48ae4cc8996908b1f6c422522990da2682913c66d0ed609643585225884a118a372c7fd10c11b8e37180890dc9) (ReplayFast.packedGroup 6 0x15422f446380aa118a22ec05508b9116e02a845a88c30154230485f9062217a42ec83110b9216e418885a90c320c443046e590621b9211ac04104690ef641983bc908320bc42040c9807a0322062c03d018908563388214885719bc2154141807e0502071c04f01c5039e02780e68d6319b4358415580a20552072c04f01c9037e02780de81c3013c07040c7807a031a065c03d01951a3e335868e8d2719ac34946af8cda1aba356c66d0d591aae33686aa84670104119423b808208ea11bc041046d08e602082388883010c22043b990660ee21ddc83307751a4633586908d2b19ac34a483f905e20fa41ec82f10794dae399936aa74f1ce49d3527980a649e27f7c2af05563fba431c863002d4fe606f80a527ef029c38d53f5a11207348b24ca5a7ea0c2c1878ca4a7eb349c1808cdca7e7117c33784270f814fc638982a505461f049f7c55f0ac200c29f6c7130e2202b496652298ea61a7248ac8290eb213bc42a922912294fae3d387af10354fa614f83fd05f14efe3368259277d4f9e3e986d910354d4e9a993e580aa171a9f1c08b24d2013c28b53778ce21c4c11b82c0a6bb199c3348e16a4831f549ae453d863614f28d4d073059e46a2864c39f21911a363e992410d194da63fa87d50bc6207a251c02909464da29a9c7f50b8e1724213845ca2f715642c448258faa4d4a411c8230f46209285fd3770cc53ff67fe90bf036e45ea9bbc5f926ed4f860d181b71fad4f7e0b98171103d4f763b18516a7b71f542b487c0a3c31d8c24d8514a3bb4d9c015812504b60e2a864c39d0115431686281bb037e3f12862d0cf036e4022852c7f70dc20e7440e4fe19fc242940e2917aa03b432480e84e5218943be83891e109ca4772826d04d21de077c89353d9a25643cc0ef9050a7af007c0108198a7ab1d8c299878ca7a71f542fa881a8a7b1d8c29e878ca7a31d8c36f85370f0d4f3e915894aa78f00fc02193c6a79b19b49df53cb8fe24e629e4d3ab15094f1e2f88584a78b00f4021854309bd4ece0d58ec4a73f4e7c9d993ab27870f6c4e053c18ec614e428b53bf8da61fcc9cb53bd847a0bfc16b53bba15e3fac0d59130a7731d8c29c878ca76f15443128602922725bc48953b58c4a21329d9c3d5273d4ec60698e66a7430f44523539fa7424e9c9cf53ad87822a629cfca4727624e7c9d653b18fae4eb61e88a80a74f00f40208315052a0b029d0d3ad07a2291c9d0807b00ee4e9c18e53af8e320b129d6ca8127571f5c9cf53a98e1e1e329d3c7d5273e2a049d2829927454e9601e804105894e8e1df8a98a73f00fc0208331273d236e4cc88daa74300f402082c6a73f0e6c1af539d84be3cca9b7d36f00d94e2e3ea938aa73701b49b780bca7331d8442e53978ebe1ab29caca99077e2a029c9c7630a721e1a9c8c7f5271f17a440d538d8be2206a9c5c5f10fee206a9b5c66b26d5255e4ab898312214e2619c8382a6d71f4c36c868c8bef4dac2fb537b8bc617129b5c03f00861edc3d2935292a325bc4a853538be21622444c047130e222406b5251906220cc17384049ebb1d4c34d487792f621dc03648bf923e080c47588be9b0314b4517d35300d917de92887a50f5a360451786e10e1617dc3c6936b26fe1dcc784937b10323d72461c06d118608829c3c363070d4e0e4a7898313213d7620a8f5ca6f73e3c3d287ad26fe3c2407d88051f3211d40b4852d123624be4bd892f0bb949463d287ad1b0228bc370870b0bee1e349b5937f0da61dcc40284e11f1e3c2407d9383103e3e640b4925108c24dec0818f36a4a33e3c7cc847509c21edc3d6858f0bb624bc4bd891b0a5e49449bd85cb02064e160b8808aa4a3129c22e929100523dd425592511cb94e0e7c793830bda022c0818e8326f6139c2d58fa6a7071384230937b02064dda9c0c2e304b54dfe5418a6b103d4df6495889d930e22729bbc5fb01154dd64ac893a94d705ec535536b8e161c5402780550a264dac40c937526f64dda4bac98f12ea1e829bdcf8f1f064de62728e82a6ef1edc02880550f5a172c5638f990b323e0a9bac0511d8529562728599158d17de5178d810a961eb43d285f7103e1e143708a551e6f0e7c0454f1f84063c7c4504a559f323d3c3db87ad0e2e1c2c028804f00a601547618e831e6e0bdc7c185cb059e166452a5373925a22564c48894a6e311c42ee536f951e21d22fbc54b10321b842fb536d8b3e13a456345f78bee022c9b5c05300a21eb43dc8386910304540a54193832622029b4c45f0a314d9e0288053071532be1e983d7195d4d8e3e78977930625dc3d053618a96022a9afc97b125d4d3e45b9349930e22227d5c92f1e3f25ec45d4acf959e4d246f64acf8c4a18bc6e84a9b8fd61d4c28a85130c42110c42a92d10d352a4648c8a8f93122202541c17d14d704340454a4980a2014c1c34a2f945e36043da87ad0e161e943c48787103a4d3c140811114d62a0c045926f00aa1ab45248b3494d729ac541c04100863eac78f86751ee929ae08887a50f5a2074140934f011649bc38587b50f5a1ab402a883314920f145484a499f563cdc34c8f82945f36043da87ad0e161e949af8a8f0db21e243c3868d103a1a3c14081110086022c524883307b20f541e28a2f046229aa524c83315360f041df8a4904622a0a547cd810e162b3c54782810dc2)) (q (ReplayFast.packedGroup 6 0x1f7441f49798ffa1dbc4bc54e58fce25da19dc33b04b5538e1cd881ea9c30cc41cd835aa9bf0a5416154dd852a0be2a6dc7e10f81536614a871aa9af1fc49c644018ede100443054d584620d82a69c33327e24a3aa68c4950eba13c2a67c305083553369258604a9974bbc38d542d8fc250b294ec83b253a2142a64d3f10775531e298849b28e31da4a3854c58fe2217aa61c09b0061530630594b10c0552fe3f986b0a973182ca5c8962a97b18645ea54bb8c0a52e60c28c1aa95b52b430254b7a46a4b3aa5ac2310d1d28be23b8a2ea9670ccc1dc54b1831606145e14997932e2142952c75d254952be35986ac9b33181430184930aa23662a56c4950926364291dc7df247552ae069875d05b152a638c82c2a94f1254069875d09dd529624a80d30c0a528e0fa94a1916a24fa69acd351ac20f1c6c34d3587c20f3c69a549f81061102a4ec5870b0a1f7c220549b8ab2161aa4cc4370b05525e199835ca92b08c4a49c73f0d2952463b8871aa91f0a64959548d86661f02517ca2f0a51522e1f98850a91321b44d08850a90f1f943e2946ca90b266c435883aa9071c9c3e5883aa9030294073547f85324a3aa3ec2a328f70a9497c5479813e496aa3bc227057d51d60bd808aa8e7183c302547188b2143aa04c6cd281151be3fc876710b551b691a86010de21bd441d929d109951ae91586010dea2132a34c6b308861aaaa33c5d1101551963b586aaa8c7041417c54618842116aa2fc7670ff211fc24686aaa8bb1d9c3fc86b10d5609e4376545b8ab2160a150c1cb2219036e15080db05f151662208582a8af04841a98140a8ab04949465453a5be1802a28c43311f201b2a27c73b0fb220f2a26c47f0902206aa25c7c70cf151264c4880b0db724844be468d8db61a32a23c38d06b5511605180dea8871f542fa881ea88321ac4bf543f81a641daa1ec2850dcd50ee3e386b7101950e614c83ba92b70a143754929892a15444aa895b25be4d04494860909e2077c2d254378c36161aa1ac177028150ce14f92b2a863028c07354098e7a5022a17c121028150b6118835aa857235c21954298c32198aa13c43f0b0550963eb835ca8471f7c92354218c3210fc2ac85df0fbe160a983c53109361cf430c9306a83f1cf4983541d81464ccaa0dc0a301c15066298849b0a1d505e3b794158fe2216aa09c76f261d50463b786e4a81f1c9c33c540d8e5a20eaa05c73d0fbe502621f9246a80f1f14a02c72d0c1a4ff494f883aa80704140725401922624ea9ffc76d261d1d063a0861f10794ff62a8860d27f3124c30053e18eda18fc42d53b7a0ae0754819539b85061b9a9c0c4950c014dde0c284930c094d9e14783b0a6630a0c375532f8fe24b963b6885a92232444956c9250b414a9e08180e4a54b0a244a345118e1a144294cc42108bd4a5e35b880aa4c305140a3925f90c621a254dc8291535494e1a0932ea47f00d49cd522f905248ba914c829254948964199252a3bb013c9fc4f5d8cd64dda251c01f094529ae19e91dc8b1b4d9c2c6493d80a624f24ccc175252d030e01e80c2931f00f492f468d8cd61a324c4c7ef2661261e3ad92a69307015491248ed8c5223b24c0c82d247d25ee334922892f320c4972497383764f82440c049110125be3348f5c92db014c9c04965850229aa4b1c829276d25863a892ac92a7014494c494f82ee49824a6c09d24c919e63338678826b00dc09a469b8cd21a6a111c0390445089601c8224844300e41104433807610ca05dc035017502de01a80b6817300d405c40bd806a02f20a6c0490299052e024814a829301240a44139806e04e206ac04701a9036602380d881af011c06b42478096091a124c04b049109160258244849b012c126413b806e04ea21ac03b0869092e025824a826f00dc09b444f809a113a228c04d08a11136026844c88a7013422948519052214234ec6690d39241e4c789069293263c4a6487d933221f2490c99912a524764cc89208527259414948f592ca23d2468c96511a1231e4b288c6910b2594442488f92ca223a47fc965123923f64b288fe90cf25ec43348f392f623ca467c97b119d22864bd88a0912f25ec44b48ef92f623f245ac8ef116924a64a48928921b252448648b3929222ca4a3c96f12c125164b7896c9287260c4c049339306253a475c8eb128d247e475894291f323ac47c490391d624ca478c8eb123d2366475890291a7251446948c9928a2322432c98910c9235e4c488f091572624455487b930e21ea431c98710c5232e4c388ca8f4325e43d0487d92e61e8237ec9630df90a4e46c829290f7235c149406d90fa01b243ac87b00d921ce43a806c90d321cc036401790d2005a433c867002d21964328016a7f7268c42a49379336263c49b8608a5ff20a497f43b1905a0ec241dc8271075215641488548c0b20ac302460990561822300c82b0c01180e41586028c0f20ac303467b8cce19ea33fc6670cfd19f6333867c8d03199c340453d8e7214f29e5c83127954e664189398a667013c99953978cda4e5a8f0c53323c14f5639b93d4a78b1cdc9e245f7905e17da988c83126214c3e418930ea51b01449464845905e2112948c05525214b5e14c92d68c3b20bc30e490b8eb2242a947c833251d140602a8500a4ff09cc93f45bd807e16f2936c03f24d9096e029825a88bf) (q (ReplayFast.packedGroup 6 0x53e2b0fc6b50e964b52b0ec27b0639586eb088b9cac330a64b065617abbe202ab0ac80b0db61a6ab09c33702420d82b08c7db2c01583e406894312d558361f39236a5ab1c9496a560b8e6a4a8ab04c6cb0ebe1e1ab03c761261d5816a9c92b8ac0718fca37423b84fe08eab00c61b108157de3e195f7172a1f1c3e78b9b171217c4a7155ff8f62156c40d8487088157deafb8b9d0e761f0c41f55fd8d9a2082afdc44b121618bcafcc99f122613aaafbc7c5173617c43e68b890f86538aafac62d16a957ce41887fd2af157c64868970abdf1acc17f8778abdb10fc9b555d590021f021d5c99b25be267441389bb137a153c3df855917222e4c3f6862f092a18240c095ed171251ec5c595d5075648ec4bb8667172951ee3df95c128f60eeaaf6c3c907be2e2ca1c8b6ea64b14c4992523b8e8a48eaa23c99f133a25444a1867b101a085ca2355eb8f660d6aaf4d5d9133d579e118873f057d57964a48968aaa355444ce55e38d8219ecaef880cabc31b0433c55df929225faaeec43f1719576e35a8678abb325143bc528b8fee0e6c94555d7a5822132aeacb8b079a2dbaae9c43f0b1552d639f94b4a9a720cca6955d1a5821ddaae7c6e1273e022aa8fc1b303be559293dc45f08b649eca8f4815903220541b886acab9b04a409387c0ab97026c07f925b018a556c06f95c989361dc4aca4015802a003c27280d7089a236444855c782da05043f1928d25121f02ae2c1010409570e08a8138a97f1b9ca5f86ec89bf137c38284d689a7134c260871a917f03ec45f8526ab830cfc15183baab27119c20f81372b2610ca47bc8c911ed56fe34c8246ab7b1cfc34748d591b22352addc8cb048a0b2406f55b9806a03dc43444c58d06131422045b18d4616c422f55b781e600d4024811510e62254ad955b5836e02f2ad9c1b7026d56c654788d7017610d41538673047556be08b81a3026d560e24387372b0556b639986e8ab5719443c655a991b2229a28bc41f086514462888516ab4f1d9c43055a5886623e4443550d810a5432ad1c979063d568619182810506208aacfc7fd10bd56762408460ab371e8c3d88586ab331bfc38684daab2f1ff497255958e8a5362ac9c8f9113556463ba9222ab1f232c122558d90321baa444c09511114b1639092c4ab1711b443b558990021dac12c86acab0f1d0c3ee883c897712ec265871a871309a401c804902ba4c7a1c0c3890f660e02ac2c5650aea1f02ac1c6830881560609587c0aaff1da440086acaafb045409b557b826e5484440557986621f02abbc211046d0d561aa8140aaeb1a1c11b55738d121bb2ab8c135001e02da1b9c37306d21f02ab7c3770f8155b6a878136aad713dc2df845aaad30274062556781520662ab2c08f01ae02e4ab1ca8f11150ade39f871b056e1a3aab0c1352a42052a456c08f01b1228608c819102962284456555f91a6092aaaec191115221faaadc09b01fe0382aacc7bd0f5e0e1aaabc27b046d4b16962883aaaab4bbca8f532380864c8aaa9d31f00da228c46c814d002a11326c0c47501f63602aa8c9431019553e3129486aa9b1f8c97c8588aa9703bc076916caa93025406b452b81f603c482445258a4a019c295554790021ac2aa2c4751f15550e7bc8f2d0d323e52aa0c10305ce49448ee553f85ce037a9f7d3ef0b9154f63f5884f25a225baa9dc09b01bd4a6623d9298aa73250c4ce5537840e0882a9ac2b9046954ce74f9531869e3c6aa97c3bf07a20f4c5b9552d85ce040c18e552b87b20f141ea8ca8a48720cc19c9242aa530a64965550b8672542aa93c1070195549608080e4aa471da412b86b0aa43225444f551f8ed21c6aa8ec09d0331366630d8d98aa37028c0cc551981fe032a6cccd991c1a0f6c5ff551783be412aa8ac3390709544e135931ea9ef0ce41ff94f729f154461dc92cb0f661c3c42e550f910a2262a86c07f0645366630d8d98aa170ff414f83bcaa13124c25c45db8bb60454a83d37d029952e698f94b8aa0b4df42ec55038fca2142a7ac181077552e649885d8a94b1f4440d4db5a7e24aca6cccdb5294a36646c3893b127e062c46e88b529721e6c71a54b987d6062c31f8de112f2349c1479255082e52aaa52cdb50c1653d471a94b91b6a53d43058c1b10da268449f88b51c6a0fcc0c281fb03e6050ca52863b1bea54063f68850a94b0ce471a86431bc2200c3ac94a510aa349c3f583fd1c4e53ee12c838aa9eb36d4305863f1bc225e460d8d27030a07eca7a4db59b6a0f6ca5ec3c5178536d6a80860b0c3236d40c28c1d297a0fcc95e92e3131a2f9431d8bf29b6b53ec43692cf1b6953eea7d83f32a0553eea7d950387b63072a80c63d06721ff41ff94f912f24d0c38783bd0b1a29ac0428277070a53fe092815494d729ac12d8027033153f61f78289295550961cd9424a9f726844ca885310a21bbc3c9883aa9f31ff41ff885ca9ef1c3c1de54f587de5292a79c743107d53c63f194e38fee538aa77c7e5253953063f187c08f3724fc43688e713421e6a914c75b245136d66da9377183952ee3b487ff08b21aaaa58c48d0dd952b637d83b09b33182ca56863b298215446b9861903163662a56c60b0c3252c4a5654b9a97237d431d8de1092a52eaa76c3fb10a11e6e1fc885310a21bdc3cd83b0a9d70feca74c75b10a550961989424a9cf) (ReplayFast.packedGroup 6 0x59aa2e1c4810dd10e563ef87d52cd6202483a8a7d0b0201761a6901e80b704740a040598096417402690791d063a043f1956f0fc6012c82e804d20f23a0c740805900b605c40b9965920ce41fc35288092111016e3f1804b20ba3a0c740837906fe0dc4949815480b3016402d87e300964174026907900a23a0c1bc837f06ee41cc9f982592686170a02cc05b0fc60d0c025905d009a41e400580591d063a044028395203e04e444d89032cc6013483c805900ba163c2d985d920fd0e563f196630fc616ec1a9936880b7012c82e8b4b009a41e4240908908fe41fc1a1805900ba016c404839511be240c2ee566d869a4162b35c8090cea2c6ab34c34d0cea29d2b31c05106fe0ddc1b8881d0d4a4fca5a5c37120cd2976025905d009a41e43528259211220242e1cb4b07e229722ddc5bb0b861f02ab7c5bb0b8655bab2cc08708be109c1bf956eacab1a94354881aa51b4a34ab7563b82da05c480f834d20cd58e61068232ac63042492d560d867220041c242a3867e0a8c95955e18d2a09fc92354278e8a0b12a07c17924d94f8e3e395e0a7bb042408884d8a5eb1cdc2a3810709b52e26080944496df1f54b2043abac362e4c1d58b992bee59545cf8b5507e64bd45c887ed0c6621444cd83d916de1ce414c92df281e1544a02946d171a182c2a183d517120ccc1dd81810c12123c24a84db171e02fc06080df23c14d1e2a88608a5eb0eac5cc9427171e14e43b192f5173e58445ce940f137620cc5c99631171a538c396960d172e4d1ca5d84590daa1b5c9ee810127c558c63b1873723c24f540818b5523ba18b47d2560da5ea2e7c3a98669172658445ce88272bee2e34306849310764bb44c98947050e5832a71c5df0cc1509e97a8b9f2c222e74a0783ab17321564a71860b2c72177ca1386590a862e3495e8b92a9c74bd45cf9611173a503c5c992e30c522e34a69c619243d509e3ac963b2c62213297ad40f07562e643b087fb25e9503e1d58b992cb61f8ca078b9d0e6a20faa07d40f172259645cf965b0fc6534ca719663172a59a43d8863b17262e3c9718b8d0c32509ab34d4e32cc62e54335940f1722596cb32c33310665302a71d659173e538cb328b9aacc71c9cb2c8b9f29c62e6ca078b912cb61f8c3f2833307562e64afb88332cc2511c5cb86b30cda1ffc3af9662a9a7503c5c885ad2cb22e7ca718b9b0fca596c19986212bee26ec4de8833250a19b4380866b172e2e543a994d3107e0f9c5ce966110a9538eb2d87d729c6503c2f18b90accf1f4441f56658c42540c1f98b54acc716dc35556618e4e1adca23565f8cda1ffca60565d8b12133c2c3565b971258441ea8b9cacb3503c31e8b90acaf1cd4a7354c18ab25302a07d40f16a9594e3fb8384ac9f182443689a112151e461dd832712ed1e3e3c886ff0f1d503eb29964f0d6658445ce858f0c420eac5cc95f717261544a028b8d0e6e59545cf86430fda4ed4a36899f0c162544992843f085a503c5ca5655875658845cc5653ac9e58445ce862107562e64afb8749172650145c6854329f257dc3108b93280a2e3439b86ef0d66163c5cf86430fda0fcc3a9929d093621445cb860b09aa267c365842d12a219e45ca564fac222e7431083ab173257dcb278b8f172650145c696518e6e4e4ab27d611173a163c31083ab173257dc2708b930c8650143b08b8d2c9b1cdc2a18786931319a44c4564b82de0552b23d29f0c0d0eaeb088b9d07562e7c1ec83d516de2e24b21c29907fe4a3ab19c83b253e4e02b17c7f92c5d510641d9441101557d63fe923cabbb1a6c40584430ba21712a24c74f0cd21aeca244db59242262a26bc993128a1dda1d5cb93075658445ce87212bee36d441d860d171a126c26b8b970cda1da495f83d916dd135e3a69611173a58cc1d595f70e4236d441d95f517224ed44ce8943133e25443f6860d171a14c424d860b137626f4b2195dd0b06135c2ae951d28f55776afb95dcabeb58445ce860d171a14c424d863b2c8e51c44a58b97245657d26dad6330e9a26ec4de8833131648ac9da8b912c961efc3d8964d172e213c1f38db4ac9b1d34b088b9d131648ac9da8b912c961ec44de89bb0ac20eac4c9863b128a1c8422c94bb0d661ddc28d94712a464bbab25c3ab0e9a262c91593b5172218ec2ef96492bea2e5ab24c4590ffe1712afad5f5266d591e31d9611173a1c84afb860b0c1a2e3424d85310ab2177ca388583172e5776216843f2bb62e529dac7ed27690eaeb088b9d171e57745c985591722242cafb92e307562e32b1dd33712162e5cb1d8b90ac831fdc91e563f8e7e0b0aaeed611173a1c84b198b8f2c721d34afb88332c7e2e5c3f59337133e26744cd8951122625144a1886b1076182cb2185870b065774b2086b30d761ad45cd8b95104219acb22c7c102420ccca1a5643abee17442f88b9b0d76202ab20d5dd0d761ad45cd8b950fea10fc5c88b8d0896147424884eaabbb10b4afb87770cf25772b1fc8012c7d57765ca851d2bb958feb19866d247958f628d86b30eed58ee3369242ac7318a45c95633ac2258cc5ce56378d82202ab1ac3490cf558ce1ea87e3171158c63f287d5173558be1ff95a6ac5b1f54b15c559248549ce3369272ac53062c8af5627885a19e291ec833247958964ce8943101548e63ef9238ac471f8c1ad56218ec2)))) (q (q (ReplayFast.packedGroup 6 0x117abb2c4cf01895d8e08380c4a9b70cc4a6d576181ee12ac05c575f812202e2baec16103ae5bb2320c7fb0c825c3278fc15b03963c7c0a556bd850a022aa90c1592a425af2badc08f01d6035abacc6d90e661e22babd5cd02a95d560bf926eaea70dd41be87c0aea311fc22d56ed822a5bb2ba7c4a908655d3604d80ff01895d2e20f859f08995d2608e815486cb0dbc1b287c0ae8f09fc9345739951e235cb9c57458a4e246c48b88f3269210cc00980d6ae87159c2bc8372ae8317f40f381b316c128a65148a2701155cfe3b686e4ae7b167cb79573b850a0e92b9cc4b1037e10cc00980b8ae6f02744c75735809a562ab99c01b0042022a00cc019003e022aab8ca8f2ae15cc625880b8ae5f05043ea8120ae5b013420f945086a30d4411b572b850a1ba2b94c7690d5956be0b095ae813f027c050871aae4f16bcb8a57258d121102b1cc2732c715c8e27280d6ae43077caa456c7806e5b1ab8fc03702ca11d4b63571d977e2eac1e48c0cae37107c34c844eae33023c25580baace31ce4b3857178fb62102b8ac17329fd5c4e5ae8b610c522db2b88c0ff24b55c3e01e810701155c363b68860ae17144424d850f2b321dc4a9d53ff8c824ffa285c73327250bae281850b0e350b8617082eb0e355c262cc814aae0f021404386a50dd555ce2439572ae0b06ec7d5c2031f56175a343c68706c521d60b985af02a90926025846d0d3221d44698248aa2700e40af804908f2544ab81c15b0232072c78f8148ae03045c0d796ff82ca04dc9b9d3730bad5bf62dc812902a95bee284845aadf3096c01380de844b097c1038224adef0a1413e868eadeb15642f187d50b115bce0ac811503c606bcabd5521aa4204dab78c8fd263e001c22656ef814a0b8407156ed837606561018195026d5bae23d850928c14936088924cadd300ec238931eadcf025406a4fbb8372069c7dd56e596da2d641fb8b54adc706f40d38e40adc30afc162810901895b7e2cc8ebeadbb25244aa55b581e656d2b6dc0a325995b5638996d4ad875b0c787834f1d215b660768e74adaf48ac42856d5858a555c16156d387364162b68c7bb0f4e10b42c456cf8696058c09a56cd82b25af608a81489ee31ad46d74d538cd619b46a78d530d7635427b7cf6f1ee211bc7c5539dad7a4e7478d56cb869e54dab64c16902c23a62b63d31f113204dab62c0ff2a75555e33586712aad187e30f8440ad235a446ad56c386960d2474556c1820a026cb5fc4c901895af613582651e153dbe23b84731edd230e10388c2ad7703cc07d8e50aae32254ab856b982060b9c19156a983725aa2b5bc01f00de0312b5ac35720b15ace3a196b18f4e20fab57c7bb0f4e1622b56c04b008e39aab55c09b01c55aa60de8e3cad4f5a9c7a382611e655a9e13782651e41271623f89c4ad4b228c0a556a39d2a1664742568b81e60244b4556a1acb23ea2b4fc08100fe0e92b4ec08701120e92b4dc7751e855966335866d2cb15a660af8394ad2f195441e569582de0812b3cc5fd1d714df60a5937d0bad5966b2c96792d271aec3608c06ad231ad46af568f9aa21adc6ac568d834a5a3202dc16d00b55a36079809103965a2e05b81938326080ab44c74325454166335867120b15a1e3dd87a70b055a1601280c49def19d477b568382b6052ab40c04d00923acab3fc7af0f7619b433785cb0b9213dc22e567d9f523e5c4048f5aacf7123437456798cd619b460886b7181159de335867104fe08dab3ac4ff2ab559ce2a88602ace30c6c3c64f5d80ee020408581111eb959be335866d287a4e6c75d49c58cda19bc2d5845e9383042c3c649bd9382271404549bb937626f404544c3898659ae2418440acd30c641428788acc7047c2c54a498f5e1ef45244a5d807e2972b2cc66b0cda58ee6058c190d6a304aab7c06d11f210d2a82cbc10d6a2efaa5ac66b0cda2ebc5d686b517555136335866d00ea01cc3735443a88639540db8e9aa88706ec0df8e3ca52b3d6420c8f4696431ebc3d3848b164141d63d787a72899416613e82369d773c1c7ad84191e953a0e7be8f930b323aea53ec3150f1129d63dd87a70b0d297608f809d2599237e335866d102b021c04286e68d531d343f292b88d4f1f84a5a45c3874a2014a82814c80b3012402c9032872b4a542eb43778dfe1c1c17c405d91fa24c202cc04d009641e482e805d0d4a1a9c354839500b2206c40a881c80b33a04741804b20ba013483c805d0d520e5435280590b86237c83f837704a2561492386930e7e58e246fc04b20ba0dc4833805d06f241cc9a18a5c8b870164025905d06e2419c7408e83009a41e402e86a9072a5734352908906c641642e1907f101229f4b1d834d0282407a2e1c04b20ba01641b190591d023a0c026907900ba1aa41ca86a521120ddc3e095850ace170a1cac04d20f2012c82e805d0d4a422435480591d063a043d587df06e20d8c8339059072a41fcac285790b8741d4b34901e80bb0164025905d009a41e40288e831d020dfc1bb837120ce01742d985bb26d241fc3ef83630b8641641ca908880bb419c025905d009a41e494c907511be1f543ef836320b2170c84483950cea41fc53a857900b9170e13c85c291bf013483c929920ce012c82e8e8327e6022423f8481288641fc46f83632c722d2e39f924691bf422483a90590d26) (q (ReplayFast.packedGroup 6 0x37ea653c30b194d610617a933305f960fe01480e084a7094c179583dabc21bac923583ba46e1c3c37258398eaa112c494869eb06f1a54af08232931b0fcc319898cb06b0fcc3168850b067126c39b91e12e22136ac18c3f30c5a214aa29d3b50aa21894a29899ab05f0274064495da5aa25744b3582d8e721e329dec75f0f164ef49cb582ba3360ac47ff55eb8f4657aaa3bc29728ed60a64a889450cf60aac3bc42158662089c10a582782e20552c12c29f251d608e18595e8b043419c1b69032b03f50c407380a5814a0eeaa09c63d28250a7636097b4842b0a741298214b03b1f94af484133025606e39387cb0cf55ed63a897b4b033089c10a52578a8a495ac0bc62d031618344cb52cf8c5a18440c292ceb02b6014ae058138d826046aa886a8abd31d3438f86a90d8257a2c07d4f90e1e5efa99cc76b2b1209643599338b01b0a6491b580ba44e5624c04c48108b54cb6185932caf431d6c31a80d32f422152c03c33907756016013802b0331583eb078778b007009c14b96e0a6c315249b0526180924982ae7c6df2b9d55563369554a99320cca644a9b8cd22a6a929c7bf24a5554e2359552832b05840ca570582d25c12b76c15b2dd95cb6233972c8493099412456f1809a5bc2affc5652bfd51263f79448856f19ac15b4d8182d23602494c62b12514fc641993f0a7e701549f957d588f25f52bdac7212f695e0e08c97829e3f046478f577384ca5dcaaead2792ba9547e078951eae7303ccb9c55a582b65692b45c1a52d1500560788014ab6f056cadb55c7823a571aafdc7592bf55df623c977caf9b058cbe6536580a24d92b91c0f12e455c6e239971aa9b719aca6d570982be5c22b8cc0f12e315b2e12f96caad1b056cb4656698e7259a2ad9c1612b6555960759564ab7f0994adf558d850a56326ccc6211b3150ee3f3943aafe70424bf9576d84fe5db2c00c4ff2805131624584c489f3120427c557584fe55d2aa6c13d2a990d4613e8350ae9305b4ba4557384fe55cab92c4872e4954de12f95369ebb1c047ae53e38e3e4f8ab6ac7012da926263aa89888b6312342d856098e665822ab5c47d2ad5548e4009522915b03ac456553584f654d2aa5c0f12a9514ae07e852aa8131f4ca04497b8fd625ea440c159110125be3f5896e92db09d44b6494f807e253a5c5c3ab17155fa607f97e8ae23026cb884059808e0162b55c0ff2d55569e3fc95a6a92b1f84a4a546188f651822fbc7030bed4a4623d9290a4ff010493f57bf87fe48da19bc3372f7d537e18a94dea94f18aca5357ff8fe24c42bfec3ff27955fee3148604aff31ff442e57f7a496215216ec0d30eba0fec31a8855133e237448982dd0df613c2994d22704b24ca29a5c28126955fd62208029018d5fce13d82b906495fc613d8232afdf0a0c37657ed88ea03f443448f78216032a349c7df0d25088e2398675018a496c25382a7086a23dc11157eb88fa13dc230576d890e5db2bf4c09b2ab61dc406f57878b265e1c02ec05d0bad5e1e2c984e308991abe3ff86aeaaa701342cc95532de2000cbc357e78112020c19157e58092057c43b422384ca19d410382228d1f1f4c34757e38112020c3b896ef8ec60c8a9fbc10301c65bbc9fb57e180260362befc10509fe506abeec7630f165f6e3828514afb317a42e357d7822e05940d78136afab09c4be9c16b10ed5df60b5977c801b00ec4798877001a10cabe8c1092f395f3e0819444a46748cc29357cd869a04eabe5c10b099255a2be4c89902715f1ea2e86e284770734b73406b8d1201ac44a97c7054e08ec1a1813aaf8f2a3c13f868900d6019c2329571017a0d0c2538237005e5c92be2c6ff0e1e0afabe1c10501c54936141924c815302ac054871aaf8302ac25244f98d4213e422e577782165ddabdfc33500615ef63b1849b0e6e1c6a259c72d09261834259536582de4d92a46c83329195eee39b849b23c20b8617097b982064772bdbc49109655ed618587788e831f443a057b38f521ec440f4dc78cde19b43dd87af0b8a31e623e845c98db371c63c8c6d0c4632126e3d7b31b8e18ac6f757b38c62189c6e957b182ea0812bd7c5850b061f8c93642fba692227406b800f02910bce17d870f05e50b663a882d8af5b19a43a5895caf574a3c3ee870710795ea60e390d4af4f18c4069902f20fa166483b579baf361352bd2c99312a21a02bd0d7a103e9576e38f95daaf470404a0d57a191662682bcfc1072f3b027492d520d8e6e0a0c3c2932309a9480e83e920d09ca480abcdc74524b6137abccc75f0d55548608a9520aafb0564abe57978b7e0552bcac7a30b115e4e3ea95ccaabf557c4804239854e08e2bc8c5fd17d95e3e22d972908bd56060969580af1b12bc0e29789811e5e22bc5c6e324731cf491c577385a65dcabc4c0eb01715e1e451814caf0b081c122578381da3c7a00dc021003605e4244808a8327064c05c578188fe022ab91c0952e455dfe270858f08b5547e257951eaefb20242ee577b88fa13ec22d57798a12556abbbc4c701895dd698f88bd04055afe08596beaee71a6412555a58346072c101454789565694bb042c78a8e110215ec2bd0e0e0b1aaa6c0250042006c015954caee356a4228576f82fa5c3aaeac02b04b60cf4aea576d8d121ba29b9d3732b855dae0bf973aaed306acbaf57678902) (ReplayFast.packedGroup 6 0x124c4a3595b908612cac9ac66b32694c26419930888731cf421c588d878a6232c11c3f1304500562348014b1e718eccad558d8e6e63caa6bc48d2b190d463ea94d6842308441a856618f9659822e1c15f0b85511e3e39446b32f020437648458e862112ccac6cb2815577eaef943ab3270584b6350c5a18a463485581c51fcd4c3e31e930eb1df1fe4c7759918a861e32906c7370f0e48343c6598b810e662acc7c7612c99354635d86b71aa1663639d98e6b31701fc2a659898d82303acbbc09532ed661e64886bb1929661631e9606aac30454ab0530b8e464c2acc1c3c3078a308acc0c47907294e0e9c1883ab2ff0f0ccbec3bf176565ee2108440a95b238c96f94ac96971f7c5a55979912e55f253ec7390eca29f2cbbc1df114165d63b18512b2e7146ca0f59718e9a1ddacb7c72d0e4e2f42b13c78b09aa1accb1354678fbe502c21f86b328ce160aa65c76329954df60af937cabdf1a9caf795e6b2d31f8c2c18587087a65a2a56d4ad0c1165b638684dcb2d720b43ad828f128d1f763ee8840ac6f1f1cb1b54d9905e5362c14c7c730516406caa8629320165a609f808ab2cf10b42c55965a5be1812cb1c5df0c761962a73c74329cd239e3198dec91cb239c4d188e510da154431288550dea1822cb0c5c90ffe4a42cafd2910b11657635d8988b2b71564cacc5df2c91655e0c398598c1e6162caac7590c522152ca9c1b11fd565463af964cb29f150c32f54c78c76531ab1fc2992c7d653606994d0b2970a6418e54d98ee25362ca4c7632f7564ae3af992aabcb1b04af258298d8260a2ca3c721107565161409282b287010c01e84dcb28300ac0cb546989221ddca3484eab2571cccc9556178d82585c9f1593f8d761a6ac9ec7e5262964ee4b19939a4964ed2c9bc74d27691bf639586fcb26b19b43718fa8b26749fc1c35931813a5d8ac97c3fb25710d1633d8345101964b635b943b068a19ea470c8e1129564ae3658788b1971254c6559298ffa4e62956d2ad1339649e38782c2b24b1ccc92359238e720b02c90c7590c6a2132c8fc6b712f5647639c82c2b237077499b59198e3e251ac8bc10101c1645620b9182b22723dc89f878cb2231cd441e590f91ba52aac86c7e53211642e020803f06c161463a89850b2130fc4c824995932a5032a7ec30129f92306197832d10c6230411052b78e4a4adab6bd6d712f9641e312948912c564163ad92b8b20720049cb58dd8a666374c7a5117a316445c0e5915ab203492c9c058ff83f6060c89253098eca4c2205dc08f01d602eac7ec4810b8d63ee2e485c70abe1172c7cc27506395eeebdd93d4b1ef464486981b7201560ce2999832b1eb1cdc2999888b1e714ccc78c49b09b14ebe9d784dcb1df1d9c35554d98e865acca6c58ed8616613ac75c7d90e761a52c74c30b0ea21deac73c04300821a52c72c7fb0b89638e08091dcb1c30fa462258df82a6158409754e58cd253929f8c80327e16376b888512b1b7225c48d58d982e24caac6bc6b30fad63560c5818318091f5e3fb87d707362082c69cc3303f62e1ac68d36f2f11336666b86b519b1633e3d587b3104163360ef9080b1971d744a358c980a6015435848d1848a2344451558f8416563cbf6586b8e9661aa665cccb0602342ac63c493096d63160c0950aa9570fbca5558c39522149ac60c6e5173562fe106825ab17b1d2c35d87e70d391a4639f8690b1770edc1d558b9a69e080a0c9c09101e606940c958b7822e04d2c5ac6bb0fce2032c59c18130bb0ce4c2e58b18d765ed2c1dc3ff307562be14c97beb15b1474bdb54e18fae5382c55c801277962a63958678b14f1f9c34d4439805e10e4c1b58a58e9e6272c51c80104b20e1ac50c36b05f1627e04380850dd9627628e8776abcb4f8caf28776b1371be44bb5899830e3212a57c8dd128a0b5c3bc823d295d606611e838d07050cd619a9818b12f1d9c3fc86acb12b1db4c344929889624a44c458938c7e5c32c48d19320aa07b487b5819852e60629d7c705275d61a624d98688edf010401e82bc8dcb1dbc20186e4b11f060c0c58c02b11b0f0c1e08b84a9ab00a4a6a588b8a62622624d84daa9ab00b40d047e18fc25352c43d69f24d56216042807f0639620e0fd80d30c5607d2c40c109018d448e8b8912303c643aac3fc2810639129611382c48847108c252587d992a0c2c621587ba0a243cc0f6918cb0f3423485581ed202961de7f38faf03da3f32c3ac3d3189d61ce14c987186660eeac37c4950c114c2e3a7930ab0db076c812586b8d761de2c34c5310a29619e1eb8c30b0cb0a7c965586387ae3332c30ce311c361adc713585f8d8238aac2ec3ff077a1c3c97b44bf897e134438d585baa1a53eaaf1c71f2bc561662498606b0af027c06258558532601ac29d6e1013a0b12c28c71f0d824f8caf28778a27f042406550998dfe1c3426a4fe1a27e42640dd8fe0b09f1d443bc584d8fe61ab296cc02925b1474e03688f10a4d3ff6041808704093f8684c81af22453f067fe8fe1037606fc7e05099a13206a4851513fa2de42d40d1913e994f474c6538cdeb09709dc12d584982165e72c23c92112cd61160b98154a9f7043410251d3861e0c0469451cb900253ea882d1d3220a167c8e558438142496a70cc6bb1c315376055809d09b537ee161974d29b937967098de50c46))) (q (ReplayFast.packedGroup 6 0x38d2d2ec66b1c3a19b471487af0f4e6972d31c7bb0f4e69862428586b4bf003cad956db824a5b6ad2ec81d05b6696e35b8fa8b4b3207c29bc48d0dcd11563848711010e14dc0aa84550a25695e33687090e2219ac5cf86e90106122c24094450a262fac74080d316d9695640183ff3499691e3359a46b4a7122cd1b54378ab2177c3ed9436b4a3308460786b7182d52962f494a4b49f1c1c3878788b49b18f442f5a4bb49244c40d98feab49306a40df8fdcb287650c85781bf1f91650e0dd9942b48f15643ef9242b3f30434c3f534d89124d32cd9d9f91335650e0e28feaaccb200cb32590f861646cabedc6ff2fb5604672d8ea1036e3c1ac01c3df07c626f2aa7c5512a9d135e39687c50d76135ca0657a18dbe1b840455781a0f613a490054418f8a5102ba3d2152412139484355fb8eda126c28c53278ec60154027849b264d576624895faa52f1f9c94b54738eb266ca9fac7670ff26322204d3f5232d101e3e287210e9a1f94a3984070812583aa39c7c50e421d343f286a93022267c20995d8a6eb0104ba353298e7e08a4c0152ff80a201542e752878a62137a719c745264938c63fe93e09c17125c3044ddf87f65e826c2c5930b32447a6afc0c501961ce404f44f388fa4a1c2a684f30e35349602a978099b71c64383994299274dd49554c1986720964a8591cb26520e0c3a4c17129fd0b6e6498d5f05b638c430d874885b70b6c60c4c939832336c71882db85b6324c70592cf10da349266dc61b183221141ee8cda9a4b382c64982db0c5a26841f992fe9163124ca394401893614c428942db9c6622c46c283ff08010b5616d86f705a922c67198c931c160fac3fe8401080634949f08ddf0c56691c45858c587d618ac4588495051e062c3048417321e24ea472c7ed11c9389618091b29be71834a0647499832561c1eb8cda8803211c3fe84011276244cc628df33126377c4bc885f10ba4d0c69286210e9238946498e0b0896034c24a84f0b18b1ff4423863d3189691e0fd8c18b48b1254cd0940109e167e696f97fab0df073483852ff90a6214442792ff0eb61fb47128ddf1a4a4c046f954ad8c4a154447294ad0762266c37b8854880310046c2986f1926062c70558c590be38cac37ce3330de217a200ce3331261004c62818130de324c6928ddf07de034ca1890710c56382ac62d85d30de324ccfc8e0a88031004c62986f8c4218f4c498df31c16377c2a8986eb48711f422f5a418fda18cc42a52ab8fde4aaad1fc7eb10a968f612b9546b47718ac30259198cce6462c88c7db322168e63fe885a92bb1c944ae5a378cda19ac37458c78e5a1834c6346fda686096a145c667105a0a2c37e5a358d621ab42129808b46709fc11a562b8fb658aa955c755255568c62a886250fda51b2bfdc4952ff568be4a295eeb45b02740185489a9121812d15c75b07e22152d14c3f90c6a2152cc1d98317920f6c6c65a278fc6010401f835eb44b1ac4cf686acb4470c3c6125a218ffa4c42d0fd0672212074c8bb48c38096230a98bc761262d67ee35b8988a75f1d149d753678aa2062c3045255a8de67ea3cfc79f0c1122c60c5849524aa22c496f88e30c121e7c9b356158fd2112c3aa9614b13b1d3cc4e5a1d8eae1a6a952c6672549537e39c94deb43703f48e955dd8fce5772d0cc71909a9685eac48bc0b42b110cd09c6b712dd585635b9614b25f1d6cc97589d8d826272d08d2150cae4652a35d30328d54a9639592a4a77b14e49de5a0f8e8a1352d06c1fd029a07da190c109064154e63f2993d2a7258daa74c3f129d1682e3f68bf4b4130f145e25a07833655a414c82c2b40b0424ab45a03851e632ad00c7ed24515f1639c97c50f1967fe31492feb3fb1ad464759fb8dc6488acfcc185183167de3a68852b3eb1ad44c449298fde24a2cf9c1810c1132d665a940cb3e304442a659ef8c4e4ff2c0cc9911286264c4ac87e70f861eac3d1869d30322032cf6c48104fe1bb2cf5c7830e3551063f387210d7651026dac721317a36d441d59e98202037acf3c7590c522132bfbc6252fee258ace1c4953385620e1f79882aaa31f94aa8993c9c3f1aec35a8e1eb3cb17c4cf1c7d5103d1a363e9868cb3c31b643c7468d8ec21fc434659df8eda143aceec74d3061676e3a686330fda2132cecc47f08bd6756185930aaeb31fd4410533d885a160a346c7330db25d649f3868d0f0e4cf440e52c38f3220326c1c10d064932d696198e8978367546c1861b17820f5c4228cb4b3af0fcc31a92feb3ab0f6c5e059d383f6061489659d1898e1612ce7c54309bd67360c286110336457ab5ec48b2d79672e84381d3223d67260c2915cb38f183ca2959c5871e1f2440659c38eb2514ace0c74d28a566fe187930ab37b1fb498a59bb8c226682cdcc623280966de4359482b36b1894a0259b38fca21320cec559033966c628a84a12ecd66bea9c93b4b35b0fcc5e448c384be230acd5c08f01a95ee6025931eaddf040cbdc96ef01c95b9e3e8883cab4b1214021804f02064d2a9a7c1d301da56949a796e6b35305d493659a78e6e150c3c559a5893614cc26a42a5819260bc15283bab347009403f8140af0f11acbc35491853e52424cac86d132966862a88623270154263079508b33f16542cc86090dea1a6acc8c737332166762c2855b0881666e08a96c6b333) (q (ReplayFast.packedGroup 6 0x2d4453289c108ca2d441f4803d08aa388446f87090f7a19ac38086710f4e27fc1cb839906c24d84a9a878a93ff4164a998d689383270423283e908aa1eec335866d0f4e0a143748cd9091a16245a88ce6938311945a883e908aa237c384870113fe573c08489c093ff119422a839b1ad25b4c710953308ca11541cd8d6916a20fa452e87130f7a0eec1df8d8c88cb0fa423283db13fe339e38987bd14cb29741dd998288cb11542328ce714ca3366335866d050a3362673c46507d211543dd866b0cde1e9c5328487103232e6b2e844094cf1c24380878c88cb1194532c3e911be1c243de866b0e0219c43d383d507b62ed41b095350f11119622a846510325aba232c455050a299a1f4c3e908aa11945328cb9042e0e34710866d078a4e7c5e095df1b15299e3dd866b0cda1e9cd3886e887d319c4335845508ca29945338397197208d446f94df1c4219b46c68d2f07d23cecbb68ce69e7710147b34ce788ca19c4335845514ce0e5c65c823511be1c0438982c307322d449a883570f761e9cd384cb988ca2a1c9d883c507b232e266cc4870dd12a1e38987010589299e22a87130e02416416294c894cb1194532846508aa1c0438996d3058a11541cd952b19c1299615383d92761119622a8e2111be69ec2328a6507366a04b6a4a6581061c4c33587010cda5cac72c8a6531a60c6c1614a65810219ac33882a7046a0ac478d4465a5b669ec22a8e212daa0a9cc3f8a6508ca0c0453344658cd619b43388f471c920a14d379a330dd21204243848d006a03cc7908f0d08ca122c79e8f3b1e82012c12f8f3f083e05a443984ab2855299e1ec8d2e94cb1154153987f1c42237c33596d307360e7c5438a6514ce346c67397a119b12a1e22a839b1c42237c38083d106022a1cae78f46b5031c4c3de83bb0b7a5aa41e88bb4adab69ecc699a7b08aa0e3471087130cd61c0433696d507360b1410b83572d52308c6078c171842577eaef981ab4ff396475f968d1dc969f69d38a4ab4f74b6cd3d55cf873e573ad3dc45511be19ac3389a7b054e69f4040823534fe390c1588eeab4ff1c2438099f9021e1e32d3ec2a730fe49ac72182af1ddd69eed3d84550e261c047838b870dc20b0ad3dc4550e261c041ed83d319c235a416282c306ae1b847449a798386390a370c17b29f5115637084551d75398e7518e6303a63b12d2bc27904b5115622a9a571c3169de77583491de169d620a8f5ab4af1e9c3de835b00b65b0c5da83db1ad14ece9d98e88acef09d493c54c9aa564ec667083c11b191b863708e1902de53ea793c2f70809388e04182048dc3292446f87af0e121ef4380878d021e1b84b4a83868dc31c0438487890f1a122c3d7866b0cda1e9c370827902fa207c37446e18e1219ac380866d0f1a1e24245810f04f2573c37445f584d209b4786445591be1154aab96770dc111562fa80411492388446f87af0f7a19ac33887a706ba388c70c827b02da047411a9351259a0c5418d927907063c9c20294c92f62028c22a9a57276168ee24a9a3ab4af69d478283db34ad69d620a83db34ae3d629d8cd2f1936308c6f381fb2761388e2fa8e2111be69d413f8e231d7569d67ac84131e8d69c624685889c471b847fe9a368dc31c2438087888beb1ebc3d3881f1c46292446f87090e021b843c58e1902e617d49a846e1808229243d787090cd61c0433887a70dbe1b84d1996710f1a022c9ef8e189c47694432b8e22b4a31ebc3d3881e9c47237c3d787a7103a1e1475d4e218f5e1e9c3598e23103a3882b58c4c708815a6e3dd87a70b154d463358671008209ec9a88234aab319b433785b308bd3c9e70c87bd0f4e555cba4835c9e173c2c33a8f26a7072cdc35b8b48858f010c335866f09060b1c8644e238d661c0446f87090f12388c710d3831c414e7e33583db181d4e0e335866d07b6694279bc7bb0cd619bc3d3932b2d3a05fc0bb85890b0e3bde30c84409c47388446f870107363bdc9cf8e229def0f545434e2391be1acc38487010f0e2c8408890c89c431acc46f87af0e1219ac380866d0f4e388c5a88b4f1c5e1adc71b87870f12429440e8b2102223cda70cc7af0f7a19b4338838512da55626abcef71dd51a763f7869c99bf1234a5f4b39a70619e246fc66b0cda388459c86e311be50f440c82850736119424084870f761e9c2c4805b0282044c7cb8f811d8216642e14b399c42386466f87af0f4e355c59c881aa67b25a4435896b12661eec3d387cb290619e4305933c9ebb03fc0454b3996723ea26abc66b0736355c38092a307aa388a70cd6b119bd3576b4d8f9c99b3087c78d4b399c325b4c78e839b0e2219ac380866d0cde1ad433a8b39166e35747b9821f090a15bc2208cd921923d7406084da9c4369c47105a739e3a3d2c1568e5ab4e319b433586e30f5e6792d37c27924f169b6335866d34d7020c04086e6b4d314c494856b1b26a38663368e189c43388466f4e2d8e025ac266cc66b0cda3362710c7af0cda1e9c40e8fa91c33386436086b51c593866335866d1c323882d33c7751e95699608e93ecb4bb09ec11a5a5986f20be2714c2c3046938767ad84151e0d337e70e8cdf0f5e19ac33687a734ba1b8c13f9a5899bf387466f8d630f7a1e9c1ad4e1d99be358c3358e1d0cda38a41cd82db0d6e64d266fda6507a2337ad32d6b307aa) (ReplayFast.packedGroup 6 0x1c4c3809a8d05890aae221846914aa3dccd5d82ab0a5123163dd866b0cde1e9cd3084408557182c38884430e12033428d85131ee619ac380866d0cde2f845f182ab09b611045e58487095e396435cc6b50f0e2f92155cf730c161c442218709019a146c289846901e2011c08386b917be2314d3189d1087a5c3c12e84a7139e19b45f1866b17c21eec3d38527123621dc1558e870b0e058c2f88ed117ce336435b8ee4855715dc1558eda918b2f2c065860d2d662fa2155c1070086129c21e85272e1e246c12e88c510ee5f940b58ea31da2016cb5a896524de0d0c7648ecf1d960aaca9b46b9820e1c442218709019a144c4e8860b0f761e9cbcf9aa314ba55a4b598be90b0e19ac5f087cb1ee6182cd3189d10cda2f8c3d787090e221eec2e89a9d0b9e2f743f785f1241a2f9cb0b8be48a531c4438480cd0a36144c07880470cd619b43378ec531866a8c7538be117c6274452e9a2d1d12044c0ac8a75090a1104253957d2d8e226412e86b911fe3c1429487730dcd29d63058a74b18703c4721808f095e630c05c5abd84f20bdad5dc71108861c24066851b0a266aec25784a7357a19ac3378441010e020c5f496b3019608147215abd8c1a2f7ad5dc7110302110c38480cd0a36144c23480f10e261ef4293891726925c8c1dd8bb903162f7ab58c1072f6129567b98a552d623b14d5d81b51dfd222607880cd0e121c4433692912532138428a85270b7e245cb6a8888b57715f40d68e88ad6329547b996b1356615f4d5d5a679f52699c7c65abb9ee60334d599abd35766b0438884c30e12144cd5f86491ee6130c2b79ac50356394c7289ac31cad6b167b984c30ade3a5c74e8e99358713947165ac1b57a15bc3d787bb0c921712d5fce4f03563a52d5ec4c300861c2438887bb0f7a19b402a929125324fb428a857d0b7e04bad5dcf733566130c76c80cd1dae139476b87111ee6130c38485130ade3b6c3d787bb0c9217147708e2d8b2638b2d5cc59926f96ade0af9ab58b320e52d59dab3036a3e7ad59ce4103923b72d31c0430f7619ac3378087010a01c403f817d34c61102d54d291253218ec28a56b194aa5ac4324864d3551698ecb49a62b553041c3dd87a72f62161ad4fc1072f6232e2d31c7bb0f4e10f42c381752e660502b58cf731b925ac42bb857d0cb15ac677381ad1d413726335866f09065ac252ac0cd1ee61c24388866d14aa6a7c6e49a63013a5ddc28a9291355a1ebcd319aa30f7619b47b987090e22033404e97770a2a4a442e79aa5020e5e7cb599aa91d066ac60be8204b55f3e6c7bd859f1d716aa63848711019a14546dd8dc50c223e6c75c81ed18c1698e7b987110f7619ac380866f0f4e6aa4d3184410b0e195c26d5aa9819a3dcc38487110cda130c28a929135526ab6d4d9aab9f1213947be5aa99ee615bc33692910f761ebc2e29a791d0638b259cc7cb0e4e2ce2716ce2d35513a0ed538e82b5530f6c6e25aa7b54e164c2ca8eb2b54f3de42cf8eb6b4f305bca7f4dc994aa3dcc7448dc934f26a96335866f013a133ca4f97649b9337247445aa380a20494d165aa18c96161ad4fca551e0e6a763dd87a70c9a372a9bfc7af0f4e0a0c46f937f00e253ea6e5c6490b0d37260e38efe99731eec335866f0f4e121c65c4a559ee615dc2be8dc91b966a7477f8a5514ba07247214a559df63bf406687090e22014402a9a951d4e144c52a8ef8b53b15f4388866b0e0219bc0ba933d0882497426d533d82ea388a6e5c57d0cd619bc2418441098e372c7cd81c91cad372e3278f069b933dcc2be8f9f1b924f5c52e4dc98c42182c7b985770cd61c04336866f353a146c24184413116150c9488dc71b923bf477c84e90b2636ec6de8dbf1b82184438f874b1b8a57943a08dc29b9318846e3851b0f5e1c2433587010cda1e9cb4b885b07d22b3c3089a9f1b9a372c6e4871f0e961ad499e8776b53f13a47c05a9d9ee615dc310860b0cb16a6e27384e91eed558eab180b6b53350f4cf25a9788ea4df2d4ac7af0f766a4e02880550b95530e02794c29bab61fc6ea5a91823a4b32d47c1bf02b6080ab57c04f2d5d6a3610b939eb48719b43379a42b45b19c4337803d34596a2e13a82e524f16a2604880f5016d6a1e04780b6b50b0b9ca225a83895e02f2d40c10724d569ee080926ab4a70a1440c9a52b4e303ec1015a6580960994439435d8f7a1e9c1ae9556b4b3098c12258d58e121c4cd2c9a6eb1a703b407c8e6cb13309e4d29587f8d6e1ad416d56d5adaa072c0e68e609d5b3ab408e8e8eaf4b689c542576d810a0812b95c1012f615b5675381df1ccd5abe01f86710cde028c08f8030ad0b6354c4c8b6cabbf1ef433586710f4e689c1ad835d2a6a6992ae7ceab1d7e1a6475955458be24faa9d8d3b11df154ce2709290a993532423c84771f095326aa28f94a85711b42358f94898719ac33784c2a7673e2c34c8f2aa7633bb434c8f049c4338847d4539f8e4e1f2cbd294829edb1664a5c4f3b9eda19d47894e219e6a1a647c04d8d9f523dcc33a8f1c9aaf355c7824d8ba86a1864b424ce7850a1ebc335866d0f4e50f49bf8a6696a3123446f4a65a76627fe0db81a51d0d270638487010f121e3475d828534a5237e1419a3688cb19ac3389a5c88ab1c4433587010cde187c26d844087d30fa4b0588de87d31c4c3de83e908ca))))) (q (q (q (ReplayFast.packedGroup 6 0xaac7834529850a4a0a155cf73055629545c785290e123dcc3d786490e221eec335866f0c32110423d85c50a1e3e047c68f971f4a138c7164e9d8cd619bc2438ef6971f3a04d3195c494ab3dcc3dd82ab0a521e9c26185871b923a04b579ab285573dcc15585298cae14a2444c4fb252114a62b78577118a1c2438887010cda136c32685df2532143c44442ab9ee60aac294866f0cd629542438b8e94ab19ac33784870882010c3d7866d0f4e187c40f943d19ce4c9c4e8452994aa14a2744c66d2d22354a6e5c47b1ded29569f58f7305561eec33587010cda19bc3d384830986372422085873116193c9488dc72e923a0c6de8dbf34b6370a155c66b0cde0aac241844114aa372c9f585432d41372e15584830cd619bc5c7d37f0881295632b82ab89c21c4438082ab0aee15bc46284db1113556c740461f8e1219ac380866d0dc6237c3c645298e121c0430f42ab8e121c0415584870c3d0aae27087110cd61c04336866f0882186426d8e891d3a1b8cb2c955b1cfd03667b98a5501b20aac7b985291112372c2be85770cda1384948866b1d122e3c74ec7af0cd619b4d4c95449d131c04388866b0cde110426d8709353e1e1a444c66d09c24a443848701090e222474487872cb13a263d793d29b9719b4270929135366aac3dd87a71b9619b4270929135361934d554b8f8dc65964444cf8b09ca3dfa294cf730a521eec26187a71e551ae60ac95608a533dcc6e4866d09c24a4406680430a52014408e8f9327d914a67b985770cda138494887bb0f5e172c335866f0906110428d87090e021e9c3278e832d2e150c9bf954510b60fa43ac85288bb33884573452997de2fdc5f98bf50e4e5792155c66d09c24a443d787bb0cd619bc77c84e509d23bec7808483098637242208e43094e00d4075978911064d7c15585771dfa11ac2948ea70b961664bf2815f17e209742ec86bf100a68dc7824529919e390c0758035008e03342948f0514ea63547778eed059e09841228ef3040e3bc4b5a8eea85571eec3d39aa081b329547b980d905563be435c866b0cde11ec22084a70cda4a649488055019a1c2438887bb0f4e3bec28a89c50b7e3bf47538475171e597452e88891d892e3e25387110e02390c26d97890afa220ccbc8e888d7319ac33786b91df10aae7b9866b0e0219b433782ab0906130c6e48441171e622c2a1937f17c62f84aa2987f1efd2e3e335866f0d73120c22084558cda69a2155c0cd1ee61c24388866d3552033438487110cd6144c5f087110e120334289866b0cde3dcc155848708821ae422a861934c511567b984870cd619b437389d10cde1104359871126465c3c97a84550c163a7235cc0cd0e121c4c14182791e7a3ca417b82cf171d0aae06687090e220aac2898f7f0e1219ac380866d0d71187e3c393eb2d410aae38487110cda6aa206cca55019a3dcc38487110cd61c0433684430556187c06c96170a263e2c35ccbe30d722f82b0bc7bb0f4e130c795939b82ea483608782049f2769e43d787bb0aee193c2e24f2b8cae161a65cc15933350366221848701b203ac0778cb91b9229d472440d98cd619bc2438441094e110c06c88832f124dfc65cc66b0cde121c22080cd0e121c442898e51099e698c4e8970f050609e49068f3f059e3caa06cc66f0cd6121c2208443019a32e47c980d9011e4e6a06cc0cd08863e4c65c866b0cde121c22084a701b2222c54780b9273748349bfc7af0cd619b43d385430cae1b8ca1e881ea41b19ac337848708821c2438887130a26394426789d134c62e3cd5e970e9f27121c021937e9973121c02182c934de32e479582cf26fe3cfa65cc2c934de121c6e48a75197200d472382cf1c9129d6335866d14e932e665c82c934de19bc33584870882011c7908f931e4609b477986571e593e4e384866b0cda6644a1e4cb9912e19ac337848708820b3c2a18cb89de711acbe94cb98cd6121c3d7866d0f4e1b9c371943d273609fc79c8f0d2f9a3a3c2bb881e8c3f19ac336866f1df6120c2618dc90882390c2538035011e03ac05c888310fe4d2406c82c90c3e69bc77682cf1dde29d63c2939a8c3f225c0238f0508da14a477e85771d1255f4753861f1de2058c13888768c3f0dc477682d306da3bca294c46d119e011c3dd87a70ba25f542c38ef12d6a3bac13597e51d4e0db41b88ef32ee63bb2155c44314aa033438487110a36144c15585291ee63bfc2b784430cd619bc5f08cb914ea1acc243861f1d3b2ce45f44cb99dfa110c3d787bb1d4e172c2cc8bdc94eb19b45f1866b17c21ebc3d38f0527621adc5f38371104114a6155871108861c24066851b0a2629547b985291f3e041c3d787090f7615bc2be84cf1972032cb598be90c92171442d93eb17be2f741f4954f17cd14a67b98a5505561c442218709019a146c289852914ea15bc32487af0f761714d3c8e8317b929d633587110e0219bc26d9a631c461102294c71108861c24066851b0a263dcc4e880430e024fb453a852909b62312294cf7308861c4438480cd0a36144c4e8804327da29d4294811301e2011c2b78e9d1db619247c981e716b93a767b9856f0c922ddc3358be108861ebc3dd86710b8a2f742c98e9d2e3e097410d82351e3129d622187af0f7615dc08e85cb17ba15f47c885991d7114a638887090a265acc5f4866b17c2) (q (ReplayFast.packedGroup 6 0x2e3c78d40b781b203cc01a87af0f4e20849918f7301b6130ca64866d0ce202dc7ca8f59055a15f41248e9f081e4a541c78f67027625b444c97b91e650ab606c8f73036e15f474f40b781b603647b980b7055a06dc2be8e90855b3dcc06d84c3016e3d5406c80f3006a1ebc3d3882126465324b3e8248816f03649918f7301b6130ca6480b7055a15f474c42ad81b203cc01a8f730cd619bc4048dcb0afa21e40268e94816f036407980350f5e1e9c41093231ee6036c26194c9036e08e405b8809049327d443c40b7816e3de211cc66b0cde372a05bc27101b206dc07980350cd619c4026973510e6220c44a95b302765f3400783431e2a08e405b423b9ee615f406dc0db01b206f406d8cd901b2070472a4153965a61fc58b40db8f761e9c7b992f50906161c335866f0882336406c80430f5e1ef4336867104760ab406d8545058e39bc0798153049225b413a9283011605b41c242499cda3d1a0a9cf7300864bd4241866b0cde110411d89e301b603647cb816919b219b41638e6f006a092444489ef02a60ec49b7424981b2336497a866b0cde3dcc24184411f2e08ec02180db058e39bc01a89e302d250ac9bf88e110ee220c0a940db84761eec3d392f50b0e0144010807114924f4cb5a80da82a708ec06c8f9702d219ac3378f7325ea120c22084a719b2010c33682c71cde092405c9299011a59fc0a992cc93c71eec3d385870cd619c412e939d2d4e5ad411b8e1900a20444cb44249806a02e4bc480111cfe39ac1248e7291c308ec06c8f9702d219ac3378f7325ea120c22084a70f761e9c2c38cd9008619c40278105058e39bc07989e304ba4e74cb48236858f1ebc3d38b94855b08ec06c8f9702d219ac3378f7325ea120c22084a70f761e9c2c38cd900861ebc33680f911c20b1c0278105111250ac156937f13c639bc5cad0c91041278eb57803510ee21a444180b9011a004404895bb1d950ab611d866d1ee64bd4163888928561eec3d384830b0e5abc47080d901f23e5c0b4866b0cde11042538cd900862e6473782ad009a278c4f389f50d6e3dfa156c0350cd648fc43b82a7055a220c93f975f1d910b1e3dd87a71ee64bd424185870476238406c80f91f2e05a4335866f0882129c66c8043058e27bc5cc8e6f07622e52737ce591cdb150cb2c4b998f5e1e9c410839f04ed2e5e380988a93df19ac3378483088219b4026804713c6279c7398e7f0d6a4a4429989ee876311e41d88e7e972b00d43358877247e220c15382ad2f1249fc73448e184de099c1368f1b2d6a3d621d8c66b0cde3dcc2418441094e0364336942b08f24a4427b84e128c63e8a163c0d901f20bfc11d8f9702d219ac3378f7325ea120c22084a719b25a9cb5682c7006a0ec47998e6b08f263421d8c0d919b24bd4335866f1ee6120c2208f9704760b1c01a96ad05fe5a9c07c8169094e0ec473f847934ca48fc4348a8f0602232c05c801104890ec601a866d2f120b3c441887f10ee4d24a15953311590b1e389870905fe0bdc335866d1cb238ec72382cf172a2e5c35a8543173108ee06c8f9702d23dcc97a848319b21c243898a752a8a0ec447082f70476391c71d8e49059e0eac7c9819b1c8108eeb568f73090629d406c81690cd619bc22084a70cda00d411d8f211cda5e24a268883151e0b1c45c8f390406098c77981db1e7a3d1427b929091c30ec424187bb0f4e161c335866f0882010c3d787bd009e0414163838700b665a413f835a8763014caf2423b81b219ac3378f730906110411d944d058e1064791423b8e261c247b9848314ea0bdc359866b0cde110425380d904c239bcbc482cf110621fc5ca8b8b2bee233c9a48245335608ec1038209041607641d888e10cfd39be335866f1ee6120c22080d9289a0b1c20c8e6ea89b150ca2655e5b1320b1cd28546383b6559213bc7090e2619b4338827704b649bc1b5811128c555861ec8616a5eb4bd406c49ab9c8a5ad472549a79f0e06ec74b46bf808a19ac4d586b70d7e269c03649ab808a19ac3368b0f13561b1403653eb80a26a429aac4750a4e4d542eb52f583f2198a66ccf7301b207e46e486628beb0734b9142c7890e19ac336943d058e336206dc0d901da19b47b984832cfe4a64a1593ed2d02372497a80db1cb2394c71f8e4f1c8a1664135839481b73dcc6e492f501b203b4335866f0906110425380430e1219c40479789110621fc43b934904ba4e7493c8053059200c404580d50222036c0e985f506d63aba778c1cb1de14f4e3368f73090659fc94c942b2d0219ac3378441094e1eec3d385871b92036402186712d6a4bd49e9804f020a5abc0189283011a097414093eb2a8b03e40798e48a7d74fb49f5542ba8563de423c8f7ea7db05a40ad8eb6a7d74c7c43988bd151e080c05c8e3f039639029e9d2f52d0239fc73b8e691c763984739847902d209ac0799ab4a6ff01340258f28a64705a40b38f54a5eb00e401a8e44a4f3097493c939c9f270734c5c823a9ebb03ecb6c48bf9cbe3a5474b84e5117d3cae01b80391d153bde7ca96df1efd36be335866d1b5a36bc3608da69d133afc2368eb29ab33b6c77288091da1354e3368d531d1261fc3608d589de304649be4e2db5161ebc3de838a971f15f41ae4a55899e5d32155c04f00861c4433587010cde12142b7817f08823d7426d40d981b2) (ReplayFast.packedGroup 6 0x231438880db09b629d47ce82491ef611b406c8e5501e63a6c0b08037016e220c54788972e6a6994abe82711d720ab47ab42499ee601a42b780db1caa1c042bb88c50e22136c05b84a7090a19b49488889138a55642708e791f363ae40f69564847703ccad7950f11c108e608b81cd0329036e08486710cd654d47b98dc9016e01a4242857701b2010c38487110f7a1e9c1b080db02a656949a58f5d00a2014c02a8513047208ec7598e611d5213941a78a6e847703647b980690ade15dc46284a7022a55f40ca88991136074c463891f1cf239a473595612d9508e606c8f5d1ee601a42b78f871cea3ad40e996ec82a769d406c40db9ee601a42bb8109090a036402180db00a24d2c20a8e9081b73dcc03485771d0a386406c815b1ee601a42bb8dc91d2e15bc08480b7118a129c24280432b4a4d2c72f805503a63a5423488be816f3dcc034856f0aee036405b81c11d3502de0dc80d880d33dcc06d8e9d01b219ac3368671016e054c12e823b00d23e5411c826f04ca3d0479695352d5214b412d40698476054c12e80b71ee6036c26194c901b21c24389866b0e0219b4338866f049209ac03484cf088211ec2cb836b04b60dc42fa82352a6a37ea2face8b1e223aa4789811503aa6ae22cbc66b0ce25a9ca9a939c80d3054c1248265047602dc06c806901b208ec0a9824904d602dc12e826f0bea5aa403283710b2d17d6389866b0e0219c47148f0c8b2f19b4338825b05920dac06c9a8b0a5a3a2c7228f111d5239a40ea99ab248a5b32296c66b0ce208d4b6994df2cb101a6156806900ca097433586711d1a5a9c723939d1d5606dc82c823506860a9cab8968d11723b2c10181d303aa39ac2298f24855b0dc4205836d1e49092611d815300d2019412e80b701b60364389866b0e0219c474f824920b208d41a182a703720ab472c82c32ae222e4101840b1ece0db475f9a7f03a639fc229c10335090ab611d8e9f01b2036c05b8153049219ac3389535082e3d1a124c06501b23dcc9ce92791e360dac164826706e23d9c7a38ebf03aa6a2cb668e7f11464d3c4478ee533566a9472c42399f2a09ac78a41539ee6036c2be81531d320364b6480b704720b1c7b980db09863e1407d94c907623b6c1249aa51ca509260a980d91ee6036c26194c92d923a647c280fb016e08e416383b11db600dc7ca8f792e6a22ec02181b72b6e080c75b80512db60db473b81d91ec1054e05b8f7301b6130ca648239058e054c06c8169071a19ac3378249094e11042be8087055a114c35f8877072a22ec2c7852d1c7a5a8ca7f89ff1d0e080c0e7836d1d2514b61638169071a1afc43c8873112a0e5404383b10b1e05a42cb852d036e393c2cc94ff1c7d14b640287090e0214b22cbc8050e121c0472089ff0a5b596409d878b06863cda229c0db1ee6130ca6480b7047219bc3358249094e15f415684530882021c04182c702a603640b4838d0e121c44d52974d018a144c012852d006e0ec41ca8ed70b1e16640aa8ea28a5b05a43358e951d0e397c27285f5111a22449af887711e2175c2ee8039159614b42cb88072bc5114e16380d902d23dcc26184531d2e00dc1ca42ad9ee6130c06c8f5d2e9a5aea124cf7301b6130c06c82ad01b63dcc26194c9016e054c11c8249058e03640b4838d125626ac35f8e5b10e601b454788f111c2278c2be8e9493c7130c2be84e11d2e3a1c29784e50eea397ca0e8e8e93573dcc261857d099e3a5c74a84e52e9a397a495c0db1ee6130ca6480b702a608e416380d902d200dc439806d151e2254478892b1cb6133c1ca887908a6201429787730d7636ba495c0d9036e23bed2f80b891c30694baf46bf806e00e401a89ab1c790b1e9bf83712d01092606c81691ee6130c021866b04920b1c2298527123623c444b935f0bba1afc470857d1d2a00dcad7806d1dae011cb4096db1ce523864779735000e113c35b86191555114e2c780d902d23dcc2618f77009a166475a817129fe3b641d8857d1d2d0ec60d183b0858f3dcc26180d9055b03a47ae96bb01365d92124c1690bae24ac47d824901f603e47ae8f771e7e114cd4593b28493175c49893552de23dda11ccf730472036a0a9c0d902d23dcc06d84c30cd619b43378f8b01f6054c948847b25321384220858f094e4d520a9c0d902d23dcc06d84c302a639647c580fb29923dfc026803510e6225405b857d072a3a7c2c78ef72b6605c4089815482a73dfc02680d91ee6036c2618f8b01f605a4a64857d1d3e00dc15640b79ee6036c26194c901b219ac3379323049202dc0a98f951f16396407d857d099e3a7c220803708f63dfc02682ad872a21cc77b8895354656bc77241539ee6036c12480b701b24c8c26194c90cd619bc2be81531eaa3d4c7258e9101f6133c01b844108f63d44026839510e6166444a8eaf2b5e6a8c76841539ee6036c261857d02a6092405b80d92646532416382ac8763045cb6342ad81b63dcc2be84c301b20ab407d8f5d0c325d3472841538f5e1e9c41087090cd61c0433680371e563a641ae88090f16054a163cf7301b6092405b87af0f4e208426187090cd61c043368047058e202458d8b2f0f0e61fa163ce5314aa39da156c0db01b23dcc439806d112a240cbbe8e991ca656bcd528eda84930924137827104d63ce45c78f0e84933d6413682691e8e))) (q (ReplayFast.packedGroup 6 0x19d472240e381e601a402280ed1c765aec7208e3d03461c4c3de87a70776038c72682e730020db472b835d06b65b0c0e88b5681c70ea40e78b5880d3011407d80e900d23d7404d953f08163d7a06dc38b013654fa034c0ed00d23a0205bd34b1c31026627d809680d301a43d397cb001e10b40278a5d0f76162a034c09b008a01a499940978cda19bc63c406980d2013c01e809b259a044c0229a8b01b219c4335953500ae018c033806501d2003c01d87af0e12199427084ff09f602dc06d8f7f1d7e3ccc7728f1b1c72107c9f5953f03a2081c74f88611ece068c1f488491096038c09a8893113223ec4548863118e113404c809724b208942ce8625128e19dc09183af0f41038e74f86710cd654d4a9840db8ce20114335953501b2026c27084ff09f602dc07480e303a2036a071da8b001e1ebc38487130f7a19b47658ec91dae5c6c103953f0d32240443083bd1da62f0446983e907ee56fa06dc671008a19aca9a80d9013601a427084ff09f602dc3d79a8b00ca03a4007842d0e12036ca9f886107d2037c16480e31e163cecb8d86992abd038e27d84ff009e00f404d92cd0f5e1eec3358c7b0c4a31c42e2814f0a624d34189951881b7003c335866d1d52573cb5f86752cf237fa05bc045351603a4007866b0cda3cc478c8ee11efa3e8c05b86750d32321a06cc48b14e902de0e780df05ce3d8a034c0690396075caad84ff1dc101a6022809b009e00f496686710cd654d408996bf016e6a2c031806701d2003c06c80e309c213fc27d80db1e623ca420f859f00d2052a06dc11300c60524022806700ca229444f88a3119222ac47e80db0352054c7be8f130bfa081c09183c1077e08820a9c143001e107c226971b0b3e3a0c7d1848914e9036e0078ee12e963b5a06cc09b009e00f496680d90226018c0a440d9808a0b9c1649a8b0ce219aca9a8065114a234c2058f112f0a3c9205bc0453516018c03280e91e2e3cbc76e8207039602dc07182c911a2052205bc14300c6019c00784e109fe13ecd578f7b0296107c034c8a311fa1132022c0f901f6634caa28f3f01360114b5f8f42808b03e4aa298d3009e02dc30580fb1e7e0114034800f085a1eec3d3858b0b062974767864b1e8a17f45b040b7837606a47478a5d1d9d01a60eb955b09fe3d12022c04f007a026c966800f085a1eec3d38ead02625b042c5400f81b23dcc03485770ade02dc6e49443001e551402288c5094e054c44a80db2afa39241378e3f08220db4726415381b201140b08f7300d202dc6e4800f2a8a0aac12486b3006e1214021815302fe09dcb5382c710e611b47c042ab816e3dcc034856f0aee1154462426f801e036472484191c95092606c800f03f23aec03480b734a63ea206dca8f112a23ba05bc1530e02003c06d80b71ee601a42b78577118a1c4426d80d9008a058401b84a70cda09bc15582ad08ee09242ef81bb253235741639356855b01147b980690ade03647ce82ad0376013423483b08557003c0348f730e121c4c336867104ba5a9c15598a104b50ec606c804502c20ec465c8ee535463afa124c2490e121c0400780db0f165962156c0451ee601a42b7848501b23e747bf89c52ab2130a137c24900d21c24380800f01b61e2c7b9856f0aee03644d396591f1509262f8806881b73dcc03480d9090a07e4b37800f14cd02de00780d901f603e479f40459ee601a42bb8ea0801f3dcc034856f0aee231424280430e221c0406d84db022229d40078e9f04923a54022827104ca3a44baa8e8c808b03640078f7300d215dc0228e9102ce036c71e80f3006a1214380856f118a1c4426d8a751d3e044405b84a72e6a220c207978911c23a4c72f9a851d0d011606c80db1ee601a42bb800f1c7a03cc01a84850e0215bc462871109b629d474f8111016e129c02195a52696397c028804500aa5e247428e951106056cac5400f9ee601a424287010ade15dc462871101b6136c53a80d90f7a1e9c00780f301da396471d95a506ba0d7c7258e45069a150c2f88d52801f02dc0078883112e03640b0813b0686555c7b980690aee17cc2f8932b2d8509267b980690e0215bc2bb88c50e22036c22a84da801f3dcc034856f0aee231406d866d099e0ab40078e4f172e4a42007c4cf055a09bc06c816104923dcc03484850e0215bc2bb88c50e22036c26d8a75016e129c021823b2f1202e40468009001e5b1c296975d0bea0144aac92cd024a3b5a2fac66d1d122224730452d80d23dcc33685f5111214b476b45f59ce6271473d452d8cda2224bef8f7c899f09247b98069090a1c042b78577118a1c4406d84db14ea02dc25380d90086396411d97891dca39fc02797df2db6130e7d1975d1d7d0ab602680d902c200dc3808f7300d215bc2bb88c50e22036c26d8111016e129c242804308da09bc65c88732d8e2254007813b01720d0c71f955700a239149a597cd1c9509be3808f7300d215bc2bb88c50e22036c26d8111090a010c138826b04ca09bc72597551c8d09be7b98069090a1c042b78577118a1c4406d84db14ea02dc25380d92f1256d41538465273a6a2c73442499ee601a424287010ade15dc462871101b6136c53a80b7094e036474d8e551f3a09240b080f31ef60134236826f2f1202e4ada8e79001e0a9cd4596c708ca4e72137cf7300d215bc24287010aee) (q (ReplayFast.packedGroup 6 0x1f9cac48b368ccb25e4584866512f216745a1845516922d3c3e285cf00f201dc03d807d092618346f989911316250c98186770f3200643004677950a1f8c01f8043101620342e8838d0b121efcbd2466592f217d61ea8b4e8b9f01e403b8041008601ec03e86b30d821a4c593459d92f21674b058b4e858f01ec03c807700fa00644bc86050302542c1638a9c8b3b25e42ce82ad150916764bc83df34f914b602080430fbe133e39986948987199c9b1445592f24f1c30d89fd169e0f849e444518e3a1c9c39098e7162510c60f381df21e910be82981e32045106601f80430fc6689c208c7bf0b15103e1e2997e87ef1e8c3d8858a875f4494a8b90ec86b71f4ca4942c7830e27f2155ca8d06ba2a62047c08f01d6558ccd5427795c6189457e4219954a18945544133816604ca0d0cb270c5e2b32099cadd0c5e2b22059c0b30c4a188c56d40b395ee18a456240b1816a27f200cc277011600fc01e80330082010c31086e500325ccc15581a107520b1c316862b135e2b6c98096f50bbe15641d885890c321f8c3ef8ac3033227f454286e9164a06149c1914b1fb6427c8999159085e10c405980b102ca04cc10e821924bd0b1e16386210dca09dc045973300320aac0d083a9075e0d6c50443b1807e010c2ef8584875f288401f80430bbe15642c487e30792281a163c6210dca09dc045973300320aac0d082c7075309bc316862715ed0b1e13b82c701150d763ec998c834318843728b0906ba284c1d383f90342284c4ed820531fd0d76544835b8332542a155c2770116188437283fd05562a245848a130c662b7416383c516090b1e01f9436855b1f8c198990a85570ff413b808b0c421b94155862d141209bc01f9437078a2882155c3fd007e18843728a27153a189c57b9437078a2d3a13bc6210dca014402a8277161628a431392f315f109de02a80510c424bcc13b86330c5a2b7a13bca110c4a2852137ca2914261894507424784f2120435286e6844311eccbd420787e60fac678416da5ca51bc230414f8ace15e43e040db856a51e205bd4bb1781026636087270fca4c544cf955112a258d2031c3d5174101763f18ba10fb6006e1ea8bc6802f3b0400d801700af088400740178036005c007842d0f761e9c32985888037005c0ba80e90409005e02e804501d21ebc3de80db008a017400d816d1d8a046400b87bb0f7a04bc41a80571dde03bc7338099004a5afc77f81b52cea3be43d787bb1e02173c2cf979080af0094b5f8eff1d8a003c21687130f7a19ac338953501b2355c1dd81b5027a5c7200bc0451d8a017401e80e90cd619c40a78e6701de0254777953501b23bac02b801700aa690c23e80b700c5015e338866b2a6a003c21680d91aae3b140a796d52cee542c6298b63030e31ea00bc00f008a3be420f8f0500ae019401d8eed2762081c00b886511b22334b8d80d1048d05b602e8045001e10b4335866d0ce205b477d826f345a053c02980551cce03bc777953501b2355c9d88b0e84df003c022805d02da3becbe5811f044310b4b4d416d808a03a4110401b808a03a400d816d1df6088607880fd1cce3bbcd428e2c82db0174074801b2f3a5acc007842d0f761e9cbe59663008a19b4d16814f00ea014c02a8b351cce4ec40778a751ddd006e02e8045001e10b433587010ce21e9c0b6801b029e399c0778eef2a6a03646ab82212d6623dc264883c84433b14b6a866b1915006e3dd805d02da00943de812f2d7e011477f80e900423b14007842d0f5e19ac3d38583027a006c11096b5270d088602e848901d2496c01e80450e26263c06c934b063206d47829a77296905b6022805d01d21ebc3de80db9df603c407e8e671dde6a2c06d414f807a19c433794c280c71ebc3dd814f0b95017672d80f501d603dc022800f085a1c44380866d00ba018c0b68657348619443258ea71cce3bbc77c8eff1e020364d45859f09624ec426e8d9682db03dc7c640639f1a1ebc3dd86570c96399c04c85ce80bb396c07b87af0f7601742e585c90c76025c7c6405d9cb603d40758045001e10b43dd87a702da0884031827700ba09bc7534277801e19b477e8e771e82193c32a80d935163a0c7c895430962365a031c00f085a1c4438084dd0caa3c1a02ec0f501d601140318067001e09dc7338eef1df20364d45841f0b324ec402e845084ef003c21687bb0f4e09be32a8582844305b472d80eb01ee011438487111df63ad473a8f85049219247c4850f04410926007842d2d0d088603380e902a6506c76c416d9cb603ac07b8067001e10b43dd866d0cde1e9cd2184631d6a39d47c285091f12054c76c96af0b11054e2ca811903c64df20a7c47d2cfd038eb68800e80d31954007842d0f761e9c32b8582808b019c00780f301da011403496bb1c760364d458e591c8e0264727841f0d32038c71f814f1c8204640e5815308a256a4b4141538132393c2cf85991cae192c729414f801e0264727841f2d5e5f7c71e8e5703ae167cbb8888081c703cc03480452d76036472c80ed1c766a2c72380991c9e1a640a7804f2db6038a0a7c00f0cd619b4020814f1619038e03480f3008a03b471d9a8b1c8e5aec06c8e590132393c34c804f001e1ebc3dd87130f7a19ac3368e4101c600fc0b683bb17820ea472682e72e9260042e28e57269a074413d8c87029f) (ReplayFast.packedGroup 6 0x1ec03e89bb13c227ccc8c86c10d520b2c3bc429d93164c0c00c92cf140a09dc4c59303259e1d3422892e30d8e1f7c3d487a304de264c4a28959053a177c50698f30c7617142218a1d1432684c50d429d95da0a7457146c784de262c91582770e9a006410f866508a2294cc868aec8ccb262c915801914b26434580426f931648ac00c803f00865bd441293c70a9e182c1378a5915ba1fb4c84426f93164c0c249826f0c0109de13b86648d7f1efc41242778d7e0ab4363827714591b1e156807900ee01ec03e98028d7f0ab41e28739274a0a641ea8a688ccb0f6400c807700f62904296c3230edd115632584de87531d343bc435b8e6a5b9a059c74d25a902c6020804306b5006605980b1007e010c33296f508aa2bc43f68019133621ac1d484550162010c059803f2dea2bc43f68019133e25143ea8041163e14b434986950e9a1acc38e873f0ef20c3c523401980f601e403b807d003202cc0589337109a2ccc3a693bf1679115622a80b327564b6ca958295274a1cfc699445588aa02cc021803f2dea1c9c1d4807b00f201dc03e80190162264c4c5894524564cdc35f86c70e9a66f4cfb8a3507ce0a5499c46c7803a602c05993bf00f601e403b807d003202c457487ed10a20f9c1f685cf15251afe0588a3f15ca4e9ccde8b2888ab02cc9d592db08a9199605985a38c364f1a296c043163e4dac59e4419809232e21eec7f30da6206a1d4c0b3016200fc02196f5278e209430586190c361ec4a418b0515e22af424994530e9a1d4c59e8b330da60c92137c84700f201dc03d807d04de0ea43198adc864b1f549c6427787c226e2059c0b3064a1064332827707ba27e222ac3df079a29a2192c32508330f640594325816609dc9d68277160a087c20c8493100e2bc42a880b10c4a1f94a8581810c1221b44d098351441087e01f80430ab2177c2c440b384ee201c20c80b100f601f410f852d0b464e9c37680b30d7e0c94971860d2a9e115235fc03f007a010c35f91f9201e435c25892210c8e194432a92230b12465c3128559036e2752059c07b00fa02c440382770a5a106410f85a3274e1bb43e186c7167a1994192838f01651b1e3e180b10fca4b8c3068df32a9e26444a186c708ab1b2435b86c116522ba4a5d84548d932c4c5668ae30d7663cc58646c78fc61f0c01f803d0066010402186bf23f2403c8d090d72442202c406865508e209a41a68165232e269407983948b471f9452387c51be6262c9159835140114b602080430d261f7c34a852d0d661cfc5208407148d087e0208043043e1f7c34a873f146d087e13b8807016228dc9d3821f15fe101c5824325963e1b0459e427784ee186c1928845146d0c9601f80430c3616142e8807b00fa0d74b0586ed286e201c20c80b10926212c5898ae30e9a212213bc03f0086186c2c285d10fb6162c2a7807b00fa0d74b0586ed286e02c440387e5083201dc01e82a70e620c9443e8493109626a45898ae304ee1d34c9e830f28a6267c4ce860f128a249496a877b0b461b1c36484af0a4632e47df484b81621f943e3884b15d21894ac48b290d6e589499b484b816201e403b807b00fa212a43ec0b100f201dc03d807d15fa2bfc425c0192a712126ce389e0900f1064058803f0086201c305861b16022d1c4f9884915da15642ef85890f8637cc4c59303259e2872424c7ed0aa21894228946d0e9a1f2c16d852d1631201e20c80b107622bb44248b1906ba14b44038b4690930ec45768419016221245a3960b05b62c043a6849328a6183c4f9484988320ec457680b10f9666d4580480785b61d34580845189261834a294419816200fc01e8041008601ec03e8419156e48e430c8807163110660588041008601ec03e841903422ab41ae86930fbe14b455e86b30dd6114455a87c50e9a20f43058aa92a9e4b8455298f3154120f63f2803f008616141d885d1154a202ccd78aa88343211c03c8077007e00f4019801d0082010c03d807d247218642c284df278a0ec428d864b0a621bb45898ae308b606848069a11244643548fb920902c203cc364972c883302c401f803d0082010c03d807d0ce6106430c88078b0a137c9e283b10c9614c43768133267e488a099c847026510663e3866701621f943d085d10bbe201c4be898b2c6e203c55a838d274e582c5188abd0e5620ec1ef860b083229b2403caa5016220a4915891d155208642a8931b10a24cdc43e814307ce2ac419391ca8f431f1c01f80430b0a182c30d8aa9157a553c393883b154a4b844c98559154225642c498f30c761e8c5589a150b891afe01e80430cef403c8fc84ab242d19963f187db1501173ea85833926020964400858c8b3b5744c9e445595a64e9c51942c7a6022f0210fcaff0d822bf2059c0b100f201dc03d807d00325542058c97908aa16740588ac316862d24020923900f601f437685cf007e00f402186190762161426f864b0a622c240599222816325e422a8b490cca0d74592807b00fa16743768b430b9e00f402082c70cee292c10f80b11fd919de4bc859d168601ec22a807d0cca0d743768b490b9e0b1cac48b370e961afc59287c70e4600f402082950e860b0417f838f2c1d0b1e03d845500fa1674332835d0dda1afc4bc8b49164a1f1c5a185cf0cee25fc96f89791612124c163860f13f91afe4bc84551692)))) (q (q (ReplayFast.packedGroup 6 0x51ea552c0192aa92a8600c93ee885300642144a9d803242fa54cc01921912a0e00c8a8292cb00644b24a958032494a549c01925dd2a3600c92dc9513006497c4a85803249ba540c01924d129ee00c922480630064018408b8032022a53cc833033529d63ad8a3e94e717c4a784a7197160c045ba4a6f96ee2dfc5bd892916a529b65838af315ae24a459a4a698f76659c0074a6780321ee41a0833f0532532a37ec9790df9298600c84892675296e9db81eb03b243e252cc15f0b3213949aa4a55b4f2294e2ac95c6949f1cb465a4a4d8e5660a2460c0391181292e0799a8e9493188cd224a478fda52b2461c0391185290e38f989c94831f1cb0a4a3f8fda5fda51cc82b3405283e3b18a0e94131c7c5044239834608e21efc51d07bd28de4199490946b1c34d1a4a338eb268a2494c755125128c63e28db493f31f1c4fc400d82b20032470c11711c11dbe082876e8b9f0ff42e74a2d84be5e12515c7fb349928a62aa8e0a867b0cf4c6f4a278fc6525a510c7e329190d863f1836092fb15644be4a1d8fc655d250dc17702f2208a50cc7372c4d28563f1966094271f8ca2347978f2e64b2460c329118128460548198941f126cc6e4a0d87f2605a504c74b2659281e41598ca940b1f1caf14a01830a620a4fec7c7303927e63f2981293e7057caa949ef80765cb24f6c7e32c25278e3d495fe826b1c8cc56403f803212341418a82801b045409a40098956003444180b90012004c01f49e18d0e1a949f946878fc61a1a4edc2b92fa127560f68159022a167c42496a490970f6c42549cb803210fc2ae92f925ba02fc26e49278aa21694a688913124d26f61c583830252609a4ddc7d129e250942b9884093734a240a749afa236420c0e991909357446c0ef90829353073481649a7b27a4f3c9f149a58ab2178c2a0498f822a0564ac9497f8c2650324bec05500a2178c3fa85ca92af44442729112925707640ea902e923b121c21f86e8920314c4a0c85112fd2566247ed6b10b0923eeb2893d50a661cdc24d87630cde19b40079767085a144cac693dd2a760c54b8845ed803259449ea82830a661d8c24d91e10a1e5eec081848124d21e9c3dd87af346e17b49ef85c891df59449ea82830a661cdc3b1849b31ea1354084842d001e4ba4984831c8a1b1434282871a91c306b4b67435f8fc60d7a468c1712dfa0dca466d34112e122fe19888be91930abc0d89a88918b0064b5e48bf900653020a5c1cb029508e60768238912330346118c1b30462e7243ec077183e38443078db680ef01dc309860d1801212e1ea83d916e1212644788fd01ae004c226483d83b6080a403c03501d621a23d0d7772d7e16123b7c4fb01c11cd647b80c50576027a364c5590fea4dea363c8330666597a35fc08301021baa350c7e90e9e112c35d86658d36255c27545f580321ec440d97b3050a51d219dc38106760e122d1c62f0c6a31ba2a0c7d50b0d14b63a7894512261474a3443df89221d3c27543c78146128a1d8c6bb317a62d4405877932e2098423a816b01fa0e521aec7f50faa4e3a165c29f05e90ab600c808b26960a0c40e42ab8e661b64347429d88b65e3c22f86a10a2909de1c2896d070d09be00c80512709087e13384e7059e22b444688cf2f0901de5eb86111b41010e39b875f0a821b543c3403f807612ac2379450803b18fc22d4019855a010cb0883d5274201dc00c801d007d08663e6994682675e3c28940b18ffa624a03dc7f127c1007600e8043ac224f0c540401dac22007402185f480f31ff41ff938880870f54b089621274501067fb82b1233100f619c838a80671f8caf9401d803a168c01e401d803a00cc15680b08067007400c807700f6010c191803d00824b5c52083d1055a29e200ec133003201dc03d8043064600f41ae8033003a0104c11821905564b5c51c83d100f108660198133304600f41ae83bf00f104ce01e801900ee01ec02183230082086454a92d714860f440994219877e04ca0d0c71f07e21d6c99692c1109d02c60218a9314f20f1c4f6403d803a00f44fc407d8fc6492201ec01d0086006403b807b064600f402082bd07ae291a03cc2ad14e5010e058804300f201dc03d807d07ae0ab44de4133855a29ea058c3d100870074b058a470e724e941568299272900ce1568032807f01ec2964033803200cc52d801d0032582c53040338032293400c877300ee01ec1918019003a298403c8077008201ec03e83d114564b5c4dd83c3149d007613b8773007e00f4019801d0082010c03d807d0162068410f82190b0a4f1c099826f2472137c376851b0a62192cd08845b2446467c80690d523ee0584904826b01e65cb2137c03f008608642c285d10162068410f8133278e09dc3a68041156e1f1441e95390d661a4c5564219816218641ed89ca834302c43ea87df034218642b88ab70f422ab20d0c7d50fc602c413b803f007a010402185850762174409981a1156e29ec66d83df284e290a0d0c7df0faa54e40d08aac826700f40218219250e04ca058c27704de02c43e199471be60b2a058c26f04ee1d3414e84510162651c165c61313b502c63e287cb16022bf405889db07c628da14ec21f007e010c56e8df30f8a1f345768a710d7e642a137c26f0cca09bc36387df09260a744c5922b1326251413b87210e9a20a400c807900ee) (q (ReplayFast.packedGroup 6 0x18841fe8ca118562a8ca754a9f95aa335c6648a9f197a1864615862d16fa1844ce44a9f999223ee6158ad919662b5466b862d257a2a7a2f6c5ed11f66522551c99b25be2a8a555c7e5338928ee5708ad519ae28ec5558cd494772b5466b833914764b6c91b83b9194206043ad8af50fc65eac5628cc51992182cc9d4af596fa0f4c6554af18c2268c2576c55131892b565768ad4903b1f8c1cd881c95db0ffc5704ad592f232843fe8ad512f232841f78c2a95c332cc56cc3c316f92b56164939919a60c7cc874ac18c222df2555cc2b1582266c96f8aaa95a31f042c1842d001d2b0654f862d19912aae6648aa3a59e2df254fd4eb266e328417e8cd08d370cc41cd835e8b231fa4957894329ca1a6c2c8880a95171f1c49989430cf6203410b838d2c450bf63b5829f07fa0964a8585cf3082028c17e4a5184fe0a141af4a458652130a50bc6cb3249282e4018801253127ee140827d057927de3ef858693d703dcbb449e5877657043de834115911306382870d0982027cbb149d38232077c0c849cf8c5a180a4e4c66b0fa61f024e3c7eb16ca1fb43f58c7307b60f5c6488c2d2d6658aa420c7d110811a3e39f868e936f0cc4b11492184f6588a486c7f30d9a1f4c40e490998262f9c5fa9301173524167158df91a564c046f148618ea668fa33ec6210cfa2414430862b19221ff44b848618cfa1ff4310886125ca3192430c9090cfa1ff43108627124269545e0818b17821ff443083bf121925c695186ff10b524869728dbe921b4b946a248618ffa4c142ef85592622201441888bf29b61c240cd86e310c20db46ac4909920a19f431087fd121201ec42d86ff121a18ac9518dda921b4a8c64849098cfa1ff431092e5191e18ac6ec49058cfa1884482870f078a5efc5e04905a5ee0f145e048d5878a0f6c5ac46d7892637cc30696468cfb1884a3744b9917e313a226c273317d094612886d7320510ee94c851286070c0cc27442b90566662149c43b027a00c2122c02f00c32a2421540058926514a000c67d148a000456a40038e5a12e2000c9e5000600041ed89ea80030014000844d0d660914b26876100c21faccf3899f12a20a4c457c03900761c9c5764001800200e401d83db13be27244e7939f078a182c47789c6889b138401c803b089a22bc39387cb0d02252c1ed892113f62624cc289d2915f285c591444d80721faccf3899f12a2606c149c3db13bd09160008aab0e4e2bc44a5922b06a20d745608aa3031f1d4c9da400580020f6c4f595ed1391000e4f280010e42000c4a58af107aa0f6c4ef83d9136e26fc91d89c8800727943ea87730076003c01a8039006e001400188310fe20d4402f943d090e430c8ce900113ee0d5c8da89993229000e915874b00064ed40304003800601861ed89fa800748ac01d800f109e000c1f686b5151658b45704005a4560004002835128162b043f598351415001649080010d66000c002805f0fe201ec41886b30faa17c401d800f00c2262454f8619087e0e6c1cf972f0b090186418803b001e0184551855906ca28aa030c619087e48e42c185850aba0d5ca1a40038e96000a02fc7d50be2001e3f8881e800b2b04a10930715ea262456c4003924248ac003800500c2017c3f599e7276a64244bd896f089a23541224001904e1cb424984b9120a24243a597ad0e5a12e4482922b0c1a210c4c983c507b2651c3c983db09264c0c3ca86070c020004310890d12e229444fd4001800a000c000862d3212063c14988ae94a301ec1a894170d6663b43bb851d14a1242639684b9121224cc5788905260618341ed89eb15ee66849fe86210c4a2b4257bc9d315d2277a577c3a125052b465688ad9164628f45a04ad180f61fc49888ad095d31b641ae4ad58cfa0f6c4ec4acb8216153253fcfd3200e16648014a77813a065a52fc51d149d291633e83db13e119f6b08867c93ef00d401c803b233a5fcc800467d968a17c433e49ad8e7214f456b93928cfb2d1433e8acb148919f653b807b169a27944d68b3b14be2bbc31d86c9088627dc58e86b50cfa5b744b749f780f62d344d68b3b16061d4c01a803b260e2aec39189f72a1224149159831143d297e53b807b169a27944d68b3b16061d4c01a803b276a267c4a888430cfa2c749838abb0e4654244fb467d8e3e19f24d6cb0300f62d343a987eb135a00e401d853d0e7228f49c993b9163a1acc56b831514be0fc456a8aef0c4a21544cf89510cfe1f3ca788a7e95ab1f543fa863b27be4c12565c3d713ed29de9c586b315aa279453b8a1e952f2624968890a94ef29dc5a683f32a7a112c5778acb152e0f0c4fb4acb8076003cb164a77a9e229fc50f8a77298a0ffc1df8a9694ef18f457789291605285e5658b11142e6614570892915f528f636c850a9417502c50544b9806a00ec249860d097119f601c803b0d6a19f24f2c9e507ae28f41e98a7715d2539c5984af38e7e0a64c3982312476614a578c03900762bb63e5868095d30f6c4f24ae587aa0f1469849118fde112c3aa8623092a154448884ea803300649f54ae380324d3256ec0192db52b6e00c8ce695af0064bd04ad380323492346c0190d192b3600c996895930064a654ac580324fc2561c01924ad2af600c9360956f00649b2433780320cda55ac01926952ac600c924c955b0064a3e4aa98032) (ReplayFast.packedGroup 6 0x18e2078e5107b6018a6a8d16f1aa2428a748c0bf01825e6a747c27507013a3673b8a409d170ad415d871a9d131c0438982c286ab05e40908355029d067e08f819e9d0f20c40aa87fd2b9929065b28b6316be2d745208b689d0b103c02e4e8183f62d0a73bce77037207048684e7980665a7a73bd0ad038e463a73ac705295139be37f99269cdb39bc7368fbd039242a2739c40f178139be0de81b903823f0a736c1c703863f92735c6c10d76369a23fc77308fd1096a2f842488ff5a4cb1d446188fe1182734d58509bd399e0bc942e9cc310bc5a18fe9231e41548c99741225d113e00793b11cce3bec77c844f1c851096418989731de10949404e5f8e8a136a72cc1b703763eda6a8c1c51fbd108ebe084231aa1328e1878ca29cab1f7cade4e539526144a70fc3ff2a2935462ad858a9a9f1dcc6a886c11a9d018603080309c2f387cc2f8e169ca32f046ba8d71122235ea727c02732813936246931c8e771cecc1b4e498fbe60f4114858b27ea2a22692cd251c9132ae0268caa862715e42b38364814f040c57f831301be039401480a708be677a725ca930a1d349607c8d249c93349407e80f51fc5391e1d987c09c5338a40e581d1223938a687381d722c13226288847f1c51321e05185149687391c64486bb190d0ebe5a183ae9c8f1b04cfe44118f561042722c70734310cee3fe833a9c7f58e45a583629c7740f40e990de9c7343940ed90209c5b0c2cd114e298eda382e28a8dc98a22128422f49d580923722295c0f90a550ebe1d789d5206a07ac86c40ef81de14aa6fdd0db03a243fa6edc1cb03aa075c8a34dd9822e0652077c0fd01dd292e1418cb48ceb075c5254425884a116a01cc0390cea11ccab74807900e4d244564dcb8442108493d4dc9809a012c87d427580a609d40454daf9b5e44f40f590da9b6b41948a181df220136be0f281df21f93686a7f91429b2f45cc83281d32201220e8b981cb22011b0e52d907322fe074c886412f866e04ba004c4ab2ec2002444186c311e610d26aec0f701f63faa668c0fb19a1151e23785469ab33d3c7a587c09aaf4014d43907a95ff013c57f4b4393aa2d0c0ec81d5204135164bc8e312a4934ce699921708da4802699c47708d2482a698c27b05020d62692cd2501e603ec7f94d259fbe03dc8b64ce799ce349407b80f11f5d34967f180eb209d339e07980fb01da3ed230ac5fd0c29336e898905703be43e265cc431197133669f98512903b1fdc40e4cd783a6075c8314cd5a0f6074c88a4cd3809e03fc0454cd181da41ea295d54b0a564182536c27b05020d7a3bfd04921d607b48b8477d94da2892377c77f0dde1df2664d1b9217247048a191012e7a470a11cd06522e642e411c9142993f0c3c1858c9e8d9b121c21082210d9a1172381c7030e2a136a651c30b194533168ab91890396445265ec417082645da3a3c6830e8d31c60b08c709973404c84b81d3211503be077904e996b1bac9fa808a996711a4902447b80aa11ec0454cab808e40aa0a6c11502993286a30845b191f109c2c54c7b80926ada63cd12103a64222639c1db03a64472638c16502b243c2637c15b02d24242629c1e7012a0642628c2cd05a2405a616c737334930ae39f87d3248d2e6601d9450972f16645734b95913a5b325c7c7b70f5a05bc0be85c896fb1c0438884d8969f469c13091b0969b12ec0634b49837a3eea5a3c7ff0b952d16a978ba107822dc25a1d0dd224a074c81d49d593aa07940e781e1204527561d781cd0396409a218c42f0862072c0e8902e89d313a44ea442f968610c42174b43a06a43640f6912c962713a458948418c3621025a0cb411686402c2549000968712ac25791f4968347c480284b124252cf680384ab23e52cde83284e52371138eba384e709c641e2134c26904da4662020cfef00812cd635998ee966710dc0184b3186a616f2597d19103923faa596d191035e42ba594c7e30cda2004abc4b27951a4afa592c65d0cb22c8e0bd810f11892c7e2a886270c052c7614a8b1b8cd61cfc38d4b198c2218345e845e18ab217842c44b17823e5472571c04f15c52c4e07589d48273057408a834b02712c46254846f01ee149c48d891911e62a3c93897308467083c1194b0d8f561efc2c1441f883e5d3a529c1012df61424c1f48d994a65d22233c1691f5508ee22084a70475113e233841f09ca5c6422788d9110d2c2eae6964a96131f94a454431839a10c2537ca6f16f12c1e0a193d90396074c8214b05ad0a316a581cff90956473a580d7b30b11177623a85dc95ff040c0454afd95fa40247e281af1fb12bf657e915d038a427257ec1ab0366433a57dc49b0ed2144a57cc05304f2022a57bc53b0a6a022a57ad7130c5a18d45ef4ae18c4a18a45ee42b1856219d447d419d8fea067256cd14322ae2b563ba91649493112c5244ac18e9a0012551c7f531fa206a54fc6010926180c5db818518a128ee2a1942891f733245518cd5147623ec65e4a3b9546335451d8cab07c22df251dcac1198a2a7c2ac86190bbe28ec56c8cb3076620cc3f1880315a12b066648aa319aa28ec54f818107ce2b5466b87ed0c4a2b044cb4aa3954632ac562c7e32c012a8e1e98b7c953f2a7c66a8cc915b232cc51d83fd194230ac5be81852c16334c18f830b22852a7e6648ad9196628ec56a8cd7153e))) (q (ReplayFast.packedGroup 6 0x193411c8485013a5c9cb1880ee84470adc325863f047212142f88745084a02740cc812b0c3a6014060864b0c9a17cc2f7940b2e66015c04e972710622df4341953512da34c442b958504463a5463c8e771da10ade325864d0472121404e9727056e6204077ce6701de3ae47658b552dda336a15bc239067617bc31f82b731de116c1ff94d4856f20c411c84850c7e0cec42c82b70c9619342f897270ba2108cab44b7d9d7203bc7338ecb16aa5bb45a191208847042475c8e671d962d540dd8a40856f02743ef8423056d0cee11c8485013a03242f993430c9a08e42f8972706761a0e3618b43211248848cb912121ae03b4b76433ba6863954353822f12f20e9419d44858472121431f8e90890b3ab42f8823910621dcc31f864b0c8a4b64acc84df2ea210b4242800f16fa08ecbe385750d063bca5bec63f04724b64ba8864b1d5a19140cd85f10c9a5c9c4188ef91d66215c5be4eb3b1de17443618b431d66290277cd40b1d593bce3fc80a91d393bbe63c919696fb0ecc5be4eed891a5f1a756cead033608e276eceaf036e3b2a76cd10103aa46ca756c3ff04721914326863f0be25c9c2e893431d223ab4a2787730dc61b0c4888b431d67650c9104ead8ba21b0c7234e9192f250c2723c9110d2663da66ac8571c8d2d5675c8c791b2e1dd41a94b3381da03cc7dc48758df64d1a1d7c1b71fed0cfe19f803086a733548c4431387fe066a111d19722ce460c111916884730c4c325864504720ebc42b85770af2159c754883106a50ebe11c86450c96193431f83130be20ebcaad8edc875f4d0cba483af10ea1dcc11d85d11497502c5204875ae921dcc9a1823b075e4d0ca058b43049f093c9104409a81629a45a1824fa2ca06a48cb423b891a1bac13f978a84733ab442b85f104761914325864d0c7e0c4c2e887730be617bc02b824f10ea390401687df2ea25f1cc77955b165a102411c424faab62c1c11ccb2d0c3a556c3b98b6916d62d7c5ae87c528922d94759824f0472292c0848275312d093e4da8b33061603047488b550116093c51a4ead8be218fc11d955b0c8a192c32683132686174402b8ead0aea10fc72083af14822cb676c8b2d21a606a4850423b8626192c322863f0c9a08ea775d88d16e60f645e3423b89be518424287730be210dc21f8eb32f8e25cc23f900f232e435c11d91649dcb1dd48444cbd997a471276ec57709bd398eb6a8e629db73e7c78381a91dcd3b6659681a30376457a596cb2d22613b465ab83d516d53ab684c83f710b93a163a282c299b744848808775222932f68d28699237132a63ba91ea8a571bfccb6435386a61f02077c52b01dd2bfe5a2840f156b54bc1eb8ca88d230ae43484a4b8212292a534c8df1da10ab61568073064526ae83d915703be4452204c47f0811256e5ec851d17d11a4e34986130d26183c64148df9356457a189c6450ee617c432586212e2e18fc32685f30bde29a4756895b197a2ad4995839712f22bfc18f83af19b60dac74288df06253a163538c79312e11fa65ed717106221d4ba496fd024e015ca7b87fd00663a143e04ab59da62ad465ac2e7254d2ad6d0f841519b5256e3b98ab50c3e0c4c1acccbd22e610548d843139062256cbb5934306260d6255ad71734ce3b5cb7e8e4129ee00cc7424a698bde17cc326863f0ee617c465a8cb7227e5adc08497f305760ad4b708ab5004a611476c87a70f7a29a4b1181409db317c431f864d0be617bc65a8831196e44fcb5b8109057609d4c2b8859156a0e0265ac64b1db2187c3b98edb0ace3b741428e7919693b7665e9173228606a48e04edb9db21dcc7f08cbd12b65dac1ac93429db33ae456c81a91ccd32de65b8b2e9daf3ae456c81cb198a220c3ba91209da70a8489890f903c245fa768cb4324413abe7fb900f0eea4012532d3bb1d2a299475790a085430a848a481d521d10a860e782a09d973b2c85c4ecf8fbe3902765d0d70eea432a764c1cd20e53ab65b48b6116b62d7ca038b6a92232d747568b6116be24445b24e67a42647043ba92209c77413471d81cd039640a2583ccdb160e411c0e990e883234c840c845378ee619b4335853734cd2c1e0e681cb206525ceca189729107220c8a149a99cce2c1c4d493d892e725cc8c84ebba172068c8a14eb9a4ce45ca734d15d039644625bece690ae2158c2b78b7d0f8139a602b8e68990f06645498c869d6f126ca0f4e878d6a2dfa639cc731d0e40c2755d15103ae438274ace8108fd0a9619982a4996f069c0e08e948d27317c3088c5c86b31d9c3fc945f0fc63284c7786b106d60d62208c3c307b60f5c65b43558aee19ac1aa869286b30d6493e9573082135466a88eab037e06ec7df4eb5ab1211fa759d461087e5172757c1b71fb53ab65ae851d16b5396672c901a9d573fd40db90b49d531c0438884d49d471c0438884dc9d43212c5c283d117652cce1878b5280c32a3459980609d3f0cc493e4e9d906256040cc4425b1de1094a308e449d370cdc93e4e99a1ee464c0f1912e995701246554e8783ae4212733cb0721c537ee6fd81d7039645024b9c973213606947e14e4182e63a1a5a4cb49277538f61e183db18b127be0b389ee94cb068c0d28fc693ff299472189ff1c7a068c720435386aa399c1a989b69d2f4a641fb4e95837a3f5a749cfcf036e424a728d40516b5) (q (ReplayFast.packedGroup 6 0x29e7338eaf03662b62031c063014e05cc2128155004a031c08486190189031e3b980ef28de109403180a702e6055401280f9018e1944d338dfa818f08ec35f816d018d03fe227915680c7029c21280ef28de174407f8da70a36131c1fb80570c3a14c44e287e33076018a07fc4250ee6369c2448e31159503e6053817301de20c43f8941502aa1c24bc940a7885e186421780f901de51bc3b980ff2e7e194405340ff884a03e408495691cee03bc3bf842301fd10c6246933081ff03e421780ff0ca203bc3bf946f08c2182c26540ff81de03e43b980ff084910be21280f9021203bca3784a3085e31a4972442f8ee617c4077946f094608ec2538485084a03e473b84610efe369c263842f16260424a37979d0d2211fc7408a64885f26a465c8431085e38ec0dd8eab131e38e2251c42501f2042473b80ef106238b4972876d0f5e128a242c42501f20424077946f090a4b94634842501f2042441880ef090a4b943d7876d1cee128e39a865e890b17c421280f91cee03bca3785d10ee6121411d84a30cbe131c084979d0d222d0c74644a3890a39dc2f880ef0ee651bc11d85d11495121607780f91cee38a2156c1db03ae40ca07fc5fb282e04241918281055903e673b84250be203e4242865101de51bc41887730946556cbf480ff2d8a4b94b9f82ed0f5e134cab495191dae05b62b7816c894703bca378773160e2d5404e823b0d7e0312242c42501de369c24292e51912121407792e50f5e1db46d38489084a39dc639946f1062572c251448581de109473b80f92ab6121420b8a6498d331a4644c4c707ed31a674b970a81f31094077946f106203e463492e50f5e572c3288c8898d3109407c86512ab603bca3784610c1617c4265c5d10c36138c634416d9c9a1b8c2b8949281f303bca378da7091203e474b816c81f303bc2128e7718e651bc4188da7091203e4972876d0f5e572cafd84a38946031207ccda7091203bc21285f11cee31cca3785d10ee6556c2a6823b098e132c525819b2f3a0a6407c979d013a1dcc22a97371c922902525d46f165a292a6d3ce771b4d3a4675d91729cef1094720c107356117e608b90e889c7138cbc09746855b1fc4a0b85f9055a09d4274c7ab070d03e607c90d288ab071c0e090ae81f348848c891c12106446c90f920708aa03e4274469584521a5207ec0f101fa4192639c10b0cbd21667658e67035e2b62212c0ef1062109442c98450ffa049c42d87091c821c24ac285710a552166212861918e61094077946f0ee621643bf973f0a62029a42cc4250ee617c4077946f0476502c42c85d11cda6254664c47f16262902639c4250c32174407785f1084a1dcca37823b10b231cc32f853108c2197c2a2853128de502c520847f1992506c589485982fa53ec21287730be203bca37823b02fa195c32984df2816216494c94190ba23abc7658e67038a391ea378773040a290423f8101211244840f692549a63186432f4cc9a816332423f830f232e4484807968d22c931ce69886511cd92c4e639989094cb43e48ca81ed20ad11ce83291c303e246ca212c0ef0ee62c4c23984250ffa216c9728e771aa1109607795970849029e64482e7063e5f9ca8680a6884b03bc23984250eff32d4a0892a6884b03bca3785f108e61dcc2f793311c8e15bc58985d10efe066c2128b4b2b45109653284249c8f11cc5898e2d81de38a63b98d518cbe17bccf84473962603bc239959f1a670db41ac4d259c523a62239c473122303bcacb44738ee634943288489162603bc2e8854d020a51bc699847312f251bc488819b090a0c2c1d5447388e635447238e2d076e066a723d46f108a391a699cb2d084934960778d331a4a25e43fe92e512a534967188b1301de51bc3b98d2529ae0d62692c0ef162634cc692819b076e50c2692cd311dae34926d3c0ef0cbd34ce0778d331b4e1ff442d8e778e1237ee2b88e409b4f34cc077946f0be21dcc6d3848d0dd61b8c2b7857126325782634cc6b18d251046324da7962634c4077946f191217445aa89109a6703bc589865e81eb03d407b91bc9627194c02b85f10cae05f4077946f0ee60814a7d81010d7e3abc7658e67038a03bca378c8908c217c4699921716263b3c23f4d3389c612bc5e54d259a4a3ae47658dd915b134c676e8eb899af04142a64c79805a1102589cd33222a40148659201242a2c4c83d4b7d9fa606dc84a49c5906205ccbab485d8e421c8c5ec477f81de60ea242c4850efd216632986572b311a0e0de81b91f91121666b986d21fd11ce862847330f6075c749447388e6076c0eb81bb202111cec3b81c530f11156239846d23dd113e83d81e7242910964888423885e10c415bd0e903ae458a156c5fb0bf20ab211cd15f21a606ac80542239bf6448a077c23901de047ca8e822301de15cc2bb8454844708e4077811f2a3a08e4077811f2a3603bc2bb87730be2192c2b982230ce219b433587090f5e2714776885d34ce25b432682b734ce19ac3368465054e113c74a8fa884471ff411c80ef0ace088c19dca2103350ade5a08d8d1c42369a111c0ef281e08e2077c48501de18fcaad40ef8c8a1dcc11c85f101de121402b822304761fe4a8e848d106200b4ac087df003a3bb2111c5f101de08e4242877300ae0274ab480810d7e52c43fc87df1d3903be32282230c96) (ReplayFast.packedGroup 6 0x1a42403c047100d3d7e3849a430a313d7619c96528e1b2a24b2047058e0a1c343c3437786ee4c4a790c7cb346127164e291b29bd73b2c6f58eae991f676494c8c8e9e1f3c3c790917c9eb33ca489281ef21b13d5ebff94172b413d566378c71214d3d4e131826d23493d4659980eb20ad083e1078a1c9e971204b838af89e8f667497d4f458f4e1ef43dd8ad0845f0884117847a9e8727ec15e8f4186ae0e9278bcf171e7a07848174f3f841e6972470c8e123853c5e0f28f3c91c3403486a91d711c2543c4644cd98ec61b4c66c4dc99b923c5cbee4dc98ec61454bee86d31b913c3e7908f0e9e7b41c48a381df22153cee3699a5689d31fdc274881e9e73057c0b2816b211d3cde3b780292ef53cce20b8415235d3cc679881cf30dd3cc68a381d920893c867908ddb21ca077486e4f2d902e204c3e04f2b8e0e1c3c3c54f2983c607a48764f25a262415c0f2917e9e47105c20591b29e43073c0e5910a9e3747a40ea911e9e3341c488581d322f91e8604e87a09e2f12042884f15822a4df2789c6c114251a5639f86949e23527cab448f7821623dca3c84ba9e1f44b40f090f49e1b154424a964e9e17166442442f98ee20be2781c7b10b050f365e18c1b079a2e02597cb2f037a0704805445588aa46440dc90d29dff1c843928b849df31dc458e4d359a6a2ebc60d83c917853bd608595689de7020cccb446d88da47ea776c7e32af10bee17d88b69dd74b6c1d54b95972a22da772d6e507f20fec5c54e3b8e5e38ea76ec7c529dd3b5e38382f69d9f1f1c4064ebb8e9a64e43044a45905a2912759c74d32753ab6198839b29c21fdcc9943a3882a102cb6b880e87430e8c1d0441188223baa755c7a90f62206a74ccad710351a4634891709d2f0f645ba4e958fc6161a577caef28693a4e14b80309d1b633c3fb87d7270d3a1e29997bd31ea1c3c15a982c9d03125449b99549cef199c38f922e9cd72d8c5b486b716c939a682981eb21e9396639c92f0836f1c14386878c825f435480681b723290186097806098a3458c80681ab21a91dfe72c905085a339a48558fe7035644b2166cc510efe0b341688fb08eff1dfc7d94c5198a206ac73582cd05a240da735d03b059e44da628cc5121660b3c80c4e699cd242740d28fc49cd306dc0d18fd89cc31c24380861f0f0d39563b0982c9c9b05fc9954e49a23263348ae49ff891a12243c740218042007c0278051033227fc73189b49c8f0c6418d808a9c830fb41f88c3487430e840454e3b8e4e23ea587ce21161d2df65be90f885d30ba417186b090e31c8443842df85be0ba438d49d3b0f6274c88c81d3210138e60f3904a9c5b46a416682d120b938a60f781f12065387e8608fff035645226d7cdaf1c3e07840f290329c3f411c0f590e89b5f41cc88681df2291292e6d78a4a875f0ebc85c4dfb9bf63b8c0ed8e649bf707340e88e7c9bd706ac56c4de5b30e3262424c8811092228a6e7cee520f5052e08c814a948329047818ec703d23bd2532ca65055b0ab4ce54dab824a54726d3d1e7223607ac8414a678f7a299a41ec0ed107935463e292c4937b1efc4de4d2581ee6a0a66bc62b32990c0e39283028297056c0a545a38c52168a664c7ef307130661fe8c1899730564ae14ca98c7e62520a6c159029932263fe8e1e98e72064bb54c6f82c231ba260c71509811b763fa94a4885f1b742174add809e2b72634c751295d2d56024969896871544ccf4a158fce2852332c7550cc902663e4809896270144aef44d78e96135a57dd1b3228607a48e14ae19e123ba40e88fa694d3487c8c881d122bd292e82f902503c240e2520ca4103a2077476a4a419eca073c77149d383ae076c81649c59952478a103c3ef040d0fae1f599ac93531c443848514931f3ebc0e29014922302544e9477f859e3fc23bdd2152b22470a39ace671d96071475746d18fbe574a348c41322e91a3e3478ae117be18bc5f6468f97f230143118bea81df39ac0774537aab65b14ba6971109365362295cde50a5618a43128dc28a57373c3178dea89974aec96083a8894708843689298890b5d34719971085eb1bfc38382f4889f058409b422f845e395221dcafb056d10c6be88e6c885f08bc3474425abae1dea204ce8711f50ade24d95990876137a127c24f1cd207440eb90e2849f44ac87981e3231908ee7ea8fcd03c63f9a07cc0f9226243e40f1919482db0414a2240f9856e072c0e8911e80c7244403140ef9ee236aa031c06302da03bcba480f90476102458b877328de17c4218940b2ab615cc2e8824e881303bc03180f9047615cc714416d8476018c2b985770ee603bc07c816d1aa108ee03180f9021a05e410240f981f2018c58b842f01f217c4031877301de51bc11d8573084a556cba485d10811093e664824f08462d0a204d40b1992108c204442f81de018c2b980f9084a1dcc32f84891595109672080f8833f02740cf43559682138c5e540f980c615cc2bb80ef01f205b62959a3881f303bc98c816d00c65d242b985790aee17c4077946f0ba21dcc07c94230cbe031c1aa83f7b076066a1aace611d2a34945209a4914d105b62f886570ee603bca37806302f2081435f8573010214dc2b38579106217440b687fd06a905b6102877328de1afc7578e672e92391c0d98ad9006649b207cc48d307a1b8a063c48919ad)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b6c83a850f0efa27324e8c00f085a19ac3368d8d161d0ac6007866b1f52396c1588f1c85835ad4160426f8be209ba160c7130e020b04007842d0cd6427a4e6c68f1f49199660683c5177d09be3d787a7103e3b6c55381770a361df43d7866b0e0219b43d3881b16421acc06c8285287a4ee42a58543157a025c13789e9352a275c4e889cd0fde6a9c22584910cc92a9e3d787a7103e3b6c55387012cce3b6cb5a8efd150e362e38987bd0776104204fd6b5001e10b438487bb0e261c046c58109013e186415f80c89dfb3b6c33187af0f4e206c77e90be9f0b3c744618f349dfb1c24380810921513a9e9f68ea69d8b003c23784711f092b7e6cc8b66958f09fcb114aa7873616f23bec5f10f6a3d1477e8edb1d8a1ebc384866b0e0219b43d394151036207c59083e90d66036414281770c3650f49dc854b0a862af46e3809704de3a0c3be8aa7158e4b8c56f50ab8f4e1ebc40f881b0f766a5485585c49dfb42cc3d387af1dfa207a859cec50cc142ae83a8ada9dfb206c0bd87090e0242ac9354e7bb55a168c73d4ea79dfa057c7534ec59d8a191485a4ec58f5e1e9c40f8edb02ee3b14a78926c9d8b3b1438987bd07753b6e007842d0f762092762c7af0f4e3b1476d86470c8a206c40f861901c65ad48598109217f53c46c550b38e121c4c380878d057e69b40654edb833642cc76d4ec5a166066c721d6e31c8606c476250b58f6a17c47a250b38f5e1eec3de87b50f4e19243268ad0a15b2a1c20850aba9f642a63c69a6ca14f0ae4b0e50a38ad60d92573c19b2ace4a3a34cc69915cd0f2e1e583e318b1427e6c69a7311f501ce03a8073346d42763b0908aa10358248454f2bb2ea4204bb38f2a8a0b06dccba42e18a0a1d8c27f82e10f19426e2499488a12f1e04cf55093998a11d488b501b8e661cdcac1966b0f1d3d4e23a901a9e4b2a242c341a99dd23c240d48fa0969f3d4c5a741d99e4a07640e79046a123021c04286eaa11f2c5c22a4c89a12a074c80f474783564252266ce6f057a39d49588236871713343a3438587160e12055c0ab0331263e1c0960d04b51dfea7f8c88837f1dfc0df898ea11b009c00f802505362b22824c7390ec2615c085967098af061c62b47838f021e0c05447db8c3a1f6a599cb33209242ba0d1d17f2182068c8a440e781ce668c072508b8f1e56b43c650858f1a1e3c3af86e8996711dc23a8cb28fb71f6ca279458a1033cac35199749ff33fe462b507b90060e1a7dec7a31f7940f6544903ca0e349dc22e4ff9830e32025a3c0571ff12a8e22c8b46813f0094a1a809e8beb1fd42e38f550b92015455185f4a0c306741ae86c9090209ba407c7e52c0a203a82fd6f50d9a1b2282ec0370076430a82ccef51cd9415682a9953226141560d381bd1fb941468ea90bd038a3fea7e2cfc5209f07240e38fc8a06f40dc0da81c72141413614c94789ea35f2c3414d53b26a5b0c6a94b33837206b489846838d063fac0e190ae8bc32ccc7a88fea8907156423e84830b8a1e8c2f05049834e428281ec43f0fbe162281bd0d3035a457a0ddd0b922e606ec8e041a5834a3c22716ce2d236646941699064a0631c1c9d4502b8ec65f6c3c641a59dd2069472e5029821240a280bc559202d40a606d98569f5b1a94d2b403984d600e2638cf55293506fe0df81bb1f591e962559354813f038c2c487a5013d31be6378c709947328c16d415388ea054a550c5c700aa2a82242c4df21321214c344f558f461ea42e44c7198e23d540af908ca04b1564bca93049e973d2c35286bea03711ac23891ec995f212c657500fad66403a69cc3d31a71344e35d86c11a2540662ac995f31c9405e02d85730b91405623a8394956b0f0c55a5011adea4a44364500f85321d0c7378e750e35134eb4782da81b7042406d84d2897b161c25e8588a01305d4a17500182ea5cba7fcc4bf0b0934e61e183db1a711d5e18f87569feb1d9c3fc852c9f2b1d9c3fc8f949fdf11847f74fe58d663f927f9d40b2c7a3ada75dc5511d753e463078f909f13109c23149378aa224da712c0271f111d5e1f88e248cd319a43ab842a9faf0f6c7eb402f805e117a7f8c5f10faa2082725caf71c953fbe9a284629fdb0f4c6b04fe987a635926a1c3d51a853f96a058e169fc71fcccf249cb8896272a7f0c1b921a93f7ea3f831f236530664008c1889b7150c39b84da9fb70c543b299909faf0f4c6b44fcf87a6352a386c7d50e193f3607b91d29f8f39b4a078cb69f6f0a3c7db46db8db662d235ec6bd1f0d3f1680581c321a53f0e7ff91e7038a43027dfd59909be4a64a0c4e179c2e61827dec7b10b113eee31295389f6f0c2c3918c689f6b1f144054d318a6234c27d9c3c31af53ec63fb99e493974aac16994d0845348e4a33822913952076359881c9f5f1f94c824fab8fee53c44dc942484ab1dac12a86b09c0710b46678e030d662d2a4e5c74513950d164a187c90e3e1b041a284c29f37611cc354f958a5a24ea7c9c7df32493e2639e8f889f2366fcaf892c89f17156ca4c4f89887e1f7cc1b4f8781e248ccaa4438bb0960e2a7bed8d731d914b6391852c86530ca45234f798aa2655a7a2c7af1e893dde3f987d32bf923de065925b11ee134c25f8737014213527b9c29f32953dc607891d29ecf1d947b1c31530593d8630780049e670fc453a46919e66) (q (ReplayFast.packedGroup 6 0x2f6c52f8bea85633c3c1588f591bb64372338c5c50b8e1ffc84894548cdf1f94d05466d8ed62c6a335cd9b0a3a371230fc1dd1eb117662ec861f03d207740f890348c3f1764798912d03ca414a2ecc5d90c3e38e4892461f83a2076c81d45d99e6245f2152d8730549165e0078b4903465d34ba98b0683472d240d1974d03b114ae1f583ed16b1146600797528a2f003cb2044b198d6147462f448587b661d2241c2bb227d11961e28bb88863317c0fd8bd8802f11bc00b4417a0c24da20ecc3e703b1102e298848487d3177c81243cd8c4a3aea160c1811e2d008e01480228567122424142b183a23ca2137cab51689092639c8a66848b1ec44de40ef85663cfa071c60d257a4c543c984930f322654300400988de002206cc59516a9027e3f78b42812f20cc4f240238046091203ac623124d01ce24089e080d303c452c405788d631ea029c431165901160e28b1080431f54580400f801e008200bc4ab01ee5d84548852e801f011400b800f085a01a4754402181b2011400787090e02008432b80530f0e1df4077405384de19b433586e3008a195c2468e60808b005c137800f085a025c029805500e6015c03a84a71d463c1c2cb80452d6a274203ac09701c6008432582c10562003c12484b11cb6038c04b802104de01cc380870900de0154388804f0c96146403a854d013e1e22160c70900aa1c4402785190f761ebc97f826f00e6014475f8e7f1efe4db47d142b18f761ebc97f826f00e601540298051002e19b47ce8f2f1ef66abc34c424984de19ac3368ab915661adc55740979e0e092406c87090042038c32584890e020ac42a585390f12025c2ef85f326a209d438487af10b60fa4007842d0cd619b47d28e211b1a4d6c6ff42b1802e003c21687110e0219b433782b1264a41c41588545001e10b400b8ea3094e192c244866b0cda015c2f98a5d1586097402296b5150a3e947108ee71b1a0b02158c64b0e22122400785df01de12c472d8acb2e9a3d7a077c26f01de64d2124c26f0cda19ac371802116a22702022c045001e3e044f78f5a81c70084336866f04920ac406c8017001e10b475487090e02038c7828efb09521e1c077c26f0cda19ac0778da930fe36b2160c5fd1bfd038e02282b101b2003c3be87090e021e1c007842d1ede005c754826f0cd619b47d48f8d01de09bc007866b0cda12a40718da91b5a246cc3f88f30a2e3dfa158c02104de1c2433587010cda2d443c686e28493177ccec40e3895214ba06cc0171f3d008612480178042194c00b9a9504de01cc02a805300a219b47cb8ec11c422e5c7c0409f80a619ac338953513a10086137801700e6015402980510f5e1eec336809f25fe00843288e830bb1008600b809f0cc215cc30c96b70041027e137801700e6015402980750cd619c432286471cc2027cd3389d11f5254d41e69658813f6a54137807300aa0144335866d15d62c54595987f1ded006635b8e00802f005c07180d90ca2044400c86550e121ebc323885b05621524ca2967d0e024e4c6e3826f0a56027c78081a7037a3b8458b8e5685631c043d3883f04de003c335866d0ce23c1c7cb8fa9008a11c40b48e1d0562385cb5a896d07aa0f647c240e3802e19541604019802e19440714017802e15cc2058709002e194c137870100322d443c398112d4100662058709002e194c38095ab30220062205c0170ae6005c3848701081619ac33895350f7a0d841378b510f0e09bc7268d528817005c32982c18f4e1ebc3dd87bd1e0e105c6ac42b188163da200bc61b002d0066137866b0cda1b8cb5040178f5e1eec336866f002e192416082b102de038c00c8add34f226a42e28e2308b9006600c816f0e221c4cae280ac85630b0400b864901c605d415896af08ca19bc33687bb0f5e17244d484631d061c2442d83e904de1c4c3de866b0e02104495983e729f639ec3c687b51b8636f46e0838d13f11196a7d8e8885630b0407187130f7a0eec15884108583005cb5880e2813f1c243d7885b1399005e04f87bd01c6047402d80171b162b9c1b687b508ca588a00bc0171186038a158ce89150e5ad470c409f802e027c07188c30582119413787bd0562187c043926d2c4609bc30f80830502104496d831c91872a1cb5a8e1c879b3c1c0de8e5a858309bc384866b0e0219b43c687b50dc60b0204fc0170e261ef472183bb01c6027c70c87130f7a0eecb5a90ac813f09bc38487130cd61c04336878d05861b8c4f4409b9c7a0f3200bc7130f7a038c52e83bb1d8a19ac33880170032016c30c809b0686027ca9a913f16260a9c1b88f071f2e3c7479a804502d2230a1e6cb6b07970f145ac409f8e261c043da96b5057e104200bc0e314ba0f2c70c80e314ba09bc3848701002e1e1cb508f07034e3b9a00bc0e314ba0f2c04f83430cd619c4a9a8ea7002e1c4c762826f0cda1b8c1e682a7127a3e121e6c7090e021864c8943cb8e261ef41dd826f0e1219ac380866d0f1a1ed437196b534ce0afcb888e63079a0f2c61749e9b4ce0f323dac26f0e1219ac380866d0f1a1b8cd33967d05b509be2f8826e8efb12a47c6426f93d26a5402a805104de1df43da89d71d0619247a249e984de27a43da8aa71e8927a632b89e8954f09bc32a89e98be21e9c3d7881f0f6a3d14137864904de1ebc3d3881b21561c24a0a871104de) (ReplayFast.packedGroup 6 0xf14c598a9e831318fc31e87108007003c30587c5328e264c4ac88310962000c2ac87fb31ca4c1422188d90f3245ec33e87c5328e124c4c593030c0a06040c5985d00b9000e3e2994713164c0ccf789931086000c24988c30aaa181c0c4818b041219f2461c605078a0604c2e8bba8963182c310863f0c7a12c2188c00f10622f5c5b483110cd62fd43fd930511b245ec3f183d5176119ae31394050f9a1f2c5d88c0b07b252545c1431193ea27c4310863f0c7a2f9c5fa851d27fa462490891f1127607f40ff8471128a21e4188930a8627182c33086210cd60d4c189487b801e30043e29947131648ac5b0874d0fca64f4354992f0f120f9c1fc8b8b0ab22ef417e9a4724862ff423f981890b7188431e940716bd0d4e3e299471322250c4c9895916b621745b683530e9a4b84071855916ba1884b24893d16c91c465e599a1179912c63e2994713164c0c4c989130926501c30284b117b919ae305862106261f14ca389931316244c981922b327a2f6c24994070c0a2fe431d8beb09631d3c28e9189039a13ba189cbd701c63082100c00507b6080464181fb1b4619848c19189095614747f58dd12e9a273431d8b072e922cca100c00f07b6182c1898c9918be080441884b10cd621ec63b466b9932154433598591ef20604c2e8c588cd71c8c49d89450dca310c1eb98ed18621acc3608b4b191512c662f84930c4218fc31e8c6b09621c4463b420198be124c3918c9919361c24330874d0fca18ec310884d18d612c44cf899b1f22462442192df0402230a189c00f07b6061442d883103f624fc189866b0ab21fec98288d90b121f8c1e98d408cd7366c313912d03361b941ff8cf507de45f2189c00f07b6216c4e0893f03f620c40c287230d2219ac2ac87fb31ca4c1422188d90b121f0c3f189cf07de0c2c4e8867d225a0c4c8be49d18fce1aec7cd9a1c939f1b94672838f0db619f4690917506da569a36dc6db0f3119ae0fd87fd0dca340c1f783c31aea0ffcb86866b22f124fe0fd81850c16188431f863d2262460c8c489bd139a24fc7f588b50956364c500896d92f233d242dc9c1030a0f6c30586610c4207ec8989183231227347f584ab1b7225b41f9863b10b527364a68b17340a55a42c48eb90fbe3bca4e0c00f030a0f6c3058db703f6263441889c10d2237e43fd930511b245ec3f18fe88d23003c0fd81850c4e46048c3912d09563f9c4a69a052ad239e434849c19b6e18fc6f1851d231116463e299471322250c4c989450e42209c3a586bb288228c426b986b316a16442ea82632b1d21ee3fd930511b245ec3f1848484131f14ca389911286264c4a2898b0e42209ca208a3109ae62c4c3598b52f5a0f640b5804b04c6082443d97ec8f331f9c38045558f32155433e87c5328e26444a1899312b2510426b8701316a05acbc349bd830a2c7cd1d86050926363a4d4c621030a2c7cd1d86050926365431d8d9c932b4a7c58f479598be124c3a687ff2c92171463584b1088618a4afc94728763163c3a6862d0fca64f44cf899d133625644a2894325be273cd1d86050f2a1bc42498d93157e2aecb2483b11b61263671b8db70c5a124c302886d0f3626846c4933729d638ac17e8d2a92db18b4759993d1b36266c2499964927b1aec40195dc87d3047c09283e8924f449c89484ab1fa9239e0b5901490e318b443848c3896e5a2c302485b90b668ec28e886d1b722684354485b9bce364c3f2909a8e236684350893b1fea3242384cc9b0e9a1c22073c00f11b2039c5834245823e546a003c18516090016002800715be1982003c7d510b645ec305800707b6383464a8df51b661df40c287ed09260fcca44400790b6198400788250aba1edc3ea8245000e23441ed87111929216e2b587a710b62ffc5ea8c1b16ce30743168adf25c64af45f29337131a3044b248bf290b7003c2b587d52c820f6c1e18d8687c3061484d42459c6a0f84a788d62800b09142b587a700091ebe97080e317951e9e3ea88310fe20d443de805e800b09142b587d50cc21ebc002858f27221fd49b487bd14f23e647848f751f1e3ba407d846f1e3e119c76181cf06da3daa002c6210ad61f54305974906a6190c28b819b160e3314ba6850910b61d343d3800490b7066c5ed8bf9179229fcb4284ab22991ef6007817728ae3cb23ddc00f10662884a1747af8f5e1ed6a788d388f5f003c122856b16dd1e9e301874d078a1c4a002cbbd176e00145dd47938f122fe43138c048f1318b43198bec8e27300c5ec800517ed0d4e5b08b5b16d62d7c5b6862501c5091600787d522f61c4c33088250f62206c3db99e511a2157440286610c421acc37e85f9300a066c82e8c6f050a21743db854f06a6091430145f998de331488b85dd125a22543c481372afa17e23c4d0af2142072c84a460398462f6c5fc8c05280a1f343e58bb5181e5254290c3d9170d0d4e310860b108e1d34321879303025474a8d805914b6339c1a98853133e266c4a292df0752180c5e78b3d0a421e223c9c00f198a2c1c76991172126572c284836b2d7235744ea88830f130c4443c46fd90ba2d845ad8b6b16be4ff4071893b16da251403d98a516b909161ff86fd04891c4e38988248efb18b447347138d06253459947118e225474341471196925d345834709990631dc7b08c5e8e031d2cc9f46999846))) (q (ReplayFast.packedGroup 6 0x142c76e872d0411142e5eb8c0117ea19ac5b4420984122f3a267c72f0e5a2dd2258cbd718024b8c5f343df97be2f74a038bca85c3003c419860b0006028401086210c861d8c1ef981505c265bc189873905320924c168ac914f609ecaa682368627212caa6833306263b741f38ae707710b8600798150ec620cc39996090a161f7c26793b905c21acc34a97f1096215541998aa909420ee42c483e72e922a6c5838b6487bf20cc1ef43e997ae30049fe8bf48517218476e8c1280431f542fb80210ab21fd4b7a93690f7a0d72010c0210faa0f749b5862107d2308c9ae8bd91806303460a8bf7178e154424987290ea6180449d886d32d60a2c5ce8f6717090fa601087d507ba4dac310996f0cca1044cc187cb1ece53c4739965b0fd60f861f8929c8043003c2fb87d5004215643fa96f52c8a4da2010c7d507ba18840108c2317b2300c60a8bf709261544300886d134221841f98b6a8043190ca7880210e96212a1efc3d907aa2e1c5da954d07bd0a965b28bf117fa67bc5e940a1801e0a94050809b2cca1212050c2a50142182c1ed83c307a624f41f9885b0fca0fa46bd8d6b0c5a0f821f4c00f0006028415283db07a60f5c49e860b10b620cc46183e9117e4b6c6a5862d0cf9230e007860b0c4218ec584899b25be24fc7b3867d118524fe6669377197d24f600799832cca35a21f4c00f10661d8c1f4874b117e32ba25cd9c509711e2e399878a9273646c42748c3917e352a42dce11030a263234ec62d11850fa61f4869c8cfb061449c87e510b668ec43689a129da19f249cc1851bc634ac48ada3b11cf528450048c38fca1f1491a92ce90b737446c98cfd030a124ca6694ec81935d3406480cb0846009403f81548f870f6cc33476d9bfa189c70a474b849250e2388c1850b211c36ce98e148d4731dc3128c828d4336ec3198c628d3b601464344b1801e601439987df306e02a425842a58142000c30586610c42190c3b182a51ec61a7404d998307b61a447d9469d801e190c3b1982d06321ce4124829924ea1a541dd98050156553411b98528d2b003c39c8833211a1d8c93a82990fbe1a545498a89012e047c2c442a5854a1042303c3c318b10a9665780030c0e1a741524691830a1a42152c2a5001e0ccc3f1883315522d241dd83b91442428c81880ef2bd51a7633086430ec61cccc8990548c0f32bc00186610c8620ccc0292d90aaa1d8caa6951b1ca6181c57346918b2221b44d0867d07f629d4a7687e51bf119f65848d2a8c0f003c96c98050c0e1e3cd19976700fa1a8c2b5833a8c0f6014d2e800f06661f8c419807d2146588a2c8c60512c6124c6cd4555801e1d8c39996090a161f7cc1b82e12ece553472940a1800617dc05087f5064a67943ea85590a471ef4b7a44b1aa9a0662010c7630faa0f74c0292d9004216f441287b10aba10a4192951b2ece65d2010c82300425d9c08f951b1ca5028600780030cc217dc3ea86430962066ca7887f7064a679436f839f135a5cbc4128b490f7e5d3406480a119b112c600780030cc2190c3b187d507ba1fdcb2083250ab6157436f845f302a2aa438680a31ca50f7e0078739142261ca1e7c3c5176d0cd61e28bba86270f645c1420997b6553c5e642019776553c5e440058f8a651c4c889431326251439094411462135cc3598b50096098429188e68007003c002800305b608047068c1b192a36cc24982091c6a20c418986911bea1fec98288d922f61f8c7f643139b323252104cc95030a182c316860510da26845848c948403003c002800305b6182c3e283db17fe2f545b38189106208046f9898b260667bc5f987fb260a23648bd87e307aa2eba100c6210c7a501c5f9418985b63074316954f25c6521c95e8bf317ca153c99b863b2c92304200cc72d18fe0b6c3e2860b0fca25fc4c98991131625644a1922b324237346cc81890c6637a42ac96491c0a1d4c1e78d771006691c00c95dc831331fc3f2992f1a163b7499b83f91c0a0bf46bb4003801e0014305820110ba000c5b58c03183e2f640c4883104120c4c5fb85590ff66394982844311b245ec3e187e317660e3c36d8c152c92569c5f4895b06da18ac8e743138926189c2a88601127624e44898959128a250c1898be907be6574c528443166a3052189c94512b21db41898c150ff2569c1f386e525ee2e747db8bc686271fa43a586bb0d3a1e64ce292d5047a110c5d98b85066a677caa68a9284132f6424986210c7e18f45f4895b17ee1a84cd08f95182906266018bd90926307c5b5860b18461d3431687e5327a1c4c4cd92df0c0a0fcc330863b17d2256c48a81cd2311000e007860b000630045e7887b0f8a3014ca38831132625644a2818917da156431e87fb31ca4c1422188d90f3245ec5fe87df2c922fec5218bde83131f14ca38993128a27644ee818917fa1d9c10492f706230f145de42098ece1fe4310863f0a5a2f7a001c00f0c160c4c41883110f8a651c4c98959128a000c5ad885b04122d7c2ac87fb31ca4c1422188d90f3245ec5b287df2c922d8c5218b5c841326cc4d887c5328e264c4a294070cfa0626c5885908007003c30587c5328e262c98189911286264c4ac883110ba000c0c48209179a15643fd98e5260a110c46c879922f62f4c3f187df2c922e8c5e88bcb071e1b0431592c32c6508263138551163e) (q (ReplayFast.packedGroup 6 0x44c43a597cb0ab263cc7f58e2f016a1aec670919705321b8c338873f09e51bf639099708cc307ec8ca45f995323ec22cbc00f2c5916366fd8ec6800718640014589b28e30722bdc2fd0755068e4bc87f129f253dc1ff83390ece60142c6984b0345121e2258cd687d353ac99b8905327a389a1eec62d266e677471341a3b4ae208a09ac69d05b6061443840218e9a1d4c7134003801e008441880030afa15a42bd81350c7a1fec2cb9753260904d600185690042068c1f48135001e0f3c5e383bf00662eca1e7c33506220f2c31383cf280e682209ac3e9000615ec01081a3085a182c1a8807b0d66121c5ec8c0317ee2f1c5b5988f17d224a458f8c1512760f744218134890f003c010805f1062000c2bd866111a20fa42b4857d0346121c1b293ca890f066c1a886b3297a198431088050bf21bf21f4c0030af615a4010800f2be904d609a8c1a84031c843968bd48043068c001860b0ad200841f48201090e660c2678bd91806307c5e384930fca0fb45b5862d311e5222267c60b051614ac3e284cf179e1cb476e92ed15ea59245fe44cf8a560f145db8b590e5a18b476e44878c16188431d9983099e300c60f8bc717d22dac3f2858884030fa401081a30c16660c1008bd918062fdc60f8bc70c4a15441f693f92496540a100c66f0e2208046008bd716d228345e243e98042068c1f48bc729e265f21f4c661001e000c0d1857b004215a41f485f70fee53c4852881f064a4f9c3e09577073e121c2088e472f890fa6cc194f107d22ef41df8ba887d32b9431080e315bd008600780030af615a40d1860b07d20084921877c8e130d4c316870886a70d4c5b3477d8f3a1df438987af8eb61e223bec79d0cde0a943be479d8e221a423c4d50b07551df61d8899b10a221341f3875b30ca0eaa2aac66f0aaa0ec44cd93148b234b843d78be48aab2ffc16d8c1b2a9e2fca1f4c00f0302000c2bd85690346182c2aa924307d1142e5b2862d17f90fa600787110d220fa44cd9337247a200428543e98d224b7c1d8859118050ec643592df07d208243e2940c83130ec43be8bff17aa06245b3477d86a621c443d43b19836300c5b583b1183d1c463c982a516d91c2643d8bfe86a72d845b5835316d11b3660197fb17d11a465fc8c2317b63014a038c208c831c1c38787868b2f569c32090188347003c0d180030ad2165c0198d388b2f003c001857b0ad257d40d1c1a31c7a000c2b4857d0346165c242800f066651fc510836f24f9165e0d187c284931c2464a41a38cc209240cd8597000615f42088f67080a068a124c00f0b2e000c2b4857b07b60084921800f0afa20cc30586430ec60924348853d1abe1a0a348c62125b61a44c314249801e1d8c419842d0c161b3439c824905324e4c38d84a12e4a29ea366cdb90d9a1cc46704021801e0084001459787b6165c0cd81fb0d2a44c22cbc00307b61984310883303f610b4305857d0ad215ec2cb858f0c76172c3be885b07e646248c590af161211d40b289a10bae22cc4968895166607ec310818103e60f4c65c45978af615a42be8d990c4220cc0fd860b0f120fcc2cb917f33ee4b641da899b0d064b7cd02982f1e220f4c38895e71a951e262168db91c2a1c8c4d4893b1086542405786828efb36e471a8e151bce26a495081348e971df43b646cd9b72385467089a909261d2a2e5c00f0c761fd49b4835d11a21b342e5474b816a4b1a394ce0f0c4e37da00cc0191b3d155600780218af615a4b20400380060084cc287610cc218fc2aa872918062fdc5b58be90aa225e4a7c8b9d318a2f1a394c02100061ca4397d62101351ca62aa80210006198431f8761330a1ca45e78bcd179615444bc94f9171a63145db47298aaa008400186610c7e1884cc2860b0e5a1ca43979621062210447b3874b17ea2f145768b9a8e971f146f99633280e264c3ce8bbb14722e42397c3df17cd1ca63b0835100be1b7cb108a992ce210422aac0210006198431f8621330a182c1ed87291b46317c6c9855512d91ca61ed802100061ca4b1086068e53003c001802107b620c40fd962103361a54493904908211a560c2988f1af5180e007883119a9155647389bc819360bc064450b98262c245b2428b97ae30045b484b10e5a0fcc3169649257a0a2a010c0210cc10806104872d1dba0804189c3ed177908061e2820085c30284152855481cf028428587c5041250344c5930324560a94a3980e707bd0a963c48b5f0c4a2d82073c7c50e5a503476e898b07e248ac1d585cf266e0a92050cb6d0f26180a010c0a10006182c310802105c2163c2ac863b0626308c5ec8c03183e2dac5f484930fca16245e3883316120fcc4cf899d3202522448989430aae060434a8b851ece61cc5ce8bb301ce529c66b838f338a48b48bd847508861accb7f87a30b961e3cc6c90bc8d2b2c244cf88dd29fa542c5ce4589b11e66cc51943138c420c4ccc184cf896214ac76e872d079d0c4e2c484b106263d9c1d583f11dba691ccb74313899e0c4a2c4cb6d18422f6c6028beb0f8a1cb4249883b1326262c46e93030c0a06042c498730cd70f545da458983022e1ca7e950b173d0b8630580030142008431082e118462f646018c1f17ee19bc2a884930c0221b44d095033456063c1f68b9d182a30645e342e18c16000c05080210c420b842aad9830a56) (ReplayFast.packedGroup 6 0x66c32389792806031471e42858ab26392062d98b1062108c46c8b4902160314565802505660552100c0030c8e60ec00c40299c62006600c80291806006401480030c8e0804168828b06a6320c1428dd086a71864323851b0a7213842c7855931e6320c7088da31c1a381c01087230d7665c44b58967255e48acc5383e90d5224e422181e9232e19c489842d18516000c323861905a10a2e00c80290006191c641874b0cc1080600c80291c290626a228a648033062400180190a8614e42a5802907b60802142c6350cc10806323860b050a2f3c6028bdf18022d8439687e50f8a5214c9041898312000c00c80290a8614e430583db17da30145ef868f16c21fb41d8899b324106962d186a08313000c1ce80198c320062047ca991045006600c82010052000c32382d10311006614582010052000c323855905a2006404788030b8a405c23e8acb0d050066323851b0a7663cc00c85590fc621c41ae408f8ab2200c45f85c514f211f456581a48033006428d860b06a6200c047901716650d7600c860b117e066c57083539902317426b8c7c8517080401480030c8e146c3058da51c1e0a2c70982d1850a14ec279428b8e5a1f1426b940d1c12264cc798843128a374c96497b71486380cc5242018c3200a4001851b07b608043058bff179e0f145de828b0aaa300434787c509ae293c5fe85cf17250a2ea7883d5175108265798bfa84030f6c0148c048313182c5ff887b1809023ebe58a79011e2364341408f83362994051944503320ff408f808e825f05b4532408f825e023c5be40a1820a506a047c1ef256900a600186470a36182c014808f184602842a585390a862fa424a86290eb206242c78285183e51cc8ca921b133e266c48992df09de13ac36681cd01da11ac233418998462fa43ac8712814300a40478c230c32182c0018c1b0e9a02842c786470a362f6442e849304022fa42798629183e64f44cf899b10864b7cbdb8189096d080660d874d0a3614ecc798285182a307c35d877712ce48ac1ee8b6a81432fdc38999c30a622fa2047c0290006191c28d860b011e152c2a485390a8602842ac8285040212c42678af50f8a1f9430594b70302542cd2383ab32de0f82100c58f0c162f6c5f58c210e5a124c3e2940d1326262c42193032f6e631c0c4862b16d906269c0919524363e9c302855701e611c40c096ff08ce03e446c90d48143028410485f90961028634780a0811f18641ef80290006191c3058201011e06242c884f30e110626323860b0a760a14384860b232a1564100818906a60a2c0e78edc850b0d749b48285082d023e2ac851b17b63074249843117d61d3c27982d118421ffc3e285c50d3216241ec8443173e264c3b58843122614b4c6384ed0c56023a279c19d06ba417ca78805a8863146c29d98f305a21f543fa819d06ba4da49ef88c487bf00a4001860b0c320f7c10087110b2213cc2aa43df8a360f7a050cbf90aa22f6c24980a087bf2fe42a88bdb09261c44050c0a10c0210b4cad893a84131a3c10492e307bd0b465ed8c1d1842135c60b40298c3200a2128c62d016b18a46354029816a0f6c00186470a36066c0c3858d0ab2660c40187b5260a17140a8844308fa1c34218854b157a094422e80292d7e038416886068e1b14e4c79879d14b20fb462c458d87b602d40c3819b0006191c2c6870d159e458a386c58d0a721faa2c6cc9b0eda1c32168c62d0b1a23641684187830a061c62c4a5999223794a9e400f801e428a52ac00f211928e600790968f07003c3c14a37801e638a06dc00f01b528ce00790289463003c8004a21801e40224dcc00f137123de00788f69423003c7d54a0d801e3cb24fcc00f1d0d27d60078e8a93e3003c72c49ef801e3bb216fc00f05bd27b6007975693d3003cc2b433b801e0cea4f2c00f1b9527860078e9c93bb003c59349d9801e2d324eac00f1615236600788d88983003c26048d1801e234245fc00f117d12fe00784be93a3003c52a450d801e14324e7c00f146d0dce0078372829f003c0a749cd801e357a4e0c00f2e8526f600796ee9367003c97440a9801e02a24d8c00f2b9126a600793f69333003cbde4991801e28824c6c00f2e5d25fe007958085d7003c1754365801e0d922ddc00f0b7525b600794c092c7003cae6495b801e4a3249fc00f247924f600789ec924f003cae54905801e49ea473c00f2b2900ce00780329187003cac24871801e490a42dc00f2a8112ee00784ba9077003c8ee47c1801e4f6a090c00f02411e5600789988187003c061477d801e4a4a38dc00f257d16de00785b68cfb003c942459d801e49d225cc00f0e35092600787c0816b02d41ed80030c8e182c25c82490b3a3264635862928e646544cd92df034e5fea2cec60b0c5a4b6c33e44318f3a325464c8c6b0f2a18a42184249800609241cec54b0a9217e2124c00f07b6000c32385970faa09243fb964133ca206c2ae839d073e122c0aa808b020a299225cc00f016a20cc1ed80030c8e146c29c877d0fd663cc01084310c5a317c64a8c99138e3794391877712d6250c25c44318042465421881fb192a32646f287230b391fae124879d8c5a19823bec00309e714d429d85f8816b0f6c0018647193607ec05a8de70c56465205ac00f193607ec0c28db91066191c29a85390a7638d42fc8e37232a)))) (q (q (ReplayFast.packedGroup 6 0x73c83291b30e52038427f8509237a46e423a804d06da0df48d8811d217204a4089802b1e9e258c4f787df2d8e097411b826881c304948a181cd20ca07e4012870d01c20414028858c8e5303a407d80e109fe46f2386c70d0e2707e41ac470d8e1a0db48d9470d839e07748a1972723851c267a7816902ce056c0b091bf236244044e090b88d9b3d3c36686df924e4192366c1f9019a07346cb8dab2285177639c8a54827305ec8d8816f220205f48df8175217241942ee91bd0c9e470c0f685951102227c44a81388bbb05bc880817d237e05d485c817b02ae041c83280fd08ea17748dc8b370b3221246da9931094e01a22eed1bf217203f401b91b12202016409c88930bba227425395691b6a5b322eec4752362226444d88ff263e240c2978b4f04e217743b991c5100a3d2a364c11507120d34be446a182b2045420c813704ba226444d8a8108f623d448191c5236a10d436293708d3716549aa441f88de107a2f2c151100617942e444b18962441234cc957205d17e61648756856b152cb38408f8bd20ad441185f902f6023ca7d878e8bf317a415a87f527221ea4d49858d011f17a43fa82b527221ea4d49808e8b9718b40f9452387ae0f444258bb289830da42e442b595d21fd42f480710bee1f54cf28559056a08842e586c8856b15643ea87f50a45030e3c089f480e301c42a18741056a186403880c327161b7c2a184db036e04342fc4071898201be038806f0409030e06184c18be228ea15ac5f10007000c33140c3a7161b7c08385f90be2186406182b533221d849ea85430cb225f432140c3820e17dc7ed80c2856b17c43fb938b0faa1e042fb94f1103e1e54cfc89f5056a13045a346918212429a338c5e32eb1064e25781928cc317a403144838032197200ec63d0039036e51980db0905187e9ef89ec8053192432280288c0f01449f245a78b4e018a302c44d0d35168e07680fb09dd167641988be8b2316441878cb1061e0f0c5ba4591861e0c2c96d8c9c8b132f342c48d9b07ae32ec2c883d32b0e34ea2c8c5890c36366a2c6c0190cc516261ed8bcc8b033c4c354456f8032196a2aac7f50faa156412443df8ade2e2a1eec3df07ba325a279c7ed276a18942a892ac89db1f241c7880e89a319bc5fc87e9184112fe1df8bc88877274c0e481c130ed03de07e80f72d8a3fda190c5310c7e580c7df41358a621864cb1861d09e64c1c5c586050c7e04d4331832109be13b425f85810ada05d43dd82050202282c21d44bf8c3213cc5c58fc50643186429881350cc61874cb184f317164c1c25381072d8a5ac4102926b0b0a4d64acd808702de1344cf283210b1a627c826927313ca14ec90b920b21124484034921c864318644fc8320826b14c42798b8b0c0a19342f985ef0c0e04d439b93272772391c19041358c3a14c430c996309e62e2c302863f0c9a181cb6281350be217443109307094e13842c685a30b1215542ce8591209a1da425f41358a6213cc5c5861d0c32181431f864d0c0e17bc2f985f10ba2188498384a709c20204669810901824f542d1859d0b2210b409a46078c32137c2bb8e6c8c0b14c430c99630cb234c42f995c50b8918060ba816f18e10f8e27983db171504d630881351a3634a469686c1167104d6308813507c630922e2d3070c3214c424d89010a2a5f6c93b870b0e1e279484c453b8a7661fc68e86c11a3d15562e885f10dc616742d186110aaa4882276cceb19da33bc67884ed19d1168e68c8d271a5654e469745918c2216422cecd071a163434a9c8d108b234644909908323ea334423785271236245c47993492fc210ca2c6cceb19de673461a4589971629e40d4456f878a586a2aac53b30fe348c68e8d1f1f76340229dcd171a263452279c3c50786586a190c7370ec64ee4190964c89db1f2c57844cf85363a4a25bc15f022a55ea258c5990b2a4732064c0c900321914c1d87fd0c8a4c4403188350ac600cc69a40c98c32032220bcc450616325a17bc19b22c6001eb428bc9000e35f2064c60b076203241ed84168193032400c42e1a0620bda073c801070d03261d888350c1618642b782e101ce12c424283b10c8a18642f782e10be615cc2b1860b0ade039c419857101920a64c068e47323a1464ba68a648193032434144b18c1615bc07385710ac624fc2b98e9f16661a0c1b7980d305d039e41a80e685c315cc2b786190762182c0cd8b33106a0b82218c6450031105e41a87110aaa1a420c4c18901f10fa63128c4687bb0f7439443df87ba0f7c63a43e18c4e18c46e643df8c66189463f43dd8c5a18cc6f443cfa3d245fc0eb910c864b1b4c3f98324811f152c2a4808e876317c400c42b19e1e187c15841a598da069463685a30c4a18b463043ab8e72167216ac0d305a90e76079846686bb0f5469e435380622a8408e833c85a31da4a38964908b268f42b08a928567327c66540b78d661aec05b40198c360062145c08104f6681a100c18518ad03167a88b328033006400186473442080414580290006191c00c946f0a36182c16880c505662dac5b28b6716d2135c30c8b5a8567191c16880c510622364718959f06da191c30c897906a60acccf8835886a70f3c6018b9d17ee2fa45768bc6818b53140628d3285a303e404d428b8402066a062c1111ead00a601480030032080430c86473442) (q (ReplayFast.packedGroup 6 0x2ee0ac8013228604640d781371136247c44988a9012646f40be864d2386078c2fe96f30c2a0e74488858f0b3e129c2548ff720ca46e4a8c91b5020e011623d84a3045d004e05d91c1012646f40229065002646d405e90b90aee15b48df833b162e3fdc2578069141646e205ec0bb2382024c8de804520ca056408a80d8817701148328013236a024c8de86490ca615f48e191bf217207b42ca84751e29011604991bd1e9e040449397a31fee1384bd880f52172056408a8045237211a405e80bb238102f625781c50a4e636c09b40bb808a2e2408097b121723d3c4938ff702861924329819b2386171c1db81c30e2101165c481012f6242e408a815901263d3c4938ff701ea5e8c3b88395002646d48de80490a12108428191c3008a08849278b1d0176194c0cd91bf139e165480a901b07161a2c8e2826b233102ee07a91bd23821964cb181c502fa2b4c09b825d0946226498f8477238901167fb86192382658c0e283210e21004e05d90b9022a056404991bd017a3d3c0898013124e3fdc07a80452382192432991c30d3646fa009c093237a02ec85c8159022a044c05e846f0076012407e852723a6246c48c825d112e23cc65c843508660d0c10e8013233256c4076411389c25e8c83284e7238619248e080d981b203b67fb813924b903660e2956d2f1902ee04991bd017a10b40248175023e66a43f180d92386192432697af237e516c58b98050ab6057ca8d8ff720ca03f403491b90176138499e845a817711bc01d852723a6246c48c825d11e62a3c21a80bb0ce6086c15382352331036604991bd017a11bc122906501fa07b42739744817b129c25580c68127193c08786570caa470c8df91c1012646d423880bc818f64c47fb40938c9e470c32b91bf0b2a19548e08f4f018e108406c90b92de6024c8a1847901da47147fb84c509f2071405484b703da1dbc83240d9818e1084327814301b22224bbd87ff2609036632791c30cae46fc2ca815f0caa470483280d9228617f40da997681b3031c087817508f6097421080550caa195c8df864f23863d3ccd480ed1fee00d407580d908f2471459284c526ea13e405483372c4503b62639930818f043c32791c30cae46fc32a91c1237211ac05ec0932f6242e2049c5951e9e045478a96ff03da07140709064802345cc00880bd0c96024c8df91b50226119a049c01122e6013432591bf08e2024c83280ed001a5c0c8a140938022192c8df91731e9e5f7c27f914301263bc47fb858f0b325aac8dc97eb08fa1dac280974d11ce5c42008d173004a197432f800d002102f68b982a922e601348de80fb2e0500468a1811922e601348e0864b238617f40088ff70cea02440c84011a382450c32591c30bfa45cc0268011017a653c2988c7f00c6069205ed173009a450cb81917301da5d3483240118216192c8e1815b1e9e163c2f58f1f02965e0c45080bd114a227c4539065011a004446988ab11d6048c31b863909c20fb4be191b305920bb417782f1234a12ec4ec9a59018e59a48d8439d81ea06cc04884af2aba02e219dc33b3351044e31d858f0c9e45cc026811300ce04748808f1f0551044e3279173073a044c7fb439d8c9e45cc02680250739044e02680252ab6044a233c00d2286119c8dc846b0b323bc2154c00d2285024e8e08169004a013407982031172024c8da8895116e2274beb90b90552440408c8f1f2e12163c8dc846789ee5182154c025023a5d242c78466812711c4b9c400d8e260aa4049804d004a3d3c5ab87e31e46003485c856706c90036389804d01260aa4791836d220200943848b57001a225445c9a71237a192c8e1816102620aa42448093009a00943f1858d2e2a440435c800d0b3e22548dc88b9107a419427d8ca08b1b1f8c7a7858f0d7244042d485b506620922154c2a9220246fc0b480930e26013401281f9136a197433197df20ca03b410188b9117a2a3c44a800d217205dc4a791992a264714462810b1fee0104d4342a981261c4c026802503f23d3c5ab87e311a21972089d06501da119a05ec0fb01da46f4571906481270d0c389804d004a024c88080bd2e2a31cc2d98371197a1abc5b240bd8e26024c88081710b7a42e40b0803703f246fc3a4858f134a0dc41d2973b234a09748e2804b33020da432e40938e2616f485c804d004a5482026c1c1238100960fc8f4f004a220c6cb804d124e09141d7404d8e2607e40128d972202075c8e188832fbe46f402680a30e523b647a68f490d9a3fdca8d92d90226047c85c82a90b56471422788990126129c25591b52e4a02f2154c1f9004a220c6cb910103ae470ca8d811f2172044cbef91bd009a028c3948049332502f68cc825f0b19024e44288ff017a149c29780b905521d3c049895c8b5709942c6c36b23490e567a7803501c3249c7fb404d88ea11a423791bf237246d428485ab28c1009601291c303ba46cc1b68712804b1c348df80e10b1e16fc8dc81cf217200dc1b4846b009a1c24012839486d303ec07980ed237a3fdcb3a9064804b03842dc80251e9e0da48d88b4f04e209a48e2868702a2256a1b4c0e10b723d3c0b888d106e20da43f191a504ca4714506973a839f3d3c46c41cd822e5bfa08ec47108d646d48dc84212ad50386012815502e21c4a012c70d237e1c240fc8025023a04947489143039a) (ReplayFast.packedGroup 6 0x200c1244045a8de4ffc80c402f9eee3ab2012c5bb0b99007e3d18f02802b104c004401388ea56e2008c50728c1003657a9713180a18ac5f5400b89023eb4352802e8013002c00491bf02ca005485c4009801600348b9816723620024880816121723d3c4e0400d8c9a004c2ef800d15f600448e09143238617f400491012e92567c85c8c85035e0a92009c00b001244042ef97492172058c1b691b0801b004c8b9800b001244047a789d1217205948df85df0019004e384800a801b0024880801134f200348b9400b8022004c8b982a90022470400591bf003e192c8e185fd002645cc026802516c1007e008801322e6009400591bf2382002488091bd0cbe064c2d78ff7003e13840b981552ab600b4ba88b36803f00440099173009a00948e091bd34e222dc9a481931fee03ec7a795490dbd004e00591bf0bbe002c8df864d0cae46f4004910100224704d3c9143003e42e40d780128077351c3198d4c803f0024ba49100802b00240e79100801700248808f4f0016236485c400b8ba200448e08009220204c40058171003e45cc32e8663037600941b4811d032a5c1408b8014803f002c00885d1003e196401cc10f24d5007e0049101001600448e080371e9e193c46891bd08ea00e48a181af2fae045cb808893112a007c2c788cb1fee0db4b25802b06e24694025803b2d8e699412f91c5143a466201dd1a51e9e019407b80fd05920bd4aad9779145a092c2869199041e32f201cc64f237a0024880800b0e9200ec31d8054801700448e085d10012440401c97d72286002cd3c80450c9e18ec01d91bd00ab5e8c07e40458022196408780092d2a440201dc009220269e42c7816f024a00448e0864f2f2e18ec8de97a3166e4d5425384af018d002e01c91b1002204c401b85d1001244048b9865d0cc606ec012844f06d2047409d800b00765dd445d8391125d00e609885d10022225445c803922e619740dd8369007500e68d880391fee226c481977d238a22644638009220205bc083804500aa122c55b8af904ba09fc8d2919900960d3411296e92a6e19cc8da82a7098e5fd202ac045001244048d880391fee226c481977d238a226401b8f4f237a11d42eb858f2c96015402c931f169e09a41bc868706fe1df202acf4f124d011601c8ff70012440400891c11136240c48f889311523d3c03385d70b1e69e48a181af022e01148de892701f9011600891c10c9e470c2fe8615094e5d3462990648073226c48188951172007c01c806701e603ac2eb917320ca163c3278f372386164c8dc4039802247040e28009220200ec01c917280770094101403982de483200fc89b1206226444285d1002247040049101237a198c23a84af02de175c4f580158b1e3682008c011237e177c00891bf0ca619448de8009220215cc85c97151d2245cc07d80251bb2450a008c009220201447a785d10032195432480110b1e2364004910134f2450c8de91c31e9e42e40b28117003e3fdc493906501fa139c0f39549111a225c00a8136803f00248809a79228646f40d5801380124404d3c91432386004c83284e703ce2d7471887108027351438840118012440402885d1003219548de864902de3d3c00889d11b563fdc07a95c52172059401b91c30012440402c906509ce004cbad847306da0de45a7901480230044004910100a2174400c86551e9e23648a191bd08ea073485c40118012440402885d1003219548de84750c92470c7a78011124e419407e84e71b56450c04a81e701ae22349af9a810bae05ac8d84015835a42e2008c009220201442e8801900223fda009d0b902ca11d401c888c80233d3c0d881c32286274485c4009801245cc0088013237a194400a8019003e5afc0de8ff6802b00240088013237a19448df86472386165400c860713ad004e00991bf08ea00ec832800922e60094008801900aa46e42cc801526f9004e00980090ae6004201dc04f0026002400885730031004e004917301f6056c01290b900260ebc5ca8202802742e400991bf0012004401d86192e9900ee00480110c8a470c8b980fb02b6009483284e700760bec101403b801206e48b94013a17200248b980fb004a00447a785d108ea249c00c906500aa46e459b8f0a8013024c8de80132286046400486490ca6470c8df81e30b2a6a5a004c093237a3d3c00480fd01ea0382004c0930026470406c91bf0cb202ec85c8009237a11d40af91430232050c7a7937d1b6a00ec25780e0807711d42eb892d151e4d54270955b322e3fdc04681b3017100e69af85d6801346f423a815f2286163c2cc91b900723fdc07a81b3012212bc05c887f110e4d2447880bd0a4e14bc8da84e10a8e002420e9809238900e62cc91b90b1e05d48a18143020e5de483280fd1b6a00e425384a9019601148da40398b3246e42cd858f08ea057c0ba80491f0e1384a3091b501122a048e28039233200ec1388265236246941ab8e3e807701240af8039007611d4bf2806d10f2246c47c88090a5e281421a40898112097422d841d1731036605d90b902ea470400991430232024c8de864d2386078c2fe839d24ba3fda05dc013228647040d781590232024c8de8137112622649a48885017646fc32c84752dfe163c2cc91b9017a46d425489eb1fee041cbbc80fd02721a8205ed6eb28c2419407e84e12e41))) (q (ReplayFast.packedGroup 6 0xcc46118b6d17d62fe43188c1d089e305c32182f705fa0f7c069981f210d14fe32a80188a77605411b45298ed60a7c1fe82593081125e24b849910c5149e31393668a1318842e281a48a0715741a082488a036214a7d428b8532614cc0a828b046d11bea8584c4812711bc049403b87d200ec62443e98c5a0fa227fd0d50386403227cc6d90f1503665d080d9177513962c389e30b09133e35b86bb1afd131e306800487c70f8cb088cee898b1dcc1878054837f06fc0f890c489770e9c10398e0894b25fc53b4297852e129225bc36b136d12ae6a780b889471dcc185853a890706eca6c447d872e08b44db42c5900627ba057c0af058911ee1f78c6888e717a41d84467a0620e74d2742b385660152227c7210f8a657422592af0db625ac209986a886b1acc219d58907bd10c612f908a8227116408943cb88ea11e48ff41058e1e1c1c082883a8247048c5b5843502462dac1e5812316d610944c5922b003a2db42188b652c32213a218c57b1066048c5b58425131648ac00e8b6d07e264247d787ed0672113a091c12316ae5a241e88b528247048ca738b528247582c1988b67061e0f045ac924f024626ec5b44123900a2d9c00e8b6d16c6048caf483e7286510962128435079610c45ad8af316c61f2c6f98b60886300745b68835086210cc5b183d91da2026c5a988330e8a0a642338b5d093626644e7927316ce0f7c0d08b6488cf2d8c39387cb0c16119c419833330e61f8c5b1807d042e08b42398b5f0aaa1b1c735447383021d1400e8b6d121618bc4cf899b12a24b7c340842d08e61374247934716c111ce060894d0b0617bc234c5f3011501f614c987300fa2c5ca134467a8fe0f9c419833330e61f8c39387cb0c1600745b6846716ca597c5af87ed1216267c509895116d219e4c0d87f30be210b410b8ad1129a4eba233c833066600745b6884f142a2a5c227cb690aaa2d7a219c433086b0f645a9443391aa20d45798ed088630f64a418b5316c648ec212c8351da1011620183de803b011431f801d16ce5844397401dac2210945af801d0d662d74218896b255e26245b2876729f2026a218d61116d6007435997b5011110a61858008883b15643ea93690f7a2692095c649074100765ae801d16b610945af841d2c222dac3e2812a884b18f4022401d808a007431e8b5e803b007420ec35116d100762c7961116d6502c5b187270f960114413861916c2154420e876731de5934a308b67084a2d5c03187e30c32161409f8f8b003a020c29f82050cc51096b088b6b079253e45ac441d8fd220142c78b630cce2d745b28e6b089667ec905895512b23fbc4a48975130a1f8c3cb8b56825766e45b04045a8de2d94095804516be10743f887d5265e02f49868b5c883b01145af812b28de2d942128b6708622d74225841d2412488c94c8428886358445b58831084a2d9c2f68b5b16d201145af812b280e2d82214cf931cd51096b088b6b16d21f140228b5f025651bc5b287730d76488c92a841d260e39445b0441d96be2d945ae959d261904ae0958b5f008b581c5b393ff0ff61564a378b652c222dac41893050bbe2364c729011008a110c9488b690fc61e642c28b5712aa182c435821882572d843118e3116b9013e027812a8177013c05d43b7809e120a001c04f000508a602782288763013c2b74029809e00a21d7c04f099d0d4e027835285a3013c16840c9809e032200cc04f00310e8602783b0873b013c5914395809e40f21c8c04f1e490e2e027994480c3013c030437f809e2bba1b4c04f1d310d3602783a0867f013c723433b809e3a6a19bc04f13b90c860278b2485f7013c57b4293809e0a4a04bc04f012d0bd602789ac85e3013c53042ed809e5dba01fc04f007d0b8602785288553013c56b4271809e1a32135c04f159909a60278ac284bf013c55e425d809e5c3a125c04f156108be0278aac844b013c5544221809e2a9210ec04f0851086e0278a9c841f013c54c4203809e2a0a0e7c04f12c907360278a948377013c54941b9809e2a320cbc04f1511065602792828063013c018408b809e022a062c0a90331013eb08804e80a3031422a404f809e01441ed8a2480df0ce41c3404f80de013a0c9c1eb21c906460a7927c82e3075c825416b8e9a10920b3d21b1b0a48220b0c7ed320d056e3ea881a82ab478c27291de82a30a24334414b8eca0b8209dc7e306ca26da09cc59920f904de82d84e52359014603789b5009f4f5c0278051160d04c63af9546825704ac19f819682470f7c5b18b6730462da208ec6350c56385208bd17f229207448f44113a9764bac13c87ff0ed26324a9199590ac217ac72540fda9764bac13c860702a22bdc16840fba0c613948dd40c781a6031a07bc31f194e002207ac301170103ce18583de81db126c3a284b881c3328c02a40d9866225b2065c40f0195035e3ad9a408197032c69c8bc6819734e41ea83c51741031ecea88cd0e9e124428e84ee817b1184ace881a8177192421840b99a9202ec69b80bd1762313431681850172266c96f92cf1162359430e8d3e817b359c05d8d3725a662bc65640bb87862ec205ccc4d29d64cdc67182fd1ab5024e2558fcc811b171c7aa855932c2516a044c97907bd01b6980850a80cf09b4138877880cb45fc764914880ab0c7c004404d9276267c476404b8ab2) (q (ReplayFast.packedGroup 6 0x2ec90a40bd8faa01b44cf8945083665c2057d6110226068c06380bd17ee242caec899f182a25143f9852d0ed602ba063c05f0d1d02f608981a30fee4b8c5f692e3121657644cf8bfd128a1bf4359874f0922244c275844328ca02becea83de81130484a1a405f815e198408980890faa1fc402f835106420064a0b946f298a549432a836d09c6067405e40898226188409180c7011102be0448123015e18840638112815f584408981a3015e0b4460f87e70462110c2258bf70bbe0a12168c1230346044cb0880af0d2e20c43b982d105ae2fd43fd85df0ab2172446c8c01203218ac3ef847f24a90b5e31880c731810b4642387230d761f9c11898a50886112c4b589431f6a17441ec82850ada2de2118c7230d761c04c2398a4815f02bcb178c13182a1f141688a5f0c1a2ff2057c4b305a202bc1e28c14815f20c43fc87672b4e0f9c185828f105a12443a78723261625a44b3890712be236c33382d70cca103c208823d0e7e525411886b1085a108449e84b5075e02ba259cbc7178a25e43e283df14be18345de447b8cb21974237d98b24191196328853e86272dec1878c0482270c4c5f3811310822fa2189c46517d60c4c232811317d22faca73846f1749119623283ff301a2ddc96d84c488cb044c5f48bb9077e2e941e094e716ed0b4637283de8227044c5f383d916ee1c8c1688beb078a62bc5dc4463928a10d2168c74d080e0c3c03683d5078a1b045bb899f174a2ee45f08299345d044e08982d117d6068c03683d5133e2e944a287e30dfa106e359939082270b445f5874d02262f72168c41b05a21984a3787d50ab21e9c80c441b85a2068c253877317ba018ca37841b0cb21974087854d09160d4220dc3a10caa485490885950b264454900964b005a118a168c62103462f7c0718beb05a218f45ee42d1a7fa501449d87cd0f96210c5d28be1096610b4a4a83d916ed068e28d851d083620d41688beb08ca188431e812317be018c5ee860d280e2f9c001864903462ee40cd96288347018c0d144658a3a0b445f5841b30761192168c0fd083614741688be70f8a37cc5ef42d18a3a106c16883d517490b4628e841b05a22f743fa85591322119220dc51d17d2106c4208be688b30064331441b8a3a2fa420d845888df1f94187806d16ee26744a199c50d822f843ec94f288b31474b448ba507a22dda20dc51d17d2106c5f594e716ee25e4262441b8a3a2fa4a7383138ade2dda168c51d0e9a044e2288bde81fb262c435922b022501b6036831301fa3baa036c547109e03f43a6885307be211c036800c81fb0b4407e94e9108e0032168d9090fda0c3c5bc82a52d122e9c1ea8bf681fb1d3420d83f1109e1aa4a74862101fa142a089c459022611bc16889690e9a048c1f998310d52213c23d83df31d21c8c390852288f7048c31984e1059216042cb890888b3044c23782d112d21d3422c843502460fccceb884f17c511be3a694e933ee21341ef83f305fa271a22cc7210e4611ec314852282271d34089845907da0b444b4846f086a1c8c390847b33fe148e5e784cb8c3a300a23dcbcb0c3a2fa221ac77731d210d222cc57b1771044e189874d08361d3423988530c42213c3548bfd01fb3004089845901fa5f62189c74d066a1fb41894473908e14aa237c84f17c667fc5fe4433b3ce2ef220dd83102450b463a6812307e6675cc189a4117da2f7c3a6812307e6214c310884f0a36142c08982d0862764dc18992b8861f048c20d830f08660f645fb443387e61d34d2083d9133e237418783f30836132c359856f054e307c1e0858d178e10cc23787d70a4511be153971508dd10ce19c87f7070e3d7411e83fd12c20f7a187d24f054e13141e0847307a20c3c19884cb0d660a9c21992db2a0910ce3e8882f0fe61dac124984d24fe0d842b3881a861f132c3598bab0d6a2eb43f9843307e61d3420d8ba73482267c392830f0512166c23d8769174911ce2b7841b0cde132c5fa86330d66493c23f84330b36261c5f3823d2afd106e26586b30ade0c3c3a6858702460fcc2d586970d6a213c4cf89a3128a21bc95b851b07b2106c239924f08fd11ce187856f09961acc2c3812307e616ac35a884f134621bc3a6899f128a4adc28d83d90dba106e60f8be9181a1f4c338838d083607e431d84728b5715bc26586b30b0e16d41ec86dd0b5516d65f394bb182516ae5f494bb1829161e2c383df0b3f048c2cdd9d7253653f22c3c58709961accac486dd0b1a19c43e983d9181a1ad460a458d854e0e6c29145878ade0f0496d8bc489971c9418783a912ce48ac265857bb3ae048a265c5470af61c9418783a912ce48ac1e084cb33ee213c3f6858100da2ee417e8be28b030cd45ee85cf17e115ee15384c48adf15bc40282a70d6615ec9278eb5098915ee2bd82a7082115ee15385810af6148a2c0c2a707fa13122bdc2a7304a13122b7c7e50e4a0c3c2a384ca83a73f4c7dc81d31fd50cd619a8ba7077e2eea2b6cbf717f20f545d383c52c862eea2a3c3f302450a9619a947f07ce151c4cf82a533ed151e2a3833515e62fbc38f8333106625141cd87f725b606447be83de8a8f0cd45798bef0e3e51fc1f38333108e2fd42688580889f1c7c7894335889e0cd45fb444f9776539c1e08b78883b107461183c50b2e2f2220ec7f5105e107436e42f79842) (ReplayFast.packedGroup 6 0x51cc4cf8951128e512c14386b716fe1d7c25c8833082103f638c80fd0eb2038c24a8b830f8e1f9433986671056582c5c28e3b28e6267c4ce899b128e4b7c0958b790aa24d1c4bb83ad064e0eec5b9412b893e1c6438a86190bbe04ac0e683ba825722fc57f40fd81c612545c1818101fa127cb058b8528e6266c96f93470c122de42a785df0332047c25e87e3109503f60c080e3092a2e0c3e386730c32150cb0584db170a5f4471d9473133e266c4a892df14324d1c425870b117e2de2071cb7b07b2132a063c7e31f161d143f19477018e0a6c1d7813d0721031e3a29477057e0b0c11680bf0182065c13540898112031cb058baf00be18745d140c780861602026d4f50799010e7758ba901122e940218bb5009a2ecc06384950eb2514c9708ba70e4e691c5d540c7809a2ecc5d4860d1746182c0218bb501122e94314849507e267fc4cf899b128a4b7c0638baf2f6a0c2c359940b175610d435a85f10faa2eb43f984f9104250d42a0854f33e60892063c089174a2ea40218bb507e201345d999ff133a250c3068ba30c1620a403880b90fca1f141ec8b71053208a45d58667018e06042ff8790818f02245d28ba900862ed41f8804d176667fc4ce89430c1a2e8c305807101721f943e2899b07b22dc41148bab0cce20a43ac8495133e1c9c4a3828d0522268445992df0c5226fc4e18609268e28a42ab8865113e0fc409180d3341a377a026c043176a02245d2804d0c1621142cf8b70809b010c5da83f101122e945d4804d33fe23744cd92df2ff60604c2a812329fa2dc2044c0890c3616040638baf01c6582c5d940e3818e2ebc4198089017604ac2f68ba2818f038c4cd886b018d038e021806d1769031e044861b1766010c3058ba9176a651ca4187c5175602e49838ba301c6165c1f4408980862ed40448baf018e2ecc187968916e1031e1388ba101122ebc0218bb50e9a2ea441480c701fa18345d18531260e2eac333819d174e1fb42a89937133e26744bb832705aa10b47198e4509be2dc41dd8a4d129a2c5c41280b885ab010c5da8089175e2ea40ce8ba7326e267c4a880c701fa18345d19307175609c45d095db175a1da44d9884a833b2ea406380fd0c1a2e8c2989962818f09c45d08089175e010c5da874d17521f2c3e28bab01724c1c5d180e308a218845d380c7033903f60448baf00862ed407e994684e302245d78043176a0f145d9830f07da2dc43a196e7289e010c5da80b9175e27f45d5408981121d8cb058bb302562e8c4d985808257010c5da8ba90c1a04ac05c8a3d011e2eac7908ba682572ea40218bb50fca1f146f9898b245660d4091408996e2582c1ec8bb28087211c0218baf1c62017c5d1857f1742187420740439752010c7188ba48087161c5d3960b1766138404480b90f8a048c313940517461d8430c99912c9a0bfc3598929175a66543fc804326862eac1f38727025628eca7d81750b0a10b421b94610cf21584174894b047a0f7c46d82d4825717cc1ec833f16e1022641897ff04e21fc43ea812b00e267942f8808909c9161e98786ff0b0e4a8c5d94587908e0f142bf8ba08b03103c5d0457fb01e2ed22bdc30b30a115be5ec805f183515b6a5193468ac31ac4c0486ac8a9b1ce49dc8e550c85151e3ee8141005a15743ed453f863e002407ac3df01e603d229bc7e306ca3a7a296c185122900ee423803a8a53173c294452b82ba1b22258c1430961003e2bf800e8a471f1c94b452182fa180228ec3f31c81142e308869c8a0720cc807446b82f226e21e5c46b0795041638b810489f320cc28144d78ab217920d6c165035a62da030c19700c1131638c8f2a868b24cc1a244b589f24202259c623139512460bb8f428693471c1a4919a8697434c1a591d489036624610447ba8f223da125c03f04961962231c63302cd10d65d780b9176a57a45d54421a29206b486041c39ffe070c860441ba3ca44348f1914902a647a2100cff90402060c6bc42698c3210fca0f873d2bc209a2190c3210836249c29b8833083b0f6c0c3c695030d106e1908edf124d02362ef808c802722740094321996e5cac11c4187830e320a189c1012d290bde040976c85cb06acc5b42d7b10e1fdc51840eb81d6139c3d242d18bbe0eda13cd5672565096e3429a3280e7083413c825b0f7e08dcb1c848100e6109c22e856103763be2142c07f027e389492d42318b8e1622104c2e52f9d068e0ac8037009211ac7b641139e7a036606c81e703c6409a06cd03b03da4372063c7f50ab226944c8805a817b1f5441987f50ab215542f189a528b6140c4c887bb00b650d421f843d010a2a8c37398ce815302a4290884b106a1044057c03307fe08bc91b40a9900a20d402f8773015e02a4cc18833117e0bda054c835017a1acc35d86c10d4e301c5e887f90ece1d1433288310fc661cc05489e0817b1d3c390877712d620d41e2833110620d0c3fe964301b22edc91d87e915161992057c8350cd6103c1ea98af1741017e39181a302261d3cb08805f015e02f40638c21180a1f143068df309ae264c2318c16818f4b8c600840707aa0c4c1e286c1175208245de40bd8e9e1c8c6118c1f18061f94cf3899f128a1ddc35d8435182902be02f81a3015e003406340af8ee6129c05785f108f502be057805f083a190a057c1a30e4602f405740c788ca))))) (q (q (q (ReplayFast.packedGroup 6 0xf54044411580de58fc15e827f09160a64c8e86e70fe60edc1ce881f302a2872041c26d04c6468a037c01501060454513829900de1ecc959991d1cea39bcb1f837d001244241ac91d72f624e6c0808ef30a2a474483391d909ce07b43ba8c66822b0af4b1f8363053201bcc8e8e6f026e045413f957333da337c7de4115b15e0a64c8e800900de020cb1f81150826475c96d88031002128c1ee4137853201bc3d983bb3352503c1db406f81060af4b1f813702720d8c02d806e827304dc0418991066620cc0c883b7273615ac32c413781060a64c8e85031cde58fc15e8a2706c6689437181151c2e0f5409b4083853258fc15e821125666474737808306de0a6410892b306d66892041c491315e0a64c8e963f057a08441dd92b313f639d473788330dc60dbc041817b25b60e945c487e302720db47fe926b021e1454c7d93f3034a138c0b3877b1b8104e614c8e851cea39bcb1f86570a2a3ff432992d91f8a110422e8354810758fc14c82bd04224acc1dd836d09220dbc73a8e6f25b61a0c419812314ca0624a18816d01065a7c28787e3117e4fca09bc4ab09a50456004841323b103f688d9191135e075422991e681f70cc41b040bd8e6e1362054c74b0d46326a00fcfb1000302a400f8071011e000429c8a3d24d60434080878f1b92205c05d84e4800302a40bd800105524e2a000c0a9017a04340808001011e02a432a80bb2ffe1e3c369959d034a205c2fb88130c3e138c047816718c1000608a80a9021a040405e865501fa052c3c78817011e17dc409861f100a1b4c000959d01d202ecbff801f01c604e40d28cab0d6602ec9018699203a057c0ca8197033a03ec0d18261026d06768db91fd2356098423a94b8832f1d54225898920ee4abc0f5899d3481065605d86b3032a2fe40ca8d050a5a37ba0cac929089650fc6884139817a02ecbff808f034a02a408680bd0caa1e3c40b808f0bee204c30f86d32b3a40c4083813917ba0f5cc8e8cc0827302ec0b3412b827240ba08ac0a9021a040405e865501fa052c3c78817011e17dc409861f100a1b4c000959d33c203a404080bb2ffe05ec00f8071025604546ee84631b7d045608a8d232f4e37c208accab100a18d49018699203a04540af819507360d944f18f5310f2170c2cc91b704c246aa0cac63507e643ba07ec0a9017a19540868101020e020407e412b89c6319207ec78f0da60d9c40999e120620e6c1b5836306ee648c53583bd04dd02f6054801f00e202f42a5810d33c21e3c40b84e4817b02a40bd801f0552065a054c0a908b1007e2fb807102ee02f422c854b0a92097c13e80190556007a05ec0fd0faa17dc09585f700e2204c3c7854b0a92119405e40fd8faa05dc08680fc81c7182c1ad80e3032a000a071c0e31f6217c4305854b0a921e141c581979d5615020cacfb101c617c43ea810d02f603f63fb836881c73ec42f887d50c1617dc03880fd01c61b6440984e5025729cc51040e39f6217c430585f700e2038c3c740fd9f6217c430585f700e2198c071c54b0a9202f600f87d50e664f9cb7b81952b35007e1a687d509ca05dc4c6837f18f2007a054c54b0a92083a001c5f100050266202877131460e1c03d8e0a8077026401d8dec81330f6c388403b8076539c04c83d70e2100ee6f7803b07a61c4204cc099015218b43198cc28153333c3138cc6813330cc6148625184d01ee17796f8809b01345c3861900f62e0405e8099087e02a205ec63f3065026630c804d170e01ec5c0809901531d8441899cf3322042423d40998c3201345c3807b170264445c28761087a01c42a1998533224c5ca3082830dd21fe4358934324fe12dc425407b809a2e1c30c861d1dfe02645bb807b0c7e102c9838b83085a23ec36093e3126625ac20898ed3175026630e8b8509c2026405e940b0d6629bc3ef804d170e018c30c843f0b06157400f8f8b247213843b394090ac22e0c10680a9037265ca05ec099009a2e1c27080e30ff202f2071c40914dd02f630e8b850ee601345c383c516e64b9c29f4099809a2e1c2ac87fb0c7a25c45c283d500660222026c0e3009a18b4091404d81fa2e0430c861d170a3bfc026940b0d6602645c1930728122ddc5bf8a9728422de204cd40b0d6648e421f874d0fca64f43e2899f133a25144a187771016519c28d85d10aba507c26f858503720a141158140809b03f45c0861d170a3bfc30c88fb009a2e0c3f2993d134e1b04a9c8099085a17440448b0d1425013630e8b8511f6199c07e8b811dfe038c05e8495032e04ac1ef806d009a267c1438a06832f1874208412b81c6125407e8b81053e013641983d501120ccc2aa804d16f102f630e8b7708224b6c07e861911f618745c287cb1702038c095899b082202f45bc87ed0cce20ac2a88975064e267c4a283df032e28245bf419787be03f430c80bd16f220cc0718b810c3a04ac4cd92df133e1f5477f87f30ed2092407a822507e2060443a8c68825764dc99b8b79298e2dfa07ec0fd0c3a2e1207ec61901fa23ec21f8c2d16ee57b45c187e5332a2dfca0586b301c604ac3e29473152e26745bc89430ab2519a07ec61901c604ac03880fc82571884314983316ed03f607e8b73078a582c5c240fd8c3203f44778b7681fb2e0c33986670e6e038c4158619092a1d6407e85432c1613545c2842d1c76) (q (ReplayFast.packedGroup 6 0x2b1464c83db024506be0918343035d0a161fc818b06510a06a18832084f35fac22c427387ea112c069906a84e369e41c2426f9ffa0bdc375426184c23c6c8ca426183de077487c42478786048a108c3c3042108b6bd8927c844f24a4359940b099d08360928278832753fc0428a6a82270b0408981932089075e2589105220e164c881417f866623641af417983c6079c816413b8b520b12099c1d71f9504b662a80d31add03be8ca9527201902ae1068273089a64ac11a4027815e116401380af00461e3c19987e313fe02ac0bc8567025a02040779263213903be19980af00461e3c4ff80ab02f204b40408577206215ccb2b80ef19a664740bf40ef815e008c05585730cbe0ccc0579031077620cc0a787e30cfa03ba096c08b05c22b1a077c78f0c864b642d8850481570ccc05780230f1e29444ff9031251e0d8441985df301e14dc2b1865f0a9a190c3b184b50259009e057802306661e3c41994f1102220640c84023815608b42b980ef015608b40bc833304921f8c419857702664a3c01180270f0664942f7813b0115008e11680ab0ace02ac116833310661f8c057865f01de008c099928f2cae0d94b1182270aee58c40bfcb2f09be2d0474b8bd880470ccc099928f10661f8c33e811f0062008c10e81bb0c06190a011c333049204cc94788330fc615dc0bc8a39324a04ec56980228277092418d82350ace04ea099c11f2acd03be11680ab066609240578833077261cc1dd952d1ee6042465b814f0cbe16b4ba480ee81575884055412db02a08d2055c33306c249f405583b930e60eec123829f0d222d241b680ef960e048a055c33306c249f41249657015e1f8c41980ab28fe4a3cc12831d0c8203bc0818689045e0dcc2c580bb04c102ae0578459066649f405588330fc6114c33e817f06da595c2f3833f04c102ae199927d015e1f8c419822d06ca02ac2b1865e8157190c3b1812d0f62114c1da883306d602ac96c85ef147204ca116c459015f08b42ce80af04e209bc1db4271821e49ac9cd8a2684df14e4321426194ca054a12fc4f52f81094e05d9310845b0ccc129817904be0ccc32b808102f20984244822d06b109ae116907a84c309241784253a4fa0d840bf827d04bd09261408920848f09eca96422d872e0e640454225924e2c1a108c3bf0111081e108820707d6048a103c20707ce6092103c20725b608461ef83ef0245081e0448473097d0766860834f233501960ec806483ab20543f99240839b236459641af87a602e20d1c33f3059054e3e181228137048c2428991013500960bd8024827305eca788138810f0004411405782de3f4c0be900700ae02ec80680570caa054c8024057a016021c0ba80570245021e0d781e3010e4014327900c810f068c805817d200e06bc0f181df02ea3ee47e497d71136240c806816f02fa055c04384750bae163c5298a7e835f05bc7e941a382de3f4c0f181a2832f49440cb952c834702ec8064197ad720b9c39c89bc82bb58440a5c0351ffa0bdc12e94fb029602ec7e241418366015e0d78fc8806b58442428ffd028200b402d99a9040a043c08080e905ee097401294fb032e016400489ab21d245148238fdd02ba09b40f6803522c602ec326915f22b612bc23a8057202a474cbbf9152832f016c0cb819d83ce078c8194197832e077c0ce80bb210d067602d88df03663ee20cbc05b032e446c0d98fd2832f02ec88f40d981b207bc0f881e92041065699a84048313410c0f690e282cf3ff40b380bb0c9a062430e8547289e3d1a0c4c1670c7a00940c4877f03350626a7b8d3882cf58441fb985d1a71052e65780391a7104e63fb99e5004b53ec7fe82f7040a0e9412e813902ce06540c4802529ee210469c4025804a0022039c2070976316a012c101021e067469c87f70ca60404087819700e60674628833d02963ff441786dd03461f040e6802480e71efc26040258fa220bc3fb824900e60094166851103aa081c70f41d5882e30e43148c3c80e71b743e8882f0fee0dc4bec82472caa01ccc7541cd8fa20bcc12c825306e24d4cd3584830e75068e3e8810106d6101441f86ff1dad06762cb819798a2052c3fb8ffd07ba06946f58511102e065ca858339127e002c213829d0e320eea0cbc14b07ba37ac40b81a52fb620fc69c4189832a0b5c30d8188832b059c09c8205021e3ff417b825d074a53ec0ca82d7105e06220cac8411a72617457e814b0cb231cc2f48deb07b9059e05d813905ee0e94b8b816705ae06264198d3882cf02ecb8b864d0a82089469c4139833653ec17b83a51ffa097409c8841195d052e0008c730f1d04de15184cc822b0a64c038299007264c4c068107040a05f4d408b172d2a0ecc08a83870f461ec4b2e4115944e5cdc04e8363041a0e52037cbf31bd218446fa4039807217c4037403980720454b1f82bd00de0e6c09b403980720ec208ac039022a0ec209cc2bd2c7e04de17b853a822b01bc14c82bd323a58fc411827f1ffa3f8c373403980de04544118039022a01bc4198137319e15540378115057a58fc09c87d706c504e60378115026e0a6409c8535057a58fc73798cf077661341e392fd1d1904e614c811500de04dcc6783bb323a3a14b1f82bd331653fc746413780de0a64c8e8e850a0658fc15e89fb04220eec00c839b073e0bec4a78e6d0ade) (ReplayFast.packedGroup 6 0x4637f8d7718fe342c6e6816707ea034c008898320de41b483484a91b3d064e64999a0825b0f8c5e0812d1ade29246b941679aee37a463f8d0b1b9a09cc7024079821a28ac41887fd2b3e4e64326950d2fce09d44f681cf1d1d0196acf80652a1a5bf4019848880cb1ff49cc82a32a1a1ff49a18a2b067253dca7f8384806b00d40328271033500d601a80792a2211da03cc035024501965158063006a01e400c8663003a0194ce88e6c80f328ac0318019006a2c5c597801c80cb416400e40359456018c058803502ce0194361819b14561d243fe9343032601e213ac7e30f565f9cad0827526560e0a0b3ca2b00c609c43fe80b1006a20c40cd8daf13aa05bc3f18167003509c63fe934314560a8c19c827129ed120605d959e806b00d4a92801887972ffc1d7860d17a904de4fd813685ab32cc16a83cb241d04be09780f88637052cbcf8fc4845b052c032409d87320f54044833107b22e1c231809d004e0c6c370822c813b0e641ea80890662092423183d9170e2bcc14c928f013a0dbe1fe83de813b307424082ff181e30841cc82c90af61d44bf392a9064610b46a897ef0222182c33b84df17b5008e1cc8c210f8a0f645c382c908c60f54419829901121f8cc398af3251e06041b6836f06ca25fc2a78199180a028c04e86d717b63a143708023183a5f9cbf784811ddd14b61ea83988a2b186411442f385e60f6c5db4505821263e2248cc0506b30f6c1ac41398272678a220d7b102ea17c43268573020e043c2bb84df0ace15e4080810d1682002420984910a0a40c4c8e82a9088220cc3dd87b325660d9496d91d51ff6072453844918012104c2b9857709be018c2c88e6f1cea124428a81a523ad14165ea83db0679077e8b1911f03be421a281c7610345088628897db0442676211cd0e903da411a0d9c14111b206cc7d04141828208e202ac43700a913962f8894d0a8105c60f6817089b30a7ca4044d584220f541ee4047808e3dc205ad611016902a6b0880a88007584400144d3ac223a8204dd6110135133eb088ace80df58440374153ac22054a0c3d611030d132eb08856e8197584406544c1ac221a52010d61100411216b088484897f58447eb44bdac221d2a25dd61110b912e6b0886648963584465744afac2234e2255d6111c2d1296b088fe48913584469a4483ac22379223dd6110d2511deb088e3c88e75844448446dac2221f2231d61133051176b08988e88a35844c3e4441ac22623221bd611194910d6b088a22884f584450f441dac222cea20bd6111a1d1046b088c76881f58446b8440bac2231aa204d61118850fe6b088c1e87ef584464c43efac22300a1f5d61117090fa6b088bf687bb58445e343c7ac2230521dcd61117d10ec6b088bd8875f584460d43adac22320a1cfd6111ac10e76b088c9a873358446114395ac2231621c8d61119210e2eb088d2a8713584464a437fac2234ba1b9d6111be90dc6b088e1a86d758446f04369ac22349a1b3d6111b710d7eb088e3486b758446c34359ac2238521aad6111c190d3eb088e26869b584459f434bac22313a19ed6111b650ca6b088c5e862f58446d142fbac223502179d6111ad50bc6b088cbe85df584461842e1ac22337211dd61119150746b088d548397584460641338476072c0e8813283973f440e58fd885af2cb42528e6c85ab11dc23c846c822f0ac452088d90bb2249c5a482d52966567c1f5811685ab29042ec8927056223645a4801bac2202242078ea12a52006a166c5df00310b0e83980f123c50ae61b697491d3d08c63fd863d330a4c3ca0993ff28de1bfc38785df34aa3ff4c2d82a931f60b0c083969483af075c11842838cba0bc432f41c58a861d84cc88283262d01a6b08841c809f047c7364035a80654943314029ac2218ec014803514f207140a5864f0c9a013c6d589d11f89013e0a5858f009e446c90c921308ea01a458b9a810696434c0af937280d329e41668fc4809f5e8c0cd860f0392071c027904f1f723f4c8029007335205d403485590d8e5ebc9489002809f4b64c028a790b1e0274bcf8b17020e013c86690cb212a407c9358f3908ea01a407890bd0bae431c49885b711fe0e2429790b1143a0ae476542cd917e66a2148d6111f9d0716b0882cd0c760f6c6e880350c4207ec0c0863d1c2a0fccceb89a1116607d406982911a1d052e8478b2e806b0b34b08814b005200d419088de806b052c31d81c5349605040ba81b30ab20b1401a41c5ac2200a4aad8b072d6240da0a5d6110c7600a42df81cd0c9e0b5416b814b11b220cc7c78ee91f0606cc0c281832ab64de46b6414b829607320a0c141214207147ee41b39dd206cc72e414bac2205bc2d785b91d2a052a16bc1cd02de3e8446c925d04710b56b088029039a193cb08816f0b8216e47fe82f7029609744f78fa10e061a4a166d6111006156404d42c19b5607360d481cc857f1d9439b8fdb0a866644ce784d5062e610a155c5110b662992154d61108210a764b1984482a31cc40a8404d809a2dd2148d2db033501ce28e807283ab14e49c999b1278105de0bb81d51435092e32f8659036e1c140be824a851b174422c403b8c6618b401d42518d661aecd0b83e2823b0f5c18740b5816a04746e882511bcd02d664180b5193506be419833907761c1c38787191076145205cc1af0172))) (q (ReplayFast.packedGroup 6 0x10fc15f8691339d008e06183d907b601340328031004662bc248402387b6017c01883d50186010c1ec804d00ca1834c39829925b662bc1ef812325b202745ed802300e900c606183d507b6010c1ec804d00ca51fc1f3987303022bcc41b88390c16017c419884702464b6c1ef875b01c218b4c18899f12a200c403b8c0b0e8a01f445f821709a22fd43408551085a3a049928be6806301341ed812301864b6c1ef875b01c260c431683d500860f64032947f07ce61cc0c08299066220cc3f28031015e27f450a83cb18221d1459492730a9e3a045f240af8062013407080c307aa0f6c02183d900ca61cc0c08af30532017c4198b1918121d1445f840708fe0a941e69273092a2f82018c04d01c2030c1ea83db00860f64032987325b26054579947f0c161f8c41980af0e72031c58c94dd006249941b240c78fca0f6c1ea80c300860f64026806515e6048c96d83df0eb60384c18899f12a2031c4cd92df0c5a6054c398181106e20e41988833142a284c3628121091e08749a382c516522fc2090c7e50c5a0a6441989f107561d7c5f189e7092a377c9a381ff03fa66041d140e187b6030c96d83df302a0f5402183d9009a0194a3f83e715e661cc198805f10662fec60089fd1f5e2ffc50a8bfd16521d7c10e83aa809b0f6c02f80e107aa030c0218123009a61cca3f8af303020f9c2ce8120809b0f6c02f83d916f62e0c5c387e50c5a60d495e804c82431e4c26881210922303c5fc8995290504864288997133666dc5fd40e1b01e030a02fc3db00bd036e0fe814503e5031e45789de81870f6c02240bf8f1e096c3c640bdad623a7a058ce4902f2062203cc7210e3e072a03ac7451d0a51dc05f8031806204f419d405da9e217ec508404580ea01e402e80bd07720fbc05880110aa2048cc628044817b38c403ac079017a0fe402e839907da01d419a80c3024618cca81899b25be0f041df83eb011248ec1d883ef0926149a061c39907f2072c1df80890662030c1e386b7018d030e1fc81230732072c1df808906620fb43199503133e237406d86b301860fba06dc80107321f941f6958907be11cc147875b272e5e641e0823d08860fac16e8739277a0ee2063c3ef0246030e3f283ed306a18b422e899d13361e6c54588e30de61bc43cf898080eb01d445f807900ba048c0cd845d1dd102f602e8a73042102de29c8f6681630cd4118863d05a101e61e2805c80c30bfc063405d80ba0f7402fc3d514e6022202ec05f07ba01745e180b11789017e02e8bc51c62017c19a83dd17922f0c05b840680bf01745e18e3117922f143f283dd0e42048cced805f00f202241988f13260e2efa02ec05d1c62017409183dd178a1f145e48061176e1cb45de862d336a4af43068edd066a4cdc1638ee480bb1dcc1ee8bb900ba2f245de92e3017a0bca02ecbb90ee60f745e287c5330a017419a8bb733722ef205ecbc300ba2f24030c071178a1f941ee8bbd0f8a01845dc99e7133a250c1548515177e1c9c1ea8089066228545098bc10d666542030d6510d6601c45e287e507ba1f141548fdb07be14747d7899f133a25444a1880d338a0e340448331136e50b410b981b177d017602e8e31177101765e180110a860f741548fdb0ec2664498b883100ba0f54044833100c2036c061869104960d8442b846b2d6228ea030c7610a861cdc1548fdb332220c427089a9330a018426d80bd0176518427140618e6e00442a182a9052e1d847ed9991106213844d49985262e127c24e81b93012138c0cd88570572048403040b180f202243b980b100660044154840308fa048c1ef83c51772034c185800930b60c8cb5c811108b2415c2d380630b520ab2058c463078a1f94154807901120cc43908bb90866101c78986b30d4e12e202fc0e100be38c407087c50162651c4c5922b00da118a058c0e10162183418840b18162038603c808906621dcc26583dd09760aa471883990e9a01b41f689fd133e072c4a294950fc257bc994829b0525017e02f80b1878a0bca03cc34309a901d626a808880df25644a298bd30d608f417f82ca80cb2dec1f5860d009900d618583db071500763b980e0802325e4c948035003a31fc00e8035268628ac0588065090237a46858e050896034cbfc959f00de54943278271002101be037846104f101be83c918512a650c41504065803a00d40588dcc803b00d49a18a2b016201943fe885f01760074096806f06d601d45f2406f81a601bc1a78c110c2201e2096c36907be01d630881850502369c8af9a79045901be069807500de2fcc03cc281210501d606987ef0896332403a823d028600f200ec7fd10be02ec01a9343145602c46208389191a319c63a801d0c220a048f3908305a6064a032c035268628ac058883102ce01946208c8d18ce31d462a875d092a188c1e4844b189601e4487895509e213ac259851b02aa3e243fe89ee80f34b7c43599bb084901960588a2b268600d40b3812d1bae33ec6e08d6f07c20fd40c5827323d2452406680bb1c9e479c3068d91044e47acd2b8e2d00f2019436142278d66502c1a88dd4825b02c45159343006a059c09683c507c504b60588a2b268600d40b3875d01a609cc5e08d73025a24a430686b305e6089c1a882da84e70fd40c59073286245220b3c38906d60dcc1b4834f06b6125424394010a4d) (q (ReplayFast.packedGroup 6 0x84305860f067a126c96d836901ae267c4ce899b134225644a192df1166172c0fa80cd013e1da438d83d705c1027e06785310936507c00d82b7162e13941a78371003606041b982db0956027c291402187120fcc00d818106e63ccc51f836905fa0082067c01b03020dcc1b580cf06be18bc7868354819f603c023c19b0037006c1af980f03b1010e4bc87fd066200cca78839b070e159c302401b86e6006c319838880370d5410881c306e61fb41c481bd019e006c2219227044e0da411e9a2b008624da00dc389037a08441b9804713364b7c9a384930036010e249833d091e1bec0e1876900860e240de884701b6101409b871b086d036ea85825906b63b341e089b105c1011e021950106e5006e0c583730aa21fb42d085a5028a051c34b8043037a23940e184e1083a0d3419e853122ae149448d8917119e011c00d934710da2684d15885506d2093437b950b041626041ad401b883a0d3437d8497047e082c1b489810035011e23a87ed008e36040f9856d116a1bd49fd40cf86aa06f40c583730aa2070c27080430fda10741a6834f0042218451f899f13362684305895925be22cc9a380db09260cf429880cf0b4225bc34f85d10d66099423c81f3229e45544c1873d09561fdc0ad41f3808e36040fa40cf83860d540de837300860d3c430899b25be4d1c249833d0a62126424786fb134222cc06d8a29133e25640108a3f0c16084427087ed083a0d340f98369019e261c914897b05c20c1418486b31cbe683c51780c1087a44e4252820f06f63fc20f9d50b03b307641ad40cf86e611140218861134222cc20e83690482090c0f99261019e07fc0fa41f3808607cc0fd83ae844f1da4aa3418b80860dcc3f68923124a4b7c4ce9a2b10aa0da437a950b268e0d6c0c583888423010c1b98389044e5d24108835b03160a1476a9147148e0e7c19387e311a249f2108c3392a1608441de42278712010c113835b10660ce4a8583bd0e0e1c3c14c831f086e45ac51b8a4a844f010c0c5914883870dac0e1838884230da414c85f905c1010e42383ed008507661e183ae83870dcc3ac862f0fda0fcc42a899b25be070c1ad81d90a4e0d520ecc49506a9070e3ac83730c5e1fb41f98855134222cca858369075e28041aa41c1817639b20dec185075d069e06480a882cf0b8c1b1890d0899057e245998b04be13dc27e92b1297d04de1b49a0106e503ae64490ae8087084400dd50b06b500560758015008a006c0218137301a134a09bc2ff144e51fcc128fdf33f2009a00dd4b30035010e0758045002a0bfc02191c7082a45fccd4947f304a050c7ef4043808603ac0228023129e2cc4c15948f07d5010e0758045002a0424826822725964acc02189db06820764a1a834881d700540758109026e45fc0d381c12292479c30c9568826f03ac00a8f6b026e05f40ba817b02de47948608421238e44340e39931124e276c8f384c90586466c8f184750a5504dea7d801481d73dac7ff81c3037a06c40e4917f2292479c0ba89d10afa15ccae28649221a476c8f290730caa47a40af91e30b2a03aa00ac02300120054791917f02f608a409b815d03860d5c15e82a9251e60942338436826f00241148fff055e00540118167026d08a6791917f35020052113d04d251d06b6464950f0359005600a91c6843b249c5a4972b124e091482a421788a600e20f5cb03239106268f4908703d6447a07dc1e903e2411a07ac7352f3a2162012c65302fa00947fe82f704ba177c2208fc500890096012864d0dc20452077c01107fe0112012c217055200940be92db33f2603c0c4864d0ca6195c0fc8205020e177c0048fc502a6073c07a8793055e092c26d80ee804b177c07d8397004903ee10b844102fa03ec1d242178736009601284d284230d7c1f8836883fb1c2c38b8f26839f008c1f54193818e0e720c4c27d1e8105e601182ee826f0fac09b804482cf0faca3f804482ab49fc25b403f8a721d8c154803f08b217cc2f781a2807f0aa439c93930ec614e4c16853d016e49ac102803f02de05d40aa80bb126a011493e84ae82ab1014039819b0835050e2808026825b18442484121ad3a4ee429c81cf1c9a1162070c6192cf6247422c88fd09bd000640c8000818f603c061c12307860e52059c187024502be2258390813715643fa809a80fb11ec091407780ee048a030c07500460184194839d0822048c3a780779ec20eb2030c023073a104426780750c3201dc03e80b9015e502c11d871f0d820182057c02300fa02e42088075073a133ca39899f128a01dc30c86b3015e08ec38f8061aa72174403040afa47602cc177407d80ee008c1ce841100ea01f411d940b28121acc54b839080fb17c430c871f31ae0186485899f128a1d3c96a83a900c20bba03bc61900460e7420884cf00ea0d2c03b890b133e256403e8391152e67d4359940b047501f6485899d0fda20a4a04823b075a154424a83cd1cee29142618181050e0e5419383ba80ef0d2c25384110fda20a421a80b90f9251cc4cf899d12a225644a2894332ba0e4403b823b0e3e1b044d39539068a65c41d4867b08e217542a9851f04ce2e6203bc34b0f921f7ca0592390e7a10fcaf0822928ce1acc367823305de60dc21c87b70f6224141818255081101d6011840a80bf09841e7404d820217d2018c6192472) (ReplayFast.packedGroup 6 0x1dc2e985d50ba2064c26780751216266c96f83ad0aa24e0430584950c86268c437899d124a267c489806f0fca10d421385a509d613c408c81490a36025407888a30cb6223c98f81f901aa0fc41c994ce8187031c03081ff100210442a8819300ea242c4ce8925133e244c267806f00fa0fdc3f28435084e1accac486ab0812110ca3094d10b4a0c240688119029208ec45186c5263d01de0c9806700ea104448583ad133a250c06384f30886112c1c880611002064c03e83f70fca0b2c359823310161f1c11d406780ce0ca40c980770821019e2708411032601f41fb87e51052031c21a8427094e4c1c11d86670f8e02a41d6884d0aa2267c4ce895112b225144a18977018658dc360871f0baa174c40699710752019cd0d40c380de030c1c888010422062c03e83f70f8e126c30c8305054610b406282ef31521cac35982712b121414b9440c58422126c18880b2818708440378181075a01f41fb87c70936104421a819334261adcc8f943b0886112413184010c320c1415196c5085a542cc54867f072a0634460406f882201f41fb80c70186267c4ce899b128a4b7c03783ad015259cc9a38a290c161bc437a86f90926125424c832900ea03143e3823b1fe610fc15140c5832620a403e83f70fca0e541d68551086a109c4bb832f065a219c4a083c30c2d01be06180c502f2064c1c887531066266c96f8411024601bc14c8153075a64ec9a3847b092a098403a4153867226744a1819300fa0fdc3f282ad338a0d2c579833c80df030c062819307221d4c4cf8959082201f41fb82ef00de054c35986b70476048c0c983ad3276502c23d41538246064c3a9898912de01d422183ad3276182c134847a80df0e444a2895900fa0fdccae82ad0e4a01d4181840907fa1dc403740c58186061c0a987e310020ce4419819300fa0fdc3f28af330e608ec4bf844f03fe07d4062418f87a6048a0c3c4850245030e0c9807d07ee1f94061839502f24cdc42683910eb60bf420440c382f2064c03e83f70fca030a0bcc0c70151030e1f6885080fb030c2cb807c823b0c9c08a407d818e0eb40c9841101521fb42a8807d338651ac03a8967023a05e437d86f10dea124c9da993b0652267c0c0874511ba01c4091818710660ce414c950b077a49cc204826707ce0e44c7698e90d7a0b620bcc07d08220eb40bc8192823b01f420883ad03260474194849302f36704a2983230ea60e4208ec2ef03260474038407d80fa031c0bc823b04be4c1c0304179848e0e5441980c70326063c0bc822f072201c403081a113621022117c7450faa145c11787f709f220cc063927300c207fc1218257066d063e0c984110fda031c05483ad031e0e4417e8409023a261c11e8242831f063c4cf89452c3e01c219ec44f047500163b9800482871dcc237401b8286006a090c121003500fe01f801a803f007c00d415f8ee6057a000c001003500c6018801a867762ac00d43358a06006a05fc0bf0035094e129801a816f02dc00d40558ee60152098c131003507160e2801a864f1dccc2d42b38ee60aca137c77304dd05de3b9817683ab075400d4325a10a006a125c24b0035038e071801a815702ac00d4027804e006a043c08700350c8e192801a8347068c00d40cf819e006a18fc54d00350c66cc7801a862f673c00d43158862006a188c3ab003503de3b980f680e301c400d408f811e006a15ac2b500350c267c9801a860b136c00d42f5a036006a179d09d00350b8e2ee801a85c3131400d42dda116006a16dc4b500350b4e815801a85a340c400d42cbaf32006a163c37700350b1679d801a836f06dc00d42c38ee63bca15fc9f100350ade19f801a855b1dcc24142a58ee65ae2151cc2d00350a863b98d8285375ff400d4097812e006a14bca3d00350a4e17a801a851f285c00d428791de006a142c77325510a063b986be84f3273400d427594fa006a139d9a7003509c650c801a84d7661400d4269941e006a133c77308a10996bff801a84c3266400d425fabda006a12dc7732a1909669c9801a84ab14f400d424da772006a122d3d10035090e9e6801a84834c4400d423f8ee61baa119c6cb003508b636a801a84531b4c00d42278eca006a108c7630035082e3b0801a83ff1d7c00d41f58e72006a0f9c73700350766399801a83871dcc19141bd862a006a0dcc5430035062e299801a82ff1dcc37641718a72006a0adc54b003504d618c801a81731e1c00d409b8f1e006a002c01b02b605c404d8c3d0c6a33e409a98f319e634241ef841714ae163c30980050b2e343204dc62d0c5201d450184090b1e04d4c798c37013630fc3068005017105c60ad858f301e006c1bf8a63188a05c46968d110c5633fc09a98f319ee131c69141718b2e056ec07817102b634420b8c03b301e30f40adc15b0c5a189461d415b988a189c682414780460f920a2c6291d0104fe1ae8316826f0cc4135410b83de05c206dc83302fd00ee423803a81af12c426940cf8ec26642066c3fb01ad027e40183528037008c00d40478e2a06e4aea8a34804348e4115940b04fe10fc39e80210da216142ae848d0372507c26e810b08d1008691c822b0fbe04f409f81b904d1006e00d880300420cc40ec883312d900861cf83d3075d006e02383550036603c1af401b87120ebc0fd83730c4e033c00d818107e6)))) (q (q (ReplayFast.packedGroup 6 0x3040f481e703c63ac41898e708183011c0308ed503de07c475283131cc9022e4198044808f018457083b700c2011c2ec84230116032c2f88064811705cc3f1813b06fa27b2032c03501ad011e030804711b203e2023c04700ca032c3f1808b0032526a045c5df008d019603080f9008e022c03284650cb9022e19c85b301860eea032d4e3008f249c03080470196022c06080d102660874063822300720abc1f580650192093a063ccb505ce040c0d740c1808e032c030811706ea0eec14c80d68117011c0658f3701860eec19c80ca808f011c32e8047124e25cc02283330fc6022c14e950b10020df464780c10779022e023892712e617cc2f7804530e60184099824f00ca022c08182af0445022e4b9804530e60184127806501a20ccc0458a6d04460c041b7404780c203e400c87e300c20a741be8116806306e40388619019e00c401a80f10cc6032ca7d817502f63a7a018c1c50632033c0088831037201c4a968ca9018e0c74084810d08b200c430c967b060a0c5c3fc85650aea230c51a8213008d031e06781c5002254b46548319106207cc0dc807105be1274c0480c700620382063c7f905d100b6b25812900661f8c0169a7902de018490683131ffa031c4198b290a324b2c22f870f0e32144c0d28643015e458a063c16f040a041c18994fb2c9604a4d3c9749008a035406386490365035601987e30a320de40fe40c7820e018462880fb1c3d0306387871901825202061c70f0e32136414f80c1820a143a05ac0c30216409c0ed90ec813b0364089405b81aa3c6201ac035301a0ff41f3980f00c20274c2a8181018212fc02d80b50c5a18d46a1405b813a603cc0683fd006a6154a1883e70302030403e805b3352031cbd494d280b7018408c805b14c9031ecd4993109fd030603083df001a0304011839881830224060802307f1030606380c10fca53ac4d088b313364b7c4ce894301a6377c0fb8169155611e4079802307dd03ce24a8145268e175c2ab9506818f1d6c27640c180460ee205cce6d00b610ea01ad80d07fa603c04e8299106602e4310863b0176031c0798745136649cc28387450a6262240608e330236048401a8009064e11642bb8454824338cc2168531097e0f4c4d380231d6e074208dc53100c202241ef84d10a5a53ac4ce8943023648b42e88459064e5ac4137969500120b5466d8ecb061a0c1c20c411b87aa0fe2079c3e702360484236812501120f7c25d84d101e614b43a8816b09da146c146412b86b218443078366824b0494148860f07a60bea092c6110c2604fa090c061232207ec04483df0a5a53ac4cd886b04320fa41f78ac10761046e193800901e6039e0ae817500fe40dcab48fc4818f02e405d84e100c2027414c883303ea0b8c108826102e2143408d98871ffa19340d1825502ea05bc4f480e711be11b40a080c71ff626ac88491452a3e419a08dc1f502e20934078845881cf02740cc92650516047c4fb40c7871e022205cc09d067260341fe80c7053220cc15f8171042207d41268255049602e4090813510b614440788a81003205bc26b81d50016039a063d80d07fa046c1ef80c7064e10a2063d80d00c20a6441983b70256119409780c7300a4b6453282ab024a0882097c3b702566034030883301f20df41668571053904ae1db85d1301a0ff408d83df0ea2603c1f3809d011214b4030865f0a6204bc0958a6909da11b2095c5df2e29046ec0683fd00c2027408d8465023a0edc09782c11f8d046ec0683fd023a046a091c77b15b2078c66d411bb01a603c0308833076e197c2b98119034e0aac49380c7169104667f09194818f20cc4938216809f01843618927009e546a04ec09d018e03f637094fb02ea289a063c09d05ee3ff457981150176193c07e92db018d03f60fa8324818f002417b8ffd02fe399c07981c70392031cb588eae813b027408c80bb01f9046604e829930e64a3c2298061022202ec532411190660db446c8a26813b009c199809d0222092496d825b0505044604e80fd85324a3c01c92db0b3a5b1403082b914c902760138299251e20cc96d847d013a249c15280fc813b11f496d802705324a3c1f38af330e60a9c04e8009029603ca07ec009165e03ca04ed2db00c21884013980f068620cc1d382ff050a070c12d85e1165e04441ef8079028e02743a888e910a622144cf8d57128a1de423f8b292dfa03f469281d281e317bc2f982b681cb1544c4d83cc8103020411f866d058503564958e6881a30ac403040c79d96026a062c1bf1f81030e08581dd03e2408a05ecad5013502ce0b7815c815f47a40f29086812b05f40ae407d8052190a03bcfa1036a3ba203ac30f07d501be17b8ffd04ba05ec05e40678c223e82030c02300c2091c1ca8833031e22fc1a54061832601bc0c080610eb61024a8580b280c3019c03a8411018a02bc0338075082203142238443018e01f41fb807700c2174c2ea85d1075a12540c984cf1216266c96f85512702190c4ce8943133e244c4a8806f03021f944148435084e2004061922702620b2c2048233045a08ec33387c7254a3b3c4bb82ef02360354068886910ee21cc48d88d701ca13bc04a8863065a0cac1ca98730695039620f852f095a512a068c0e901a2168c0728af9232a05bc09540d580fa0e4c1fb40c5818e019c208807d07ee) (q (ReplayFast.packedGroup 6 0x193c05d8b2f00723bd201dca7900c25f7c327803b11b21b0a01dc64b0f42193c0e0403981761514597819f006a5e7201bc4b10196601401a8039006e032c01a80bb057a1334042827d04fe49b47368095104500e605d8b1709c900de065980f00fa02ec1da83b3300a20cc2588035006e03b429897e30ed256640848dab041e1fdc13b4037819600d401980bb006e0aec39f803901ce39b201cc17724d900de06583b530a6276c13d80cb006a00cc05d92d901ce39b42de940f24da059c22c815f104500ce06583b51066004c03e8261096200d40fa8297051500c60de8087058a13a2016c065004e0aa2015c1eb03ad007e0c48e2920e607b4886400780c207ec16480350196085400f807d016e00ac10084c10306001c1288406805702dc01a819b0176032c14a91311dd23ff4327903702ea04f410294fb0376020456c401f806a066c0024011803e0184009980f008a07ec71880230022103c4bc83e30616034c0048cb5064e415a010c1cd044a32da00fd80f07860112009c26b041620c4c0787fd0026094c015802d002220c4105826b301e1ff4009825300560bdc7fe801f0c9e032c0198e3102ea156ca7d8335062a0b6c0aa8020805b193c01686e1063e0aa2016ce9f019500ae0658331008a066c01580cb0fc6053c16b402b8cc6056c0dc8279196d007e132864d003d00863fc8560801b02d402d400580c2011c002803903c607a40158313221a0014030803903c6011c17b8017004211940158067124e0c4cb958101040a015c3a386531ffa065c01881230076003402698f3047d00ae03080050072078c0f39033006e011c010865305ee0014030803903d2078c0f3806711b2592c016802b024e04a4a7887f7139202cc0449073203e608411b966c806f0184002803903c6079c81980470042194c01694f10b2e032a016c04702de08140748ffd05ee0974a7d806711b200843298465000a018401c81e903ce019402c907301fe41fc80f80091f720d0c1b68475006e05941729067113209b498f4021808e0bdc7fe8061000a00e40338021005a067455b86590bd204ec032402d8042005c01c8005008e0bdc7fe806103c6079c01d80630cb22adc8194021804200e200bc01700d601ec02382f71ffa0184002803903c6079c033802d00fe53ec90680490cb200ec09d9032805b005c03080050072078c0f38047005a53ec03fc16f206500b600b800500c200e40f481e720e6011c7fe82f700d6119402482d1002e01ec01681ff032a0ccc00b807b0fc60184002803903c6079c0338047100240cc4b689d4805b011c7fe82f700d61194024809b05a206dc329801700f61f8c03080050072078c0f3806705ba1ba41138405206605bc1b6802d0a32036c12e855f045602b404f4049a8de0bca00bc06b008e0bdc7fe8039002e0044a37819705e61194010401780c2001403f8047020208140be83130b8e019c493805701225cac17b803903d2078c024910d212a11940cb81ab222a0b44006801705d6115c17a910e80ff001401d803880d70014035803880f7001401c806500d70994047803a80cb0194065403b80c21e4c01d818506b100e6023803902de019c46c8ffd05ee0974628804700d600e40b794fb00f6002403f836d0ba20df4a8583df0602073ccf1803480ff0114023803900ce23647fe816f05ee0974628407b8072019c46c807b00fe249c628407f800a02bc030407ba3d20044103403980720184002911f03c247a201cc06b000a019c02382f700f6249c080972b34f6065c1028057036201fc00482af035a073c1a18039019501fe85d8413216d01ee0ef806080d7486c023817d040a04047fe82f704060094176800500ce01840ef88d911c1001600291628043011cb958067124e01240108141006101260238101040a05f432c972b0626019c49382310b8e13ec0a0800c804301843c98043064100160238ffd05ee00140b7825d29f62adc189806711b20184823805922ae4284004807f1fba07c4273803722920db41bc914522762d3c0b182cf043e024c4568807226a4534445847500d6456c3298140800b0184002823880271ff41204005808e0014329846501160bdc033892702025cacd3d8197040a055c8ad800921d23f748a2915721421654024814d04da004a002c0050116011c17b8ffd00c200840808d4501321e4c006813731e601ea04cc047020208146a283210a42010e03080a9007604b2010c00506621f8c03380610162010c010804b28de018401d85090255010e19887e300ce01840258793006360ec022402180c202c400283310fc6019c023804b0076008409587fd008625e4718824104de0c9c0a18ad880431424021803112f209bc19380210012128c8b2400580ce032c030809901ae00d43fb80471462542c00281ed21d10016402804700c24084809809d0162038c1938005061640e204ec15908ca194c81f904108ea16542ed409981960ce4a8580470202029406f408b811648c4065408b808e018404e9a7b2e563a7a03fd157017a0022033c0c31dc6030404588310f721eb4419804700c23ff417b80c700fe2e3c0b7817b034a12f401d80990922119403340c79066032c3db806129f6081408080d51cca07b475240c3811620cc03440c1808e01840608f651dc607940f08e7d06263af2060c04700c2) (ReplayFast.packedGroup 5 0xff4019801b049a02fc17a80411682008c178400b84224b6453c9711305e5f446d593e904c209a413983b505c2002c01e4007800e00d4003819b25b6004417b8ffd008e045408e981501fa1b8410180b30061011e00880198fee193409c4011800e066c2f880190faa001c53c80610a2e25349328e6d0146236421d80370005001e0089855000e101403980692291001e0038005017601da003d50b019625e402e80068043018400280bb0352008201ac03503350116401896c8077029c04d401782765c5200ac05f00c1000601d802307de00041fc801500e20ec403080ef073218b4071808f07d215449fc886d1342218419183c68003008c1f78017077203bc1cc87e500c200041f5803b32aa267c46e805129fa0f7a01dc061004603bc1f98398802f018401180ef07320fcc00a803b0302005c01183ef008a0184077839900020fac0b8863b01760fa4024804d0e0e0a7c1ef875b019a267c46e8057039601641e38151008e0ec202cc02301de0e641ef875b002a08cc19d4057802a0114011800107d6199c395842b00ad013601180ef07321f9403083ef0c5a2144011800107d60114419801504c20ec439883ef0076060402480ef0732267c02681cb0cce1ebc215404d83b2025a024c023008a00041f582890f1100ee024802307de013401183e9002a03bc1cc87e500c218b4022803b02c2266c30592df268e124c02bc287076101362ce80448093008c00083eb07a20222000c045004600d400a800105360e62000c049053200d44198015009a0afc13084a109ea005410881f5049a02ec1498259056a091409a85fb0002086cbd981752939013600a802307de013401a83b9011e670c1f4404d81c600d2024c02307de00d400a80e30046005401a82650732023c03883e907621fb42a8862527f224ec4368959134268ac1ef8275016e1acc11483b913120f1a023c98304d10056022980f00c2008c1cc83f3002a0114c078023073201b44cf894511ba0184026807507fa0f7c1858009008e63b437786f30e3a12ec03c851b295610bc1dc8285087e63c2023c0450046603c1cc804d0fee0ce403a88330d66012402381ca80931f4c4e48c2b0aca206a023c04701121f3c0118049008a603c1cc804d07d201b44ce8061008e02243fb883307fa0f7c185800904b62634193833900ea0a643f688290776060422994ff01d60d1c07283ee808f0114c078023073201b44cf8945009a01d45798079008e0f7c40e98ec80a34b6c0224049804603bc1cc8049009b01d401a80448093165c022404787fa011201dd48b00c100e6733809a806f192c01c94f1006e00ea01cc64f00a2))) (q (ReplayFast.packedGroup 4 0x14dc1b087b1046a15a414798fb034a13fa00bc00701ad00560048007005900460cd800d07fa0024005800700c2004432f8027309205b405c40118336002c19c8a790022196404a80251d3e064440184408023001c9cd831a801b0024005980503360184008800d05ee3ff400a801702e25e8c00f40178cb205f410180252b8a0b1c4c740159ffa0bdc53c80b3156e005c32c400d94f2001c030865f02e2612405080c511b20032008c19b06720834005801503361194004800b00c20bdc7fe8011003e028cc8b9a7b33d214a43b8838104120b72008c33914f202cc0229a788013002c0cd980f14f2001c030801d00ca0ff417e801b05ee0a841378011001211943bd89c503de07c466d83131b9d006e03083b7002e017a008c19b301e00741fe800705ee5e7c15080090022043c9cd926b1f86103482840118336603c005801d05fa09bc17b800705420a7c1fe806514f2196400d877b0072005c04680428017066cc07800b003a0ff40cd980f0016007414f806500fa02ec01b801b002100760038061003a015407b850b0565006e17b80070542173c17c80dd04de5cac07a4011817600dc53c8459002e013a005c19b017600dc0058339000e4b6c959956705a2047c28080528017001c0cd980f006e00a405d807d00160844143980525b2) (q (ReplayFast.packedGroup 3 0x4a2c1cd87d7300a0ff41c3802f34ad002e0038009284a035a002c0090742052c001c009000e0014001864b0015000e00680030011003600280190011002ea7880d68013001c00480050176002c3278017001a05d4b58820529f600ec007828105523064c07801c801f0024002800b0c9e005c006817529f6004c168807d30e200fa006c009000a002c05d806f0281002e01080098012002cc0292d90336603c19c8a79000e00341fe801108ca00547fe979f0ca62e2428082d3002e1f8c088801b2f6215f4007804b0c3203a44db845b034a02ac01580832436138c88f89f32411006e3f180070a020b4c3298ffd05ee) (ReplayFast.packedGroup 0 0x2001c00487f7000629e40cd8339000a002c4e899a908d6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39228 : (runProg 6 (evenMask 217) (s39228,get4 s39228 0) p39228).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
  have Z155 := (m.upC 3 0 [11, 19] (by decide))
  have Z156 := (m.upC 3 0 [11, 35] (by decide))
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
  have Z182 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z192 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z237 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z622 := (m.lowC 12 0 [13, 14, 8, 28, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z731 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z918 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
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
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1131 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1982 := (m.upC 38 0 [39, 34, 46] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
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
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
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
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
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
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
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
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [25] [1, 2] 1 0 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3951 := (m.poolC true [49] [1, 2] 1 0 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [1, 2] 0 1 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3973 := (m.poolC true [13, 14] [1] 0 0 (by decide))
  have Z3975 := (m.poolC true [13, 14] [2] 0 0 (by decide))
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3977 := (m.poolC true [13, 21] [1] 0 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z4001 := (m.poolC true [13, 37] [1] 0 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4013 := (m.poolC true [13, 42] [1] 0 0 (by decide))
  have Z4014 := (m.poolC true [13, 42] [1] 1 0 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4019 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4025 := (m.poolC true [13, 49] [1] 0 0 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4027 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4029 := (m.poolC true [13, 50] [1] 0 0 (by decide))
  have Z4031 := (m.poolC true [13, 50] [2] 0 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4033 := (m.poolC true [13, 55] [1] 0 0 (by decide))
  have Z4034 := (m.poolC true [13, 55] [1] 1 0 (by decide))
  have Z4035 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4037 := (m.poolC true [13, 59] [1] 0 0 (by decide))
  have Z4038 := (m.poolC true [13, 59] [1] 1 0 (by decide))
  have Z4039 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [13, 61] [1] 0 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4053 := (m.poolC true [14, 22] [1] 0 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4066 := (m.poolC true [14, 28] [1] 1 0 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4110 := (m.poolC true [14, 59] [1] 1 0 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4115 := (m.poolC true [14, 61] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4178 := (m.poolC true [21, 59] [1] 1 0 (by decide))
  have Z4181 := (m.poolC true [21, 61] [1] 0 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4209 := (m.poolC true [22, 38] [1] 0 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4221 := (m.poolC true [22, 44] [1] 0 0 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4243 := (m.poolC true [22, 59] [2] 0 0 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4410 := (m.poolC true [28, 59] [1] 1 0 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4489 := (m.poolC true [37, 49] [1] 0 0 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4492 := (m.poolC true [37, 49] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4502 := (m.poolC true [37, 59] [1] 1 0 (by decide))
  have Z4504 := (m.poolC true [37, 59] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4507 := (m.poolC true [37, 61] [2] 0 0 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4537 := (m.poolC true [38, 55] [1] 0 0 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4617 := (m.poolC true [42, 62] [1] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 59] [1] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [1] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4697 := (m.poolC true [50, 59] [1] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 59] [2] 0 0 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [2] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [1] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4721 := (m.poolC true [59, 61] [1] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4733 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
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
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [13, 38, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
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
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [14, 50, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [22, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [22, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [22, 50, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [38, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [38, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [38, 50, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [38, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [38, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [51] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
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
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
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
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [48] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [60] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6698 := (m.poolC false [45, 63] [48] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [5, 10, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [6, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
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
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 27, 63] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 63] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 43, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 45, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 18, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 27, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [27, 45, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 43, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 45, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  intro h30 h32 h64 h78 h79 h91 h96 h106 h109 h112 h128
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u94 := (R u30 Z1500 30)
  have u42 := (R u106 Z2136 106)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s39228 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R u121 (R u91 Z3040 91) 121),(R (R Z6862 u64 64) u128 128),(R u1 Z4 1)⟩,⟨(R u32 Z770 32),(R Z4050 u79 79),(R (R Z7822 u64 64) u128 128),(R u32 Z770 32)⟩,⟨Z1594,(R (R Z4880 u78 78) u109 109),Z1594,Z1594⟩,⟨Z2316,(R Z5824 u109 109),Z2316,Z2316⟩⟩,⟨⟨(R u68 Z169 68),Z3373,Z7031,(R u68 Z169 68)⟩,⟨(R u68 Z1013 68),Z4306,(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),(R (R Z5033 u79 79) u109 109),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2585,(R (R Z6098 u64 64) u128 128),Z2585,Z2585⟩⟩,⟨⟨(R u68 Z365 68),Z3649,(R (R Z7237 u64 64) u128 128),(R u68 Z365 68)⟩,⟨(R u32 Z1184 32),(R Z4638 u109 109),(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2014,Z5280,Z2014,Z2014⟩,⟨(R u117 Z2738 117),Z6338,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z599,Z3860,Z7465,Z599⟩,⟨(R u91 Z1388 91),(R Z4764 u78 78),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u106 Z2182 106),Z5575,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2892,(R (R Z6650 u64 64) u128 128),Z2892,Z2892⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3102,Z6901,(R u65 Z25 65)⟩,⟨Z885,(R Z4114 u79 79),(R (R Z7851 u64 64) u128 128),Z885⟩,⟨(R u65 Z1689 65),(R Z4902 u78 78),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2401,Z5861,Z2401,Z2401⟩⟩,⟨⟨(R u65 Z208 65),Z3425,(R (R Z7067 u64 64) u128 128),(R u65 Z208 65)⟩,⟨(R u117 Z1065 117),Z4470,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1909 117),Z5067,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨Z2645,(R (R Z6166 u64 64) u128 128),Z2645,Z2645⟩⟩,⟨⟨(R u65 Z421 65),Z3716,(R (R Z7292 u64 64) u128 128),(R u65 Z421 65)⟩,⟨(R Z1232 u96 96),Z4688,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2042,Z5305,Z2042,Z2042⟩,⟨(R u53 Z2755 53),Z6402,(R u53 Z2755 53),(R u53 Z2755 53)⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),Z3885,(R (R Z7566 u64 64) u128 128),(R (R Z651 u79 79) u109 109)⟩,⟨Z1435,(R Z4785 u78 78),Z1435,Z1435⟩,⟨Z2210,(R Z5684 u109 109),Z2210,Z2210⟩,⟨(R u57 Z2929 57),(R (R Z6700 u64 64) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R Z3207 u94 94) u128 128),Z6927,(R u68 (R u65 Z64 65) 68)⟩,⟨Z924,Z4174,Z924,Z924⟩,⟨Z1761,(R Z4933 u79 79),Z1761,Z1761⟩,⟨Z2444,Z5966,Z2444,Z2444⟩⟩,⟨⟨Z270,Z3488,(R (R Z7144 u64 64) u128 128),Z270⟩,⟨Z1125,Z4509,Z1125,Z1125⟩,⟨Z1959,Z5139,Z1959,Z1959⟩,⟨Z2677,(R (R Z6230 u64 64) u128 128),Z2677,Z2677⟩⟩,⟨⟨(R Z487 u78 78),Z3745,Z7340,(R Z487 u78 78)⟩,⟨(R u121 Z1280 121),Z4717,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2068,Z5361,Z2068,Z2068⟩,⟨(R u117 Z2787 117),Z6474,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R u30 Z668 30),(R Z3986 u78 78),(R (R Z7684 u64 64) u128 128),(R u30 Z668 30)⟩,⟨(R u32 (R u30 Z1502 30) 32),(R Z4821 u78 78),(R u32 (R u30 Z1502 30) 32),(R u32 (R u30 Z1502 30) 32)⟩,⟨Z2234,Z5721,Z2234,Z2234⟩,⟨(R u121 Z2945 121),Z6739,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),Z3263,Z6976,(R u4 Z151 4)⟩,⟨(R u4 Z976 4),Z4246,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1816,(R Z5003 u79 79),Z1816,Z1816⟩,⟨(R (R u112 Z2505 112) u128 128),Z6034,(R (R u112 Z2505 112) u128 128),(R (R u112 Z2505 112) u128 128)⟩⟩,⟨⟨(R Z329 u79 79),Z3589,Z7181,(R Z329 u79 79)⟩,⟨Z1158,Z4597,Z1158,Z1158⟩,⟨Z1977,Z5192,Z1977,Z1977⟩,⟨Z2710,Z6282,Z2710,Z2710⟩⟩,⟨⟨(R u4 Z557 4),Z3806,Z7395,(R u4 Z557 4)⟩,⟨(R Z1339 u94 94),(R (R (R Z4743 u78 78) u79 79) u109 109),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u121 Z2125 121),Z5413,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u117 Z2834 117),Z6582,(R u117 Z2834 117),(R u117 Z2834 117)⟩⟩,⟨⟨Z717,(R Z4026 u78 78),Z7784,Z717⟩,⟨(R u30 Z1519 30),(R Z4853 u78 78),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u106 Z2270 106),Z5748,(R u106 Z2270 106),(R u106 Z2270 106)⟩,⟨(R u121 Z2981 121),Z6784,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3072,Z6878,(R u1 Z8 1)⟩,⟨(R u1 Z823 1),(R Z4066 u79 79),(R (R Z7831 u64 64) u128 128),(R u1 Z823 1)⟩,⟨(R u32 (R u30 Z1608 30) 32),(R Z4890 u78 78),(R u32 (R u30 Z1608 30) 32),(R u32 (R u30 Z1608 30) 32)⟩,⟨Z2321,(R Z5831 u109 109),Z2321,Z2321⟩⟩,⟨⟨(R u68 Z173 68),Z3382,(R (R Z7036 u64 64) u128 128),(R u68 Z173 68)⟩,⟨(R u53 Z1027 53),(R Z4390 u109 109),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),(R Z5044 u79 79),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2602,Z6110,Z2602,Z2602⟩⟩,⟨⟨(R u68 Z372 68),Z3674,(R (R Z7247 u64 64) u128 128),(R u68 Z372 68)⟩,⟨(R u32 Z1190 32),(R Z4646 u109 109),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2021,(R Z5287 u109 109),Z2021,Z2021⟩,⟨(R u117 Z2742 117),(R (R Z6348 u64 64) u128 128),(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z614,Z3868,(R (R Z7478 u64 64) u128 128),Z614⟩,⟨(R u91 Z1392 91),(R Z4768 u78 78),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u106 Z2186 106),Z5584,(R u106 Z2186 106),(R u106 Z2186 106)⟩,⟨(R Z2907 u128 128),Z6662,(R Z2907 u128 128),(R Z2907 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u57 (R u53 Z3116 53) 57),Z6909,(R u65 Z30 65)⟩,⟨Z897,(R Z4120 u79 79),Z897,Z897⟩,⟨(R u65 Z1703 65),(R (R Z4913 u79 79) u109 109),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2415,Z5865,Z2415,Z2415⟩⟩,⟨⟨(R u65 Z218 65),Z3441,Z7078,(R u65 Z218 65)⟩,⟨(R u30 Z1084 30),(R Z4482 u109 109),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨Z1935,Z5074,Z1935,Z1935⟩,⟨Z2659,Z6178,Z2659,Z2659⟩⟩,⟨⟨(R u65 Z428 65),Z3722,Z7301,(R u65 Z428 65)⟩,⟨(R u57 Z1242 57),Z4694,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2053,Z5309,Z2053,Z2053⟩,⟨(R u53 Z2759 53),Z6422,(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨Z656,Z3951,(R (R Z7604 u64 64) u128 128),Z656⟩,⟨(R u30 Z1450 30),(R (R Z4791 u78 78) u109 109),(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2219,Z5694,Z2219,Z2219⟩,⟨(R u121 Z2933 121),(R (R Z6710 u64 64) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3230,Z6934,(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z941 u27 27),Z4184,(R Z941 u27 27),(R Z941 u27 27)⟩,⟨Z1779,(R (R Z4944 u79 79) u109 109),Z1779,Z1779⟩,⟨(R u112 Z2484 112),Z5982,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z279 u78 78),Z3495,Z7160,(R Z279 u78 78)⟩,⟨Z1129,(R Z4522 u109 109),Z1129,Z1129⟩,⟨Z1965,(R Z5166 u109 109),Z1965,Z1965⟩,⟨Z2684,Z6238,Z2684,Z2684⟩⟩,⟨⟨(R Z514 u27 27),Z3763,(R (R Z7369 u64 64) u128 128),(R Z514 u27 27)⟩,⟨(R u30 Z1299 30),Z4726,(R u30 Z1299 30),(R u30 Z1299 30)⟩,⟨(R u112 Z2073 112),(R Z5394 u109 109),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2806,(R (R Z6489 u64 64) u128 128),Z2806,Z2806⟩⟩,⟨⟨(R u30 Z672 30),(R Z4001 u78 78),Z7709,(R u30 Z672 30)⟩,⟨(R u30 Z1507 30),(R Z4825 u78 78),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2238,(R Z5726 u109 109),Z2238,Z2238⟩,⟨(R u57 Z2950 57),(R (R Z6747 u64 64) u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3327,Z7001,(R u4 Z155 4)⟩,⟨(R u4 Z984 4),Z4258,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),(R Z5009 u79 79),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6046,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨Z334,Z3602,(R (R Z7187 u64 64) u128 128),Z334⟩,⟨Z1164,Z4606,Z1164,Z1164⟩,⟨Z1995,Z5226,Z1995,Z1995⟩,⟨Z2716,(R (R Z6292 u64 64) u128 128),Z2716,Z2716⟩⟩,⟨⟨(R u4 Z564 4),Z3827,(R (R Z7422 u64 64) u128 128),(R u4 Z564 4)⟩,⟨(R u91 Z1370 91),(R (R Z4748 u78 78) u79 79),(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R u106 Z2167 106),Z5417,(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u117 Z2844 117),(R (R Z6598 u64 64) u128 128),(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z721,(R Z4032 u78 78),(R (R Z7795 u64 64) u128 128),Z721⟩,⟨(R u32 Z1555 32),(R Z4857 u78 78),(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u112 Z2274 112),(R Z5792 u109 109),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u57 Z3002 57),Z6791,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3086,Z6884,(R u1 Z13 1)⟩,⟨(R u65 Z845 65),(R Z4088 u79 79),(R (R Z7836 u64 64) u128 128),(R u65 Z845 65)⟩,⟨(R u32 Z1614 32),(R Z4894 u78 78),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨Z2358,(R Z5835 u109 109),Z2358,Z2358⟩⟩,⟨⟨(R u1 Z180 1),Z3390,Z7048,(R u1 Z180 1)⟩,⟨(R u53 Z1039 53),Z4404,(R u53 Z1039 53),(R u53 Z1039 53)⟩,⟨(R u53 Z1874 53),(R Z5049 u79 79),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2609,Z6126,Z2609,Z2609⟩⟩,⟨⟨(R u68 Z379 68),Z3683,Z7275,(R u68 Z379 68)⟩,⟨(R u32 Z1200 32),Z4677,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2025,(R Z5291 u109 109),Z2025,Z2025⟩,⟨(R u117 Z2747 117),Z6366,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z621,Z3876,(R (R Z7485 u64 64) u128 128),Z621⟩,⟨Z1409,(R Z4775 u78 78),Z1409,Z1409⟩,⟨Z2191,Z5659,Z2191,Z2191⟩,⟨(R Z2911 u128 128),Z6674,(R Z2911 u128 128),(R Z2911 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 (R u117 Z3142 117) 121),Z6915,(R u65 Z34 65)⟩,⟨Z908,Z4142,Z908,Z908⟩,⟨Z1724,(R Z4919 u79 79),Z1724,Z1724⟩,⟨Z2419,Z5869,Z2419,Z2419⟩⟩,⟨⟨Z237,Z3462,(R (R Z7094 u64 64) u128 128),Z237⟩,⟨(R u30 Z1093 30),Z4494,(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z1942,Z5103,Z1942,Z1942⟩,⟨Z2665,Z6200,Z2665,Z2665⟩⟩,⟨⟨Z440,Z3729,(R (R Z7306 u64 64) u128 128),Z440⟩,⟨(R u121 (R u91 Z1265 91) 121),Z4701,(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R u112 Z2058 112),Z5328,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u53 Z2763 53),Z6438,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨(R u30 Z660 30),(R (R Z3973 u78 78) u79 79),(R (R Z7642 u64 64) u128 128),(R u30 Z660 30)⟩,⟨Z1473,(R Z4796 u78 78),Z1473,Z1473⟩,⟨Z2223,Z5700,Z2223,Z2223⟩,⟨(R u121 Z2937 121),Z6718,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3234 u64 64),Z6942,(R u68 (R u65 Z116 65) 68)⟩,⟨(R u91 Z952 91),Z4209,(R u91 Z952 91),(R u91 Z952 91)⟩,⟨Z1789,(R Z4967 u79 79),Z1789,Z1789⟩,⟨(R u112 Z2491 112),Z6006,(R u112 Z2491 112),(R u112 Z2491 112)⟩⟩,⟨⟨Z291,Z3503,Z7168,Z291⟩,⟨Z1137,Z4537,Z1137,Z1137⟩,⟨Z1969,Z5178,Z1969,Z1969⟩,⟨Z2696,Z6250,Z2696,Z2696⟩⟩,⟨⟨(R u91 Z529 91),Z3780,Z7380,(R u91 Z529 91)⟩,⟨Z1316,Z4732,Z1316,Z1316⟩,⟨(R u57 Z2095 57),Z5404,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u53 Z2810 53),Z6506,(R u53 Z2810 53),(R u53 Z2810 53)⟩⟩,⟨⟨Z709,(R Z4008 u78 78),(R (R Z7722 u64 64) u128 128),Z709⟩,⟨(R u32 (R u30 Z1511 30) 32),(R Z4843 u78 78),(R u32 (R u30 Z1511 30) 32),(R u32 (R u30 Z1511 30) 32)⟩,⟨Z2242,(R Z5730 u109 109),Z2242,Z2242⟩,⟨(R u121 Z2973 121),Z6761,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3341,Z7006,(R u68 Z161 68)⟩,⟨(R u4 Z990 4),Z4278,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),(R Z5023 u79 79),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6068,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u4 Z341 4),Z3633,Z7197,(R u4 Z341 4)⟩,⟨Z1175,Z4614,Z1175,Z1175⟩,⟨Z2003,Z5234,Z2003,Z2003⟩,⟨(R u53 Z2724 53),Z6306,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3831,Z7431,(R u68 Z580 68)⟩,⟨(R u91 Z1375 91),(R Z4752 u78 78),(R u91 Z1375 91),(R u91 Z1375 91)⟩,⟨(R u106 Z2174 106),Z5540,(R u106 Z2174 106),(R u106 Z2174 106)⟩,⟨(R u117 Z2848 117),Z6622,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z725,(R Z4037 u78 78),(R (R Z7807 u64 64) u128 128),Z725⟩,⟨(R u32 Z1562 32),(R Z4871 u78 78),(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u112 (R u106 Z2280 106) 112),Z5810,(R u112 (R u106 Z2280 106) 112),(R u112 (R u106 Z2280 106) 112)⟩,⟨(R u121 Z3026 121),Z6809,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3098,Z6892,(R u65 Z20 65)⟩,⟨Z873,(R Z4098 u79 79),(R (R Z7845 u64 64) u128 128),Z873⟩,⟨(R u32 Z1623 32),(R Z4898 u78 78),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u112 (R u106 Z2385 106) 112),Z5856,(R u112 (R u106 Z2385 106) 112),(R u112 (R u106 Z2385 106) 112)⟩⟩,⟨⟨(R u1 Z193 1),Z3417,Z7056,(R u1 Z193 1)⟩,⟨(R u117 Z1058 117),Z4414,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1891 53),(R Z5054 u79 79),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2623,Z6150,Z2623,Z2623⟩⟩,⟨⟨(R u1 Z398 1),Z3690,Z7287,(R u1 Z398 1)⟩,⟨Z1221,Z4682,Z1221,Z1221⟩,⟨Z2029,Z5301,Z2029,Z2029⟩,⟨(R u117 Z2751 117),Z6390,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R (R (R Z647 u78 78) u79 79) u109 109),Z3881,(R (R Z7511 u64 64) u128 128),(R (R (R Z647 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1423 91),(R Z4780 u78 78),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2198,Z5676,Z2198,Z2198⟩,⟨(R u57 Z2921 57),(R (R Z6688 u64 64) u128 128),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u30 Z3178 30),Z6920,(R u4 (R u1 Z38 1) 4)⟩,⟨Z915,Z4166,Z915,Z915⟩,⟨Z1744,(R Z4926 u79 79),Z1744,Z1744⟩,⟨(R Z2424 u48 48),Z5947,(R Z2424 u48 48),(R Z2424 u48 48)⟩⟩,⟨⟨Z250,Z3470,(R (R Z7117 u64 64) u128 128),Z250⟩,⟨Z1114,Z4504,Z1114,Z1114⟩,⟨Z1949,Z5114,Z1949,Z1949⟩,⟨Z2670,Z6218,Z2670,Z2670⟩⟩,⟨⟨(R Z464 u42 42),Z3737,Z7326,(R Z464 u42 42)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z4708,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨(R u112 Z2064 112),Z5338,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u117 Z2783 117),Z6450,(R u117 Z2783 117),(R u117 Z2783 117)⟩⟩,⟨⟨(R u30 Z664 30),(R Z3978 u78 78),(R (R Z7672 u64 64) u128 128),(R u30 Z664 30)⟩,⟨(R Z1496 u94 94),(R Z4815 u78 78),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2228,Z5707,Z2228,Z2228⟩,⟨(R u121 Z2941 121),(R (R Z6730 u64 64) u128 128),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3257,(R (R Z6958 u64 64) u128 128),(R u4 Z145 4)⟩,⟨(R u91 Z961 91),(R Z4222 u109 109),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1808,(R Z4977 u79 79),Z1808,Z1808⟩,⟨(R (R u112 Z2501 112) u128 128),Z6022,(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩⟩,⟨⟨Z304,Z3522,Z7173,Z304⟩,⟨Z1153,Z4549,Z1153,Z1153⟩,⟨Z1973,Z5186,Z1973,Z1973⟩,⟨Z2703,Z6270,Z2703,Z2703⟩⟩,⟨⟨(R u4 Z548 4),Z3789,Z7390,(R u4 Z548 4)⟩,⟨(R Z1335 u94 94),(R (R Z4737 u78 78) u79 79),(R Z1335 u94 94),(R Z1335 u94 94)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z5408,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R u53 Z2820 53),Z6526,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z713,(R (R Z4017 u78 78) u109 109),(R (R Z7732 u64 64) u128 128),Z713⟩,⟨(R u32 (R u30 Z1515 30) 32),(R Z4847 u78 78),(R u32 (R u30 Z1515 30) 32),(R u32 (R u30 Z1515 30) 32)⟩,⟨(R Z2266 u42 42),Z5744,(R Z2266 u42 42),(R Z2266 u42 42)⟩,⟨(R u121 Z2977 121),Z6776,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3355,(R (R Z7021 u64 64) u128 128),(R u68 Z165 68)⟩,⟨(R u68 Z1006 68),Z4298,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),(R Z5028 u79 79),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2581,Z6086,Z2581,Z2581⟩⟩,⟨⟨(R u4 Z351 4),Z3641,(R (R Z7201 u64 64) u128 128),(R u4 Z351 4)⟩,⟨Z1179,Z4620,Z1179,Z1179⟩,⟨Z2009,(R Z5260 u109 109),Z2009,Z2009⟩,⟨(R u53 Z2731 53),Z6322,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3839,Z7455,(R u68 Z587 68)⟩,⟨(R u91 Z1384 91),(R Z4759 u78 78),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u106 Z2178 106),(R Z5563 u109 109),(R u106 Z2178 106),(R u106 Z2178 106)⟩,⟨(R Z2881 u64 64),Z6634,(R Z2881 u64 64),(R Z2881 u64 64)⟩⟩,⟨⟨Z758,(R Z4042 u78 78),(R (R Z7817 u64 64) u128 128),Z758⟩,⟨Z1569,(R Z4875 u78 78),Z1569,Z1569⟩,⟨(R u112 Z2285 112),Z5814,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R u121 Z3036 121),Z6836,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u121 (R u91 Z3041 91) 121),(R (R Z6868 u64 64) u128 128),(R u1 Z5 1)⟩,⟨(R Z780 u48 48),(R Z4053 u79 79),Z7824,(R Z780 u48 48)⟩,⟨(R u91 Z1597 91),(R (R Z4881 u78 78) u109 109),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2318,(R Z5827 u109 109),Z2318,Z2318⟩⟩,⟨⟨(R u68 Z170 68),Z3375,(R (R Z7033 u64 64) u128 128),(R u68 Z170 68)⟩,⟨(R u68 Z1015 68),Z4308,(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),(R (R Z5034 u79 79) u109 109),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2598,(R (R Z6100 u64 64) u128 128),Z2598,Z2598⟩⟩,⟨⟨(R u68 Z366 68),Z3651,Z7241,(R u68 Z366 68)⟩,⟨Z1186,(R Z4641 u109 109),Z1186,Z1186⟩,⟨Z2016,Z5283,Z2016,Z2016⟩,⟨(R u117 Z2739 117),Z6340,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z602,Z3861,(R (R Z7467 u64 64) u128 128),Z602⟩,⟨(R u91 Z1389 91),(R Z4765 u78 78),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u106 Z2183 106),Z5579,(R u106 Z2183 106),(R u106 Z2183 106)⟩,⟨Z2898,(R (R Z6652 u64 64) u128 128),Z2898,Z2898⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z3103 u128 128),Z6902,(R u65 Z27 65)⟩,⟨Z887,(R Z4115 u79 79),(R (R Z7852 u64 64) u128 128),Z887⟩,⟨(R u65 Z1692 65),(R Z4903 u78 78),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2412,Z5862,Z2412,Z2412⟩⟩,⟨⟨(R u65 Z212 65),Z3427,Z7070,(R u65 Z212 65)⟩,⟨(R u117 Z1067 117),Z4477,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1913 117),Z5070,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2647,Z6170,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z422 65),Z3718,Z7295,(R u65 Z422 65)⟩,⟨(R Z1233 u96 96),Z4689,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2046,Z5306,Z2046,Z2046⟩,⟨(R u53 Z2756 53),Z6406,(R u53 Z2756 53),(R u53 Z2756 53)⟩⟩,⟨⟨Z653,Z3886,Z7575,Z653⟩,⟨Z1436,(R Z4787 u78 78),Z1436,Z1436⟩,⟨Z2212,(R Z5685 u109 109),Z2212,Z2212⟩,⟨(R u121 Z2930 121),Z6702,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R (R Z3208 u94 94) u128 128),Z6928,(R u68 (R u65 Z65 65) 68)⟩,⟨Z930,Z4178,Z930,Z930⟩,⟨Z1765,(R Z4935 u79 79),Z1765,Z1765⟩,⟨(R (R Z2453 u79 79) u109 109),Z5970,(R (R Z2453 u79 79) u109 109),(R (R Z2453 u79 79) u109 109)⟩⟩,⟨⟨(R Z275 u78 78),Z3489,(R (R Z7151 u64 64) u128 128),(R Z275 u78 78)⟩,⟨(R Z1126 u94 94),Z4510,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1961,(R Z5157 u109 109),Z1961,Z1961⟩,⟨Z2679,(R (R Z6232 u64 64) u128 128),Z2679,Z2679⟩⟩,⟨⟨Z493,Z3749,(R (R Z7342 u64 64) u128 128),Z493⟩,⟨Z1288,Z4718,Z1288,Z1288⟩,⟨(R u112 Z2070 112),(R Z5365 u109 109),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u117 Z2788 117),Z6478,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨(R u30 Z669 30),(R Z3987 u78 78),(R (R Z7686 u64 64) u128 128),(R u30 Z669 30)⟩,⟨(R u32 (R u30 Z1503 30) 32),(R Z4822 u78 78),(R u32 (R u30 Z1503 30) 32),(R u32 (R u30 Z1503 30) 32)⟩,⟨Z2235,Z5722,Z2235,Z2235⟩,⟨Z2946,Z6744,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3317,Z6979,(R u4 Z152 4)⟩,⟨(R u4 Z978 4),Z4249,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1817,(R (R Z5004 u79 79) u109 109),Z1817,Z1817⟩,⟨(R (R u112 Z2506 112) u128 128),Z6038,(R (R u112 Z2506 112) u128 128),(R (R u112 Z2506 112) u128 128)⟩⟩,⟨⟨Z330,Z3591,Z7184,Z330⟩,⟨Z1160,Z4598,Z1160,Z1160⟩,⟨Z1982,Z5205,Z1982,Z1982⟩,⟨Z2713,Z6284,Z2713,Z2713⟩⟩,⟨⟨(R u4 Z560 4),Z3808,(R (R Z7396 u64 64) u128 128),(R u4 Z560 4)⟩,⟨(R Z1340 u94 94),(R (R Z4745 u78 78) u79 79),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u106 Z2163 106),Z5414,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R u117 Z2835 117),Z6590,(R u117 Z2835 117),(R u117 Z2835 117)⟩⟩,⟨⟨Z718,(R Z4027 u78 78),(R (R Z7786 u64 64) u128 128),Z718⟩,⟨(R u30 Z1520 30),(R Z4854 u78 78),(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u106 Z2271 106),Z5750,(R u106 Z2271 106),(R u106 Z2271 106)⟩,⟨(R u121 (R u106 Z2982 106) 121),Z6787,(R u121 (R u106 Z2982 106) 121),(R u121 (R u106 Z2982 106) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z3073 u64 64),(R (R Z6880 u64 64) u128 128),(R u1 Z9 1)⟩,⟨(R u1 Z825 1),(R Z4073 u79 79),(R (R Z7832 u64 64) u128 128),(R u1 Z825 1)⟩,⟨(R u32 (R u30 Z1609 30) 32),(R Z4891 u78 78),(R u32 (R u30 Z1609 30) 32),(R u32 (R u30 Z1609 30) 32)⟩,⟨Z2348,(R Z5832 u109 109),Z2348,Z2348⟩⟩,⟨⟨(R u68 Z174 68),Z3384,Z7037,(R u68 Z174 68)⟩,⟨(R u53 Z1032 53),Z4397,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),(R Z5045 u79 79),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2605,Z6114,Z2605,Z2605⟩⟩,⟨⟨(R u68 Z373 68),Z3675,Z7262,(R u68 Z373 68)⟩,⟨(R u32 Z1191 32),(R Z4648 u109 109),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2022,(R Z5288 u109 109),Z2022,Z2022⟩,⟨(R u117 Z2743 117),Z6350,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z615,Z3873,(R (R Z7482 u64 64) u128 128),Z615⟩,⟨(R u91 Z1393 91),(R Z4770 u78 78),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u106 Z2187 106),Z5585,(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2908,Z6666,Z2908,Z2908⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 (R u53 Z3122 53) 57),Z6910,(R u65 Z31 65)⟩,⟨Z899,Z4122,Z899,Z899⟩,⟨Z1706,(R Z4915 u79 79),Z1706,Z1706⟩,⟨Z2416,Z5866,Z2416,Z2416⟩⟩,⟨⟨(R u65 Z219 65),Z3443,Z7079,(R u65 Z219 65)⟩,⟨(R u30 Z1087 30),Z4489,(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨Z1937,Z5082,Z1937,Z1937⟩,⟨Z2660,Z6182,Z2660,Z2660⟩⟩,⟨⟨(R u65 Z430 65),Z3725,Z7303,(R u65 Z430 65)⟩,⟨(R u57 Z1244 57),Z4696,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R Z2054 u48 48),Z5310,(R Z2054 u48 48),(R Z2054 u48 48)⟩,⟨(R u53 Z2760 53),Z6426,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z657,Z3954,Z7615,Z657⟩,⟨(R u30 Z1453 30),(R Z4793 u78 78),(R u30 Z1453 30),(R u30 Z1453 30)⟩,⟨Z2220,Z5695,Z2220,Z2220⟩,⟨(R u121 Z2934 121),(R (R Z6712 u64 64) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3231,Z6937,(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z942 u27 27),Z4186,(R Z942 u27 27),(R Z942 u27 27)⟩,⟨Z1782,(R Z4948 u79 79),Z1782,Z1782⟩,⟨(R u112 Z2485 112),Z5986,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z280 u78 78),Z3498,(R (R Z7162 u64 64) u128 128),(R Z280 u78 78)⟩,⟨Z1131,Z4529,Z1131,Z1131⟩,⟨Z1966,(R Z5168 u109 109),Z1966,Z1966⟩,⟨Z2693,Z6242,Z2693,Z2693⟩⟩,⟨⟨Z515,Z3775,Z7375,Z515⟩,⟨(R u30 Z1300 30),Z4727,(R u30 Z1300 30),(R u30 Z1300 30)⟩,⟨(R u112 Z2076 112),(R Z5395 u109 109),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u53 Z2807 53),(R (R Z6490 u64 64) u128 128),(R u53 Z2807 53),(R u53 Z2807 53)⟩⟩,⟨⟨Z706,(R Z4002 u78 78),Z7713,Z706⟩,⟨(R u30 Z1508 30),(R Z4838 u78 78),(R u30 Z1508 30),(R u30 Z1508 30)⟩,⟨Z2239,(R Z5727 u109 109),Z2239,Z2239⟩,⟨(R u57 Z2951 57),Z6748,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3331,Z7002,(R u4 Z156 4)⟩,⟨(R u4 Z986 4),Z4260,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),(R Z5010 u79 79),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6050,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u4 Z335 4),Z3613,Z7190,(R u4 Z335 4)⟩,⟨Z1165,Z4608,Z1165,Z1165⟩,⟨Z1998,(R Z5227 u109 109),Z1998,Z1998⟩,⟨Z2717,Z6294,Z2717,Z2717⟩⟩,⟨⟨(R u4 Z566 4),Z3828,Z7425,(R u4 Z566 4)⟩,⟨(R u91 Z1372 91),(R (R Z4749 u78 78) u79 79),(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R u106 Z2169 106),Z5530,(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨(R u117 Z2845 117),(R (R Z6600 u64 64) u128 128),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z722,(R Z4033 u78 78),(R (R Z7796 u64 64) u128 128),Z722⟩,⟨(R u32 Z1556 32),(R Z4858 u78 78),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u112 Z2275 112),(R Z5793 u109 109),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u57 Z3010 57),(R (R Z6792 u64 64) u128 128),(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3087,Z6885,(R u1 Z14 1)⟩,⟨(R u65 Z851 65),(R (R Z4090 u79 79) u109 109),(R (R Z7839 u64 64) u128 128),(R u65 Z851 65)⟩,⟨(R u32 (R u30 Z1617 30) 32),(R Z4895 u78 78),(R u32 (R u30 Z1617 30) 32),(R u32 (R u30 Z1617 30) 32)⟩,⟨Z2368,(R Z5836 u109 109),Z2368,Z2368⟩⟩,⟨⟨(R u1 Z182 1),Z3412,Z7049,(R u1 Z182 1)⟩,⟨Z1044,Z4406,Z1044,Z1044⟩,⟨(R u53 Z1879 53),(R Z5051 u79 79),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨Z2610,Z6134,Z2610,Z2610⟩⟩,⟨⟨Z387,Z3684,Z7280,Z387⟩,⟨Z1209,Z4678,Z1209,Z1209⟩,⟨Z2026,Z5298,Z2026,Z2026⟩,⟨(R u117 Z2748 117),Z6374,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨Z622,Z3877,Z7486,Z622⟩,⟨(R u32 Z1412 32),(R (R Z4776 u78 78) u109 109),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2194,Z5661,Z2194,Z2194⟩,⟨(R u57 Z2914 57),Z6678,(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨Z35,(R u121 (R u117 Z3149 117) 121),(R (R Z6916 u64 64) u128 128),Z35⟩,⟨Z911,Z4146,Z911,Z911⟩,⟨(R Z1734 u42 42),(R Z4920 u79 79),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2420,Z5870,Z2420,Z2420⟩⟩,⟨⟨Z243,Z3465,Z7098,Z243⟩,⟨Z1103,Z4496,Z1103,Z1103⟩,⟨Z1945,Z5109,Z1945,Z1945⟩,⟨Z2666,Z6206,Z2666,Z2666⟩⟩,⟨⟨Z446,Z3732,Z7318,Z446⟩,⟨(R u121 Z1268 121),Z4702,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2059,Z5334,Z2059,Z2059⟩,⟨(R u117 Z2780 117),Z6442,(R u117 Z2780 117),(R u117 Z2780 117)⟩⟩,⟨⟨Z661,(R (R Z3975 u78 78) u79 79),(R (R Z7659 u64 64) u128 128),Z661⟩,⟨Z1485,(R Z4797 u78 78),Z1485,Z1485⟩,⟨Z2224,Z5703,Z2224,Z2224⟩,⟨(R u121 Z2938 121),Z6722,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3235 u64 64),Z6943,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u91 Z954 91),Z4218,(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1790,(R Z4973 u79 79),Z1790,Z1790⟩,⟨(R u112 Z2493 112),Z6010,(R u112 Z2493 112),(R u112 Z2493 112)⟩⟩,⟨⟨Z301,Z3505,(R (R Z7169 u64 64) u128 128),Z301⟩,⟨Z1146,Z4538,Z1146,Z1146⟩,⟨Z1970,Z5179,Z1970,Z1970⟩,⟨Z2697,Z6258,Z2697,Z2697⟩⟩,⟨⟨(R u91 Z535 91),Z3784,(R (R Z7382 u64 64) u128 128),(R u91 Z535 91)⟩,⟨Z1317,(R (R Z4733 u78 78) u79 79),Z1317,Z1317⟩,⟨(R u57 Z2097 57),Z5405,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u53 Z2817 53),Z6510,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z710,(R Z4013 u78 78),Z7724,Z710⟩,⟨(R u32 (R u30 Z1512 30) 32),(R Z4844 u78 78),(R u32 (R u30 Z1512 30) 32),(R u32 (R u30 Z1512 30) 32)⟩,⟨Z2250,(R Z5731 u109 109),Z2250,Z2250⟩,⟨(R u121 Z2974 121),(R (R Z6763 u64 64) u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3351,(R (R Z7008 u64 64) u128 128),(R u68 Z162 68)⟩,⟨(R u68 Z999 68),Z4290,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),(R Z5024 u79 79),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2560,Z6074,Z2560,Z2560⟩⟩,⟨⟨(R u4 Z345 4),Z3635,Z7198,(R u4 Z345 4)⟩,⟨Z1176,Z4616,Z1176,Z1176⟩,⟨Z2004,(R Z5250 u109 109),Z2004,Z2004⟩,⟨(R u53 Z2725 53),Z6314,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3833,(R (R Z7433 u64 64) u128 128),(R u68 Z581 68)⟩,⟨(R u91 Z1377 91),(R Z4754 u78 78),(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u106 Z2175 106),Z5555,(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z2859,(R (R Z6626 u64 64) u128 128),Z2859,Z2859⟩⟩,⟨⟨Z728,(R Z4038 u78 78),(R (R Z7811 u64 64) u128 128),Z728⟩,⟨(R u32 Z1563 32),(R Z4872 u78 78),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u112 (R u106 Z2281 106) 112),Z5811,(R u112 (R u106 Z2281 106) 112),(R u112 (R u106 Z2281 106) 112)⟩,⟨(R u121 Z3027 121),Z6823,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z3099 u128 128),Z6897,(R u65 Z21 65)⟩,⟨Z877,(R Z4102 u79 79),(R (R Z7847 u64 64) u128 128),Z877⟩,⟨(R (R u32 Z1631 32) u64 64),(R Z4899 u78 78),(R (R u32 Z1631 32) u64 64),(R (R u32 Z1631 32) u64 64)⟩,⟨(R u112 (R u106 Z2386 106) 112),Z5858,(R u112 (R u106 Z2386 106) 112),(R u112 (R u106 Z2386 106) 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3420,Z7064,(R u65 Z202 65)⟩,⟨(R u117 Z1059 117),Z4416,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u117 Z1900 117),(R Z5056 u79 79),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨Z2634,Z6154,Z2634,Z2634⟩⟩,⟨⟨(R u1 Z404 1),Z3691,(R (R Z7289 u64 64) u128 128),(R u1 Z404 1)⟩,⟨Z1224,Z4683,Z1224,Z1224⟩,⟨Z2030,Z5302,Z2030,Z2030⟩,⟨(R u117 Z2752 117),Z6394,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨(R (R (R Z648 u78 78) u79 79) u109 109),Z3882,(R (R Z7538 u64 64) u128 128),(R (R (R Z648 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1424 91),(R Z4781 u78 78),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2199,Z5678,Z2199,Z2199⟩,⟨(R u57 Z2922 57),Z6690,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z3179 u64 64),Z6923,(R u4 (R u1 Z39 1) 4)⟩,⟨Z916,Z4168,Z916,Z916⟩,⟨(R u106 Z1746 106),(R Z4928 u79 79),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u112 Z2432 112),Z5954,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z251,Z3471,Z7125,Z251⟩,⟨Z1118,Z4505,Z1118,Z1118⟩,⟨Z1954,Z5129,Z1954,Z1954⟩,⟨Z2671,Z6222,Z2671,Z2671⟩⟩,⟨⟨(R Z466 u42 42),Z3738,(R (R Z7331 u64 64) u128 128),(R Z466 u42 42)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z4713,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨(R u112 Z2065 112),Z5354,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u117 Z2784 117),Z6462,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z665,(R Z3982 u78 78),Z7675,Z665⟩,⟨(R Z1498 u94 94),(R Z4817 u78 78),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2230,(R Z5717 u109 109),Z2230,Z2230⟩,⟨(R u121 Z2942 121),Z6732,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z3258 u128 128),Z6968,(R u4 Z146 4)⟩,⟨Z966,Z4238,Z966,Z966⟩,⟨Z1813,(R Z4978 u79 79),Z1813,Z1813⟩,⟨(R u112 Z2502 112),(R (R Z6026 u64 64) u128 128),(R u112 Z2502 112),(R u112 Z2502 112)⟩⟩,⟨⟨Z310,Z3536,Z7176,Z310⟩,⟨Z1154,Z4550,Z1154,Z1154⟩,⟨Z1974,Z5187,Z1974,Z1974⟩,⟨Z2706,Z6274,Z2706,Z2706⟩⟩,⟨⟨(R u4 Z551 4),Z3791,(R (R Z7391 u64 64) u128 128),(R u4 Z551 4)⟩,⟨(R Z1336 u94 94),(R (R Z4739 u78 78) u79 79),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u121 (R u106 Z2117 106) 121),Z5409,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R u53 Z2821 53),(R (R Z6530 u64 64) u128 128),(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨Z714,(R (R Z4018 u78 78) u109 109),(R (R Z7775 u64 64) u128 128),Z714⟩,⟨(R u32 (R u30 Z1516 30) 32),(R Z4848 u78 78),(R u32 (R u30 Z1516 30) 32),(R u32 (R u30 Z1516 30) 32)⟩,⟨(R Z2267 u48 48),Z5745,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨(R u121 (R u106 Z2978 106) 121),Z6777,(R u121 (R u106 Z2978 106) 121),(R u121 (R u106 Z2978 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3357,(R (R Z7026 u64 64) u128 128),(R u68 Z166 68)⟩,⟨(R u68 Z1008 68),Z4302,(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),(R (R Z5030 u79 79) u109 109),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2582,Z6090,Z2582,Z2582⟩⟩,⟨⟨(R u4 Z352 4),Z3642,Z7220,(R u4 Z352 4)⟩,⟨Z1180,(R Z4625 u109 109),Z1180,Z1180⟩,⟨Z2010,Z5264,Z2010,Z2010⟩,⟨(R u53 Z2735 53),Z6326,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3854,Z7457,(R u68 Z589 68)⟩,⟨(R u91 Z1385 91),(R (R Z4760 u78 78) u109 109),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u106 Z2179 106),(R Z5564 u109 109),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨(R Z2883 u64 64),Z6638,(R Z2883 u64 64),(R Z2883 u64 64)⟩⟩,⟨⟨(R u32 Z761 32),(R Z4045 u78 78),Z7818,(R u32 Z761 32)⟩,⟨Z1573,(R (R Z4877 u78 78) u109 109),Z1573,Z1573⟩,⟨(R u112 Z2287 112),Z5815,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨(R u121 Z3037 121),(R (R Z6838 u64 64) u128 128),(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3052,(R (R Z6873 u64 64) u128 128),(R u1 Z6 1)⟩,⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R Z4054 u79 79),Z7825,(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨(R (R Z1603 u79 79) u96 96),(R (R Z4882 u78 78) u109 109),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,⟨Z2319,(R Z5828 u109 109),Z2319,Z2319⟩⟩,⟨⟨(R u68 Z171 68),Z3376,Z7034,(R u68 Z171 68)⟩,⟨(R u68 Z1016 68),Z4310,(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),(R (R Z5035 u79 79) u109 109),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2599,Z6102,Z2599,Z2599⟩⟩,⟨⟨(R u68 Z367 68),Z3671,Z7243,(R u68 Z367 68)⟩,⟨(R u32 Z1187 32),(R Z4642 u109 109),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2018,Z5284,Z2018,Z2018⟩,⟨(R u117 Z2740 117),Z6342,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z603,Z3862,(R (R Z7473 u64 64) u128 128),Z603⟩,⟨(R u91 Z1390 91),(R Z4766 u78 78),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u106 Z2184 106),Z5581,(R u106 Z2184 106),(R u106 Z2184 106)⟩,⟨Z2904,Z6654,Z2904,Z2904⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z3104 u128 128),Z6905,(R u65 Z28 65)⟩,⟨Z888,(R Z4116 u79 79),Z888,Z888⟩,⟨(R u65 Z1698 65),(R Z4904 u79 79),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2413,Z5863,Z2413,Z2413⟩⟩,⟨⟨(R u65 Z213 65),Z3428,Z7073,(R u65 Z213 65)⟩,⟨(R u117 Z1069 117),Z4478,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R Z1919 u109 109),Z5071,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2649,Z6172,Z2649,Z2649⟩⟩,⟨⟨(R u65 Z424 65),Z3719,Z7298,(R u65 Z424 65)⟩,⟨(R Z1234 u96 96),Z4690,(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2051 u48 48),Z5307,(R Z2051 u48 48),(R Z2051 u48 48)⟩,⟨(R u53 Z2757 53),Z6414,(R u53 Z2757 53),(R u53 Z2757 53)⟩⟩,⟨⟨Z654,Z3911,(R (R Z7577 u64 64) u128 128),Z654⟩,⟨(R Z1446 u96 96),(R Z4788 u78 78),(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2215,(R Z5686 u109 109),Z2215,Z2215⟩,⟨(R u121 Z2931 121),(R (R Z6706 u64 64) u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨Z88,(R Z3209 u94 94),Z6929,Z88⟩,⟨(R Z938 u27 27),Z4181,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1773,(R Z4936 u79 79),Z1773,Z1773⟩,⟨(R u112 Z2481 112),Z5974,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z276 u78 78),Z3491,Z7155,(R Z276 u78 78)⟩,⟨(R Z1127 u94 94),Z4518,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1962,Z5159,Z1962,Z1962⟩,⟨Z2681,Z6234,Z2681,Z2681⟩⟩,⟨⟨Z500,Z3756,(R (R Z7352 u64 64) u128 128),Z500⟩,⟨Z1290,Z4721,Z1290,Z1290⟩,⟨(R u112 Z2071 112),Z5368,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u117 Z2789 117),Z6482,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z670,(R Z3988 u78 78),(R (R Z7687 u64 64) u128 128),Z670⟩,⟨(R u32 (R u30 Z1504 30) 32),(R Z4823 u78 78),(R u32 (R u30 Z1504 30) 32),(R u32 (R u30 Z1504 30) 32)⟩,⟨Z2236,Z5723,Z2236,Z2236⟩,⟨(R u57 Z2947 57),Z6745,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3319,(R (R Z6981 u64 64) u128 128),(R u4 Z153 4)⟩,⟨(R u4 Z980 4),Z4250,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,(R Z5007 u79 79),Z1818,Z1818⟩,⟨Z2507,Z6040,Z2507,Z2507⟩⟩,⟨⟨(R Z332 u79 79),Z3595,Z7185,(R Z332 u79 79)⟩,⟨Z1161,Z4602,Z1161,Z1161⟩,⟨Z1984,Z5206,Z1984,Z1984⟩,⟨Z2714,Z6286,Z2714,Z2714⟩⟩,⟨⟨(R u4 Z561 4),Z3823,(R (R Z7397 u64 64) u128 128),(R u4 Z561 4)⟩,⟨(R u91 Z1368 91),(R (R Z4746 u78 78) u79 79),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨(R u106 Z2164 106),Z5415,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R u117 Z2836 117),Z6592,(R u117 Z2836 117),(R u117 Z2836 117)⟩⟩,⟨⟨Z719,(R Z4029 u78 78),(R (R Z7790 u64 64) u128 128),Z719⟩,⟨(R u30 Z1525 30),(R Z4855 u78 78),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u106 Z2272 106),Z5751,(R u106 Z2272 106),(R u106 Z2272 106)⟩,⟨(R u57 Z3000 57),Z6789,(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z3074 u64 64),(R (R Z6882 u64 64) u128 128),(R u1 Z11 1)⟩,⟨(R u65 Z840 65),(R Z4078 u79 79),Z7834,(R u65 Z840 65)⟩,⟨(R u32 Z1611 32),(R Z4892 u78 78),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2356,(R Z5833 u109 109),Z2356,Z2356⟩⟩,⟨⟨Z175,Z3385,Z7038,Z175⟩,⟨(R u53 Z1036 53),Z4398,(R u53 Z1036 53),(R u53 Z1036 53)⟩,⟨(R u68 Z1864 68),(R Z5047 u79 79),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2607,Z6118,Z2607,Z2607⟩⟩,⟨⟨(R u68 Z377 68),Z3677,(R (R Z7264 u64 64) u128 128),(R u68 Z377 68)⟩,⟨Z1192,Z4674,Z1192,Z1192⟩,⟨Z2023,(R Z5289 u109 109),Z2023,Z2023⟩,⟨(R u117 Z2744 117),Z6354,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨Z619,Z3874,Z7483,Z619⟩,⟨Z1394,(R Z4772 u78 78),Z1394,Z1394⟩,⟨(R u106 Z2188 106),Z5586,(R u106 Z2188 106),(R u106 Z2188 106)⟩,⟨(R Z2909 u128 128),(R (R Z6670 u64 64) u128 128),(R Z2909 u128 128),(R Z2909 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 (R u53 Z3123 53) 57),Z6913,(R u65 Z32 65)⟩,⟨Z901,Z4126,Z901,Z901⟩,⟨Z1712,(R Z4916 u79 79),Z1712,Z1712⟩,⟨Z2417,Z5867,Z2417,Z2417⟩⟩,⟨⟨Z225,Z3445,Z7080,Z225⟩,⟨Z1088,Z4490,Z1088,Z1088⟩,⟨Z1938,Z5085,Z1938,Z1938⟩,⟨Z2661,Z6186,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z431 65),Z3726,Z7304,(R u65 Z431 65)⟩,⟨(R u57 Z1253 57),Z4697,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R Z2055 u48 48),Z5311,(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u53 Z2761 53),Z6430,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u30 Z658 30),Z3966,Z7620,(R u30 Z658 30)⟩,⟨(R u30 Z1455 30),(R Z4794 u78 78),(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2221,Z5698,Z2221,Z2221⟩,⟨(R u121 Z2935 121),Z6713,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3232 u64 64),Z6938,(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z943 u27 27),Z4190,(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1787,(R Z4949 u79 79),Z1787,Z1787⟩,⟨(R u112 Z2487 112),Z5994,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z281,Z3500,(R (R Z7166 u64 64) u128 128),Z281⟩,⟨Z1134,Z4530,Z1134,Z1134⟩,⟨Z1967,(R Z5170 u109 109),Z1967,Z1967⟩,⟨Z2694,Z6244,Z2694,Z2694⟩⟩,⟨⟨(R Z517 u27 27),Z3776,(R (R Z7376 u64 64) u128 128),(R Z517 u27 27)⟩,⟨Z1302,Z4729,Z1302,Z1302⟩,⟨Z2079,(R Z5396 u109 109),Z2079,Z2079⟩,⟨(R u53 Z2808 53),(R (R Z6491 u64 64) u128 128),(R u53 Z2808 53),(R u53 Z2808 53)⟩⟩,⟨⟨Z707,(R Z4004 u78 78),Z7715,Z707⟩,⟨(R u30 Z1509 30),(R Z4840 u78 78),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨Z2240,(R Z5728 u109 109),Z2240,Z2240⟩,⟨(R u57 Z2953 57),Z6749,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3337,Z7003,(R u4 Z158 4)⟩,⟨(R u4 Z987 4),Z4266,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),(R Z5011 u79 79),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6054,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u4 Z339 4),Z3619,Z7193,(R u4 Z339 4)⟩,⟨Z1169,Z4610,Z1169,Z1169⟩,⟨Z2000,Z5229,Z2000,Z2000⟩,⟨Z2718,Z6298,Z2718,Z2718⟩⟩,⟨⟨(R u68 Z574 68),Z3829,Z7428,(R u68 Z574 68)⟩,⟨(R u91 Z1373 91),(R (R Z4750 u78 78) u79 79),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R u106 Z2171 106),(R Z5534 u109 109),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u117 Z2846 117),Z6602,(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z723,(R Z4034 u78 78),Z7797,Z723⟩,⟨(R u32 Z1557 32),(R (R Z4868 u78 78) u109 109),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨Z2278,(R Z5794 u109 109),Z2278,Z2278⟩,⟨(R u57 Z3011 57),Z6804,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3088,Z6886,(R u1 Z16 1)⟩,⟨Z859,(R (R Z4092 u79 79) u109 109),(R (R Z7841 u64 64) u128 128),Z859⟩,⟨(R u32 (R u30 Z1618 30) 32),(R Z4896 u78 78),(R u32 (R u30 Z1618 30) 32),(R u32 (R u30 Z1618 30) 32)⟩,⟨(R (R Z2370 u42 42) u48 48),(R Z5837 u109 109),(R (R Z2370 u42 42) u48 48),(R (R Z2370 u42 42) u48 48)⟩⟩,⟨⟨(R u1 Z186 1),Z3413,(R (R Z7052 u64 64) u128 128),(R u1 Z186 1)⟩,⟨(R u117 Z1053 117),Z4410,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R u53 Z1885 53),(R Z5052 u79 79),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨Z2611,Z6142,Z2611,Z2611⟩⟩,⟨⟨(R u1 Z389 1),Z3686,(R (R Z7282 u64 64) u128 128),(R u1 Z389 1)⟩,⟨Z1212,Z4680,Z1212,Z1212⟩,⟨Z2027,Z5299,Z2027,Z2027⟩,⟨(R u117 Z2749 117),Z6382,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨Z623,Z3878,(R (R Z7487 u64 64) u128 128),Z623⟩,⟨(R Z1418 u27 27),(R Z4778 u78 78),(R Z1418 u27 27),(R Z1418 u27 27)⟩,⟨Z2196,Z5662,Z2196,Z2196⟩,⟨(R u57 Z2917 57),Z6682,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3158,Z6917,(R u4 (R u1 Z36 1) 4)⟩,⟨Z913,Z4154,Z913,Z913⟩,⟨(R Z1738 u42 42),(R Z4923 u79 79),(R Z1738 u42 42),(R Z1738 u42 42)⟩,⟨Z2421,Z5871,Z2421,Z2421⟩⟩,⟨⟨Z248,Z3467,Z7114,Z248⟩,⟨Z1105,Z4498,Z1105,Z1105⟩,⟨Z1947,Z5110,Z1947,Z1947⟩,⟨Z2667,Z6210,Z2667,Z2667⟩⟩,⟨⟨Z461,Z3733,(R (R Z7319 u64 64) u128 128),Z461⟩,⟨(R u121 Z1270 121),Z4704,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 Z2061 112),Z5336,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u117 Z2781 117),(R (R Z6446 u64 64) u128 128),(R u117 Z2781 117),(R u117 Z2781 117)⟩⟩,⟨⟨(R u30 Z662 30),(R (R Z3976 u78 78) u79 79),(R (R Z7666 u64 64) u128 128),(R u30 Z662 30)⟩,⟨Z1487,(R Z4798 u78 78),Z1487,Z1487⟩,⟨Z2225,Z5704,Z2225,Z2225⟩,⟨(R u121 Z2939 121),Z6725,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3237,Z6944,(R u68 (R u65 Z118 65) 68)⟩,⟨Z956,Z4220,Z956,Z956⟩,⟨Z1796,(R Z4975 u79 79),Z1796,Z1796⟩,⟨(R u112 Z2495 112),Z6014,(R u112 Z2495 112),(R u112 Z2495 112)⟩⟩,⟨⟨Z302,Z3506,(R (R Z7171 u64 64) u128 128),Z302⟩,⟨Z1150,Z4545,Z1150,Z1150⟩,⟨Z1971,Z5181,Z1971,Z1971⟩,⟨Z2698,Z6260,Z2698,Z2698⟩⟩,⟨⟨(R Z541 u79 79),Z3786,Z7385,(R Z541 u79 79)⟩,⟨Z1322,(R (R Z4734 u78 78) u79 79),Z1322,Z1322⟩,⟨(R u57 Z2100 57),Z5406,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u53 Z2818 53),Z6514,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z711,(R Z4014 u78 78),(R (R Z7729 u64 64) u128 128),Z711⟩,⟨(R u32 (R u30 Z1513 30) 32),(R Z4845 u78 78),(R u32 (R u30 Z1513 30) 32),(R u32 (R u30 Z1513 30) 32)⟩,⟨Z2252,Z5739,Z2252,Z2252⟩,⟨(R u121 (R u106 Z2975 106) 121),Z6764,(R u121 (R u106 Z2975 106) 121),(R u121 (R u106 Z2975 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3352,(R (R Z7015 u64 64) u128 128),(R u68 Z163 68)⟩,⟨(R u68 Z1002 68),Z4291,(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),(R Z5025 u79 79),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2576,Z6078,Z2576,Z2576⟩⟩,⟨⟨(R u4 Z346 4),Z3637,Z7199,(R u4 Z346 4)⟩,⟨Z1177,Z4617,Z1177,Z1177⟩,⟨Z2005,Z5256,Z2005,Z2005⟩,⟨(R u53 Z2728 53),Z6316,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3835,Z7441,(R u68 Z583 68)⟩,⟨(R u91 Z1379 91),(R Z4756 u78 78),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u106 Z2176 106),Z5557,(R u106 Z2176 106),(R u106 Z2176 106)⟩,⟨Z2878,(R (R Z6628 u64 64) u128 128),Z2878,Z2878⟩⟩,⟨⟨Z729,(R Z4039 u78 78),(R (R Z7814 u64 64) u128 128),Z729⟩,⟨Z1567,(R Z4873 u78 78),Z1567,Z1567⟩,⟨(R u106 Z2282 106),Z5812,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨(R u121 Z3028 121),Z6825,(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3100 u128 128),Z6898,(R u65 Z23 65)⟩,⟨Z879,(R Z4110 u79 79),(R (R Z7848 u64 64) u128 128),Z879⟩,⟨Z1659,(R Z4900 u78 78),Z1659,Z1659⟩,⟨(R u112 Z2388 112),Z5859,(R u112 Z2388 112),(R u112 Z2388 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3422,Z7065,(R u65 Z206 65)⟩,⟨(R u117 Z1062 117),Z4418,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u117 Z1903 117),Z5061,(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨Z2635,Z6158,Z2635,Z2635⟩⟩,⟨⟨(R u65 Z415 65),Z3692,Z7290,(R u65 Z415 65)⟩,⟨(R Z1229 u96 96),Z4685,(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2033,Z5303,Z2033,Z2033⟩,⟨Z2753,(R (R Z6398 u64 64) u128 128),Z2753,Z2753⟩⟩,⟨⟨(R (R (R Z649 u78 78) u79 79) u109 109),Z3883,(R (R Z7545 u64 64) u128 128),(R (R (R Z649 u78 78) u79 79) u109 109)⟩,⟨(R u91 Z1429 91),(R Z4782 u78 78),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2200,Z5679,Z2200,Z2200⟩,⟨(R u57 Z2926 57),Z6694,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z3205 u128 128),Z6924,(R u68 (R u65 Z62 65) 68)⟩,⟨Z917,Z4169,Z917,Z917⟩,⟨(R u106 Z1749 106),(R (R Z4929 u79 79) u109 109),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨(R u112 Z2433 112),Z5958,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z254,Z3472,(R (R Z7127 u64 64) u128 128),Z254⟩,⟨(R Z1123 u94 94),Z4506,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1955,Z5132,Z1955,Z1955⟩,⟨Z2672,Z6224,Z2672,Z2672⟩⟩,⟨⟨(R u106 Z476 106),Z3739,Z7334,(R u106 Z476 106)⟩,⟨(R u121 (R u91 Z1277 91) 121),Z4714,(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨Z2066,(R Z5355 u109 109),Z2066,Z2066⟩,⟨(R u117 Z2785 117),Z6466,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨(R u30 Z666 30),(R Z3984 u78 78),(R (R Z7677 u64 64) u128 128),(R u30 Z666 30)⟩,⟨Z1499,(R (R Z4818 u78 78) u109 109),Z1499,Z1499⟩,⟨Z2232,Z5719,Z2232,Z2232⟩,⟨(R u121 Z2943 121),Z6733,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),(R Z3259 u128 128),(R (R Z6970 u64 64) u128 128),(R u4 Z147 4)⟩,⟨Z970,Z4243,Z970,Z970⟩,⟨Z1814,(R (R Z4994 u79 79) u109 109),Z1814,Z1814⟩,⟨(R (R u112 Z2503 112) u128 128),(R (R Z6028 u64 64) u128 128),(R (R u112 Z2503 112) u128 128),(R (R u112 Z2503 112) u128 128)⟩⟩,⟨⟨Z317,Z3540,Z7179,Z317⟩,⟨Z1155,(R Z4590 u109 109),Z1155,Z1155⟩,⟨Z1975,Z5188,Z1975,Z1975⟩,⟨Z2707,Z6278,Z2707,Z2707⟩⟩,⟨⟨(R u4 Z554 4),Z3801,Z7392,(R u4 Z554 4)⟩,⟨(R Z1337 u94 94),(R (R Z4740 u78 78) u79 79),(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R u121 (R u106 Z2119 106) 121),Z5411,(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R u53 Z2822 53),(R (R Z6532 u64 64) u128 128),(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z715,(R (R Z4019 u78 78) u109 109),Z7779,Z715⟩,⟨(R u30 Z1517 30),(R Z4850 u78 78),(R u30 Z1517 30),(R u30 Z1517 30)⟩,⟨(R (R Z2268 u42 42) u48 48),Z5746,(R (R Z2268 u42 42) u48 48),(R (R Z2268 u42 42) u48 48)⟩,⟨(R u121 Z2979 121),(R (R Z6778 u64 64) u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3359,Z7028,(R u68 Z167 68)⟩,⟨(R u68 Z1010 68),Z4303,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),(R (R Z5031 u79 79) u109 109),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2583,Z6092,Z2583,Z2583⟩⟩,⟨⟨(R u4 Z353 4),Z3645,Z7229,(R u4 Z353 4)⟩,⟨Z1181,(R Z4626 u109 109),Z1181,Z1181⟩,⟨Z2011,Z5266,Z2011,Z2011⟩,⟨(R u53 Z2736 53),Z6330,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3858,Z7458,(R u68 Z590 68)⟩,⟨(R u91 Z1386 91),(R Z4762 u78 78),(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u106 Z2180 106),(R Z5565 u109 109),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨(R Z2884 u64 64),Z6642,(R Z2884 u64 64),(R Z2884 u64 64)⟩⟩,⟨⟨(R u32 Z764 32),(R Z4046 u78 78),Z7820,(R u32 Z764 32)⟩,⟨(R u91 Z1590 91),(R (R Z4878 u78 78) u109 109),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2299,Z5816,Z2299,Z2299⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6852,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3066,(R (R Z6877 u64 64) u128 128),(R u1 Z7 1)⟩,⟨(R u1 Z814 1),(R Z4058 u79 79),(R (R Z7829 u64 64) u128 128),(R u1 Z814 1)⟩,⟨(R u32 (R u30 Z1607 30) 32),(R Z4889 u78 78),(R u32 (R u30 Z1607 30) 32),(R u32 (R u30 Z1607 30) 32)⟩,⟨Z2320,(R Z5830 u109 109),Z2320,Z2320⟩⟩,⟨⟨(R u68 Z172 68),Z3380,(R (R Z7035 u64 64) u128 128),(R u68 Z172 68)⟩,⟨Z1023,Z4312,Z1023,Z1023⟩,⟨(R u68 Z1860 68),(R Z5042 u79 79),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2601,Z6106,Z2601,Z2601⟩⟩,⟨⟨(R u68 Z371 68),Z3672,Z7245,(R u68 Z371 68)⟩,⟨Z1189,(R Z4644 u109 109),Z1189,Z1189⟩,⟨Z2020,(R Z5286 u109 109),Z2020,Z2020⟩,⟨(R u117 Z2741 117),(R (R Z6346 u64 64) u128 128),(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z609,Z3866,Z7476,Z609⟩,⟨(R u91 Z1391 91),(R Z4767 u78 78),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u106 Z2185 106),Z5582,(R u106 Z2185 106),(R u106 Z2185 106)⟩,⟨(R Z2906 u128 128),Z6658,(R Z2906 u128 128),(R Z2906 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 (R u53 Z3110 53) 57),Z6908,(R u65 Z29 65)⟩,⟨Z895,(R Z4118 u79 79),Z895,Z895⟩,⟨(R u65 Z1700 65),(R Z4912 u79 79),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2414,Z5864,Z2414,Z2414⟩⟩,⟨⟨(R u65 Z214 65),Z3430,Z7077,(R u65 Z214 65)⟩,⟨Z1076,Z4480,Z1076,Z1076⟩,⟨Z1924,Z5072,Z1924,Z1924⟩,⟨Z2658,Z6174,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z427 65),Z3721,Z7299,(R u65 Z427 65)⟩,⟨Z1235,Z4692,Z1235,Z1235⟩,⟨(R Z2052 u48 48),Z5308,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u53 Z2758 53),Z6418,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u30 Z655 30),Z3950,(R (R Z7587 u64 64) u128 128),(R u30 Z655 30)⟩,⟨Z1447,(R Z4790 u78 78),Z1447,Z1447⟩,⟨Z2216,Z5693,Z2216,Z2216⟩,⟨(R u121 Z2932 121),(R (R Z6708 u64 64) u128 128),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3211,(R (R Z6931 u64 64) u128 128),(R u4 (R u1 Z89 1) 4)⟩,⟨Z940,Z4182,Z940,Z940⟩,⟨Z1776,(R Z4943 u79 79),Z1776,Z1776⟩,⟨(R u112 Z2482 112),Z5978,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z277,Z3493,(R (R Z7157 u64 64) u128 128),Z277⟩,⟨(R Z1128 u94 94),Z4520,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1963,Z5164,Z1963,Z1963⟩,⟨Z2683,Z6236,Z2683,Z2683⟩⟩,⟨⟨Z506,Z3757,Z7367,Z506⟩,⟨(R u30 Z1294 30),Z4722,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2072,(R Z5382 u109 109),Z2072,Z2072⟩,⟨Z2805,Z6486,Z2805,Z2805⟩⟩,⟨⟨(R u30 Z671 30),(R Z3993 u78 78),(R (R Z7704 u64 64) u128 128),(R u30 Z671 30)⟩,⟨(R u30 Z1506 30),(R Z4824 u78 78),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2237,Z5724,Z2237,Z2237⟩,⟨(R u57 Z2948 57),Z6746,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3321,(R (R Z6991 u64 64) u128 128),(R u4 Z154 4)⟩,⟨(R u4 Z982 4),Z4252,(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),(R Z5008 u79 79),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6042,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R Z333 u79 79),Z3596,Z7186,(R Z333 u79 79)⟩,⟨Z1163,Z4604,Z1163,Z1163⟩,⟨Z1986,Z5207,Z1986,Z1986⟩,⟨Z2715,(R (R Z6290 u64 64) u128 128),Z2715,Z2715⟩⟩,⟨⟨(R u4 Z563 4),Z3826,(R (R Z7410 u64 64) u128 128),(R u4 Z563 4)⟩,⟨(R u91 Z1369 91),(R (R Z4747 u78 78) u79 79),(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R u106 Z2166 106),Z5416,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R u117 Z2843 117),Z6594,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z720,(R Z4031 u78 78),(R (R Z7793 u64 64) u128 128),Z720⟩,⟨Z1553,(R Z4856 u78 78),Z1553,Z1553⟩,⟨(R u112 Z2273 112),Z5752,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u57 Z3001 57),Z6790,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z3075 u64 64),(R (R Z6883 u64 64) u128 128),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),(R Z4086 u79 79),Z7835,(R u65 Z843 65)⟩,⟨(R u32 Z1612 32),(R Z4893 u78 78),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨Z2357,(R Z5834 u109 109),Z2357,Z2357⟩⟩,⟨⟨(R u1 Z176 1),Z3386,Z7042,(R u1 Z176 1)⟩,⟨(R u53 Z1038 53),Z4400,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1871,(R Z5048 u79 79),Z1871,Z1871⟩,⟨Z2608,Z6122,Z2608,Z2608⟩⟩,⟨⟨(R u68 Z378 68),Z3682,(R (R Z7271 u64 64) u128 128),(R u68 Z378 68)⟩,⟨(R u32 Z1197 32),Z4676,(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨Z2024,(R Z5290 u109 109),Z2024,Z2024⟩,⟨(R u117 Z2745 117),Z6358,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨Z620,Z3875,Z7484,Z620⟩,⟨(R u32 Z1407 32),(R Z4773 u78 78),(R u32 Z1407 32),(R u32 Z1407 32)⟩,⟨Z2189,Z5654,Z2189,Z2189⟩,⟨(R Z2910 u128 128),(R (R Z6672 u64 64) u128 128),(R Z2910 u128 128),(R Z2910 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 (R u117 Z3136 117) 121),Z6914,(R u65 Z33 65)⟩,⟨Z903,Z4136,Z903,Z903⟩,⟨Z1718,(R Z4917 u79 79),Z1718,Z1718⟩,⟨Z2418,Z5868,Z2418,Z2418⟩⟩,⟨⟨Z228,Z3446,(R (R Z7081 u64 64) u128 128),Z228⟩,⟨(R u30 Z1090 30),Z4492,(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨Z1939,Z5086,Z1939,Z1939⟩,⟨Z2663,Z6190,Z2663,Z2663⟩⟩,⟨⟨Z436,Z3727,Z7305,Z436⟩,⟨(R u57 Z1254 57),Z4699,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2056 u48 48),Z5312,(R Z2056 u48 48),(R Z2056 u48 48)⟩,⟨(R u53 Z2762 53),Z6434,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨Z659,Z3971,Z7640,Z659⟩,⟨Z1459,(R Z4795 u78 78),Z1459,Z1459⟩,⟨Z2222,Z5699,Z2222,Z2222⟩,⟨(R u121 Z2936 121),Z6716,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z3233 u64 64),Z6940,(R u68 (R u65 Z115 65) 68)⟩,⟨Z950,Z4198,Z950,Z950⟩,⟨Z1788,(R Z4950 u79 79),Z1788,Z1788⟩,⟨(R u112 Z2489 112),Z6002,(R u112 Z2489 112),(R u112 Z2489 112)⟩⟩,⟨⟨Z289,Z3501,Z7167,Z289⟩,⟨Z1135,Z4532,Z1135,Z1135⟩,⟨Z1968,(R Z5171 u109 109),Z1968,Z1968⟩,⟨Z2695,Z6246,Z2695,Z2695⟩⟩,⟨⟨Z523,Z3778,Z7377,Z523⟩,⟨(R u30 Z1305 30),Z4730,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨Z2083,Z5403,Z2083,Z2083⟩,⟨(R u53 Z2809 53),(R (R Z6492 u64 64) u128 128),(R u53 Z2809 53),(R u53 Z2809 53)⟩⟩,⟨⟨Z708,(R Z4005 u78 78),Z7720,Z708⟩,⟨(R u30 Z1510 30),(R (R Z4841 u78 78) u109 109),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨Z2241,(R Z5729 u109 109),Z2241,Z2241⟩,⟨(R u57 Z2955 57),Z6760,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3339,Z7005,(R u68 Z160 68)⟩,⟨(R u4 Z989 4),Z4272,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),(R (R Z5021 u79 79) u109 109),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6058,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u4 Z340 4),Z3620,Z7194,(R u4 Z340 4)⟩,⟨Z1172,Z4613,Z1172,Z1172⟩,⟨Z2001,Z5233,Z2001,Z2001⟩,⟨(R u53 Z2721 53),Z6302,(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z577 68),Z3830,Z7430,(R u68 Z577 68)⟩,⟨(R u91 Z1374 91),(R Z4751 u78 78),(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R u106 Z2173 106),Z5538,(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R u117 Z2847 117),Z6606,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z724,(R Z4035 u78 78),(R (R Z7802 u64 64) u128 128),Z724⟩,⟨(R u32 Z1561 32),(R Z4870 u78 78),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u112 (R u106 Z2279 106) 112),(R Z5795 u109 109),(R u112 (R u106 Z2279 106) 112),(R u112 (R u106 Z2279 106) 112)⟩,⟨(R u57 Z3013 57),(R (R Z6805 u64 64) u128 128),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3093,Z6888,(R u1 Z18 1)⟩,⟨Z864,(R Z4097 u79 79),(R (R Z7842 u64 64) u128 128),Z864⟩,⟨(R u32 (R u30 Z1620 30) 32),(R Z4897 u78 78),(R u32 (R u30 Z1620 30) 32),(R u32 (R u30 Z1620 30) 32)⟩,⟨(R (R Z2374 u42 42) u48 48),Z5855,(R (R Z2374 u42 42) u48 48),(R (R Z2374 u42 42) u48 48)⟩⟩,⟨⟨(R u1 Z192 1),Z3415,Z7053,(R u1 Z192 1)⟩,⟨(R u117 Z1056 117),Z4413,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1888 53),(R Z5053 u79 79),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨Z2613,Z6146,Z2613,Z2613⟩⟩,⟨⟨(R u1 Z392 1),Z3689,(R (R Z7286 u64 64) u128 128),(R u1 Z392 1)⟩,⟨Z1218,Z4681,Z1218,Z1218⟩,⟨Z2028,Z5300,Z2028,Z2028⟩,⟨(R u117 Z2750 117),Z6386,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R (R Z646 u78 78) u79 79),Z3880,(R (R Z7488 u64 64) u128 128),(R (R Z646 u78 78) u79 79)⟩,⟨(R u91 Z1422 91),(R Z4779 u78 78),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2197,Z5675,Z2197,Z2197⟩,⟨(R u57 Z2918 57),(R (R Z6686 u64 64) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u30 Z3177 30),Z6919,(R u4 (R u1 Z37 1) 4)⟩,⟨Z914,(R Z4158 u109 109),Z914,Z914⟩,⟨(R u106 Z1743 106),(R Z4925 u79 79),(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨(R Z2423 u48 48),Z5872,(R Z2423 u48 48),(R Z2423 u48 48)⟩⟩,⟨⟨Z249,Z3469,Z7115,Z249⟩,⟨Z1108,Z4502,Z1108,Z1108⟩,⟨Z1948,Z5113,Z1948,Z1948⟩,⟨Z2668,Z6214,Z2668,Z2668⟩⟩,⟨⟨(R Z462 u42 42),Z3735,Z7323,(R Z462 u42 42)⟩,⟨(R u121 Z1271 121),Z4706,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2062,Z5337,Z2062,Z2062⟩,⟨(R u117 Z2782 117),(R (R Z6448 u64 64) u128 128),(R u117 Z2782 117),(R u117 Z2782 117)⟩⟩,⟨⟨Z663,(R Z3977 u78 78),Z7670,Z663⟩,⟨(R Z1495 u94 94),(R Z4814 u78 78),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2226,Z5705,Z2226,Z2226⟩,⟨(R u121 Z2940 121),Z6727,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3256,(R (R Z6945 u64 64) u128 128),(R u4 Z144 4)⟩,⟨(R u91 Z958 91),(R Z4221 u109 109),(R u91 Z958 91),(R u91 Z958 91)⟩,⟨Z1802,(R Z4976 u79 79),Z1802,Z1802⟩,⟨(R u112 Z2498 112),Z6018,(R u112 Z2498 112),(R u112 Z2498 112)⟩⟩,⟨⟨Z303,Z3517,(R (R Z7172 u64 64) u128 128),Z303⟩,⟨Z1151,Z4548,Z1151,Z1151⟩,⟨Z1972,Z5182,Z1972,Z1972⟩,⟨Z2699,Z6266,Z2699,Z2699⟩⟩,⟨⟨Z546,Z3787,(R (R Z7387 u64 64) u128 128),Z546⟩,⟨Z1328,(R (R Z4735 u78 78) u79 79),Z1328,Z1328⟩,⟨(R u57 Z2102 57),Z5407,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u53 Z2819 53),Z6518,(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z712,(R Z4016 u78 78),(R (R Z7731 u64 64) u128 128),Z712⟩,⟨(R u32 (R u30 Z1514 30) 32),(R Z4846 u78 78),(R u32 (R u30 Z1514 30) 32),(R u32 (R u30 Z1514 30) 32)⟩,⟨(R (R Z2264 u42 42) u48 48),Z5743,(R (R Z2264 u42 42) u48 48),(R (R Z2264 u42 42) u48 48)⟩,⟨(R u121 Z2976 121),Z6775,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3353,Z7019,(R u68 Z164 68)⟩,⟨(R u68 Z1004 68),Z4293,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),(R Z5027 u79 79),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2580,Z6082,Z2580,Z2580⟩⟩,⟨⟨(R u4 Z347 4),Z3639,Z7200,(R u4 Z347 4)⟩,⟨Z1178,Z4618,Z1178,Z1178⟩,⟨Z2008,Z5257,Z2008,Z2008⟩,⟨(R u53 Z2729 53),Z6318,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3837,(R (R Z7443 u64 64) u128 128),(R u68 Z586 68)⟩,⟨(R u91 Z1381 91),(R Z4757 u78 78),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u106 Z2177 106),(R Z5562 u109 109),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨(R Z2880 u64 64),Z6630,(R Z2880 u64 64),(R Z2880 u64 64)⟩⟩,⟨⟨Z731,(R Z4041 u78 78),(R (R Z7816 u64 64) u128 128),Z731⟩,⟨Z1568,(R Z4874 u78 78),Z1568,Z1568⟩,⟨(R u106 Z2284 106),Z5813,(R u106 Z2284 106),(R u106 Z2284 106)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z6828 u64 64) u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z3101 u128 128),(R (R Z6900 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z882,(R Z4113 u79 79),(R (R Z7850 u64 64) u128 128),Z882⟩,⟨(R u1 Z1663 1),(R Z4901 u78 78),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u106 Z2391 106),Z5860,(R u106 Z2391 106),(R u106 Z2391 106)⟩⟩,⟨⟨(R u65 Z207 65),Z3424,Z7066,(R u65 Z207 65)⟩,⟨(R u117 Z1064 117),Z4469,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1907 117),(R Z5065 u109 109),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨Z2639,Z6162,Z2639,Z2639⟩⟩,⟨⟨(R u65 Z418 65),Z3696,(R (R Z7291 u64 64) u128 128),(R u65 Z418 65)⟩,⟨(R Z1230 u96 96),Z4686,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2040,Z5304,Z2040,Z2040⟩,⟨(R u53 Z2754 53),(R (R Z6400 u64 64) u128 128),(R u53 Z2754 53),(R u53 Z2754 53)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z3884,(R (R Z7565 u64 64) u128 128),(R (R Z650 u78 78) u109 109)⟩,⟨(R u91 Z1430 91),(R Z4783 u78 78),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2207,(R Z5683 u109 109),Z2207,Z2207⟩,⟨(R u57 Z2928 57),(R (R Z6698 u64 64) u128 128),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z3206 u94 94) u128 128),Z6926,(R u68 (R u65 Z63 65) 68)⟩,⟨Z918,Z4170,Z918,Z918⟩,⟨(R u106 Z1755 106),(R Z4932 u79 79),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨(R u112 Z2435 112),Z5962,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z264,Z3475,Z7141,Z264⟩,⟨(R Z1124 u94 94),Z4507,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1957,Z5136,Z1957,Z1957⟩,⟨Z2675,Z6226,Z2675,Z2675⟩⟩,⟨⟨(R u106 Z482 106),Z3741,Z7339,(R u106 Z482 106)⟩,⟨(R u121 Z1279 121),Z4715,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u112 Z2067 112),Z5360,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u117 Z2786 117),Z6470,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z667,(R Z3985 u78 78),(R (R Z7681 u64 64) u128 128),Z667⟩,⟨(R u32 (R u30 Z1501 30) 32),(R Z4820 u78 78),(R u32 (R u30 Z1501 30) 32),(R u32 (R u30 Z1501 30) 32)⟩,⟨Z2233,Z5720,Z2233,Z2233⟩,⟨(R u121 Z2944 121),Z6736,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z3260 u128 128),Z6973,(R u4 Z150 4)⟩,⟨(R u4 Z973 4),Z4245,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,(R Z5000 u79 79),Z1815,Z1815⟩,⟨(R (R u112 Z2504 112) u128 128),Z6030,(R (R u112 Z2504 112) u128 128),(R (R u112 Z2504 112) u128 128)⟩⟩,⟨⟨(R Z328 u79 79),Z3587,Z7180,(R Z328 u79 79)⟩,⟨Z1157,(R Z4592 u109 109),Z1157,Z1157⟩,⟨Z1976,Z5189,Z1976,Z1976⟩,⟨Z2709,Z6280,Z2709,Z2709⟩⟩,⟨⟨(R u4 Z555 4),Z3803,(R (R Z7394 u64 64) u128 128),(R u4 Z555 4)⟩,⟨Z1338,(R (R Z4742 u78 78) u79 79),Z1338,Z1338⟩,⟨(R u121 Z2123 121),Z5412,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u117 Z2833 117),Z6578,(R u117 Z2833 117),(R u117 Z2833 117)⟩⟩,⟨⟨Z716,(R Z4025 u78 78),(R (R Z7781 u64 64) u128 128),Z716⟩,⟨(R u30 Z1518 30),(R (R Z4851 u78 78) u109 109),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u112 (R u106 Z2269 106) 112),Z5747,(R u112 (R u106 Z2269 106) 112),(R u112 (R u106 Z2269 106) 112)⟩,⟨(R u121 (R u106 Z2980 106) 121),Z6781,(R u121 (R u106 Z2980 106) 121),(R u121 (R u106 Z2980 106) 121)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3372,(R (R Z7030 u64 64) u128 128),(R u68 Z168 68)⟩,⟨(R u68 Z1012 68),Z4305,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),(R (R Z5032 u79 79) u109 109),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2584,Z6094,Z2584,Z2584⟩⟩,⟨⟨(R u68 Z361 68),Z3647,Z7235,(R u68 Z361 68)⟩,⟨Z1182,(R Z4634 u109 109),Z1182,Z1182⟩,⟨Z2012,Z5267,Z2012,Z2012⟩,⟨(R u117 Z2737 117),Z6334,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨(R u68 Z592 68),Z3859,(R (R Z7460 u64 64) u128 128),(R u68 Z592 68)⟩,⟨(R u91 Z1387 91),(R Z4763 u78 78),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u106 Z2181 106),Z5573,(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2885 u64 64),Z6646,(R Z2885 u64 64),(R Z2885 u64 64)⟩⟩,⟨⟨(R u32 Z766 32),(R Z4048 u78 78),Z7821,(R u32 Z766 32)⟩,⟨(R u91 Z1592 91),(R (R Z4879 u78 78) u109 109),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2302,(R Z5823 u109 109),Z2302,Z2302⟩,⟨(R u121 Z3039 121),(R (R Z6855 u64 64) u128 128),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39228 ok39228)
