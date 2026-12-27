import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s27461 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3424633) (lf 155653) (lf 155653)) (node (lf 15637749927) (lf 11677630510) (lf 15637749927) (lf 15637749927)) (node (lf 7047159881) (lf 5903633724897170210836) (lf 7047159881) (lf 7047159881)) (lf 7449927759)) (node (node (lf 13624270987) (lf 810743599498428462) (lf 13624270987) (lf 13624270987)) (node (lf 105015240155303) (lf 138552156323916) (lf 105015240155303) (lf 105015240155303)) (node (lf 131405666967695) (lf 7305631311597431685142) (lf 131405666967695) (lf 131405666967695)) (lf 2040053)) (node (node (lf 7748434236364146507923) (lf 112159246516300) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 103916265447573) (lf 936839988602601510) (lf 103916265447573) (lf 103916265447573)) (node (lf 53332287332425) (lf 7674674284960909033504) (lf 53332287332425) (lf 53332287332425)) (lf 14093884496544902529086)) (node (node (lf 10478020867438799962132) (lf 16643981340) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 68723570860085) (lf 5903624714399380570126) (lf 68723570860085) (lf 68723570860085)) (node (lf 1108016365787996326) (lf 990906279982137406) (lf 1108016365787996326) (lf 1108016365787996326)) (lf 3211577))) (node (node (node (lf 1204363) (lf 3473791) (lf 1204363) (lf 1204363)) (node (lf 12550791339) (lf 8855401021365870575662) (lf 12550791339) (lf 12550791339)) (node (lf 13893214411) (lf 6789122476433113088020) (lf 13893214411) (lf 13893214411)) (lf 1974385)) (node (node (lf 43433863667727) (lf 98965106884660) (lf 43433863667727) (lf 43433863667727)) (node (lf 1450033) (lf 17046683732) (lf 1450033) (lf 1450033)) (node (lf 132505178595533) (lf 990900779739562006) (lf 132505178595533) (lf 132505178595533)) (lf 17114783975)) (node (node (lf 14429642899) (lf 139647037456468) (lf 14429642899) (lf 14429642899)) (node (lf 16577454265) (lf 5682263784414951669772) (lf 16577454265) (lf 16577454265)) (node (lf 12765696388194831515674) (lf 990900780410650656) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3416479)) (node (node (lf 10551816850933027127310) (lf 11543085086) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 138551150149804) (lf 990874390923231246) (lf 138551150149804) (lf 138551150149804)) (lf 9150666052579047833768) (lf 3375437))) (node (node (node (lf 122887) (lf 8926167068) (lf 122887) (lf 122887)) (node (lf 97318390292621) (lf 139650057355316) (lf 97318390292621) (lf 97318390292621)) (node (lf 12249124496039062568972) (lf 7674638249566820237332) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 132506789224625)) (node (node (lf 3288473615) (lf 13825064967) (lf 3288473615) (lf 3288473615)) (node (lf 1080961229026328744) (lf 136354877866086) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14430134467) (lf 990883187821690906) (lf 14430134467) (lf 14430134467)) (lf 16712114393)) (node (node (lf 14563877015) (lf 1135043454599921784) (lf 14563877015) (lf 14563877015)) (node (lf 1405189058262794264) (lf 6936669403027247153164) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 14698602703) (lf 990906278237306916) (lf 14698602703) (lf 14698602703)) (lf 3227927)) (node (node (lf 11476967587) (lf 17046683678) (lf 11476967587) (lf 11476967587)) (node (lf 14161600707) (lf 7305631307199385174030) (lf 14161600707) (lf 14161600707)) (lf 1941707) (lf 3440987))) (node (node (node (lf 1646725) (lf 113258757996574) (lf 1646725) (lf 1646725)) (node (lf 8707655931444491223180) (lf 136351925076026) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 1044956069761974292) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 2007219)) (node (node (lf 14027071633) (lf 15436128358) (lf 14027071633) (lf 14027071633)) (node (lf 12550824083) (lf 1130488178395004942) (lf 12550824083) (lf 12550824083)) (node (lf 14564384979) (lf 990906277566218266) (lf 14564384979) (lf 14564384979)) (lf 14020088513050675347516)) (node (node (lf 119857170497674) (lf 11543085084) (lf 119857170497674) (lf 119857170497674)) (node (lf 105016045559987) (lf 990888684440387596) (lf 105016045559987) (lf 105016045559987)) (node (lf 16443580581) (lf 990906279042613296) (lf 16443580581) (lf 16443580581)) (lf 3162407)) (node (node (lf 15503581351) (lf 117659287601196) (lf 15503581351) (lf 15503581351)) (node (lf 127008023109831) (lf 990888684574605326) (lf 127008023109831) (lf 127008023109831)) (lf 1974509) (lf 3391851)))) (node (node (node (node (lf 286731) (lf 3219847) (lf 286731) (lf 286731)) (node (lf 12416589993) (lf 126455514972206) (lf 12416589993) (lf 12416589993)) (node (lf 15638012103) (lf 990874391325884436) (lf 15638012103) (lf 15638012103)) (lf 7449731119)) (node (node (lf 1155085) (lf 927837189810274350) (lf 1155085) (lf 1155085)) (node (lf 131403519221903) (lf 13825212494) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 8560009908611962896406) (lf 16040714383) (lf 16040714383)) (lf 2007221)) (node (node (lf 83417800140907063963435012) (lf 1135019265209892940) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 103915996881045) (lf 138003474776124) (lf 103915996881045) (lf 103915996881045)) (node (lf 136903762043081) (lf 7010609512704666730528) (lf 136903762043081) (lf 136903762043081)) (lf 17114718399)) (node (node (lf 18144022454295) (lf 112156629106716) (lf 18144022454295) (lf 18144022454295)) (node (lf 33538661785629) (lf 7010429358823966933006) (lf 33538661785629) (lf 33538661785629)) (node (lf 66528037642313) (lf 8560262135479863541828) (lf 66528037642313) (lf 66528037642313)) (lf 3359035))) (node (node (node (lf 1597587) (lf 1105925) (lf 1597587) (lf 1597587)) (node (lf 6862972516324592599178) (lf 9298276001523035996206) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 13893198019) (lf 7969714097152671875092) (lf 13893198019) (lf 13893198019)) (lf 13577312605488510992432)) (node (node (lf 81605370723245044590043142) (lf 1144013270459334708) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 11215841098488869093392) (lf 139652339056726) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 132505178579089) (lf 6789122479731647971354) (lf 132505178579089) (lf 132505178579089)) (lf 2023655)) (node (node (lf 2214797335) (lf 119855827910746) (lf 2214797335) (lf 2214797335)) (node (lf 12013854871) (lf 6789068428839538032652) (lf 12013854871) (lf 12013854871)) (node (lf 121510733439131) (lf 1044956070567280672) (lf 121510733439131) (lf 121510733439131)) (lf 3227913)) (node (node (lf 53328528793629) (lf 12482723870) (lf 53328528793629) (lf 53328528793629)) (node (lf 69823216705567) (lf 6789095451536813932558) (lf 69823216705567) (lf 69823216705567)) (lf 893003) (lf 3457359))) (node (node (node (lf 1171591) (lf 131950455947292) (lf 1171591) (lf 1171591)) (node (lf 103915728511141) (lf 9150548929844295155764) (lf 103915728511141) (lf 103915728511141)) (node (lf 112713566560397) (lf 7674674278363839266836) (lf 112713566560397) (lf 112713566560397)) (lf 958563)) (node (node (lf 5435957261) (lf 688135) (lf 5435957261) (lf 5435957261)) (node (lf 1080961228892078224) (lf 139654083887216) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 981902380672499858) (lf 6936804518712649908250) (lf 981902380672499858) (lf 981902380672499858)) (lf 16711884985)) (node (node (lf 12416458905) (lf 245788) (lf 12416458905) (lf 12416458905)) (node (lf 16711622837) (lf 6493974566855176880140) (lf 16711622837) (lf 16711622837)) (node (lf 139652608213198) (lf 8560118003799113007142) (lf 139652608213198) (lf 139652608213198)) (lf 3162395)) (node (node (lf 1351717) (lf 126450682986526) (lf 1351717) (lf 1351717)) (node (lf 11953832472922519257092) (lf 8560009904213916385294) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 1958059) (lf 3318163))) (node (node (node (lf 1384601) (lf 131950455947294) (lf 1384601) (lf 1384601)) (node (lf 1433647) (lf 102261024522298) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898083468) (lf 6789095455934860443670) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 2056403)) (node (node (lf 1543675923) (lf 16107233392) (lf 1543675923) (lf 1543675923)) (node (lf 33538930286629) (lf 936830092997951508) (lf 33538930286629) (lf 33538930286629)) (node (lf 14564384919) (lf 6789140497428692369440) (lf 14564384919) (lf 14564384919)) (lf 16980549853)) (node (node (lf 981886983751221386) (lf 1080962874132037660) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399648923) (lf 7674692288364302270476) (lf 103916399648923) (lf 103916399648923)) (node (lf 129757942939812) (lf 7969840217733447778360) (lf 129757942939812) (lf 129757942939812)) (lf 3375405)) (node (node (lf 3288670247) (lf 136350985551916) (lf 3288670247) (lf 3288670247)) (node (lf 8486466157489772093574) (lf 7010609502809062080526) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 2072813) (lf 3408241)))) (node (node (node (node (lf 1138821) (lf 3441021) (lf 1138821) (lf 1138821)) (node (lf 3154485291) (lf 139649654702126) (lf 3154485291) (lf 3154485291)) (node (lf 14564335817) (lf 6936669407425293664276) (lf 14564335817) (lf 14564335817)) (lf 16175194287)) (node (node (lf 112709673787531) (lf 837768495663366196) (lf 112709673787531) (lf 112709673787531)) (node (lf 105015105872015) (lf 139651802185806) (lf 105015105872015) (lf 105015105872015)) (node (lf 62127843434573) (lf 7674674279463350894614) (lf 62127843434573) (lf 62127843434573)) (lf 8121147479)) (node (node (lf 810731505810817156) (lf 1035941173053407310) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002839869819446395028) (lf 138003474939984) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 136354006220952) (lf 8560136014899087638560) (lf 136354006220952) (lf 136354006220952)) (lf 17114833137)) (node (node (lf 34636831121431) (lf 117653516222492) (lf 34636831121431) (lf 34636831121431)) (node (lf 103916399665325) (lf 5903633721598635327502) (lf 103916399665325) (lf 103916399665325)) (node (lf 16175145191) (lf 8560262136579375169606) (lf 16175145191) (lf 16175145191)) (lf 3522875))) (node (node (node (lf 172037) (lf 98965106622492) (lf 172037) (lf 172037)) (node (lf 26941055082509) (lf 9371783757939645825076) (lf 26941055082509) (lf 26941055082509)) (node (lf 14698504331) (lf 6789140490831622602772) (lf 14698504331) (lf 14698504331)) (lf 16175194321)) (node (node (lf 783705509597364358) (lf 927843786880041018) (lf 783705509597364358) (lf 783705509597364358)) (node (lf 97318524526761) (lf 138553095848026) (lf 97318524526761) (lf 97318524526761)) (node (lf 1080978823360118928) (lf 7305631313796454940698) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 66527500640313)) (node (node (lf 3825410069) (lf 131950455947360) (lf 3825410069) (lf 3825410069)) (node (lf 855785096216887446) (lf 7674512144379207122956) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 14698504347) (lf 6936768495413189017636) (lf 14698504347) (lf 14698504347)) (lf 3195149)) (node (node (lf 10805772432) (lf 688158) (lf 10805772432) (lf 10805772432)) (node (lf 140200551866543) (lf 7674539167076483022862) (lf 140200551866543) (lf 140200551866543)) (lf 909387) (lf 3424597))) (node (node (node (lf 79791760605869320014184452) (lf 95666571690014) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 130304812916909) (lf 112162668904506) (lf 130304812916909) (lf 130304812916909)) (node (lf 114912724033677) (lf 7674692292762348781588) (lf 114912724033677) (lf 114912724033677)) (lf 974931)) (node (node (lf 9731956877) (lf 14362001415) (lf 9731956877) (lf 9731956877)) (node (lf 1482931) (lf 139646433230932) (lf 1482931) (lf 1482931)) (node (lf 12544308436063486623764) (lf 7969840201240773361690) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 1007707)) (node (node (lf 32437673631771) (lf 117653515780124) (lf 32437673631771) (lf 32437673631771)) (node (lf 136901614280857) (lf 7674566187574735667212) (lf 136901614280857) (lf 136901614280857)) (node (lf 17047404750) (lf 7010591507102250238000) (lf 17047404750) (lf 17047404750)) (lf 3522845)) (node (node (lf 99517413531813) (lf 1080983764853276702) (lf 99517413531813) (lf 99517413531813)) (node (lf 1630279) (lf 6936723447322287325198) (lf 1630279) (lf 1630279)) (lf 1126030764565676202) (lf 3473761))) (node (node (node (lf 1006739467) (lf 139647037456414) (lf 1006739467) (lf 1006739467)) (node (lf 26941189316623) (lf 9298239979323086733370) (lf 26941189316623) (lf 26941189316623)) (node (lf 100949364581849158054887438) (lf 7674539171474529533974) (lf 100949364581849158054887438) (lf 100949364581849158054887438)) (lf 2007157)) (node (node (lf 10403094675) (lf 16912523388) (lf 10403094675) (lf 10403094675)) (node (lf 93091568025198314593337364) (lf 138003474464790) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 16577650887) (lf 990883188224344096) (lf 16577650887) (lf 16577650887)) (lf 16980353213)) (node (node (lf 15944730714125) (lf 13690830876) (lf 15944730714125) (lf 15944730714125)) (node (lf 9224227824150620029098) (lf 990896381021896716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 65427989127239) (lf 7969849227131725791292) (lf 65427989127239) (lf 65427989127239)) (lf 3211569)) (node (node (lf 3825541157) (lf 1116987273641623596) (lf 3825541157) (lf 3825541157)) (node (lf 5436416071) (lf 7969849201842958352398) (lf 5436416071) (lf 5436416071)) (lf 16980484269) (lf 3359091)))) (node (node (node (node (lf 1138823) (lf 3359103) (lf 1138823) (lf 1138823)) (node (lf 11611234467) (lf 8855364992568851546158) (lf 11611234467) (lf 11611234467)) (node (lf 5302231115) (lf 990876590349172756) (lf 5302231115) (lf 5302231115)) (lf 17114718415)) (node (node (lf 918813498284261508) (lf 12080701492) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 8781442908838841073806) (lf 15435874388) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 62128917192781) (lf 7969840199041750106134) (lf 62128917192781) (lf 62128917192781)) (lf 17114800375)) (node (node (lf 10256524826167014998022) (lf 9060483156) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 12416606375) (lf 5903597691702104670220) (lf 12416606375) (lf 12416606375)) (node (lf 1558312547387064394) (lf 8560145022098342395936) (lf 1558312547387064394) (lf 1558312547387064394)) (lf 17047716088)) (node (node (lf 34636696870927) (lf 1080983764853276700) (lf 34636696870927) (lf 34636696870927)) (node (lf 103916332548268) (lf 6936651389728249266190) (lf 103916332548268) (lf 103916332548268)) (lf 16175145161) (lf 3162439))) (node (node (node (lf 1220741) (lf 229383) (lf 1220741) (lf 1220741)) (node (lf 90673421238059478307651596) (lf 119858847760436) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 12249124497688531386436) (lf 7010510426915794632724) (lf 12249124497688531386436) (lf 12249124497688531386436)) (lf 16175177937)) (node (node (lf 927837190347636870) (lf 13691297868) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 132503030849681) (lf 16643981408) (lf 132503030849681) (lf 132503030849681)) (node (lf 5839167571) (lf 8560009910810986151962) (lf 5839167571) (lf 5839167571)) (lf 16712130793)) (node (node (lf 5973155865) (lf 1135033558861054054) (lf 5973155865) (lf 5973155865)) (node (lf 1107989974287171734) (lf 990874390789013516) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 16913244378) (lf 990893084097576996) (lf 16913244378) (lf 16913244378)) (lf 3260687)) (node (node (lf 10805772432) (lf 15435874334) (lf 10805772432) (lf 10805772432)) (node (lf 13356277955) (lf 6493974567954688507918) (lf 13356277955) (lf 13356277955)) (lf 614443) (lf 3490135))) (node (node (node (lf 1646727) (lf 1089566) (lf 1646727) (lf 1646727)) (node (lf 130303739076749) (lf 119859250413626) (lf 130303739076749) (lf 130303739076749)) (node (lf 121509793800333) (lf 990896381558767636) (lf 121509793800333) (lf 121509793800333)) (lf 679987)) (node (node (lf 10805715085) (lf 1089632) (lf 10805715085) (lf 10805715085)) (node (lf 1532083) (lf 9298276032309361573990) (lf 1532083) (lf 1532083)) (node (lf 1761367) (lf 990896381961420826) (lf 1761367) (lf 1761367)) (lf 2056411)) (node (node (lf 85231410240267290920763402) (lf 131948911771676) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 94905178124558541550665754) (lf 7674584201973245181964) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 193520556703776) (lf 7969840213335401267248) (lf 193520556703776) (lf 193520556703776)) (lf 3178785)) (node (node (lf 56628003282983) (lf 102266124582956) (lf 56628003282983) (lf 56628003282983)) (node (lf 118210990497987) (lf 6789194530728616263694) (lf 118210990497987) (lf 118210990497987)) (lf 7584194605) (lf 3457383))) (node (node (node (lf 11476770955) (lf 11543085063) (lf 11476770955) (lf 11476770955)) (node (lf 91277957943850287122169870) (lf 117661435084876) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912858300559) (lf 6493974572352735019030) (lf 114912858300559) (lf 114912858300559)) (lf 8389566549)) (node (node (lf 12013723795) (lf 17046757502) (lf 12013723795) (lf 12013723795)) (node (lf 103915996995749) (lf 1130506871300915232) (lf 103915996995749) (lf 103915996995749)) (node (lf 1777753) (lf 7674638256163890004000) (lf 1777753) (lf 1777753)) (lf 1720444884832141422)) (node (node (lf 33537319477269) (lf 14630469660) (lf 33537319477269) (lf 33537319477269)) (node (lf 9224227823600260169882) (lf 990910674673270796) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 131407277777063) (lf 7969930291925018607676) (lf 131407277777063) (lf 131407277777063)) (lf 3424565)) (node (node (lf 7046897705) (lf 102266258800686) (lf 7046897705) (lf 7046897705)) (node (lf 5973286981) (lf 990906276760911886) (lf 5973286981) (lf 5973286981)) (lf 8523751535) (lf 3539315))))) (node (node (node (node (node (lf 548869) (lf 3449251) (lf 548869) (lf 548869)) (node (lf 11879653541) (lf 117659421818926) (lf 11879653541) (lf 11879653541)) (node (lf 13490512069) (lf 6789077440436839301140) (lf 13490512069) (lf 13490512069)) (lf 7449927727)) (node (node (lf 11476885643) (lf 11677319173) (lf 11476885643) (lf 11476885643)) (node (lf 97318524477583) (lf 139651667968076) (lf 97318524477583) (lf 97318524477583)) (node (lf 13893198023) (lf 7674566193072293806102) (lf 13893198023) (lf 13893198023)) (lf 16712114357)) (node (node (lf 1220629) (lf 1035940073407561804) (lf 1220629) (lf 1220629)) (node (lf 101716973625493) (lf 138003474677808) (lf 101716973625493) (lf 101716973625493)) (node (lf 66526963769429) (lf 7969822190140798730272) (lf 66526963769429) (lf 66526963769429)) (lf 2089207)) (node (node (lf 10478020867438799962124) (lf 16912449564) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 33539064438813) (lf 6124985643284297842702) (lf 33539064438813) (lf 33539064438813)) (node (lf 1108016365720617126) (lf 990910678028714046) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3227961))) (node (node (node (lf 1335435) (lf 3506559) (lf 1335435) (lf 1335435)) (node (lf 11745452171) (lf 9298122879135705120814) (lf 11745452171) (lf 11745452171)) (node (lf 13758980291) (lf 6936696429023057936404) (lf 13758980291) (lf 13758980291)) (lf 62129856716849)) (node (node (lf 81604190059559036492267526) (lf 98965106982964) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 62125695688749) (lf 14362083414) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595529) (lf 990906277297782806) (lf 132505178595529) (lf 132505178595529)) (lf 17114783959)) (node (node (lf 963853893275631750) (lf 1035945570965700694) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 16577405079) (lf 5903624713299868942348) (lf 16577405079) (lf 16577405079)) (node (lf 14832853203) (lf 7969930276531855818784) (lf 14832853203) (lf 14832853203)) (lf 3514795)) (node (node (lf 1318945) (lf 11677319198) (lf 1318945) (lf 1318945)) (node (lf 1564735) (lf 5903651735997144842254) (lf 1564735) (lf 1564735)) (lf 909421) (lf 3457357))) (node (node (node (lf 188423) (lf 9060384796) (lf 188423) (lf 188423)) (node (lf 103915460059301) (lf 963869282075836468) (lf 103915460059301) (lf 103915460059301)) (node (lf 12249124497688531337228) (lf 7969786154746709934100) (lf 12249124497688531337228) (lf 12249124497688531337228)) (lf 16174948529)) (node (node (lf 5435957263) (lf 13825531982) (lf 5435957263) (lf 5435957263)) (node (lf 8855234388183685070992) (lf 138553901154406) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14430134419) (lf 6936768489915630878746) (lf 14430134419) (lf 14430134419)) (lf 16712114361)) (node (node (lf 10805780629) (lf 1144050653854679160) (lf 10805780629) (lf 10805780629)) (node (lf 11511308765289616048152) (lf 7969687071156861091852) (lf 11511308765289616048152) (lf 11511308765289616048152)) (node (lf 17114554583) (lf 6789194543922755797030) (lf 17114554583) (lf 17114554583)) (lf 3277079)) (node (node (lf 12013838499) (lf 1080977167783411742) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 7674566188674247294990) (lf 14161633475) (lf 14161633475)) (lf 1941675) (lf 3473755))) (node (node (node (lf 1253521) (lf 9060384798) (lf 1253521) (lf 1253521)) (node (lf 8707709976289488486540) (lf 138550948364346) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8707800064226900869260) (lf 5903651740395191353366) (lf 8707800064226900869260) (lf 8707800064226900869260)) (lf 2056439)) (node (node (lf 14027202705) (lf 15436144742) (lf 14027202705) (lf 14027202705)) (node (lf 1482805) (lf 1130491476929937422) (lf 1482805) (lf 1482805)) (node (lf 119311441748119) (lf 990910675612794906) (lf 119311441748119) (lf 119311441748119)) (lf 1711436586065756220)) (node (node (lf 119859250946194) (lf 94563637493788) (lf 119859250946194) (lf 119859250946194)) (node (lf 105016045559979) (lf 6936804511016068513804) (lf 105016045559979) (lf 105016045559979)) (node (lf 15637979301) (lf 990910677089189936) (lf 15637979301) (lf 15637979301)) (lf 3227943)) (node (node (lf 8486285992611741450374) (lf 119858310889516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7896134315035445444742) (lf 6936804512115580141582) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 16980517101) (lf 3457387)))) (node (node (node (node (lf 548875) (lf 3375485) (lf 548875) (lf 548875)) (node (lf 15637815465) (lf 131953073193006) (lf 15637815465) (lf 15637815465)) (node (lf 14027399365) (lf 5903651739295679725588) (lf 14027399365) (lf 14027399365)) (lf 16175194343)) (node (node (lf 42334217805837) (lf 95666437783598) (lf 42334217805837) (lf 42334217805837)) (node (lf 105015105904807) (lf 131955220676686) (lf 105015105904807) (lf 105015105904807)) (node (lf 8781587041621250719886) (lf 6789194535126662774806) (lf 8781587041621250719886) (lf 8781587041621250719886)) (lf 2023543)) (node (node (lf 99516071190675) (lf 113258758045774) (lf 99516071190675) (lf 99516071190675)) (node (lf 6936804533563976614036) (lf 936853182742134846) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 136903762043033) (lf 7674692299359418548256) (lf 136903762043033) (lf 136903762043033)) (lf 2089151)) (node (node (lf 18144022454287) (lf 113256140750876) (lf 18144022454287) (lf 18144022454287)) (node (lf 68723570810925) (lf 7305577264003856629774) (lf 68723570810925) (lf 68723570810925)) (node (lf 66528037642281) (lf 7969930297422576746566) (lf 66528037642281) (lf 66528037642281)) (lf 3391803))) (node (node (node (lf 1597603) (lf 9059942428) (lf 1597603) (lf 1597603)) (node (lf 1417261) (lf 102266661453876) (lf 1417261) (lf 1417261)) (node (lf 14698537163) (lf 990879888884105236) (lf 14698537163) (lf 14698537163)) (lf 13577312605488510795824)) (node (node (lf 113809185431691) (lf 12482723845) (lf 113809185431691) (lf 113809185431691)) (node (lf 11216124826914795126824) (lf 14630518874) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1080978823360118984) (lf 6936696432321592819738) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 2023639)) (node (node (lf 3825410071) (lf 1035947770123173978) (lf 3825410071) (lf 3825410071)) (node (lf 12819161239) (lf 6936642381429482881036) (lf 12819161239) (lf 12819161239)) (node (lf 121510733373595) (lf 6936723459416915230756) (lf 121510733373595) (lf 121510733373595)) (lf 3260681)) (node (node (lf 53328528793625) (lf 1144016568389681182) (lf 53328528793625) (lf 53328528793625)) (node (lf 69823216607263) (lf 6936669404126758780942) (lf 69823216607263) (lf 69823216607263)) (lf 892971) (lf 3244369))) (node (node (node (lf 1237127) (lf 136348502523932) (lf 1237127) (lf 1237127)) (node (lf 97318390243469) (lf 1144013269855109172) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849485) (lf 7969822183543728963604) (lf 121509793849485) (lf 121509793849485)) (lf 958547)) (node (node (lf 3288604689) (lf 1106004) (lf 3288604689) (lf 3288604689)) (node (lf 1466419) (lf 139654889193596) (lf 1466419) (lf 1466419)) (node (lf 48933972254741) (lf 990893083426488346) (lf 48933972254741) (lf 48933972254741)) (lf 9187586568371679461560)) (node (node (lf 14563942553) (lf 112155286552604) (lf 14563942553) (lf 14563942553)) (node (lf 16711622825) (lf 6789122472035066576908) (lf 16711622825) (lf 16711622825)) (node (lf 14631485646) (lf 7969840207837843128358) (lf 14631485646) (lf 14631485646)) (lf 3375389)) (node (node (lf 88253503491431971867082756) (lf 131948912214046) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 13758931139) (lf 6493992582353198022670) (lf 13758931139) (lf 13758931139)) (lf 2056395) (lf 3375457))) (node (node (node (lf 1646745) (lf 136348502523934) (lf 1646745) (lf 1646745)) (node (lf 26941189349415) (lf 1144016568389894202) (lf 26941189349415) (lf 26941189349415)) (node (lf 1695823) (lf 6936669408524805292054) (lf 1695823) (lf 1695823)) (lf 2056371)) (node (node (lf 1812111379) (lf 16643981317) (lf 1812111379) (lf 1812111379)) (node (lf 33538930286613) (lf 972858890016981012) (lf 33538930286613) (lf 33538930286613)) (node (lf 135804250415303) (lf 6936714450018637217824) (lf 135804250415303) (lf 135804250415303)) (lf 16980549821)) (node (node (lf 18143888236565) (lf 12482723868) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916399583387) (lf 7969840193544191967244) (lf 103916399583387) (lf 103916399583387)) (node (lf 134155989450916) (lf 7674701319752812838968) (lf 134155989450916) (lf 134155989450916)) (lf 3457325)) (node (node (lf 3825541159) (lf 138550008840236) (lf 3825541159) (lf 3825541159)) (node (lf 8486466157489704943750) (lf 7969840194643703595022) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 1941709) (lf 3441009)))) (node (node (node (node (lf 1204357) (lf 3473789) (lf 1204357) (lf 1204357)) (node (lf 3959791659) (lf 7600977388355065577518) (lf 3959791659) (lf 3959791659)) (node (lf 15638077641) (lf 7010456383720266088468) (lf 15638077641) (lf 15638077641)) (lf 17114718439)) (node (node (lf 112711552835723) (lf 12080021509) (lf 112711552835723) (lf 112711552835723)) (node (lf 131403384938639) (lf 14362001492) (lf 131403384938639) (lf 131403384938639)) (node (lf 53331750412361) (lf 7969822184643240591382) (lf 53331750412361) (lf 53331750412361)) (lf 8523800679)) (node (node (lf 98966046916740) (lf 1135020364855738446) (lf 98966046916740) (lf 98966046916740)) (node (lf 9002857884217955877012) (lf 120960775381080) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1117012018962432152) (lf 7674701306558673305632) (lf 1117012018962432152) (lf 1117012018962432152)) (lf 17114800369)) (node (node (lf 34636831121423) (lf 131948912214044) (lf 34636831121423) (lf 34636831121423)) (node (lf 139100906021045) (lf 6124994650483552600078) (lf 139100906021045) (lf 139100906021045)) (node (lf 16712016103) (lf 990910679236673616) (lf 16712016103) (lf 16712016103)) (lf 3350935))) (node (node (node (lf 303109) (lf 102263641554972) (lf 303109) (lf 303109)) (node (lf 33538393350157) (lf 112162266251316) (lf 33538393350157) (lf 33538393350157)) (node (lf 8043708269824413548682) (lf 6936714443421567451156) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 16175194289)) (node (node (lf 927820697673220230) (lf 102263507550266) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97318524526737) (lf 139652607492186) (lf 97318524526737) (lf 97318524526737)) (node (lf 1080978823360086160) (lf 7674566195271317061658) (lf 1080978823360086160) (lf 1080978823360086160)) (lf 13872496543863466164312)) (node (node (lf 5972893717) (lf 138547525812320) (lf 5972893717) (lf 5972893717)) (node (lf 1107989974287270054) (lf 990873291277369356) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 9224362949183415074970) (lf 7010555471708161441828) (lf 9224362949183415074970) (lf 9224362949183415074970)) (lf 3162383)) (node (node (lf 10805772432) (lf 14362001438) (lf 10805772432) (lf 10805772432)) (node (lf 17114325167) (lf 7969687072256372719630) (lf 17114325167) (lf 17114325167)) (lf 909355) (lf 3490133))) (node (node (node (lf 1187975) (lf 98965106622494) (lf 1187975) (lf 1187975)) (node (lf 130304007577741) (lf 113262180548666) (lf 130304007577741) (lf 130304007577741)) (node (lf 130306960662733) (lf 7969840197942238478356) (lf 130306960662733) (lf 130306960662733)) (lf 974899)) (node (node (lf 10805715087) (lf 14630469637) (lf 10805715087) (lf 10805715087)) (node (lf 12550840499) (lf 9298276023513268551766) (lf 12550840499) (lf 12550840499)) (node (lf 102762974708232082422267924) (lf 990895282449776666) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 1007675)) (node (node (lf 50029859676187) (lf 119852807471132) (lf 50029859676187) (lf 50029859676187)) (node (lf 1116994424494424216) (lf 7969714092754625363980) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 53332287299617) (lf 990893084902883376) (lf 53332287299617) (lf 53332287299617)) (lf 3359007)) (node (node (lf 12148121765) (lf 1144046255204073502) (lf 12148121765) (lf 12148121765)) (node (lf 56630687948871) (lf 7305658328797149446158) (lf 56630687948871) (lf 56630687948871)) (lf 1941613) (lf 3490145))) (node (node (node (lf 1812062219) (lf 810742499986800684) (lf 1812062219) (lf 1812062219)) (node (lf 34637904994319) (lf 9372080998813587701818) (lf 34637904994319) (lf 34637904994319)) (node (lf 12322920481182758551566) (lf 7969687076654419230742) (lf 12322920481182758551566) (lf 12322920481182758551566)) (lf 8389599349)) (node (node (lf 12013707411) (lf 16912539772) (lf 12013707411) (lf 12013707411)) (node (lf 93091568025196665124454420) (lf 1130491477735243802) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430036119) (lf 6789194540624220913696) (lf 14430036119) (lf 14430036119)) (lf 139104664395965)) (node (node (lf 33537051025429) (lf 13825064988) (lf 33537051025429) (lf 33537051025429)) (node (lf 9224227824150620029082) (lf 990899679556829196) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 57731273252903) (lf 990896384243122236) (lf 57731273252903) (lf 57731273252903)) (lf 3244337)) (node (node (lf 7046766629) (lf 9150548925446248644652) (lf 7046766629) (lf 7046766629)) (node (lf 5973286983) (lf 990896381156114446) (lf 5973286983) (lf 5973286983)) (lf 15906480301) (lf 3391859)))) (node (node (node (node (lf 1204359) (lf 3383707) (lf 1204359) (lf 1204359)) (node (lf 12550774955) (lf 9298086850338686091310) (lf 12550774955) (lf 12550774955)) (node (lf 6107537483) (lf 8559982885914686996500) (lf 6107537483) (lf 6107537483)) (lf 17114718383)) (node (node (lf 918828891447050372) (lf 918833289090400308) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 8781505959783715651726) (lf 16107044948) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 62128917192721) (lf 990895282181341206) (lf 62128917192721) (lf 62128917192721)) (lf 16712130791)) (node (node (lf 84023517438318590189256710) (lf 126452897726548) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12416606359) (lf 6493893502061884063756) (lf 12416606359) (lf 12416606359)) (node (lf 1558312547387064346) (lf 7674728328156437577760) (lf 1558312547387064346) (lf 1558312547387064346)) (lf 17047716080)) (node (node (lf 34636696838159) (lf 131948912312348) (lf 34636696838159) (lf 34636696838159)) (node (lf 1135011022429913260) (lf 7010438366023221690382) (lf 1135011022429913260) (lf 1135011022429913260)) (lf 16712016073) (lf 3227975))) (node (node (node (lf 1351813) (lf 1105948) (lf 1351813) (lf 1351813)) (node (lf 90673421238057828838834188) (lf 12080382004) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 12248998395249496195084) (lf 6789194534027151147028) (lf 12248998395249496195084) (lf 12248998395249496195084)) (lf 16175177905)) (node (node (lf 1187857) (lf 13691314252) (lf 1187857) (lf 1187857)) (node (lf 132503030833321) (lf 16912449632) (lf 132503030833321) (lf 132503030833321)) (node (lf 6107603027) (lf 6789140494130157486106) (lf 6107603027) (lf 6107603027)) (lf 16712130777)) (node (node (lf 10268893333) (lf 1135033558995271782) (lf 10268893333) (lf 10268893333)) (node (lf 1107989973884518550) (lf 5903651734897633214476) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 138553297944780) (lf 7010609514903689986084) (lf 138553297944780) (lf 138553297944780)) (lf 3293461)) (node (node (lf 10805772432) (lf 16107044894) (lf 10805772432) (lf 10805772432)) (node (lf 13624713411) (lf 6789122473134578204686) (lf 13624713411) (lf 13624713411)) (lf 109412288176133264657432618) (lf 3277145))) (node (node (node (lf 1187973) (lf 245767) (lf 1187973) (lf 1187973)) (node (lf 130304812884109) (lf 12483035194) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886822541) (lf 990900779605344276) (lf 130305886822541) (lf 130305886822541)) (lf 111830139851395718072385586)) (node (node (lf 11879456909) (lf 786439) (lf 11879456909) (lf 11879456909)) (node (lf 1466531) (lf 1130506869958737932) (lf 1466531) (lf 1466531)) (node (lf 48934106488855) (lf 990899680496353306) (lf 48934106488855) (lf 48934106488855)) (lf 2056379)) (node (node (lf 120409073868947) (lf 136347495153692) (lf 120409073868947) (lf 120409073868947)) (node (lf 94905178124558541550600218) (lf 990882087370522636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1585320401054597152) (lf 990895283926171696) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3277089)) (node (node (lf 10846892702916925472774) (lf 8043618180232095678508) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 127008023060679) (lf 6936768483318561112078) (lf 127008023060679) (lf 127008023060679)) (lf 8389501005) (lf 3228009))) (node (node (node (lf 13624254603) (lf 11543830572) (lf 13624254603) (lf 13624254603)) (node (lf 97318524510375) (lf 119860458373196) (lf 97318524510375) (lf 97318524510375)) (node (lf 14027448519) (lf 6789122477532624715798) (lf 14027448519) (lf 14027448519)) (lf 8389566517)) (node (node (lf 14161207443) (lf 112159246417996) (lf 14161207443) (lf 14161207443)) (node (lf 103915996995733) (lf 138003474546720) (lf 103915996995733) (lf 103915996995733)) (node (lf 53332287348821) (lf 7969786161343779700768) (lf 53332287348821) (lf 53332287348821)) (lf 14093884496544902529086)) (node (node (lf 33537319477261) (lf 786460) (lf 33537319477261) (lf 33537319477261)) (node (lf 1548349) (lf 1044956069225103372) (lf 1548349) (lf 1548349)) (node (lf 135805324288199) (lf 990906279847919676) (lf 135805324288199) (lf 135805324288199)) (lf 3506485)) (node (node (lf 11342766245) (lf 9371783754641110941742) (lf 11342766245) (lf 11342766245)) (node (lf 7047028805) (lf 990910674807488526) (lf 7047028805) (lf 7047028805)) (lf 7584211023) (lf 3252619))))) (node (node (node (node (node (lf 286727) (lf 3506553) (lf 286727) (lf 286727)) (node (lf 12416524453) (lf 119858445107246) (lf 12416524453) (lf 12416524453)) (node (lf 14027399367) (lf 7010438369321756573716) (lf 14027399367) (lf 14027399367)) (lf 8523735119)) (node (node (lf 13624369291) (lf 11678031918) (lf 13624369291) (lf 13624369291)) (node (lf 105015240155279) (lf 13825114190) (lf 105015240155279) (lf 105015240155279)) (node (lf 13893197967) (lf 7969714098252183502870) (lf 13893197967) (lf 13893197967)) (lf 2072821)) (node (node (lf 46732801122323) (lf 1035940073541779532) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702591025317) (lf 936849884207251512) (lf 134702591025317) (lf 134702591025317)) (node (lf 53332287332377) (lf 990893083829141536) (lf 53332287332377) (lf 53332287332377)) (lf 17114783935)) (node (node (lf 10478020865789331144716) (lf 17046683676) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 68723570860077) (lf 6493920524759159963662) (lf 68723570860077) (lf 68723570860077)) (node (lf 1908841) (lf 7969930296323065118788) (lf 1908841) (lf 1908841)) (lf 3277113))) (node (node (node (lf 1597579) (lf 3539327) (lf 1597579) (lf 1597579)) (node (lf 12550758563) (lf 9298140893534214635566) (lf 12550758563) (lf 12550758563)) (node (lf 14698520779) (lf 7010483405318030360596) (lf 14698520779) (lf 14698520779)) (lf 62129454063665)) (node (node (lf 81605370651179753903570950) (lf 1035926879402246196) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (node (lf 62125695688745) (lf 131955757547606) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178595473) (lf 6125039693076896153626) (lf 132505178595473) (lf 132505178595473)) (lf 2089207)) (node (node (lf 1253401) (lf 1135024762768031830) (lf 1253401) (lf 1253401)) (node (lf 12819259559) (lf 6051198665889813790732) (lf 12819259559) (lf 12819259559)) (node (lf 14832853195) (lf 990906277968871456) (lf 14832853195) (lf 14832853195)) (lf 3383707)) (node (node (lf 18144022470681) (lf 12080021534) (lf 18144022470681) (lf 18144022470681)) (node (lf 34638576082975) (lf 6125012664882062114830) (lf 34638576082975) (lf 34638576082975)) (lf 893027) (lf 3359055))) (node (node (node (lf 319495) (lf 9060483100) (lf 319495) (lf 319495)) (node (lf 95119232770189) (lf 98962489638964) (lf 95119232770189) (lf 95119232770189)) (node (lf 121510062301387) (lf 990888684977258516) (lf 121510062301387) (lf 121510062301387)) (lf 8892402629997261095088)) (node (node (lf 2214731789) (lf 688133) (lf 2214731789) (lf 2214731789)) (node (lf 1080961229026328720) (lf 136355548954736) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14698569923) (lf 7010555466210603302938) (lf 14698569923) (lf 14698569923)) (lf 16712016089)) (node (node (lf 12416393365) (lf 95660598870044) (lf 12416393365) (lf 12416393365)) (node (lf 12416622761) (lf 990876589812301836) (lf 12416622761) (lf 12416622761)) (node (lf 17114554575) (lf 990888686185218086) (lf 17114554575) (lf 17114554575)) (lf 3293463)) (node (node (lf 11476983971) (lf 117653516222494) (lf 11476983971) (lf 11476983971)) (node (lf 945866985711370435) (lf 7969714093854136991758) (lf 945866985711370435) (lf 945866985711370435)) (lf 2056431) (lf 3490139))) (node (node (node (lf 1384593) (lf 9060483102) (lf 1384593) (lf 1384593)) (node (lf 8707709974640019669132) (lf 139650460008506) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8707854109071898132620) (lf 6125012669280108625942) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 2023635)) (node (node (lf 7674638256168252850316) (lf 16107044869) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 31339638579221) (lf 936826794463068174) (lf 31339638579221) (lf 31339638579221)) (node (lf 14564384967) (lf 1044956070164627482) (lf 14564384967) (lf 14564384967)) (lf 1711436586065690684)) (node (node (lf 119859250946186) (lf 11677319196) (lf 119859250946186) (lf 119859250946186)) (node (lf 105016045559963) (lf 990893082486964236) (lf 105016045559963) (lf 105016045559963)) (node (lf 134156258181316) (lf 7010609525898806263864) (lf 134156258181316) (lf 134156258181316)) (lf 3260711)) (node (node (lf 1384489) (lf 11543511084) (lf 1384489) (lf 1384489)) (node (lf 8486430125394151096454) (lf 7305739393590442262542) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16175177933) (lf 3285391)))) (node (node (node (node (lf 286739) (lf 3391869) (lf 286739) (lf 286739)) (node (lf 15637881001) (lf 136351119769646) (lf 15637881001) (lf 15637881001)) (node (lf 14564270277) (lf 6493947549655459119124) (lf 14564270277) (lf 14564270277)) (lf 17114734831)) (node (node (lf 80999653353768227677749252) (lf 95666572099630) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 96218744414351) (lf 136353267253326) (lf 96218744414351) (lf 96218744414351)) (node (lf 1712209) (lf 7010555464011580047382) (lf 1712209) (lf 1712209)) (lf 8523817079)) (node (node (lf 810731505810817156) (lf 113258758144078) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759972) (lf 138003474858054) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 136354006221000) (lf 7969840204539308245024) (lf 136354006221000) (lf 136354006221000)) (lf 17114783935)) (node (node (lf 34636831121435) (lf 1080977167783411740) (lf 34636831121435) (lf 34636831121435)) (node (lf 68723570810909) (lf 990873291411587086) (lf 68723570810909) (lf 68723570810909)) (node (lf 108807751488355205487591464) (lf 8560226107782356140102) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3440955))) (node (node (node (lf 7158066364012550996100) (lf 95666571690012) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26941055131661) (lf 837768493180338228) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197963) (lf 8560009907512451268628) (lf 13893197963) (lf 13893197963)) (lf 16175194345)) (node (node (lf 113811198713999) (lf 12483338298) (lf 113811198713999) (lf 113811198713999)) (node (lf 11216124826914795094032) (lf 126458467762266) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 941365585509941392) (lf 7010483408616565243930) (lf 941365585509941392) (lf 941365585509941392)) (lf 2039929)) (node (node (lf 5972893719) (lf 1135026961791287386) (lf 5972893719) (lf 5972893719)) (node (lf 16577454247) (lf 7010429357724455305228) (lf 16577454247) (lf 16577454247)) (node (lf 14698569931) (lf 7969741127546529169444) (lf 14698569931) (lf 14698569931)) (lf 3293449)) (node (node (lf 53328528793617) (lf 13690830878) (lf 53328528793617) (lf 53328528793617)) (node (lf 12819325103) (lf 7010456380421731205134) (lf 12819325103) (lf 12819325103)) (lf 909411) (lf 3375445))) (node (node (node (lf 1368199) (lf 138547525812252) (lf 1368199) (lf 1368199)) (node (lf 130304007577765) (lf 9298239976024551850036) (lf 130304007577765) (lf 130304007577765)) (node (lf 121510062301381) (lf 990893083023835156) (lf 121510062301381) (lf 121510062301381)) (lf 958515)) (node (node (lf 5436088337) (lf 14362001413) (lf 5436088337) (lf 5436088337)) (node (lf 3959857203) (lf 9298276019115222040654) (lf 3959857203) (lf 3959857203)) (node (lf 12544308436063486623812) (lf 7010609509406131847194) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 1024123)) (node (node (lf 14564139161) (lf 113254932398108) (lf 14564139161) (lf 14564139161)) (node (lf 16711622809) (lf 6936696424625011425292) (lf 16711622809) (lf 16711622809)) (node (lf 17047437526) (lf 990896382766727206) (lf 17047437526) (lf 17047437526)) (lf 3440925)) (node (node (lf 99517413499043) (lf 136347495596062) (lf 99517413499043) (lf 99517413499043)) (node (lf 13758963909) (lf 7305649321597894688782) (lf 13758963909) (lf 13758963909)) (lf 2056363) (lf 3408225))) (node (node (node (lf 1646761) (lf 138547525812254) (lf 1646761) (lf 1646761)) (node (lf 26941189349391) (lf 1135009369001033786) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535523106831) (lf 7010456384819777716246) (lf 44535523106831) (lf 44535523106831)) (lf 1728691)) (node (node (lf 1812127763) (lf 16644087928) (lf 1812127763) (lf 1812127763)) (node (lf 31339638464533) (lf 1130488178931875862) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134471) (lf 7674584212968361459744) (lf 14430134471) (lf 14430134471)) (lf 16980484317)) (node (node (lf 18143888236557) (lf 1080966172666970140) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911276699) (lf 990895281510252556) (lf 105015911276699) (lf 105015911276699)) (node (lf 134156257886372) (lf 8560145035292481929272) (lf 134156257886372) (lf 134156257886372)) (lf 3408175)) (node (node (lf 7046766631) (lf 139649520484396) (lf 7046766631) (lf 7046766631)) (node (lf 1646665) (lf 990895281644470286) (lf 1646665) (lf 1646665)) (lf 1941677) (lf 3457393)))) (node (node (node (node (lf 1335429) (lf 3506557) (lf 1335429) (lf 1335429)) (node (lf 3959808043) (lf 918829987938271278) (lf 3959808043) (lf 3959808043)) (node (lf 15638143177) (lf 7231817312605183361044) (lf 15638143177) (lf 15638143177)) (lf 16040911055)) (node (node (lf 112711552868493) (lf 12080685108) (lf 112711552868493) (lf 112711552868493)) (node (lf 7010555477762724118670) (lf 14630469716) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 62128917192783) (lf 8560117995003019984918) (lf 62128917192783) (lf 62128917192783)) (lf 8523800663)) (node (node (lf 98966248267908) (lf 1144027564110495822) (lf 98966248267908) (lf 98966248267908)) (node (lf 9002857885867424645268) (lf 120960775577688) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 136354006106264) (lf 7969849211738563002400) (lf 136354006106264) (lf 136354006106264)) (lf 16980582641)) (node (node (lf 17044242358287) (lf 136347495596060) (lf 17044242358287) (lf 17044242358287)) (node (lf 139100906021037) (lf 6493929531958414721038) (lf 139100906021037) (lf 139100906021037)) (node (lf 136905372803303) (lf 8560262142076933308496) (lf 136905372803303) (lf 136905372803303)) (lf 3547567))) (node (node (node (lf 565253) (lf 229381) (lf 565253) (lf 565253)) (node (lf 90673421238059478307651620) (lf 12080283700) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1679437) (lf 7231862348601457147924) (lf 1679437) (lf 1679437)) (lf 16175177961)) (node (node (lf 7600842263877932630150) (lf 102263641866298) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 132503030849709) (lf 15435874400) (lf 132503030849709) (lf 132503030849709)) (node (lf 1080978823225868432) (lf 7969714100451206758426) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 13872496543863466033208)) (node (node (lf 3825475609) (lf 139647037456480) (lf 3825475609) (lf 3825475609)) (node (lf 1107989974287270038) (lf 8559955859918876213260) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 139103053766861) (lf 6936804524210208047140) (lf 139103053766861) (lf 139103053766861)) (lf 3211535)) (node (node (lf 1319064) (lf 14630469662) (lf 1319064) (lf 1319064)) (node (lf 139650796044462) (lf 990876589946519566) (lf 139650796044462) (lf 139650796044462)) (lf 811083) (lf 3408215))) (node (node (node (lf 1253511) (lf 102263641554974) (lf 1253511) (lf 1253511)) (node (lf 103915460010125) (lf 12482936890) (lf 103915460010125) (lf 103915460010125)) (node (lf 121510062301325) (lf 990895282047123476) (lf 121510062301325) (lf 121510062301325)) (lf 811091)) (node (node (lf 11879456911) (lf 14630838362) (lf 11879456911) (lf 11879456911)) (node (lf 12148170915) (lf 1144034160576036954) (lf 12148170915) (lf 12148170915)) (node (lf 12544308434414017740820) (lf 8560136011600552755226) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2072827)) (node (node (lf 50031738724379) (lf 6442696732) (lf 50031738724379) (lf 50031738724379)) (node (lf 1531963) (lf 990879888347234316) (lf 1531963) (lf 1531963)) (node (lf 193520556769360) (lf 8560118009296671146032) (lf 193520556769360) (lf 193520556769360)) (lf 3408159)) (node (node (lf 6641602578041397330052) (lf 95669054717996) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 98530627489893313900199942) (lf 7674593210272011567118) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 8389533805) (lf 3514795))) (node (node (node (lf 9597722763) (lf 11543085061) (lf 9597722763) (lf 9597722763)) (node (lf 34637770711055) (lf 113263388508236) (lf 34637770711055) (lf 34637770711055)) (node (lf 12322920480632667160590) (lf 990876590483390486) (lf 12322920480632667160590) (lf 12322920480632667160590)) (lf 8121131093)) (node (node (lf 14161191059) (lf 17046683653) (lf 14161191059) (lf 14161191059)) (node (lf 103916265447603) (lf 1130506870898262042) (lf 103916265447603) (lf 103916265447603)) (node (lf 16577650839) (lf 6936768493214165762080) (lf 16577650839) (lf 16577650839)) (lf 9335178535360133824700)) (node (node (lf 33537051025421) (lf 688156) (lf 33537051025421) (lf 33537051025421)) (node (lf 9224227824150619963546) (lf 990900779068473356) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 108203214782563847118798918) (lf 7969876248729490063420) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3309873)) (node (node (lf 3825606697) (lf 1144008871808598060) (lf 3825606697) (lf 3825606697)) (node (lf 7047028807) (lf 990900779202691086) (lf 7047028807) (lf 7047028807)) (lf 1957999) (lf 3424627)))) (node (node (node (node (lf 1335431) (lf 3408255) (lf 1335431) (lf 1335431)) (node (lf 11611234443) (lf 95663954755630) (lf 11611234443) (lf 11611234443)) (node (lf 6107553867) (lf 6051252713483388846100) (lf 6107553867) (lf 6107553867)) (lf 16040714415)) (node (node (lf 918828891648401540) (lf 927840488345157684) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 8781505959783715618958) (lf 16643981396) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 101553310987325458780586000) (lf 7969849206241004863510) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (lf 16712130775)) (node (node (lf 10256777027746147745798) (lf 136348368306260) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 12819308711) (lf 7674485122781442850828) (lf 12819308711) (lf 12819308711)) (node (lf 1558312547386998810) (lf 7969876233336327274528) (lf 1558312547386998810) (lf 1558312547386998810)) (lf 17047683312)) (node (node (lf 10551681742394114621454) (lf 1135039055815114780) (lf 10551681742394114621454) (lf 10551681742394114621454)) (node (lf 138551150198964) (lf 7305586271203111387150) (lf 138551150198964) (lf 138551150198964)) (lf 136905372803273) (lf 3260743))) (node (node (node (lf 1613957) (lf 112159246352412) (lf 1613957) (lf 1613957)) (node (lf 97318390292645) (lf 131953475846196) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827885064449117683724) (lf 6936768486617095995412) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 16175145169)) (node (node (lf 1140973581) (lf 13825064965) (lf 1140973581) (lf 1140973581)) (node (lf 132503030833297) (lf 17046683744) (lf 132503030833297) (lf 132503030833297)) (node (lf 6107619411) (lf 7969732114849716273178) (lf 6107619411) (lf 6107619411)) (lf 16712130745)) (node (node (lf 10805780631) (lf 1144040758250029158) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 6493947545257412608012) (lf 1515577) (lf 1515577)) (node (lf 138553297944780) (lf 7674692301558441803812) (lf 138553297944780) (lf 138553297944780)) (lf 3162391)) (node (node (lf 2617548835) (lf 16643981342) (lf 2617548835) (lf 2617548835)) (node (lf 14161584323) (lf 6936696425724523053070) (lf 14161584323) (lf 14161584323)) (lf 1958125) (lf 3359067))) (node (node (node (lf 1253509) (lf 1105950) (lf 1253509) (lf 1253509)) (node (lf 6936768500368374268044) (lf 126456320278586) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 130306960629901) (lf 990906277163565076) (lf 130306960629901) (lf 130306960629901)) (lf 2023669)) (node (node (lf 14026940557) (lf 1106016) (lf 14026940557) (lf 14026940557)) (node (lf 1466515) (lf 138003474382860) (lf 1466515) (lf 1466515)) (node (lf 12618104419557713788998) (lf 990900780007997466) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 2072701)) (node (node (lf 120409073868939) (lf 138546786844700) (lf 120409073868939) (lf 120409073868939)) (node (lf 94905178115550791936065562) (lf 990883186882166796) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 843875) (lf 7969849220534656024624) (lf 843875) (lf 843875)) (lf 3195173)) (node (node (lf 11745419427) (lf 113261241024556) (lf 11745419427) (lf 11745419427)) (node (lf 118211393151171) (lf 7674638246268285353998) (lf 118211393151171) (lf 118211393151171)) (lf 8389500973) (lf 3309929))) (node (node (node (lf 10403045515) (lf 918828890909671468) (lf 10403045515) (lf 10403045515)) (node (lf 105015240155307) (lf 13690994764) (lf 105015240155307) (lf 105015240155307)) (node (lf 16040730831) (lf 6936696430122569564182) (lf 16040730831) (lf 16040730831)) (lf 7852433461)) (node (node (lf 12013756563) (lf 963882479369502796) (lf 12013756563) (lf 12013756563)) (node (lf 99517816152213) (lf 936838889090973732) (lf 99517816152213) (lf 99517816152213)) (node (lf 66526426882133) (lf 990888685782564896) (lf 66526426882133) (lf 66526426882133)) (lf 1720444884832141374)) (node (node (lf 33537050976269) (lf 15435874332) (lf 33537050976269) (lf 33537050976269)) (node (lf 33539064504365) (lf 5534689832924518449166) (lf 33539064504365) (lf 33539064504365)) (node (lf 128108608413863) (lf 990910677894496316) (lf 128108608413863) (lf 128108608413863)) (lf 3522869)) (node (node (lf 11879653543) (lf 112161863598126) (lf 11879653543) (lf 11879653543)) (node (lf 5973352521) (lf 1044956069359321102) (lf 5973352521) (lf 5973352521)) (lf 7584210991) (lf 3375481))))) (node (node (node (node (node (lf 155659) (lf 3187075) (lf 155659) (lf 155659)) (node (lf 15637749925) (lf 11677728814) (lf 15637749925) (lf 15637749925)) (node (lf 14564270279) (lf 7969669061156398088212) (lf 14564270279) (lf 14564270279)) (lf 8523735087)) (node (node (lf 7453250302387237781643) (lf 11678048302) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131404458762415) (lf 119860592590926) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893165199) (lf 990879889018322966) (lf 13893165199) (lf 13893165199)) (lf 16980549813)) (node (node (lf 46732801187861) (lf 1080976069815566412) (lf 46732801187861) (lf 46732801187861)) (node (lf 134702591025301) (lf 972880880249536572) (lf 134702591025301) (lf 134702591025301)) (node (lf 103972048106303450790821912) (lf 8560118000500578123808) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 2089199)) (node (node (lf 10478020867438799912972) (lf 927853678659469340) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 68723570860061) (lf 6936642382528994508814) (lf 68723570860061) (lf 68723570860061)) (node (lf 66528037642343) (lf 8560226106682844512324) (lf 66528037642343) (lf 66528037642343)) (lf 3309881))) (node (node (node (lf 1335443) (lf 9059926021) (lf 1335443) (lf 1335443)) (node (lf 12550758539) (lf 1080959575597514798) (lf 12550758539) (lf 12550758539)) (node (lf 13758980235) (lf 7674566191972782178324) (lf 13758980235) (lf 13758980235)) (lf 13577312605488510992464)) (node (node (lf 81605370723237347941498886) (lf 1080962875676033076) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 62125695688721) (lf 136353804124246) (lf 62125695688721) (lf 62125695688721)) (node (lf 132505178579145) (lf 6493974574551758274586) (lf 132505178579145) (lf 132505178579145)) (lf 16577781975)) (node (node (lf 1677910037) (lf 1135024762902249558) (lf 1677910037) (lf 1677910037)) (node (lf 12819259543) (lf 6493920523659648335884) (lf 12819259543) (lf 12819259543)) (node (lf 14832853147) (lf 990910676015448096) (lf 14832853147) (lf 14832853147)) (lf 3178761)) (node (node (lf 18144022470673) (lf 1080962874132037662) (lf 18144022470673) (lf 18144022470673)) (node (lf 69823216705583) (lf 6493947546356924235790) (lf 69823216705583) (lf 69823216705583)) (lf 1007725) (lf 3408207))) (node (node (node (lf 581639) (lf 126452897726492) (lf 581639) (lf 581639)) (node (lf 103915460059277) (lf 1116991671688134708) (lf 103915460059277) (lf 103915460059277)) (node (lf 114912724082829) (lf 6936804515414115024916) (lf 114912724082829) (lf 114912724082829)) (lf 974965)) (node (node (lf 3288473613) (lf 1089620) (lf 3288473613) (lf 3288473613)) (node (lf 1080961229026295952) (lf 138554572243056) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 14698569875) (lf 990888685379911706) (lf 14698569875) (lf 14698569875)) (lf 16712016057)) (node (node (lf 14563877013) (lf 102258473943068) (lf 14563877013) (lf 14563877013)) (node (lf 12416622745) (lf 6051252709085342334988) (lf 12416622745) (lf 12416622745)) (node (lf 17114521807) (lf 8560081975002093977638) (lf 17114521807) (lf 17114521807)) (lf 3326231)) (node (node (lf 801734203301724323) (lf 6443139102) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 1613893) (lf 990879888481452046) (lf 1613893) (lf 1613893)) (lf 1958091) (lf 3539291))) (node (node (node (lf 1646737) (lf 126452897726494) (lf 1646737) (lf 1646737)) (node (lf 8707709976289488437388) (lf 9371873833230728282170) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 8707854107422429315212) (lf 6493947550754970746902) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 2023603)) (node (node (lf 1204243) (lf 16107217008) (lf 1204243) (lf 1204243)) (node (lf 33538661834773) (lf 138003474399246) (lf 33538661834773) (lf 33538661834773)) (node (lf 16577667287) (lf 6493992592248802672672) (lf 16577667287) (lf 16577667287)) (lf 14020088513050675347516)) (node (node (lf 981886983751221386) (lf 12080021532) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 103916399648939) (lf 7010609501709550452748) (lf 103916399648939) (lf 103916399648939)) (node (lf 134156258181284) (lf 7674692312553558081592) (lf 134156258181284) (lf 134156258181284)) (lf 3309863)) (node (node (lf 2751782949) (lf 131952938975276) (lf 2751782949) (lf 2751782949)) (node (lf 8486466154191170060422) (lf 7674674275065304383502) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 16175177901) (lf 3375473)))) (node (node (node (node (lf 548883) (lf 3416479) (lf 548883) (lf 548883)) (node (lf 1400875) (lf 138550143057966) (lf 1400875) (lf 1400875)) (node (lf 15638012101) (lf 6789095454835348815892) (lf 15638012101) (lf 15638012101)) (lf 16175194319)) (node (node (lf 81000834017446539126980612) (lf 1035923580867362862) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 105015105904783) (lf 138552290541646) (lf 105015105904783) (lf 105015105904783)) (node (lf 53331750412365) (lf 990888685111476246) (lf 53331750412365) (lf 53331750412365)) (lf 8121147495)) (node (node (lf 83572884127876) (lf 1035941172919189582) (lf 83572884127876) (lf 83572884127876)) (node (lf 9002857885867424759956) (lf 120960238510160) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311374549144) (lf 990895282852429856) (lf 119311374549144) (lf 119311374549144)) (lf 17114833145)) (node (node (lf 18144022421519) (lf 1144027563506122780) (lf 18144022421519) (lf 18144022421519)) (node (lf 68723570745373) (lf 5682272792713718054926) (lf 68723570745373) (lf 68723570745373)) (node (lf 13282196226605859799080) (lf 990910678565584966) (lf 13282196226605859799080) (lf 13282196226605859799080)) (lf 3506491))) (node (node (node (lf 106501) (lf 98964972404764) (lf 106501) (lf 106501)) (node (lf 33538393350181) (lf 8855274923874838855732) (lf 33538393350181) (lf 33538393350181)) (node (lf 14698504387) (lf 6493992585651732906004) (lf 14698504387) (lf 14698504387)) (lf 132507192074449)) (node (node (lf 113811198697611) (lf 12483354682) (lf 113811198697611) (lf 113811198697611)) (node (lf 11216124826914660876304) (lf 131956025983066) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 8855378520966094717072) (lf 7231844337501482516506) (lf 8855378520966094717072) (lf 8855378520966094717072)) (lf 66528440164409)) (node (node (lf 2214797333) (lf 126452897726560) (lf 2214797333) (lf 2214797333)) (node (lf 16577454231) (lf 7231790286609372577804) (lf 16577454231) (lf 16577454231)) (node (lf 14698569883) (lf 6789194542823244169252) (lf 14698569883) (lf 14698569883)) (lf 3326217)) (node (node (lf 10625473221738958618640) (lf 13825064990) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 17114325179) (lf 7305604285601620901902) (lf 17114325179) (lf 17114325179)) (lf 1007727) (lf 3391829))) (node (node (node (lf 1630343) (lf 94567060045854) (lf 1630343) (lf 1630343)) (node (lf 103915728511117) (lf 9372080995515052818484) (lf 103915728511117) (lf 103915728511117)) (node (lf 130306155323589) (lf 7010609506107596963860) (lf 130306155323589) (lf 130306155323589)) (lf 974947)) (node (node (lf 5436219409) (lf 14362386518) (lf 5436219409) (lf 5436219409)) (node (lf 3959840787) (lf 1117010363385823316) (lf 3959840787) (lf 3959840787)) (node (lf 12544182333624451366932) (lf 7674692296060883664922) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1040507)) (node (node (lf 1269787) (lf 5637390364) (lf 1269787) (lf 1269787)) (node (lf 136901614280873) (lf 7010483400919983849484) (lf 136901614280873) (lf 136901614280873)) (node (lf 17047437518) (lf 6936804530807277813808) (lf 17047437518) (lf 17047437518)) (lf 3490077)) (node (node (lf 11611185315) (lf 1117010363385823262) (lf 11611185315) (lf 11611185315)) (node (lf 918844288368394372) (lf 6789149494732342476814) (lf 918844288368394372) (lf 918844288368394372)) (lf 1663147) (lf 3440993))) (node (node (node (lf 7379454317793767374980) (lf 139646903238686) (lf 7379454317793767374980) (lf 7379454317793767374980)) (node (lf 34637904994343) (lf 1144016568389992506) (lf 34637904994343) (lf 34637904994343)) (node (lf 12322920481182758551622) (lf 7305604289999667413014) (lf 12322920481182758551622) (lf 12322920481182758551622)) (lf 1126035163149123762)) (node (node (lf 10134659219) (lf 16912449541) (lf 10134659219) (lf 10134659219)) (node (lf 33538661720085) (lf 1130491477466808342) (lf 33538661720085) (lf 33538661720085)) (node (lf 14430134423) (lf 990882088712699936) (lf 14430134423) (lf 14430134423)) (lf 16980484285)) (node (node (lf 33537319477275) (lf 1144016568389681180) (lf 33537319477275) (lf 33537319477275)) (node (lf 105015911211163) (lf 8560136003903971360780) (lf 105015911211163) (lf 105015911211163)) (node (lf 1892455) (lf 7674701321951836094524) (lf 1892455) (lf 1892455)) (lf 3457327)) (node (node (lf 3288670245) (lf 963864884029325356) (lf 3288670245) (lf 3288670245)) (node (lf 4899528773) (lf 8560136005003482988558) (lf 4899528773) (lf 4899528773)) (lf 16980484301) (lf 3482023)))) (node (node (node (node (lf 1597573) (lf 3539325) (lf 1597573) (lf 1597573)) (node (lf 11745468587) (lf 927837187193028654) (lf 11745468587) (lf 11745468587)) (node (lf 1663051) (lf 7674539170375017906196) (lf 1663051) (lf 1663051)) (lf 16040911023)) (node (node (lf 774698310208405636) (lf 12080021511) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 8781505959783715651750) (lf 786516) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 53331750412305) (lf 7010609507207108591638) (lf 53331750412305) (lf 53331750412305)) (lf 7986798679)) (node (node (lf 1237015) (lf 117656804573268) (lf 1237015) (lf 1237015)) (node (lf 12819308723) (lf 138003475005528) (lf 12819308723) (lf 12819308723)) (node (lf 1794139) (lf 990896382364074016) (lf 1794139) (lf 1794139)) (lf 139654890193136)) (node (node (lf 34636696870935) (lf 1117010363385823260) (lf 34636696870935) (lf 34636696870935)) (node (lf 139100905971885) (lf 6789077437138304417806) (lf 139100905971885) (lf 139100905971885)) (node (lf 16712081641) (lf 1044956073788506192) (lf 16712081641) (lf 16712081641)) (lf 3260741))) (node (node (node (lf 1155205) (lf 1089564) (lf 1155205) (lf 1155205)) (node (lf 90673421184014633310388236) (lf 117659824472116) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 44535388872717) (lf 7674584206371291693076) (lf 44535388872717) (lf 44535388872717)) (lf 132507057856721)) (node (node (lf 927837190414786694) (lf 13690830853) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 132503030849705) (lf 16107044960) (lf 132503030849705) (lf 132503030849705)) (node (lf 1728595) (lf 990879889286758426) (lf 1728595) (lf 1728595)) (lf 13872496542763149099064)) (node (node (lf 5972959257) (lf 1080990363466727526) (lf 5972959257) (lf 5972959257)) (node (lf 1107986675349635222) (lf 5903633720499123699724) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 14832845004) (lf 7674674287159932289060) (lf 14832845004) (lf 14832845004)) (lf 3244303)) (node (node (lf 1319056) (lf 786462) (lf 1319056) (lf 1319056)) (node (lf 4765294659) (lf 6125039686479826386958) (lf 4765294659) (lf 4765294659)) (lf 811051) (lf 3424599))) (node (node (node (lf 1384583) (lf 245765) (lf 1384583) (lf 1384583)) (node (lf 130304812884133) (lf 117660227125306) (lf 130304812884133) (lf 130304812884133)) (node (lf 130306155323533) (lf 8560136008302017871892) (lf 130306155323533) (lf 130306155323533)) (lf 811059)) (node (node (lf 14026940559) (lf 786437) (lf 14026940559) (lf 14026940559)) (node (lf 12148170899) (lf 1144052852273938528) (lf 12148170899) (lf 12148170899)) (node (lf 12544308436063486509076) (lf 7969849208440028119066) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 2089211)) (node (node (lf 50031738740763) (lf 126450682544156) (lf 50031738740763) (lf 50031738740763)) (node (lf 94905178124558541550665770) (lf 8560009903114404757516) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 193520556769312) (lf 7010609521500759752752) (lf 193520556769312) (lf 193520556769312)) (lf 3490079)) (node (node (lf 1368103) (lf 98967589650476) (lf 1368103) (lf 1368103)) (node (lf 113812943986883) (lf 990883187016384526) (lf 113812943986883) (lf 113812943986883)) (lf 7584194637) (lf 3359079))) (node (node (node (lf 10403029131) (lf 11543814188) (lf 10403029131) (lf 10403029131)) (node (lf 91277957943850287122169894) (lf 13690896460) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 14027448523) (lf 6125039690877872898070) (lf 14027448523) (lf 14027448523)) (lf 8121131061)) (node (node (lf 10403111059) (lf 17046741118) (lf 10403111059) (lf 10403111059)) (node (lf 101716973740197) (lf 138003474497562) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076770979996205891734) (lf 7010555469509138186272) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 2089087)) (node (node (lf 18143888187405) (lf 14362001436) (lf 18143888187405) (lf 18143888187405)) (node (lf 9224218816401005428890) (lf 990906276626694156) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 108203214782563297027211302) (lf 990900782289698876) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3375413)) (node (node (lf 7046832169) (lf 98967723868206) (lf 7046832169) (lf 7046832169)) (node (lf 5436416069) (lf 7969930266636251168782) (lf 5436416069) (lf 5436416069)) (lf 7584211047) (lf 3506547)))) (node (node (node (node (lf 1597575) (lf 3441023) (lf 1597575) (lf 1597575)) (node (lf 11745452195) (lf 1035923578652622894) (lf 11745452195) (lf 11745452195)) (node (lf 6107521035) (lf 6493974571253223391252) (lf 6107521035) (lf 6107521035)) (lf 9372026984762097385646)) (node (node (lf 1171471) (lf 98964972666932) (lf 1171471) (lf 1171471)) (node (lf 8781505959233624260750) (lf 16912449620) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 101553901283135817486237712) (lf 990896381692985366) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (lf 2040055)) (node (node (lf 14429659287) (lf 138547525812308) (lf 14429659287) (lf 14429659287)) (node (lf 12819308695) (lf 990869992742436876) (lf 12819308695) (lf 12819308695)) (node (lf 12765696388194831515674) (lf 990899680899006496) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 16913465584)) (node (node (lf 10551816850933027127318) (lf 1144052852273938460) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 138551150198956) (lf 7674521152677973508110) (lf 138551150198956) (lf 138551150198956)) (lf 136905372803241) (lf 3342663))) (node (node (node (lf 1105927) (lf 113258757996572) (lf 1105927) (lf 1105927)) (node (lf 103915728511147) (lf 138550545711156) (lf 103915728511147) (lf 103915728511147)) (node (lf 12249124497688531386380) (lf 7010555462912068419604) (lf 12249124497688531386380) (lf 12249124497688531386380)) (lf 16175145137)) (node (node (lf 2214731791) (lf 13825515598) (lf 2214731791) (lf 2214731791)) (node (lf 797232803100295312) (lf 131956831289446) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 14698602707) (lf 990882088310046746) (lf 14698602707) (lf 14698602707)) (lf 16712114409)) (node (node (lf 12416393367) (lf 1144046255808168048) (lf 12416393367) (lf 12416393367)) (node (lf 1405154423310975000) (lf 6789095450437302304780) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 16913244364) (lf 7969840206738331500580) (lf 16913244364) (lf 16913244364)) (lf 3211543)) (node (node (lf 11208532131) (lf 16912449566) (lf 11208532131) (lf 11208532131)) (node (lf 13624729795) (lf 7010483402019495477262) (lf 13624729795) (lf 13624729795)) (lf 2056429) (lf 3391835))) (node (node (node (lf 1384581) (lf 112159246352414) (lf 1384581) (lf 1384581)) (node (lf 8707709976289488486564) (lf 131953878499386) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 8707854109071898132676) (lf 990910675210141716) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 2007251)) (node (node (lf 11879587985) (lf 15435874309) (lf 11879587985) (lf 11879587985)) (node (lf 12550824099) (lf 1130485979371716622) (lf 12550824099) (lf 12550824099)) (node (lf 12618104419557713788950) (lf 7969930273233320935450) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 1711436586065756268)) (node (node (lf 102264984453258) (lf 139646432690204) (lf 102264984453258) (lf 102264984453258)) (node (lf 94905178124557991190806554) (lf 6936768482219049484300) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15906709669) (lf 990896383437815856) (lf 15906709669) (lf 15906709669)) (lf 3227941)) (node (node (lf 127005338427555) (lf 11543412780) (lf 127005338427555) (lf 127005338427555)) (node (lf 127008023044291) (lf 7969786151448175050766) (lf 127008023044291) (lf 127008023044291)) (lf 7315497005) (lf 3359083))) (node (node (node (lf 11476787339) (lf 94567060471852) (lf 11476787339) (lf 11476787339)) (node (lf 97318524510351) (lf 131955086458956) (lf 97318524510351) (lf 97318524510351)) (node (lf 14027448463) (lf 7010483406417541988374) (lf 14027448463) (lf 14027448463)) (lf 16980582645)) (node (node (lf 14161240211) (lf 963882479503720524) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447589) (lf 138003474579492) (lf 103916265447589) (lf 103916265447589)) (node (lf 66526963769431) (lf 6936804522011184791584) (lf 66526963769431) (lf 66526963769431)) (lf 1720444884832075838)) (node (node (lf 10477894764999764770828) (lf 16107044892) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 33539064504349) (lf 5682263785514463297550) (lf 33539064504349) (lf 33539064504349)) (node (lf 1108016365787996358) (lf 1044956072446328892) (lf 1108016365787996358) (lf 1108016365787996358)) (lf 3178809)) (node (node (lf 12416524455) (lf 113261375242286) (lf 12416524455) (lf 12416524455)) (node (lf 7047094345) (lf 5682272796012252938260) (lf 7047094345) (lf 7047094345)) (lf 8523735143) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p27461 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x216276bc4bd0a3538c637086fb9c621bea3d4c7ef0f513b565a08b4d02e232aa5a0c16b02ee2d02373c6e70f113b4e4128e769da300dc01d82b5042e0982767c683007200ec168834906213b3630585808f7b1ef440d87cb0aa93b2e16c83329d7f1a042cb856495df1b5c36d828507691ca63fd872900a12bb675f805095c3268c1d389a885030a040f14adf95da2b84279818915bd2bb60c7818b09e62bb2571caf315c613cc0ca8aee8e7b201c39e47f3901e1fcc32d4ec99d9227641c089d69d930e141c58a2a9d8f04d47154ec581d2046a761c7830ee52026025804d06751fd640187f50cb51cce40387328e6320243984ec1878e133275fc7290ff61eaa3afc6db073d05963fd875e82c7059401081629d7b0ad475dc61105353abe6d286790b521b7a290c35b1d5e148275cc4bf07820f8a75bc33b066603dc09f81229d6b14cc2e884c7098a087410c802c9d6706a42ac4eb185c20b7c7314eaf8f221e543e34ead8ab2377e6ef87bc8f6f200c3db4eab8f2a1e423ecc7ef0fb120661f0857e8df720643c486cf0df6194c1ab4ea98f9a155a753cde310153a9631482a1052d3a8e25e85189d431b4c0ab851c9d3f01b41644e9d901e1f3272cc6db0762186c2e88531086210bc72c83788f4b206c3d245778aba15da74dc6930bfe1be274cc0d50165396616f8e588aeb0f4c2ba4e838fa63a0a74bc20906a53a5662c81791a2d3996250848a9b3f1b6c6ce83771b3e0b7c1708e648e93178c38e415982b21d6440387488eb71d6c395c72b00a1367636d85cf044a089c6ce47838ff61e0a749c2070b411e1e3e487869d2312f426f47258e4a1be23f1c5f90df116ee3f185ba9d1f179c746c42b1cf53a2e262802c8e431c844064e3b892218aa392c6d110322074392872110161efc71d85a90dc9392e368841b0bb6392a744c2210ba13a1e73185d09d0b206c3de4e838da2147428d85b11cad1bfe36786fe9d031b6c113815d06ed39fe1f081b69cdf181437f4da78c1e382a3e9c6cd10322074392872110161efc6d347238e461f4a6d7c6db1b5d369e28e851b0b52192c36f45118db6369a286c5dd1cde1be2162c50d00d61442160c2c500ca0b0273ec2a10c5539ee30785d09cf310b4214802c9cef1b3c34985ff0df539d630a83e10d4e160a739c4211c9939c633c8a469cdf38fc3724e6d840207ec2b347df8e4a1f7c2dd47c58e461f126e7c80b0e4a1ef440c8dce9cd7107430286cf0c8e192c37c84b10a3139a640787be9ccb10c47324e67810a056c732c42f0059398e21384230059398637c84b189621efa72fc02902c139763378e5b810a0f0c07f802c9cb30b840164e578ca21be272ac6950df11e8e3f787a29ca718a4728c80d101e1fa2727cda10fcd39362f98e0a9c97207439087bf10321c9440586df0c961462724c5f91c8f1b3c37d4e458bd61742721c6850bd2159a720c221053538fe71888188fc31f842dd457787a615da717c7011c5e09da71ec5bb0f861fbc3f14e3b8da2146432586e29c7316ac2dc862b04da11ca71bc4b909b938d62de8e348df31b3c37c4e358d0a159a719c7bd1c63206c405476f8fde1dba717c76f0fde2082716c0b9016e008403181229c570d0402887850e571f943954e2985ba19bc07d8334862b0ee41f2430b8616198418a4097806e093c04b4e2781ea03cc3374e2585a60dc2711c6ab024538861688334821b00e416882dd0219387e01c8683022906de35481b69c3b1384273866e9c3703fc29784c89c3306fc0ea8e178d120c3a70ac04d042e08640f14e1383fa07ec12f4e1189060efc1f14e0f838a08a21f5c3eb1c1a0fa41f3847b0772117a706c403080a117a1f5c48307d5382e36d821b0ba1382630a8e0788421742702c04d03fe01ba701c0f1021938060fa833e9bff057c0b0836f0a6217426fec2170be637ee21285d09bf313c4276866e9bef101423d84b29beb09543cc4df381b206c26f8c4130d8e18f42d04799806e025a3aec8090eb905260a481b88f17201c3cc47558f16203c3aa46e78e4a202c3734def8d9a1e243c787250e46202c3e2851b0a3a192c2d486e69bdb0e9405081a09bd7104c037478d8b4a1b9c40587250f121fc41ab85b70cb516962d285ab0cb60d5c3fa88030f1937a607781129bcf018c2874de5897213ec26e4de390361e226f0cdc50aa9377e40d87ca89631c8440e44ab8956019c2584ddd891e376e20c843e9b67177c6d94dd985a60c4a6ebc4fb0aa937563a087fb0e6d374e355866e9ba31b6421285329b9f1b3c302841d0df2194428c4dcd8daa17bc21286f50cbe14ca6e5c6cf075205441c1821306b537260ab835e9b8f0b643374dc59b421f2a6e1c67b0bba0e2c3704dc18db60b641b84dbf8de21c6a6dec6cf1b7936d63678db49b7b1bf437f86470b461b826ddc6cf02a236d66da872510161b8c323864d0dfa0d646dcc81d1b6f203c3c54db58d9e1e2440c83590ca61bf26d9c08b047536c616683569b5f0b6411083709b5b123c2aa4dab8d9e1ef43df87250e42202c40e86df0b461be26d4c157042a146c32c835e9b4f0b641b947e1901e1f826d2c6d1097614626d1c6d102ae0d6a6d0c81b1031367e299866d06ed367629984c5098e00b20dbc61703c2160a0dac1b500c606da1f5c3bf07d5366e20c83d308dd366603180690591) (q (ReplayFast.packedGroup 6 0x1ebc3da4fb58bba1b7a7a4c67b1e913ece0e985669f630b4c1b94faf8fa61bf27d6c15706be16e47504fab871a19ec3714fa98142182413c4c9d8312063464e4fa78e5e202a3adc75b035d3e9603680690a2929c63398f16949b173c1314a2f945e29341bf8a70945f0e341c38a2e9f4710842a54fa180d206ca7cfc5850acd3e761b785d09cbb1c243828e5d1c153e6e76182ae9f33018c25a4f9782a20d627cac2d3061d3dfe12b85d09dd71814737848f1efe3baa7c9c1d31f2317b42b64f8f8cf23c5c7198dc89f1b0e4c37a4f8b859a0d727c4c21306b53e1e30e85d09f0b1a5427d86fd1b8a155a7c1c38f0a19201e1d488069f03086c1b84f7f832615627bec2d30cdd3dee33c84fb0dc620342ab4aed8f3e1ec43fa84d105ca1ad224fc3ff03f22bb424f4f798d1a19cc6d54f7780fe02e27bac21b1c493dce03c87989ee3073412f4f6189763d827b7c8151edb1d3c0c14f698cf21a5427d8f690aad3dae1de83ce9b5736ac28c85a90b621b7c71f86f89ec319e44078dab0a3220747b047ab9b721bf23cac7950f553da63e687cb0e4236847b3c6df1ecb168c37c4f639b4214647b0c5b10df13d7e2c283d10afd3d763e2851a9eb738fc3704f59838607527abc7b310293d561dc83e29ea73c5c2478f019e0220527a8c18909bd3d3e40a86de9e9b03dc7114f4b9cd214627a4c38d0dc13d1e33c8f168fab2b8c24545758aea1acc3ea87fc879b17ac1e685648fe71fcc40e4f218bd23c827a2c07d01613d0e0a685149e8313ec754c80f1d513cfe26e87b70f813cf62d486e08eeb1dd43964f3b828a044279cc22106e13cde1d487911e113cd603e80b89e67389c0884f318e5a1dd41564f2f83a60c32796c81d1cd23722795ce330dc13ca62ee86e09e3706a40a98f1a901f39a4390880e9e4f1a0c1874f25823a3c8e39e87269e431a142b24f1f80fa3a6278ec07d01653c6e28d8f199bbe155a78bc5db0dbd3c5671986e29003123c4004f138bb63bd4788ce330dbd3c3e753835a9e1b035c05b4f0b8a061552781c18b0ab13c0639185549deb12f476bc41b0a313b160fa8e2a9d6f107428c4eb5899a3abe3cf87c09d4719d428186b29cb31cb43ba82ae9c7313fc3594e2f84161682716c0d5016d386e1dc83e69c3313f43594dc9883636926ddc6d91d6936c61108e588a431b4c2904da98c1238e26cdc6cf1c5d2d061d28da88f1b1b343c64ae380923c0256fcadf15c51436366850c9037202475b480f8d9a3aba2d3c03b1c3116962d385a48aeb1a5c2ba43eb809e0faa403c3871b75200e3698dc8900318046cd47fb8d9e3c0a222c4451de9180e36786028ff305e45a047f78da636c23f7c0431d890a0602682808fdb1b3c76b47e58da23a8a3edc04b1c591f5e2708e1a86b71b4c1ad4109806204220e5c03303950f2601a83c8811f00bc047408d805e023208ec0430239046e021811a8233010c08c40a38082028a053c041014d029602080a48153010405441db808a076a1eac04707a91bf636786fc8f5f203c3d7472f90361cba3eac81b0fad1d4e40d87528f2f1f943cb47658fca1d9239cc7e50e711e763f2879c8f371fec3ed47638ff61d8a3a0c7fb0e811e563fd879a8efb1e543be47518f2a1d423dcc7d50f711ece3ea87b28eaf1f543ab474f8faa1d3a2ddc7ef0b751f763f787ec8f63200c400477990061de23cfc8030f611e4e3c9879e8f931f243ee47758f921dd23b3c7c90ecd1d8640387608cb71fe432d47f18fee196a397c7f10cb5014639780508e5b1cb402847278e4e01423c8c7910f2a20947234f098752055c1ac86590d9e0d6c2dc86530b66391c40e87bf901e1efc28f4e6f8d9e39ba1abc6d306ad0d7e369835e86b31b4c1ac435d8da60d7236fc6cd0dbd1b9636686e48a3b1b4428e45198da2146228dc6d10a35147e368851e9de301247784e9980923a6275cc04f1d713af610b8ebc9c47012c711409781b6025a18ac04f06293c1e3028e549c4b1b6c7124e11809e3842701c0391c0537c61068df083c701340f143e7809e0f9a1f2c04f07c90f8e02783e287d3013c1f443798db60de2299c6d90a65373629a8dcc813700dc04d4099806e0262089c0390225043e01c810e816b012405a40b9809202e26f4c0391bd1048e0258122816f012405b40b1809202c2059c0490165027601b809c822300e40884115807204520eac03b03a90f3e01e83ce86e31b6c1b843738db60dca1bac6db06e90dde36d83769b871b346e146f58daa1bd2779c0491de53afe2f08ebe9da3179c7684f0582ae37bc6d14f038756180a780c0b100fe020604085d09dff149c0b147898f12206c3fe86b29dfb2b1c50782a313d50f061f383c10cdd2cde59b8c0102e2318a77dc227044a19bc77cc4c1098600b277bc029004210ca77ac47709593bce06b84791de302040594eef8092013414c4eed83c23b32380c69d0c1e165440c46038c061a4c3804eeb8832123c2394ee5869a3b92774cb7118b205dc68b414b829606ea773c16b02ee2d12772c34b00dd3b8e5d18b1902e22e02770ccb7190e06545e34edf8032006c0b04ed3937e2aec0d489829d3b1e443ca8ed28dcf1b34373480d9d3a2032718c6cd1c611b8636686e08ed71fbc3b54edd883a3692371c6cd0dc536c610a8db09d9b165434d8ecc9db708fc2e84ed98756) (ReplayFast.packedGroup 6 0x37aa590c03507f21caa4a3c30721d51fe63fc8b2102de2caa4a2c95f128e0e9c4a2511384be099406d80989c27384c140833483970124029829f058d03a609380e90231003600681caa217034488547598eb206ba888c03b006e0992887c30f066a41ce09d9072a21b050c0dd4df3828637ca885c0750161442622a8098a20f051483251058042043a881c01900a60262880d057053143fe2938536a1fb01940318352a1f701ac0368352a1f30d640c0874f0f1d43de07881128eb31d6439e81188eef378c3bb50f58252046a3cbc7970e8543ce01081109f833f044dd50f18e161c72877c35d0b72147a876ceaf09a120c625e851a905f20bc418806ea1d7051408a50e98816037422884b4a1cf3a6c1d490e5903a36dc1ac50e3835226c274ec3a71d3a1fda83cc0dd20f11dd63ba82a8a1c3107428e50df8826190486ec0e30965436e34286f49f6717e43468e468f2b1a247d9449d8f2a127286cc5bd0b860a6a86bc5ed0ac941867119060a1ab06fc0ea50d381b61e62868c6a90669433e2b682070ac9284e24c8495142543362f982649fc31a6c7f0866ea197036c0718462a1931af4361866e81bf037c0a550c78ffa1ad2862c69f066936ae34a84bd1b55430e7ad86f8a1831e6423250bf827a048a85ec66d0a4614bc6ce8378a1771b7c7198eb6a173377c78550b7875e0de2781c495083a17ec2ea86df1026202c40a87a91d0a1c8c2398f030a391fae3f586268aeb17ec2ae85870ae942d640987dd0c4d42ce0e69096a16314bc6cf50af8d3e371e36d8dc6a15b368474d50ab85a21aac19a47718e621dc2854ce470b660d5a3f5c7b10fd5429e2c986caa14b0f4c78388210f5211ba851c7c5102a1b92850c5450955427e36b86a520cd42761098356a13716141508628a1331aa4337509785a637641868145021d42560e985ed04bd424e1338263039a087401650918cca1b2a847c1171c41423634f83491c41422e33d83810dc142260a3850e9f6717b47d94fc58db63f12843c6790dbd421617681ca81f303ec07c866ea10701d406887990132415c05890818842187483a446981a606c2230c4690b82118283fc45d0896174239dc2df044a0dda084c109067e1e1c39d4e07879e17ac703507d805e032439346378b86173c232462f8c6e18bc2e847938d1215b23a3c7930e8d41ee07184b4a0f3115425a507780da01a4287500580d240124f9c119001a076a4f8c5bd0b8e11924f7c9f10a0613fc4f749f193e213ec4f950758be63f3a839c0ef021d3e8606f8fa1058d41c606c814a9ca71754729472987ea1ca2837c2d1209541b6354861703c21602223c5f10d0e1bd219cc44708ae1742198c3390cce0cc2835c0fd00ee0da40b3506981fa19ba833c2d10cdd4196078810ea0c70c8c18d866ea0c30ca4337505f80ee026282ec08302c11cd63988734a0b717b42e882450acd416616e802c814f01c40535041a0821cda82bc07501a202ca82ac64f0cae414e72390519b720d5a827c07901ba0262729ce530dbd413673c9024a0971a7c199405181be0522007c72b00a21d0c3c9811d001e0f52824c0ad0769411e329835699f3030405f8cf8a08b0514180835280e701cc0525043819a030c5dc50418e82046261ac031006a00cc61a503f8d52160a577c6d50e310a1606a828515de2b8a3e4c6d90a99163e39687c90b1d40f627d84ff153940ee03180b09ac333f46b185531ac1386e2018e1aa0730e0c4b35037a06e0df41bf8960a06f27641c4896aa02f15941e68e1a9bdb0e344b04755874a08546f6875506b50f8680b852307c240dc37486db0e3a0b6434f866ea06f0f8438d5035871e40ce2ee86e4a0631b6c16c8dd2a05f051c08a502d8cc20dda801c2d9200540ae27d8107205312e4268502781a602da812c6150ba1408e03b8160a04301f40b0501f8c0e391a5dfc195177d406e08382f087c3406c1f08aaf0a4e405280ec0a1177d406e29c85230a4e1c0c385871f0db60b648068379043619bc34183a0a0330b6419a501787c22aba80ac6f12019404e33986e2a0230e3c807c6791e51403616c900b875e0dca804c4fb0aad401e24184f6a00b018c1635003875a400611083789fff041c26a45078e56141a7fec68d0df91eee07f84c9004a0582283c7bb0a0d0dc677d83709ff7078419d4ff981ee048a7fbc6511feb16c428c4ff382c632b2793c3491e4d3fc641188150dfe1bf42d186470dbd3f5e1c98a3c9e370ea452f43e19fae1f144118f1b1592145c2a683e10a9d3f5e54d84bb1fad0f8674d83e09fdf07241e3856c87c32afc1f081b71fc6282a7f3c7c70f8a3aac4118fe69fdb018c0874d9b8c0e366a7f5c103067a0c3a40cc6150d4e20627f4c3ab0df93f9e1d486ff0dfa16cc329835e9fc70eac7f14fe587021fda7f1c6070dfd3c9e1688f269fc31afc2bf4fdf8cf21b8a7ebc51b02a625fa78dcfd7158e1c3c5628ab7153612ec2818f1b12fd3f7619e83349fb70b6c0f14803874a08543e38eab10053f66168834906193f5e36e85170a713f5610b82629fa7085c14d4fd18d1219ba7e7c2170ba13f360ab835c9f97054c7e4c4bb0a353f1e0e983129f8b0b4c77d8e249f870da43374fc1835225fa7dfce790ba10d0e3b9878306853cbe3448f2e8f5f1ebc40e4fbd9df60dda7ddc6890ac93ee62da85189f6f))) (q (q (ReplayFast.packedGroup 6 0x48ae61e91fb165548a60b58cca8b6b147c2da87f4a44f1a5c3fa522589fa134290ac40d079d47463698157083648520b4d1d102d1488e01d803704b94886012802902bd103e7aa8795081e0f3a90fc42108c9487683481689f8f1a247e3521b8cae16ea6fdc5e51bf5486604585df0471485e0348063057d110620c8440a42b38f4902521398aa2db40bb8d0ea4230734132443382fa343a1ddc3bb0865483e87e8334a41b07fc1a9520b82e632a2904c21b05a60e441bb4f7587223dd2903c4bb083a147a71dc5fb1c75116e224845b0ba140061d89000a40b12ec9005203820e31525b2cccb1a0a05b45b24b3582f205ec59a52018836147a8ffd13701312ca60bc817b165147f610d91b8a227444c03b8264a3f7036c04e51f9a0060b028fbc5fd0c5147d62c9869b0b01326e5f68d0f031e326a6d7c3ad1b5d47be8f78cf4a3e7433c03683ce9cbf009472f51f1994e05d45a451ef96be05b466151ed831233f28f5c69109fa1ad28f4ccfd188a05ac66351e7809e0f7c01651e583fe078a8f1c0dd22ed1f562e485cf0fa947860a081229ff71aa47fd51df810a01dc23251dda0d205828edd0731c4147661e184c89d1719b41b4853282bb1b6c1bc866f20d205747454e99852e3a6414f51d5804a02ca8adc2df22f60de22b3c5a10acd38d62f48685219e00f4036866f20d2396c1de85d10992475419990d522b638d28eac6850bd201b410681d506a638d408f915b067501b6867806d081e47528ebce6d03c547560ea8566a3a71184232803d1cc5474601284c89c5f17b412485670ada103c71751cfa1aa15aa867c56d219e07528e6c2d9200612fc0ae84c5103607740164acf8d1a1a545674f4b9caa12f47a5881ca39701dc04d4f7184323dc284dc617052e426c2c051c98b0a18a28e3c2211c49471610f81dd038d470e2128e4ca383054c74151bfa2f61cea752c61720da07842c28ea4a35f202c2d991aea37b086c6e051bb842e179c2e8452182ae1bfc37e85b30b62194429043e3836e41b420483e29b4f179c2158da68343181c05081a11c8d46e616c8376a2f7008c01381609eb73d6c7234ea7a1163a9c7f24f97859a0dfc7cb509d859a0df484e4fbd8db63ef21b8c6db06e13e7636d8f9c80030fcc00041cb80ae072a084c13102113bee36d8efa8783013c1e04b418da62d028b9c06320c901ce0ca8072a2871b6c8a1511f8252447a8b8c68d22e5429630290a4a163148c85850178bd6405a82ac5ad20a9169e0fd85a6800704b4001515b8402456a8b5c42f22f50c1e0a28306a10b07c4842503986fa40e26f6c38b1bd9144e2068512a25b036c8b5506f88fe3c3209dc42722e103be09d80eea0870d2483740a7817a029a67cc0c319f13e4e06790428fdf049c3f7428183fa0a023ebc3bd0fad01d603a912c9eab1a247c9440388063d5218ac403062946de1d78dc0a3270b5c8c951b582ee311a8d9c2b51fa946c675588170dc546be6f18356a35b055428e51ab8b4616ac829516b8406092c164400f828a003a8b3d16b079d251e1fe80cf0e4d0fa606e809c823b101423d83e8801f251c182400389b603b408e4001808e136c00780030002459a8d4c06d00ce0b1a7ddcfbb03a9469e3408566a34b183c163429384460a4c04051a381ae11fc78e51a18c3a122a8cfc5e70c89467606d9176a337037422a905ea33316f42e4825ea32f0eec1e74deb9c3a0b12105c20b1bd5465604280830ba1458606e9160a3270b5401651918c1e10848c7c5e50ba146360ad802c9efb1b6c7be518b84fe410606a8ae2853b106421c407380e603b48204295853a172414a51898bfa09e28c3c59320d946162f490daa307209437f51818a6612fc2a8516fa2de117a8bfc6ab09ed45f62f58464834306843ab8822a2f7009401484c502be14ca8bcc661066945de03b87988aeb1a5c27e8574a2eb175484551738ce6430a8b8c093043a021a8b7c5f30f321182711ce23224619ba8b6c2dd020141a607f9068a2d717ac2b35169848a17428a7c3b7229d459e3a1811ca2cb06f40ed516386720262395c03507ee1caa8b0c4510131442606e9108a2bf11fc06b80b284cf1b0435d80f884bb09742e18266a2bb105428a5099804e078c16e9098a2b715e40f186110b4145660108798a2af149c29c515588120f9a29ec5270a790c8e86b81d4861f1974191830e9fa30b447e851538772100c1e75151881a143a8a7c3f107a945363c38744a29701c405e80a4865f03e40914327864e0cbc337514980ea034404c40ef81de048a8a3c321062e19ba437c87110de01ba8a2c0f122391ca60238728a2871a0c1698e1ca283004400c806e9c3f387c08743059c4e043a17bc30505ee19ba89fc06300ce1452895c0f9225544f60888e1f9c3e389a89dc69d0d360f9a89cc6150b0144de03c807b0ba144d6274912ea26710440a084e90a1d43560fd90d4a26300941e74073832a01ca897c1411ff144b6068879881b300dc06c806e88f311e424085d0888f104425a4289872e111a13fc27f05121742895c14109d2048a894c045224f1cb4892c787067d448e27780fb024544862428ef0a23f07c419f511d828e043a88dc48707c5379e0338de6a233153488bc551085614ca88ac1e3004602c2106c20d040a159a001c79d0e56000c1ea4307860e1b0c1a94deb81c6) (ReplayFast.packedGroup 6 0xe6408391850a6a1c7453e86a501164714595922b013644dc151861b140d0f8e70c86210d5a1c7455584df25764adc262870b154613f435682c513ca2aac70c86210a8a159c1f18a07058226dc15183a51ab94b4621285350a654abe2f792aea59f1aac8e24feb8c161aa45834e199fd6137c36a8ab712f62aac2f18685259e296c1c992d714762a8c0838711157a1a4470c881f1e0e4b545448a0708564a9270cc4fd097219d43cf87b11c32134a967c4df156e1bc49678abd0d1a25ec1bd92d1059a414c5039277156a17fc96cd0e5136d414e1d38607042a414a968ca3b12f6137c9678abd0d1a0a244f287ab136d386692c8e188f570ea43d58dcaa59f1c4426f4feb89be4b3c968868d09be19d452d897b155636bc3428a0725aa207c3cf8feb1476041c96b922515454b5e25f9030a5ab181c37c52d3a32a057a872c1510752439472352d189be4b3c55584df0d1a461429a92d1136d3fae3d8879f09be19d416892bb154612e427e8feaa5a30ea43d583a912f63e5c6e58a3b081e2792967cab70e222af2966c4b10a354b2e3038e608feb1fd43e085189d5f13447578518a593173c14d52c78c0e17fc5039277156946c604f829e8fbf182420c87dea11f0ebc52d501f8b92098a7eec5e10ac93c3e2f382608fff17748b847f190221e7c26844df89be1ab438c46af8c0a1be22dbc37321ee31522d2c3a7203d137e55d86a50b4a0ebc26f854505b2202446c854315461abc54490bd097213f4306897b0b6e2ad458388111f56404451d924913c916de34886a50dae0f4c26e87b51fa21c847d58a3a89bf16dc2d283af05b21a9433a8aab154612ec40784fd0d221ed43ff84df0d6a045c7ee45b78b4a151c4bd8aab151216dc76e92490f8a28ec40a8faa8b6f19d45558a8913ca177478845a58cea16941d183b314b62aec4bd89b7140e0e1c0a882151e1e1b8a2d2cabb0b6e46c42d28543236116de8d885430b6e296a357c6ad0e3d16de352867512f62a8c1c384b90d22423c37142f1859a19d43e087c70f8a1e7c3bc8eab09a20bc41ae86af0b6e1fc28f5c3870dc546c633a8a5b15762aac4bd8155070e3c547e44b078d2213f425c87b70f6213747af8e188b4b1ab4162867514b62aec5518a3b136e12e427e869107020b3458391eb140e0e942d28ea6960f296c51d82cd15760e0436989e507362c1c8d852c5874a02845f851b1870a403a7d3c38123612c1e5838fa68aeb38cc7e445678cea2adc5518ab50aea2a22036c1d500da159a961c3a51d4d47ae38f839d2585416616d9058881f0b442078f2f1f8e00a41a3810e9fd713447f591eaa587179c1d98217056a3af42a2905704c501ee04d91cb00f614ca960c6a30cdd4afe17c866ea11f423c408525da01a1a9492e52bd82d6314a95dc6d9097e1aac95c4313807600e418952b98d0e419a95bc687213d355e1608d56a56b14fc6be52b38a6e0a223a4c7490de939867308dc89fcf055c7f3851aa5631f146e452af8a6a1bd27dcc7f51cd23ee2956c60f0942191282ac6cf20a948fe91f8532a4df12849379294a55707ec0f14dc78d0a371a954c6d90c2237f2854c60b2329415682a865b0fea3aac40f90a8a0ab16dc82a52a789623f228d8d1b10fed4a963088e88811f01c405e808ea37718448dd52a3881a145215fc1fd057d4a8636b861b1d114a7e342856ca53b15141f1529b8dae186c6fe4f119e223b723aac1510ea949ae9358378a5330dac2e852978b221912847c7b10f6e13f4847523f898a131c91f85d0a11f423c8f552958bca128490f508f867a423c26f529397e6327c0c78d16a52312842108462a37b0e548de4ec185a21a943438393075e3b0419e910e9d831a1c1c98ec0a4ff0e4c93f528f861a003c189528d9f8e003c797521da32a4872945c17d16754a268ca91dc9d8340340a78ec10f823f2278ccf191f914a1e1c99184a173125485c8edca50b184c2bf4fcf8be23f3a6bccd790de2364a941c48f0f7a3722940c03d007615b293fc3b1238d377e6ef8dc89d8319d43cf87b10d6e1ad42c286511d8215927a1d0fb1e8549f619e91eaa44b12e4912527b8442184415a8eef1da21b641d69003052e077473391baa4f3109423241018242130c08052778b2241b293ac4fd1c3249ce92c84cca45f074c3c9922f1f8d49c63558efaa4df01d4245526da26e026a935c21b0741486e90d835ca4d3464c33752678cf21b34913c4b9244d426e839908c83bf077c84d46838d3e1a0c1a486ca86eb0de41ba926585a60e82931c5eb08c54986110837906ea0b7c1708e8b0b8e10c42178e99009a00b2848c65f2121496e92d8d16a4bf05c45aa525d8a5e371a92dc3651a1d49662c283c70ac9495e34d857ea4ab198433386caa4a717ac8d3525182d61342927c04d009e160a3b2c1db0eca1d0a926c14f0a3509e60c585190b7209e2925c1bf03c549261d78f74a48f17ac2b25245806200d426a52438bd615a285bc21b05b242da920c6891f7946de10d91b6a44f157491351c59c4e044a3d9c2db23891dee3d9877aa47f088c10f802ca47b124414e4fd98d063f6291dc10309a148e62ae86010b7548de25f866e9c3319d470c51eb8cea47aa91ac61d08561742919c1e1066548160aa9204a1df3a146f190eea4631d440c0522f878e040c26a4e198d223862916c321001d)) (q (ReplayFast.packedGroup 6 0x75c8d852698c0e38c2816c5f1072a086c81686f4a0a305dc5b34f138cf63c4a2bbc6970aed3e2e34486d9086249a23c6c37f02aa3e2a373c6e706b9110e32a86490c9e195c3c6443b888616a421d4e319c624cc43269050a663391c3238e30a65f1754370532d85be08941bc532ba26e025a994cbe91a12063c64b45778c0215da7cfc6ef1f3e18a2861c693218548de33e810705e53d262ed8f489f8f0e4490482d31f8e441c7974e678722399a8d7c6d9246d46ae310871c9f7346ac7dc91af0dc14a3e344928e9ccf1a2416983131ccd4c9e235854aa64b06a48044fcd82ae3f3432c851a9ccf399c9044e398d2238e2991c40907c946ce2f391b282ff1d440bf41ad835606b48935321838208a2733ce671ee94c7e2e7845e857f035414182bea63b16141e89284a24b22b444286fb106d3d8e08c91250e891abe7428f6289633b7425886aea6371be43038a00a633140c0744a23a0da288a98bce3f0dfd40a627d9028a08f0e9c37f435b87520d6a2d9c6ff0dfa16cc82353158a8e2a32988c4b926214c4e4108fe2a62313ec266530f8d2a3d82986c6931ec14c2e2fc86fea61320348044dd7892a421c4068dd68aeb15d48434b419d0a378c5a051138c2237ea7cec5d5210d399e1b78f9d2226073473352338cc219749195307a15a202a37dc607042a0e9c1c386fb23d54a962f292a4a60b13a41624f4b883a3d2a981c3e3260312646f04faf8d3a1b2a7a7c47d0ba13c0e33d8f028fa71f4c7418faf0dfe1f1432385a31e9d3d2e3028f4aa5ff123c6eb52fd8d3e1b2a97dc4950baa155440686dea1db1a3437c49f39dba041c25d90ec8ec71bfc407881c8e831d043b189f2a5f301c405152f7849e467286ac24921a9469606a9041234a02da97ac0db05914bce04d91cb044e0dda978c02100c60442977c633226d4bb627f8f52a5d708847c352e9897a3ada126c611042e0ad412682628b03390c86a85808a430ea429052a58db64a928f5c67923d54ae636a92b8a53b150c94e4dfd8db237f2219c1770865456e112915aa46b1b6491a4dfb8db237ea92cc5e124b148ae34a922aa52317949484fcf8daa3f3a72ec6db1cb92bb633b8aeca25300cc89452858d424a12207c79f0f62103a973c5e9250116462c88568853b204c3d1848f05391fae2fb85870fd54b963e68554a5c717ec24a8626a5c317dc31352738bd21a1428186750f3e1ec493952df878e161479047eb8fd63a8a96eca3d13ee0a8c4eb5273a4e63a8a96dc21506ad38ee2eb8e3aa5b30ad48cf52d58c1e122a966c6551dad4b1e24a862aa57712642eb862a8ee31dc415452978db2185c6fe52598c164a5a7dfc60f1f7d10f6313925908794ade3698607042a16ea953c1a90932156293acd1702f62dc27afc6d51ebd3cb67968e46a48318747e94f0989fe1552290cf091b7214826edc08b0bbe376a917c217073148060aa92008b6b05542da522b8c0a391a50dc607143548965b18cff02da332290dc21705313db67b6878e849b452414c423d847a09342e84a1b8c0a286a8f3c5eb1cc6479c01652078f5e371a8f3c3cb08bd103e33a840ea12b0e2410882a32431423e0bc8dc6a02314dc9434fef870e25ea7dcd1ab1eb53d7e30e8fce9e6f074c7aa845904b915fe30586a70b2215fa760c2d3248139562e38298960f182c5834583a3ce160a71ac153254e1be270cd01102a615d26e3c675244935762de8d5c9b67175436f4d5d93e2119c20584b2878b0f741e247ed85c2056c1b94797804e057a3c8c4190c4e3d7c23741df843e077a397c79106bd196e21591ba89fb085c84a44dfa1ee044c170837287c71a343f140e987c625ec07484bb14b6137c1d183ad211e281c4db8abd0c0e054c346865a89bf0f8c4bd84bb0cea1cbc55184fd09be28ec08384d10f5a3a147e48153136d137e3978aa309fa03a452d82d907c6137c1c991c71c4a0dcc50385c3029e3b0455e86070efb1fb42588e548e5f137c46c88dd01d2296c3558687237a0b641f185170daa1ab4342927106f2456c71a46878d0e0e4c7e244d38bf239521e4d19502cd0bc636886f9103e3ee440e40e981d20f8c25d86d112f628ec0aa810706fe0bc428d40e989a62a8c34884fd07c61ab416284df0cea25ec0aa8aa30d0e12ec28b85e90e5e2af43f687c30f821f1c3b5879f0f6e3aac26884cd1d2213741e383ef076e15b47aa81c913ca0e0c1098dcb1b6603a43cb83c88e5f25ec34382d106aa1b5435292b70e5e27941c1877d15d7338c3788cd08efb41a40b4465ba59a391a269c67509be0f8c32d82d10d561cbc4f2897b0d1a1df455b84d3136d1df64bd82d10d561cbc4f28383258e3cdc4db465b85a225ec32d8abc8e5f1b541cb928c8cb717a40aa84bb0da21c442a38ab71512481c2fd841d0f861f043e3879f1d56159c4f28397245d159e1c182130bb2486a269c3a91b9636e47d9440f897249d21f1c4df07c62aac70c897b0ace103c51d837f059a134c55e868d0bf24b62269c4df1556103c51d82cd12f60dfc08386d30d0a17c436a86750d5a1a948e2854315460b1425c84fd0d222bac32d872f0efa1eb41798fef09a5103e14483970a6a103a1f1c3e30acf2aac70c862109be1ab438e8a5b11ba2364352908f217a371a1f1c3551556386431084df0daa1ab44bd89e50d0a17a41c183e31476) (ReplayFast.packedGroup 6 0x12442eb86090832016c0308313002610d42578e3d0022005c05a8895002a017c409880b0f521f7431586270b0a09b42388ae507a21f7c942826b03c62f52136c4910bae00e401d827304da09c43ef8b0116162ba457e831d05da2c12009c0131c79231e2ea92c2910b0c4c47340138626239c7c88013112a005c44285d507463a9c1d788ac8027151c7c8801306264b9c01d803d0e3e1b1c361856a80271a94009805d0246225400b83350cc20b64595888510b24b0c456478985da339a2c8c39d24450c4e44a831311ee017c02e8ed106a6005c02d8015007600f40308f910cf622144768f490b0a17842c8856d118e078c470865d0cc21a3c7658333115a0e8c7f293190f113d2601d803d1f993b2e35283af1d953b6616c833a9c7b0c4c47b491d8d12427a459c41d1c7a3b72412ceab104a4c2a448c7dd007600f4940856b0ba64722189d2e7062521f698c88c686270c4c4784841820e30aa189c88b1082224443e85f906260a8c729889f8b0a00ec01e9242862721f43108841062600dc43b48918ce2224201bc01700b600dc01d805f0be6086c16382609083222c76c887d1082227c459891d12063eca459c8b910fa3d1c4058da12615227e33986791239210645c8ecf116620743908f47113e3d2442048b3a61621f2445c01711090c4e7ad887d0baa005c44588b3074e3fe4753837b0626227a85ac60b24ad3fe610a926890fb21f497c45918bc2164243ec8e710fa3d6e00b912490fb3b4443e831307220dec33c801711da221443b868d0c0e177476c8f5a90fb23b444a8ff91e8e370c43b887d043644441bd8fde9ff31a3400b8885101636847f488589da300f475f4591807600f42c8487d8bca179c43e4dc98cf2176c7958dc8920738fc6d943e39bc636841d485b2802f0f8c7678016912300ec01e85eb0ad918a62fc8628802f4be41f18017007600f444a867d112221dc9738ebf0d0215ac2b6859311e2239c2e988e1071617e4861489187c600ec01e890287c7005c448880b1b423a6c448880b1b420f8c93b88e091233e4476885dd11da19cc370837b1b5e0c4c44843e3802e23b41f188e69f9b17842b44ed190ee3b444738217002e3e4447685f90baa17b4888837b22e13e4697388f09123370c370838511213b260218f249c6f4cec71f8a7098ff36b46e2933a9037400c16c8e7f03c21aa440d4c4b8ca21f8a608c49921692efe2f0856c9657174c94049398baa1b92496cea10b723f32492cce905de33fa467ccad177e31fa00bc017119e23da491c6790baa3c42467c05d00b6017c03088c700ba016c0098011119e06ec41b816112461c3c29c492391b2248c0d48858924700e401b8908921f17546eb49099856497c65b48cf906e017402d81b3007200dc01e80610a86143c467885911b213ec0d48d1d1a4e30a42938cb502e2132c5a949038d023e4247ecb2b184605b460846b7826a312a00bc8f7002e23b220bc3d31c6d005e7fc801725f21c44768841700ba018428a88f126321adc1cf83128d6f0e6c76492b4882f016c1d9861b006e004401d803d0bca4a442b480b30bca00dc01e863d0c7e4b24231401791ce4be407492f900b600dc00b803d00be018435b87c110223e7447e85a125ce06dc94e8df7125a12ec6e485191212105c93148fda5f21adc4088f9d007600f483688fd0ba615a247ed2e700be018449c868f0fd64de424c89088d6f4be43d886b70d1e161c75146b78a0619d447e86b70b0a41b497389388d6f0ecc71c86b7067a23840db81e106624b9c279892491fb0ecc28186750baa421c97d88150e46155424c89031c721adc19e890f036e07849198331250213cc2f588fc921f243c2a389229207017c030858520da4de448152f980ba016c02f8061118d3fe647b86a505b2400c1d8805d00be3fe419a83530d124be42978f7ca5f3400c009801102c13fe602e8013002202367fc854302c101c603880bd011a4be29bcc03b007a17ac94085690d0216829bbc6ab0d120b448d752e78d0a4b9a189c68905a20c4a9bac04d009619b4332833aa6e7013402485cf0b8e0a7a9b8c07f0ba143ce032806921e61e629b7ca1113f30ea44fc536da05e1a241824759831204a43ac536b8daa1b6c1ce536984823dca1dbc3b707a91d963b28118a6cf18f42594a4581d229129b2c6430e3d4d8e378871ea6c30e1437044d5897213529afc70b0a9d1cd6378853a811b1cd4046535d8096013c27b535b88aa14fa9acc45507d1443612782c09ca30124026829e94e718a4728932e933f034c886496f92de0e341bf8a7292df267c1c0896ea6a34d445645357860243aa8a0d1410f314d5610081e2a6a706a44c2535194220a8c4f6534fa27e4d3620884b29f8b1a241898fc489631a34258534b81d22ae29a4c4bb0a3638cc7ef5347940a0a8c4f1526ba4d60dca863c68d0cea4c6435790c6a68b4c6435a53439a2e1bc46844dd3a0b2374a9a0c59d0b3e01ba99fc69d0a293b5e9728e690e423b5c3258f16a67b016402a850e9ccb183c02780490842399299dc60521d94ce60c78d2108da349299bc46d1741495e2ca9256a16719fc85748cb8db21a2433784c5216600b20d0c3ab0341231e46388cb00dd4cd604c809d0bce44da999c42108a20ee4245533181b6038c31b4f898be21bd27b6c38301163db41c18f88a363)))) (q (q (q (ReplayFast.packedGroup 6 0x6e60dc885c892719fc37a41b9892600742a0805500a6012402581b91dbe3b840d4883a892f062c5d04493892600742a088f90092013c49489010afe24c4307848b104e24bc20d8865105622341d58603103a39a424b851c9057209c49786930bfe15742e7841b0d9e4dcc77783a3056a391c43f88210bbe16ec10983ad116915fe2a089290092013c2fc857f0c3a46849b983a3104e24bc3498f2d1231209e353924e8aff1504494804d111a15fc73a892e8aff1a4c96589188927007402780490842122c30a85f5020a46842a088f910ba15fc249892b111e246c7f1881d1cd23f2c423449388ca124c41388d4892701540298049009606cc76f84931085209e74d881d1cd21a4c7b084bb1c6a3f247f3814f00a600643cc884d205a20ca2bfc865125222344978919075612ec301881d1cd2146c24bc1531089124e0d48ee0820b16f42e0848a803b007448a8871020a00740278497126a245424a893f216a24f4438854f009a012424985511132007c5fa8bd70d8a15cc5fe4497803a24544388055009201644a189210a2a4c64082849311322fea249c04f0092012c99b8ca083b3197432f84f6820b01240258104835701240258ca317f2063c2ac403f886e347a00ec01d10da00fc430889d03562074390890b107e0e347ef41ab809e3f8c74d8911036e222201fc82b113e2214436801d0a9e01240258551007e0416651889917f100fe25f805500a6013c02b8059092a00fc44d88a71ba215fc450814f114a19e43498e9b103a1c847da8873255220bc44081a9034100fe24a804f007e241c2bf89051d3620743908fab107900fe25f805500a6006c00c85eb24f237440888089029e041401f8798820b0e340d48f6f1f5500fe25f8dd1029e124c24a849709b2013c026803f0092012c4138843109215fc9548847105a1a4c05081a117422f5c5c681ab03b20414792482b910a21b400e8055009e006c429811110c61544456849510d215fc4338e9b103a1c847d5882a915b214c62e81071055227e442886d003a153c024804b091e328c5fc85511132214c33d8f531e2e13e4405801f1b424cec435489980aa014c02781b92671007600e886d8a9e212e9bb8550803b153c45f801d10da21ac2a8804f009612fc34e84f70d8a22e200ec01d230a23ca00fc04f0096227a00ec8bf1186212c4a0854f003a007c02b80590e36178475f88ad0029212e1bd88850a9e2364457884b113123662f4868500a6006400e801f00b20e543cc90cf24f20f3a44fc4bf113d212e30283a907c60b3473787e7103a36dc3fb8f9706b20d5c0a7820f0b5646042e38425109620b441e87151dde123c73e8848917f153c2a886ad00aa013c0258059097e14548bf48b9a30a17a4342801d003e015c02c8f2122ce22b61e781d504aa49e2442c54f121a15444428918913f1a7427b4891826e04d435a4885897e219436c804f00964d2c34e84f7110a22446e886811c3a006c00c82d902bd225602980190f31224600f80490096016448083cf1d7e24c4248888b97f2063c651488590ca0154029804f0092012c0d98bc72672321a43ec05500a606e243bcf9d1c7e134a42cc011044a463213fc27f234920de12182571003122424285d086231a24188414982924c6455c84fb139d05264e389c509fe2732069c0d302911f7e09f879da246418a3c9ce2d091241023c8c0111c523a1a39ccef3016e02cc25984ad00fe18448c7472d81aa3d14059842104fd0f560c4811a814b37b44b3400b8e721e74052800b07a91c5e01780c90e5919ae01780bd0e4d174e03b852702c116461988fdb0669147e008820b0c82366226bc6730cf639c2267c6bd0d8641a2257c031005e2c8a21ec14726d90c4e4d989bb135a106424885d7062627048528f0713722084267869b08e2185c4d1843d095d133e4dd89ad0bae12442fd89c11e0e20843ee86270b0a1e8c20c87171e420f1c21c4313937626cc2678313136d133e4d989b70fa24bfc4d843138bae0c4a257c9a31352085436989bb135a175c24884190bf611ac4e083b51e0e0e9c41085bb09562c2a21ec5d70922106434085fb095e270436790a51e0e26e4410881d0d3611c43d187a90fba1c842de85c91c7636a421e82a1054616ec04489a10c92098c1ca837b265e26fa257c5d70e1e26dc4df8dd713610c4e3d48313100226e2238c5fb0fba1ea42488790862712643d487dd25c64c7420c85fb08dd0a0613982711a9909b65f08bd704de2fca135c4991dea3a143e58f08816b176410882a30469021e008866b1d623a22030c68907220c3202fc0c1018e2c7a02ec5f3043a024c130405b8d3e411201ec12d023500ee11180af010d00e626b864b099d00de3c78eab0f8a205c28f85a90dc9005e1b280f7067500562f08597234d004e19a8281066d004600988ad002200f47aa8011007600f43c98877002a00447678f91070a222c7c880110d1223b42f0867311ce1b842fe82a31122204a00ac011007600f42e98792802700447678689007200ec6ec83911f22017402d805f00c221dc41b88ed0ce623647da88150e4621640d4887d0aad004600888b9113e0c4c473888b0022225497385fd11e222e433d85d5002621dc1c582a314e5004e00b805b00be0c4c16392e7006e1642008c013117e222c4428f910bae2254366867b0dbe) (ReplayFast.packedGroup 6 0x145c2a786df104639dc9858ff10b462afc34a8e7f15491b7e4118e7726163fc42d18abf1ffa2b1430286070d2a288450c85931031168e44985a30dbe208c3f248938dbe208c73b8ac28fcb1bf437f86951125168e36f88231ffa20542d146df90463ff473b871515821c5437f86070dfa1a547378a0d154e39fc54645a38dfa1a5473b8e6f0dfa1bfc32385a30c0e1b7c3f248938c0e165451187011dda286a3f2c7e515b120a67eb8a5e8fcb2b4c5148e7f15991d2e09c9126895f2ae407489c683f707ec92544418daa182c2f185d0887737548a542f3882612d211dc2a323ed061e04d809d00423fb20c2c6bb0879056e46f88eb030e234c0ad88ef0e96233411d837b106a23140c288ab0726224c33e82f30f823f2c42b423b8d3a20a438788f51d36207c40e879f1cd220d446289271f9219f40a7815511262414455418782b623bc11d88d70a6a22dc38a843b11c9056e11d874b119a235c3f28517030e239422088b702b620d436c869d11ae00bc3408ebf002a46bc22c8857036a06a45a684af05f24712220c5db127a11042a088bc830f17540178031118a20d449d9087102a1d3c0c381a910ad1f9646987e5126223923f2c93f11a508ee46b87e511a608ec477893111ca24fe38988f50d263d8446249319262231211dc71511ca08ec45b843b88761e846d0870f1d3623d211dc02f006617bc249870f06f623d474d8821103e20743b5879f1cd2231449384bb0cfa146444985b90b520a2411d47e58e96233434e84bf0a821f94477867f0e2a46bc165893f084a374438792af1d16053c47a837b10ae439c455493f917a235c4728495005e00cc01884ab1a822ddc62e81c305fa461412a90f303a924f63d1881312791f962a188f51d36207439088c512763f7a3a5c8d70fca23bc3a5870f11e91d2e3a588c4847708ec43a443b805e00d421d474b89f61d2c01a803100711f9646b80310fca234c4a088f51d3624fc40f493d8bb624f24a0c6970a8a22f41e988c50cf212e46f28fb7248924fe3cf88c50cf240a23f2c8d7006224ec462867920521eb43cf8e8510223cf43f2493d8dca24ee41a838d070e0e3c44988ab1f8e21d2498c679124e3d5c6d948cb8b2e1e523a6c07702bd0bce019803105e5056e41a837b071a0e1c1c7882911a6224c455887505a64824740815b0d3e232a3a5d0ad0f590616017803102aa1d2c3a68184925741cc188443b893210ea3a6c74d09761e7c922474b8c9a192c017803102aa0614877874a924f12ec92242f38f3e1de4922865905e5247e38191c4888300bc01a84409237065c095886d229a380248cc0f102bd0046008934091970044465491780223e2a488c0111ba5242e0088fbe8b0700442c149078022479a482c0111d8123fe00890588d0f004434348fb802248fa47bc01124e123c6008926091db00448e6415d80220572473c0112325082e008820a91c3004485e48d98022424a461c011216122fe008904c917700447de437180220dc245cc0111df122d60088e5c915b004477d48a78022396a452c0111dc9228e0088eb0914300446ce489f802236ea44ec0111b61226e0088d9e9133004473c48958022398a447c0111c0900b6008802c80df004403748898db61b640b14885846608bc5ac488184c6087410d815e90ff0d941ce48738dae4b02438cf150a3521b60958118908f1a24423475981da1d62432c2d31f89218633c8f10849b179c126483d8c1e20f23eac5cd0fa921660418858909b19a421e481b8db64baa216c3ab13f10fbe2ee9360876f0fbc1db406185a6018201dc42d00750f161d6881a83cf079c8b242dd89820f12080c2dd020121263448f948da71a247be430d8d120c3213cc18d04f1159e3698566908f0b44887484583de44a23f5d1951bfd1a3e34787ea9087171c6ae483f8d2a3d4241ec42124dd1f562e187d4906719f480d482f8cf63e9a3d5c6950f5500060968000839701340e5482d8d12425a415c5d72479209e18490d4814b02941c7838d13ad1fee55c80e9152d19c630784a10bca109436c85350a824a5422f9083226e122c70d9259012e4612301c7211b6e0b3484585ab06ad15fe1d9861b1fa506e61c98dae835717bc70441058cfa40aa00ec049009e00740dc854d0856122c30788e911ba041447c81b910ba180c74d881d10461c843918db3035615fc493884d264a247a0d5c8f9037221743018e9b10461c8c0d588ff107a4c9447d4603803a013c02481b90a9a10ac245861511c515fe342857e820b007447c81b9009e01242a6885d0856122c30a86710c8e041449787e3103a208c39087230c0624ec2bf81ab1209180e7ce891a820b007447c81b9009e01242a6885d085646840828603111a1fec410876b104e24cc33c8918904f1934323867100a6006437a837b20a6209c45a8901072a4302413c64d0c8e19c437a837b20a622d41c98395108a228c84a887e8c07191c47c81b910ba1f8c41187230c06209c0d588fe904f191c47c87e3103a1c8433881b90afe249c7ce89168c07191c47c87e310461c8c42e8603117606ae24c81aa8c07191c47c87e310461c8c40f867110ba15fc326805500a606cc301804f009606a46908c8709b6155a301c84324ce21322bfc01d009e01240dc854d0856041423291a1003600649578895072a057c1da93750a65)) (q (ReplayFast.packedGroup 6 0x5c26a6d08d18920e72120c24104a617426a4c6d702461a9407c495b92ae161c4ad4d3da2de0262667cc5102d6333a698ccf50c4a342a526c5c11499300e2de901e8867300c2198c2a9807484c0bd8179166510ce2198b5496af3444616817d16ad262e6948ce502d63182093cc03024d262636b906925a5261e3108989131612544c341719a6230b45ab8171197134ee1218f7e9a6f17cc2324d319dce3182696c177163d34661688310910f221c4f44d0789ca4a12662cd311a9e0bb461e4c49875e406212cc25922d130763628cc4924b249460e8c2105d2308a61bcc37189231441768d3c99db33b46134789983e1e246794c3798920bac1748c3699db34041768cec99f319ec9974c499a6e31241778d6697a7011c022804117a5331620a8e92965f00c401a802f165d32368909371016530c60fa81ef1861049e0938c0102563082633cc67031a06246464c67998a06446334b25806200cc0178b2499d7268c15189a099d334643128d1294eb125424c8a749923108424548cf83223242185c30b119d328e2e1931e98e71a942c84c63832e32aa5eecc790c4a32225d1ccfd0c4a34a2189c62106252c660218b189723032c5ee48cf919e2e445d1819b18c52e3e5c78c2697272e4c5ee4c03825e300a602c3610cdd2e6e0f781f519d12e4e0678d48971f307c3128c2c96fb33cc3128d06814f19ac39980a6963301140208b92924b249417582ed19d5087e2e1821f042e3eea509cb19142507b60f981ed1a591ade57286b6963b31cc0c88cd6824f04c4097812718f52c6658c818b03122df258ccc01032a2e02506c6c50e3d0c2e5c88b9b032606445c740c98406082418540bd941a2ee405e8b4881872c7460280c901862c62602cb51017a2f0a58ec0c5019a02fc58e4c03826a04a460140d1809203440374bdd99f23e4c5ee4bff980a328c5be4b1b840608241884a0d818a02fc58d4313862626ba2dfc5bf0b961192443c2a3141902b605680e490f7221c151887a96ff185c9274a15825e34ea509cb7f1816063c5ff40818446020414c434389222a22154c343055126363108a13131a28526a4c0c11785351e1f88d9098e3063c6384d438182031c58c4d418d921c7a69dc133024e3212603c129026e301a602c18f0326301269cc9e50546281a133c2670245328e0c88b88970709bc1398b829943037425a491b81da246a2f6c5ed18db1a042b24b538dae17142df86d50e321c6c36286448f931b5c3e447818e161c623bfcb5302ea32d23aec1ef1a71114e229875d03ee07a46a4475d88a6350c0f68d5488a707ac0fc81f51a8d046622988de801b07c488f877f0f021cf43ae800d023123de16c88f698b312ec8634bfd89761f923fcc8fd02f61fe25d6cbbd1956065463e4b2382e605d459148fd9daa23f25cdcc6d195a063c5d64b91973606640c6819717212e6e467818b03122e6a003c271000d2f864b5894902ae25e25ebc9a5147606a44b347bd89fe1ef49744bd592e225dc77a89788c9316b417846098bba0844366841d0c1219242dd87c310263adc3258fb48c93195432490ba974f25cc4bf897b12ee25d4487898296b312f479f92e88873175c3ee87a308724b7c3134b4f8cfa3ffa5a6c6890d52419a596c8951c992cae2f685d08dff2cac25d880f1fbe207440586ff1d0a3fd2595c3a907563d849878fdf0d26202c74291c11d063b740a78965200629745298e7f14ad2c2e7e48e33201d2c1634492be9603185c7e74afd81e2408a3f0c6d10932106c31587e91cd24b343f04245848a2ba60e081d495cb04cc09b813918412b6603e808305352b4e88d848723a90a7e2099366827f03e485f40179b5e400c16c822107661a9430d833306760a5c14f8017027e03544498f1c959b1a247c64abf8c2e47d2546cba7194e063c63347af89a61ebc8144a7389f637842694a2989f64c042694a279a2e31640b58cd89447045c7708189031e2ed2510c15103523db230ac4210c2a122a50dc04b009a0cc250cc3e3142f1f2c2ab462381161764109841b240a05542b3c7c30f8e1e8c3b58eab087e4864311856689c7138c19a49f9809a0804037499b83523f2c0a992310f8d250e6f0930a910b22144fc48eb91d62d3c684817d184923ae4a1817911d526365138491142d262e24c848f131926264cd89890922262a4fccd3d04622da24f9c5c30b7a39424e7c1550fc927362d4864b0a31271e33e89f2938b34ec6b282ed189d14ae29581609287414462747d38752055c3e949418d120e4c3a44917885e245a49fc559101a1b9249ed28f0d1201a410283051c2d24ee1688349062124c60788160924f19d49a248ef883612644774905a6323c62481cddf1e1523be0a981a91d5a1472475cc2502f62cb2472c17d16950f1630b8221075a078480183c51d3201f414f48df80d63e62469c5d709324b82466c0ad0566486a462c90309a506be35586a91c3505660ac81ae916f14cc07a811091570824102825c912344dc8b140038086000c1f98f228c070e04301449f819a1ad43598891093d1fd634e89048b5b16c42d687f49127151c09148718d0219ba3f2cf5d0b451d9695885a28e83191c32888708e6f168c37e86ff0f8a3fda051c5ed234d0026168830c800f07a43a087370146001c00487648dbf051c8a845a390461bf441186ff0dee) (ReplayFast.packedGroup 6 0x111e9b586210dde250c7798cc501ae12042238ae3103642041cc49438e1e1bbc0da89090d3a250c31084ab26d606d45ec84e109d211dc23e866f0ba20d9c1cc8217128b25241da830a92871c3c37781b50c422f64680842126d6123427c84e908fa38742e88367073242041da830b128a25544a1895e9a0313846e8854e97eb011c0208bf499ef1b5421e47f18dca19e43f84cf38ab637149854ce98d8a4572673c90912e225d44bd8979250625ca21dcbc71856321c5aa843b0fdd331606b934c99131a8c34e871c97b31bac360871e97971b6c7e14b85970a2f641768bca8faf11f43eb8fc32439059e36a906900ee45dc1ca8166973f2e7c3cc4c5b8b9e071c44c4c559a6e18dc4784b9b9736339c0f88cf2851b0a347074c199a9e316a5bed0572216452403a84211ebd18a67248e4f0c512d1e5be8d0085630acc158806e881b2d1c2068c2b02de3062206cb4702f210325a3cc551a1e05ac669422f845e08cc5a34a75961205bc57b434394ea0d0a641d19d086500fe01f8b5496ef2ddc6924c71931626144b58c57074e2592630c98b1875315e4c2897b1876250a622cb5716f618945a88b7798ba05dc5bb498b9316125a61dc971093225ea617c0f102cd2e4e1cf839d04aa0c425bdcb7b1a5102f65c980bc981312444b94bff87060e1c4f542ef85de3312574cae90ba12f765ff8ee882d314bc0b44bc985be00b25dcc07706d2057a5d8c3bd0991257676e84bb1d69248e4ae8953129e248c4a64ba7884a3e8a5cfc5f3048e17425cac42123410bbe1778c3b05d230ba5c9c0cb1a852e465c88b92800f0304003495192a22e540c58c70972b2ec40c48b9e86870d0c53e4b5f979232e40ca8c88969331146048d0e966f08147ac4b3382de05ac62b4b2782da2dda591c9b1137e37244da475b83ea1d6a546c24f23f5288e5468a23031606245ca4a239772065463c4a0d991e47b4663495199062f0c0ca8cb292132ccc484449799c231740b58d24850326b424c89b684eb36c451184971dc109b6140826d04ea357a478c375073d074e0e9893a814f09cc05342f985f23d620a5c7d506f1017e02f86d70e0610f202fc14b0c4223c46a0805f225e1c0c2a28c4902c51ed6643819b178d115e22b8d131906065c659445797ba028c3128ce9032e32e2051ccf7032e329a02fc70b0296151430c846b01461b5c31081b511e2379c29c90771a820b243da847f2266104425a830b129247a402f812788ae01ce89b879880bf049c599805f166e3b8c0398cb68f6b052c16286c10146379c3109077059223c450685450a7206d438584f916a22c8c76985d512a20c2c2438075250a2ccc4ba897912ee25f425d880f0aea1a5c3da8f5092a306d44d88949136e26d4407898b25c90c4e31082c11a5e319a0bec17d06262c9c0bd8c3c82fb33d45a4817d183d23c638782c4884f10842f78464800f04ac003431382ee05e45af4171884e45f20a5c14b02e20b1438786c90d8a1c1c381870b0146455c6f391771e3a44d4310907705924d34230863708060a6c6aa414b82e24514162870f02e2028c36487030e16379c89a82c5029645dc6a6853f0c4210cc5d34171858a1c3c36086c90e0e1c0c38580a30dae05c40c28de70dae0c4c03a88f10a72149405b80b304463912478cde7029618849a6863706ea0e7c3fc8ba68627379c0a586d7062614e42918b2306162544478879908ba44da478c7f90cde49941cf43138dae152c6e8866d22560cd20b8c0a31bce188483b82c9058a1c3c36086c90d8a1c1c38586d70626061404e853f029618849a684f902e2318489080b7016614cc4788025044619b41cf9215052e385c8e743139bce0b140a586c10e061c2c36b912b0625318629f8d6516662d42622cc4516da05b46694c4582de36725bdcc6102ee2dea5abcc4519f92cd659a8b569a5b34b45c64c4596c205dc6224d319a6234424c5d1e90c4a262a6a2c365073d34be4b082a312c909d613a8d4498e70b4470b40a381460b123c8c6d723b910360b98cb6839f239c70b40a3881a1e4499e86c10d761b2436280930dae17b405183cb0892073c82d802d0e1238a23c8c79105890bbe66282ef05d634ba3c8c40d1bce026401286c5242a17b2206c2c50d921b1483b8de70e161b5c310840d088e37dc9a69133250a4204639440d858a1b5c0c282c50e1e1b046f387070e061c2c6a486d70296103429f85390be637f4293854515c61fe4895830b12a1103616286c10d921c1c381870b1a921b5c310840d0be618dc13190cd0396073c3c8440d858a1b2436287070e061c2c206928522a617b2206c6d7081a17b4162440da0ee10346dd850f1656050410b85909b7710348cb4db1944631d26a4c2c50d822c8c38582c50e1e1aec3648d4c86270c2c1894951929a253c4a88955121e25725d1c2511db501c65bb807117f12d465d18d2496673b9c60c816d16652c8e0a08d4891fb309c0be8b508ff31fe447e8b232516302a6d4c9a9070e26fa5b7c9a90352296a59acb3516de05dc62b4b3182f205ec5984d9f86fe26926cec17b168930265aa8175196d22fe59c81771811095e12b8243037e22fa6c8cc871a2e065c65b4281850209b26b3c70b1a992ffe5ff81931a5935964bc897b13063b5c4b84d5d86fe0e345314d55a50a16426a7c17716e905c64c391e90c4a))) (q (q (ReplayFast.packedGroup 6 0x248e54d8aaf12fe2adc4dd82f914791f4e54d8a5f155e25fc4dd83a912451e5e4ac896d02ae26622d0c6af0f9514560388ac889c72b1c5578ac914be1f4c4dd444794be0e9c50542f9820e266a11fc959134e270c4e389d083973c047ef416780461e5a038c0710a8e0be2038c95705f2150c27384e9129e1b5422381670c4210f406f81cb151a138c89f89450a2a08ac128823f072a09a430d85d102c64484484898712a201c2271c94f0e1e0be20e5c62102ce253c27382f912ae150c27086d5088e17bc4a5932b0c6e2f64387870b0b4225140e584e31c5d0be64a781670c420be4124871d0d8a390a17cc167129e1b5431089450d8a19fc70e82f91c8517d695c85f485f3080c17c49578de2253a4aac2870769145680291a90a2917d61b085f50731254e9b58c050739253e310871b1a821c7c35184e91acd252e30d910d13e125166cc913f1d3e14524a1d3770739111e31081670822437483d8421128a17bc2a3894b12861b5423e8e1d174617441b38399088e1c724a6c27d050e17424a5cd991ebe40124a2c62102ce10442ad90dc928719fc28a45f585620ed20b3c5f502cd1bce3799156924705545fe47ef8fde046c0768c0a923326a44d289c113723a744d148fb91f62f046408195196123ee47d8baf031e31ba47dc18b03122e721eac0ed07a917d637885f50a7123b62a1871a919f17ac90f48b581ee408a0b8c4bf1ba1059e0b381710c42150c38e48a391fe0cd22d0c1b517b21c7c22b86ef0b41059e0b888b50d46059c0da862117b21c7c377870b0a8e138422b85a1a27e1b5c9828707191a0c2a0b3c8b502ce10540b8862122ba01a402a85a109c7184c36b86a3087a44fc0da862117b21c7c377894909c624248bd91951145138e89b91ff09c637d4224856c916b05c48d5416782e246ac2a38171116a46ac36b86a3087a44fc0da862117b21c7c68388cf188a059c4c548cf92aa25344ad84951b2d22d60b88621269e05c431085470e39228e45c84568d6f04bc35b423b8bb208ea445c07d12310f5609483d4909b1754971466b808219aa146c07f05191f5e07e8bb88eef1a9462446a7825e301a2c1c66510990b7621482dc86db0db445a45718d0a3e7a272c3ad11d9120636c88fa864b1a9c2c14313919e35aa0b8c6c90c421a740b8850b19ee1c6c36b8bd9060905c6270817120e20c9434e862117b22d4c18985710c421c6c2a390570a1633a42a1898b09010c4e1928b530c422f642858ce909c205c4838869d062613942b8c66f20d22ee2272c54120ae13a42708dd11316261c2b843138e1e0c945a9862117b2142c67484e909ca13840b8869d0a9e2064189906b1c390c4e3878ce920e20c4c6309071229233a44c5870f12a21f5a189cce920e22d4c3108bd90cde0b642a7898b16fa2e544a2417182e20c4c2fac5430c421c6a0b8c50b19d20c942fa81b50cfe0c4c2a084bf02e21a742748c450db2261c3bb807d20d22f2c0af4777988a2d4444589488beb19fc18984bf0db20c942998431085e150c00e89108ae325444a444579796058a189c6210ae2156c0b885f50e1e142c674857110320c940da8c450fae1bbc3bb8b530c422f6434e84f909c213a45e588a3090a248c22b881b0625248e1d18c56914719bc1b0830a8beb1ddc1cf8777088e0e622b8c7770bea15c443fd143074117d60b884f90be91dde310877710fe0e542ad487f8eee18842ad850b19d21ddc1928171036a31142748163036a1c3c2858ce910320c9427c87d704ea12147af8c708faf252c4af894f12a6255c2fc877b8d2639823bbc50b19d205c419284f90eee06d462289871ac91dde1ca85f5836a058c6734171864a18840b892790a8617d20b8c1b5064a18840b8921f0a8e17d62f7871a82e315c419285bf02e21a743108bd923ba0c942858ce90bea188438d81711246012405c90010762228c62a45f5873e1e541ce45718e1e153a216d36f085a0e9453243258a1633a43108509064a32845ec90e9248d138e89b8b9e864b138c192862117b2142c674869d0a1217d41c9857102c6150425545f589c61884192871b0a86450c0b1457191121bbc1c9922102c612fc2128b0522ce119a271c1b51212138c192455b8a8e1c6a271c1b50c42111c38d85430c42151c6628480888f1a7427092b8864b18849b58447064a12ac2a081630c420da45ec8e1c864b111c9b5862117b21a748348325198a01f42a08160864b111c3108bd90d3a0c941ce887f17960da42714325888e4dac3108bd90d3a1bbc192854108421f5c2334325888e123438786ef036a18845ec936b0d3a41a40a7850b19d2142427c837b09c21394274854f1c3a2f2c29882cb22d60e640af846722ce46541e381c90bea250c5bd877b064a3ba45ee85710ab62af41d48a5a8ae31f3c3e587791b4215c45509237148115c61d4842d1d364a5c52e432585960e8c19283b50eee2afc0d48c1916de2af455a857121c91dde6798d0126162b445378a4b06b21ddc91b4d01903e20743bc8db706b229a491b8a2c99e7156c67987cf0f9a1de46db835914d648dc518477b859626c44d28107246e1dec01c494392922614412c96b08f30ea44128358888f4dac0da8621088e1c6c1d0839d08f2151c2554479843618842f9892308f23312491c6210e36150c4848547090313a4385830b1245) (ReplayFast.packedGroup 6 0x11fc321863d06de472c6bb8bf517da356c6bf8d7316da0fcc0fb80a686a3163c2a6811d0cb61c621a7c351069d196e0528689118642ba052c0a5130627ac1c48a3e8b1f04742c68d7d1a1e1c6409b85531af6190c31e8d5b1afe032c20085511ab607dc356862108f611fc85a8bf502b6163a2c6c58d17fe27641c78a628b1b25ac4b08385130512a66be8d0f0aa635ea0e7c4a9094e01ba08ec54d023a369c2a8411d845618840e78d7d1a1e1c6409b85530d5a35ec321863d1ab635fc0658401023915be36c85510cb60ed208ec1f7055e1dcc3cd858d0ade04740ad87291aed1f4e10c802c839f1c642f3854d0db21544215860f2376227c8ca87d31da645ac96980f1099e073c5eb8381071a25aa3e9c3b51a4e345c21689b109f626ca3e5d06325f91e5e07892d28ef71b647474733839a4a3a335c7330cd500560e48014867318c419c475d94b63fbc55d44478c62111a39cc5e71cf51bfe57d816d15b91b8645f8c868c93297c0aa8aae8c7334b45e34271970630e41388b888beb17942e782271946119c25487988b670ea484e8db91ff9145625d864889c70b64271833481af035c39c450b829a3a5a284c1f50eb9138e0a690fd21f6223c76c44478c7217420cdc199033631d220acc691752063c65442b9882a104432241cb8396364211fc23f0322063c5f9423f993e064c5d041cb839606440c48cd8839731d40c68c9e81bf051c951403980721c5411f403981be00e42858509047e072c46e82ba8397111c0e58039057208fa223c0df00e2111c38a8ab6888f037c54b80df047e111c026893312523b344978713261a24d2223c0390a12142c11f82bb0e26037c55584f901be08fc4e1837b15aa2b5c4fa84bb0cf2403c4c3881087373aac8c1423f847e037e06f87150072037c34e839b088e12fc36984e30741111e06f87130a720e6c06f80390a1614242a7860f22860e8412882bb1c1611dc00e42b189763aba06fc39b01be19fc96b839b01be0e4c03886e081bf23b406f41cb8d3a12fc36983a081bf0e6c36d80390a161a74284807106f613e4223824f072210f47e0853901be1c6c28a89091dbe496c2a382b11c5a072c5e3819b09d2321a28ac993133a3aa44cc444790fe0e6e1cd871307361c3c1cd86d700721a74038843d01be0e741cf8fc1049e111c25f891c888f14e40b18cb712121e5a1cdc39b0e2a111a15cc4e3073d0ade15b82b900dd138e1248014888f253c1cd42bb85760af4037439b80e2142434e850b00720e6c33f80df0fa612fc8d78ac91f820b2c4748a5f137625142fa83a90a6a345a1cdc07115360dec0388039158e142c28484e3088e14547ef8a5f10160f8c434937705620e6a223c07106f62b1c28a8fdf14be111c4058da11bc616ca11fc071156d072e11f89ca807300e438980390a86072c03891430dc30dec49141cb80721c3c01c80710dc2072c3898a9a8dc3150c01c41cb80721c4c038837b0395110e1d9908c8397297c4dd8ac7155e055c9a4403990521c5401c86ff09f21dec54b869d097e1b4c4d88a9f12ea28d40d4880d0aad00e6414871503961bfc414837b157a2aec4db8679007229f42a085db15121b8420c8813101636842218a5b0d8b1b0496b44438752110c95b8e77140e3bb455a4039839626dc55d8abd0dfe12fc414869d06f613e421286c514b61b4c9528a3b074225ec50391c3020e0eac3058ab51cee207c3cf89c700711b161d48db502a225ea0e5c9430dfe12fc414869d06f613e40e586c50a821f2c4a586791fbe20543918557035225c47a9897292971b4c36c8a3f0a7e06d421e8ed31082260a3e5c7cb1fbe204c40588150f5236841f1872314a63bac52847cb94c62a3c540848f0aaa0f8c3e546c5928620a437f81cb097e1a741bd84250d8a252c36992a50742470c30589531fbe202c6d08fe31d3628224a9c6ff0d3a12fc36986d9087a06d42128829254a28fc7698983141e041c1d58c250d82254a4a5c37b09f2252c7ef880b102a0f8c3918557035225aa4a5c37b14c62a3c7698983073e1d549548a0e83970dec27c89bf1fbe205439181cb135a15046d689ae83973f7c4058da109f217940e58e9b091a255c4dc49438d3a1bfc25f877b0da629044e086d9036a10f44c281a9020e30ac27491571802302c0cb8c250d02254a3bdc9430dff20a44ae86ff0e2a2a541bd8a9f12b62a1438086c51532256453b46ff90521c54414898b12ba1bfc1bd89b515623f7c4058da11fc63a6c50283c515591bfe414898b12ba0dec4a586ff134e266c38086c515861dec54049a79dba1f1441185a30756283c1e28e9b1585252e4df89a712961b144cd495d95420dec38a895d1565261e3cf89c70999257627c8acb130e19e44ae89c7878e3afa4e1c37b15761bfc4db49a7964626b24cdca8f0dfe26ba4c5c8290e2a253c414498795962acc5488dc90d8a2a0a4afc6e5139a1b8a4adca9512962a7a406c80d1f551fce36786930fe63a6a3bdc5ff0ef525667258e9a92af182c2ca86448d8b1b142f292ac869f0d3c037494f873a232c1cf494b9cd6373c37148298d3a01c438d86f119ee252c1aa81b5153625fc55b88291f8221024a5c07106f613e45648a5f156e26ec7e08a188fa701c43e98ac8928b0dec54d8a5f12fe2adc4dd8a7f07523f040a88a2121f2279c08383971479)) (q (ReplayFast.packedGroup 6 0x19a433291c485db30fc6a882ed1a65142e364850a98031b545ffc0db0fb247fa5fdc5e723ad05360a6920c97f315f49aa4bf580aa22e259fc5e30daa2cfa5a5ce951ae5112608a811300c645621ddc44907752cfe318889181ba2242594c631024d23966438b3902da31d2300c60116522392572cb3f15ca2d2a5f9c5531a112cfe0b7817b167d2f3e5e78179241523964728cfe977f11640328245848a41fa572c1751951220e57283f702de05e460a4245848a2efa138c1791886154c62040319cb200c4138888297e31aac2c846b78db64a62353c6a70d6d2f961398f3097bf091c12d85d0910f221c5624b7199b2251e68b816d16e11fbe5bc816d1a4d1cf639e8043190d1cf66158d27190e00c44a3873d0fdd2ebe2a98c5f02d6338a5c7c5f10bde472a50ac8b9122128266988b4705d62e3a35bca15141204b460043fb8d6e2f7c6ca83fb1b092bd65d78ca694a7294c57a4ae595ca348c1fc8d1a95cb0ff41fb8d1c8d6f0ff45f241318d6e2b940984adb95b634325f6c031006630ca4b6c13712d92dae6868b6b19a104c66818131026a30a25f2c3f707fe36225e6d08517992f7e1fc84011b0d001e0038d5897bb164c6364bd99a1233340b58c4e966328ec1bf8a5a82672cc461181331a192f461fe83f71ae90116022804117a12cc609b812f18a52bd66678d0a95b74af466848fd95ea2be40b68ada82ef05dc59888fc91cb239461040079ad232645f580071a952dae0b68b6a979f303c0b78c20978b32ac2a98cd094371dd40f4827317a105de628817714352ebe0b98c1e840f081c0ea4b6993d62eba52ec2191171294e529816f02f2305a529ccb302e6309a0bbc17716d1291652e8a52943b2ae40748a1c945f291455c49f593ea28ba5e0c04700822f925dcc04500822f3a5d9ccc9188e05ac67f4b87970e05ac5d54baf98a60bb469f4a4d843617c46018a4d0ba12ea61628d268fb3036c9b4907e821b43f46f48145021a1f62574c2070bd717ac5744a1b9a4a1bc46854697858a029a1a9c05700aa0d4c50d44178d2e105a50bc6af142d2e8624a8f08973f12545394b9d98be349c0bb8b78973343dc08984c71ba11ef624a87bc87370e9c1cd92da8ebb40dc3ae8a2a97132bb440f4b83a68e2aba2cdcd5d14560e1c51f43cd8d02166c1e64b8182d62e325b6c14f10612d8e1518a0096c3026c978809c96b3018c08a4b3d99fa331c0b68b60958734149148c4c911f47c40b7817b16791f6619d833521f6223a300cb63236a33fa2bbd0f70865159e48483651dd10f9e01583e688eb426c49d43d38c020f4c3d487d908ea46c42bb408b8bb2084c0aa8ac30836022c2b34b538706278a5a8c2a314052cce1c189de964f176415182110471188e1c186228fe715743f9420ba00a082a591c0fb23b12c762c386288b6b0b347d5880b1d0a204436684bd0b692c1638787fa95c716ac7954add8be609642314ad785b249aa56ad1e506752b469ba88e088e3175c2384acb86920e5c4234ac3897a480255fc69b0d02429a556cc191a412a9e84c8330950317847ee8bbf0c5a2ba252eca5d02de05cc6164a5d983605e465c4a5399aa2ccc6884a4f9a4a2c9c6704a4992121bc43fc42a983ea0aa2523cd39156d290e1ca8f88945f0d0c55b4a219cca440a16ac39d073e0b540e6831085bf089416f81c694330f4c5ac45c78a66170636c85c10b8e10948ff48a39436228a504c6a7142a30a24fac3431516123c53f498b931630924f8c8e10a6505a607f816893d724942a98c3693a301ac03184b2833726fc4d989b5135a3c4c4d24197832e2fcc64f819519b1065e0cd8bb5032e2e824e6c9cd0a0613ec52449cd948613fc523498b97020664605438b934226fc1c589a49157262c65a8d15032e321212ec8ab04ba0c0c1a949cb8daa293460188d19f9e2b8a464c8c909f623424c3c9871a2a261c65a81991789233e4678f6a9387064c0cc8cb6934f0a5486c804d090126762ca935493371a7c7e849339266360a137c94d076907a613781e90ee926662c7871a85e7038c32082f2932f300c8cf49958b8617243224993831606245cc498b993a2c724c3c98719ae062c5f84987831a064c5d947b580ee30ba11fc23f0f6a4a4a227c44f1e9d1b9e33d82cd0dcd25be27d899687d30fa44ca496d825a25b21f4c4ff1321049e06e812707d125b609c8c7a92d304d40948c928e8f25a45fd403d996e349c643887f1a42347c07683b70e8e00f23acc0cd0eb125a65fc8553178d257692c8e1a92b71f944e849598bde49e24abc65d22f1254e212842b0955253e4b78a31070e293a4a5c6bf0d7219ba4a2ca2f12d226741c0896c9287037482f493587ea362a117c553045d02fe49a80cb017e2f7a49accfb01822f12499cbfb0326349a494c12b1909248e6d7896491db4bbc86948bf8c22120244fcd831b02154c68b487f990e348426d8d2690530b3428a480d8bf21df23cdd03d1526140c553475da06e40e44eb47298a0631fa32dc2cd08f1163e249871c85030a044dd456f8d3e4ae2053d185014d0d463388550814f1c6c2a680a711861c6434090ae823b0e3451d40a7814e15343ae871915762af452d89b7075235cc1da856f1dda279455a85dd042617fc71840a78a9a04742c7889b06a21b646be8d0f0aa604dc29885511af6111c23584a108f6) (ReplayFast.packedGroup 6 0x2bd429c853f00821b5c2a1860d14a614946fd84590fb20b147c98f73132a2f444b6813321fa2ba46168781138a2fb45f24045800a0e643ae8353036a23f43fc8b49008a1c7c374891f0e3901160028399036a0d4c3fc8b490eba23f402286e90e220634967854c831b01141a98005073206d45a486e90ff21d7447e85251b9a0454089806b00d200a41e78a80808b00141cc81b506a62d2429c8005073206d41a987f9205e1dfc6f4875d0f021c642a18149000f27340c68c6318f900160038de9008a1b542f8825f000a1c7438587070e0644dc0868c0c800b097c02285f10daa001c0028711184215342a79137022a044c03180f30132464484084a10faa1a146fc425f808a1b54003800507760d4c0da8b490dd214dc08a91c500c61c0c38e854d0a9e308427884210942122c2f886d5224223420f4c0230032008410e890a808b001c6f4800507760d4c0da859b008a1c6436b90830f020c2c0b2c539036a343c6698b6f016f05544da4045800a0eec1a981b50a722d22003c3bb06a606d420687f9000e1b542f88b7d0dd202dc388870b0e0e1c0c02281b506a61fe420681e914a647fc03189f50a8e0cbc1858280816f001c1dd8353036a10343fc85f10daa001438e8c210a6e011622c844b04b24a7a003c3bb06a606d42068539000b001408980f30042009c08a806300d243ac8178de90db20eec1a981b5008a170404c90831b9a166c38f87810e3218348dd830b0a8609040a48bb3000d01160028113098e045403490eb1bd21b641dd8353036a2d2429280450dd2471438185690e3901161a983bb036a2d242928005205e1dfc6f486d90e3e1e0438c91bb0a8a150c05b803186160522002c3bb06a606d42068525170e1b641159083085201142a187190e3a17c46e686e90c4246ec1da859114a600142e4860b0c6618b412f896d172229141ff81f702ca13d427987df235e04c41948bd3006105964b68a4503ee188411586a70616059404c806524962c6442b8e5882cb25b452281f70c4208ac0118bfb163200c2002c1b506a60eec5c380450a861c6438e8dcd0b22294c36c840d0a4a46ec1da86210dd210a484185230456090412c933512da2e44032806321fa04c45cd82af0ee60594174830b130e13cc5e083fd000a00c2174c1b5095e0ba44d24591a09e2cfa022c353077606d45c3840d08521b648418523008a1514385870718323f4c2c88dcd0e22220e25585c793ea294a2c8c1b50b36171c50d8adb17b2294c0a48bcd03322f12022c353077606d45c3840d08521b64841852504561c6438e85510be2373431091bb0c1e1dec1da8c0104b247fc10c904f12da2e448cf90fd14a6122c5cd8bf9026225740228883166200c417488968853149436c8f43058a3e9489f930509ce150c38c871d1b9a46ec99a83b50c1616421ddd36b073a1bac45192cf1146254c1ce86eb0de217c49b58353036a242412a824708521c1c2a383bb0ad910a62f8871d0a9e30848c8873923fe10a40338e070ad9228e4a9839d0dd64dac2a6891f11450eee5ef91370775228e9b5839d0be21c1c0da83530de2242489b8bdf0e061c2c4a986eb0a96305c214806321fa0cbc4514953873a1bac378936b06a606d44f5871d0a861c0c3838545238a24244a98c17092e02544fa49eb873a1bc4375936b06a61c444f591c50cca14cc2158a2e93d70e7438886f122d61bac9b58353036a24241238b3f0ef62da400e8551086214b448849198042044a2b4d1bb076a2a9a0f4c45503d10d4e1a9871d0e1615a21a9c35307323bfc48c85e321b524663c087190ad31c0c87b83530732058c0da8b870e9a45dc07b80fd241d0d4e87b8eff06a615a48c2871e8ad30d4c77f91850bce058c0da8353170e01dc2988eff1112166c3c087190a86151438390571d7a0b1461891610c7a09642b44353873a17c41a986eb0e3a1106381870713110d4e1ce81630a6214bc91088890e221bac1a9874d00ee091c00d873913d50d4e44481630a620e748dd8711076a1bac2f8837b0a5e3bfc91081b51dd210b41a98bf1185e24440418441123130be0a48b9c97e30d4c7a19135058a3e9448890a917e12e6629a8b98970f1fe4293843294372e1c5de41e981ba30bc23e91fe808b30d40678bd902662f440228a1b03d207bc6954bab98d6063c5d54c319ae612a45e6cbcd095d28be3558550831b06440c68c6a939b342464b8189199927164e28d71139a28ba617c45509553036089802911452fa60d485d5127d2f3655c80e9143a0e9453440b781724bc405b49538db2254c5ef8126978342648304bb3a1a2078a5c5cbe9192e06546664b698ef646024f5c9110aa10ba64928bb316d227ac0b782e91979171e06e935b0b8d2bd63fc935b081925b64b68af502de05e46064005808e01040028bc1179a2e2a5cdcb9b03ea30c40f7816b197525b667a8c3d02d6330a4b4c3ff07fa351a494c96d12d224a46814c2d83ea07bc69a457b932a15ec96a4c2983522eb2613c6d9085640925b5c0f10e992d0e038805e8eff2dac3bf817b02de2d0a610c60d0c1e153a60fc6ab066d306e70683e49833094c06d87c923fe2e9c1204c1784b61f245ef8ba723fd30561478800981f183c33184f12106324499a4bcf915a0de25d9cbcf1765302e1b28398980f086c7b941eb83d604ac7644c058cbe))))) (q (q (q (ReplayFast.packedGroup 6 0x2424093926d226e4cac3cc8ba700a6018c22f85d1065e07142a593330916239c1f5866f0992009c7fd8228838b45ac4d388e70452071419d40c384b60e7c37786f100820014171871d0a9a1544215860f0ce214cc93684c714920c041849073021e015445f83b50153485c1b34041800a0104054804900fa07b41c987190186150c8bd88b883db01041a9800481530014054839306a60102054c04104b600141cf8d450e3e1c64061915706d60eec30680ff09c2011411f86b7088e12bc31d889f1ac239041404041800a010484182c509c6030c3788393111602a43fd40c384b60014344839f0e321c0c5e54041800a1a2427883930dde110438e82af000a13c41c986ef0d12110438e825b0082472c1a881628083001427883930dde1bc412d804081531e6c5ce40418c720b14002868908821c7419f816302ce48842a883390a6219c4235860f01064b4c11482d701ee41a413486a70082030c96a9153079218fc1378b1b04c22dec1fd823f043e05240548b7903da19aa1e4d2d50af645544ca40418c72010431086430c7a11ec25180bd16ae2dec55683cf03ee0fd45978f30855f0abc19c433f81fe14bc19f83c889e3096c1cf80050e321c0c36984e38a5e1eea241c6a51c4110ee27b8bf5060910a60a9815114b110564de931913610f969bb8536877713d427786d286cf2cf45b28b7103962394095891b196e2d1465f823100190d4e9bb8162867f183c2a443398f92063217ac19b04f50ba62e785cd048a14ca0d7c5cf0b921aac0d7848b0aa10abe2e485cd0b861e5a156c16d16b909ee0fa82ad1d860cfa130c5cd03fa09ec0e28b4d03c5066e09a819a84b706d412d8005072e019438c425b800a0e5c38c87030f02096c18091da84b700141cb87190e3e18342f3868907221c0c4c48261049e47a436b824711222f7c3c090830536096c17a87df0616289c1578ba71c3a0a02157d08323fe44fc140c9b7134609cc3a34261800a0e5c38c86890e061c7c30685e70722262448483010f02476a12fc0050a46247212dc2d117250916332830482374ddc0c64065923a002e2918538800b00140328245201a091408d80650016001412d8449036a103437482d925e60ddc6e68c070a9a014c47b425b800a01948fe8245848a046c002839500161b6c37586ef0e0e1c0c38591370f32018c87e86db05b21ddc7148e22848b001408d806500160e5436d86eb0dde1bc438e8b29003a0914046883d23220d9c4508df90a99091636d809b24da09141138c21097e0632122d26d00f6308208dc065000a1e0456b408d8a9e05c42a840658016001436d808d00ca174c08d86e903ab1c0c834411b800a002c04680650e3a174c293919b0db6308438886e90a9e15348348c0f177e14da032c00b011a001403291850db60e548e585ef0e3a1bac3838703023501960469185011a1c440058005011a0e5436d836b239646442f1818d00ca153a046c71f03aa002c03b80050f021c64306824522ee018c87e808d0eed09162f38e0b1f0203f402241d58e3e002c1d08245012a096c97b800506d601dc36d919104be075438c860d0e06191435b91c3182e01142118edf22f622e407b84f724b216641f2425f800a0d9489a87190e06138a122c00b20be018c87e800506ca0da403b8719011a1c0c19a41d58672250a046c0f70119062667589ba821b223c8f7400b801637a40ea800503121c74381810d0eed07560c490f08017062400581b50ff24d8c4844189801600140c487110e162b5a0c4c00b031206d45a487f9000a1c6437481d5000a002c16c83770436170c0da87f90e7615346e68113005247ca0f9cae5244906260058005036a1c6437885e314921bac0ea86db0a9a15440c6842b031107566029030833704ac09c8c84831b153474685508147319c0518c788313228402a88b681cf10540738bbb032a31ea073c18b03122e5a005c0050db6002c29380e70dd21bb40c6871d0e061c1c944418d81ce002c37686e90a4e45ec72f8edf000a1b6c6108711232a28542a6413395aa0cd2073d157001706d42bb80050db6002c073871d0e061bbc3758707023741a402286b681cf002c38f4045810a14c40b0400b808a1c4402285e3000a0d941b581b50db6046c76f917b1842153c2a686b708d6200444c84770906136407380f701e2030c556823f0c722ddc1f8800b0e861b8487a843a8237001402285e30a621adc307855100cb1bac96b4045800a0d941b4836b036a1b6c1d0822b0bce1c6430686b7232a14c476f917b02c2229c07380f701e2159c022854b1dee1364439843500ca4d9439682490c7e2ddc0618639047e2c945bd83ff0dc21ddc28586a702363b2439f81f30e62023c5ad40658bce06d45ab82610ac2467c8d18639047e3af413989a2808b0e842f380050db61c6430691950d6e14c40b080f706ca0dac0da92950a8e200411f819a800b00141cc8353036a011409986d5031a07542f78449081a116422586e90e3a1c1c89b879900ca17ac2b641d5831a04cc36a8045000a0e641a981b516c2103438e86ed0e0e49b20c6c1330daa0014022839906a606d42f1818d184249b489b87990892019420686e908b209120c6c5e30732373404e809b00ce01940128023079e075494f41338e3e0014022807507321d741a981b50c4211242068a1b0e32) (q (ReplayFast.packedGroup 6 0x8be1c086e681170e0c045421f8c0e0e6a105c5032605082610d85f4801b04a400641bf8cca06fa0f7c641041507b629a895883ab175c3f041c183820bc20e2c04d04ad00360c8800c838316bc2d64003825a000a0dfc4c709c906be641840c832f149c76f418d800a259a0b2cda9129105261049044823718fc38d410b80b2014c25640e990f623a206dc7132141030e1d58948817b016402984b480ff2e3c37a4065800a010403f80090d121b5c032407f95de010400480050d12019683987df18e500c607b874c80130104002800900ca01fc01882d3201500c6004806500fe0014020860d0dae00c406d80bd266a10342f2913721a6092c1208c1908461a8c03d88e7251d00c603286d70012420c03f800500821c4417187030e160c2c6d480310a860592018c2c5006235c46ac8cd119322b6c48d800f1ad101fe002804100fe1b5c34487030e1641a4369852f01f501fe03b86d70d1207540af407b80360154087406580ca010403d86d50db214e4054407b8012001403f807b017a16f42e4811b184102f606d87d9266901fe0049083000a1a2403d80bd01860b449bb807e817b420c002854d0aa2149430780bd25aa1c642f1853524da25747aa40c38c6202f606e8455266902a653a8afa80cb002403286db21060014169868900f6466c293854d00ff153c29b8df908964b5203dc041000a1a240614065801201dc02080051dfe058c0af801b26ee1a5a004c04100ca1c4430686d7001202a45a485390a7e14942a185e523160b143bf870b00610196004804101521fe400287190c66190c31f863b00ca4824169837306ee09f490b86d50d120c14169837306ee1a2414281af0ac9019602080a9000a1a2438c8b4900121b5431d86330ff20b446f5877f00ca01ec08580bc80f714949bb918b00610196168922d061a0194292807a80cb174411e894d038208a490b910480130104054800500120b4c1b9870b001202a4020800505a61a245a486db1bd61dfc1bb80050d1201942a6854f0a6e399447b4065a6ee1e6c3fd4009808202a45a4800500121c440324009808202a43fc800900fe03a438c86d50217003c355854c81d3001405ed0ab0a9901fe385804101521fe438c86d5245a001434480a900821c6436a80090ff20b446f5807b85a21a242a6854f076a1aac60f8df903ba00ec21d400980120104054825f1691002602080a9169214943fc80050e32178c05e807f223a043c3bf81450db24ddc0048331006206fc03d407f808202a4002868916921b643fc82d71bd61dfc0858027017a1c642f18525021a4ddc018807b0606097401880410aa2052423f800701d201fc4f740e9957203a45998a6880f7071419891b30c2201ea05ec04101521fe4002818d021e051488e9377015201040f980050e32178c086862105c60ce405e83b4831b01040548b49000a1a2429186d9228e065c00282d700820c3405486890db237ac01087190bc64ddc0c68041021a07cc310800505c64c8405ec269051e02f417a4197808246cc1da40a9832e02a43889156838b388400483310d524aaa054c1970152010429380050d1203ec77f854d01fe40c20cbc0050d12010406184330152441c24140fb82c6417471240a9815203c407d88890a4e30843f585e30bca14f207dc041000a1a2438580c38e921c62054c041000a10cc5c38eff1842212444480050d1217843f580ff228d01fe117888480f70a342e84041836a0102039c6ab1fa213bc710404184b6010436a875e8083096c002804100e6012403a807b00fe1c0c38580a914921c4483980fa81531a241cf88f105a622b203fc07b04b601cc03a8041000a1c641c986ef14920c0417d8309000a1c7403a8719149201fc83990aa80ff41cc054407b80e6012412d800500f61c0c385807f0de20e7c36988e10a7101fe002807b0e06010412d807300ea242417d830906021c2c171907300fe1c4407d407f80ea2424839839f11e240042e1879306cd01ee12d807300ea010400286890e321c7437886ef149201242a68551067210ac03f82e9117e40ea039c04104b60014344807300f60b4c1c983bb1c3a37e43c08719265a0dd43818543044e22b429c843b00b2015c02980552282242203dc00505a2096c1cf807b0e221c2c020800500e61c0c38386ef0de21a2470e8df910e613bc18584af01f6049c99591371ac21e640318305092e030c17f81c481f71bc434482e314920c0418483051b320d9a03dc00504b601cc1cf86f10dde1c7407d8b29008201ec0cb40c3892e2b0c0fa80c2832f1a2400e854f1842065c89b8df907ba239a03dc4bf00f5065e2a78c21107a49b207dc25b073e1bbc0398041000a292418082fb061241cc002871d215602a634483b526ee1aac60f87b30a9e389c026828b121501ce020825b000a01cc1c987810e321c0c369800b058a1b4c1c98375044e170c169871920024cb438f860d0d1202a459488ed24da301c32285f500ce014c0318305120e49648eb8563092e47a407d83c104da065c0e28a1c81531a24171890906020c2483980a9060907165d780c303de33ba061c6a7175e21fc39e407b9ba201ea039c25b073e1bbc3788041000a1a2417180c30e0e1c0c3858711038a0c041849073060a018c6cc807306cd071612d839f01861c2c38187070dde1bc402080050d12) (ReplayFast.packedGroup 6 0x15402981b300360064024804b06163dd402281970222009c69e91030e0e116a00ec05300b200240268edf0a4e0074259847d096a015400d81b30032007c8e187990215013600488e900aa014c0d980490096002438d871d0cfe01ec51186e1003e013402789510c4a2d7c35c86c705b20cda03dc0551076014c0d9804900960c2c00f86db0012006c02b82c9058e290c90482870222092c524404f803e00240298059096611f423b80bd1c9a17bc40d887a803f068402a883b00a606cc024804b003600640af830b00121c2c6df801f013219c200fc01b0032057c02a805303660124025830b0e1600240d08dbf00f6007c027407b80aa20ec02981b30092012c0ca818f02de264a027c00921e1007e02a883b00a606cc024804b003600640af830b0e1600240d08dbf0ce2015402981b30092012c00d801902be0c2c38581a10012117400f8a2312aa300438d401f803600640af804b00aa014c0d9804906161c2c15083b50096015441d80530366006c00c815f00920684004805920f2254402b914106161c2c6df85e3009e01342f58b95243615449af9199003e14d460e807b0362180c2b98a44836320ec48a88b1100e244a0d0c05500a606cc024804b003600640af82748217043c013c83b00360064484815f10760124025890908660d9411f400990fa006c00c802702c220ec0258009004e14c429386d908da042c0d085e1009e42d43738621003a219c2fa848d0d2617fc2a8864309f2007a0d0c10b009e20ec0258009216a009c29885270db211b40a786e700360064024892f12021a4c0af89b71cca4a9411f890d0aa2223425781a10d3a007c0508179087a2e32085c4350db2009c293853108da06c42f0804f1076012c00490b50dce006c00c815f0216219c6d386930bfe3e0c42745e1804e1b9c00d80190092012c11f815f003a0dbc223446d8dce23e2013c83b0096002423682d910760154029801b004e04442f08377180e1fe22f0c46d0d3e185c02a801b1076009c088804d05b2012c19b80490bc21b9c0d886dd06f60d8c1d085e710ba284c31888a9020e2482318c8e30bfe1a4c37381b10e4a1b2446a801f067111b60d886dd08da18c434d86e88c6311b437381b10dba0124025830b076a18c41cf446d9076012c23680088dd3178437381b110760154029805700b221bc433885510d617fc1c386e910a218c43ff884e8dd320ec37d886288db1784013883b00aa006c0888019081a1fe48848a5300b2014c02b91410c62288437381b1009222bc1c38a1b08da21bc43388531d3a2142236c83b0092012c2f18c2908da2432373c83b00aa014c02581b30e260022370c83b035223720c7c04d0092012c0ca8c65031e2e920cac04d0092012c0ca469b804e0e720d8c1b111e51a5e30685d08ce3043c3fc41b18e2a014c41d805503620192335c39506ed16862d085548c87378437c419598ee2edc0ca8ca48c831a347dc4631842e0ad43088eee8c5f0ec49b989f32541185e16c88088c0724dc24a892e8beb21a4732885e8bd71a6c5bf4027809a012c34f8349004d178e0278049009623ea2f0c04f009a182c81f429d8bb60a7484345bd8bf64b1a2d7c4bf0db21a7443845ad81fa2f240af45998dda1bbc219426b92e226044bb826b12f115f6210857c8b231a24473866e8afb17cc2e8457b8be6174410e8a5c8aef4c644b745718cfa489a27ac59b09ea260a2b6c60d1bf513d62cd84f50ad1120e30280a1090515ae10b82b52366415c75d45698b36259a2b2c7c31042312c28c45618d564d744884521930a25e4290896a807744dc01d410b8216007229eca5b0a422af2222c393237e17c47ba92091dbe0db2209c395118642ca1efc1bf21650c9634491431f5d0786294816083bf06d403241b78d563a940f081b70c2e077c11183df064a23fc0908ffa8233104c03184450c5e274408c8f4e8a170ff483e44b580a6016425a801c893f44fc01c8de681bf037c01c86de88131bcc24f43e788122fe42be83e68a0711fc06b43bf804a0efc69e44f5870225aa0f4c5e703d113c60aa89cf0b46194432c87c5235a16e42d8872e89cb055441844e1808235f221dc6890d0e22ec1d1843a895f09d41b28c9a895b260c251c38112cd0e9e1d38984893b187430b8314886f3ea420e87bf0ed9092e5ff87d904950ede1f88437093a0eda24fc52708ae1a64248c69d0a990bde43886810ad6435c92a82f7166d120e23987a9262511ee21e8e1688bf138402f44558d3a46ba220c4fb084510ee0a78bfc87c70ea41c083e30c06202c40e8dbc88471f1439187b91062155c2aa87591d210fee168928e855f148c15743eb8c6617421eec1c90ae10f3e10e87d2879307ec821439b8f76115a1c7c5e71c150e3634e88b90da50dae72f917b23e50d9e6d78a0a86a71a7c8e2435183ea3e6c1a0433f930e1f6c455433b9e6e18fc3ca430d8d120b4c5e7430382a6146a17ac7fd093d0bc620c882b09221e843d2847285d3191c6d942d78c224b62157c6d913350a360898115005201ac1e7428b8ff2452450d4285885202de05b89a885031784322427d93420e3c4df402785a20cda009c027002509b62fc931712710986195921b0769097e5a889e084bb25241d4896a84b73f8c12bce9b12ca0f144be4253937e0e344d2424b84a647ea120c3a914a9))) (q (q (ReplayFast.packedGroup 6 0x1c441189650eae4a5c60d84f7022e067c5eb865b12d5017605591bd0c4210d401e815f0be21b540da80050a9e154433f869f0a6a10948b584bf02e21154957906904121f5c03892d323be119c42189d101c6044402e85630cb21f2c2f1849d09ed02ae3108435007a1414101854f02be0ed42f886d50a6a109400292971bfa163c8c0867f0d3e41a43a68843093e02ac2a842038a0a0ed42f88621040614d42c78435040614d401e92970be2141436a85510d5601c437580aa840710d401e82030175141631083950a0a19fc38e42038746080c9854505886a00f4957854e84072074734897312ea3b744bc415f872e0b4438e83491e5d02ee2bb8535007a080c2b0916b0be2109460d8289130a188436a81b5000a460433f869f092641a43a6815f25a649e4233861f10862744071826901763ccc02e8aad16ae158c5bd849f07ea07dc4e0916b084a306c0da918120d21d34556804704562af447a8aa10eea06a42828d268aef00f42a745618c420e5410d82d906ee36bc30f8e4d238646fc02a90b30e39080e01e82030a9e26143108561252e109429a81b523023cd4002867f1486299c4fd8b6f13560ed4216901c840700f410186211482158635486d50d120e5c16885eb0e3a41cc0c28e27060a003c94787330d06274419b8563005a15e456e4203807a080a1f4c2e30009080e4c2837f157a270454881a90a9e1d5494b8a10815710948b584bf18360c9c27b403d807a02ac1018abc85bb0ed47f94203930a270436a9081036a18840d4871d0d3e080c1da842d0ce20b741bd934285bb19fc36a92af1a1247140b1817284071a7c33f84210daa42042f8839504360b641bb90b3255e053c8bd84b70f7601bc0498a4d04ca40148d482031c3e007c79390cb078e2acc28d87c10f3e29045a78aa0858f1fec2bb83e8815700f421086d521021884055871d05b20e5410d8377029e46f431085f10daa19fc34f92af20d205840498a4d04ca40148d482031c3e007c2f590cb078e42cc25b83a3058e12dc1d187e526162a5440f879f169e28e2163c7e512f102ae01e84210daa420431091ab0cfe1a7c0da83b50bc619c4318896512923f8c30b837b1f124abc1638163069a1b2405582470ac202c406a8c030a9a1f7c243845b09ed0b1e34f86d521020ed433f8e29036a3e2495781630156158416383cf07960b742a642c788421b5484085f103560b1a2b0d08308b20c2c895854d09de0b742b042c784ca098c10181fb058e412c86583cb036102ae36a90810be2024c09d821d015609944e58203234919c634f8aca8c6306d434f867f0daa18c429a8b990cb345ac7748093036219bc263815f144d18c60da869f0cfe1b540b18631238a2f640b98bd706fe2dba0b9ccad02e63092318c69f0cfe1b5437891c502c6289a317c6cf130225ac4b3897912ea1a3433a88288c2f20746db896b0fee259a301d0690e99091e3ce830a82031874466403d92e246ac34f867f14fa11ac31085f10daa180c29b82891332290c8e28163036a24245469149048e0954303861d1ebe486c92087b3112247fc1958049092e019c24f827502022ebc8cb8e110079181e1da85e3144d180e53b8971235629f454186031466041c33e87af0a8229e2301c6d50512148c4cd45f5843248422f5cf270e3901260248f5e85431f743d185d7087e18ac04482a11fa9179603784b08bc710b457089c0861f0b4434480ef061e0cba2d0c54d0a9e13cc96a44b18d563f4217ac4bb0d1a4c6425886750d5e285c2d088bd11820bd22f0c5c90e1238922d6c3b115a116467f3865907523eb22bdc41b093210e22b9c60d071d147e3878004888b1a24222450787562722264c3fd08023632133c0390283050413344b58c0e411a259c21b072a46e2240d09b1e4d042e352891d075e403408584e288ef389c79d4137826e141a004c0090b5911b6004859088b700242bd443b801210ea0dbc009036d0f7e00483de8827002420943cf80120f3a1c6c009071907be00481ee877b00244f8434f80120d3a053c009014d073e00481ce856f002415b42bb80120aea1b8c00923a50db60048c5a868b0024596430d80121fd2164c00910b1021e00480868587002428f401180120042143c009122d08260048910837f002473341b38012242a0d8c00911fd06860048686832f00242404195801223da0c7c009037d0576004815c8267002447340d980120362085c00910c903a600488d8817b00244614099801222ea03dc00906e101be00488b880b300241b64057801222b202ac009114d014e00488a4809f0024450404d80122272025c009113501260048898805b002444a4027801200b200fc00900dd007600486d70e161c0c36985e511c200747ba87110d12183400f8e2500920dd200fc0090da60b4c34482250442009c29c83bd099238a407c8347068a04cc0e7801f26624962024c6b720d2476200ec0090da6183436b801d0619009e29c8208803f301c31b401d898646540b0401b89fe1a4421140199062147420d8a7880132174004805500a6006c00c80490096015c02c81b3003e00743178027096611f423b80bd0a8a39340b082c301d2288a013c01f003a015402981b300360064024804b009a1e64027830b1dbe14bc0cb802702221c0c369404f8e160072026c01d0e16007c10d801d0db6) (ReplayFast.packedGroup 6 0x4a402180b319c202341f883f719ba336c275840281672bdc20880d680b731d466081f1168a32dc0628129008600bc00080b319c23c3413481e70ec21c9c1f6805a816706f40f883fd011b075c42282691c5a331a000cb45196e031463a846b0002121c66e403f85e6246401f405b95ee035a01fc2f3022600d401f8cdb22be0bcc0148af700b6122408a828d00d618dc703405b811a0bca01fc03522be338465b803f19c6154c1798b45018a41cc63a805b011b2d64059405b88d6121c66e84db076d00fe01a8b4915ee0bcc21e86bb008100d6179845116924d5c22886ff16920bcc06f804101da00fc26c84511692010402d80df16ca03343f7813905e61bfc83984430086293c046812d09ee076460284bf048a0c249af806b088a11ac46781f1089e453c01a878b0a162d52046c48709da4d7c2999121050e018c89e403f88a22d24020805b01be03343f782f30dfe41cc22180ed1c3e01ac0319121007e136c569812c807f2d9401f81110a663dac467870b01190446385854c807f293c2278461006a00fc53c40ed8a0601ac70f40df88a22d2402d866500821c3434e85510a9a121429940cd88a21bfc1798147087a0eb422882f30b06016c37f843d0cba0c9c2218b65019a13643869118819b293c5a480df089e118437f843d006a00fc2738a78806b0fdc01a812b01da010c5a480cd07aa07ac3a182ad02221caa096cd2102da2dd207ac063060903ce0a3851280b70bcc83980f501e60bcc22886ff0396110c07681490fde04b40a6805b16ca21b43a2878706821ab4020405b828a0c040ff805a829b1bfc0f2811116ca0514180805b80b60c1c799414981e603d422886ff05e610f435d8149060205320a4c0f301ea114417986ff0886251c0a48b3d16ca246c171902e829307f414182bf04a24692088c1f103ea11144138b3c81eb0bcc4cf8b4881e70bcc4cf82f301e62d241808b65061211140f882e320e6072c1f4844281e70bcc6f480f3028a0cc2079c2f31bd2114437f811101ea03cc0a48331219243f20a4c2f301e603d401084510dfe2d246f480b30162187419890c90292400c917829688a3267c17942ad855a33c2227cd1f02da2dca222ccef02da2d6a221cb3902da321a1f4c0ed02563d8a179c1b5121104f609e8468826b101c28740cb83ea04d4065875b1c561d2c161c6ad07d107be0f782c305e6420486f440b881611448989160875b104499f850e85f7022493a8d7283a7199c17d8f3282e705cc0b781791825047608e8aba82bf057c3fd8713156d057e0e98543155617540af83ac887f0d2403943ad8a8e2a220e9cb051575057622180ef03a5005e00b81dd0c361a941d690031b5e088416c86db07421a2448e844302ba41a48918e5f004e366456c44399a5e25fa174c81310420ba43f14427884e10d429f84271306109c4b98c09086a188425589750d9a10642fd85d70c423d1c58788130f461f742dd882b087e189c315822d078e161438f85ed12c1109e4b98c09084e25ec20c85fb08721f447858974884f109c4c0443ba17225d221bc4bf0fbe13da213c67f12e610642fd8c090e1e261421c8427104225ac74d84b512fa461c4b2442790421594783897925ae25da11cc5ef0daa10842ec837b0de2109c0448239164e083c7c38964878b1af4007439b85a610ea199c6191ce50c361cb85f1088a17840dfd1c3037d0c0e36888b2841b12ec5a741db8cfe14dc52141d783b61d9c38b410ba0621aac25b924d013101b6036810b0e222a82085c09f00da0e4c38a8689152a042c3e288230b460e8c8e38e25032a2b3c98d410b93622a5404f806d0d122a5c38a810b096e19440eb815321c614742d886f910461c8c2ab90310f35075e54a809f021612dc25e868920622642085c30312e901b60368a9a813f01b454d89750e2a0012036c069072a46dc03485f1072a18842c7803d0a6d01a6034806d0726042a036c9750a3e01a6550809f152a0c3431089750bd21a1436a82d900d2127c0368a9d13be26c450086a90d1a17640a98211075619bc6cd8629096e075c2c2843722722a12036c49f153a277c4d88a0115321a342ec83ab163901a616c9003075a0f148bd806d00d239b410683311e9a0cca186c975013e0c340da867f0c421b5434f9003238a0b0424f91e90de225b2186ca97152a2a840ea8a77013e17e42f4867f0daa0c343e288230b461be474d83a30d1641a48bd905d02c2433c016807700fa37041b4839b0a0a1194227854e8a0b1b542268df90a9e185440d8507143d0c3654a814f0cfe146c25b90ae84ef1f0c4108e570a3507562fc841b0af6159204fca9523562a841c98621152e0b4c04f814f101a07541d1909b0bd5075636a87e5096e21c434e8a92813f17e41c982d30d120c341b983770746083c2e485cf04424c2c24f882103aa1dbc3ee8a77093e17e44ef8a01152617648c4827704763d2c315809f03ae1614542848d23ea405c245449f96c6277a24ec6d507260b4c94744678842206a140c0f712ad08262cb828084071264481415f90c22a5a071c2d108a902ee33992ec8157054c4184071a6123e7202ec4990d1d00f621a803d00ba01c429a808c80e310d42bb405d815646f40b185f10c4210d401e80bb0a6a163c1bd852f084a053c02e80ab237a057c12e89490aa2488498586170d56)) (q (ReplayFast.packedGroup 6 0x19e402d8425002a1b6c06289af0a8226cc25c84fb03d61a5425081fd03fe4c443db83c709ba4a441e8908325a903164db80b5138226fc02d8015136211ac2a884bf129203148e180cb1fbe3f1c12940cb8c0a26fc33c885b10ae204c408880b0fba1de46d08e9b0df226e4329868b0c161b4c4dd89a504a6175424a92fb0b7a20cc49f85010195031602d8015016a11ac2a881b5129212fc4e08605137e26c433c89a104fa3ed4286880b0d1636843698e6f134a0e8416c83a3020e1fb426f926b0b6e174c5c340b580b6109400a89b7136215144d780b5137e150c4d9890f1376183400e838f134a26846e188110f3e04144a440b5802a016c2f785350e1e2524566800480b700544d880c501d6016c14189b1002a0314075805b136a3b743e28815016a26fc7ce8713137502d64d88015018a03ac387805b936a153c4e084bb00b626fc7b0869313721c0438d405b938219fc05a86931372065402d40b58bde119c38a89bb134625244e086af0fc61da43f3881d1cd2146c28c814f0b7216a425989a119d608ec2c29253039202d40ba823681d703144d889b5097626dc00a89bd082a19d407589c11ef21a3435789bf0f5a1ff426692df1d4503ae4de89b7051a26ec00e81b6818b26c44da89b7002a26cc27d80c5137603ac4de82c50f7a26bc2a683330e3e43c438185ef08ce0b046758d630de200fc4a486d3000903ae4dd854d264e26bc4db89b5136613ec25d8355066626842ec870f137e19e47ce8f41101e15d4408880b0f9a1e7c742855509a249446d2849b025e03ac20f8158818b26c44d989b5018a1c544df86791b561c4c4e040c5936e26d44d989b109f612ec00a89bd0cea03144d784210c1e0e3c4d0854d003a1c444df838b1e823ed42ee8b0b003605ac3f840c593661a444db89b509f63b7450c87c10f8a26e4411933b13821a84583401582aa26ec00a871303be252200ac155137626c44e0816d031626fc00a89b509763d844078f790d2620744de89b90e6e3bb40624015937e26a44a4816523d620443bc9377134a1c641668015246d062e4e089bb03161c549bb81b7800a25220c5c9b7086a26d425d89bb1352252406b84f10a3603143e288231d3626e438a8e7f05ea26f20b6c9b1136e26cc4e0869502aa26ec0b689bf0cf207f498889c7034505b64e0869502aa26ec4d489b10e2a05b440f85a51d36268c93b89b882db26f44db8695097249ca0aac9b7136218840aa89c10bf205b44d9869510ee134c4df8821103e17bc3b5879f0f6e37941e8818b136a109429a858f06f625240828a73134a123414481ed134202245be8b2713462e7c8d089ae831726cc4e0851701ae1df20b6c155138217e44d489b1036e269433e82cd02da26d425d80430fe60a4c32789b9137e00f44d085d904260df4181821f135e39fc4d1416d82aa18840c5816d137d062e4d88155036e18842f785350316163a0dbc1b726ee26d20dbc9c10bf226a428b84bb052626fc4a480d7139e09dc28d83a3018a1f743e2803d1046268474d85d9036d0a4e2fc85d505d21d8c7b087dd0746031434981b7836e26e20aac9b102aa0a4c4df8f9d10163a142a189b509763adc1414293936205542a189b5136e1c3c4de828da1720a0e2a389ae82ab26a44db89b300be13ec1418293129206d40aa89b50a6a0a341448d9e82ab252427d89a90a2e13940aa81630f8232d43cf8105134a1c3c1cb89bd211e3342149c283136e26cc27d805f135226844a48383051a035c0b18aea851b252429a870f09c10a0e4db89b3137e3e7448789af10163a142a289b504e7035c418423184621c444e04231935e26dc4d887290e2a26f20ffc811103e3d9a0d1c9c1137e26dc4628f691376068c032894883fb1eb43cf8da110223d9a0f5c9c1137e23144dd408184460204149829a83cf49e48bd837083cb14fc05341d98dae1a5a047c0c704e61dc404741d795a21b4a00dc01b1029074e109838502ae37bc496835d0f8a193440a83ee837b055c8098def10163a1449641ab8e6e20746db85a30f8a16420c5c03d073105ce22085a282db1b7438d414d929a0b020a4c3b51dd104e6344914718e504ce31d894c825b1b6421b412b84be2a92094c5fb05e103ce0b98bd881db159c21940df91124b4a06bc28517c1035632f8244819b19840e940c58dee178a05bd27f0a3d00ee8ca803a816719a422d408d870e128a03dc3f30991016e36a81aa80871b4428a403f8cbe19b4332807b06e614a43dd403580022bdc57381b515f6062c36c86db016d00be099846d0e6601ba006c3b9077d0006000800d21061b6c36c8284801b000457b908280030bcc4cf803505e641cc63a8b45196e2d2401f82e306120c0465f8ccb00b600040598b3d0462003466c82911e1a33840f880c50252010c0178af7224e0ff4671808d087902ce1418e2c8003016c01a82f3169200fc1808ccb061232fc0f882e3196e2bdc8398c75168a11fc670800119c610f40468cc701aa07f414186a9222902360f880c50252010c0178231224e00341f883ff19b23374672829109d60f9a02dc03505e62d2401f830119960c2465f82e3168a32dc57b907318ea04a40218cc100b6338c21e808d016611fc67040b381660fb41f883f719ba336c27583b9227603ca059c1f1018a00bc893408d837a31d40f88cb7018a) (ReplayFast.packedGroup 6 0x1bbc91a85e30291037e171867f0daa1a748e282e30cfe1c540d3869d03b615040da80df02e227d4255849681bf0b8c0d1867f0e2a06040d3869d08aa076c2a0916b097e00540d481b50daa41a4004874d086201f421986ef073200e406f81f11dd208fc2f187df06521f2c14a82b3049207bc42189f519d907c634e867f0daa0ed41938317160213dc9918fae83b706d436a86f1238a3bfc0ed41a785c6060433f81a325ae069a0edc5350a82220a0d3c015035206d438a867f0daa069c08481db0d3e154421581f1077a10341d186ef103605348f4812b041a3e149a8420d893e2a6a0f8c1b509c62f2c03f843283b719fc36a91c521ee199488b41098de219fc08441a79486149c25941818e2a068c55b82a903020e244f2841303461c5455b81810712279401e81db055106060d18715156e0aa455e85f911ae236c00a8043046a2aac0a9806d0cfa041c7e484bb1c6a1f043e386530f3e1de43a8820d09a220cc91b818107f207c40d38ec6846b0ac454b81a3157a2ad41718e9b10421c5455b82a90bf219fc36a81070d3e0f7c85791c5140e0b0c4f28d390582084411a8c3c8563068c38a8ab7157a17e41588aa30d2a1be440f879f152e19f408382be8587290c29484b2857f17a45ee83c709a90ac60d18715156e0aa4156c67f25ad0aa655e82e3002a2cc452d82cd02a211e214ecad1215d068e02182e30e1e03ae002898080871ab43fd8043058603ac0d182578a86151c4bc843b12e5068e075804300be0b0c4bb81a304ae25c42a2842684af1a4427f80eb0586010c29a854516262c544b98975174212e457687ce83470b0c4bb80430d5a0b8c35280eb0cee09ac2f789790d2213fc36a84230f7a20144b986b30c3210842c285870ba21a144be89750b02062c10d80d681d70b0c4bf871100850206040802680871ab41718005130a005402180eb0d5a0b8c00289610b6625aa075c6ad05c60014021825d1ffa20746db881f0f3e03ac4b582cd0d5a0b8c33b862f12ea068c1bd82eb04ae14d46e3897112ee1ca414e42578d0a3e220d1c5f10d1a414c82a835706b2259425b820f029e48d44b9872925a225c2021c6ad05c6001402140eb8d5a0b8c002868d034609740758ffc834700543468975124e1ff46d082568087010c4bc81a312ee1a1496b429d8a8225ca0d1c68d002a095c40f86ad0d9e068c38e42579fd2095a0d1c97509724c647f5897d0aba2bb2021c51700da1a3433b8c592632010c17281a30b620ac214dc333150d027e04f8a3506fe295214bc4bb1fce0052149c42712e108d62ec837b0ed61f741ee8234851b295c4f08dcb12ed0a0e9bb8aae84fb12448e24277948617a4943836a84a700540d48aaa81173b74045423b861a1c7211bc1531e5620c201bc6e30dca192c32685ab006e0d72118c6ab235d08b630d8e40843f2d1c10f83130c4a35b40c88c94843f322c0c88d50841708fc00a41ff85a624aa0fec703060907e68e1917b068907de0008bc683c341a40f086d283db037c1b791950a5617420f5c6bb03931b2423d41c1a63206de33a868d008612ec62c82cb0d5e0cf470b87ad2475068e33b868d0d9e12ec8768b890caa195c0e0418b9062103c3e04187851210340c38b48818f031c11982a882eb10c4013403b8c3a00ea0b7c4ab1a4505b631686350ba105ae16986890db60dcc291870d0cdd05960da80a682b31eec1bb41558db606cc09bc227004d04be344863d25f9042605e90ae820b051c05340eb903e1ec44938974819712ec35787fd0f5a19d498c8c591d46010c26881f9059a0b3c08440c187a62ad2045c5d5083a17ec42684950b7a4ba4239846f0aaa15640fb80c107ea04da02dc2d902c5005605a808b0e26032c4dc805b137e00544d689b113824c1c7a340cb816a022c00a90b522a63afa05ac0b5011626c44db80cb09f626cc34e84f900b626fc4dd8f9d10163a1400a859310321c6c4d786d7250a3b748a983db136a3ae417b40b5936226dc06584fb1366016c4dd80b50ab626ba065c9b100b626fc4db89bb1f3a20543918015135a12642aa40b5936e00544d689b100b626fc7ce88130fba26e42fb92bb11a616143d1808b0bb61b3414e84191bba48e41e3822d0bda2682045c9b71362016c4df8679002a26b420a808b1ea626ba045c08b016a151c4d940b5811600544d6805b137e26f4538880b1d0a3bd42a289b4811700544d6805b137e26f44d886791382068c3468e3713663d844d785411369016e4db81b5002a26b44d8894900b6022c4e080cb018a26ec10589bd26ee02d2065c08b138206d400a89ad136225244d98a291376031638a80648117016c0628543011503164a48015135a26c44da853720221c4414489a91376188c4d0408b80b6252400a89ad136603144da853720221c4414489a91376022c4d040c5936226cc27d81b5002a26b44a48545135e08c424789bb0956017c6918d930a4e337c0b78d7880b72524002870f1292001433f89b1134a041c0da86d5138202d406289b30d3a471402d40c5800a2694083867d0f5e1c544dd40b5802a26b44da871503aa26ea02dc015135a15044d78231091e12ac62e85270de2294a00ac9b1136e005402d8425016a270406285ef0a6a252456689a50cfa041c002867f0e2a26ec3d7849313663a2c22a40c5936e02d44e089bf1362)))) (q (q (q (ReplayFast.packedGroup 6 0x10942f78015007e0b143cd85510e161c0c3838989032e0cfa066c167018700fc21285350e1e46040a785ef09261c5433f801500d203344b3897f130a030c0c040cd82e214d48b585ef092600fc212870f230206d438a867f00fe1b542a8852f08aa1a7401c80fd0fae079c4e880cd1dd23f440f88c0a82e314d42f78069007e2b344b380050e1e0ab42a84169a6ee001203fc17100fe068c09b407f82e201fc1d1803f0a86061c296852302d21c3c37787070ff60b140cb80150f3606d419f41878e1e01fc0208069123a259a0b8c07f072605c4020810282e30e8c0b8407f874601fc240807f0d12061c293852f123a1d220c3c1b500fe1a2495783a31f6206340c38523123a068e01f884a831b01fc34492af007e09741498985030b1c444bf407f82ce00fc03f8dcd02061c5425581b50b8e051633f86d506a504ce5a4840d1f122d8203fc527020600140da867f00fe43dc5c3410380d2259a05fcb3112f502f60348bd6810701a4520403f81061bc40418527017a00fc08181b50a8a15040c280bf1f62063c1d18981130a25d44bb92071ff902fe05e80830a8200fc2a28069085606340878125028a0b1483981b50daa063c4a482c711561bb438e83b5026630543108269017d06360c28689017a020c2a082c5007e41cc0da854500d210ac36a8e27031e252416388ab0dda1c741da8133064230543108269125202fe0738a23017e09ea0c2c0bd02cf01a40c640bd807e1b5433f835306923f6401f82fd01061c5421581a3021e14d446f806b20e606142a0867f0a8a1b5455f81a70d72252c1e080bd02cd069e0c2868283471b54263899a830b00fc084c6d5030900fe01f81090a820b12084c541036a04245be8b87034601a479389668347020c0848b7d036a01a436a81a312ce25241638c730d12149c29187df228e22aa0d1c1b5170d04260da8545007e04240c7c0650e39042604181b500d21b544b38c73068e0c3c0c78523027100fe01f80830c3a10ac7af81b50a6a01a436a8f2712ce2e1c376926c807f151404180691e4e259c01f8109076900fe34f867f036a1b5401f85e301e6180c475403f807e42ca0c7c9490a4e0c2a041c545002a150403481b503460a240c78083034e25ea041c42b010614cc25b80690a8200540d181b5031e0a240ea8977130a25d40c0869509f6097437e881f10461edc391883f201107560d481d503b632dc0fb815103323e1452b41db9526277c3d58a5483ab06a45328151196d020e0348541002a068c0da818f05121a2436a814f0a5e06040d381a903aa2aa455084fb1a4e0b1435d8185010507560d482890daa0754146878f0e46155c4cd879a83ab06a414481d507521eac7c289de83ab1b5452a84fb13362ea20d3caa314b62af43d589e4830306d40c782890d1225dc4c2896b12c2097434a86fd042620746db835b06be0dec16581810e91068e4b38a3b148228dc0028715147a134c4118723264a28d20c0c6d50301063e4a086d507260b4c0c0c1eb014d05c656890b282cf0cd419b83b50522468209bc069002a29041d48a2a82174cb409b837880b31a247ba8059241103ae1aa86dd1e0a0e042b440df82ae2d044058db30c961934401851a80d3010c171806901d5030e22a82cb02e101a603481a3130a030c06f871512fe17e44bd867f021625cc1498495255e059c0b88977173e25d20b8c37b0d3a12fc0b880151796053c41241678596194c22a8643029325dc27d8974821701a40d189850186037c38a897f12f619fc36a854112ee134c410881f0ed61e7c34f810b0c9a0b2c166866f12d625d40c78a4314e628a48148439058225844b8848d05ce08e46ad410b80d225d4034897b0e2a25fc0d189850186037c2a0897709a6207c3cf86cf0cfa29cc2b89311091a30ec4be83c7194617bc61340df8e2a25fc4bd853512e20a4c4ba8a290a8225da061c069034626144bc80c312d60a5c4ba40c38346153c06f86ed0de201a44bd81a3130a25e438a897f0bf219fc4ba85370976119c4b282d9007a005406184391fc6168c5fe88210f8a1dbc08582791f0a25da06fc06912f6068c4c289790e2a25fc33f86d50a9a153c34e80df22f6397c8348027013e07544b840df834615340da801500d225e44c287150cfe25d425d8fe712d642bc8018a4309de10e41608a0c80d30b8c0d180150302037c0348149035206d433f86d50a9a1a7454a91c5108105260d481b50cfe1b540a98cb70a9a1a748348161204201dc0a4827d086505260b1836508ae13bc11f409f8daa17bc8ef847d232901a606f8181002a1c540d186f1013e2acc564814904560e24034409f8346037c2a78181002a1c540b381a70a6e1bb4378809e834f0f8452f8f1b0355027e171801502a6068c01e806907121d7404f846717fa0eac4ea406982a606a40da8cab05f201a40b1416785c6068c06f854d0d3a1bc400a8181035206d438a867f0daa2abc29b803d152a47144f181070712308a0a4c01515662b244f688ef007a2a0a06fc2e3002a06040d4867f03461b540d380df02921bc437685510d3e47142158535036a068c36a8eff170e2df40b383b50c3a3d7c9364167802a03cc4c5810704822a820a4c0df034e0b8c0d1869f0cfe1b542a891c5085606d4041840d07323d7c3034083a2d606d436a816720d2009c3a680830866) (ReplayFast.packedGroup 6 0x8cc01d8043005e00fc06b871d160a27a448289de807700f4017803f16a6276a004c03d000a002401e81b500760514524403b812600f401f917b02c600240da80bd008600bc36a80050a9e153433f869d20d205840348091067a43dc02e8433232a00ec23e82c102fa062496e83e1124a081c5044091a1ee01a401e803f000a19fc36a854d0d3a41a40b0854f02c600240da8043005e01742198601232a00ec363847d05822cd40bb817d0c4a0f840c44069807a00fc002867f0daa153434e906902c2153c0b186f1013e09da02ec009007a06d42cc4009808600fc02e8e5f00ee00240b080ff01261c74061854c80bb0174017807500861b54034812701261c7433f8091013642bc01f854f0a9a1084276848a812301a404e804301261c7433f803d036a1b5489b80910dde1bb4099409d805e1b5404e87990bde44da049c51f007901a62e4805d2006010c049805d007a06d401782d906ee1bc422491e900d24b72049c05d005e010c8fc405d807a06d405e802f007e1d741cc8163050a32aa021c71503be00f601e802f12c100f64ba80430e1e252404984bb00ba00f4081405d930a3f9c4b5403d808600f438789770d3a024c1c9839b1309010e01e89770196260402189670d12024c02e86d5129203a438e80cd072607044c78195232103360218967019a0dec0e0898481d326044bd871104ae25fa066c03f0a41032e4c080931dba1f14411933b130a25ec85c818480bb024c02e80690195017602e8971130a09743b2405d92f61c3c01e897712e2033407487110bbe01744bf40e98e2215742ef8ac514c217dc10991d1002903363528971083612ec28c87c3019a1c445628ac10c2611c498a40cd84060612065c03f2022259a03fcabf23ad00f64bd803d130a01fc4c0871512fe134c4118695007e25e4220897480ff00f44c28695007e25e4034896712f613fc4ba81b701960e4c4b5403d807e25e4388897f0e1e26044bd84d90d2213fc01e805f106a20e403489750cea110440286b30d6a06d44a4807f0b12162c0d6403d92f600fc26c870f0e2225fc13585ef130200f4034896705a21a244bc83a307260dcc4ba814f031503163ef88aa807b024c01e806912ce031416880cd01d225ac1c98b6d06e503a606280cd06aa00fc13940cd8f8a168c3888984818b00f4062802f12c201a44b38213042225ac168896507263ce2062c06912ce00f4062878f100a168c4c280cd06f60e4c4b58da312910336352806912ce1c3c423897524fa2602062c06912ce25ec01e80c506f625d4220868b0d22211c1a48980818b01a44b3803d005e03144b581b9072610e46ab40c58f8a00fc1aa897501ae3f2201ec97512f600f434a8173012700fc4bc403d8e162612017c03d005e00fc2a6403d8e1e00f2041c3eb04c500f601e803f0106260402192b312cd020e01e803f25660012024c055126204e201ec03d008206d4024407f807e058c06b8cb480b718642be4049809200bc162803d0be200fc36a800500ca1a24144871d04761c0c383921d0efe112c12c83fa80931fec017879a807b2604021896705120e5c19d89810e3a010c4b383970daa0b44352928c805f00bc0818049007e016c01780490cc217c401f803d0dea033425980830a6d00f60da80c5019a1bc41ca802f017a06d4024866d0cce198436a91c500fe292401e8b7d049e024c07483b5064e45b409d40e9826e289a066c02f0a3d01fe01f8649196d0126017807f000a1c3c024407f805e040a024c02f0092130c061807f0205030e36a80cc80ff00bc0024049805e01fc06180e9009203ea09bd2410bc503ee01f8537017a06d409b8d16809300fc074807f01860ed409d854f0daa46ec30882b5042e01240ee80fa8277085c01f85370be2163c0498f5f0c3a01243d981dd049203ee242829881d301fc061802f0105033633f869d0cdd030e10d866a81071b5404990810105024e01f854e810702f40da803f0bc6035c16e407f8be200fc36a814f02c605848ca83951f0201dc44083a30d561a143378a430c6612dc29b803d07c2256c4e9402f8be200fc36a868905120e5c03f82d101061c7434e80230cde14dc49e84c3098200bc037802d01d209fc09d80fb129a401470f8f2681070b441cb82890d1217c401f86d5061a1a8c43981630046130c260802f00de14dc49e80e9027600b413f407f810617c41cb807f0bea0a2436a80250042087407482650c6608f401683e481070e5c03f85f10bea1b542f2407f8daa12c4017c397051200fc36a8665098613040118027012614da015c21d04321792011c02b004600ba01fc03f0daa005406180cd02ce05a40b789f5095601fc04181b526a61544692852302e101fe03f803f02ce033436a8551097e05c634e8fd080ff030c01f816f13ea05a400a806900fe28f498588230e463acc149416f8e2a03320b4c0cd0e2a00fc03f80150186059c55e8a890c0a29f420c8069147627d455b816913ca17c41cb8e6f090620841508a0682d300fc03f8015018603340b38abd12f62a2453e867f1bb61e846d08de32456372c55192d714b5059e38780cd8ff606d40618015007e0334162879b0aa2059c0d4806513ea05ba0b3c293030903363fd80c3007e150c0b4898512e626044ba872912e1030e06193770199030e29a80cd0d12030c3fd81b502e2)) (q (ReplayFast.packedGroup 6 0x2404480610c7618cc1a680290e261b6435e86c30d92014403589b7010213d425485250a4617448c590c905b600940d882230bc6014a012c0250122024c2a883d725a9024615d82b70451022600480610e261b6436186c900a201ac04084f501221b0c36487130c6618ec035808100a20d3436c86bd0086022418d81b1012e10bc8c5409780a24ca42168527056e029c049c3d90259022636c86c30d9243241188529014d020616c90af1b820dcc26282c880d7014436c8317228e08c429180a680c3002401487130d861b243638995010213d4035801501120c7418b83b504621844889829901a60182044c6c90d861c4c04086d90d7a022406980918fbe001a044c34d0db2091c75d85e3171604fc18d845480d71b24361871300521b1c4ca80810d7a1b648348f3b036a1d344cb8b8700d5020616c90af25ae0ddc294816480f30ffc200893480d700244bd80a500cf149c25440539ade2fcc6b8402980521af436186c900a612940338455025a0c6476683151d7d019e014805301c20d341a581cf0e261b24030c0a70067002429f40298d861af438986c9080a04b400486c900ce01ac38d84a7001206ec0f240218012455a00fc009012e093c03c88f08027002400980030e31004e0e685e70d121b5c352891d0c1a007c010824905fe34ec0098e2907860202010c6a50006007c924860d0dae179c34481b5131201944a48847058a0b1c062401f8012000c3c04013839a0c2469d81b500aa007c00482550a722c8c8ec89090042252413a88370171000e1a48003002631cc12187130bce0ce200fc3c3098e05d2009c00900060c2438981cd03a20d2434f85e705a21a248398337003e0c1400985cd0db2019c15e8de704c614e406c80a6803f00240a3800d0d9614fc29c92a91339004e168869f069241cc19b8003061207340e885e70d120c14008801f0b8a173497e8089057242d4709400d82860412001c00906921a7c16886890622004c09786cb0e26046c2ca859d000645541e080290b9a1b64787810f0a72018c00640038012004c1a4869f0d121b2c316859f0b2a1c4c08d812f00c20b4418885e720e60cdc70a8f0f0006266c70f8e270ba2018c2e091d88007002483986d90a721ed45868b0315fe2c442848af7162e2bc401980cf0005004e1a482d106221a7c0a38135216a02440879073002502461a482d10622051c34f843d0b8a179c15c850e8113101c844407d80121632036c4e9028101a6839827480bb00241d04057895e08fa01ecbc700ae058c01e823f095e05e40bd8b8d15fa2c7a01ed0730079015e5e38275176a41cc5c04035911200d2021c6330c76465201fc00104e900f645a863880770024558402f81f24782004c02f0076002401f9010805f002401d83930d1200fc36a85ef00ba1784034802f232a38943828790805f01a40178043007600241c9803d00ba02dc16081b5007e089c0368057126205f202bc06d00ba1c3c3fd80570f3600bc021803b00120e4c01e805d016e0b0403491e322ee45cc02b870f058a1fec0da8cfb04e23562036c069029e0024344803b00ba1c3c01e80b700ae17bc01f806d008600bc0958b830316221a034c009007601742f790151599017601d80430e3a42cc01d805d044a00ec02e8227044200241c98665093a1b54169893d0d12010c38e81eb0bde2b34017806900fa1e6422c80631f760c14363884880fb00bc02182c100ae00fc01d8009072601b40da803d021a1dfc09584fb148d01a602b803f0f750176004803b05a60e4c02b803f02b1015e004803b0bde2b341c9868905a6010c36a805d0da6068404c80ff03da015c2f0871c80af002401d82d30d120e4c02e802f007e17bc56691bf0daa1b4c02b849d127a01a42268fbb17ba37c4424811901a901a6004803b05a61a241c9805d013200bc01f85ef159a46fc1e686d50392068402186d300aa05340f0807700fa12740da846301ca158c1a78fae80bb010c644403b836a00fc0b1803b00ba01a40488089008600bc6cc80090d121b540fe409180861c72034c03b00ba01a4044c009008600f401787f901924bd2034c02f008600ec6cc80090daa03542b7405d807a010402e80430076002401e86f1121244b449d405d807600f402080090ade00bc0218d9900121a2436a8244807700243448043007a00bc01f86d50076017438e80690de22cf48f48301021202246b080dd024e11f42a4829f1f5d022601d8069007a1bc48f4802f167a01d48398a23136d01a601d802f007a043403a896d20e6288c00a405d807600f402e810d12da002434486d50e061c1c07a809c80bb00f43878040807700ec01e8043007e192455b805d1f8232da02ec043007a00fc52f8649007a00bc02189e70706010c55b86f11f8232aa01dc03d007e0a1401d803d005e00fc044806916a6094c02e8caa80d3005401e802f00d200f401781a9196e1bc4655838313be12ec4828fe713d21c3c4f64089802a022401e803f14b629645b788ef196e294422c8a55195e3f2478c87c7099605fa01dc03d005e00fc01d8b6f04a600540d4806993ca0e0c582853c807700ec01f80d700bb1bc465b403b807e035c59d8cab00ba1c3c3568233002a00ec01e87f9005e00fc00482e30daa153434e8e1f078a04940f980c713b227b41d581aa80bb00fc06b8b3b1956) (ReplayFast.packedGroup 6 0x3e40d488ef02a6060c0ce808f033d03e641a8839011625ca00cc0150a9639cc00c815317a903ae04480c70baa0472023c015008e0c2c010823e808f022405180bd054e09a436d804700bf0b641b980010195011e83787070d5a3cd42a284870a8e408402f80fd01fe03c426786a712963f8410f807902b600840238ec481470054075870b036a028c010812481d71c2c3838015036a1b6c839826905b202f4093806d1d9603e407591b70b4e02941778bd719e903ae16c80cb01ee011436d907301d601744b381f921fe2f7c5ab40f983fe1a0c2c981fa81d70b6436d907305c6032c02e80f70232011469d82ed0f12064c5c2404b8002012a06bc1a90029007e97b801e809705ac02540d5869204ba05ac3b10459022654d80b50112035c52f80d5155e055c7e487c5102a47ac4bf40d581aa2a9406b8a5f011225fc40385431591035e06a8aa5011225fc06b80eb13ce386414140eb81d60e441b340d7956e3f040da897f147a041c1f080d681d702240758aaf01f22a2c76e86090f8a279c40a8fc7147a3eac4bf40f981d62abc044880f103a3f8c5648f8f14fe0ccc4f38e1912fd03ae06a8aa50a86014a06acab71f8203ac0448ab7159213ec33c8f7b0aae0dec3e787cd0f3e1c849888fb5078e279c7aa91b701a903ae55b80891f823da206bcc2b21ee37a401f40d3a2f62422066c6b106a102ee2e78e5481672eb44c98baa815f1a04086859700a501a634f80c2807b00f405c405b801202f201ec6d300b900b6261802d016500de37186e50c8e3d92009c01312ed00be1688df318e637cc0694001806e026400081b505a6482436d837b0d1200bc01e83bb03960d8c385805b0a9e259424280af05220334029838d02da071c17f8324807b15342a5848708fe00f438581ca807b400435286db065e0ebc031814a805f06d401e80990db61a2413a83bb0a9a1a9401783af0292261a000c1b5000100f604c897b0003000401f8069007a270c51383bb022100de01b8689036a010485780410db6199456885230a5a0d8c01f831f22561b2c385810e806f48241bd80bb200600dc4b240bb85a61b6c34489850d4a19bc26384c5075e042a02dc985006f026c7f1881d0e423f7c81989628027004c0968053002725ec01b801300b625fc04d8713130219cc27f80bb00fa258479488110f6e1ec42a28e3912e61614836897d082e25d205dc09b2552085c4b8877b017625ca01bc01300b625fc04d894912d625e406b883103a61f144b08815056a00dc1bd84fd01f1004e02d897f09b225940958979129225ac1d2821501361b5c0758f0506f601f4352801307f504ae02d897f09b204ac38982c48257259402d897f12f61364389898109fe25244b580cd0a8a04e44b9405b92f6026c4a4896b00b6259c07c917510163a146f1892d12f2151404d813712e5016e06f805b09b20ecc240815d0171037e31080bc80b7252404d896b12ca037c4bc805b130219cc27f854525f625ca02dc09b12d625244b288c712ce1a2406f897909b2017c36b8699021a16144cd89650bfa188404d85d50dae131c26289750cf2243c0958e5312e625c402d8438827311ac13492c50fb63cd481388aa826f243c4ba405b879e016a096c0c30d3e046e4b58713025a01f405c813912ca04dc1d387f71d56205c08d809a827304b405c807d0e263bb404d813312ce19ec4b0898512fa17742ff90c2826f259c099cf2706923afc08486df087a4ddc099412d825a026a09ac611056a085c8d9824d21024402099c099161104b646580510b2e3afc09682d7081646ca096c9670e2625ac4b283a7105d04ae6088f1680f739a4390895e808f011c46d88c91b1d01e64b4807900f6365203fc68100fd046616c83af1e8a04640318892824f1b0c3ef412599fa323c0c88d5e823b097c0638b83214620c208dcdc31fbe258a08cc1031e6a0de2087c16d00a5043601286ca82131a042cb92fc820b014c00180c2820708847bb40258692009200bc52d050d0026004801681f7002408e40f9801212b207ac0090ad103a600484f48017002400540e580124d6a070c0090b350376004894e81b3002416a40d580122512052c0090149034e0048b92819f00246a240cd80121e02065c00924d503260048374818f002477e40c580123b4a061c0090e3102f6004871e817300241cf40b78012289204fc009141d02760048aba813700244c14099801214e204bc00914d9024e0048a6281230024547408980122b1a040c009147d01860048a9e8053002429d40258d860184012870b0539009601486c300c2009435e808106c246bc2a840818d860a74030402980120184012854500521c6a030c009073a0092028c0090739013e027932d077a0de4217843105c2009a014cda70741009600480610d861af436c8477004a014401484f50d921b1c0da806b12f612a492980da80d71034301843280c306d429180290d86002427a86d9228e418c29380070029009600480250e35014600480250e36014401482050db21af4361852f0a621c1c4c490c90b862cac7ac4051801200a427a80250db21af4361805100c2014c38587df036a1034003894880c31b6423b405380121c6a028c009004a1c6c10286d90d861b1c29285230e0e43240e18f5906462cac10e81b1079614fa014c0090d86009492e871a804b))) (q (q (ReplayFast.packedGroup 6 0x24c841808d01c200c4028801502c6149c64d4093800e058c0468051170e43dc003406982c6222432f86650a5201aa003c051000d006602080150cc619a436c87c90a9e00e427b848715bd001e0da80e9011a005400c80071bd21fe407980c519562be40cc90831779006600c8015036a03a46f480b30e160ed41478291205e030c02980c500d22be408a922d00c60cdc890811124a900660da80e9011a005420687f9018a2be4841870b01660ed4029805f06560494065824b0176006408540378a6610342c180a680331b64841808d002a03840598de9081a286c291852501ca00cc002845d018a32ac0608151033200dc04980bf0dee09b41da832704de017c35f8018806f00dc04b40c5811a00540d48037018902fe00a808d00a206a40da80bf0e16030665586d9011a00546848007033237a45de9083170d02fe04681b500a200540d48cab02a2299201bc037011a005405f8a5b02a203d406e870b01ba1fec2a280bf00a2021c0da8015011a296c0a8815f0e0e0464293922101822d2c17d8b6b16cd03062ea83a514762a8c5448a0719f208bc94e8813041e16e4060411981ba02fc02887070ff6021c2ea81b5002a023452d815102be1b5c6558007199a2f5c0778193045e10345c3828b041e41fa07ac163011a01440da82531955037604680dd002a296c1f18abc81bb00545168807149500de07a80bf002a02340a98741006e057c06e8bd716de2a8c33d85b481bb145c0b18015011a054c06e40f5811a00540d4851702c6054c07480dd80a206d46554037811a005406e91c10f8a20547d580f5006d037608c8a31011a037400a8a6f05f229aa08cca41011a037400a81530cf637bc3c68ae312590236094811900f625ac00a809b011a25e40de89808253004c2a1896b12ce046404d83810cf601ec1668015130a26041d486408233026c4b3801512d60f8c08c8985024f150c009411992ce25ac00a809b070233e44058e851bc624b44bc407b80261a7408c403780f6207401b41099c3a1532034c6a500d100263108008811304240444125826a0222091c56b011104760998088823715cc044411982360222021c0430111000e00180888107020c04441178ada0222088c16d0111043e0aa8088821b076404440d581aa0222085c5a10111041e787808881ff082404440fd871e022200ec01d011103ae0f4808881b70ce404440d798420222032c0650111032e594808881933aec04440c7888e022205ec77b011102de39c80888023004404440b5a3660222055c1b30111028e93d8088813f46ec044409da3220222048c7010111023e75e808880a71884029408b8b2a0222043c7130111020631f808880e318cc044405f8c22022202dc60d011101563058088809b179c044403d8b3e022201dc59d0111007e15a80888033191404440098076002400f80190112281c4fe8a05002a23bc4b2403b801200f400f86db0762186c01d837b00b60acc5d18735224200540da8057009a03dc022404d8762017a004c03d00aa0ec4026803b017a0944004405580aa00f400f8019011215144c691a920f63e8480282c10d4a14bc4b286d31c0601c4385803a80e3093c0198b76807b0ebc01e805f80be005202ac6a50e16075c030403d875e02f400f80150076006404486810d4a1b6c5e5906915a2408405a8965140e281447789fc803f1a9436d8071010202f4043801f016a40843409068803f01c40438089076200ec5a180bd0d4a007c02a803d00ba0d24848405580e2021c0da83b1007602f4040861b0db60ccc83a8f1f22b60d1402a80f70812082a043c2210c360ec480080c90be6021a00fc0710db607bc05e86bf076200ec00f80810c361a945e59069011e0d1402e843f0115023e1d8915a811703fc0108bb108c101c600c89650122035c0488019011e022c0448a0100e2150c501408f8032259404786191ce606d4160809f016e005406280c702a6027204fc08f0c3239cc16081b50032259404880150352027c5c1809919f9027e047801912ca275481a880b1d0a02ac2a38a02813b329c0108cfc81230064503408f8116006450280890baa00644ff88611401022e00c809e81031a941d8929b0b5a00f401dd1b71b5e403400c803b017a1204052802109be27dc9018a008077248c00cc01904d20b0401d90b680c30ebc023c2d9019500ee1d7801904d20b0405e804704a21a9436d87070d6e0114267803a808f006413491b7058100ee1409068803306d41d780470112028c13486db017a049c00c803b236e022415189e304d2031c523801520e634bc42480a502a6275c0758f030a8e277201dc7ed0a86048c0778511236e018c6979177170d006636d80bd024e01b404480150d5a1c1c134837b003215142a18ad101de1f6c01d91c301b60d0c149806115122fa4048406182620a9415380a117ee2f9c5e1834103521e1446d8a7d164204a201dc6a5007900661bd8089002a02f43568117054a0a8c1348019148e031c43a887913c624e403d880b0f4e1f343f48e85011627742a389e1015610e200cc37b002a3dd400c815f12f628ec04e8aab154619ec2ea823680333dd400a86ad0032026c040803b05f2018200cc01512722054391801912f23acc9538495053629ea00cc939102a1d3c391880b0ea63a1440987dd0f52005438380190a8e) (ReplayFast.packedGroup 6 0x4d6403a92f300a6173c059800502150006001804101721b6c02e83490002033c846826700920222000c001002900260068003002a002402e80b906120c040ff800f218a0d94000400f80820026004800b836a037c0324009836a1a7c005843d0db22224004400b801a41cc005400d85b20b44003400b801a002c0da8015013200fa005c69f036a000c00a86d91c3e018c007900d20063a0400580b1008d003e34f8003000e01f400b811c801b2224078800d022614bc4cd400d81e2222434f816322f636bc089800f105a1a0c19b855f00fd000e008800300aa001a001c00d00222224001899a801b00640614003802201540da80190022000c0b1806926ee14a400690648033004400186a5236e00640034011800600448068007036a021400bc0df00621202008c00323fa000c0088007076a120406140118006400c003801100a60ecc24080de8023400c00382170006007c05a805f0022048c88083b3065a153c00b86d9013d0046008805f000602d400f9003000e0b8c10b82690456005405e801b0192486c18e832d18e600bc0738a2303ea10a415587730f0638040cd81a515e610f200dc217017a000c0268801013206d40544011800602d4801801b0022415a00dc01f0afe01e2008c217017a0134001813d00122002001c0410022000c02a801a8007001c001810500de009200dc391043601842a68053017a154200cc88902c614bc7e840118022001c0248011010e006400d80050065006e0088007010e006425f936b003a011400d401d897e06d4003801506ca14cc218842f007e0e8c0038de902420cac076802704aa0b7a00cc1b5009a001c10d82d926d60dec00a80990a9e02dc40080571bd2048405580d322b60954195836c802300e400a839126ee008c3418163036a009404380d50102022c01d803d0a9e00a439a809d0032007408f80d10022041c0569049079100a61c8937702c600e401280870a9e1a0c01d80d5036a005401483b5007e0cac08f8101002100a69bb83492156410c039811f005227e404a85be804b014c027806680471734015401d8b96171456f848a80171a7c36c9377002e266c0058036801302640544005800a004c0da818f0012149c0da8013000a1b641578007205e005400e805d014a1fe403a806d01650076029821b0be6036c01c91b88037266c01a4009802606d40048065004a0222004c053000b002403880048013006c00280090026001c03b80408037001400d85230a5e199432f854500121b6438581b5002601ac5a480ef00a1006e02580048027026c00d801d00261bdc0478093003a004c00d808d103a1c84041401d80361bdc061801d12f2023c03d82d90b5d007600d80590036145c37b808f0d1a1a4c4c0897d0122153a00dc9850036004c351896b011e01ec003805b000a1b5c4bc8981003a25c400a81bd06f601f4011802d12390076047801b00f626044c2800512f225ac20d8a7110163a1475080148037023c4c2800512f2006c00e89711f1e25d200dc985011e25ec00280970142010c052801a8143023c0434097811e2614043808f130a00144bc89670cf6010c4b0805d1f6a202c38585471d0a14444b9814f21c101c60048070811f023c34480530012004c06f80e300a6037c3568009002625ec04d85d512f225d48438813101620543d487dd1d0a1c8c2a380f8811f0124003408d84b60052041c9750cf23ed44b0407980be007c130808e80ef0024037c6990dae1c2c383801708ea120469d80b880cf152c36b935f087d013e00486990dae001c3448349123a0b4422f85470e16424482190c5090238a410090730172036468c815d038a078a025c91d00dd00160da80050a8602140094005809614bc35286d3009e021c002404f80ee1514025852f0d4a1b4c87b81b500b614c407e80a500ba013c29380150a86021c38582c71265013e29391a320ae019c219897a80970054046804b010e1c2c002804f00f2020c0194079810e06d403c408d824e06d4042c08700c9020e2a28543022e040c00940798e16150c032801500ee0b1c4c34077810e150c1624047814a02ca01ac047000d00a6014803480e34ddc003406f8012001a02ac04500930024029404580861b6c0268087008a0da40248e5f22f6015403780f7021e153a037c06f0a99015636081088093010c022821b017a021c2a8804306d216ba022c077010603dc0b08531008606d436d808320e601dc07b8161004a0214098821b017a021c42480a31e6a0054356822b018e044407e805500e246640fd8b9108a6056c0228bb90aa2149c09884f300f239646a9404597220d4404680451512281c0508048811b149c6b040858d8a44ba041c0770086021c36d808d0d761b04834816125ae024a03bc04d04361b6c04280770105024e10d804d01b502360218087009a086c06d80430d3a021c05791bf00df010c34e821b0db6153c07580b700de401a02ccf6112e901265f18bdb17d603345f7404581f625ea021c0c3002a010c10d8009023601841d7804d036a011407b80210eee43f4046823e8037026c4c0897912ee135c00d86e28087010c1c880df009a3dc402c80c28087037c02692090db601c402180fd037e086c1c88e2524121b6c8bd8048811b043436d88011de1014600a905716d60c2a018c70b00a5001e0da80071112)) (q (ReplayFast.packedGroup 1 0x6bc8f1800d01ae03fa006c005000200240058f27000e003436d869f0a5e21c2002c0010012002c79380070006029400681b5002a1fe420680612372) (ReplayFast.packedGroup 0 0x980090002002c79380070092002c0048001000a06d400180210866))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27461 : (runProg 6 (evenMask 217) (s27461,get4 s27461 0) p27461).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z258 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z648 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z727 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z729 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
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
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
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
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1567 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2011 := (m.upC 38 1 [39, 46, 54] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2609 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
  have Z2743 := (m.upC 52 1 [54, 60] (by decide))
  have Z2744 := (m.upC 52 1 [54, 36] (by decide))
  have Z2745 := (m.upC 52 1 [54, 20] (by decide))
  have Z2749 := (m.upC 52 1 [60, 36] (by decide))
  have Z2750 := (m.upC 52 1 [60, 20] (by decide))
  have Z2751 := (m.upC 52 1 [36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [53, 54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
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
  have Z3062 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3976 := (m.poolC true [13, 14] [2] 0 1 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z3997 := (m.poolC true [13, 31] [1] 0 0 (by decide))
  have Z3998 := (m.poolC true [13, 31] [1] 1 0 (by decide))
  have Z3999 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [13, 31] [2] 0 1 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4036 := (m.poolC true [13, 55] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4052 := (m.poolC true [14, 21] [2] 0 1 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4069 := (m.poolC true [14, 31] [1] 0 0 (by decide))
  have Z4070 := (m.poolC true [14, 31] [1] 1 0 (by decide))
  have Z4071 := (m.poolC true [14, 31] [2] 0 0 (by decide))
  have Z4072 := (m.poolC true [14, 31] [2] 0 1 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4096 := (m.poolC true [14, 47] [2] 0 1 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4112 := (m.poolC true [14, 59] [2] 0 1 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4137 := (m.poolC true [21, 31] [1] 0 0 (by decide))
  have Z4138 := (m.poolC true [21, 31] [1] 1 0 (by decide))
  have Z4139 := (m.poolC true [21, 31] [2] 0 0 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4201 := (m.poolC true [22, 31] [1] 0 0 (by decide))
  have Z4202 := (m.poolC true [22, 31] [1] 1 0 (by decide))
  have Z4204 := (m.poolC true [22, 31] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [1] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [1] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [1] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [1] 1 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 37] [1] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 37] [1] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 37] [2] 0 1 (by decide))
  have Z4425 := (m.poolC true [31, 38] [1] 0 0 (by decide))
  have Z4426 := (m.poolC true [31, 38] [1] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 38] [2] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4429 := (m.poolC true [31, 41] [1] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [1] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [2] 0 1 (by decide))
  have Z4433 := (m.poolC true [31, 42] [1] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [1] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [2] 0 0 (by decide))
  have Z4437 := (m.poolC true [31, 44] [1] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [1] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [1] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 55] [1] 0 0 (by decide))
  have Z4454 := (m.poolC true [31, 55] [1] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 55] [2] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 59] [1] 0 0 (by decide))
  have Z4458 := (m.poolC true [31, 59] [1] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 61] [1] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 61] [1] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [1] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [2] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [2] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [2] 0 1 (by decide))
  have Z4734 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [14, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [14, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [14, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [14, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5992 := (m.poolC false [5, 29] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6145 := (m.poolC false [9, 39] [48] 0 0 (by decide))
  have Z6149 := (m.poolC false [9, 43] [48] 0 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 29] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 39] [48] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 39] [48] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6509 := (m.poolC false [27, 39] [48] 0 0 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6577 := (m.poolC false [30, 39] [48] 0 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6657 := (m.poolC false [39, 45] [48] 0 0 (by decide))
  have Z6660 := (m.poolC false [39, 45] [60] 0 1 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [60] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [6, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [6, 27, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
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
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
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
  have Z7309 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 39, 45] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  intro h32 h46 h64 h78 h79 h91 h96 h106 h111 h112 h114 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u27 := (R u91 Z1341 91)
  have u47 := (R u111 Z2401 111)
  have u50 := (R u114 Z2560 114)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u121 (R u117 (R u114 Z2538 114) 117) 121)
  have good : Claims4 f s27461 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3860,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u68 Z1006 68),(R (R (R Z5237 u32 32) u96 96) u106 106),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R u4 Z1838 4),Z7038,(R u4 Z1838 4),(R u4 Z1838 4)⟩,(R u53 Z2818 53)⟩,⟨⟨(R u65 Z214 65),Z4192,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1160,(R (R Z5596 u32 32) u96 96),Z1160,Z1160⟩,⟨Z2013,Z7195,Z2013,Z2013⟩,(R u121 (R u114 Z2974 114) 121)⟩,⟨⟨Z436,(R Z4488 u112 112),Z436,Z436⟩,⟨Z1326,Z6425,Z1326,Z1326⟩,⟨Z2253,Z7438,Z2253,Z2253⟩,(R Z3237 u47 47)⟩,⟨⟨(R Z675 u46 46),(R (R (R Z4835 u32 32) u78 78) u96 96),(R Z675 u46 46),(R Z675 u46 46)⟩,⟨Z1507,Z6886,Z1507,Z1507⟩,⟨(R Z2661 u113 113),(R Z7783 u46 46),(R Z2661 u113 113),(R Z2661 u113 113)⟩,Z3582⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3884,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u117 Z1064 117),Z5281,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R u117 Z1900 117),Z7071,(R u117 Z1900 117),(R u117 Z1900 117)⟩,Z2859⟩,⟨⟨Z301,(R Z4276 u106 106),Z301,Z301⟩,⟨Z1182,(R (R (R Z5616 u32 32) u96 96) u106 106),Z1182,Z1182⟩,⟨Z2059,(R Z7274 u46 46),Z2059,Z2059⟩,(R u121 Z3036 121)⟩,⟨⟨(R u91 Z535 91),(R Z4588 u106 106),(R u91 Z535 91),(R u91 Z535 91)⟩,⟨(R u91 Z1374 91),Z6732,(R u91 Z1374 91),(R u91 Z1374 91)⟩,⟨(R Z2321 u47 47),(R Z7470 u46 46),(R Z2321 u47 47),(R Z2321 u47 47)⟩,Z3331⟩,⟨⟨(R Z729 u47 47),(R (R (R Z4908 u32 32) u79 79) u96 96),(R Z729 u47 47),(R Z729 u47 47)⟩,⟨(R (R Z1552 u78 78) u96 96),(R Z6913 u46 46),(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,Z2717,Z3671⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R (R Z4010 u78 78) u106 106),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1105,(R (R Z5351 u32 32) u96 96),Z1105,Z1105⟩,⟨(R Z1949 u46 46),Z7112,(R Z1949 u46 46),(R Z1949 u46 46)⟩,Z2904⟩,⟨⟨(R u4 Z340 4),(R (R Z4427 u32 32) u96 96),(R u4 Z340 4),(R u4 Z340 4)⟩,⟨(R Z1230 u96 96),(R (R Z5644 u32 32) u96 96),(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨(R u121 Z2123 121),(R Z7328 u46 46),(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R u128 Z3090 128)⟩,⟨⟨(R u68 Z581 68),Z4724,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨(R (R Z1419 u27 27) u32 32),Z6769,(R (R Z1419 u27 27) u32 32),(R (R Z1419 u27 27) u32 32)⟩,⟨(R u111 Z2438 111),(R Z7553 u46 46),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3425⟩,⟨⟨(R u65 Z843 65),(R (R (R Z4990 u32 32) u79 79) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1700 65),Z6939,(R u65 Z1700 65),(R u65 Z1700 65)⟩,(R u117 Z2740 117),Z3737⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4080 u79 79),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1125,(R (R Z5518 u32 32) u96 96),Z1125,Z1125⟩,⟨Z1972,(R Z7168 u46 46),Z1972,Z1972⟩,(R u121 Z2934 121)⟩,⟨⟨(R u68 Z378 68),(R (R Z4450 u32 32) u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u121 Z1280 121),Z6040,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u111 Z2216 111),(R Z7384 u46 46),(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R Z3180 u64 64)⟩,⟨⟨(R (R Z647 u78 78) u79 79),(R (R (R Z4755 u32 32) u78 78) u96 96),(R (R Z647 u78 78) u79 79),(R (R Z647 u78 78) u79 79)⟩,⟨Z1474,(R Z6825 u46 46),Z1474,Z1474⟩,⟨(R u114 Z2601 114),(R Z7674 u46 46),(R u114 Z2601 114),(R u114 Z2601 114)⟩,Z3498⟩,⟨⟨(R u91 Z961 91),(R (R Z5118 u32 32) u96 96),(R u91 Z961 91),(R u91 Z961 91)⟩,⟨Z1808,(R Z6978 u46 46),Z1808,Z1808⟩,(R u117 (R u114 Z2780 114) 117),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3868,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u68 Z1013 68),(R (R Z5242 u32 32) u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨(R u68 Z1854 68),(R Z7049 u46 46),(R u68 Z1854 68),(R u68 Z1854 68)⟩,(R u53 Z2822 53)⟩,⟨⟨Z228,Z4212,Z228,Z228⟩,⟨Z1165,(R (R (R Z5601 u32 32) u96 96) u112 112),Z1165,Z1165⟩,⟨(R u111 Z2023 111),Z7200,(R u111 Z2023 111),(R u111 Z2023 111)⟩,(R u121 (R u114 Z2981 114) 121)⟩,⟨⟨Z461,Z4506,Z461,Z461⟩,⟨Z1331,(R Z6556 u46 46),Z1331,Z1331⟩,⟨Z2276,Z7444,Z2276,Z2276⟩,(R u128 Z3246 128)⟩,⟨⟨Z706,(R (R Z4842 u78 78) u112 112),Z706,Z706⟩,⟨Z1517,Z6892,Z1517,Z1517⟩,⟨Z2683,Z7810,Z2683,Z2683⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z3922 u32 32) u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1070,Z5310,Z1070,Z1070⟩,⟨(R u117 Z1909 117),Z7077,(R u117 Z1909 117),(R u117 Z1909 117)⟩,(R Z2881 u64 64)⟩,⟨⟨Z306,Z4312,Z306,Z306⟩,⟨(R Z1203 u32 32),(R (R Z5624 u32 32) u96 96),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2072,Z7296,Z2072,Z2072⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u4 Z551 4),(R Z4624 u112 112),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u91 Z1381 91),Z6737,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2328,(R Z7484 u46 46),Z2328,Z2328⟩,Z3353⟩,⟨⟨Z762,(R (R (R Z4966 u32 32) u79 79) u96 96),Z762,Z762⟩,⟨Z1569,Z6921,Z1569,Z1569⟩,(R u53 Z2724 53),Z3684⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4036 u78 78),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1113,Z5387,Z1113,Z1113⟩,⟨Z1957,Z7122,Z1957,Z1957⟩,(R u57 Z2916 57)⟩,⟨⟨(R u4 Z347 4),(R (R (R Z4431 u32 32) u96 96) u106 106),(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R Z1234 u96 96),(R (R Z5649 u32 32) u96 96),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨(R Z2131 u106 106),Z7343,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u128 Z3097 128)⟩,⟨⟨(R u68 Z589 68),(R (R (R (R Z4738 u32 32) u78 78) u79 79) u96 96),(R u68 Z589 68),(R u68 Z589 68)⟩,⟨(R u91 Z1424 91),Z6781,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R (R u111 Z2448 111) u112 112),Z7586,(R (R u111 Z2448 111) u112 112),(R (R u111 Z2448 111) u112 112)⟩,Z3441⟩,⟨⟨Z864,(R (R Z5016 u79 79) u106 106),Z864,Z864⟩,⟨(R Z1735 u50 50),Z6944,(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R u117 Z2745 117),Z3756⟩⟩,⟨⟨⟨(R u68 Z171 68),(R Z4108 u79 79),(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1129,(R (R Z5544 u106 106) u112 112),Z1129,Z1129⟩,⟨Z1976,Z7177,Z1976,Z1976⟩,(R u121 Z2940 121)⟩,⟨⟨(R u1 Z389 1),(R (R Z4456 u32 32) u96 96),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1299,Z6145,Z1299,Z1299⟩,⟨(R u111 Z2222 111),Z7400,(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u128 Z3196 128)⟩,⟨⟨(R Z651 u79 79),(R Z4795 u78 78),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨Z1479,Z6842,Z1479,Z1479⟩,⟨(R u114 (R Z2609 u113 113) 114),Z7692,(R u114 (R Z2609 u113 113) 114),(R u114 (R Z2609 u113 113) 114)⟩,Z3527⟩,⟨⟨(R u4 Z976 4),(R (R Z5124 u32 32) u96 96),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1816,Z6992,Z1816,Z1816⟩,(R u117 (R u114 Z2784 114) 117),Z3827⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3876,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u53 Z1027 53),(R (R Z5246 u32 32) u96 96),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨(R u68 Z1862 68),Z7058,(R u68 Z1862 68),(R u68 Z1862 68)⟩,(R u117 Z2836 117)⟩,⟨⟨Z258,Z4258,Z258,Z258⟩,⟨Z1172,(R (R Z5607 u32 32) u96 96),Z1172,Z1172⟩,⟨Z2033,Z7242,Z2033,Z2033⟩,(R u57 Z3002 57)⟩,⟨⟨(R Z490 u106 106),Z4536,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1338,(R Z6660 u46 46),Z1338,Z1338⟩,⟨(R (R Z2291 u106 106) u112 112),Z7451,(R (R Z2291 u106 106) u112 112),(R (R Z2291 u106 106) u112 112)⟩,(R u128 Z3292 128)⟩,⟨⟨Z711,(R (R Z4859 u78 78) u106 106),Z711,Z711⟩,⟨Z1531,Z6902,Z1531,Z1531⟩,⟨(R u114 Z2693 114),Z7825,(R u114 Z2693 114),(R u114 Z2693 114)⟩,Z3596⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z3988 u78 78),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨Z1088,Z5339,Z1088,Z1088⟩,⟨(R u117 Z1917 117),Z7084,(R u117 Z1917 117),(R u117 Z1917 117)⟩,(R u128 Z2893 128)⟩,⟨⟨(R Z328 u79 79),Z4380,(R Z328 u79 79),(R Z328 u79 79)⟩,⟨Z1209,(R (R Z5630 u32 32) u96 96),Z1209,Z1209⟩,⟨(R Z2080 u112 112),Z7300,(R Z2080 u112 112),(R Z2080 u112 112)⟩,Z3072⟩,⟨⟨(R u4 Z560 4),(R Z4660 u112 112),(R u4 Z560 4),(R u4 Z560 4)⟩,⟨(R u91 Z1388 91),Z6742,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u111 Z2336 111),Z7502,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3373⟩,⟨⟨(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R (R Z4981 u32 32) u79 79) u96 96) u106 106),(R (R (R Z805 u78 78) u79 79) u96 96),(R (R (R Z805 u78 78) u79 79) u96 96)⟩,⟨Z1594,Z6926,Z1594,Z1594⟩,(R u53 Z2728 53),Z3710⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4056 u79 79),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1117,(R (R Z5509 u32 32) u96 96),Z1117,Z1117⟩,⟨Z1963,Z7131,Z1963,Z1963⟩,(R u57 Z2921 57)⟩,⟨⟨(R u68 Z361 68),(R (R Z4435 u32 32) u96 96),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u121 (R u91 Z1265 91) 121),(R (R Z5773 u106 106) u112 112),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,⟨(R Z2159 u46 46),Z7357,(R Z2159 u46 46),(R Z2159 u46 46)⟩,(R u57 (R u53 Z3122 53) 57)⟩,⟨⟨Z602,(R (R Z4742 u78 78) u79 79),Z602,Z602⟩,⟨Z1436,Z6787,Z1436,Z1436⟩,⟨(R (R u111 (R Z2452 u79 79) 111) u112 112),Z7634,(R (R u111 (R Z2452 u79 79) 111) u112 112),(R (R u111 (R Z2452 u79 79) 111) u112 112)⟩,Z3458⟩,⟨⟨Z901,(R Z5032 u79 79),Z901,Z901⟩,⟨Z1765,Z6961,Z1765,Z1765⟩,(R u117 (R Z2752 u113 113) 117),Z3761⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4120 u79 79),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1135,Z5582,Z1135,Z1135⟩,⟨Z2000,Z7182,Z2000,Z2000⟩,Z2946⟩,⟨⟨(R u65 Z418 65),(R (R Z4462 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1311,(R Z6220 u46 46),Z1311,Z1311⟩,⟨(R u111 Z2232 111),(R Z7419 u46 46),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u128 Z3200 128)⟩,⟨⟨Z657,(R (R (R Z4826 u32 32) u78 78) u96 96),Z657,Z657⟩,⟨Z1495,(R Z6852 u46 46),Z1495,Z1495⟩,⟨Z2621,Z7736,Z2621,Z2621⟩,Z3546⟩,⟨⟨(R u4 Z984 4),(R Z5154 u106 106),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u4 Z1825 4),Z7004,(R u4 Z1825 4),(R u4 Z1825 4)⟩,(R u117 Z2788 117),Z3833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3880,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u117 Z1056 117),Z5264,(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨(R u53 Z1874 53),(R Z7064 u46 46),(R u53 Z1874 53),(R u53 Z1874 53)⟩,(R u117 Z2846 117)⟩,⟨⟨(R Z276 u78 78),(R (R Z4264 u32 32) u96 96),(R Z276 u78 78),(R Z276 u78 78)⟩,⟨Z1178,(R (R (R Z5612 u32 32) u96 96) u106 106),Z1178,Z1178⟩,⟨Z2044,Z7252,Z2044,Z2044⟩,(R u121 Z3026 121)⟩,⟨⟨(R Z514 u27 27),(R (R Z4564 u106 106) u112 112),(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u91 Z1369 91),Z6716,(R u91 Z1369 91),(R u91 Z1369 91)⟩,⟨(R (R Z2316 u46 46) u47 47),Z7459,(R (R Z2316 u46 46) u47 47),(R (R Z2316 u46 46) u47 47)⟩,(R u128 (R (R Z3313 u96 96) u112 112) 128)⟩,⟨⟨Z719,(R Z4879 u78 78),Z719,Z719⟩,⟨(R (R Z1547 u78 78) u96 96),Z6907,(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,(R u114 Z2704 114),Z3642⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R (R Z3999 u32 32) u78 78) u96 96),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1100,(R (R Z5344 u32 32) u96 96),Z1100,Z1100⟩,⟨(R Z1945 u46 46),Z7098,(R Z1945 u46 46),(R Z1945 u46 46)⟩,(R u128 Z2899 128)⟩,⟨⟨(R Z333 u79 79),(R (R Z4422 u32 32) u96 96),(R Z333 u79 79),(R Z333 u79 79)⟩,⟨Z1218,(R (R (R Z5635 u32 32) u96 96) u112 112),Z1218,Z1218⟩,⟨(R u57 Z2086 57),Z7305,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u128 Z3083 128)⟩,⟨⟨(R u4 Z566 4),Z4702,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R u91 Z1392 91),(R Z6760 u46 46),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R (R (R Z2397 u78 78) u106 106) u112 112),(R Z7518 u46 46),(R (R (R Z2397 u78 78) u106 106) u112 112),(R (R (R Z2397 u78 78) u106 106) u112 112)⟩,Z3386⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z4986 u32 32) u79 79) u96 96),(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u65 Z1689 65),Z6934,(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R u53 Z2735 53),Z3722⟩⟩,⟨⟨⟨(R u68 Z163 68),(R (R (R Z4070 u32 32) u79 79) u96 96),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1121,(R (R Z5513 u32 32) u96 96),Z1121,Z1121⟩,⟨Z1968,(R Z7141 u46 46),Z1968,Z1968⟩,(R u57 Z2928 57)⟩,⟨⟨(R u68 Z371 68),(R (R (R Z4442 u32 32) u96 96) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u121 (R u91 Z1274 91) 121),Z5866,(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,⟨Z2189,(R Z7366 u46 46),Z2189,Z2189⟩,(R u121 (R u117 Z3148 117) 121)⟩,⟨⟨Z620,(R (R Z4747 u78 78) u79 79),Z620,Z620⟩,⟨Z1470,Z6800,Z1470,Z1470⟩,⟨(R (R (R Z2478 u46 46) u47 47) u64 64),Z7647,(R (R (R Z2478 u46 46) u47 47) u64 64),(R (R (R Z2478 u46 46) u47 47) u64 64)⟩,Z3469⟩,⟨⟨Z924,(R (R Z5102 u32 32) u96 96),Z924,Z924⟩,⟨Z1793,Z6971,Z1793,Z1793⟩,(R u53 Z2757 53),Z3789⟩⟩,⟨⟨⟨(R u65 Z207 65),(R (R Z4139 u32 32) u96 96),(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1153,(R (R Z5589 u32 32) u96 96),Z1153,Z1153⟩,⟨Z2007,Z7190,Z2007,Z2007⟩,(R u57 Z2952 57)⟩,⟨⟨(R u65 Z427 65),(R (R Z4468 u32 32) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1319,Z6312,Z1319,Z1319⟩,⟨Z2242,Z7428,Z2242,Z2242⟩,(R (R Z3232 u47 47) u64 64)⟩,⟨⟨Z664,(R (R (R Z4830 u32 32) u78 78) u96 96),Z664,Z664⟩,⟨Z1499,(R Z6874 u46 46),Z1499,Z1499⟩,⟨Z2646,Z7754,Z2646,Z2646⟩,Z3566⟩,⟨⟨(R u4 Z990 4),(R (R Z5222 u32 32) u96 96),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u4 Z1833 4),(R Z7023 u46 46),(R u4 Z1833 4),(R u4 Z1833 4)⟩,(R u53 Z2808 53),Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3861,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u68 Z1008 68),(R (R Z5238 u32 32) u96 96),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R u68 Z1848 68),Z7042,(R u68 Z1848 68),(R u68 Z1848 68)⟩,(R u53 Z2819 53)⟩,⟨⟨(R u65 Z218 65),(R (R Z4201 u32 32) u96 96),(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1161,(R (R Z5597 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u111 Z2014 111),Z7196,(R u111 Z2014 111),(R u111 Z2014 111)⟩,(R u121 Z2976 121)⟩,⟨⟨Z440,Z4494,Z440,Z440⟩,⟨Z1328,(R Z6480 u46 46),Z1328,Z1328⟩,⟨Z2254,Z7439,Z2254,Z2254⟩,(R u128 (R u111 Z3243 111) 128)⟩,⟨⟨(R Z676 u46 46),(R (R (R Z4836 u32 32) u78 78) u96 96),(R Z676 u46 46),(R Z676 u46 46)⟩,⟨Z1508,Z6888,Z1508,Z1508⟩,⟨(R Z2665 u113 113),(R Z7787 u46 46),(R Z2665 u113 113),(R Z2665 u113 113)⟩,Z3583⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3885,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u117 Z1065 117),Z5283,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨(R u117 Z1903 117),Z7072,(R u117 Z1903 117),(R u117 Z1903 117)⟩,Z2869⟩,⟨⟨Z302,(R Z4288 u112 112),Z302,Z302⟩,⟨Z1186,(R (R (R Z5618 u32 32) u96 96) u112 112),Z1186,Z1186⟩,⟨Z2062,(R Z7279 u46 46),Z2062,Z2062⟩,(R u121 Z3037 121)⟩,⟨⟨(R Z541 u79 79),Z4602,(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u91 Z1377 91),Z6733,(R u91 Z1377 91),(R u91 Z1377 91)⟩,⟨(R u111 Z2322 111),Z7474,(R u111 Z2322 111),(R u111 Z2322 111)⟩,Z3337⟩,⟨⟨Z758,(R (R (R Z4924 u32 32) u79 79) u96 96),Z758,Z758⟩,⟨Z1553,Z6917,Z1553,Z1553⟩,(R u53 Z2721 53),Z3675⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R (R Z4012 u78 78) u106 106),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨Z1107,(R Z5373 u106 106),Z1107,Z1107⟩,⟨(R Z1950 u46 46),Z7113,(R Z1950 u46 46),(R Z1950 u46 46)⟩,(R u128 Z2905 128)⟩,⟨⟨(R u4 Z341 4),(R (R Z4428 u32 32) u96 96),(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1231,(R (R Z5645 u32 32) u96 96),Z1231,Z1231⟩,⟨(R u121 Z2125 121),Z7333,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u128 Z3091 128)⟩,⟨⟨(R u68 Z583 68),Z4728,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨(R Z1420 u32 32),Z6774,(R Z1420 u32 32),(R Z1420 u32 32)⟩,⟨(R u111 Z2439 111),Z7567,(R u111 Z2439 111),(R u111 Z2439 111)⟩,Z3427⟩,⟨⟨(R u65 Z845 65),(R Z5008 u79 79),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),Z6940,(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R u117 Z2741 117),Z3738⟩⟩,⟨⟨⟨(R u68 Z168 68),(R (R Z4084 u79 79) u106 106),(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1126,(R (R Z5519 u32 32) u96 96),Z1126,Z1126⟩,⟨Z1973,Z7173,Z1973,Z1973⟩,(R u121 Z2935 121)⟩,⟨⟨(R u68 Z379 68),(R (R Z4452 u32 32) u96 96),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1288,Z6044,Z1288,Z1288⟩,⟨Z2219,(R Z7388 u46 46),Z2219,Z2219⟩,(R (R Z3181 u46 46) u64 64)⟩,⟨⟨(R (R Z648 u78 78) u79 79),(R (R Z4758 u78 78) u106 106),(R (R Z648 u78 78) u79 79),(R (R Z648 u78 78) u79 79)⟩,⟨Z1475,Z6829,Z1475,Z1475⟩,⟨(R u114 Z2602 114),(R Z7678 u46 46),(R u114 Z2602 114),(R u114 Z2602 114)⟩,Z3501⟩,⟨⟨Z966,(R (R Z5119 u32 32) u96 96),Z966,Z966⟩,⟨Z1813,Z6982,Z1813,Z1813⟩,(R u117 Z2781 117),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3873,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u68 Z1015 68),(R (R Z5243 u32 32) u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R u68 Z1857 68),Z7053,(R u68 Z1857 68),(R u68 Z1857 68)⟩,(R u117 Z2833 117)⟩,⟨⟨Z248,(R Z4214 u106 106),Z248,Z248⟩,⟨Z1166,(R (R Z5604 u32 32) u96 96),Z1166,Z1166⟩,⟨Z2026,Z7227,Z2026,Z2026⟩,Z2999⟩,⟨⟨Z469,(R Z4516 u106 106),Z469,Z469⟩,⟨Z1335,Z6577,Z1335,Z1335⟩,⟨Z2278,Z7447,Z2278,Z2278⟩,(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨Z707,(R (R Z4852 u78 78) u112 112),Z707,Z707⟩,⟨Z1518,Z6894,Z1518,Z1518⟩,⟨Z2684,Z7818,Z2684,Z2684⟩,Z3591⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z3976 u78 78) u79 79),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1076,(R (R Z5327 u32 32) u96 96),Z1076,Z1076⟩,⟨(R u117 Z1911 117),(R Z7078 u46 46),(R u117 Z1911 117),(R u117 Z1911 117)⟩,(R Z2883 u64 64)⟩,⟨⟨Z311,(R (R Z4369 u32 32) u96 96),Z311,Z311⟩,⟨(R Z1204 u32 32),(R (R (R Z5625 u32 32) u96 96) u112 112),(R Z1204 u32 32),(R Z1204 u32 32)⟩,⟨(R Z2077 u112 112),Z7297,(R Z2077 u112 112),(R Z2077 u112 112)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u4 Z554 4),Z4632,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨(R u91 Z1384 91),Z6738,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2330,Z7491,Z2330,Z2330⟩,Z3355⟩,⟨⟨Z765,(R Z4978 u79 79),Z765,Z765⟩,⟨Z1573,Z6922,Z1573,Z1573⟩,(R u53 Z2725 53),Z3691⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4040 u78 78),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1114,(R Z5402 u112 112),Z1114,Z1114⟩,⟨Z1959,Z7123,Z1959,Z1959⟩,(R u57 Z2917 57)⟩,⟨⟨(R u4 Z351 4),(R (R (R Z4432 u32 32) u96 96) u106 106),(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1235,(R (R Z5652 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2151,(R Z7349 u46 46),Z2151,Z2151⟩,Z3102⟩,⟨⟨(R u68 Z590 68),(R (R Z4739 u78 78) u79 79),(R u68 Z590 68),(R u68 Z590 68)⟩,⟨(R u91 Z1429 91),Z6782,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R (R u111 (R Z2449 u79 79) 111) u112 112),Z7592,(R (R u111 (R Z2449 u79 79) 111) u112 112),(R (R u111 (R Z2449 u79 79) 111) u112 112)⟩,Z3451⟩,⟨⟨Z885,(R (R Z5017 u79 79) u106 106),Z885,Z885⟩,⟨(R u114 Z1744 114),Z6947,(R u114 Z1744 114),(R u114 Z1744 114)⟩,(R u117 Z2749 117),Z3758⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4112 u79 79),(R u68 Z172 68),(R u68 Z172 68)⟩,⟨Z1130,(R Z5550 u106 106),Z1130,Z1130⟩,⟨Z1977,Z7178,Z1977,Z1977⟩,(R u121 Z2941 121)⟩,⟨⟨(R u1 Z392 1),(R (R Z4457 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1300,Z6149,Z1300,Z1300⟩,⟨Z2223,Z7401,Z2223,Z2223⟩,(R u128 Z3197 128)⟩,⟨⟨Z653,(R (R (R Z4813 u32 32) u78 78) u96 96),Z653,Z653⟩,⟨Z1481,Z6843,Z1481,Z1481⟩,⟨(R u114 (R Z2610 u113 113) 114),Z7699,(R u114 (R Z2610 u113 113) 114),(R u114 (R Z2610 u113 113) 114)⟩,Z3531⟩,⟨⟨(R u4 Z978 4),(R (R Z5125 u32 32) u96 96),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1817,Z6996,Z1817,Z1817⟩,(R u117 (R u114 Z2785 114) 117),Z3828⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3877,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u53 Z1032 53),Z5247,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨(R u68 Z1863 68),Z7059,(R u68 Z1863 68),(R u68 Z1863 68)⟩,(R u117 Z2843 117)⟩,⟨⟨Z264,(R (R Z4261 u32 32) u96 96),Z264,Z264⟩,⟨Z1174,(R (R (R Z5608 u32 32) u96 96) u106 106),Z1174,Z1174⟩,⟨Z2035,Z7243,Z2035,Z2035⟩,(R u57 Z3010 57)⟩,⟨⟨(R (R Z491 u78 78) u106 106),Z4548,(R (R Z491 u78 78) u106 106),(R (R Z491 u78 78) u106 106)⟩,⟨Z1339,(R Z6673 u46 46),Z1339,Z1339⟩,⟨(R Z2292 u106 106),Z7455,(R Z2292 u106 106),(R Z2292 u106 106)⟩,(R u128 Z3295 128)⟩,⟨⟨Z713,(R (R Z4864 u78 78) u106 106),Z713,Z713⟩,⟨Z1533,Z6904,Z1533,Z1533⟩,⟨(R u114 Z2694 114),(R Z7833 u46 46),(R u114 Z2694 114),(R u114 Z2694 114)⟩,Z3613⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z3996 u78 78),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨Z1090,(R (R Z5340 u32 32) u96 96),Z1090,Z1090⟩,⟨Z1919,Z7085,Z1919,Z1919⟩,(R u128 Z2894 128)⟩,⟨⟨(R Z329 u79 79),(R Z4382 u106 106),(R Z329 u79 79),(R Z329 u79 79)⟩,⟨Z1211,(R (R Z5631 u32 32) u96 96),Z1211,Z1211⟩,⟨(R Z2081 u112 112),Z7301,(R Z2081 u112 112),(R Z2081 u112 112)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u4 Z561 4),(R Z4668 u112 112),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u91 Z1389 91),(R Z6744 u46 46),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2346,Z7503,Z2346,Z2346⟩,Z3382⟩,⟨⟨(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z4982 u32 32) u79 79) u96 96),(R (R (R Z806 u78 78) u79 79) u112 112),(R (R (R Z806 u78 78) u79 79) u112 112)⟩,⟨(R u91 Z1597 91),Z6927,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u53 Z2729 53),Z3713⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4060 u79 79),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1118,(R (R Z5510 u32 32) u96 96),Z1118,Z1118⟩,⟨Z1964,Z7132,Z1964,Z1964⟩,(R u57 Z2922 57)⟩,⟨⟨(R u68 Z365 68),(R (R Z4437 u32 32) u96 96),(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u121 Z1268 121),Z5814,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2160,(R Z7358 u46 46),Z2160,Z2160⟩,(R u57 (R u53 Z3123 53) 57)⟩,⟨⟨Z603,(R (R Z4743 u78 78) u79 79),Z603,Z603⟩,⟨(R Z1446 u96 96),Z6788,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2472,(R Z7639 u46 46),Z2472,Z2472⟩,Z3460⟩,⟨⟨(R u114 Z908 114),(R Z5053 u79 79),(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1782,Z6964,Z1782,Z1782⟩,Z2753,Z3762⟩⟩,⟨⟨⟨(R u1 Z186 1),Z4128,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1137,Z5586,Z1137,Z1137⟩,⟨(R Z2001 u47 47),Z7183,(R Z2001 u47 47),(R Z2001 u47 47)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u65 Z421 65),(R (R Z4464 u32 32) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1313,Z6236,Z1313,Z1313⟩,⟨(R u111 Z2233 111),Z7423,(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3203⟩,⟨⟨Z658,(R (R (R Z4827 u32 32) u78 78) u96 96),Z658,Z658⟩,⟨Z1496,(R Z6859 u46 46),Z1496,Z1496⟩,⟨Z2623,(R Z7737 u46 46),Z2623,Z2623⟩,Z3547⟩,⟨⟨(R u4 Z986 4),Z5162,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u4 Z1827 4),(R Z7005 u46 46),(R u4 Z1827 4),(R u4 Z1827 4)⟩,(R u117 Z2789 117),Z3835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3881,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1058 117),Z5266,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨(R u53 Z1879 53),Z7066,(R u53 Z1879 53),(R u53 Z1879 53)⟩,(R u117 Z2847 117)⟩,⟨⟨(R Z279 u78 78),Z4268,(R Z279 u78 78),(R Z279 u78 78)⟩,⟨Z1179,(R (R (R Z5613 u32 32) u96 96) u106 106),Z1179,Z1179⟩,⟨Z2050,(R Z7253 u46 46),Z2050,Z2050⟩,(R u121 Z3027 121)⟩,⟨⟨Z515,(R Z4572 u106 106),Z515,Z515⟩,⟨(R u91 Z1370 91),Z6719,(R u91 Z1370 91),(R u91 Z1370 91)⟩,⟨(R (R Z2318 u46 46) u47 47),Z7462,(R (R Z2318 u46 46) u47 47),(R (R Z2318 u46 46) u47 47)⟩,(R u128 (R (R Z3314 u96 96) u112 112) 128)⟩,⟨⟨Z722,(R (R Z4885 u78 78) u112 112),Z722,Z722⟩,⟨(R Z1548 u96 96),Z6908,(R Z1548 u96 96),(R Z1548 u96 96)⟩,(R u114 Z2706 114),Z3645⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R (R (R Z4000 u32 32) u78 78) u96 96),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1101,(R (R (R Z5345 u32 32) u96 96) u112 112),Z1101,Z1101⟩,⟨(R Z1946 u46 46),Z7107,(R Z1946 u46 46),(R Z1946 u46 46)⟩,(R u128 Z2900 128)⟩,⟨⟨Z334,(R (R Z4424 u32 32) u96 96),Z334,Z334⟩,⟨Z1221,(R (R (R Z5636 u32 32) u96 96) u112 112),Z1221,Z1221⟩,⟨(R u57 Z2089 57),Z7309,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u128 Z3084 128)⟩,⟨⟨(R u68 Z574 68),Z4704,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R u91 Z1393 91),Z6764,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R (R Z2398 u78 78) u112 112),Z7522,(R (R Z2398 u78 78) u112 112),(R (R Z2398 u78 78) u112 112)⟩,Z3418⟩,⟨⟨(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z4987 u32 32) u79 79) u96 96),(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u65 Z1692 65),Z6935,(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R u53 Z2736 53),Z3729⟩⟩,⟨⟨⟨(R u68 Z164 68),(R (R (R Z4071 u32 32) u79 79) u96 96),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1122,(R (R (R Z5514 u32 32) u96 96) u112 112),Z1122,Z1122⟩,⟨Z1969,(R Z7154 u46 46),Z1969,Z1969⟩,(R u57 Z2929 57)⟩,⟨⟨(R u68 Z372 68),(R (R (R Z4443 u32 32) u96 96) u112 112),(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u121 (R u91 Z1276 91) 121),Z5992,(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,⟨Z2198,(R Z7373 u46 46),Z2198,Z2198⟩,(R u121 (R u117 Z3149 117) 121)⟩,⟨⟨Z644,(R (R Z4748 u78 78) u79 79),Z644,Z644⟩,⟨Z1471,(R Z6802 u46 46),Z1471,Z1471⟩,⟨(R (R Z2479 u47 47) u64 64),(R Z7648 u46 46),(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3472⟩,⟨⟨(R Z938 u27 27),Z5107,(R Z938 u27 27),(R Z938 u27 27)⟩,⟨Z1799,Z6972,Z1799,Z1799⟩,(R u53 Z2761 53),Z3795⟩⟩,⟨⟨⟨(R u65 Z208 65),(R (R Z4140 u32 32) u96 96),(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1156,(R (R Z5590 u32 32) u96 96),Z1156,Z1156⟩,⟨(R u111 Z2008 111),Z7191,(R u111 Z2008 111),(R u111 Z2008 111)⟩,(R u57 Z2953 57)⟩,⟨⟨(R u65 Z428 65),(R Z4476 u106 106),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1320,(R Z6336 u46 46),Z1320,Z1320⟩,⟨Z2243,Z7429,Z2243,Z2243⟩,(R Z3233 u64 64)⟩,⟨⟨Z666,(R (R (R (R Z4831 u32 32) u78 78) u96 96) u112 112),Z666,Z666⟩,⟨Z1500,(R Z6879 u46 46),Z1500,Z1500⟩,⟨Z2647,(R Z7755 u46 46),Z2647,Z2647⟩,Z3569⟩,⟨⟨(R u68 Z999 68),Z5234,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u4 Z1834 4),(R Z7027 u46 46),(R u4 Z1834 4),(R u4 Z1834 4)⟩,(R u53 Z2809 53),Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3863,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u68 Z1010 68),(R (R Z5239 u32 32) u96 96),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R u68 Z1851 68),Z7044,(R u68 Z1851 68),(R u68 Z1851 68)⟩,(R u53 Z2820 53)⟩,⟨⟨(R u65 Z219 65),(R (R Z4202 u32 32) u96 96),(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1163,(R (R (R Z5598 u32 32) u96 96) u106 106),Z1163,Z1163⟩,⟨(R u111 Z2018 111),Z7197,(R u111 Z2018 111),(R u111 Z2018 111)⟩,(R u121 (R u114 Z2977 114) 121)⟩,⟨⟨Z450,Z4496,Z450,Z450⟩,⟨Z1329,Z6509,Z1329,Z1329⟩,⟨Z2255,(R Z7440 u46 46),Z2255,Z2255⟩,(R u128 Z3244 128)⟩,⟨⟨(R Z677 u46 46),(R (R (R Z4837 u32 32) u78 78) u96 96),(R Z677 u46 46),(R Z677 u46 46)⟩,⟨Z1509,Z6889,Z1509,Z1509⟩,⟨Z2666,Z7803,Z2666,Z2666⟩,Z3585⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3886,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u117 Z1067 117),Z5290,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1905 117),Z7073,(R u117 Z1905 117),(R u117 Z1905 117)⟩,Z2878⟩,⟨⟨Z303,Z4296,Z303,Z303⟩,⟨Z1189,(R (R Z5621 u32 32) u96 96),Z1189,Z1189⟩,⟨Z2066,Z7294,Z2066,Z2066⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z546,Z4614,Z546,Z546⟩,⟨(R u91 Z1378 91),Z6734,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u111 Z2323 111),(R Z7475 u46 46),(R u111 Z2323 111),(R u111 Z2323 111)⟩,Z3341⟩,⟨⟨Z759,(R (R (R Z4939 u32 32) u79 79) u96 96),Z759,Z759⟩,⟨Z1567,Z6919,Z1567,Z1567⟩,(R u53 Z2722 53),Z3680⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4024 u78 78) u112 112),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨Z1108,(R (R Z5375 u106 106) u112 112),Z1108,Z1108⟩,⟨Z1952,(R Z7114 u46 46),Z1952,Z1952⟩,Z2908⟩,⟨⟨(R u4 Z345 4),(R (R (R Z4429 u32 32) u96 96) u106 106),(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1232 u96 96),(R (R Z5647 u32 32) u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R u121 Z2126 121),Z7334,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u128 Z3095 128)⟩,⟨⟨(R u68 Z586 68),(R (R Z4734 u78 78) u79 79),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨(R u91 Z1422 91),(R Z6775 u46 46),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u111 Z2441 111),(R Z7574 u46 46),(R u111 Z2441 111),(R u111 Z2441 111)⟩,Z3428⟩,⟨⟨(R u65 Z849 65),(R (R Z5012 u79 79) u106 106),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1706 u113 113),Z6941,(R Z1706 u113 113),(R Z1706 u113 113)⟩,(R u117 Z2743 117),Z3739⟩⟩,⟨⟨⟨(R u68 Z169 68),(R (R Z4096 u79 79) u112 112),(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1127,(R (R Z5520 u32 32) u96 96),Z1127,Z1127⟩,⟨Z1974,Z7175,Z1974,Z1974⟩,(R u121 Z2937 121)⟩,⟨⟨Z384,(R (R Z4453 u32 32) u96 96),Z384,Z384⟩,⟨Z1291,Z6077,Z1291,Z1291⟩,⟨(R u111 Z2220 111),(R Z7393 u46 46),(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R (R Z3182 u46 46) u64 64)⟩,⟨⟨(R (R Z649 u78 78) u79 79),(R (R (R Z4771 u32 32) u78 78) u96 96),(R (R Z649 u78 78) u79 79),(R (R Z649 u78 78) u79 79)⟩,⟨Z1476,(R Z6835 u46 46),Z1476,Z1476⟩,⟨(R u114 (R Z2607 u113 113) 114),Z7688,(R u114 (R Z2607 u113 113) 114),(R u114 (R Z2607 u113 113) 114)⟩,Z3503⟩,⟨⟨Z970,(R (R (R Z5120 u32 32) u96 96) u112 112),Z970,Z970⟩,⟨Z1814,Z6985,Z1814,Z1814⟩,(R u117 Z2782 117),Z3823⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3874,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u68 Z1016 68),(R (R Z5244 u32 32) u96 96),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨(R u68 Z1859 68),Z7056,(R u68 Z1859 68),(R u68 Z1859 68)⟩,(R u117 Z2834 117)⟩,⟨⟨Z249,(R Z4228 u112 112),Z249,Z249⟩,⟨Z1167,(R (R Z5605 u32 32) u96 96),Z1167,Z1167⟩,⟨Z2030,Z7229,Z2030,Z2030⟩,(R u57 Z3000 57)⟩,⟨⟨(R Z487 u78 78),(R Z4528 u112 112),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨Z1336,(R Z6640 u46 46),Z1336,Z1336⟩,⟨(R (R Z2289 u106 106) u112 112),Z7448,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,(R u111 Z3256 111)⟩,⟨⟨Z708,(R Z4855 u78 78),Z708,Z708⟩,⟨Z1519,(R Z6897 u46 46),Z1519,Z1519⟩,⟨Z2691,Z7821,Z2691,Z2691⟩,Z3593⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z3984 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1079,(R Z5333 u112 112),Z1079,Z1079⟩,⟨(R u117 Z1913 117),Z7080,(R u117 Z1913 117),(R u117 Z1913 117)⟩,(R u128 Z2890 128)⟩,⟨⟨Z317,(R (R Z4370 u32 32) u96 96),Z317,Z317⟩,⟨(R Z1207 u32 32),(R (R Z5627 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨(R Z2078 u112 112),Z7298,(R Z2078 u112 112),(R Z2078 u112 112)⟩,Z3052⟩,⟨⟨(R u4 Z555 4),Z4642,(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u91 Z1385 91),Z6739,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u111 Z2332 111),Z7496,(R u111 Z2332 111),(R u111 Z2332 111)⟩,Z3357⟩,⟨⟨Z767,(R (R (R Z4979 u32 32) u79 79) u96 96),Z767,Z767⟩,⟨(R u91 Z1590 91),Z6923,(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u53 Z2726 53),Z3707⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z4044 u78 78),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1115,Z5413,Z1115,Z1115⟩,⟨Z1961,(R Z7124 u46 46),Z1961,Z1961⟩,(R u57 Z2918 57)⟩,⟨⟨(R u4 Z352 4),(R (R Z4433 u32 32) u96 96),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R u57 Z1242 57),Z5750,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2157 u46 46),Z7353,(R Z2157 u46 46),(R Z2157 u46 46)⟩,(R u57 (R u53 Z3110 53) 57)⟩,⟨⟨(R u68 Z592 68),(R (R Z4740 u78 78) u79 79),(R u68 Z592 68),(R u68 Z592 68)⟩,⟨(R u91 Z1430 91),Z6783,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R (R u111 (R Z2450 u79 79) 111) u112 112),(R Z7601 u46 46),(R (R u111 (R Z2450 u79 79) 111) u112 112),(R (R u111 (R Z2450 u79 79) 111) u112 112)⟩,Z3454⟩,⟨⟨Z895,(R (R Z5018 u79 79) u106 106),Z895,Z895⟩,⟨(R u114 Z1750 114),Z6952,(R u114 Z1750 114),(R u114 Z1750 114)⟩,(R u117 Z2750 117),Z3759⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4116 u79 79),(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1132,(R Z5570 u112 112),Z1132,Z1132⟩,⟨Z1984,Z7179,Z1984,Z1984⟩,(R u121 Z2944 121)⟩,⟨⟨(R u1 Z398 1),(R (R Z4458 u32 32) u96 96),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1302,Z6172,Z1302,Z1302⟩,⟨(R u111 Z2226 111),Z7405,(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R u128 Z3198 128)⟩,⟨⟨Z654,(R Z4822 u78 78),Z654,Z654⟩,⟨Z1485,(R Z6844 u46 46),Z1485,Z1485⟩,⟨(R u114 (R Z2611 u113 113) 114),Z7703,(R u114 (R Z2611 u113 113) 114),(R u114 (R Z2611 u113 113) 114)⟩,Z3538⟩,⟨⟨(R u4 Z980 4),(R (R Z5126 u32 32) u96 96),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1818,(R Z6997 u46 46),Z1818,Z1818⟩,(R u117 (R u114 Z2786 114) 117),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3878,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u53 Z1038 53),(R Z5251 u112 112),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨(R u68 Z1864 68),Z7060,(R u68 Z1864 68),(R u68 Z1864 68)⟩,(R u117 Z2844 117)⟩,⟨⟨Z270,(R (R Z4262 u32 32) u96 96),Z270,Z270⟩,⟨Z1176,(R (R (R Z5609 u32 32) u96 96) u106 106),Z1176,Z1176⟩,⟨Z2038,Z7246,Z2038,Z2038⟩,(R u57 Z3011 57)⟩,⟨⟨(R (R Z492 u78 78) u106 106),Z4552,(R (R Z492 u78 78) u106 106),(R (R Z492 u78 78) u106 106)⟩,⟨Z1340,(R Z6675 u46 46),Z1340,Z1340⟩,⟨(R (R Z2294 u106 106) u112 112),Z7456,(R (R Z2294 u106 106) u112 112),(R (R Z2294 u106 106) u112 112)⟩,(R u128 Z3301 128)⟩,⟨⟨Z716,(R (R Z4865 u78 78) u106 106),Z716,Z716⟩,⟨Z1535,Z6905,Z1535,Z1535⟩,⟨Z2697,Z7835,Z2697,Z2697⟩,Z3620⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R (R (R Z3997 u32 32) u78 78) u96 96),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨Z1098,(R (R (R Z5342 u32 32) u96 96) u106 106),Z1098,Z1098⟩,⟨Z1924,Z7087,Z1924,Z1924⟩,(R u128 Z2896 128)⟩,⟨⟨Z330,(R Z4396 u112 112),Z330,Z330⟩,⟨Z1212,(R (R (R Z5633 u32 32) u96 96) u112 112),Z1212,Z1212⟩,⟨(R Z2082 u112 112),Z7302,(R Z2082 u112 112),(R Z2082 u112 112)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u4 Z563 4),(R Z4672 u112 112),(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R u91 Z1390 91),Z6746,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2382,Z7512,Z2382,Z2382⟩,Z3384⟩,⟨⟨(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R Z4983 u32 32) u79 79) u96 96),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z807 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R (R Z1603 u79 79) u96 96),(R Z6928 u46 46),(R (R Z1603 u79 79) u96 96),(R (R Z1603 u79 79) u96 96)⟩,(R u53 Z2731 53),Z3718⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z4068 u79 79),(R u68 Z161 68),(R u68 Z161 68)⟩,⟨Z1119,(R (R (R Z5511 u32 32) u96 96) u106 106),Z1119,Z1119⟩,⟨Z1965,(R Z7133 u46 46),Z1965,Z1965⟩,(R u57 Z2926 57)⟩,⟨⟨(R u68 Z366 68),(R (R Z4440 u32 32) u96 96),(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u121 Z1270 121),(R Z5822 u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2161 u46 46),Z7360,(R Z2161 u46 46),(R Z2161 u46 46)⟩,(R u121 (R u117 Z3136 117) 121)⟩,⟨⟨Z609,(R (R (R Z4744 u78 78) u79 79) u112 112),Z609,Z609⟩,⟨Z1447,(R Z6789 u46 46),Z1447,Z1447⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z7641,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,Z3462⟩,⟨⟨Z911,(R (R Z5060 u32 32) u96 96),Z911,Z911⟩,⟨Z1787,Z6965,Z1787,Z1787⟩,(R u53 Z2755 53),Z3763⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4137 u32 32) u96 96),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1146,(R (R Z5587 u32 32) u96 96),Z1146,Z1146⟩,⟨(R Z2003 u47 47),(R Z7184 u46 46),(R Z2003 u47 47),(R Z2003 u47 47)⟩,(R u57 Z2949 57)⟩,⟨⟨(R u65 Z422 65),(R (R Z4465 u32 32) u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1315,Z6256,Z1315,Z1315⟩,⟨(R u111 Z2234 111),Z7424,(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3209⟩,⟨⟨Z660,(R (R (R (R Z4828 u32 32) u78 78) u96 96) u106 106),Z660,Z660⟩,⟨Z1497,(R Z6865 u46 46),Z1497,Z1497⟩,⟨Z2634,Z7743,Z2634,Z2634⟩,Z3550⟩,⟨⟨(R u4 Z987 4),(R Z5177 u112 112),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u4 Z1828 4),(R Z7018 u46 46),(R u4 Z1828 4),(R u4 Z1828 4)⟩,Z2806,Z3837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3882,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u117 Z1059 117),(R (R Z5270 u106 106) u112 112),(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨(R u53 Z1885 53),Z7068,(R u53 Z1885 53),(R u53 Z1885 53)⟩,(R u117 Z2848 117)⟩,⟨⟨(R Z280 u78 78),Z4272,(R Z280 u78 78),(R Z280 u78 78)⟩,⟨Z1180,(R (R (R Z5614 u32 32) u96 96) u106 106),Z1180,Z1180⟩,⟨Z2052,Z7260,Z2052,Z2052⟩,(R u121 Z3028 121)⟩,⟨⟨(R Z517 u27 27),(R Z4578 u106 106),(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u91 Z1372 91),Z6725,(R u91 Z1372 91),(R u91 Z1372 91)⟩,⟨(R (R Z2319 u46 46) u47 47),Z7463,(R (R Z2319 u46 46) u47 47),(R (R Z2319 u46 46) u47 47)⟩,(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩,⟨⟨(R Z727 u47 47),(R Z4899 u78 78),(R Z727 u47 47),(R Z727 u47 47)⟩,⟨(R (R Z1549 u78 78) u96 96),Z6910,(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,Z2709,Z3647⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4004 u78 78),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1103,(R (R Z5348 u32 32) u96 96),Z1103,Z1103⟩,⟨Z1947,Z7108,Z1947,Z1947⟩,(R u128 Z2902 128)⟩,⟨⟨(R u4 Z335 4),(R (R Z4425 u32 32) u96 96),(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1224,(R (R (R Z5637 u32 32) u96 96) u112 112),Z1224,Z1224⟩,⟨(R u57 Z2095 57),Z7315,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u128 Z3085 128)⟩,⟨⟨(R u68 Z577 68),Z4708,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,Z6767,Z1394,Z1394⟩,⟨(R (R Z2399 u78 78) u106 106),Z7525,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,Z3422⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4988 u32 32) u79 79) u96 96),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1694 65),Z6936,(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R u117 Z2737 117),Z3733⟩⟩,⟨⟨⟨(R u68 Z165 68),(R (R (R Z4072 u32 32) u79 79) u96 96),(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1123,(R (R Z5516 u32 32) u96 96),Z1123,Z1123⟩,⟨Z1970,(R Z7159 u46 46),Z1970,Z1970⟩,(R u121 Z2930 121)⟩,⟨⟨(R u68 Z373 68),(R (R (R Z4444 u32 32) u96 96) u112 112),(R u68 Z373 68),(R u68 Z373 68)⟩,⟨(R u121 (R u91 Z1277 91) 121),(R Z6016 u46 46),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,⟨(R Z2210 u47 47),(R Z7379 u46 46),(R Z2210 u47 47),(R Z2210 u47 47)⟩,Z3158⟩,⟨⟨Z645,(R (R Z4749 u78 78) u79 79),Z645,Z645⟩,⟨Z1472,(R Z6814 u46 46),Z1472,Z1472⟩,⟨(R u57 (R u53 Z2518 53) 57),Z7655,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,Z3489⟩,⟨⟨(R u91 Z954 91),(R (R Z5116 u32 32) u96 96),(R u91 Z954 91),(R u91 Z954 91)⟩,⟨Z1802,Z6976,Z1802,Z1802⟩,(R u53 Z2762 53),Z3799⟩⟩,⟨⟨⟨(R u65 Z212 65),Z4142,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1157,(R (R (R Z5591 u32 32) u96 96) u112 112),Z1157,Z1157⟩,⟨(R u111 Z2011 111),Z7192,(R u111 Z2011 111),(R u111 Z2011 111)⟩,(R u57 Z2956 57)⟩,⟨⟨(R u65 Z430 65),Z4478,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1322,Z6377,Z1322,Z1322⟩,⟨Z2245,(R Z7430 u46 46),Z2245,Z2245⟩,(R (R Z3234 u47 47) u64 64)⟩,⟨⟨Z669,(R (R (R Z4833 u32 32) u78 78) u96 96),Z669,Z669⟩,⟨Z1505,Z6884,Z1505,Z1505⟩,⟨Z2649,(R Z7759 u46 46),Z2649,Z2649⟩,Z3570⟩,⟨⟨(R u68 Z1002 68),(R (R Z5235 u32 32) u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u4 Z1836 4),(R Z7032 u46 46),(R u4 Z1836 4),(R u4 Z1836 4)⟩,(R u53 Z2810 53),Z3858⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3866,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u68 Z1012 68),(R (R (R Z5240 u32 32) u96 96) u112 112),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R u68 Z1853 68),Z7048,(R u68 Z1853 68),(R u68 Z1853 68)⟩,(R u53 Z2821 53)⟩,⟨⟨Z225,(R (R Z4204 u32 32) u96 96),Z225,Z225⟩,⟨Z1164,(R (R Z5600 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u111 Z2021 111),(R Z7198 u46 46),(R u111 Z2021 111),(R u111 Z2021 111)⟩,(R u121 Z2979 121)⟩,⟨⟨Z459,Z4500,Z459,Z459⟩,⟨Z1330,Z6549,Z1330,Z1330⟩,⟨Z2266,Z7442,Z2266,Z2266⟩,(R u128 (R u111 Z3245 111) 128)⟩,⟨⟨(R Z678 u46 46),(R Z4838 u78 78),(R Z678 u46 46),(R Z678 u46 46)⟩,⟨Z1510,Z6891,Z1510,Z1510⟩,⟨Z2671,Z7806,Z2671,Z2671⟩,Z3586⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z3894 u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u117 Z1069 117),(R Z5294 u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨(R u117 Z1907 117),Z7076,(R u117 Z1907 117),(R u117 Z1907 117)⟩,(R Z2880 u64 64)⟩,⟨⟨Z304,Z4300,Z304,Z304⟩,⟨Z1192,(R (R Z5622 u32 32) u96 96),Z1192,Z1192⟩,⟨Z2068,Z7295,Z2068,Z2068⟩,(R u121 Z3039 121)⟩,⟨⟨(R u4 Z548 4),Z4616,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u91 Z1379 91),Z6736,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u111 Z2325 111),(R Z7479 u46 46),(R u111 Z2325 111),(R u111 Z2325 111)⟩,Z3351⟩,⟨⟨Z760,(R Z4948 u79 79),Z760,Z760⟩,⟨Z1568,Z6920,Z1568,Z1568⟩,(R u53 Z2723 53),Z3682⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4032 u78 78),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1110,(R Z5379 u106 106),Z1110,Z1110⟩,⟨Z1954,Z7118,Z1954,Z1954⟩,(R u57 Z2914 57)⟩,⟨⟨(R u4 Z346 4),(R (R (R Z4430 u32 32) u96 96) u106 106),(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R Z1233 u96 96),(R (R Z5648 u32 32) u96 96),(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨(R u121 Z2128 121),(R Z7339 u46 46),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u128 Z3096 128)⟩,⟨⟨(R u68 Z587 68),(R (R Z4737 u78 78) u79 79),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨(R u91 Z1423 91),Z6779,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u111 Z2444 111),Z7576,(R u111 Z2444 111),(R u111 Z2444 111)⟩,Z3430⟩,⟨⟨(R Z859 u113 113),(R (R (R Z5014 u79 79) u106 106) u112 112),(R Z859 u113 113),(R Z859 u113 113)⟩,⟨Z1712,(R Z6942 u46 46),Z1712,Z1712⟩,(R u117 Z2744 117),Z3741⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4104 u79 79),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1128,Z5541,Z1128,Z1128⟩,⟨Z1975,Z7176,Z1975,Z1975⟩,(R u121 Z2938 121)⟩,⟨⟨Z387,(R (R Z4454 u32 32) u96 96),Z387,Z387⟩,⟨Z1294,(R Z6088 u46 46),Z1294,Z1294⟩,⟨(R u111 Z2221 111),Z7399,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R Z3183 u46 46)⟩,⟨⟨(R Z650 u78 78),(R (R (R Z4786 u32 32) u78 78) u96 96),(R Z650 u78 78),(R Z650 u78 78)⟩,⟨Z1478,Z6839,Z1478,Z1478⟩,⟨(R u114 (R Z2608 u113 113) 114),Z7691,(R u114 (R Z2608 u113 113) 114),(R u114 (R Z2608 u113 113) 114)⟩,Z3505⟩,⟨⟨(R u4 Z973 4),(R (R Z5123 u32 32) u96 96),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1815,Z6986,Z1815,Z1815⟩,(R u117 Z2783 117),Z3826⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3875,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1023,(R (R Z5245 u32 32) u96 96),Z1023,Z1023⟩,⟨(R u68 Z1860 68),Z7057,(R u68 Z1860 68),(R u68 Z1860 68)⟩,(R u117 Z2835 117)⟩,⟨⟨Z251,Z4236,Z251,Z251⟩,⟨Z1169,(R (R Z5606 u32 32) u96 96),Z1169,Z1169⟩,⟨Z2032,(R Z7234 u46 46),Z2032,Z2032⟩,(R u57 Z3001 57)⟩,⟨⟨(R (R Z488 u78 78) u106 106),Z4534,(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,⟨Z1337,(R Z6657 u46 46),Z1337,Z1337⟩,⟨(R (R Z2290 u106 106) u112 112),(R Z7449 u46 46),(R (R Z2290 u106 106) u112 112),(R (R Z2290 u106 106) u112 112)⟩,(R u128 Z3291 128)⟩,⟨⟨Z710,(R Z4858 u78 78),Z710,Z710⟩,⟨Z1520,Z6901,Z1520,Z1520⟩,⟨(R Z2692 u50 50),(R Z7823 u46 46),(R Z2692 u50 50),(R Z2692 u50 50)⟩,Z3595⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z3986 u78 78),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨Z1087,Z5336,Z1087,Z1087⟩,⟨(R u117 Z1914 117),Z7083,(R u117 Z1914 117),(R u117 Z1914 117)⟩,Z2891⟩,⟨⟨Z323,(R (R Z4372 u32 32) u96 96),Z323,Z323⟩,⟨(R Z1208 u32 32),(R (R Z5628 u32 32) u96 96),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2079,Z7299,Z2079,Z2079⟩,Z3062⟩,⟨⟨(R u4 Z557 4),(R Z4656 u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u91 Z1386 91),Z6740,(R u91 Z1386 91),(R u91 Z1386 91)⟩,⟨(R u111 Z2334 111),Z7501,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3359⟩,⟨⟨(R Z779 u32 32),(R (R (R Z4980 u32 32) u79 79) u96 96),(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u91 Z1592 91),Z6925,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u53 Z2727 53),Z3708⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z4052 u79 79),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1116,Z5417,Z1116,Z1116⟩,⟨Z1962,Z7128,Z1962,Z1962⟩,(R u57 Z2920 57)⟩,⟨⟨(R u4 Z353 4),(R (R Z4434 u32 32) u96 96),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u57 Z1254 57),(R Z5758 u106 106),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R Z2158 u46 46),Z7356,(R Z2158 u46 46),(R Z2158 u46 46)⟩,(R u57 (R u53 Z3116 53) 57)⟩,⟨⟨Z599,(R (R (R Z4741 u78 78) u79 79) u106 106),Z599,Z599⟩,⟨Z1435,Z6784,Z1435,Z1435⟩,⟨(R (R u111 (R Z2451 u79 79) 111) u112 112),Z7633,(R (R u111 (R Z2451 u79 79) 111) u112 112),(R (R u111 (R Z2451 u79 79) 111) u112 112)⟩,Z3456⟩,⟨⟨(R u114 Z897 114),(R Z5026 u79 79),(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1760 u106 106),Z6960,(R Z1760 u106 106),(R Z1760 u106 106)⟩,(R u117 Z2751 117),Z3760⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4118 u79 79),(R u68 Z174 68),(R u68 Z174 68)⟩,⟨Z1134,(R Z5571 u112 112),Z1134,Z1134⟩,⟨(R Z1998 u47 47),Z7181,(R Z1998 u47 47),(R Z1998 u47 47)⟩,(R u121 (R Z2945 u113 113) 121)⟩,⟨⟨(R u65 Z415 65),(R (R Z4461 u32 32) u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1305,Z6176,Z1305,Z1305⟩,⟨(R u111 Z2228 111),(R Z7407 u46 46),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u128 Z3199 128)⟩,⟨⟨Z655,(R Z4825 u78 78),Z655,Z655⟩,⟨Z1487,Z6846,Z1487,Z1487⟩,⟨Z2613,Z7735,Z2613,Z2613⟩,Z3540⟩,⟨⟨(R u4 Z982 4),(R Z5148 u106 106),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u4 Z1822 4),Z6999,(R u4 Z1822 4),(R u4 Z1822 4)⟩,(R u117 Z2787 117),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3879,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1053 117),(R Z5261 u112 112),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1871,Z7062,Z1871,Z1871⟩,(R u117 Z2845 117)⟩,⟨⟨(R Z275 u78 78),(R (R Z4263 u32 32) u96 96),(R Z275 u78 78),(R Z275 u78 78)⟩,⟨Z1177,(R (R (R (R Z5610 u32 32) u96 96) u106 106) u112 112),Z1177,Z1177⟩,⟨Z2039,Z7248,Z2039,Z2039⟩,(R u57 Z3013 57)⟩,⟨⟨Z493,(R Z4556 u106 106),Z493,Z493⟩,⟨(R u91 Z1368 91),(R Z6676 u46 46),(R u91 Z1368 91),(R u91 Z1368 91)⟩,⟨Z2295,(R Z7457 u46 46),Z2295,Z2295⟩,(R u128 (R Z3312 u96 96) 128)⟩,⟨⟨Z717,(R Z4873 u78 78),Z717,Z717⟩,⟨Z1544,Z6906,Z1544,Z1544⟩,⟨(R u114 Z2703 114),(R Z7838 u46 46),(R u114 Z2703 114),(R u114 Z2703 114)⟩,Z3637⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R (R (R Z3998 u32 32) u78 78) u96 96),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨Z1099,(R (R Z5343 u32 32) u96 96),Z1099,Z1099⟩,⟨Z1937,Z7089,Z1937,Z1937⟩,Z2897⟩,⟨⟨(R Z332 u79 79),(R (R Z4421 u32 32) u96 96),(R Z332 u79 79),(R Z332 u79 79)⟩,⟨Z1215,(R (R (R Z5634 u32 32) u96 96) u112 112),Z1215,Z1215⟩,⟨Z2083,(R Z7303 u46 46),Z2083,Z2083⟩,(R Z3078 u64 64)⟩,⟨⟨(R u4 Z564 4),Z4696,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u91 Z1391 91),Z6749,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R (R (R Z2396 u78 78) u106 106) u112 112),Z7516,(R (R (R Z2396 u78 78) u106 106) u112 112),(R (R (R Z2396 u78 78) u106 106) u112 112)⟩,Z3385⟩,⟨⟨(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z4984 u32 32) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112),(R (R (R (R Z808 u78 78) u79 79) u96 96) u112 112)⟩,⟨(R u1 Z1663 1),Z6933,(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u53 Z2732 53),Z3719⟩⟩,⟨⟨⟨(R u68 Z162 68),(R (R (R Z4069 u32 32) u79 79) u96 96),(R u68 Z162 68),(R u68 Z162 68)⟩,⟨Z1120,(R (R Z5512 u32 32) u96 96),Z1120,Z1120⟩,⟨Z1966,Z7135,Z1966,Z1966⟩,(R u57 Z2927 57)⟩,⟨⟨(R u68 Z367 68),(R (R (R Z4441 u32 32) u96 96) u112 112),(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u121 Z1271 121),(R Z5852 u112 112),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2162 u46 46),Z7365,(R Z2162 u46 46),(R Z2162 u46 46)⟩,(R u121 (R u117 Z3142 117) 121)⟩,⟨⟨Z615,(R (R Z4746 u78 78) u79 79),Z615,Z615⟩,⟨Z1469,Z6791,Z1469,Z1469⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),Z7643,(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,Z3465⟩,⟨⟨Z917,(R (R Z5075 u32 32) u96 96),Z917,Z917⟩,⟨Z1792,(R Z6967 u46 46),Z1792,Z1792⟩,(R u53 Z2756 53),Z3784⟩⟩,⟨⟨⟨(R u65 Z206 65),(R (R Z4138 u32 32) u96 96),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1151,(R (R (R Z5588 u32 32) u96 96) u106 106),Z1151,Z1151⟩,⟨(R u111 Z2005 111),Z7189,(R u111 Z2005 111),(R u111 Z2005 111)⟩,(R u57 Z2950 57)⟩,⟨⟨(R u65 Z424 65),(R (R Z4466 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1316,(R Z6280 u46 46),Z1316,Z1316⟩,⟨Z2239,Z7425,Z2239,Z2239⟩,Z3211⟩,⟨⟨Z663,(R (R (R Z4829 u32 32) u78 78) u96 96),Z663,Z663⟩,⟨Z1498,(R Z6870 u46 46),Z1498,Z1498⟩,⟨Z2639,(R Z7750 u46 46),Z2639,Z2639⟩,Z3563⟩,⟨⟨(R u4 Z989 4),(R (R Z5195 u32 32) u96 96),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u4 Z1831 4),Z7022,(R u4 Z1831 4),(R u4 Z1831 4)⟩,(R u53 Z2807 53),Z3840⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3883,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u117 Z1062 117),(R Z5272 u106 106),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R u53 Z1891 53),Z7070,(R u53 Z1891 53),(R u53 Z1891 53)⟩,Z2857⟩,⟨⟨Z281,(R Z4274 u106 106),Z281,Z281⟩,⟨Z1181,(R (R (R Z5615 u32 32) u96 96) u106 106),Z1181,Z1181⟩,⟨Z2053,(R Z7261 u46 46),Z2053,Z2053⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R u91 Z529 91),(R Z4584 u106 106),(R u91 Z529 91),(R u91 Z529 91)⟩,⟨(R u91 Z1373 91),(R Z6727 u46 46),(R u91 Z1373 91),(R u91 Z1373 91)⟩,⟨(R Z2320 u46 46),(R Z7464 u46 46),(R Z2320 u46 46),(R Z2320 u46 46)⟩,(R u128 (R (R Z3316 u96 96) u112 112) 128)⟩,⟨⟨(R Z728 u47 47),(R Z4903 u78 78),(R Z728 u47 47),(R Z728 u47 47)⟩,⟨(R (R Z1550 u78 78) u96 96),Z6911,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,Z2710,Z3651⟩⟩,⟨⟨⟨Z88,(R Z4008 u78 78),Z88,Z88⟩,⟨Z1104,(R (R Z5350 u32 32) u96 96),Z1104,Z1104⟩,⟨(R Z1948 u46 46),Z7109,(R Z1948 u46 46),(R Z1948 u46 46)⟩,(R u128 Z2903 128)⟩,⟨⟨(R u4 Z339 4),(R (R Z4426 u32 32) u96 96),(R u4 Z339 4),(R u4 Z339 4)⟩,⟨(R Z1229 u96 96),(R (R Z5643 u32 32) u96 96),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨(R u121 Z2121 121),(R Z7316 u46 46),(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R u128 Z3089 128)⟩,⟨⟨(R u68 Z580 68),Z4720,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨(R (R Z1415 u27 27) u32 32),Z6768,(R (R Z1415 u27 27) u32 32),(R (R Z1415 u27 27) u32 32)⟩,⟨(R (R (R Z2400 u78 78) u106 106) u112 112),Z7526,(R (R (R Z2400 u78 78) u106 106) u112 112),(R (R (R Z2400 u78 78) u106 106) u112 112)⟩,Z3424⟩,⟨⟨(R u65 Z840 65),(R (R (R Z4989 u32 32) u79 79) u96 96),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1698 65),Z6937,(R u65 Z1698 65),(R u65 Z1698 65)⟩,(R u117 Z2739 117),Z3735⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4076 u79 79),(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1124,(R (R Z5517 u32 32) u96 96),Z1124,Z1124⟩,⟨Z1971,(R Z7163 u46 46),Z1971,Z1971⟩,(R u121 Z2933 121)⟩,⟨⟨(R u68 Z377 68),(R (R Z4449 u32 32) u96 96),(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u121 Z1279 121),Z6036,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2212 u47 47),Z7383,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R (R Z3179 u46 46) u64 64)⟩,⟨⟨(R (R Z646 u78 78) u79 79),(R (R Z4750 u78 78) u79 79),(R (R Z646 u78 78) u79 79),(R (R Z646 u78 78) u79 79)⟩,⟨Z1473,Z6819,Z1473,Z1473⟩,⟨(R u114 Z2599 114),(R Z7656 u46 46),(R u114 Z2599 114),(R u114 Z2599 114)⟩,Z3491⟩,⟨⟨Z956,(R (R (R Z5117 u32 32) u96 96) u106 106),Z956,Z956⟩,⟨Z1805,Z6977,Z1805,Z1805⟩,(R u53 Z2763 53),Z3801⟩⟩,⟨⟨⟨(R u65 Z213 65),(R Z4164 u112 112),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1158,(R (R Z5594 u32 32) u96 96),Z1158,Z1158⟩,⟨(R u111 Z2012 111),Z7193,(R u111 Z2012 111),(R u111 Z2012 111)⟩,(R u121 Z2973 121)⟩,⟨⟨(R u65 Z431 65),Z4480,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1325,(R Z6388 u46 46),Z1325,Z1325⟩,⟨Z2248,Z7434,Z2248,Z2248⟩,(R (R Z3235 u47 47) u64 64)⟩,⟨⟨(R Z674 u46 46),(R (R (R Z4834 u32 32) u78 78) u96 96),(R Z674 u46 46),(R Z674 u46 46)⟩,⟨Z1506,Z6885,Z1506,Z1506⟩,⟨(R Z2660 u113 113),(R Z7764 u46 46),(R Z2660 u113 113),(R Z2660 u113 113)⟩,Z3581⟩,⟨⟨(R u68 Z1004 68),(R (R Z5236 u32 32) u96 96),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u4 Z1837 4),Z7037,(R u4 Z1837 4),(R u4 Z1837 4)⟩,(R u53 Z2817 53),Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27461 ok27461)
