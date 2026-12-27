import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s38509 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 17249001689) (lf 1153030365788028942) (lf 155655)) (node (lf 8191210140627843072142) (lf 1035914784774340638) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1135011022429913260) (lf 837756398552432670) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 6107586587) (lf 1022418280012775438) (lf 6107586587) (lf 6107586587))) (node (node (lf 1646761) (lf 3260681) (lf 6494001596149522546714) (lf 1646761)) (node (lf 11879653541) (lf 125353251864630) (lf 11879653541) (lf 11879653541)) (node (lf 1630279) (lf 9298086850338686091310) (lf 1630279) (lf 1630279)) (node (lf 1876195) (lf 124806382223408) (lf 1876195) (lf 1876195))) (node (node (lf 14026940557) (lf 3178809) (lf 7010591501604692099110) (lf 14026940557)) (node (lf 105015240155303) (lf 126452897726554) (lf 105015240155303) (lf 105015240155303)) (node (lf 130305886822541) (lf 1135033558256894006) (lf 130305886822541) (lf 130305886822541)) (node (lf 909355) (lf 1130517868027969592) (lf 909355) (lf 909355))) (node (node (lf 14564139161) (lf 3178857) (lf 14564139161) (lf 14564139161)) (node (lf 31339772796967) (lf 116553870131228) (lf 31339772796967) (lf 31339772796967)) (node (lf 5704933445) (lf 1035944469373648980) (lf 5704933445) (lf 5704933445)) (node (lf 17248886961) (lf 720658413146783756) (lf 17248886961) (lf 17248886961)))) (node (node (node (lf 1204363) (lf 1153056760913526968) (lf 999887088139354132) (lf 1204363)) (node (lf 1351717) (lf 1026915281966759980) (lf 1351717) (lf 1351717)) (node (lf 69823216705583) (lf 1134993975838195742) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510256157) (lf 1022408384810631188) (lf 6510256157) (lf 6510256157))) (node (node (lf 1155085) (lf 3227925) (lf 972868789715271718) (lf 1155085)) (node (lf 11745452171) (lf 1135009369605242938) (lf 11745452171) (lf 11745452171)) (node (lf 8486466154191170060422) (lf 1135006070465806388) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 134705812644005) (lf 1022408385884373028) (lf 134705812644005) (lf 134705812644005))) (node (node (lf 12013756563) (lf 3359043) (lf 8191210149419573297200) (lf 12013756563)) (node (lf 8781505959233624260750) (lf 1135032459349426276) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 100949364644900102929432590) (lf 1144016568389943354) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 2056395) (lf 1022424880303865918) (lf 2056395) (lf 2056395))) (node (node (lf 102264984453258) (lf 3219847) (lf 102264984453258) (lf 102264984453258)) (node (lf 1531963) (lf 927853678659469340) (lf 1531963) (lf 1531963)) (node (lf 9002984002601856041108) (lf 125351037239386) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 679987) (lf 6936714439023520940044) (lf 679987) (lf 679987)))) (node (node (node (lf 122887) (lf 1153060609606975724) (lf 720660612841160726) (lf 122887)) (node (lf 8412526037914533249156) (lf 95666437881902) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4228358193) (lf 954857685445673004) (lf 4228358193) (lf 4228358193)) (node (lf 53332690001951) (lf 1130494776001740822) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 43433863553039) (lf 3178789) (lf 855787294031331388) (lf 43433863553039)) (node (lf 95119232770189) (lf 113258623877198) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399367) (lf 1144013269855109172) (lf 14027399367) (lf 14027399367)) (node (lf 135805324288199) (lf 1130506871703568422) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 954862087049461892) (lf 3211601) (lf 1153049060304551992) (lf 954862087049461892)) (node (lf 3959857203) (lf 1134993975837704220) (lf 3959857203) (lf 3959857203)) (node (lf 131406606491791) (lf 963882476483821644) (lf 131406606491791) (lf 131406606491791)) (node (lf 16980484301) (lf 1022435875957178438) (lf 16980484301) (lf 16980484301))) (node (node (lf 34636696870927) (lf 116557158711303) (lf 34636696870927) (lf 34636696870927)) (node (lf 9224227824150620029098) (lf 116554273030172) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 119311441649815) (lf 124805710831654) (lf 119311441649815) (lf 119311441649815)) (node (lf 1728691) (lf 1153002877996924942) (lf 1728691) (lf 1728691)))) (node (node (node (lf 598057) (lf 9445881521099197104318) (lf 7674701301061115166742) (lf 598057)) (node (lf 1035923583015338118) (lf 1026919680013271092) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 14161633475) (lf 9371972904725949218860) (lf 14161633475) (lf 14161633475)) (node (lf 122609976598687) (lf 1022407285701640218) (lf 122609976598687) (lf 122609976598687))) (node (node (lf 7600842263877932630150) (lf 3440943) (lf 999917875270238296) (lf 7600842263877932630150)) (node (lf 8707709974640019669132) (lf 1135023663390621780) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 13758980235) (lf 116554675683382) (lf 13758980235) (lf 13758980235)) (node (lf 1908967) (lf 1130507971886301232) (lf 1908967) (lf 1908967))) (node (node (lf 1253401) (lf 3490139) (lf 8560289157077627813956) (lf 1253401)) (node (lf 103916265447603) (lf 95663551791132) (lf 103916265447603) (lf 103916265447603)) (node (lf 14027448465) (lf 8412679181188222074958) (lf 14027448465) (lf 14027448465)) (node (lf 17114718415) (lf 140754334449752) (lf 17114718415) (lf 17114718415))) (node (node (lf 122606352326799) (lf 8926265372) (lf 122606352326799) (lf 122606352326799)) (node (lf 8389107765) (lf 138546787385372) (lf 8389107765) (lf 8389107765)) (node (lf 53332287348821) (lf 1022424876948422668) (lf 53332287348821) (lf 53332287348821)) (node (lf 16443547829) (lf 140748226936846) (lf 16443547829) (lf 16443547829))))) (node (node (node (node (lf 286731) (lf 16577667257) (lf 1153049057485979662) (lf 286731)) (node (lf 10805821592) (lf 783720902088310828) (lf 10805821592) (lf 10805821592)) (node (lf 4228341807) (lf 7896134291938117009438) (lf 4228341807) (lf 4228341807)) (node (lf 6510305365) (lf 1022425976594284558) (lf 6510305365) (lf 6510305365))) (node (node (lf 1812045835) (lf 3195149) (lf 7010591495007622332442) (lf 1812045835)) (node (lf 15637815465) (lf 139646903238710) (lf 15637815465) (lf 15637815465)) (node (lf 56630687948871) (lf 9371909855430677545006) (lf 56630687948871) (lf 56630687948871)) (node (lf 1876069) (lf 124807321747518) (lf 1876069) (lf 1876069))) (node (node (lf 7674638256168252850316) (lf 3391803) (lf 7231979452087373643814) (lf 7674638256168252850316)) (node (lf 131404458762415) (lf 139647037456474) (lf 131404458762415) (lf 131404458762415)) (node (lf 1062963875027697804) (lf 8412634134196832010298) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 109412288176133264657432618) (lf 140754334187576) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 50029859676187) (lf 3359083) (lf 50029859676187) (lf 50029859676187)) (node (lf 30239992635415) (lf 126450682740764) (lf 30239992635415) (lf 30239992635415)) (node (lf 48933972254741) (lf 9371972926716181774420) (lf 48933972254741) (lf 48933972254741)) (node (lf 1153052362330144944) (lf 6936669403027247153164) (lf 1153052362330144944) (lf 1153052362330144944)))) (node (node (node (lf 1597587) (lf 1153055660596461752) (lf 1153011674492731412) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1135001673158066220) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 69823216672799) (lf 9298185920734395400222) (lf 69823216672799) (lf 69823216672799)) (node (lf 8389304397) (lf 1130507970007253012) (lf 8389304397) (lf 8389304397))) (node (node (lf 81000833945388945089052676) (lf 3162391) (lf 882802294725836848) (lf 81000833945388945089052676)) (node (lf 1417261) (lf 954875280114745420) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 9297996781644673400884) (lf 4899528773) (lf 4899528773)) (node (lf 9003074085041039229124) (lf 1130506871569350692) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 46732801187861) (lf 3260741) (lf 1153035865627951152) (lf 46732801187861)) (node (lf 3288719377) (lf 1144039658738401380) (lf 3288719377) (lf 3288719377)) (node (lf 114912858300559) (lf 1144016568389992506) (lf 114912858300559) (lf 114912858300559)) (node (lf 8389501029) (lf 1130525565012131902) (lf 8389501029) (lf 8389501029))) (node (node (lf 1946378261) (lf 3441021) (lf 1946378261) (lf 1946378261)) (node (lf 94905178124558541550665754) (lf 112156629106716) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52232775721031) (lf 1135032458745249882) (lf 52232775721031) (lf 52232775721031)) (node (lf 2007267) (lf 1153018271025725452) (lf 2007267) (lf 2007267)))) (node (node (node (lf 1171591) (lf 2089087) (lf 846764700942696470) (lf 1171591)) (node (lf 56628540203047) (lf 1135002772535476270) (lf 56628540203047) (lf 56628540203047)) (node (lf 1441185969646010416) (lf 963864884700430380) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 52232909938767) (lf 1022421579084578838) (lf 52232909938767) (lf 52232909938767))) (node (node (lf 81605370723237347941498886) (lf 3309861) (lf 140750106132540) (lf 81605370723237347941498886)) (node (lf 130304007577765) (lf 1026933973664432206) (lf 130304007577765) (lf 130304007577765)) (node (lf 14564270277) (lf 9371981916323250487348) (lf 14564270277) (lf 14564270277)) (node (lf 9076870068535266394310) (lf 1022425978204897318) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 84022336846697872777953286) (lf 3408215) (lf 1153035866433257532) (lf 84022336846697872777953286)) (node (lf 12148170899) (lf 918828887084204060) (lf 12148170899) (lf 12148170899)) (node (lf 8781650092566125297806) (lf 1135019264605634636) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7449927759) (lf 140752723689542) (lf 7449927759) (lf 7449927759))) (node (node (lf 52228882882575) (lf 95666437472284) (lf 52228882882575) (lf 52228882882575)) (node (lf 9224227823600260169882) (lf 1144030862041055260) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 118211661586583) (lf 1022401787203895308) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389566549) (lf 720660612304289806) (lf 8389566549) (lf 8389566549)))) (node (node (node (lf 1253511) (lf 2105599) (lf 8191246163922941165590) (lf 1253511)) (node (lf 3825541159) (lf 1135006071204577332) (lf 3825541159) (lf 3825541159)) (node (lf 97926090784102505085681668) (lf 9371756733043346669614) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 122609909481630) (lf 1022421579353014298) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 1140973581) (lf 3211569) (lf 7010510435711887654948) (lf 1140973581)) (node (lf 26941189349391) (lf 117656804606038) (lf 26941189349391) (lf 26941189349391)) (node (lf 1679437) (lf 1135024762163740726) (lf 1679437) (lf 1679437)) (node (lf 15638257833) (lf 1022435874480783408) (lf 15638257833) (lf 15638257833))) (node (node (lf 3825410069) (lf 3244383) (lf 3825410069) (lf 3825410069)) (node (lf 103916265447589) (lf 98959670804508) (lf 103916265447589) (lf 103916265447589)) (node (lf 1728595) (lf 113256140849230) (lf 1728595) (lf 1728595)) (node (lf 16040927441) (lf 140754334498910) (lf 16040927441) (lf 16040927441))) (node (node (lf 122606218076311) (lf 138547391594524) (lf 122606218076311) (lf 122606218076311)) (node (lf 33538661785629) (lf 1135033558256893980) (lf 33538661785629) (lf 33538661785629)) (node (lf 103971162662587912732344344) (lf 1022439170599796748) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8523800663) (lf 8191102044336818536462) (lf 8523800663) (lf 8523800663))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16443580633) (lf 7010456383720266088468) (lf 77978150488493595035746308)) (node (lf 1335331) (lf 837764097751072812) (lf 1335331) (lf 1335331)) (node (lf 4228309023) (lf 9371873817837565493278) (lf 4228309023) (lf 4228309023)) (node (lf 6107603021) (lf 1022439170734014478) (lf 6107603021) (lf 6107603021))) (node (node (lf 11476770955) (lf 3162383) (lf 1153025968546758682) (lf 11476770955)) (node (lf 3959791659) (lf 954865384510095418) (lf 3959791659) (lf 3959791659)) (node (lf 98531217821735768226848774) (lf 1135002771931267118) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 64328745918533) (lf 124808529707088) (lf 64328745918533) (lf 64328745918533))) (node (node (lf 1812127763) (lf 3522875) (lf 1153025969352065062) (lf 1812127763)) (node (lf 105015105872015) (lf 126452763508832) (lf 105015105872015) (lf 105015105872015)) (node (lf 52232238784583) (lf 954865382027067450) (lf 52232238784583) (lf 52232238784583)) (node (lf 1941707) (lf 1022425979681292348) (lf 1941707) (lf 1941707))) (node (node (lf 85231410240267290920763402) (lf 3482023) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1515577) (lf 927843783054671900) (lf 1515577) (lf 1515577)) (node (lf 117112149942421) (lf 1135024762163773526) (lf 117112149942421) (lf 117112149942421)) (node (lf 1153051262549885104) (lf 747685508469276684) (lf 1153051262549885104) (lf 1153051262549885104)))) (node (node (node (lf 172037) (lf 1007707) (lf 1153018271562596372) (lf 172037)) (node (lf 99517145063587) (lf 95666571755566) (lf 99517145063587) (lf 99517145063587)) (node (lf 140200551866527) (lf 9297969755648862617644) (lf 140200551866527) (lf 140200551866527)) (node (lf 12839366270349736509468) (lf 1022435872601735188) (lf 12839366270349736509468) (lf 12839366270349736509468))) (node (node (lf 112711552835723) (lf 3293463) (lf 1044931881311469616) (lf 112711552835723)) (node (lf 33538393350157) (lf 112159246516300) (lf 33538393350157) (lf 33538393350157)) (node (lf 5436416069) (lf 9298113875234985246772) (lf 5436416069) (lf 5436416069)) (node (lf 9003074083391570215076) (lf 1022431475628900388) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 83418980840616371656237060) (lf 3211591) (lf 8560136028093227171896) (lf 83418980840616371656237060)) (node (lf 11879702701) (lf 1144040758250029158) (lf 11879702701) (lf 11879702701)) (node (lf 122609573945487) (lf 9372080998813587701818) (lf 122609573945487) (lf 122609573945487)) (node (lf 7315497005) (lf 1022425980218163268) (lf 7315497005) (lf 7315497005))) (node (node (lf 33537050976269) (lf 3383707) (lf 33537050976269) (lf 33537050976269)) (node (lf 105016045559979) (lf 954876376337989660) (lf 105016045559979) (lf 105016045559979)) (node (lf 103367511432038939215151174) (lf 1144039658134208608) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023651) (lf 1153025967607234572) (lf 2023651) (lf 2023651)))) (node (node (node (lf 139271) (lf 14093884496544365527102) (lf 1044923084547358742) (lf 139271)) (node (lf 96218610196643) (lf 98964972421172) (lf 96218610196643) (lf 96218610196643)) (node (lf 1597507) (lf 1026915279752085548) (lf 1597507) (lf 1597507)) (node (lf 52232909873183) (lf 1022431474689376278) (lf 52232909873183) (lf 52232909873183))) (node (node (lf 96217938927759) (lf 3260711) (lf 972881983854805054) (lf 96217938927759)) (node (lf 103915460010125) (lf 1135020364855738446) (lf 103915460010125) (lf 103915460010125)) (node (lf 15638143177) (lf 102261024309302) (lf 15638143177) (lf 15638143177)) (node (lf 1908841) (lf 1022435873809694758) (lf 1908841) (lf 1908841))) (node (node (lf 118207768879251) (lf 3178841) (lf 7305793463174249873470) (lf 118207768879251)) (node (lf 1482805) (lf 94564442800156) (lf 1482805) (lf 1482805)) (node (lf 44535523156041) (lf 1144026463994642508) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449731119) (lf 1130525566220091472) (lf 7449731119) (lf 7449731119))) (node (node (lf 88521357615255) (lf 98965106622492) (lf 88521357615255) (lf 88521357615255)) (node (lf 4094124061) (lf 1144031961552699420) (lf 4094124061) (lf 4094124061)) (node (lf 135804116066455) (lf 1022408384273760268) (lf 135804116066455) (lf 135804116066455)) (node (lf 2072821) (lf 792721504877281294) (lf 2072821) (lf 2072821)))) (node (node (node (lf 1253509) (lf 3326211) (lf 738678310154043418) (lf 1253509)) (node (lf 7046766629) (lf 113258623778870) (lf 7046766629) (lf 7046766629)) (node (lf 125907840311491) (lf 1144009971319881774) (lf 125907840311491) (lf 125907840311491)) (node (lf 1144036915261587614) (lf 1022431474957811738) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 5435957261) (lf 3424565) (lf 7231952429390097743908) (lf 5435957261)) (node (lf 34637904994319) (lf 1035945571099918422) (lf 34637904994319) (lf 34637904994319)) (node (lf 5436448781) (lf 126450683035702) (lf 5436448781) (lf 5436448781)) (node (lf 1908905) (lf 140752723509296) (lf 1908905) (lf 1908905))) (node (node (lf 10805780631) (lf 3514795) (lf 10805780631) (lf 10805780631)) (node (lf 103915996881045) (lf 98962489376796) (lf 103915996881045) (lf 103915996881045)) (node (lf 14430150867) (lf 1135020364117311566) (lf 14430150867) (lf 14430150867)) (node (lf 16040730801) (lf 6124958620587021942796) (lf 16040730801) (lf 16040730801))) (node (node (lf 105014031999119) (lf 774706006252159006) (lf 105014031999119) (lf 105014031999119)) (node (lf 103916399665325) (lf 9371729702649489375262) (lf 103916399665325) (lf 103916399665325)) (node (lf 119311441764553) (lf 140754333827084) (lf 119311441764553) (lf 119311441764553)) (node (lf 7986667575) (lf 7010591488410552565774) (lf 7986667575) (lf 7986667575))))) (node (node (node (node (lf 1597573) (lf 17248886969) (lf 747685509006147604) (lf 1597573)) (node (lf 12013838499) (lf 954857687928700972) (lf 12013838499) (lf 12013838499)) (node (lf 8523341855) (lf 963857187716382750) (lf 8523341855) (lf 8523341855)) (node (lf 6107537437) (lf 140754333843470) (lf 6107537437) (lf 6107537437))) (node (node (lf 13624270987) (lf 3293455) (lf 792724804620124198) (lf 13624270987)) (node (lf 12550774955) (lf 1026922978548154426) (lf 12550774955) (lf 12550774955)) (node (lf 127008023044291) (lf 9372080992216517935150) (lf 127008023044291) (lf 127008023044291)) (node (lf 107598678076771388835266596) (lf 138003608764510) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 14161191059) (lf 3440961) (lf 1153022671488221232) (lf 14161191059)) (node (lf 8781505959783715651750) (lf 139646903238752) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 52232104501263) (lf 9371909862027747311674) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958091) (lf 1044959920737026108) (lf 1958091) (lf 1958091))) (node (node (lf 837756402512576650) (lf 3539315) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 11511025036863824265240) (lf 1026922976333217820) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 134704470204565) (lf 1135024762163822678) (lf 134704470204565) (lf 134704470204565)) (node (lf 974947) (lf 882793497290637324) (lf 974947) (lf 974947)))) (node (node (node (lf 1220741) (lf 2056379) (lf 1153024868632461332) (lf 1220741)) (node (lf 99517413531813) (lf 954858787440328750) (lf 99517413531813) (lf 99517413531813)) (node (lf 139650796044446) (lf 8412553061706957799468) (lf 139650796044446) (lf 139650796044446)) (node (lf 69825498701915) (lf 140752723279892) (lf 69825498701915) (lf 69825498701915))) (node (node (lf 918828891447050372) (lf 3277083) (lf 972878685319921720) (lf 918828891447050372)) (node (lf 97318390292645) (lf 1144026464464650316) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 1135006070466101300) (lf 7047094345) (lf 7047094345)) (node (lf 108203214782563847118798886) (lf 140754334023716) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 117110136316053) (lf 3375433) (lf 8191210153817619808312) (lf 117110136316053)) (node (lf 11879686289) (lf 837756396002066460) (lf 11879686289) (lf 11879686289)) (node (lf 122609439694991) (lf 954875277229064268) (lf 122609439694991) (lf 122609439694991)) (node (lf 1941677) (lf 1044959921273897028) (lf 1941677) (lf 1941677))) (node (node (lf 1302559) (lf 3506559) (lf 1302559) (lf 1302559)) (node (lf 105015911276715) (lf 1035941170838618140) (lf 105015911276715) (lf 105015911276715)) (node (lf 122610110881991) (lf 9298194966416557129828) (lf 122610110881991) (lf 122610110881991)) (node (lf 2056403) (lf 720657313769357326) (lf 2056403) (lf 2056403)))) (node (node (node (lf 204817) (lf 140203773386943) (lf 8191147084731138834454) (lf 204817)) (node (lf 783718705347707014) (lf 954862085975212084) (lf 783718705347707014) (lf 783718705347707014)) (node (lf 13624713411) (lf 1026915279752134700) (lf 13624713411) (lf 13624713411)) (node (lf 69825364418591) (lf 1130525562327777302) (lf 69825364418591) (lf 69825364418591))) (node (node (lf 113810124955787) (lf 3457325) (lf 936856485370658884) (lf 113810124955787)) (node (lf 6936768500368374268044) (lf 1026937269984591879) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 6107553867) (lf 113255738097718) (lf 6107553867) (lf 6107553867)) (node (lf 1621353597059530792) (lf 140752723427366) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 7895918115861830975622) (lf 3293529) (lf 8191291221909447508030) (lf 7895918115861830975622)) (node (lf 33538661720085) (lf 1144008871808172060) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396644407632368042000) (lf 9372081008709192351820) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 1958063) (lf 1022439175700070488) (lf 1958063) (lf 1958063))) (node (node (lf 88521357582479) (lf 113258757996572) (lf 88521357582479) (lf 88521357582479)) (node (lf 68723570860077) (lf 138546787336220) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076770979996205891734) (lf 1022418279878557708) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16980549861) (lf 891800696679612430) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1384593) (lf 3383707) (lf 846764701211131930) (lf 1384593)) (node (lf 11342766245) (lf 8926216246) (lf 11342766245) (lf 11342766245)) (node (lf 8412634141899923931268) (lf 9371864819434403758126) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 6510288977) (lf 140752723329050) (lf 6510288977) (lf 6510288977))) (node (node (lf 11879456911) (lf 3408183) (lf 1153025969217847332) (lf 11879456911)) (node (lf 91277957943850287122169870) (lf 9060483162) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 112713566560397) (lf 126450683084854) (lf 112713566560397) (lf 112713566560397)) (node (lf 893003) (lf 1130507972423172152) (lf 893003) (lf 893003))) (node (node (lf 12416393365) (lf 3408231) (lf 12416393365) (lf 12416393365)) (node (lf 9002857885867424759956) (lf 1144013269854748700) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14430134419) (lf 9298122900026426048596) (lf 14430134419) (lf 14430134419)) (node (lf 17248919761) (lf 720657313635139596) (lf 17248919761) (lf 17248919761))) (node (node (lf 7010483411371519295630) (lf 963857190602063902) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 103916332548268) (lf 927828389891850270) (lf 103916332548268) (lf 103916332548268)) (node (lf 14564368585) (lf 137999447867406) (lf 14564368585) (lf 14564368585)) (node (lf 17114783975) (lf 7969849201842958352398) (lf 17114783975) (lf 17114783975)))))) (node (node (node (node (node (lf 286727) (lf 17249001657) (lf 1153035863346249742) (lf 286727)) (node (lf 8191210140077751713934) (lf 1134993976442454046) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 138551150149804) (lf 9371783745845017919518) (lf 138551150149804) (lf 138551150149804)) (node (lf 6107521051) (lf 1022421578547707918) (lf 6107521051) (lf 6107521051))) (node (node (lf 7379454317793767374980) (lf 3293449) (lf 7010510430214329516058) (lf 7379454317793767374980)) (node (lf 12416524453) (lf 126452763508790) (lf 12416524453) (lf 12416524453)) (node (lf 56629748359235) (lf 9371900848231422787630) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892579) (lf 124806919094328) (lf 1892579) (lf 1892579))) (node (node (lf 11879587985) (lf 3277113) (lf 7231952430489609371686) (lf 11879587985)) (node (lf 97318524477583) (lf 138547391594586) (lf 97318524477583) (lf 97318524477583)) (node (lf 1062963875027697860) (lf 1144040757645852726) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 811083) (lf 1022439173552586808) (lf 811083) (lf 811083))) (node (node (lf 7969822190145161576596) (lf 3211625) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 34638441930791) (lf 6040240156) (lf 34638441930791) (lf 34638441930791)) (node (lf 46734814781461) (lf 1135023662652194900) (lf 46734814781461) (lf 46734814781461)) (node (lf 15638077617) (lf 7010438364923710062604) (lf 15638077617) (lf 15638077617)))) (node (node (node (lf 1335435) (lf 1153056760913395896) (lf 140748226986004) (lf 1335435)) (node (lf 55528357404707) (lf 1026915279751708679) (lf 55528357404707) (lf 55528357404707)) (node (lf 69823216705567) (lf 1144001175227154462) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389402701) (lf 1022413882368851988) (lf 8389402701) (lf 8389402701))) (node (node (lf 42333143965709) (lf 3277077) (lf 140748629737510) (lf 42333143965709)) (node (lf 12550758563) (lf 1135009369739460666) (lf 12550758563) (lf 12550758563)) (node (lf 8486466157489772093574) (lf 1144013269854765108) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 128108474179749) (lf 1022413883442593828) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 14161240211) (lf 3178821) (lf 1153025970023153712) (lf 14161240211)) (node (lf 1450033) (lf 1135032459483644004) (lf 1450033) (lf 1450033)) (node (lf 100949364644899552838074382) (lf 1026922976333529146) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 2056363) (lf 1022431477373730878) (lf 2056363) (lf 2056363))) (node (node (lf 837756402512576650) (lf 3375485) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 34638710399003) (lf 954875276826345500) (lf 34638710399003) (lf 34638710399003)) (node (lf 1098995421161226388) (lf 126450683084890) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 111830139851395718072385586) (lf 6494001588452941152268) (lf 111830139851395718072385586) (lf 111830139851395718072385586)))) (node (node (node (lf 188423) (lf 9445872513900345131196) (lf 738678309885607958) (lf 188423)) (node (lf 8412526040113556504708) (lf 1026916381478387758) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 4228325425) (lf 9298113870836938735660) (lf 4228325425) (lf 4228325425)) (node (lf 69825498701903) (lf 1022413882503069718) (lf 69825498701903) (lf 69825498701903))) (node (node (lf 43433863667727) (lf 3195173) (lf 936852087324147772) (lf 43433863667727)) (node (lf 103915460059277) (lf 113258758094926) (lf 103915460059277) (lf 103915460059277)) (node (lf 14564270279) (lf 9298185932829023305780) (lf 14564270279) (lf 14564270279)) (node (lf 128108608413863) (lf 1022421580158320678) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 954862087250813060) (lf 3244369) (lf 1153025970828460092) (lf 954862087250813060)) (node (lf 3959873587) (lf 810742494416699420) (lf 3959873587) (lf 3959873587)) (node (lf 8781650092566125297862) (lf 963882476886474828) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16980484269) (lf 1022439174492110918) (lf 16980484269) (lf 16980484269))) (node (node (lf 52228882915343) (lf 139646903238663) (lf 52228882915343) (lf 52228882915343)) (node (lf 9224227824150620029082) (lf 116554675683356) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 135804250415255) (lf 1022395190134030348) (lf 135804250415255) (lf 135804250415255)) (node (lf 9224480056518695862450) (lf 720658413281001486) (lf 9224480056518695862450) (lf 9224480056518695862450)))) (node (node (node (lf 79791760605869320014184452) (lf 9408965512754617893054) (lf 7969849206241004863510) (lf 79791760605869320014184452)) (node (lf 1384489) (lf 1026919677798285319) (lf 1384489) (lf 1384489)) (node (lf 8338874188302428700867) (lf 9298194935630231552044) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 140202699579551) (lf 1022408385213284378) (lf 140202699579551) (lf 140202699579551))) (node (node (lf 7600842271574581174406) (lf 3457327) (lf 140751985180760) (lf 7600842271574581174406)) (node (lf 8707709976289488437388) (lf 1144030862511161428) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13893198019) (lf 1135023662652096566) (lf 13893198019) (lf 13893198019)) (node (lf 15638257865) (lf 1022424879364341808) (lf 15638257865) (lf 15638257865))) (node (node (lf 1677910037) (lf 3539291) (lf 1153035867104346182) (lf 1677910037)) (node (lf 101716973740181) (lf 95663954444316) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027432137) (lf 8486466157483194499150) (lf 14027432137) (lf 14027432137)) (node (lf 17114718383) (lf 1044959923018727518) (lf 17114718383) (lf 17114718383))) (node (node (lf 122608365609119) (lf 9060483100) (lf 122608365609119) (lf 122608365609119)) (node (lf 4094009373) (lf 139646433230876) (lf 4094009373) (lf 4094009373)) (node (lf 53332287348809) (lf 1022425976460066828) (lf 53332287348809) (lf 53332287348809)) (node (lf 16443416757) (lf 7010501416418004992014) (lf 16443416757) (lf 16443416757))))) (node (node (node (node (lf 548875) (lf 17248985321) (lf 720658413683654676) (lf 548875)) (node (lf 10805821584) (lf 810742499852582956) (lf 10805821584) (lf 10805821584)) (node (lf 4228341791) (lf 927828390697353246) (lf 4228341791) (lf 4228341791)) (node (lf 6510305357) (lf 1022431474152505358) (lf 6510305357) (lf 6510305357))) (node (node (lf 1812062219) (lf 3244301) (lf 7010609509406131847194) (lf 1812062219)) (node (lf 15637881001) (lf 139647037456438) (lf 15637881001) (lf 15637881001)) (node (lf 98530627489893313900199942) (lf 95663954804782) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 64328745951333) (lf 138001461280830) (lf 64328745951333) (lf 64328745951333))) (node (node (lf 1204243) (lf 3440955) (lf 7674701309857208188966) (lf 1204243)) (node (lf 131403519221903) (lf 125353251864672) (lf 131403519221903) (lf 131403519221903)) (node (lf 1062962225558880396) (lf 927843783860142138) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1958125) (lf 1022421581634715708) (lf 1958125) (lf 1958125))) (node (node (lf 50031738724379) (lf 3391851) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307581975) (lf 138546787041308) (lf 34638307581975) (lf 34638307581975)) (node (lf 5704818709) (lf 9371981933915436531796) (lf 5704818709) (lf 5704818709)) (node (lf 1071986469257216176) (lf 8191048000041778364428) (lf 1071986469257216176) (lf 1071986469257216176)))) (node (node (node (lf 1597603) (lf 2056315) (lf 6494001592850987663380) (lf 1597603)) (node (lf 88255274414891845003001860) (lf 1144008872278605868) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216607263) (lf 783720899605282860) (lf 69823216607263) (lf 69823216607263)) (node (lf 5704884253) (lf 1022424877485293588) (lf 5704884253) (lf 5704884253))) (node (node (lf 81000834017446539126980612) (lf 3211543) (lf 936845490254381104) (lf 81000834017446539126980612)) (node (lf 24741897609229) (lf 963882479369502796) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436416071) (lf 9371783757939645825076) (lf 5436416071) (lf 5436416071)) (node (lf 9003074085041039229092) (lf 1022421580024102948) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 83417800140907063963435012) (lf 3293509) (lf 1153040263674527792) (lf 83417800140907063963435012)) (node (lf 3288702993) (lf 1135033558861054054) (lf 3288702993) (lf 3288702993)) (node (lf 122609573945543) (lf 9298185936127558189114) (lf 122609573945543) (lf 122609573945543)) (node (lf 7315693613) (lf 1044959920871243838) (lf 7315693613) (lf 7315693613))) (node (node (lf 33537051025421) (lf 3473789) (lf 33537051025421) (lf 33537051025421)) (node (lf 94905178124558541550600218) (lf 1035940071326973980) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 52232775720983) (lf 1144040757645852762) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007251) (lf 7010591487311040937996) (lf 2007251) (lf 2007251)))) (node (node (node (lf 1237127) (lf 14093884496544902529118) (lf 855771900197453846) (lf 1237127)) (node (lf 88858040197222780681601030) (lf 1135002772669693998) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 175926021685304) (lf 9298122878036193493036) (lf 175926021685304) (lf 175926021685304)) (node (lf 69825364451415) (lf 1130507970141470742) (lf 69825364451415) (lf 69825364451415))) (node (node (lf 81605370723245044590043142) (lf 3162407) (lf 882809991307231294) (lf 81605370723245044590043142)) (node (lf 103915728511117) (lf 1026933973798649934) (lf 103915728511117) (lf 103915728511117)) (node (lf 15638012101) (lf 9372080995515052818484) (lf 15638012101) (lf 15638012101)) (node (lf 9076870068535266394278) (lf 1130512369261789222) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 84023517438318590189256710) (lf 3424599) (lf 1153040264479834172) (lf 84023517438318590189256710)) (node (lf 12550824099) (lf 927836086473162780) (lf 12550824099) (lf 12550824099)) (node (lf 8781650092566125265038) (lf 1144026463994593356) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 7449927727) (lf 140754334302278) (lf 7449927727) (lf 7449927727))) (node (node (lf 52231030431767) (lf 95666571690012) (lf 52231030431767) (lf 52231030431767)) (node (lf 1548349) (lf 117653784674332) (lf 1548349) (lf 1548349)) (node (lf 135804653068487) (lf 124805308317708) (lf 135804653068487) (lf 135804653068487)) (node (lf 8389566517) (lf 6125012664882062114830) (lf 8389566517) (lf 8389566517)))) (node (node (node (lf 1384583) (lf 2105597) (lf 8191291199919214952470) (lf 1384583)) (node (lf 7046766631) (lf 1144013270325116980) (lf 7046766631) (lf 7046766631)) (node (lf 97926681115941660810297348) (lf 837765192095285294) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 139652943757470) (lf 1130507970409906202) (lf 139652943757470) (lf 139652943757470))) (node (node (lf 3288473615) (lf 3244337) (lf 7305658340891777351716) (lf 3288473615)) (node (lf 34637904994343) (lf 117656670437462) (lf 34637904994343) (lf 34637904994343)) (node (lf 42336231399437) (lf 1144031961552699446) (lf 42336231399437) (lf 42336231399437)) (node (lf 1908965) (lf 1022439173015715888) (lf 1908965) (lf 1908965))) (node (node (lf 5972893717) (lf 3277151) (lf 5972893717) (lf 5972893717)) (node (lf 103916265447573) (lf 837768490630152220) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 1135020364117262414) (lf 5839167571) (lf 5839167571)) (node (lf 16040927409) (lf 140753059471464) (lf 16040927409) (lf 16040927409))) (node (node (lf 105014032031887) (lf 138547525812252) (lf 105014032031887) (lf 105014032031887)) (node (lf 68723570810925) (lf 1144040757645852700) (lf 68723570810925) (lf 68723570810925)) (node (lf 12691760790363645214744) (lf 1130525561656688652) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 8523800631) (lf 1153012773601722382) (lf 8523800631) (lf 8523800631))))) (node (node (node (node (lf 1138821) (lf 16443580601) (lf 8191048004439824875540) (lf 1138821)) (node (lf 2617548835) (lf 918828890909671468) (lf 2617548835) (lf 2617548835)) (node (lf 8523341879) (lf 954849988461625374) (lf 8523341879) (lf 8523341879)) (node (lf 8389353557) (lf 1130525561790906382) (lf 8389353557) (lf 8389353557))) (node (node (lf 13624254603) (lf 3211535) (lf 792723705108496420) (lf 13624254603)) (node (lf 3959808043) (lf 963872583764852794) (lf 3959808043) (lf 3959808043)) (node (lf 118211393167559) (lf 1144009971320225838) (lf 118211393167559) (lf 118211393167559)) (node (lf 64328208785445) (lf 138002669240400) (lf 64328208785445) (lf 64328208785445))) (node (node (lf 10134659219) (lf 3350935) (lf 7305793449980110340134) (lf 10134659219)) (node (lf 131403384938639) (lf 126452897726560) (lf 131403384938639) (lf 131403384938639)) (node (lf 44535523106831) (lf 963872580879171642) (lf 44535523106831) (lf 44535523106831)) (node (lf 1941675) (lf 1130512370738184252) (lf 1941675) (lf 1941675))) (node (node (lf 85232590831888008332066826) (lf 3359091) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3825655861) (lf 954865381221548060) (lf 3825655861) (lf 3825655861)) (node (lf 134704738771141) (lf 1144031961552732246) (lf 134704738771141) (lf 134704738771141)) (node (lf 974965) (lf 792721504743063564) (lf 974965) (lf 974965)))) (node (node (node (lf 303109) (lf 1007675) (lf 6936804515414115024916) (lf 303109)) (node (lf 99517413499043) (lf 837765197128482862) (lf 99517413499043) (lf 99517413499043)) (node (lf 140200551768223) (lf 9371756731943835041836) (lf 140200551768223) (lf 140200551768223)) (node (lf 1826911) (lf 1022439171136667668) (lf 1826911) (lf 1826911))) (node (node (lf 112711552868493) (lf 3326231) (lf 140749300826160) (lf 112711552868493)) (node (lf 90673421238059478307651620) (lf 1026932874152804428) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286981) (lf 9371900851529957670964) (lf 5973286981) (lf 5973286981)) (node (lf 1892455) (lf 1022435873675477028) (lf 1892455) (lf 1892455))) (node (node (lf 99516071190675) (lf 3227975) (lf 1153024871048380472) (lf 99516071190675)) (node (lf 11879702697) (lf 1144052852743716988) (lf 11879702697) (lf 11879702697)) (node (lf 131405666967695) (lf 927853679464792140) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941733) (lf 1022431477776384068) (lf 1941733) (lf 1941733))) (node (node (lf 1946329101) (lf 3408255) (lf 1946329101) (lf 1946329101)) (node (lf 105016045559963) (lf 963883575726948380) (lf 105016045559963) (lf 105016045559963)) (node (lf 122610110882003) (lf 1135033558256894048) (lf 122610110882003) (lf 122610110882003)) (node (lf 2023635) (lf 1153029266142167052) (lf 2023635) (lf 2023635)))) (node (node (node (lf 204807) (lf 115457101795695841518534718) (lf 140748227002390) (lf 204807)) (node (lf 127004935774371) (lf 837768495663366196) (lf 127004935774371) (lf 127004935774371)) (node (lf 4765294659) (lf 1035922479141044268) (lf 4765294659) (lf 4765294659)) (node (lf 69825364451359) (lf 1130517865746268182) (lf 69825364451359) (lf 69825364451359))) (node (node (lf 113810124972175) (lf 3309863) (lf 999903581619077182) (lf 113810124972175)) (node (lf 130304812884133) (lf 116557158760532) (lf 130304812884133) (lf 130304812884133)) (node (lf 1663051) (lf 1135009369000722486) (lf 1663051) (lf 1663051)) (node (lf 57731273498697) (lf 1022439172344627238) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 118208171548823) (lf 3211609) (lf 7969876249829001691198) (lf 118208171548823)) (node (lf 33538930286629) (lf 1026915279751708700) (lf 33538930286629) (lf 33538930286629)) (node (lf 101553310987325458780586000) (lf 8486529206778466173004) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1958119) (lf 1044959922079203408) (lf 1958119) (lf 1958119))) (node (node (lf 88521357615247) (lf 8925921308) (lf 88521357615247) (lf 88521357615247)) (node (lf 8389107771) (lf 6443188252) (lf 8389107771) (lf 8389107771)) (node (lf 9076798002144061571270) (lf 792710506875322380) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2007269) (lf 828750301896310798) (lf 2007269) (lf 2007269)))) (node (node (node (lf 1384581) (lf 3416479) (lf 747685509408800794) (lf 1384581)) (node (lf 3825606697) (lf 113254932594695) (lf 3825606697) (lf 3825606697)) (node (lf 117111747322053) (lf 837765194242801710) (lf 117111747322053) (lf 117111747322053)) (node (lf 6510338137) (lf 1130517866014703642) (lf 6510338137) (lf 6510338137))) (node (node (lf 5436219409) (lf 3473717) (lf 7305739405685070168100) (lf 5436219409)) (node (lf 61026184060943) (lf 1135024762768031830) (lf 61026184060943) (lf 61026184060943)) (node (lf 5167947789) (lf 138546787336246) (lf 5167947789) (lf 5167947789)) (node (lf 909421) (lf 140754334122032) (lf 909421) (lf 909421))) (node (node (lf 12416393367) (lf 3375461) (lf 12416393367) (lf 12416393367)) (node (lf 134702322458773) (lf 1026919677798285340) (lf 134702322458773) (lf 134702322458773)) (node (lf 14295916739) (lf 1144027563506270286) (lf 14295916739) (lf 14295916739)) (node (lf 17248919785) (lf 6493893502061884063756) (lf 17248919785) (lf 17248919785))) (node (node (lf 122606218043535) (lf 783713205506916382) (lf 122606218043535) (lf 122606218043535)) (node (lf 139100906021045) (lf 7600869293167915466782) (lf 139100906021045) (lf 139100906021045)) (node (lf 14564384981) (lf 1022398488803180558) (lf 14564384981) (lf 14564384981)) (node (lf 2089207) (lf 1153022669206519822) (lf 2089207) (lf 2089207))))) (node (node (node (node (lf 1138823) (lf 17248755897) (lf 792721505279934484) (lf 1138823)) (node (lf 11476983971) (lf 963864887183458348) (lf 11476983971) (lf 11476983971)) (node (lf 34638576148527) (lf 963857188119035934) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389353501) (lf 1022401787740766228) (lf 8389353501) (lf 8389353501))) (node (node (lf 11476885643) (lf 3326223) (lf 828753601639153702) (lf 11476885643)) (node (lf 11611234443) (lf 1026922978682372154) (lf 11611234443) (lf 11611234443)) (node (lf 127008023109831) (lf 837768490630168628) (lf 127008023109831) (lf 127008023109831)) (node (lf 130307766132933) (lf 127558583844968) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 10403111059) (lf 3473729) (lf 1153024870511509552) (lf 10403111059)) (node (lf 8781442908838841073806) (lf 139647037456480) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 100949364644900102929465414) (lf 102261024571450) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1958059) (lf 1130531062436134972) (lf 1958059) (lf 1958059))) (node (node (lf 86871821664394) (lf 3252619) (lf 86871821664394) (lf 86871821664394)) (node (lf 12416622761) (lf 1035930175722176540) (lf 12416622761) (lf 12416622761)) (node (lf 1098997070630109380) (lf 1144031961552781398) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 974931) (lf 936836692819181580) (lf 974931) (lf 974931)))) (node (node (node (lf 1351813) (lf 2072701) (lf 8191210134026410508308) (lf 1351813)) (node (lf 125906229502117) (lf 963865986695086126) (lf 125906229502117) (lf 125906229502117)) (node (lf 1144019321196232862) (lf 9297996777246626889772) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 53332690034719) (lf 1022401787874983958) (lf 53332690034719) (lf 53332690034719))) (node (node (lf 918828891648401540) (lf 3408159) (lf 999900283084193848) (lf 918828891648401540)) (node (lf 103915728511147) (lf 954876379626373198) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047159881) (lf 1144013269855060020) (lf 7047159881) (lf 7047159881)) (node (lf 108203214782563297027211302) (lf 1022413883576811558) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 810731505810817156) (lf 3457359) (lf 1153029269094957112) (lf 810731505810817156)) (node (lf 797232803100295312) (lf 927828389891653660) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 131406606491847) (lf 954875277631717452) (lf 131406606491847) (lf 131406606491847)) (node (lf 16980484325) (lf 140752723673156) (lf 16980484325) (lf 16980484325))) (node (node (lf 17044242358287) (lf 3539327) (lf 17044242358287) (lf 17044242358287)) (node (lf 105015911276699) (lf 1135020364117164060) (lf 105015911276699) (lf 105015911276699)) (node (lf 135804653084887) (lf 9371981942711529554020) (lf 135804653084887) (lf 135804653084887)) (node (lf 2056371) (lf 6124985643284297842702) (lf 2056371) (lf 2056371)))) (node (node (node (lf 335889) (lf 9445881521099734106334) (lf 1153018271696814102) (lf 335889)) (node (lf 8486285992611741450374) (lf 954862082686615559) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14161584323) (lf 1135001672419639340) (lf 14161584323) (lf 14161584323)) (node (lf 69825364353055) (lf 140754333909014) (lf 69825364353055) (lf 69825364353055))) (node (node (lf 113811198828687) (lf 3522861) (lf 972891879459455056) (lf 113811198828687)) (node (lf 8707709976289488486564) (lf 1035944471454072916) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 6107521091) (lf 113256140750902) (lf 6107521091) (lf 6107521091)) (node (lf 1621353596925313064) (lf 140754334040102) (lf 1621353596925313064) (lf 1621353596925313064))) (node (node (lf 963853893275631750) (lf 3342681) (lf 8191327250706466537534) (lf 963853893275631750)) (node (lf 93091568025198314593337380) (lf 95661135872028) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14027448525) (lf 954876376740692046) (lf 14027448525) (lf 14027448525)) (node (lf 17114718439) (lf 1130525566756962392) (lf 17114718439) (lf 17114718439))) (node (node (lf 105014166282391) (lf 116557158711324) (lf 105014166282391) (lf 105014166282391)) (node (lf 68723570860061) (lf 139646433181724) (lf 68723570860061) (lf 68723570860061)) (node (lf 9076798002144061472918) (lf 1022420478901846028) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980549845) (lf 936836692953399310) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 1646737) (lf 3178761) (lf 855771900465889306) (lf 1646737)) (node (lf 11879653543) (lf 9060433974) (lf 11879653543) (lf 11879653543)) (node (lf 8412670170696942895236) (lf 927837186790375470) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 827491) (lf 140754333941786) (lf 827491) (lf 827491))) (node (node (lf 14026940559) (lf 3424567) (lf 8191147093527231856678) (lf 14026940559)) (node (lf 97318524510375) (lf 125353251864666) (lf 97318524510375) (lf 97318524510375)) (node (lf 130306155323589) (lf 138546787385398) (lf 130306155323589) (lf 130306155323589)) (node (lf 892971) (lf 1022424879901212728) (lf 892971) (lf 892971))) (node (node (lf 14563877013) (lf 3424615) (lf 14563877013) (lf 14563877013)) (node (lf 9002839869819446395028) (lf 102258474139676) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 963886882651390098) (lf 116554675732564) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 17248919729) (lf 6936642381429482881036) (lf 17248919729) (lf 17248919729))) (node (node (lf 8191075032088930599054) (lf 86870344810526) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1135011022429913260) (lf 1026907583170396190) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 14564368537) (lf 1022408384407977998) (lf 14564368537) (lf 14564368537)) (node (lf 17114783959) (lf 8191210130727875624974) (lf 17114783959) (lf 17114783959)))))) (node (node (node (node (node (lf 548871) (lf 16577798361) (lf 1153040261392826382) (lf 548871)) (node (lf 88521290481808) (lf 1144001175697211422) (lf 88521290481808) (lf 88521290481808)) (node (lf 1564735) (lf 918821191442595870) (lf 1564735) (lf 1564735)) (node (lf 52232909840411) (lf 1130507969604599822) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1138699) (lf 3326217) (lf 7010555466210603302938) (lf 1138699)) (node (lf 15637749925) (lf 138547391594550) (lf 15637749925) (lf 15637749925)) (node (lf 47834058006599) (lf 963865984212058158) (lf 47834058006599) (lf 47834058006599)) (node (lf 1859779) (lf 124807187529788) (lf 1859779) (lf 1859779))) (node (node (lf 14027071633) (lf 3309881) (lf 8560118003799113007142) (lf 14027071633)) (node (lf 131403519221927) (lf 138547525812314) (lf 131403519221927) (lf 131403519221927)) (node (lf 936861435992506508) (lf 1144052852273938486) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 811051) (lf 1130525564609478712) (lf 811051) (lf 811051))) (node (node (lf 1269787) (lf 3228009) (lf 1269787) (lf 1269787)) (node (lf 34638441930775) (lf 6442893340) (lf 34638441930775) (lf 34638441930775)) (node (lf 5973385285) (lf 1144030862041153620) (lf 5973385285) (lf 5973385285)) (node (lf 17248690353) (lf 8191029985643268849676) (lf 17248690353) (lf 17248690353)))) (node (node (node (lf 1597579) (lf 1108019664322756792) (lf 6789140490831622602772) (lf 1597579)) (node (lf 55528894341157) (lf 1035922481221517356) (lf 55528894341157) (lf 55528894341157)) (node (lf 34638307647519) (lf 1134993975838244894) (lf 34638307647519) (lf 34638307647519)) (node (lf 6510190621) (lf 1022420479438716948) (lf 6510190621) (lf 6510190621))) (node (node (lf 42334217805837) (lf 3293461) (lf 828759099197292592) (lf 42334217805837)) (node (lf 12550758539) (lf 1144016568860000314) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 837768493180338228) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130307497435301) (lf 1022418281489170468) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 7748434236364146507923) (lf 3195205) (lf 1153029268558086192) (lf 7748434236364146507923)) (node (lf 26941189365801) (lf 1144039658604183652) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858300615) (lf 1035930175722487866) (lf 114912858300615) (lf 114912858300615)) (node (lf 1663147) (lf 1130517868430622782) (lf 1663147) (lf 1663147))) (node (node (lf 15944730714125) (lf 3391869) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064422427) (lf 963882476215304220) (lf 33539064422427) (lf 33539064422427)) (node (lf 1098997070629994644) (lf 138546787385434) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2023669) (lf 7010510422517748121612) (lf 2023669) (lf 2023669)))) (node (node (node (lf 319495) (lf 1153060609606975676) (lf 792721505414152214) (lf 319495)) (node (lf 8412526040113757855876) (lf 1035923580733145134) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4094107697) (lf 9371900847131911159852) (lf 4094107697) (lf 4094107697)) (node (lf 53332689936415) (lf 1022418280549646358) (lf 53332689936415) (lf 53332689936415))) (node (node (lf 81604190059559036492267526) (lf 3227941) (lf 972880884343177276) (lf 81604190059559036492267526)) (node (lf 103915728511141) (lf 113258623926350) (lf 103915728511141) (lf 103915728511141)) (node (lf 15638012103) (lf 9371972909123995729972) (lf 15638012103) (lf 15638012103)) (node (lf 131407143297191) (lf 1130507971215212582) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1237015) (lf 3260753) (lf 1153029269363392572) (lf 1237015)) (node (lf 12550840499) (lf 94561624227868) (lf 12550840499) (lf 12550840499)) (node (lf 8191291231262545068174) (lf 112156629221452) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 15906480301) (lf 1130525565549002822) (lf 15906480301) (lf 15906480301))) (node (node (lf 52231030431771) (lf 86870344319004) (lf 52231030431771) (lf 52231030431771)) (node (lf 9224227824150619963546) (lf 1026937269984591900) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 122609976631495) (lf 1022398488668962828) (lf 122609976631495) (lf 122609976631495)) (node (lf 2007157) (lf 8191029986742780477454) (lf 2007157) (lf 2007157)))) (node (node (node (lf 1106053) (lf 17249067261) (lf 8191210135125922136086) (lf 1106053)) (node (lf 2751782949) (lf 1035926879268028468) (lf 2751782949) (lf 2751782949)) (node (lf 1613893) (lf 9371981911925203976236) (lf 1613893) (lf 1613893)) (node (lf 140202699514015) (lf 1022413882771505178) (lf 140202699514015) (lf 140202699514015))) (node (node (lf 7600842271574514024582) (lf 3522863) (lf 140752387833950) (lf 7600842271574514024582)) (node (lf 1433647) (lf 1144030862645379156) (lf 1433647) (lf 1433647)) (node (lf 13893197963) (lf 1144030862041055286) (lf 13893197963) (lf 13893197963)) (node (lf 15638257833) (lf 1022425978875985968) (lf 15638257833) (lf 15638257833))) (node (node (lf 3825410071) (lf 3195229) (lf 1153043563685855302) (lf 3825410071)) (node (lf 103915996995733) (lf 1135002771930857500) (lf 103915996995733) (lf 103915996995733)) (node (lf 14027432081) (lf 9298122896727891165262) (lf 14027432081) (lf 14027432081)) (node (lf 16040714415) (lf 1130531064717836382) (lf 16040714415) (lf 16040714415))) (node (node (lf 87421577519247) (lf 125353251864604) (lf 87421577519247) (lf 87421577519247)) (node (lf 8389107757) (lf 1135032458745249820) (lf 8389107757) (lf 8389107757)) (node (lf 53332287332425) (lf 1022431474018287628) (lf 53332287332425) (lf 53332287332425)) (node (lf 2023543) (lf 1153011674090078222) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 286739) (lf 17248985305) (lf 720660612706942996) (lf 286739)) (node (lf 88521290481808) (lf 94566925910060) (lf 88521290481808) (lf 88521290481808)) (node (lf 8523341883) (lf 927828391100006430) (lf 8523341883) (lf 8523341883)) (node (lf 8389402715) (lf 1130517865209397262) (lf 8389402715) (lf 8389402715))) (node (node (lf 9597722763) (lf 3260685) (lf 1153024869035114522) (lf 9597722763)) (node (lf 1400875) (lf 918836587491065914) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 1135002771931217966) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 64328477483045) (lf 124807724400708) (lf 64328477483045) (lf 64328477483045))) (node (node (lf 1543675923) (lf 3473723) (lf 7969849215037097885734) (lf 1543675923)) (node (lf 96218744414351) (lf 125351037239303) (lf 96218744414351) (lf 96218744414351)) (node (lf 1062963875027648652) (lf 9298086856935755857978) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 1941731) (lf 1130507972691607612) (lf 1941731) (lf 1941731))) (node (node (lf 50029859659795) (lf 3457387) (lf 50029859659795) (lf 50029859659795)) (node (lf 93696104730989123407855654) (lf 139646432886812) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 119311307530437) (lf 9372081013107238862932) (lf 119311307530437) (lf 119311307530437)) (node (lf 1153052362329948336) (lf 1153006176397639692) (lf 1153052362329948336) (lf 1153052362329948336)))) (node (node (node (lf 7158066364012550996100) (lf 1024123) (lf 7010510426915794632724) (lf 7158066364012550996100)) (node (lf 88255274414894044227608580) (lf 810743599364210734) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 105015911243935) (lf 9371729710346070769708) (lf 105015911243935) (lf 105015911243935)) (node (lf 8389304349) (lf 1022425976996937748) (lf 8389304349) (lf 8389304349))) (node (node (lf 81000834017453136196747268) (lf 3227927) (lf 972874287273410608) (lf 81000834017453136196747268)) (node (lf 33538393350181) (lf 112159112249420) (lf 33538393350181) (lf 33538393350181)) (node (lf 5973286983) (lf 918833286473154612) (lf 5973286983) (lf 5973286983)) (node (lf 8707908163813707907236) (lf 1022424878559035428) (lf 8707908163813707907236) (lf 8707908163813707907236))) (node (node (lf 83418980732527781374738436) (lf 3342661) (lf 1153043562209460272) (lf 83418980732527781374738436)) (node (lf 11215841098488869093392) (lf 1135033558995271782) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 131405666967751) (lf 9371972912422530613306) (lf 131405666967751) (lf 131405666967751)) (node (lf 8389501005) (lf 140752723623998) (lf 8389501005) (lf 8389501005))) (node (node (lf 1946378253) (lf 3539325) (lf 1946378253) (lf 1946378253)) (node (lf 94905178124557991190806554) (lf 1135019264605519900) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 48934106488855) (lf 1144052852273938522) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007219) (lf 7010609501709550452748) (lf 2007219) (lf 2007219)))) (node (node (node (lf 1368199) (lf 14093884496544902529086) (lf 882793497961725974) (lf 1368199)) (node (lf 88859811084653856798556166) (lf 1144009971790233646) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 175926021685296) (lf 9371909854331165917228) (lf 175926021685296) (lf 175926021685296)) (node (lf 52232909938719) (lf 1022424877619511318) (lf 52232909938719) (lf 52232909938719))) (node (node (lf 81605370723245044522893318) (lf 3211559) (lf 891817190561988670) (lf 81605370723245044522893318)) (node (lf 130304812916909) (lf 1035941172919189582) (lf 130304812916909) (lf 130304812916909)) (node (lf 14564335817) (lf 963872580610506806) (lf 14564335817) (lf 14564335817)) (node (lf 9076843046387410583718) (lf 1022431475763118118) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 84023517546404981246148614) (lf 3473751) (lf 1153043563014766652) (lf 84023517546404981246148614)) (node (lf 12550824083) (lf 954857684640038940) (lf 12550824083) (lf 12550824083)) (node (lf 8781650092016033906830) (lf 1026932871938179148) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8523735119) (lf 1022435876628267088) (lf 8523735119) (lf 8523735119))) (node (node (lf 52231030431759) (lf 98964972404764) (lf 52231030431759) (lf 52231030431759)) (node (lf 4094124085) (lf 117654187327516) (lf 4094124085) (lf 4094124085)) (node (lf 122609976533143) (lf 137999447851020) (lf 122609976533143) (lf 122609976533143)) (node (lf 7852564565) (lf 6493947546356924235790) (lf 7852564565) (lf 7852564565)))) (node (node (node (lf 1646727) (lf 3162371) (lf 8560289131788860375062) (lf 1646727)) (node (lf 3288670245) (lf 102263507337270) (lf 3288670245) (lf 3288670245)) (node (lf 97926681115943860034904068) (lf 95663551856686) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 139652943691934) (lf 1022424877887946778) (lf 139652943691934) (lf 139652943691934))) (node (node (lf 5435957263) (lf 3309873) (lf 1153012775078117412) (lf 5435957263)) (node (lf 26941189316623) (lf 117656804655190) (lf 26941189316623) (lf 26941189316623)) (node (lf 5436448837) (lf 6443188278) (lf 5436448837) (lf 5436448837)) (node (lf 15638241481) (lf 1130525564072607792) (lf 15638241481) (lf 15638241481))) (node (node (lf 5973155865) (lf 3318163) (lf 5973155865) (lf 5973155865)) (node (lf 101716973625493) (lf 954862082686615580) (lf 101716973625493) (lf 101716973625493)) (node (lf 6107603027) (lf 1144027563506221134) (lf 6107603027) (lf 6107603027)) (node (lf 17248936145) (lf 140754334580840) (lf 17248936145) (lf 17248936145))) (node (node (lf 122606218076303) (lf 139646903238684) (lf 122606218076303) (lf 122606218076303)) (node (lf 68723570810909) (lf 1144052852273938460) (lf 68723570810909) (lf 68723570810909)) (node (lf 12691792317210438467608) (lf 1044959917515800588) (lf 12691792317210438467608) (lf 12691792317210438467608)) (node (lf 7986798679) (lf 8191147080333092323342) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1204357) (lf 16443449529) (lf 1153006176934510612) (lf 1204357)) (node (lf 11208532131) (lf 918828887084204039) (lf 11208532131) (lf 11208532131)) (node (lf 4228243487) (lf 954849988864278558) (lf 4228243487) (lf 4228243487)) (node (lf 6107602973) (lf 1044959917650018318) (lf 6107602973) (lf 6107602973))) (node (node (lf 10403045515) (lf 3244303) (lf 855774099891798052) (lf 10403045515)) (node (lf 11745468587) (lf 102263507599418) (lf 11745468587) (lf 11745468587)) (node (lf 127008023060679) (lf 9371972905825460846638) (lf 127008023060679) (lf 127008023060679)) (node (lf 107598678076773038304280644) (lf 124809066578008) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 10403094675) (lf 3375425) (lf 1153029267886997542) (lf 10403094675)) (node (lf 131404458745999) (lf 138547391594592) (lf 131404458745999) (lf 131404458745999)) (node (lf 52232238784527) (lf 963872581281824826) (lf 52232238784527) (lf 52232238784527)) (node (lf 1958115) (lf 1022435875286089788) (lf 1958115) (lf 1958115))) (node (node (lf 102815008776339) (lf 3391859) (lf 102815008776339) (lf 102815008776339)) (node (lf 31339772813353) (lf 102260621656092) (lf 31339772813353) (lf 31339772813353)) (node (lf 119311307415701) (lf 1026938369496318038) (lf 119311307415701) (lf 119311307415701)) (node (lf 958563) (lf 846764700271607820) (lf 958563) (lf 958563)))) (node (node (node (lf 565253) (lf 2072827) (lf 7010609506107596963860) (lf 565253)) (node (lf 125905692565667) (lf 918829990421299246) (lf 125905692565667) (lf 125905692565667)) (node (lf 105015844126878) (lf 94564442882092) (lf 105015844126878) (lf 105015844126878)) (node (lf 53332690034775) (lf 1130525562193559572) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 774698310208405636) (lf 3162395) (lf 855785095008075832) (lf 774698310208405636)) (node (lf 90673421238059478307651596) (lf 1026932871938015239) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 9298122882434240004148) (lf 7047028805) (lf 7047028805)) (node (lf 57731273252903) (lf 1044959919126413348) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 117108257235091) (lf 3260743) (lf 7674701319752812838968) (lf 117108257235091)) (node (lf 11879702673) (lf 1144052852877934716) (lf 11879702673) (lf 11879702673)) (node (lf 122609439695047) (lf 927853679867445324) (lf 122609439695047) (lf 122609439695047)) (node (lf 2072813) (lf 1022435875822960708) (lf 2072813) (lf 2072813))) (node (node (lf 4093878293) (lf 3441023) (lf 4093878293) (lf 4093878293)) (node (lf 103916399648923) (lf 113255738097692) (lf 103916399648923) (lf 103916399648923)) (node (lf 119311441748167) (lf 1144040757645852768) (lf 119311441748167) (lf 119311441748167)) (node (lf 2023603) (lf 1153035863212032012) (lf 2023603) (lf 2023603)))) (node (node (node (lf 598023) (lf 141304358756543) (lf 8191093041535610290198) (lf 598023)) (node (lf 127005338443943) (lf 837768495797583924) (lf 127005338443943) (lf 127005338443943)) (node (lf 97322144410151951708749891) (lf 1135001672419590188) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 69825364418639) (lf 1022435872735952918) (lf 69825364418639) (lf 69825364418639))) (node (node (lf 113811198713999) (lf 3375405) (lf 1044939577892864062) (lf 113811198713999)) (node (lf 130303739076749) (lf 116557158809684) (lf 130303739076749) (lf 130303739076749)) (node (lf 5302231115) (lf 1144016568389681206) (lf 5302231115) (lf 5302231115)) (node (lf 57731273498665) (lf 1130525563401519142) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 118208171532435) (lf 3227993) (lf 1153029269497610302) (lf 118208171532435)) (node (lf 33538930286613) (lf 1035922479140667420) (lf 33538930286613) (lf 33538930286613)) (node (lf 12396576851988690042896) (lf 9371972922318135263308) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2089199) (lf 140752723771472) (lf 2089199) (lf 2089199))) (node (node (lf 105014166282395) (lf 102263507337244) (lf 105014166282395) (lf 105014166282395)) (node (lf 68723570860085) (lf 125351037190172) (lf 68723570860085) (lf 68723570860085)) (node (lf 8191327264458147414166) (lf 1022413881831981068) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 2007253) (lf 846764700405825550) (lf 2007253) (lf 2007253)))) (node (node (node (lf 1646725) (lf 3514795) (lf 792721505682587674) (lf 1646725)) (node (lf 7046832169) (lf 116557158711350) (lf 7046832169) (lf 7046832169)) (node (lf 125908377247941) (lf 9297996778346138517550) (lf 125908377247941) (lf 125908377247941)) (node (lf 6510338129) (lf 1130525562596212762) (lf 6510338129) (lf 6510338129))) (node (node (lf 9731956877) (lf 3522869) (lf 1153022670682914852) (lf 9731956877)) (node (lf 34637770711055) (lf 1135024762902249558) (lf 34637770711055) (lf 34637770711055)) (node (lf 114912724082885) (lf 139646433181750) (lf 114912724082885) (lf 114912724082885)) (node (lf 893027) (lf 1022420481854636088) (lf 893027) (lf 893027))) (node (node (lf 14563877015) (lf 3424613) (lf 14563877015) (lf 14563877015)) (node (lf 6936804533563976614036) (lf 1035926877187244060) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14295916691) (lf 9372081009808703979598) (lf 14295916691) (lf 14295916691)) (node (lf 15906709713) (lf 7010402336126691033100) (lf 15906709713) (lf 15906709713))) (node (node (lf 122608365592727) (lf 918821194328277022) (lf 122608365592727) (lf 122608365592727)) (node (lf 139100906021037) (lf 9371756724247253647390) (lf 139100906021037) (lf 139100906021037)) (node (lf 14564384969) (lf 1022399588314824718) (lf 14564384969) (lf 14564384969)) (node (lf 2023655) (lf 1153024868229808142) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 1204359) (lf 15638143161) (lf 846764700808478740) (lf 1204359)) (node (lf 12013854883) (lf 94566926204972) (lf 12013854883) (lf 12013854883)) (node (lf 34638576148511) (lf 9371909846634584522782) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510256205) (lf 124805308383252) (lf 6510256205) (lf 6510256205))) (node (node (lf 13624369291) (lf 3178773) (lf 855775199403425830) (lf 13624369291)) (node (lf 11745452195) (lf 1035930177802911802) (lf 11745452195) (lf 11745452195)) (node (lf 7896134315035445444742) (lf 954862082686631988) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 130307766132901) (lf 17181728928) (lf 130307766132901) (lf 130307766132901))) (node (node (lf 12013723795) (lf 3522881) (lf 7674701315354766327856) (lf 12013723795)) (node (lf 8781505959783715651726) (lf 1035953267547095140) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 100948774286038799349235726) (lf 1035930175722438714) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1859787) (lf 140752723607612) (lf 1859787) (lf 1859787))) (node (node (lf 102265185853586) (lf 3449251) (lf 102265185853586) (lf 102265185853586)) (node (lf 12416622745) (lf 1135009369000722460) (lf 12416622745) (lf 12416622745)) (node (lf 972894631594852500) (lf 9371981935014948159574) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 974899) (lf 999887087602483212) (lf 974899) (lf 974899)))) (node (node (node (lf 1613957) (lf 14020088513050675347516) (lf 1153025968144105492) (lf 1613957)) (node (lf 6641602578041397330052) (lf 963865986829303854) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 139650795946142) (lf 9298086849239174463532) (lf 139650795946142) (lf 139650795946142)) (node (lf 53332690001999) (lf 124805308399638) (lf 53332690001999) (lf 53332690001999))) (node (node (lf 1171471) (lf 3490079) (lf 1044936279357980728) (lf 1171471)) (node (lf 97318390292621) (lf 963883578881130574) (lf 97318390292621) (lf 97318390292621)) (node (lf 99135754527527676485877828) (lf 1026919677798645812) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 131407277777095) (lf 1022418281623388198) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 954846693886673028) (lf 3490127) (lf 1153030368606601272) (lf 954846693886673028)) (node (lf 1466419) (lf 86867458637852) (lf 1466419) (lf 1466419)) (node (lf 122609439662223) (lf 9298113888429124780108) (lf 122609439662223) (lf 122609439662223)) (node (lf 15906676941) (lf 140754334285892) (lf 15906676941) (lf 15906676941))) (node (node (lf 34636696870935) (lf 8925921287) (lf 34636696870935) (lf 34636696870935)) (node (lf 105015911211163) (lf 1144027563506122780) (lf 105015911211163) (lf 105015911211163)) (node (lf 122610110881943) (lf 9372081021903331885156) (lf 122610110881943) (lf 122610110881943)) (node (lf 1859795) (lf 6493920524759159963662) (lf 1859795) (lf 1859795)))) (node (node (node (lf 598033) (lf 9445881521099734106302) (lf 1153024868766679062) (lf 598033)) (node (lf 1035920284480454790) (lf 98964972716084) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13624729795) (lf 1144008871808598060) (lf 13624729795) (lf 13624729795)) (node (lf 105784551419033653416149022) (lf 124805308432410) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 6420178585566483398790) (lf 3359023) (lf 999913477223727184) (lf 6420178585566483398790)) (node (lf 8707655931444491223180) (lf 1135023663256404052) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 13893214411) (lf 1135020364117164086) (lf 13893214411) (lf 13893214411)) (node (lf 15638257893) (lf 1022418282294476848) (lf 15638257893) (lf 15638257893))) (node (node (lf 963857191877664902) (lf 3359067) (lf 1153049060707205182) (lf 963857191877664902)) (node (lf 93091568025198314593337364) (lf 927837185984806940) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 114912858316945) (lf 963883575995449422) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040911055) (lf 1044959922616074328) (lf 16040911055) (lf 16040911055))) (node (node (lf 122606352326807) (lf 8926216220) (lf 122606352326807) (lf 122606352326807)) (node (lf 4094074925) (lf 125351037239324) (lf 4094074925) (lf 4094074925)) (node (lf 9076798001593970114710) (lf 1022421578413490188) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549813) (lf 972865489972428814) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 1384601) (lf 3211529) (lf 999887088542007322) (lf 1384601)) (node (lf 12416524455) (lf 8926265398) (lf 12416524455) (lf 12416524455)) (node (lf 8412670172895966150788) (lf 927837187193028654) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 843875) (lf 124805576917028) (lf 843875) (lf 843875))) (node (node (lf 10805715085) (lf 3473719) (lf 1153018272770555942) (lf 10805715085)) (node (lf 105015240155307) (lf 125353386082394) (lf 105015240155307) (lf 105015240155307)) (node (lf 114912724033677) (lf 139646433230902) (lf 114912724033677) (lf 114912724033677)) (node (lf 909411) (lf 1022425979412856888) (lf 909411) (lf 909411))) (node (node (lf 12416458905) (lf 3457383) (lf 12416458905) (lf 12416458905)) (node (lf 9002857884217955877012) (lf 112155286749212) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1744981) (lf 1135023662652145748) (lf 1744981) (lf 1744981)) (node (lf 15906513073) (lf 8191020978444014092300) (lf 15906513073) (lf 15906513073))) (node (node (lf 8191210140627843104918) (lf 86870344859678) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 138551150198964) (lf 1144001175226859550) (lf 138551150198964) (lf 138551150198964)) (node (lf 977398781112287384) (lf 1130494775464869902) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 16577781975) (lf 1153025967741452302) (lf 16577781975) (lf 16577781975)))))) (node (node (node (node (node (lf 155659) (lf 16577798329) (lf 1153043559927758862) (lf 155659)) (node (lf 88521290481808) (lf 1144001175831429150) (lf 88521290481808) (lf 88521290481808)) (node (lf 4228341815) (lf 9298077834343338311710) (lf 4228341815) (lf 4228341815)) (node (lf 104576584825607806998102042) (lf 1022424877082640398) (lf 104576584825607806998102042) (lf 104576584825607806998102042))) (node (node (lf 1006739467) (lf 3178765) (lf 1153018271965249562) (lf 1006739467)) (node (lf 12416589993) (lf 138547525812278) (lf 12416589993) (lf 12416589993)) (node (lf 56630687899719) (lf 9298122879135705120814) (lf 56630687899719) (lf 56630687899719)) (node (lf 1859747) (lf 138001327063100) (lf 1859747) (lf 1859747))) (node (node (lf 14027202705) (lf 3359035) (lf 1153024869840420902) (lf 14027202705)) (node (lf 105015240155279) (lf 139646903238746) (lf 105015240155279) (lf 105015240155279)) (node (lf 8707800064226900869260) (lf 918836585008037946) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 614443) (lf 140752723574840) (lf 614443) (lf 614443))) (node (node (lf 32437673631771) (lf 3309929) (lf 32437673631771) (lf 32437673631771)) (node (lf 31339772698647) (lf 125351036895260) (lf 31339772698647) (lf 31339772698647)) (node (lf 5973385237) (lf 9298185950421209350228) (lf 5973385237) (lf 5973385237)) (node (lf 1153052362330144976) (lf 720660612170072076) (lf 1153052362330144976) (lf 1153052362330144976)))) (node (node (node (lf 1335443) (lf 1153056760108089528) (lf 6936714443421567451156) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 1135001673023848492) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 69823216672815) (lf 1144001175227203614) (lf 69823216672815) (lf 69823216672815)) (node (lf 8389402653) (lf 1022421578950361108) (lf 8389402653) (lf 8389402653))) (node (node (lf 80999653353768227677749252) (lf 3326229) (lf 855780696961564720) (lf 80999653353768227677749252)) (node (lf 6862972516324592599178) (lf 1144016568994218042) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 8412553066105004310580) (lf 1646665) (lf 1646665)) (node (lf 134705543946405) (lf 1022420480512458788) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 1220629) (lf 3227973) (lf 1153030368069730352) (lf 1220629)) (node (lf 3288719405) (lf 1144039658134208519) (lf 3288719405) (lf 3288719405)) (node (lf 122609573945547) (lf 1135009369001033786) (lf 122609573945547) (lf 122609573945547)) (node (lf 9224444023323630321834) (lf 1022439173955239998) (lf 9224444023323630321834) (lf 9224444023323630321834))) (node (node (lf 33537051025429) (lf 3416479) (lf 33537051025429) (lf 33537051025429)) (node (lf 94905178124558541550665770) (lf 112156226453532) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1761367) (lf 139646433230938) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 7010555458514021908492) (lf 2056437) (lf 2056437)))) (node (node (node (lf 581639) (lf 1139548161054703804) (lf 828750302433181718) (lf 581639)) (node (lf 1368103) (lf 1035923580867362862) (lf 1368103) (lf 1368103)) (node (lf 1441185969646010416) (lf 963864884297777196) (lf 1441185969646010416) (lf 1441185969646010416)) (node (lf 69825498701855) (lf 1022420479572934678) (lf 69825498701855) (lf 69825498701855))) (node (node (lf 81605370651179753903570950) (lf 3260709) (lf 999902482107449404) (lf 81605370651179753903570950)) (node (lf 97318390243469) (lf 113258758144078) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027399365) (lf 9298194940028278063156) (lf 14027399365) (lf 14027399365)) (node (lf 135805189808295) (lf 1022424878693253158) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 47832447049751) (lf 3342673) (lf 1153030368875036732) (lf 47832447049751)) (node (lf 12148170915) (lf 837764092583575580) (lf 12148170915) (lf 12148170915)) (node (lf 8781587041621250719886) (lf 1026932871938129996) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 8523735143) (lf 1044959921408114758) (lf 8523735143) (lf 8523735143))) (node (node (lf 34636696838159) (lf 94566925828124) (lf 34636696838159) (lf 34636696838159)) (node (lf 9224218816401005428890) (lf 1135023662652096540) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 122609976631447) (lf 1022399588180606988) (lf 122609976631447) (lf 122609976631447)) (node (lf 8389566565) (lf 1153003977508569102) (lf 8389566565) (lf 8389566565)))) (node (node (node (lf 1187975) (lf 17249067261) (lf 8191237156723686408214) (lf 1187975)) (node (lf 3288670247) (lf 1135006071070359604) (lf 3288670247) (lf 3288670247)) (node (lf 55531042086981) (lf 9372080991117006307372) (lf 55531042086981) (lf 55531042086981)) (node (lf 139652943757518) (lf 1022418280818081818) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 1187857) (lf 3178801) (lf 6789149506826970382372) (lf 1187857)) (node (lf 26941189349415) (lf 117656670388310) (lf 26941189349415) (lf 26941189349415)) (node (lf 927853687049044106) (lf 117654187327542) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 15638257865) (lf 1022431476434206768) (lf 15638257865) (lf 15638257865))) (node (node (lf 5972893719) (lf 3342685) (lf 1153043564356943952) (lf 5972893719)) (node (lf 99517816152213) (lf 1144009971319816220) (lf 99517816152213) (lf 99517816152213)) (node (lf 941365585509941392) (lf 9371909873022863589454) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 17248936169) (lf 140752723886174) (lf 17248936169) (lf 17248936169))) (node (node (lf 105014032031895) (lf 126452763508764) (lf 105014032031895) (lf 105014032031895)) (node (lf 8389107741) (lf 1144039658134208540) (lf 8389107741) (lf 8389107741)) (node (lf 53332287332377) (lf 1022435872064864268) (lf 53332287332377) (lf 53332287332377)) (node (lf 8523800679) (lf 6936723447322287325198) (lf 8523800679) (lf 8523800679))))) (node (node (node (node (lf 548899) (lf 17248985273) (lf 6936669407425293664276) (lf 548899)) (node (lf 10805772432) (lf 837764097616855084) (lf 10805772432) (lf 10805772432)) (node (lf 4228309039) (lf 8486430102297896402974) (lf 4228309039) (lf 4228309039)) (node (lf 6510305309) (lf 1022435872199081998) (lf 6510305309) (lf 6510305309))) (node (node (lf 10403029131) (lf 3326221) (lf 8191210137324945391642) (lf 10403029131)) (node (lf 3154485291) (lf 927843783054671879) (lf 3154485291) (lf 3154485291)) (node (lf 98531217821732469624815622) (lf 1144009971320176686) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 57731139018789) (lf 124807858618438) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1812111379) (lf 3506491) (lf 8191210143922015158310) (lf 1812111379)) (node (lf 105015105904783) (lf 125353386082400) (lf 105015105904783) (lf 105015105904783)) (node (lf 1695823) (lf 9371873833230728282170) (lf 1695823) (lf 1695823)) (node (lf 2056429) (lf 1022424880169648188) (lf 2056429) (lf 2056429))) (node (node (lf 50031738740763) (lf 3285391) (lf 50031738740763) (lf 50031738740763)) (node (lf 93696104730989123407855638) (lf 918836583665713180) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307530389) (lf 117654187360342) (lf 119311307530389) (lf 119311307530389)) (node (lf 1153052362061512880) (lf 738678309214519308) (lf 1153052362061512880) (lf 1153052362061512880)))) (node (node (node (lf 106501) (lf 1040507) (lf 7010555462912068419604) (lf 106501)) (node (lf 95119098552483) (lf 95666437537838) (lf 95119098552483) (lf 95119098552483)) (node (lf 140200551866543) (lf 6862999537914772619308) (lf 140200551866543) (lf 140200551866543)) (node (lf 8389238813) (lf 1022431474555158548) (lf 8389238813) (lf 8389238813))) (node (node (lf 81000834017453136398098436) (lf 3277079) (lf 999895885037682736) (lf 81000834017453136398098436)) (node (lf 26941055082509) (lf 112159112298572) (lf 26941055082509) (lf 26941055082509)) (node (lf 7047028807) (lf 954862083492184116) (lf 7047028807) (lf 7047028807)) (node (lf 9003056068993060733092) (lf 1022425978070679588) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 83418980840614172431630340) (lf 3162439) (lf 1153049059767681072) (lf 83418980840614172431630340)) (node (lf 97318524526737) (lf 1144040758115811430) (lf 97318524526737) (lf 97318524526737)) (node (lf 114912858267791) (lf 9298194943326812946490) (lf 114912858267791) (lf 114912858267791)) (node (lf 8389500973) (lf 140754334236734) (lf 8389500973) (lf 8389500973))) (node (node (lf 4093878299) (lf 3359103) (lf 4093878299) (lf 4093878299)) (node (lf 105016045559987) (lf 1144026463994478620) (lf 105016045559987) (lf 105016045559987)) (node (lf 52232641372183) (lf 1135032458745249888) (lf 52232641372183) (lf 52232641372183)) (node (lf 2056439) (lf 1153024868095590412) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1630343) (lf 14093884496544902398014) (lf 999887088273571862) (lf 1630343)) (node (lf 88859811120685952419553286) (lf 1144009971924451374) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 175925887434800) (lf 94564443177004) (lf 175925887434800) (lf 175925887434800)) (node (lf 69825364451407) (lf 1022425977131155478) (lf 69825364451407) (lf 69825364451407))) (node (node (lf 96216999387275) (lf 3227943) (lf 936853186835775550) (lf 96216999387275)) (node (lf 130304007577741) (lf 1135020364721520718) (lf 130304007577741) (lf 130304007577741)) (node (lf 15638077641) (lf 102260621656118) (lf 15638077641) (lf 15638077641)) (node (lf 9076870067985174806694) (lf 1130517866820010022) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 84023517546408279848181766) (lf 3490135) (lf 1153049060572987452) (lf 84023517546408279848181766)) (node (lf 837768498751226002) (lf 94564040146972) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 1712209) (lf 1135019264605683788) (lf 1712209) (lf 1712209)) (node (lf 8523735087) (lf 1022439175163199568) (lf 8523735087) (lf 8523735087))) (node (node (lf 10551960982613777399830) (lf 98959536390151) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 4094124077) (lf 1135024762163740700) (lf 4094124077) (lf 4094124077)) (node (lf 135804653068439) (lf 1022407284762116108) (lf 135804653068439) (lf 135804653068439)) (node (lf 7852564533) (lf 7010456380421731205134) (lf 7852564533) (lf 7852564533)))) (node (node (node (lf 1187973) (lf 3195139) (lf 1153043560464629782) (lf 1187973)) (node (lf 3825541157) (lf 112159112134710) (lf 3825541157) (lf 3825541157)) (node (lf 117111747289283) (lf 95663954509870) (lf 117111747289283) (lf 117111747289283)) (node (lf 1144036915261587614) (lf 1022425977399590938) (lf 1144036915261587614) (lf 1144036915261587614))) (node (node (lf 3288473613) (lf 3391797) (lf 1153018272636338212) (lf 3288473613)) (node (lf 61026184060967) (lf 1035945570965700694) (lf 61026184060967) (lf 61026184060967)) (node (lf 44535388872717) (lf 125351037190198) (lf 44535388872717) (lf 44535388872717)) (node (lf 1908937) (lf 1044959919931719728) (lf 1908937) (lf 1908937))) (node (node (lf 10268893333) (lf 3342687) (lf 10268893333) (lf 10268893333)) (node (lf 134702591025301) (lf 98962086723612) (lf 134702591025301) (lf 134702591025301)) (node (lf 6107619411) (lf 1035941170838765646) (lf 6107619411) (lf 6107619411)) (node (lf 17248936113) (lf 720654015100207116) (lf 17248936113) (lf 17248936113))) (node (node (lf 122608365592731) (lf 139647037456412) (lf 122608365592731) (lf 122608365592731)) (node (lf 68723570745373) (lf 9297933719155262193694) (lf 68723570745373) (lf 68723570745373)) (node (lf 12691792317210304249880) (lf 140752723214348) (lf 12691792317210304249880) (lf 12691792317210304249880)) (node (lf 7986798647) (lf 1153018271159943182) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1335429) (lf 17248887001) (lf 738678309751390228) (lf 1335429)) (node (lf 11476967587) (lf 927836090164428844) (lf 11476967587) (lf 11476967587)) (node (lf 8523341871) (lf 9298113863140357341214) (lf 8523341871) (lf 8523341871)) (node (lf 8389353549) (lf 140752723230734) (lf 8389353549) (lf 8389353549))) (node (node (lf 11476787339) (lf 3260687) (lf 140748495519780) (lf 11476787339)) (node (lf 11611234467) (lf 102263507648570) (lf 11611234467) (lf 11611234467)) (node (lf 118211393151171) (lf 9298194936729743179822) (lf 118211393151171) (lf 118211393151171)) (node (lf 107598678076773038304280612) (lf 124809469231198) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 12013707411) (lf 3408193) (lf 1153043561538371622) (lf 12013707411)) (node (lf 7010555477762724118670) (lf 138547525812320) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 52232104534087) (lf 9298122885732774887482) (lf 52232104534087) (lf 52232104534087)) (node (lf 2056431) (lf 1022439173821022268) (lf 2056431) (lf 2056431))) (node (node (lf 102815008776331) (lf 3424627) (lf 102815008776331) (lf 102815008776331)) (node (lf 3825655833) (lf 102261024309276) (lf 3825655833) (lf 3825655833)) (node (lf 134704738771093) (lf 1035945568885276758) (lf 134704738771093) (lf 134704738771093)) (node (lf 958515) (lf 855771899526365196) (lf 958515) (lf 958515)))) (node (node (node (lf 1155205) (lf 2089211) (lf 7969840197942238478356) (lf 1155205)) (node (lf 125906229436579) (lf 927837189676056622) (lf 125906229436579) (lf 125906229436579)) (node (lf 139650796044462) (lf 1144008871808253996) (lf 139650796044462) (lf 139650796044462)) (node (lf 53332690034767) (lf 1044959918052671508) (lf 53332690034767) (lf 53332690034767))) (node (node (lf 918813498284261508) (lf 3244315) (lf 936849888300892216) (lf 918813498284261508)) (node (lf 90673421238057828838834188) (lf 1135019265209892940) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973352521) (lf 98962489688116) (lf 5973352521) (lf 5973352521)) (node (lf 108203214782563847118798918) (lf 140752723410980) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 117110136283283) (lf 3342663) (lf 7969849224932702535736) (lf 117110136283283)) (node (lf 11879686313) (lf 86865042718748) (lf 11879686313) (lf 11879686313)) (node (lf 113813078204559) (lf 9298086866831360507980) (lf 113813078204559) (lf 113813078204559)) (node (lf 1941709) (lf 1022439174357893188) (lf 1941709) (lf 1941709))) (node (node (lf 4093878285) (lf 3473791) (lf 4093878285) (lf 4093878285)) (node (lf 103916399583387) (lf 113256140750876) (lf 103916399583387) (lf 103916399583387)) (node (lf 119311441748119) (lf 1144052852273938528) (lf 119311441748119) (lf 119311441748119)) (node (lf 2056419) (lf 1153043559793541132) (lf 2056419) (lf 2056419)))) (node (node (node (lf 139269) (lf 140204310257855) (lf 8191102048734865047574) (lf 139269)) (node (lf 127005338427555) (lf 918833288956182580) (lf 127005338427555) (lf 127005338427555)) (node (lf 13356277955) (lf 1144008871808548908) (lf 13356277955) (lf 13356277955)) (node (lf 52232641437727) (lf 1022439171270885398) (lf 52232641437727) (lf 52232641437727))) (node (node (lf 96217938911371) (lf 3440941) (lf 140750240350270) (lf 96217938911371)) (node (lf 130304812884109) (lf 1026937272199315540) (lf 130304812884109) (lf 130304812884109)) (node (lf 6107537483) (lf 1026932871938015286) (lf 6107537483) (lf 6107537483)) (node (lf 13282128667113555558440) (lf 1044959919260631078) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 711652314142883974) (lf 3277145) (lf 8191246185913173721150) (lf 711652314142883974)) (node (lf 31339638464533) (lf 1135001672419213340) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396644407632502259728) (lf 9371981929517390020684) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958095) (lf 140754334384208) (lf 1958095) (lf 1958095))) (node (node (lf 122606352326811) (lf 112159112134684) (lf 122606352326811) (lf 122606352326811)) (node (lf 33539064438813) (lf 126450683035676) (lf 33539064438813) (lf 33539064438813)) (node (lf 9076798002144061571222) (lf 792710508485935116) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2007221) (lf 855771899660582926) (lf 2007221) (lf 2007221)))) (node (node (node (lf 1253521) (lf 3547567) (lf 828750302701617178) (lf 1253521)) (node (lf 7046897705) (lf 117656670355510) (lf 7046897705) (lf 7046897705)) (node (lf 7822338331541218279556) (lf 9371783754641110941742) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 53332690018385) (lf 1044959918455324698) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 10805715087) (lf 3359031) (lf 1153024869706203172) (lf 10805715087)) (node (lf 91277957943850287122169894) (lf 8926265434) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 114912724082829) (lf 125351037239350) (lf 114912724082829) (lf 114912724082829)) (node (lf 1007725) (lf 1022421581366280248) (lf 1007725) (lf 1007725))) (node (node (lf 10805780629) (lf 3457381) (lf 10805780629) (lf 10805780629)) (node (lf 9002857885867424759972) (lf 1135006070465789980) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134467) (lf 963886874530332756) (lf 14430134467) (lf 14430134467)) (node (lf 15906709681) (lf 1152999579327774732) (lf 15906709681) (lf 15906709681))) (node (node (lf 122608365592719) (lf 954849991347306526) (lf 122608365592719) (lf 122608365592719)) (node (lf 139100905971885) (lf 837756396002263070) (lf 139100905971885) (lf 139100905971885)) (node (lf 14564384921) (lf 124805308334094) (lf 14564384921) (lf 14564384921)) (node (lf 2023639) (lf 7674701296663068655630) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 1335431) (lf 1153056760913527000) (lf 855771900063236116) (lf 1335431)) (node (lf 8338730055520019054755) (lf 94566926254124) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 69823216705591) (lf 86867861782558) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389402709) (lf 1022407285298987028) (lf 8389402709) (lf 8389402709))) (node (node (lf 7453250302387237781643) (lf 3195157) (lf 936839992696242214) (lf 7453250302387237781643)) (node (lf 12550791339) (lf 1035930177937129530) (lf 12550791339) (lf 12550791339)) (node (lf 8486430125394151096454) (lf 98962489393204) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 134705812644037) (lf 17181925536) (lf 134705812644037) (lf 134705812644037))) (node (node (lf 14161207443) (lf 3547567) (lf 7969849220534656024624) (lf 14161207443)) (node (lf 8781505959783715618958) (lf 1035953267681312868) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 100949364644900102929465358) (lf 1135009369000984634) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1859755) (lf 140754334220348) (lf 1859755) (lf 1859755))) (node (node (lf 102265185853578) (lf 3187075) (lf 102265185853578) (lf 102265185853578)) (node (lf 101716906541208) (lf 1144016568389681180) (lf 101716906541208) (lf 101716906541208)) (node (lf 1098997070630109332) (lf 9372081014206750490710) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 811059) (lf 140748226920460) (lf 811059) (lf 811059)))) (node (node (node (lf 1105927) (lf 141304224719037) (lf 1153043560330412052) (lf 1105927)) (node (lf 8412490009117514285188) (lf 95666437832750) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4228358201) (lf 954857685043019820) (lf 4228358201) (lf 4228358201)) (node (lf 69825498701911) (lf 137999447932950) (lf 69825498701911) (lf 69825498701911))) (node (node (lf 25840603766799) (lf 3522847) (lf 140749837697080) (lf 25840603766799)) (node (lf 103915460059301) (lf 963883579015348302) (lf 103915460059301) (lf 103915460059301)) (node (lf 13490512069) (lf 1135006070466150452) (lf 13490512069) (lf 13490512069)) (node (lf 131407277777063) (lf 1022420480646676518) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 7822230218758660702340) (lf 3178833) (lf 1153043562746331192) (lf 7822230218758660702340)) (node (lf 3691421747) (lf 86867861291036) (lf 3691421747) (lf 3691421747)) (node (lf 131405532684431) (lf 9371900864724097204300) (lf 131405532684431) (lf 131405532684431)) (node (lf 15906676909) (lf 1022431477910601798) (lf 15906676909) (lf 15906676909))) (node (node (lf 52228882915351) (lf 113258623778823) (lf 52228882915351) (lf 52228882915351)) (node (lf 102816351084699) (lf 963886874261880860) (lf 102816351084699) (lf 102816351084699)) (node (lf 135804250415303) (lf 9372081023002843512934) (lf 135804250415303) (lf 135804250415303)) (node (lf 1859763) (lf 7010429358823966933006) (lf 1859763) (lf 1859763)))) (node (node (node (lf 598041) (lf 9445881521099733975230) (lf 7231979443291280621590) (lf 598041)) (node (lf 1035923583082487942) (lf 98964972765236) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 14161600707) (lf 9298185928430976794668) (lf 14161600707) (lf 14161600707)) (node (lf 140202699579599) (lf 137999447965722) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 7600770206283894702214) (lf 3408175) (lf 140751448309840) (lf 7600770206283894702214)) (node (lf 8707709976289488486540) (lf 1135023662652096519) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 13758980291) (lf 1144027563506122806) (lf 13758980291) (lf 13758980291)) (node (lf 15638257893) (lf 1022421580829409328) (lf 15638257893) (lf 15638257893))) (node (node (lf 963857191810515078) (lf 3391835) (lf 1153035866970128452) (lf 963857191810515078)) (node (lf 93091568025196665124454420) (lf 954858784151683100) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027448521) (lf 963883576398102606) (lf 14027448521) (lf 14027448521)) (node (lf 16040911023) (lf 140752723837016) (lf 16040911023) (lf 16040911023))) (node (node (lf 105014166282383) (lf 9060433948) (lf 105014166282383) (lf 105014166282383)) (node (lf 4094074909) (lf 126450683084828) (lf 4094074909) (lf 4094074909)) (node (lf 1777753) (lf 1130507969470382092) (lf 1777753) (lf 1777753)) (node (lf 16443547861) (lf 999887087736700942) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 1646745) (lf 3227913) (lf 140748227035162) (lf 1646745)) (node (lf 15637749927) (lf 9060483126) (lf 15637749927) (lf 15637749927)) (node (lf 8412670172896167501956) (lf 8486430111093989425198) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 811075) (lf 124805711134758) (lf 811075) (lf 811075))) (node (node (lf 11879456909) (lf 3522871) (lf 6936804525309719674918) (lf 11879456909)) (node (lf 97318524510351) (lf 126452763508826) (lf 97318524510351) (lf 97318524510351)) (node (lf 130306155323533) (lf 1144039658134208566) (lf 130306155323533) (lf 130306155323533)) (node (lf 909387) (lf 1022431476971077688) (lf 909387) (lf 909387))) (node (node (lf 14563942553) (lf 3539303) (lf 14563942553) (lf 14563942553)) (node (lf 9002857885867424645268) (lf 113254932594716) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 48933972369477) (lf 1026937269984690260) (lf 48933972369477) (lf 48933972369477)) (node (lf 17248886993) (lf 1153002877862707212) (lf 17248886993) (lf 17248886993))) (node (node (lf 8191210140627843104910) (lf 1035914784640122910) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 138551150198956) (lf 7600896314765679738910) (lf 138551150198956) (lf 138551150198956)) (node (lf 6376087579) (lf 1022413881966198798) (lf 6376087579) (lf 6376087579)) (node (lf 17249001705) (lf 1153029266276384782) (lf 17249001705) (lf 17249001705)))))))
set_option maxRecDepth 524288 in
private def p38509 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c5878f1f194e36bc4114ca78dd60e746538d2b079a330a653c39d0dd60f841e98ca6961f1ebc3d3881f03022082461c7af0f4e230c4118b0f1b5f05fc74f4b0f8f4e1ebc46188210dde1bc49488da91d3e2c3c5654d4d9b5e3da2565c7210e2e1e347ab92a10206020c8df80491e96151c70c85131595351e44489a111552c3e6a3860d1a9a2c3a6a3cafd1b4215943118d46a56717cc3338f6895fb2bf457d8082961f2c2c5878082a55f092441b8839086e4aba958d1ab10f94abe12f8ec49a9b15946a686171b41230e38b88c30f1a3a7c956c17d2557041410752a9a3c6167a6f8c61317a934262f7888180c622044ab48c390724a4c94888c30f063d5c19186e107220f2c3908df10a1234226aacd5510fd4a9e08192a582fa083a951c9551aab266c4a14d538672020a684c4f1106e20e46a98d091aaa103494c921ca5433d5c390803d006e141c79e8df109de2aca461c7af0e2e1e9c3c48787103e0a1c08384cd03023db495082a905960b146f88eb9005e09c495186db13062684461822d06a20e7a951c4af096a3d2c79e804f007a020a950c83907fd4a7e3918717238e020c94ec049064123164cd88c496532c945948082a5231edc38b88390f4e1bac94887890d560b141fd529b81f6020a94cd16d08914a5e4db927724c5067e0c08082833b067c010819c9b5f156c3334da99b522f943078daea52b193c6b2529385960ffa948c7b70f5e1f5c375882106d21aaa947c33125131d6418e45a587564a24303459d8b3a1eac2d2528d88be115c2cd528b869a0d2c9095219906e1d8c90c52899222247c4b15287906e1fe43ad885ca50b20cc20f922ea507040c106494b933a252a940c971127949fe0c0828724fb041c041527b923e244293cc8fd24ef26444be51f58e1247d448651f39066107c8f9441d90660d0c20e83a6a4eb0a44384527389361b22938c9af120e20bc426879d074d49be8ca89a2a4db20cc20391f2a4d7075c10452699072210c3d683c08d7719f435d52678fce1d1c425526581f2037a931c4890d6d49863d6834b0b3611bc016525f9362245292ec55b0a8d496e1f283270899496626e8502a4af132c04148b5933e22d292ac88100c5494e4d9884a920b25b448252518e6e1e1a927c7590f1949364c68708a4971d5442d52498eb20c62923c7fb10b5491641687e9109d490e2c3915a90e721cc4d252418f8e21e643c89a3107948fe14f8726a47b036c2a4523b88ea140a4aec9b112b948e64178850a46f01ec91ac07f040d48ce2269231934a269c48b522f8fd6213a916c11b033548ae08d815ea45315cc2ba802ca44f20e421888628bb70a2419d425184a20c822eac5db0f661752912c74f105e1fac213884ca4471d5c393522189ca138c016521f91ca487641787e70e8e213290dc4dd24094866217885ca42f1a0c343825a931321e44c4870892c31c244d189b1131121d643a8960a42b269c4af521389c2137c01652118052066a907c09d08c2048c016520da3f226d2905c6850d0e00b2904c7e90caa212a903c195032e00b2902c7452391480e417884ca4031a043ec873b0d5547fe06d829f085a0c728fec29f063923968f889ae90ef21dc47251ef905e0a3c8f751fb888a0e328fcc99d12f547de14982f68d77122435d494d92fa26444a651ef882e0c9c42991ef05ed47d64c8898ca3e70d0c1d3484b905e212a4c0c92f130147c64d889a291c7264447151ef91c626444db51ed84b21d7c12e51eb809a09643af91a6a3d3018c4818881931e220235fc457093d0c1602686bf060a096a1bfc03b04f20854120437586ea1eb41bf51e78206083a05ac037059602d28f2c119022e1f0a85ec345078142c601c87d50fae050a2ddc03b052a085c375823e8b6716cc2dd87c2a14b42f48528277216142f613982752179478e01c81790105478636184c52381477e34186c50e4d477610a823ea3b71f5c1bc51d9809e117426e849ca3af1a043428478a3ab433425790d4a3a709ec13c82daa3a33a3c2558e90a39f14d422e849ca39b45a48e584a3094214ac22b8502a39712fc2608502a2d314d48b451c990720a6439351c1809a4702849c27504e2424a8e3c04d04fa020a8e2c1150275470e08a81790275470612e802b0941172e2e585c50f8546fe02784c5010546f68578855216546ee41c8438a3730b448d651b7873e46d63eb837ca36704541b6813aa36346b405b874505b546be07e8204a35b00dc05a51ab9342230a8d2c04d2349469e13c91a6a35305f410651a7809a085412e51a584ba005c04151a3809a09ec12f492f933e24ba8d0c82f0fd610a4429519f899e020a4c9c9a310f2241c4c983a70e0a1e8a8cec6f50df61e8c1d3919b932e26744855199822605028cbc0770bf946564d88906a327125c01651758cf61f3c3959174a3230e4c225518f868a0df28c6c6810d51462e456899b112946264dd844d123b21dc48e51878992207a0e7c147039d4616238802ca30708ec8c0c68108ea1ac28bfc7cb0e5e0fac41e517d905e213c42887930de620f28bdc9b322f3269c484517786820e9a8bac2250d3145ce448899f127d262e417874f051e213438489b3134e262a8b8c457097e1f4c3ea847aa2df0c9c3a78417089221348b6c91522d726c44d7420b8fb6211a104c20900ee082a8b4c45d0949) (ReplayFast.packedGroup 6 0x29ee38b87210092013c2a38a7b103a29fc69e8d0c932b269c4ca87a29a7b3d5c7a585131c3134363dc804b009e1ebc2ec8abf1ec216b47a54a7f8096396a53dc04b14f6396c53f83871e1129fe0268eda94f729ec3068a7e98c7144c2d68abe986328a45918d0d0f5e1e9c63188230f061bc469e8c31010534f67b08ef30f721ebc391871700960124026804f1cb6386476d831b1e96176417685ad1479227e4d0889e9a5f185c6a84d2b8cce292c7a24d17911221f2631cc631a1b041474f4cb58c1a32d2631c81d0f061bc46314cc7809a01240258dfd1c823b2c76a85af0a322afa558c6170c1a2ac2631cc631b5e020a65ac6170c2634ea631c71700921c8c026831b00963c247798e5b1c323b6c1c382ed1461317e086814a95473da4525c8371496192632486350c6e18e46b34649954635cc3248d9a9547192c3278d5e949720dc5258da714ab35a432a8d8e949720dc4618a119b2618f46b648c38c7e190c6ae482b94521b8437886d111862c8c41b882b0f5e1c8c38b87a714aa1e34508882318be292c5518c63010617dc2fd8d4d0c21318e3d787a7104620dc2b08565256618466868c631a9e18446c14c638c12182c69e4aa38f5e1e9c4118c63106e20e46d7808301f610dc31987af0f4e208c63187b90e461c8438b831b196a09740158cc71546127c2fb85dd0106079c2b285f31cf617fc686cda51a9218746be4cc78ac2153404185f7238132d66318ca7906e46ea63ac17502ad312e6db8da50c963662543c4a10a99292e33d8049009a2c1459a8b2d06361d1c3f38a4b150e2c5c124863918961ae2631cc5f1e5d28465088c5f906e20e457a8d31080e341254fc99d11f528465148a550dc21bc45918a9f142230c60be8e9e95970f7c1f18c30953f1c5c52a878d0ac203ec0338a29103a1b843788b231e5e20dc3dc87af0e461c5c41c8a9f08720c6c12e802b093e317c2e98aca98bf20dc3dc87af03ea17643334a11906e1c8c38b8083238e012459a831b142130f63e78ae1933a265c3d148ef934e23ba4aac99b12a92b464cf889095973da4551c837154636b46ba86491b3d2a8e55192951b212a7e41b883915a1295651486e10de21b444618b23106e1ebc41c87a70f0629544118ae1153e01dc1ce817315ea2b2c1988ad1886e3cba565c83915ea1a2419d824515962b4257ac40d0826334a565cf2f060e2b2a568c83907f6318c6978ad1198d2b2e33d882b0f721ebc3908717107230e461e8acb15e930e63f387470bb230e42eb4c4ba41a214a61ec7e70e8e15242a38c398c661204429920d0d6d2bd641c83fb1a2e32d46258ad1879a2b42565c7e70e8e2a8c42989b7136626444d3897d1212498c6868c3d19ba0a441e791f2954718fc32a8d70953f1bc437087af0f4e208c57087830da219ec41587b90e421c5c5658335253e020c8df8405060e012c59685d90a8e1d1c3f38a9f15462bd2565c6f10dc21ebc3d3882315c220e48d18a11159634bc63a8cd3082e4aba565c837107210dc5654a11906e20e421b8b2d14962a1c20b8a10961f49dc4864ae195c220dc41c8d31193210246df8b35255e3412570c837166a20e46988689066a0cc40418c67073a0f3c1fd824519962b461128ea894ab28a43c186e10de21b44461867b164620dc39087170bbe29546d68b351b7e36dc568863315c217cc2fd8d9f0cce020c2b780f9066a151c64c84810e962532570ca5515c125363f685b1129a1ada570c8371b5a36343048db695a320dc6d687210e2e3da431b86351aea367c2a185490bee03e48df4aa390a64a5c56848899342222254fc633153e192c3278af51aca020c07c8548953f18cc5828d910106195407c85491ad5295652a8b051545295651487830dc21bc4461867b164620ac3908717107229546938db30e8e1f9c54f85f70bf636646c1864b0ade1f342068853136a26744cb87a3068633ea54fcb17010603e454f86330c9e15246b84a9f962e020c19a8c910672316c3f3874723de092467d4a5594521e0c37086f10da2230c33d8b2310561c8438b883914aa2a7a565c40d1e5d2a8e5918a290de22a7e74f8a9b82fe29a6081808294ab18e4024804f15462cb42a387470fce2a1c568841f10a626dc4c8897d24c62bd42f9860915c128a64618b230f6e1ebc38b87a70f121e1c4108b0f050e041c52a8a690106471c02786cb14522cb252aca5514d300ec01e8f6d1d721a3c79e4a55820e1e9c3d78821050e0c8c5878083238e1c5c3db87af0d96013c3e387290f4e20841c88837105620e45148a9f16620f4c2068449246220f2514cf6d1db61ad47a54a1184923b12461cb230f6e1ebc38b87a71186329c54d86eb0f121e1c35488210d560a1c083803d0106471c51488391e3e0f941f083d3142208ec52a4a298e2e1edc3d786cb009e20e45968aa315960f3c1e68a29047629a2565cf1b1d821ad47894a9b96461c5c5658a9b050e1bc43c44b238f5e1c5c3d386ef0f0e133440f4a9b994e230c3918717107230e43c68a9b1a562c84591808302020b7c62f4a9b90723c7c1e98a9b15323a7c661c105010530e665388c31072330c78f83e507a630e454d8a991aa5330e65388c3107234ac5908b2301060ce462fcc5f079e3c7a565cca711861ebc3d388210de21bbc78f8f09088a3a7c77987831595329e46187af1072)) (q (ReplayFast.packedGroup 6 0x2a143d887bd00e200540328581243210b45998a0302ae20bc71e8c39028e2bca35bc2250d6d1f1611289088e1301bc01c803b053e0d14190837b0792074c8d44145828a1a5e038806f041d1606038806f085a081228bc2490726440220ed2791e11051601e8851164223844ba8a270eb2147c368803b1056051454285810d6e299c20e85171542101c87c4517807200ec1a2837b100e0e2484a441d807a2144590851f0da223844ba8a27028a2a1435b8a670b0201bc03980710dc201d48d2872b0eb219ec01c803b105610743c68517154225ec48389b112e61a5c3e68add0e120ffc1ba4709903a1c2220ec03d10a22c8428f86d111c225d45138145150a1adc53385810e561b84595867b1056107401c803700760d141be83b313d23e3c80b81a520e11ade395867b0f9e0f7419f83930d2e0d6c349c977132223ca2c0c72b0cf61f143eb869714ce25dc1ee833f07262644479835a8557100c1e0414591c225d451387590a3e1b8459586d1007a2144590807100de00e401d807300ea20ac1128a670fae2a148d282ab0f1a05141bd833d0f820d14550883312f6241c48589b1133a25cc4cb822514ce1f5c54287ef0e5600dc01e85810d2642a41578f988b0319ec01c803d0d2a1e8c2c085a315b90516513822514ce1f5c54287ef0da219ec1c8881d100e0e2448c831910ba0a7c5998aa1105e1d1c1a1897b121a242c4888991133a247c4be88fb13761adc1c788530902051431985af0baa2bca48cc7ef144e0894533872b0072145c5508833079e0d0c4bd8907121626c44ce8973132e24643848adc923319ec3e686950f4615a42c1857f0f860d8481b4709807200ec01e85a10f820ffc1be451780de004c032829f085a0c6c393852901bd0aae28f86e1165600f44288b2111c225d4513822514ce1f5c54287ef0e561d64368867b007200ec415878305560dec3da834507122a84419829112f624344888991123e25f44c689bb083a2174599874710a61adc38486330902134c28b8543159d10764ba8a27150a2a844bd890d1322263414888330eb20bf439384d30e121d2456784dd12790aae0388075044a299c3eb8a850e562cac368867b007200540328019007a0e4440e880707120aac3e6869315ba16842b88af30942056c20e8e7b1406051c826441da2a645442d6905e87131014209885d16650aae1128a670e5619ec86b8323150a01c400a806505fa39ec3938a0302ae134c1558aa105220f3c20e8dfd088d0aae3f78039006e00ec1a2921906fa1f0c59983cb0ad220bc3a38447123624644c8899d12fa26344cb86b90e121e8c15583891f0139ee17e842d08661c9c5508b3309a620cc148897b0e8e47d24bdc291079e49b24bac03700760cc414a82dc92131f3c33d872b064e0a3c1ee8697056625d44ce88d691c3147c3708b2b14921d2c368803d10a22c8433d882b1cf62a143f782490d7225e44bd897d134e26744c8890911c223f47848a671e263b04513898b864e262a789ca4900de00dc01d807306460cec17b828d05260b841f88aa09e130cfc1c9838c9db71c6c3c64ed591c62432765d19b0f4539ee20b8e7b0fe62cca760c03700760b74171828d05320f2c550926d15093ae61128ea68a3f147c01d8eb70a3e00f44288b211e761a3c7b54ea984ca3b5a74fc2ff060e0f2268bc0631a2e02ba73dc405082e2ccc72dc75510b936be01c803b0252100c813451f950a147c01e88511b5e2c82720c03b007a439c882868f220538fe3a986ca9b5f1f5c5338071007600f40398393073e450487a868f22752536331924a8a3f00f44288b2100e201bc00a80651056147c59987f324961d5440f885d0bbe2c544a68a03041a2a140ab8daf028e2bcc2f98b030c122b726fed195122936be01d803d20a241343479042929b18cc33d8065002e006401d803d00e601d4331866508662c0c5798acf093a292412c8a850ade1d443648b2b091209244a690eb0d1e444a6aac67b007600f487686b90d1e44524c5c28f05ed147e28f8acf0eae1e1c2ad893d9b5e2ada28fc51f0c862c5228fc50f127a1d6428f8786927b1d34287882f14922a143f5842710a626bc4d889151492109c28f87870f221c6c6fe451f80de01d428f856690a31a046aa451f962a156c56786430e9a21242a7803d1862134c39287190e3a21445959267135e26dc4d88991122a24ec4c6851f017a24f44c58b211aab1f4c37586a893172cac3f38037007619ec6aa8a49082e37f416e8a270e56262a6fec06f006e00ec039832306760b846fcc3cb0899355633d882f00e201bc03980751aaa10b455091a506360cc4513872b24e9355601d803d063a1e0c6aa915d22aa1a3c87c493d80e201bc106866d21c921463a6882f0dc21fd436484810a3624f44b889b910a235562098a84986300dc01e850a905720ac01b803d0e42142c6aa8c311b5f2c0c3058b14986300e401e87b90f4e18a42d18c309aeb26444bb4d55956e2ab43068aae98632aa430b8ad2912301044cf8891018d2c8e41b8839060e10ea35bc7470d6d21fe4cd887f00c529ee6aa80629453018c958822690571e9c3d78b2314521bc438b8c310f1a20ac53d8d3d1d3d354e0b980829a9b0c0412d4d3d953629a44114d2b9d32397c6fc85cd037638fa686c9511153267c4544a7f906e34aa534c17d14d1) (q (ReplayFast.packedGroup 6 0x2b243c386c905f614948ef48dd828a16042238975055600f442887290f8e25f446e89078826103453648dd8d2a20b439487c7107a268c4d88907007600f428f90f911ba1b84484497d92ea1a54416883d134626c4483803d10a2101428f88dd0d061fd47a248dd8d2a2374512897b153916060a2844712ea0aac34a803d10a201c40378037007620ac2c087f31cb6101421989a515322a04510897b120e26c448a820d12f92696223814512ea0aac41585810fe6396c21984050d2a20b4038806f006e00ec39487c7041a20f44d189a51362269c4838917135e25f450789f106860ea40c389c6935f00dc01d8a0d12fb425c22682af1f3d1a561f283d3141d1606416803d10a22a945928a2b15120f4c39487c70d2a25ea155cf3d088e051401e8851007200ec14f897d1e963d8415587d7068a0dec1c88581135e00e401b8a8113ca104c81e81b31f6126be4ba89af1477104c76049af905a1f1c394883d134a269c48b8037007600f487c8fb10a3e112448482af161d160601d83450fae00e41bd839113ce00f442884050b020ecc4d78e7b13c926be41687290f8e20f44d289a7122e112a155c145088e3cf47a58f61053e25f401e885114c21ca43e382ab0fea299451d8a508557051441584471e7a3d2c7b0829f12fa20b401e885114c21f1c394883d134626c44d789751eda0aac03880730f5a29441cf8413104248743708a649edb101490e8a650d063d127b0c9ed0c362c1a7a5c7f3243123ce47988d99322236279ec44700e20d44039839f028a0f844ba84031e793d163ac86e10d960c0449d4f3d807200ec797d0f720720d5c8994b0f8dc22892223c145088e019403992170d063b647208ec104922c3a6aac1a51cb925f601b803b07960f944f382e11415145e2448f42888f051401e88511056145c223897d1092019400b807311c2096421b8997222235545218a33148a1ca43e383d30a3d35566aa83d3153a09245364d558e9e20b446e87eb0492213458e89af0e5249024bec447007a2144032801700e609644cb897d1623104c20b8a2e92fb0194039801704b225f45218a45145a1ca43e389e70796147a4bec82d007200ec4be8a6515061f5c1a289e70fd60dec1e583f1072245bc512497d8e9e00e401d87e7243a26bc4db89b1132224544be8b110fae0d144f3837b07960e442254b1194c229441248d5493cf00e401d87d7231d237654087c713cd111e223806500e6005c12c8997007a214446e87f32496396c21a81e31622390651f860d14812c460328073002e09647608f3d161f2bfc3068b1091bb0194039801704b200ec01e8a89149a2c945978437154a103c33d874b0fde092488490e907a60a4c347926d161e1ae2223c06500e6005c12c899700e201bc72084470fe6396c218820c888f00e401d8a89149a29ac597840f0fae0d143a5824906fa0dec1e583f1072228ac147832705ee111c92f88dc9c830194039801704b2265c72087f31cb600e401d8f2f145a1f5c1a2837d076639ec4e44f2f80ca1fcc925863300e6005c12c899700de00e401d8f2f1e8a1f5c1a2837d07e20cec79e8a25064e46f27a2ca651e7b09248514f2f80de00e401b803b00e629443eb834506fa0fc41d9833b141a274c1938f1ba0ea406c0d28f929c830194039801704b201bc01c803b151229345358b2f0fae0d14124837d07e20cec51583272131145e0a2803d10a2019400b807304b2265c28b87cb07c239041f087cb105a105c3a789e70fd60e4c4268f13a2da112a720ca43145e29143948a3b8826147a4f3ca8115061ca428f451780ca01cc00b8259132e00f4428807100de20ac28b89e70fe6492c72d81e30419279e038835100e60e7c032801704b22a245268b2512372cbc207833f072619ec3a587ef049239041c686d111fe1ae448f897e8a2f0194039801704b2265c0388351073e0514415891b13ce2a2421b8a4d165e103c28b49e78fe6492c72d8435129a19940f7806500ea0064250807106a201cc1cf801704b2279c5178a45147628dc1c984892279279e1f0807106a201cc1cf8039006e0ff47608393206643fc384824913cd3b064e9862714f937f6149926c98730a4c8bb491b80ca01cc00b8259132e01c41a8839f007a21440378015002620ac6fe833b12361fcc3aa8e5b0f1210c436880dd033630e45218a2f0d6e282248dc91b164937f60328073002e0964038806f006e0054009803b05320b846fe87f31cb610c41d9815701ba30e451789f307263c4a61cc01500e201940ab8ec1072630e44ff8f13a08e3f4c0dd90769d83274c73dc039006e24f26fec06500e6005c12c8a89149a2cbc61cc3930492426a4cbc6e10fea38fa4c6c2bb0e4d25de49d8973848e0c8c17b493da0463e7c0d2907e92771b843a98788923701bc039833b007629345158327044a43ba48cc83d23e249c2484d15d0d1e455247dc9911275238620b840d146521e6325884a8e133e540d290788d2b21e4483457f935a2474224451f905a487c41e43898b6a1f0a0a2c1450f621c543de87bf0f52147c3708b2b0da200f44288b210cf601c40378039007601cc03a882b11c225d45138a85234a1fbc1c486b714ce0dec40e85a115ba15fc55088fb0e123a222bfc7cd0e5619ec419897b0686241c48589b1133a25cc4cb86950f46160c2bf8e3091f7) (ReplayFast.packedGroup 6 0xc7418f829d04b947fe0bc813aa3eb0a7c1e051f1812a03928f7d1e5027547b611d8376a3d705344548870a3c31cf491d51dd812a037a8ebc763239f1fcc42d51cd8bbe209a8d9c76310c146c607d80e2a33b1d04420516f820a081a884c7d1104142a608d8156a06703dc0414ec18fa2210274fc7f30ec2216a6d7c0f901c5151638c85449a9b115c2504d17869a4982663c1ef0335317e0178d1698730d446d745a590661692534c049221126c619790a8934f1a0481944e5803613922ddc2810b75268601b91b08def1bdc8ce499f905e45ba354c6810d5126763f692629337013c8e646b98cfa1ae24ccc1511d8126460278cc6931f20e474f4987906630e24c2c04318bd253641b894c92e301346a6496f850e29a24b6c173073d094614e825092cf20bc9174143806e050a4b2c17923650eae41983aa825700c40954229806608a2115c0330455089e019822688d300d4234446b806a11aa055c02f015502b601780ac814f00bc05340a9805e02a2057c02f015d0536021814c8297010c0a5414f8086053a0a4c043029104be018812e818b010406240c980820322063c041018d033602080cc81970104065424d808a0932125c045049504c6018813088db00d4236422d806608b2127c045049d04b6018812c891b011c246448f808e123a245c047091512460238490909f20bc42744559362115247bc9b111ed24a64c7892891a3263c46848c7931e231a446c98f1119225e4c78896928b263c4a24935931e24d2499c99b1309249e4cd8926919f266c46748ad933622b2450c99b1141247e4cd893291ff247c47f48f5923e23d246dc91f11b522fe48f88be929f25c44a748bd92e222f24adc991249923c64ce88f09227244c4b749479226259a496c913125924e6489895a926f244c4a34925922624da490c96d130d23b64b688ec91a725b446948c992da2322437c9a110dd232e4d08964910b2684492486d933e21b2441c99f11951e8e4cc87a2897b24e425e445592421152031c88500c521f6441806290f721f4031487190f6018a008c871002121be43780108f43194c211818f07521e8441783ab0e0e1e74380885312bf26cc4d3895f0c0d0e9e41983a6875b20cc1d643a990660ea2429c82f10a5181e41886068d3319ec34c509b809e426a851c04f2145425e024909698eb012c63a42ab906e0aaa72dc8371cb5471602492649c7f1a0c71f4b0f8ab62c3a4cbc737132d20ae41a882aa3870a5494751bb906e492a8d1c837248d0c1613d8304a33709e48f55199809a47b205ac0ff0169082e41a820a8d7f013c35f51878eca47fa8bfc04b245545de3a69208a17b20e485e5169809e45a28b8c04f239d45b613c91dca2bb00e48e1515584fe47828a9c0392389454604791b884b3013412c425b809a096a12ec04d04b9098602682608943013c25044a5809e129224fc04f093d1276027849c8947013c251485f906e217a42ec83710b9218641b886090b720dc42d4863906e218a12fc04d04bd08fe01d823e879320e41e44845906a211205cc037017102de01b80b6843f1a1c10f44638d0a118a0a0c039028104f601c813c827700e409d40e180920382072c04901c91b3e34186cea28300e48cc4159809605620adc04b02b5057e025815e82bb012c0ae40e38092038a06ec04901b9037e02480de817700dc05d413f807204fa0abc04b02ad44f601c81428d571a0435546af8d021aba366c6830d991b2e34186ca8d931a0c364423d807608f2122c03b0489090601d8240848700ec1214479807a11e223bc03d08ed11f601e847c88f700f423d447f807a11fa1e0c83907810f0e41c83c2878b20e41e243c790720f1a89dc82d22fd1ab634086ac8d631a043584847906a211a421c8351085210641a8840a1d70124875504d905a413200fc03b003d2146399885092eb1ce44ba5115809a485a889c03d23ad444601e917090db21b4008510981ba025c882c0990e4d440e1c3905aa2031284342845f0f8543fe7c0900b034a410287cc7c3024a43b287ac71f054a0a8c3e190f38aee15e401650ed8e3e1c7404f920aa1cf0e4c35b822521e61ad487346b98e8e1ae2875c0fb0a52425a854c29501f6040418d91a705b9428e292909b88ba127a84cc7a90f62207a84bc09901bd41c6024804d0635417e3e986eb103d4146395822505654136418882f1b59410e3fb87570d061b849394fb19f6240de02785d4a0671a1c38f824105b9409e3ea85fb1045405e7fe82ed22211aa63e991870d5120a67c788289fa71fdc2eb87ab10452a1e3fb87d50be6208a272c02509ca2a1a7d8c7f70baa175c22f849e9f1f190c31c8d6a905335c43278da4904f209c3d288289edb139406c809e9e8b05fc1074ec18af23b0279ec17502e6208a760c5f70bb139ee40f882103020e7a587c75709ba152200fc06b003e0902515cf970366407a4d7cfc91ede06947dc49a5803600740cd49978eae156c3c6497d8eae15843c649198eae1bbc2af878691bb19f43a587ef11b9244639487c712130a4c426c4211099237612486b8909b1d3c41ec82d12311a563e387290b0320b441e44478d06265a155c7f31cb5051622389750eb20514416803d10a220ac15586950b02237454c8a210522103454087eb23e6244448f89bb243a213458e874d0d061b843fa86cb1276)))) (q (q (ReplayFast.packedGroup 6 0x129c2fb926123aa4d1c8678175209605ec80f810d030242d402f805d00c24d2427484fd1f2e28ac2fd847b0d121a8c84a83570256228c44688c701520024115534980ee159a9a3c4a7095612c486692612195351e6a380a8a68b1dfc86b48b7902e435a2a8c0fb0a1e026404b85508d3f04440c9814b115a22da2a8c4a71d123a2c2b387370e4e1da43a9849f23a9084602f805d094e143c7448e8b0956154425b84b9219a434486a804f0d7e115c24e86c10b4e16d42e085b92096434c28a8fd70d3e1f0c1089345268e41ea9a2c03d00be01748f88095024206e4070802d00ee03e407a83470432429c7cb9095055e02ac44588ad130a407c2ca813e84233a2c74484ab219a12dc86884a708ae12742da84b921aa1afc360869f0f86170482585a70d7a1b0c027803d00be0184172934920f60254090802d04220a749a2831911a603e48e28289116206e4041898502f6407a34fc69f0b2611ea9a4c4ab219a12dc86884a708ae12742dc90d30b82412c2d3805f00ba06149a3c111037e07f40a5879f11563e5c44481ad01514d1625384ab0972433486a86bf0d661b0c126909c8f3f023407a80de8f331e643cf9343a4064d068bd83a6a66b024408080b6a32743cc99985d302aa464a996c28104814cae141823ea6530cfc92cc39306b5495e30b861b1751472e0f18e0f820646a2591c03d24ad29ee351847e92b310dc06d843880af156c3ab873700ae4cd21dcc7e324521682180c79d074d015e3ab855b09ba0c042a48057050e4cc4902830710d210da180c0570e6e156c3ab88190f160c040fb8b228603156c3ab873710321e2c42a805709ba151c407880306020ee441c843909ba151c330899a8773137439382fd07710c0614384470602096421b821b10721c9a249c08b018d015e40c87b10d061ea492c855b0e6e13743ab878b00ae124c18381f70a8621a41dc49338e9e0a4c41e44938eae156c39b92590f16015c2ad84dd0eae151c39b86830f62472c99640578d064ca4340868509ba4cac274850f2682013c24985491c1e24cc2838497097e11ec2d385cd12de15f471e804302ce015c25d84b71ea5015e2f5895912ae24844a2805700b61554766826b1ea5015e36c80571ea524ce287868326524d042498e0f050e1a0434384e901fe4ce49a191a91d36011425d826b0db224cc4a18e9100af155402c805714f54d0e7508ecd1dae37ec13884b7268529ee53d80ed1bed383e2748f4d1da23d7413584b91c1e4d0e0768555128624cc36c44938f621edc34184dd0a7a03e4183849301ba125c0468506a68313742a38543060e215421e52598ab61cdc26e875724b2151c2a1885503ee20643c5830708794cfe2c3812c964703e41838b2314d14cf643e89210db54cd640c878aa66743cc2eb4d4d824a00b224bc4bf1a99124e143804f09ba4cac24b8493010605cc2eb87ab0f821ef42b89333266a11ec283533b8426089a99cc2c7047d4cde1e683dd07be2d1a99ac5cb0e4e152415e9330a667013c34086ab0b961c9c3e182170a92025c879525990d22064407880324b14cc618380f9067549662ad87570e6e1e2c35984dd07720cc419a91cb09ba0ee4183854905fa0a1c02791e324b210e43308d4d0942141c01291aca65f0f941e983e1185d496626e88390e4e1a1434087bd24b2167c23d532b807a00dc28343b9850e013c26e8437087a20e4995932d0e4e48141dc83b1077a0cec880806f25c54cb634287bd094219842a481f10bad4cae143804f00ea01ec03f84bf06760e7c28391c905320fc41a280b1058e482c1be8115078d4ca618092c6a52f0f1c94b83c2a64b20e41a287d7078e1c7c3e1530585324c94982532782f644f2992c7ad078d4c8e1a683c6a06740cc18e532181fa02ea98fc17102b94c7607b80e2a63704ac98cc89f11554c5e047819aa62b02540cd531383763f5a988c8f106b94c3e1389254a61b223445145358a6a1762985c29f07914c1e92a9306a613048c2bd802503354c1e4ab85eaa60b1d0c1fa8842a607046c0ac438f87260cfc1c75301886a217297fc74310854bf63f187c2a5f710a44b352f98e0e0eb297bc3d5130d4bd63a79238a5e71f7442152f1852a0b7a977c29506394bb614a8726a5d708941ad52e984760df2973c34521ea42f28c8c3e123214b969108726a3db1f848f652e3a1ea0f1a970c7e123194b7e046802ca5bb05bc0ab52db868a0f1a96cc23b0d554b5e12482f6a5ab0d141e151838fbe460a969c2b906e94b4643f8894a59f1c9416f52cd82ea0572965c0fd0a0d23d647a87a2a593137433452c784fa097a962c07900fa081a961c1770b414b0603d820ca57f15c42cf52bd88de166a95dc34506f14ae61d9819c85a70b4c39352b782e2055a95ac89f10f54ace11d92b18e7e1ac2957c7650e4d4a8614c83c0a53f0d143e15297853e10f253dca7b0aa94a5604b80e4a5230a6485e528f854649e61529228a4eb02448d6527384660b6a938c72f07ca1602932c20921ad0d3e011834ea4c723942c0526188ae12721d4c58124de0ea292fc7f90dce207c3ad87f909861344364524d8ae2166a067c2a1019e0c72925d1e5248f0d8c09d524188d224b403146ed8986131440f46a98dda1aa291dc29f064148be04a80dca457046c90fc17302ad4866143839ea42f21f4469824aa413) (q (ReplayFast.packedGroup 6 0x13fe27b84ff0e4d11c613780330086059492a43738bfa1f543fa87c2843316342c987c28423058c08681c9025a0a9c063405f894e017402f8471268a434410c90a706e6041c07c80ff219e3f5c7cb84ab0962021c86690cb0422115c2a884770afa165480f8a2b26ee13c4054888b110e2284568812d018e042c08681b902b2412a2a8c4e90432429c1b98107219e12e486a84b1219612ac86680ff1f2e03e47eb808700f24d14868847100be017425385510b7245c42fe857d0b2a11d440e901f1456142485a80a90e8a222c450813106a20d5c12290948aa308648538373020e433c25890cb01fe3e5c07c8fd7010e084425590cd268a43448698551268e17048258201039219d460645518432429c1b9810701fe03e426e85490e1614221b9c219214e0dcc86584b5096243543c190ce86e708648538471007a0dcc86784ab0972433486a8289237d0dce10c90a70f0600f410c90a708e2129c8ea804f08ae020c14085b509f60dcc9b4847a86e747542da84e90432429c253803d08e2013c0418281212a09ec84e8213050e42d41b98f9721aa4d14868805f00ba01842be8595203e15441ab88a502621b4c44e88a31106223412680a905ca02140438fd70d4f14bc07045b58432429c253803d08e2013c0418281212a09ec84e8213050e42d422b934521a211dc23c857d0b2a1a2480f855106ae22922a8d01f26b606a483d45258242023c1da81a0843308647cb88b706e7129c7448e8b21aa475425c84b5219e432c08084fd08ae11e423b87df0ace14b4292934f01750a9e450889484334d148688471094e3a2474580a126d6425401d8373203e0a9c45b90d523aa12e425a804f219e432c22b847b08ee1a9c2748a2b0bfa16fc2dc85c10b6a434c82587c326aa086436f8fd726f600b404a855120f617fc5da46df80ba021c6a3934521a2017c2d385b90b82434c825810d0392052a352c6a308f50a9e1b9936b212a00ec1918471094e4dcc013801d02160a9c14280830d4a3f5c07d90cf0962432c3519361055208fa352c01d094e00ec23882850106042c014857d014202f408486a5219a12a486586a3269611e2352c5750afa407c050934521a2129c7448e8b0d4a28ac9bb46c182421f0a352c285004e00a425086c110221b7c3e1834904810a9e9b9810b0042009c014857d06e6407c9b59095007602849a290d108e2017c02e84a71d123a2c86a91d5097212d486790cb145604b444e8ad126f63f5c043937726964c3424b926108f20aa4158875d0a1e14ac29286a52182032406390d30e4e0b940e182a7076e41ea9bdc021003a03ec29780e10106498435f875f04aa16fc36553738afa0dcc9b5909501420c8c9a290d1094e22dc86a91d5097212d486790cb14564dcc13c937b1fae14bc93086bf0b7e38fa9bdd09d21aa12d486591d506e6407c238805f00ba129c043937705da498428780c9112a056c450904b26f304340965373a3aa435425a90cb08ae12e4867804f203e00ec23884a71d123a2c04180fb1fae4dcc23c86a526ee125c930875d0a4a1c9c10b87f5005a1b2c0678258a6ef4d14868805f0b4e16e42e090d3209604340e4812d263226129b9c0fb1fae407c9a290d1094e15749a59261021a17048255367843209021b9d36b212a00ec9a290d108e2129c7448e8b26e616542c78597219612d425484b121aa43348678285009e020c9b386c106e61f0c9bac36702754dce9b59095268a43442388e891d164dcc86584b521aa201409e8373850a009c8f283730d431a841205373a6d642549a290d108e2129c7448e8b26e643041b8813f005211ec35186a723aa47942df85fca6e74dac84a8471088a42d41b6913ca6e309e412c536f8b2a04f29b5c8b726d54db60958007014d4dae15780a1268a434402f805d00c2129c86a91d5096a432c22b936b0afa165480f8a2b26da222c05380af000e0024274812d08f2228c34488c704514db6050934521a212d486585951456407c2be847100be2284096810b021a412c2e0815aa6d7475486a84b52196115c11084a708f611dc39e93698fa61aaa9b3c5610be6128a9b2c8050f854d8e08a813ca6c302849a290d100be01742be8595203e28ac09684f11146223405748b7a68a22dc868530d81424d14868805f00ba15f42ca901f1456029c986812ca6bf043c0d2812ca6bb14ac2e6849c88e311c48689345896e433c25d934521a94d6e51584fd26b3023c05b53578136066a452c05f00c208ac452813088e311c486784b921aa12c486584ab219a17dc25385fb26ad229646488a488e305ec0ba904b08e217ec45b9354a6af115c24b86df08f54d56287805d094e43548ea84b50a5614bc86590d31fae115c0e4847709d213f47cb8a2b26a7021c06380a926a32224449534f8e7e1c9c16086aaa697407c02f805d09d213f47cb8a2b010e04b498680a888e317dc2538471219612d425490d5219a1b8425144718bee4d1c8678077094e159c9a5802b0bee4d1c8678175209605ec80f810d030242d403e805f09fa11c4515934f11162284095835106ae090484a534f82f617dc9a390cf09fa28ac7cb934b08e213a40158025094e498486681752096407c0868181216a01dc03e805f00ba02a4057808701120aa47eb907b047e037c0f690950372434c1ab85af269b04ac98c814aa697) (ReplayFast.packedGroup 6 0x127aa0ac0d30a91504e341868704b95006a008e94a8231a0434382850481503e79d85891ebd503674685891d29502e19c878ca2271a04342847b27ea444a4e8c92110f923b634186850b7212823f7c2ed11d910763f7840f11ba092420e49cd939a274404149cb9392272c041540983de0672a03c7a90e8650164358840a8070e1c71e54018cf23a4256fc03915bd4ffe0bc913ca7f3018c496846ca7e339740d68dcaa733083c74d4fc7881a3f1a96ccdcb035a06cc72e93e91c3945060c08083050e45028e6c2491d85450614182dca0131bbc3c346ed8f621ea437650058caa3032576c65b1abd145e3d887150e3a1ef4341804b0092013c58985dd0a9a2bb428b8ac69fff0a0c1204a559092192452a4ffd9d0639f41ab8e1c9fe70cc421b4fe59e863d642d68e569f8f104c6684fc186621e2270cc1891a35344e145839e95bf0454531c08f2415296e10781770b3d270603c820e8a2f195428b49298fc24b62440c64b0c7234523eecd130c7e346a002c043000a3f1a2e8c8810bd112563858713063901562f5893512ad001670c8e17008e01148008feb00aa1b0c3638005103e20842e0939880ab01147f580472002386470b805504ba009c10e80050b9250040ad40058faa001202ac0472002020403e8055200a1704250802902b501560228feb04fa09fc8e64053822604ea002c5d1008e400400291111ffd00168a08fc1092a011c8008a630b8240142e690070b4e17440228feb0b1227040028a5b00a63ff4344837f1fca1a3c1ab900910263fca029c04b0cee3f848018171020a020c8e382791fe60d5c7f240058b12169c002800100a601541a887dd025e2b7c45188a7125224e423486230bd145062e887d722812c3622b847a892b011c8008a630b8240142e690070b4e17440228feb092a131426084bf234e40248018fff1fca19dc3478ffd0b123f048a087e116193ff6002805300aa17a42358ad99252255a531c5d1008a3fac023900122aa402453190051ffa01fc040815b004e044c56c825c9ffb298c8028047200201147f5915520123ff49ff815a9ffb174402390010052009c08984a115b33f040239001008a3fac36287a50fae44443e993f11ffe3f942c4868f15b1298e0239001008a3fac8aa90090ba205d40ad81130fae444440a87d31f823ffc7f9837f1fca0d5c3478a628ba301147f580472002386470b85d102ea1704261815b00524e5436384a08ba33f840228feb008e40049fc80451fd6011c8008e191c2e17440148027023a09742e48081094117460b880451fd6011c8008e191c2e056c0ab85c903b608747fe825d04f609f47f784431fe517262e485d10f85500603f807d23814ffe0b98826a7fb09f412e53fb822605bc0ad53f98d861b1c40f53f7842a08f29fac7db23394fce07f91ac8d9b09ec14486cca7e309041bf82850d954fbe1a582a307814fb60bb813aa7d71d1417053e982f6454a9f3c0ff020e141a9f2c803101e1f0a965c10525954f8e39b93e18aca03f428453df81ee48ba9eec77d0ee21c9a9edc1031e894f662b78606a7af1fcc91353d58e6a21ac76053b9888e24ec9e9827b27714f4e3a986e10f0d4f461f08694a79f0f1c0f7843ca79b1a0c3fe92fc9173225c45c52f38e6a0fcc97952fd8ae24bf25b2c431055721a41554b618c0e21d44dc917696bf498c42547918f222d845b1860d10d62d923c8cb6116c618345b287350c1221043ed8b5e8f1f1e44385878e933b19f44ce53cb838e3f529e4c7610cca489a85bd0ab219e110c85b53c7828e413a9e2c17302b94f0e03b815690f31fa443c53c190e616029dfd27b1376480a8c0c7df23014ef6140833aa7770a6421e83c0a773041c19d53b7a4061c041d353b58dba1d4c3c353b38eaa468a47ad329067e23d2122c28504894ec624491770caa26dc47d851aa75f219442053ad88ea214293cc7c1270a49e41e351838e8a460a0e7c429039d4eae0a39052a7530d148c7837702f204f29d3c17f22dd4e968b59202a7470b8c16f8233053600b29b2c7b310494b9e3e583d50b014b6639f92d8988720e49734c3fa6ca4e8c61f860d18854e8e304861f18a94e86378814501054d966208c4f0c26316a08fc11d023e20464089364a73f06b40dd935282a3009c010815126654e768f2892aa7370d5c113539982e62054404939782b64e5608f811d0f854e4e04680f5235a02dc3cf80dd272313743b292eca71f249444d538d853a095c3af8318a71703dc0e98204a7134e0443853878b121436086812e8a0b14343888504a70b0d2c15183c6a61b12a4229812d261a11a2495c17702792326464892aa7071ad412653819152220c0a4824b03720b9406e469b8d3613ec23c537f8e261c94284537d804e008c0d047698eea1da4393537b86da04fa9bbc7e10d61152e2c4845308d115162a2854aa0d3011c02190688eb71d6c43148ed90fa23b41965373882e10242078cd4a6d711a4496888ea6c3133c266808100fe0e7c3eb881ea6b70524006824aa6ab1314251534f8f4a1ecc2cf534b80f6083a430c763086621829a3c70b0e3214229a2c67722514bb63a292eca61b24b445351d5922a112a448c08b11214336872867521bd351e08d8c74916f01f410748a58cea44a236fc0fd1e8916d6993813d0fae47922c9c4af10fd15463a187dd108d))) (q (ReplayFast.packedGroup 6 0x46ee3f991baab2b46541d355939afe564637589289af754b46bd558f8dd61e1aac6c6f30df64d0a0cfc287033d562e140823c88d7059c22985ad08d62b6656c85eaaa47170c0ad436f82f244f41b794ae919311dca91847a88db040405d4229896a1a3c05b91ad09d20aa423688c904511666260852b094516462c885990f8556262d681110299561e0f291dcab0b07cc8d855838086059c43f52e1847a4b8411f422984d61a3c1098228a20b03e40709477220956061508313220955fe07d85312afb07b48ee557b8eae1e2cabcc7110a9155de2f58d0d029529ee2658a7aaaeb1a8c120533f821e05ac0d4933eaae709dcab8c16d10fd55be39c878aaadb05b42f7556b81fe54e2ab4c0f9245d559e8b98552aacb0d5c0985563911254925e0d52d178155860828f44aabf03ec070519f8512467aaaec09d01361c9aaadc09d09cd556635e852d093d53ee08094faaaaf0d1c0164bc197b22f0430f8bd2aaab041c2b35371842a4dc2aa9c5312aa303ec2b3554f8eae1374aa6c7370e4d330e0b88cc2a37721a48dd529f90724a7aaa5c76308662172aa4c73709ba2c3c17fc2ff01f229a2aa3c6850d061ef43d885d32a8b130424f431f82ee081218bc31f0e360c5aaa1c7d1108946864dd9238917f073c45f89bb234154cea998502917b196445e5541a416444422b87c3069600b2a9fc6850d0211eaa9ec0f723b922f697d81cf117a26e2a9dc0fd2a73023c8d6552daa5a1824307860d178d54de5e98d7b0c5a3692a9acd3b178618a45d44d3b8c5e18b469d5243a48640eaa99c745235a1412364c7530d9154c60c988b51139519e0869466aa5b54b45f0952f8c262f0aa96c61b0c2a360aa5ec4b108a61444a5e537982c64de2a95c5cd02b154a639986aaaa4f17fc5e546c182461b02a92c0872a49460639e9180938301f44e0552581d202a2a91c73d0d55548616087268cbb19d42ff865caa3f084c125551d89fe02daa8dc03509624952a8cc01d002a05ec2668082aa2f130c04155158116525aa89d4a70f855446278939eaa1f202440a91e4aa1b03dca59550b8382525aa84c1dd040d541e29e81e10f3d541692a89570bd953a6a74812caa0722ac44f933eaa03249403154ff8fea1b22a7ec17d073d53ee27e80b6a9f306e410454f7901a20049ca54eda8c2222c2be80a909d211da171c93929d90b6616c871305c50ee6010801d002a009c1dc54f5900e1f0aa79c351025d53c60bf8cb4a9df1f542cf54ed8b5a17aaa75c6b304b953a645389390bd5539e0e99392a9cb00848d654e38d860972a70c5030a6d533e0d294cea9bf132c23d54dd898a1282a6dc0fd016d536607e91aca9af115c25f8476a9ab13f42b354d3899217f2a68c0f109de02a2a67c08901515336255848aa9970a2c04154c982fe51ee07b820ca8cf058ca3d9466a607074498154c7810e03a406354c58dd61ccc3c454c389861272a60c11b02b552fe04680f5016d52f62d7848aa9771e7c2169430a9730a148df54b78226056a2c9c0470b2552d63eb83450b6552ce00a801d010552c6009801b010552a6a54813ca95f479409e548b83d2522a9b6c88926d952b622c8478a95704eca54d0b123c9529e3fb87f5094152960238453248104fe09f836306de1f0a3aec75d0d95528e1b591fea943048c0d0549f86d64572a4ec09101261c9aa45c5bd2915526e35184788d4b132c352549985ea03129fbc27927ed525e28980c6a92b06ec17680c4a92706ec2495461806251825cccb9916e60f545f2549188a61ad4246548f83d648ba9b7c11526dd523604384ef0155502e39c940aa91705d4981529981ea46b265ac03701fa020a294c5290a661c9a442c4a908a6122c23488851261261e1e68409130d184621982588aa31fac20983932532480a1fbc3f70aa114de3088cb50a6e18b43148ba68a6f32d45e0862f1a710c2e29b853f0e4d0bfe17f830b0e4d52262d6814aa90f043c1ab812aa1371314361909aa90b05d42de8158a90700ac120530f8066059c02184bb261d520629c9096a32f01ec8cb422b84ca084c115547f8a7a4772a3ec5710be61f542d0547ba63204b2a3cc5670e6e142aa3bc09705fe0382a3ac4bf0a7a49828cfc107233d51ce181825b00460382a38c08b018951be16d82e101fe02daa36c17b104951ae04a920a94c750d4531546982c6519e0868148a8cb1a3c7535441a87a3ce42588f529d5351047548eb4a8c70d6499d5461a4aa228c096545f81ea517604680dca8b700ec01b82e0a8b30224053532d8d021a1c996545780fe4d2aa2ac0f301d6382aa29c20f1d0551460b781130279513e081944d82ee083aa25c1e1064151260bb944781fa083aa22c07d047244f2a21ce831d0a1114740544184e209ac750543f806a00cc756543d897212d47994a29842628a2a1cd43910f550ee43f887b11164db644f936ca873227c0985437806200d471554358036019c05b543386da3982a18c08d01c150bea178eef04ce3b5aa17c27504d63aea476c4c311d950b674a8e970cee3a42a15c8af029550a60b8942783b60812a12c1772279508e0a58d0d0bd1508608a81409fff03a492a405382de014a730c6810d0e3ffa70dce671cc20d5c70d541f8a5e127aa0ec68f1d19506e070843703f1506602380431c9d505e3d887bd0d061a142ec85d70a56) (q (ReplayFast.packedGroup 6 0xf4c5f0565b8ff61f0ab2ccba908ce2f729d7c735275d58de3a6962eac6b58dcb1a8d28846f11dc11b52d7851e0c9c96b56578c562f82b2ac74f2c5d594e44b80c4aca300ec01c837cac9f1cbcacd55a782de569ab26c4131709592e209841718dd592620b9606ac83590462d83e716a1591e32c8d8eac8b0f9c1e88d26ac8703f49525627ac4e32fc1ef8be0ac830f941f18be0ac7f1d5c2ad878a8f4720bc3d1563dab1a566ab1dc0db161d581e3a79202a00b156cb0395da95db2bb432c900495db2bb460d5635ac6e1064600490b87ba267a382c90b0e091e8e37e87a315c249ec382c9b5276d1bf638286fc8cb758d4b1d865b0ca635a2b1dcda70ca235cab1cc20103fa02540705637881a102c6135635984e307c3278c0cac671d6491f5631a29645142c49038ac5f1cbc1f29262ab2f1d64acb562d8ff207eab15c27b067558a6aa489968543175c2ea87b90f7a15e42bb804f0541327e1a08c9eac4f0f9c1f08b70ac4b45347fa81c920b95816b0283c8ac470edc39355b38ab656ca37bc56b0ded0a861508726abb71cdc2ad95daac43117c24e561f8ab61374283561d8f0a141a98dc10d02c64c6aaf1d55d2bc5586e0d88f8691ef23dc48a5619abbe142ab0bc17f0419585621791f488ef00f401d86b0846f08dc23b56138822112ab08c7630866218ab07c21505b957863979271064e0a3caf089aaac1b1d6421e560b8f721ef4aa7560987c20f9c5bc5607a532151aaecc28f064e5762a1dc0f12875264e31486131a951bde1e9882d080e0d0c3f886f713261602b02c2990805580e1e483c5068a100ab00c40f0f21323e67a840f191d4d963d59364abff0a7c21683c4abfb0f9c5ac55fb868a56d2afcc7ad0f6a2092afbd26f24e157d63a8895aa3d347a41cc46cf809a013c36755f38496234646888aeabe3020412d55ef892e150aaf6c21504b557ae087812aa6374c6c0a44699a3ca0502349c69326510a86150829d00591a4e349869887571c1c1d555e9811e0682af3c47b0a0957960ea8204abc71b040d055e191b20ad2ad2c347052e5692aefc7110e4a0b82355c03b006e0b6223bd37708ee1aaaaeec3d1079e2d5a23bc4cb08ed576e26e8508a5d31f8497455d9814a1cc415a55d780fa01dc19d55d5a05e42140d28fa6a0eb42bc83a81bf2089574e143833aa0ef3f5482481c9218d116622c84e6a08f41dc85d81bf208d5746805902103923ee2ae7c17926c5573614c834507e20f1a948c3f12521461626c860697df0f8c5f745018fc2461227cc4f90a021c9a985c42f2615572ea4e80b6a8df51bc04782e0ab9303fc05d55c7899211eaae1d5c307c60f7c61946cb8fea1b2a11bc237005948460129210ab8b10b4ad455c396f20f745ac55c1a03606a483a4499809e126401650b9a172110c85655bf813a023c28455bd80960124100446188c215ea8e2c319238a0c82addc34b2ae60f22adcc5050a1200f4909518d906215b44ca51858e7a46349b48237230956de20c8659248948f63b2923cab6b0a7c21683c8ab67137439b8b0f25321422ad8c4190ca648e2ad7c08f017156b61a295ad022a463c9958378ab5b0d149d4823f00fa0a0c09e8378ab5702740cd4e3f8e721e3247ec293068609241c682f711c623f24b9c7530f1625cc71f5273852e49caad4c29f2179569e0898158a4db1fac8b5919524061c04936479d8d2a268c8ca916b0f8e1ca41d483ab0f3a1c0490155a58466087aad1c7392b430a6416d559faae64e12828c3dd064e0a3c828559d87a60a4c34a926f24d9566e1e985811346465420687eb24da1c04931559593461c04aca497792ee111aacbc2950e721c9a3cdc653031e48e442787010dfe1e6c2d255738046009c0cd4fa1814a0fa47d052698e860a6493448db91b626b2931d26324054bde973926f25ed4e8637793a086e71a0c1b951938cc2464a971c83925c5345e3e08d16a9d305aca7454a58952529209fc179027d43d641c90f4a203013c88053bf8fd64efa235c4ad08d5544625d9572a96b20e4a5a550b81da542aa4ac0ed2a214ec60459494917f078c10448818cb222fa3eec8810fb94e7e074939e839f19640e7415180e2054296ec11325b91e663a693b08dfb1bf43cc49a78e1a269aac4c3432b2d55b60b39588aacb12ecab6551582d25592661c04b1985521e0b49486a92f03b4a8a549181da525aa46c4b5292152260b39488a8e703b4a464d3b8c4e34eaa31c26528c5298e01b8a62a73703e4a39535381d24d4a2a5c4ad0a954e1e0b39386a70709ac9c1525784de4e6a33fc60d24ad115633f8454aa4705d4a9155858a625612abac2852ae91a6e267869aaab31314aac46a1850a1a821dcc137077152ee07a94baa6df05ec9b7549b8996526aa71c27f29c54cee132933aa8ff07b4a3f537b82f24dea4cec74913394ed639993b4a6bb13049ae530587ea4c1299cc28126711ae63f386b893331fdc4cc498582c626124a6c7fb129925c613d8970828705dc0a149658072259294cc08d253151de0bb9362a86303e4a3b400580820012586c4bf16191fe607a94308eb71fe43ad52b38fc24aca3a0c7410415498625f9260a1471304851482b8e1e20aa8cdc21523351afe25f86bea2db00ec8b655998eca036c19053bf883e4efc8f955978522107c1d355578692555a978c33125e1) (ReplayFast.packedGroup 6 0x2f9aba3c50901fe067a2bfc57f0d29236e93888db20a15076a0e8e7cae8b3ad41578dec9a9736f41128c669a5f352c3068d2e9a97369c3118d4aa90b07cca4257439bda4a6418d57419c461624771573f84fe4452b9ec20f1d015c2e34186852e155cee264953eae731a0434382c52e6f0a0411f57358e3a1ef4340870d0d0a1ea426384c90a12167c23e57338a1e038aa35c11b28d540ce38a871f20664452b98c7130e361e22621c7d72ca2310ab80d07f035a3e7a814d0292045574e08195d2a537133494d4d7dae0254b45e086211af940a60d98f9e825304a41129028ae5f03f416e5605ac0a0f0aabcc70b2af15cb61f583ef13995cae4f089e90c1a2772b94c5f3103d459e1b5839ea2c71bbc3788082a007400c28c9162a2cb459c8b28513200d49763ab804f0092137492e519d8fa24672b93c7570e22149c3c35725898613342a154ff8dc253faa5cc03b29715c8e3f584131e11245620b8914ae43012c02785dcaa2f104c90e51fb8cee433a4bfc0b701761ce4a4e497989e214549a948ff82ce1a7a43bc04f2a2d1d463a88343080e1fc412486bb12f225fc8bc887711fe37f48fbd1fb23ed5c7e26e84fd08ae151ab8ec68704c23b4a76ac74b1da95a4e1ec829125f31084380c74f10790eb6325856f2d264be41d689b30e02214a8c2c56f23091ae690e920d0d711fb626084a08f2f1e5c2c046bb8fda1aea2b5c56b0fd21e8aacdc7e710a50eae206864b0fd215bc1e8818b0c0e5a4c1d549618cf61ca44b08694ab131f1cacd5341881a20f641e95890f2e4d02ac4d2030f2620f29dbc3d92b11243e4dc890f06861fac9db496390ea26e44b1927b2e3710341804ed5883637f41248ed505ed5c66142823ead230d2c15183c8a74b527405a525b814a3e1a48ac74f24b65c3448a87932749257626f96f890f345ac4ae856f0c965a4443c46bb8e921aea991c14128424c8ab8bc41123214ba60dc8209203947b61f895cd068a4ba48f691832b9d5c56047802cacfb1d3c20b8852ab2b1034ac6d58d2cfa56542c057138ffa2e7c1f38d30ae231f5c01d803906f528463248a10ae1f1f5c1bb836f06f958663a29618ae1b49c4918925aae17131424f52f18e724bc2b84c2bd27e555563c395550f115c1e892868f21dd58ae07c83032c5554f60e9953cae0b19146b6570387961a52b1bc4132c6d5c063138bc0adff13849f956fd882e48e297ac41312cd47ce20b92f491cb239491c4301a472213c38083009d9720bc1a18ecb23e51e76206879ca46748cc34a563d8fd658f2b7dc7770e4d5be639b9632adef575c94156f58e9a193c42556f38faa208ab77c7d32ddd5bc6478835eaddf1d543f986a893a3274436c56ed8a8649fe26184a0a0bf1fdc41246a98e661baca62905f0d521e1c93f8820add717cc33456e9812a068ab73c7c724e1532e26794caadcb199474f56e390d64fd2692c66523752e6e5cd8d249a3b21ac39a87db10812e6e5cd860f1a395b862b885f30bad5b7e13d821b05f60962b6ec7f310c528a61328a28a6b722b4467935aadb7021c06256d9859655aab6bc2c527ed5b560ae81570fee4e52b69c4c9007a012407c819eada344ac818858922495b3e0bb9152a56b05ac08792b4ad9b228c09756cb87be2fb2b64d60919955b1e26e855b0a055b1605c95af054a0f1ab61c02100ee04eab60c76f29395afe39b95b50f7e4a2cb1952518ab61d5c92852af853e4abab5ec45d09cd5aee09385a2acdb1d6414a83312cd95a0e3ac829506625a0c16f56b987a20f3c5ac566dacda0c6ab44c10d28c157deafb897a8f37135c4ad442388461e6ab19c8392c6557661f195d8ab770a8cadd55dd87a65772a85c08b2a154ec607593b082a301a40a8561f8fd25a22aa0c7372c3d49a61fa9268a71301149c44c97809e5502643c7370f1132066438c9709123202b5bd63901f20802b5ad02103663e72b59c4cd0acd1cee10d826088ef1cec23b46dd8dba1ab2b4fc08b2d3d4d36086934cad630a4c1d347fd87a20f4c5f6449b8ffa126ab57c33106355ab654f8704ad570cc4ab756a98da2153cab756a7852e0962b52c3d1079a2ddab51c45708f14be68bc921525f15a86198878aa897078ca254fc18e721d647e0569f83761a7ab46c7570a8d4b963ab92e4a847059ca1147e38fc6166c2cf84732d194be697c8606ad3b0854aba4983a356260ab4dc7190a155a660db8f96ad2f10dc0ff568d8272020a8bdc4650b451e863b2968c8f371e848bd879aad2b0a543ac833106315a4e93d89bb121e21d42b7864b10a65a4637f8606ad1f1d6418d52b5a56a04bab46c0db0635126e24d85dcad171d343278852ad131d3432a8852ac7b0d0c20f963cad0f0a5418d56858e221c643c45683a97e0c6ab40c2b905921c9ab3fc72306391f8614c833a846f1ccc3f08236acfb5634931567b8316307ab3cc7572c5159de38c831a98631cdc618567583da4c529d4c34506fa04549d45501809601240fc5311a62226a2a66d501299959ce14893beace301e4b37c0d12411057e9ca815eacdb52fc16e566b911202bab34c27f04bd536eaae81a0a687023ca6d498988421d3c149934289ab1d4426a8988abeb1364afa56678e360b7ab32c73905b9598e39c82de909b0f64148872f109959863258c1aa73709ec9cd565f81ee037ab2ed645172e))))) (q (q (q (ReplayFast.packedGroup 6 0x3c524c9c57d08ce05e4435899295cb119c0bc886b1e1e264e38f87bf26c65dca233c86b14520ab43de87bf0d021ea42d0846706fa264c7128c2d15ca3ab471583592d912b963478ae4985b36f41f08cc495cb3acc2c48e1e93271a046c68d8919660f84a328f0e88cf1ef451487a90b4221ac156861d0e3a1a0438686830d0e469c730828306a208fc4c9878526720cc4a20850708ce362c6728c831a7e09248e58ecc88cf1c743868507185a38945728e371c56119c62e83e71ab138de71282a9286e06c462e8ec71e6a3ccc022826b02d650ea62ec7bd0f521684340977e95cb37846f385891b89264e514886b0d0e1a04141823f1cc20e7401d87bd0f52168430e87150e3e1efc386878b05be04044c98e2513de5c4c04183c7011e5dda4c9cae50106158c4c98d8c985b1ef43d485a10d0236f46c497491c492cc630e90989453187438a870d103628a4266878694530604156861d0e2a1c3434186870d0a1ea440d87870f12210c143810704ba52cca588145005a21dc5988ed90d6a3d22156c61d1ed6206c30e82ad145201ec6164c45a79e56d2616d2a51d351106afe8c66855b187438a871f0e1a1a0c03c8283050e09f475a8eef1dae311478c82db055a30dc632844104923a6c7958c2d1e5a0c6a622c61d04fa3b5c1438eef05063ad479c8f5d0e2a1c7c34195ad2ba65d0471b8589188a31741579743190556b630e8f5d1e721ef43d4859b0c3a56b4ba08e36ab5b187413e8ed7050e01e438a871f0d06162462e8c832d2a0c6c7968e9a9453187479c8f5d096600d4341868704ba3b5c02295ad05525d14b57975d2f0a0e7c8b3835106d238dc75a816b0b1228a457180e701055e1630e9784aebb1a0c343825d0c3a3b5cb57975d2f0b05f474d575daeba0e7ab57c7150e3e1a0c02496af2ee15d76386871f28b61c5404183392ade5d7416d5745af0a18743de871f0f7e1c343d485a102f2459c1cf8f1906da5c4c4f782e115be0f1aad6d7850c3a1ef43d4974502f2459c1cf859b2b5927be4f78b34ab5b3c64b89871f0f7e1a0434387a92b595d1630e86870d0208fc75a868304ba3b5c7ae8f390f7a1ea471b85a10b1236245728ae3188a31741128c8319660e7404183352e895e1630e886b1ed55dc65458b310492293abb6cdbf07ce2faaba9c7bd0f52206c2cd55adab5a0f1aba0c36b27fd574e3de87a90b3552ee7b58f3b0d1e3adaa0ed41d1d354f3e0ca93cea897045498a53cf832e482a997c3cb265e352a4f7c3e713dd0ee638f870d05b60ee46c683e518890ee638a871f0f7e0ee4905971307820f1c0cb8095063610f2712cf151e1e16247125207ae823ba28e5cec709de3742675c71f0f7e4f3c21b4c8983de0f1a62ecd8b0492339230ec8190d061a1c145825d0da21c5438f86810e1a18746448b19163636c467e8ceb1b3a458c1ce941119821adc62e940706620b6c16e831b297e0ff44cb94ba9b3b1c5438f870d066a0c6c07d878c99d71bbc38a861d0e3e1a0c343828b04ba0c6419080f9191233f43408db116362c6436880832d2a0e7462e86b71981322630e8819103a1a0c343828b04ba1c5438f8ceb06320c8407c8c8923523a72644c7150e3e1ec43de95992e163a74a2585d3191133ae30e871f0e2a1a0c343828b04ba36743c1831b01f633ac796c1df2351367630e8819103a1c7474e977102fa4a0c8e5923d2f0a32265088f668c3b367430e8819103a0a2c644839f1e5a481cba98bf198e210445f852079e5a0a2c40e861d19120e7c6ce91cd2ba633aa8e6c71f0f7e1a1c3428a4d18e2293c2038c77240e0f22796c8191e5a367630e8819103a0a2c21b843d19120e7c67581d5254a5734bb64ceb90323a72644c7bd0f5205e42cf461d99d636746418c930c3a206440e843d2f0e5e246444ceb8c3a206440e8cfd19ca10f4bc3978919d5367630e86850d02537c40c881d0d061a1c145825d087a473476c82491b165e1c6ce97898bc23d7abc3c819103a3a74bc2c7b10f7a078c0ed85d6a39b1a0c6da8d8504923b1c2c28ed08c3b1a0c343828b04ba18746da8c9319fa103c8e6461daf06206430e97539d3a574e40c87150e1a5e14ae992ad0f19574e340839d10321c34ae98103280e5d4c94893a115162cd4ace8aa68c3b5e0c1ce8819149a320c527861d1d3a31e4bc2c07b254931e640c828b0f621ea469e97708c3b293c526828b099e020c2b2861d18f15e0e40c828b073e05f474e5781a96246b2bbfcbe71792119c5d7577d8d021a1cb9b577b9bc213c479957458e2a1c343c58eef0d021a1c03c8101047e5d12bbcc8730d295dde03d8563016d5dd638f87bf15be5dce1e39712aee31c54386878b10321e32a07d40f1c715dbe6978db6aedb1c5438695d32ed704143c657699b963a041578e7c84b709fc12d57679cfa3a0c1a98e849aab355470e576584f64452bb1c4ab28c15d86039806f0675352e3408c67199634c41e78d4b1d4d3a8e13782731d45389e7558ef706ae389abafc7b10f5220943bf8822aebb00ec38f870d05be08e40808082aeb713f423c575987ca5782babc6830d0a170425057559d421a3c7635753866e0ce459457518d02189c5f3574f8b2a5ceaba6c17104095d2e0dc92831d3934ee3e3871f0e1a49c434a83cb07c20b6c61949938f7a1ea42cd8d3b13262f22ba4c68107ce) (ReplayFast.packedGroup 6 0x1a0c1bb91a70e2a1c7c18d83212efa0cbca038d31085a4b7418f82f39d06500c73f42e984561efc3d4837915be0f9c1f28b6725e22d62173d2dd05c10ace3d4870d108d0ab6341868705ca098417384371d86092415682b31e160f4c1e78dbf280e3192159c6830d0e0b9413082e7086e3b0c124822b1dee0e4c66482ad05261a046dd83871c920e043df87a907965ac448688d905d236fca038c6517d60c9c39582b32bb208846ab837b10d64fd4a2842e98d061a1c172826105ce10dc7618681049236ecace82ac85cf08ac38f87bf0d060b9c17483c705e609245f586050596573466483931cce06b46ec460585d20b9c3df871f078e5ce417982490d061a046dd822b18ca181466483f31b7e1f1cb8646058726089475242f38d061a1c172826104563af41c987bf0e3e0ba41e383cb0d020bcc5f58be716f21d2c1f883f316b22fb44c5977911bd0bce341868705ca09841748e630f7e1c7c1e382e705e60b2c6e881a51c42513c73f42f385ce0b94341868704c239fc177d5d723cd0ba6341868705ca09841748ec3087a075473f42e985ce0b9411586832ee2092459793cf087a3bdc1c38e891c9205c494142e785ca1a0c174977104922cbc17393cf087a3a2476f93df05da380a173c2e504561c7c3df83c9087a0b9c76e83871c86076c74042e78f7e1c7c1e383cb07921a0c34082491b7608ac17782ed05ce0c9c63294072b9a36fc664882d0726399c70081f71e0618146d542e98d061a1c17282611d863aec21e869307960ecc341868705ca09847318dc104563af43408393064e3b6473f81df03c637ec76982e905e61d04a0395cd198a332c65d86058c0a25823a0cc6118ae21ac302896118cd1ade2f993268d2708ac75e84451d7d187656f80672a710b8672383871d7d0ab65cd824918ed08ae11582ad05c212fc435911285c30ab411589830c3a1ef434086850f520b84889953f08f21d0434983b90d6e2b960be839f145301e49524693845654fc340868508f21d041e5940708ca1a0c6818dbb18ca1cac5148cc90f9e08943494a29845654fc340868508f21d0488987bd0f521ade1b5881b0b3d0b86156822b0c3a1ec43d484c910d6207a156c22b1306187434182e11b7e0ab403d84bf254a0ee2227cae51e7d0ee65148e8e855b1a04342822b08f254fc30e82e1166a0ee468286831b7e36f4156803d13061c543de871f0e1a1ea42cf81792132113c3c584fd0ab6159416e849f0106319c1cd8ccb044a1adc75086b51d5d113e3c2844e877300f43408685099211e438a871d0e1a2c24ba3878a85c3187438a870d07720b8440d878685c31a04342822b0772132423c82e1007a1874584c7150e1a15940cf881b0f110ee630e909905c2187411587150d021c343418685077212fc35f8b0d08f2156c3c5844f850e1c743de870d0f5214242cf80ff23c50ee617083b916120c8c143878516620b84156822b07221ef43d4844f073e01fc0bc859f2a7d113e34186811b76317434a9231089d31763df87a907965dd41be4b318d0636d458d86231aad2c6e38e870d0a112c2634186811b761f1c68182ad0456187438a87bd0e3e1c3434287a90f16131ca9f84790b3e13f42b2812705ba478c632839b07ca49c466489a9067e0894b7843b985c208ac4c1861d0d021a141dc8b0915ca131c23c8565254a28a2584c9830c3a08ac38a870d0a9e1e2c584945714512c2601e896f14512b967a986b51d9928a673f86b51d350ee622082ad1d5e08ac30e83910e2a1ef438f86810e1a1a143d483b901020a1c1cd84790f163b9427e859f05ba378c09382af18c230cc61b87c707c20cfc9888d3a87731874170822b007a1ef434086850f520ee423c8a290aca4aa2514c7150e1a1e2c4b78e8e877308ac2398d2e85c32c6c3068b08855b1ec43df87a904560b8426487b70d065cec14185f322020ab43438681047e501c7308369130618747b58f1d1db23d2435a976c85c32cc4156c28310361a1c340823f2866501c3de87a90b3e1102115c22b055a0da473042ad8456187438a86810e1a0ee41568993050e1e244358dbd2ea236c2156c2e110361a041dc8b2713061874754943f055a1ef43d485a11b1236c42338a2915ca30b62c58e3095cb16242f3933d01ce4a9470e4a2988ce38ac79a816b267a039c9528e8c88cf12d425d8f34877308ac1dc8467132705e48b343b9855a260cbaa899307721ad4341861d0e1a1c5414387891452362c4358dbf0c5a2faa514c61d0e1a1c5414397530f11264e38a870d0c3a0a1c3c58789010208ac34186851036119c250836b00a6505a4c1c6830d0e4ff2233c2e110d61ef43d482e110361684220c44117922fb430f8be2888311046c2862d1b6d110631386211b190ee6798868f1d5d0b86115861d0e1a1c543c497390f0e041c14387b126c21a0484c818129762ca2115c61d0f621ea4514881f055a1c7c3df86810e1a21ac233817928660b841cf8263050e09f48ae82db078e4cbc6a58f0f1d4e08ac3e5868f19fe3184afb8d2c85c3119ca198993007221ac51482ad0c3a1a0c343835107360974754822b13065d541708b351b7e34141dc824919322fb419883e308810b8638f870d07ca110417096af2ee9260e34097491b7908ae7878ea71d7e12d4347822b0db7260c36d49938afa28a457289930b0a)) (q (ReplayFast.packedGroup 6 0x5c4417382ad02c2101438a871f0d0e1a143d4837b065e4a4420382e9154e0cc418e80d7005a04dc220432f84561efc3d4837b06ee0b9c0b084050e2a1c7c197804d072e0c744d383c907fd0cbe11587bf0f520dec1bb82e702c2101438a871f06320c84024832e85d310442038c0285cf21ac156816107020e0c2218ed9072e3bc2159c7b10f522084411817b22c50ab61748d0502c2101438a871f05ce0e5c1568c7106422a2c1158331186e5df41f284150d0233fc11587bf0f520ddc1594415aefa1efc3d487fd0f7e0cbe4d3898f07fd0ba617382e90f021ea417394072efa30dc3408cff04561efc75b8e9d044a328ca27837a85d30ba417394072efa30dc0b084050e2a1c7c1cb82ad18e20c84545868119fe08ac3df87a91d6a0894651837b171a4a644d38ded035a39da174c22b0f621ea4368886b10410b9e38a868302c21a1c202871f055a31c418c825d00fa01e4b9e822b02c21a0c38a84050e3e0ab463883190d0e097403e80790886514a156ca8915160584202871f0f7e4dcc20a83c9279e2ff20b0c22b0f621c5438687a9055a05841748e9d10465dac7a24161855a058438687a90796210c1738d0485d305841748d050e1a0ab434642e98d02058467f832324650ab60b0886b19fa0ab468242e787ce2e32159ceb919450ab63138b8c82c31d0415982e7055a0cbc0b042ad85d2058415982e7055a08ac3d8870d0f5220840a282890dde237c5278d3d1d39237e38681450656237c034974b140d237e3868331072e36743d887a90456208441197390f7e4e840bd87fd86f6100a1cbc6830d0e09ec12e432b865601343fe42e9856605841748681055a0b9c1cb87b104561ea43c088250d061a1c199825d11be0c8c1e5844d122e21cc59383931dee3a0c0bf842d25052c9e66586951989237eb9c822b0f7e1ea4b88837b27b61ff496e82f28ffb1c5438f842d253a0caa1cbc323079632549198c9885d30acc0b0973905ce0ab411587b10f7e1a043d48781104a0ba41bd974f065e0acc0b09739055a1a0464a84371e563aac3478f20865f0cc41ff42e986460f2c1fd8331192a326463483930afd058611587150f7a1c7c3df86870d0a1d04838832f16b205843fe82e908720e5c18d80d103d6077c06b81f103ee3a7474d802d024a205c3bf9163285a04cc66043978d061a1c12e82e100f201f49cc42e985660cbc3a0871f0e2a41c43df822b16b20cac0b087fd0766082474e8e9b1d063a0472e88170efe0b8437782731d2a3a4473f80f3096e01141c38e3d25ba387401892b50afa54fca0641618f7e08ac1978b590e3e1c543a0907105ce0acc156816106560ba41e487b10da208ac3d488250e2a1c343c584cd0f7e1edc34182091d063a048528e5d072e11042f985fb02ba440471e8e8f28320e1c2578e7f234e0c4473e8b2f1bee00cc07592d128e10ba61d982e886571efc622416185660b9c3a0832f0f7e08ac5ac83fd11be2cd4593832b02c21c7c38683971d060ffcb97820e964f1b4411587b10f521b6ca1f432b8f7e08ac5ac83fd166a237c19546dbae9e2092195c6d104561ec438f870d0f522094ba7832b07fe512416e432b8da21a04849941d1d0239f47468b27096a1b6c116832b26792d66b888a6a966b08ac3df87a911be0dea598c0f7063d2cbe38a871f0d061a1c18d825d00f201f41028e5d161338f40dd8df691bf1c7c38a90710f7a1efc34186870d0a469c1b8831b063210e406b81f103d63532197c35105ce0acc3a0832f11be08ac10489ef87263a0a197c32f030a0d4417382b30e3e1efc1e483fc865f0d4438f87150e8241c417382b304561a0c19788df06320c7473491a7134e389a46fc42d07f90cbe1a8871f0e2a1d04838822b0d061a1c46f8053065e0c6c12e807d22a60e4c733432f934e39a4188832e934f00e43438685012a045401648df86a21d0417382b30d021a1c46f89a700fa09044f748df86a208ac38a871f0d060c7418d91a711bd269e38f87150e8241c417382b304562cbc58489a6965f1a0c0ab8b2f0076469c9058095065d2cbe7138e1b07665ba24d3c79f06a21c5438f86810d061a1c00a802101be01e412e8241134e0c6470d83b308012c261a8874105ce0acc38a871f0d0603544f791a706320ff410283b31cb927be1a882e7056608ac71388df9c360ecc1fe47fd8e2a1c7c18c82e11e551d06156872b96ce0b9c64c862719251a4e386868d8f522102302c1df04110e06115886b1e0d0ba61048e8885cf1c343d4940485c31a0c343827f04b90ace15682e91e160acc1158ef507020e4c11582e118d210b41048e8485c31efc38f83c71dea0b8434187a92e220ddc1bc93cf234e0b9a1c0c3811c8e10e40ed8e8487030e041158ef50e3e1efc340870d0d061a1c3d483871d7e09748d3827f23a60ddc7538f19186633146658cab0d1a57da1c0c22b07263bd2170c04b009a0b82174c2e90702501cae14381ac125b2c665432f9cc638ec1c38e6685d31ea411587bf06ee1a0434382e900d608fca0389ee85d31efc156871f05d20f1c197883b2e250cbe3df871f055a0ba41e386830f5208ac1bb91a70e2a0e0463b8d31280e5df4a21831b0632077c21c42e985d20cbc1c0d6b9280e1ff2197c22b0f7e5c4438f832f18ee0f049e7843c865f08ac3df97110f520de408a920b012a) (q (ReplayFast.packedGroup 6 0x3c825b3c1052e992d660e4926b1e6d240600787bf024e1ea41bc89ef00763a3477d8169009255fc04a81d328d6482c79b8e4d02162de4095934d113a072c4548f2104d605323fece8d020a003c09387bf0f521ff41bd915106f1237e0078efb01de281c77147fd9d1a041409387bd0f52168ca9c8b6d280e2ddc30f8b70890f09dc1398f390f063b8a135c3b300761c5438f8683234e3b1c1c38e4d009651ac18d8434801f3a34956800e849701c40f2815681570c1ca47400f9d1a4a941258ee313063b1c00791ab017e222407e80f71bc2381c13580872ef602aa173c17d2bc909ae340868705520abc9958eac84974a9c74640bf9e661a0434380f301da03c47718e071bc21d0499c88df1e1e3ab41549462801f260c455812700623b1c022826b1c9a058c5f882e710f6003c79980f10ffa3782007c00f1d8e09ac726816317e200c402288ab05ce21ec073810d090e0b9407388ab1262133426084cf1e6a3cc479c94890b5a1ad40dc80bf09225ccc703400f9d8e09ac726816317e200c402288ab05ce21ec0738127049637843fe800f1e651ff63df86810d0e03cc0768ee31c0e3a3414393390e8205f48db400f915609ac1738e4d1d8e23344988487099a13042678f351e623ce42d693830d6a003c247448784d63934455810d0f621efc3db86830f52121c79a941722023cc44809488890f09ac72688ab024e1ef43d48181090e169c2d185fc890f06045f5898485cf39343418685094e0b9c242881d1e7212bc798849f094214ac29785a71e6e381c0e48984890b129c3d887bf0f6e1a0c3d484871e69092e763826b1c9a058c5f8804500621214125817d1d19121e25694170ff91216073887b05ce119e0828e8c85cf119c799424b9d8e09ac726816317e2043402288ab00621c5438f824b1dc60b9c70384851e420c641c59469037206f49178e6c890b0b9c70380ef10f6129c45587b10f7e1edc34187a91202052c2d38b7922023cdc79881f70956121c2428f330a62303a480c1b916cd0b9e077889317d65b6a125c8930496381c0748b592db5092e1358e4d021a058c455824b1e422d64593814b03ee2de479b424b9d8e09ac726816317e2011446688ab00620e2c1259469042606f40e58ead1cda3cdc01d82e72afe240443d4b27850e0c1c1cf9331086a523cae64467896e510440e8f3484d71c54386826b164e119c3c54b27a55a3a32135cf3b02e63b1c022803110322c9c79c881b04d63cd40b5887b18061e147994c0381e203b47468de11c0e07648d74bf184d6119c79c4beb83722e6e1068e8c96f3169c34186850b5616bc79a927f1e612d9e8d48e8c96b306e47078e8c965f0114135887a88cf206479d42e78d0e1a04141823f0e2a0b9c79c88190f06502c79994b9165d0b9e233943d095e041c43b8f30854f381c0dc82e72db60a9c09543539c560e5c76387bf0d061ea41c8835313de0924756837b06ae2dd2503ca0707221ec43d493db10492cd60bf8824940f1e0479d490181e23cca1a9c35302da3a349ed8f3486a70d4c4808b3504d201143408687140e4ce49968de106a200bc8f44a07808a3ab4a1f8213242d240648083871c9a044c5038e8c966b3cec3c0878528812cbe2558f30920324047464b27954e1e0479c4aa7894e119c2578a8baeae3cc2480c39113de24041c18f21070e3934527c103285127be3df87a92e720de499649019c5605a41348ead04260d5c125888312020e621a9c26901ce27bc7568213140a3b8c1a98e8d11061cac1258e4d070605c4a138f20940b03ac2218e8d1c0e18163028f2086a7230448089ef1d5a01641348e8d140a381c0748de106a64fcc0108a0707320d441ab93ed1c55281e1c383831c9a3c840b881db02ad0d4e15482cb26760d4c7874a059d1a23044f78ead0426039c38f87bf0092281415494072676495c1a883531c563c3c0bb89a707fa08140ef83c8940b0124746890113de3ab402c82690e3e1efc5028f21070610fc1cc8f0f06a20d5c71589a707920fe2502c1df060e5bda4f7c9ef1dc603ac07784451c0e378478782d1253127be1c887bf0d021a1c3d4973926724cb47878de106f210fc0748e8d1e42381c0bb81df2505237e04693f28e83023405a42e781420b9c3a081d51d191ff68808f308e83042c736810f022238ac7268039009643b2395c269070e092a173c7150e3e0b9c346c321072e0c72173ce071e420ab404380e903720b9c44a88cf001a1a0c34382611d8e1a347268111021a0e2c7368e2b049609a41328efb12ca3ab2346ce071e420ab408580a100961a3473690ed021e00e4715468d80963c843d8871503d2218c0b0868d082628ba346d3cf07031034197c41318d50ab6341868705ca0bd415642e78d061a1c062949905ca0ab61308ec68457462490e4161865e0ab40b0822b0d061a1c173838104ba01e403e820d082227bc5fa438182c2101438a871f07020b9c5f883210d1a0cbc156822b0f7e10441748a0517ea0f241c9946b1c8a0e2c75e468d8e2a1c7c024804d0641105638a871f0d06469c996831885cf05841568415065e0b9c1158407195634c41f0839307fa3bd220ac38102c210148e6832f05ce1c7c3df83c1065625d42014381855a103c0b0432f855a0584207872b02c2101438a871f0d060cbc8d3831906625df2197c22b0f7e) (ReplayFast.packedGroup 6 0x142435f84bd09b619cc33a8f4c89b734d430c8d68897b145428c8f3e814f4d4405341939172064a243c14b116624e42f644858f621ef4025804f0bb1120e5808b130c1a2cb2116c38b1461088e02492de8003000471582230459092e0bb81e322dd08b6116824b10ca3cea125c24b0e3a1c3428183818cfe0e0430786191a9d0e0633f8be10c162eb2116c1611d1a08b40008e2b00721c7c3df817724d6082410781e103c601ec03c80670206381c790903307920c5c77182f10701119e089948488ab07cc2ec437986a2014a1aacbd90c462e9a1a9c6250c4e3522125ce8d0e1a08b40008e2b0e3a05dc935820f1cda03f408292cb1bc25dec0d68ba6845b1c743868f37045a39b42ff824b1bc2142c0d68bd3174e19ccbbd8f352ac23a32125cf37045a39b42ff871d0f7a000471580390f621c3434186870d0a092c024808d253252fc01694070a06044c7268b79054e1774260941e854f363c5e586271b21092e0008e2b0f621c5438e87bd054e15242a68101098200341a9824b0bae05ec5cd43538f7a1ea4a2897570b350a9e7038f37000238ac3de87a9054e51442cd83530a2a14647998f31099a5d5a1a9cf37045a39b42ff8d690cea3a34ab08f32854f08b47368f371c0e070c2ff87bd0f621a0c3428e4d16f2092c60f8c190cea175c2ee8f33099a127a125c22d000238aca2481fa845b1c743de8f37000238ac3d88715022a003c1168de115be023c025804f134a5c840d08e4d0a9a489c5bc864915d108b60008e2b001e0284116871d0e1a142c7038f370e2a3ccc2a4977b0cea145469a422d88ce0004715822d02f6083c746422d800238ac3de87a90b3651dc74642239d1a02fe0bb92aa801f01244d3400d8d061a143f6400383b251ea000ce8d001a3b8c0078efb017e00046f080fd001a3b8c0078efb02d21a0c3438209037207540ed81df03c639b47268e071e6e043c5bc814b115e083c44b807d04ba4ec47634001800600040d28e6d1d1a088c113c1d50411088e007800d1dc63bec05fc4431e41003600782a71df5000e0078efb024e09cc1378ee313de3ab2000c0031e66003c77d81690002393408682231bc2089c09588a3001a231c05f4227801e3bec340868706a20d5c1aa8ead1e1e0b4412142238002393408680031e66003c77d8169024e1c5438680f1001a04ac1a883571d5a27bca08878a801b04340218f33001e3bec0b480310d061a1444e88a311524954253944109563cc425085a7029a0e1c1708ec68003000c799800f1df605a409380310096088c116890311460de40008e07008221ec8d5824b1d5a0d5ca43812b1cda042c0068227055a37841578ee306a60e62156c6870d0a00dcb8a424b80063ccc1bc80310446003c77d81690002381c020887b111208b4451804b024e1c54340870d0d0e1a1401d89ef04960d44095810b000e043c0168e6d011e378405382a92e321e2a125c00f024e27bc77180411df605a401886810d0e0dfc1218ec705521fba000c0031e660de411688a30446012c0078efb02d200c4340868704963b8c0008ead007651ac736810f02560d441aa837f2822090c7878ec71e720aa41688b2f1bc222241564001845a228c1258ee300063ccc1bc82230096003c77d816900620d5ca43812b1cda0004006946b10f600dc8d58de1055e089a125c04b001e3bec0b4812713de3ab41ab9487025639b4085824b28d50de60078efb01e63b8c153ca071d1908b60018f33118e08b405fc0f301da02fc7718e071d8e09ae13d8303222908b601880031e66088c0078efb02d249540228ec7001e3bec340822d06fe3ab41ab89ce845b049c3df86830f52469c1bd4223894e12dc2558a8b1e69000e0078efb02d2049c01887bf0f52121c1358e6d021e000c1a8837b025627bc4518ee30446381c02080eb24aa3a34082820f02fe05c42424223801e049c3df87a900060dec4f78ee31df6110c3028e8c80073a340078efb140e0de4756826b1cda043c0078efb02d20a9c09588a3111a3b8c0018de1055e0ab2001cee306f23ab4082826b1cda043c0078efb02d20a9c09588a3113e2274243854f024e00c43de86810d061ea40018b43139e2dd45b99299235a164c1118e07010a21b42d180eb16de136c5b692550c02161c24184550979000e77183791d5a09ac736810f001e3bec0b482a70256228c463889f090e1a0c154822d2676495c763800316ea164c1708f388b27003c77d816900621b4c502887a86f309ac736810f001e3bec0b482a70256228c44681270d021a1c4f782431dc60aa41568de105a2111478742ad811203bc05342a784d639b40078efb090e05a409380310f621ef43df87b70d021a0c34386850f520d5c1aa8ead1e1e00ec4f782412822007c121837f05a23b8c0408f3905523b1c6f080ef008a5164445887f0b262a9c798941f21f109ae0078efb0d021a1c746810504d60d441ab8ead116e0902135c00f024e1efc3d4826b06f61ff477d82a706a62da2153cead1bc21c7c3868ee305ba0abc5a1426b9d1a1ff46f088df001e3bec243816900621a04341868704d65044121837f1e720aa4763936d008a21ec5ba86d316e509ae74687fd1bc2237c0078efb02d22404703826b03aa3c8415682a684d72404703800f0f7e049c3d4837913de3a3477d8b671c9a2d6498d838504d6)))) (q (q (ReplayFast.packedGroup 6 0x182c045871d09021c5405e854f0a8e12ac076870d0d061ea45dc8bbb280e21044238b4b0796155449f886715a20584a8580c9064e08aa2abc27f0635063638e808b09021c5405e854f0a8e12ac076818d09e2232ca48889b126e155a465c4e9119606e4340868508f201fc03d8bbb280e02ec1028dca9197185c5da418d8e3a06142408715017a153c2a384ab01da1c7c3df8553127e2b44a4b950b031a0f2c1e38b91031e2ed2242c0fd063d0636076808b0aa624fc56881c31282222405494931196250c4aa88a10e3a1c5405e854f0a8e06342428e851bb6391c78580fd2851121638e870d090a14245d044858372121407e8601934e0812242c1b9017a2c2474a933f1c3a014c08995a702de0dac09e85a71d0615f40b685e8831b06e438e86810e1a1a14ba784c92e7611e42be85090c62063426d8b091d2e38742de812d278a121226dc0fd2c2d12160b48e82831302f400087150e3a121426d8e5d27e212f474880ed03523874ba78e950cf212dc30084e91122151c74785130aa624fc5689497031235a2480c7290f8e147a448c0ed017a1c5438e86830d7e125c28785490aa6173449f8b091121180625e8e91017a1c5438e86810d0a11e403d84bf0176151c74794070c01136e00084db12012816034820e9203269c9a589008c03144c30049018e3a1a04386868508f214240828f451409237e48088de940b1ef4a9f87a90b3e1c3438e86810d0a11e405f8508934f00f43de86810d0a01fc03e806900ee05fca9f89a708f1273e30782a6813f1c7c38e809f007a1ec43de87bf0f6e1a0438686830d0e1a143d4804f097e125c87684790a12157429589cf040e05548c9974f21f1273e0bf815089b702f400087150e3a1a04341868501fa12f426d86bf097e125c2a484790cc223b4502820689b7121400080fd1e8a136a4d2c9cf1ad2186c6b844db8e3a12f438a80bd0a8e136c07e89a5041e281601e87bd00fe01f4034953f134f1f8c4d349cf8c4e183c6b549a78f7a1ea4239859f02ee52cc09d49a581fa02eca0386018c0234dc30d8d328c0318643178d6a89b7136c25e8e710352512471744db8d06143c35f80ed0a2639bc26d81af03523c44716974f1e8219e4300953f0afa3d0425b817709d203f44d28f47134e3bf40b685ef12ae25142ac49a7851652cca5149a581fa1ec43d486d111734a944124601ae9e1ec43d484cb08e65d0441244db8d021a1423c807f288d12f63408685098e5d6a242c0bd00021c5438e868309b6121430089a5011e53ec2a486bf097a1ec44d2886d0f7a1a0c00087150e3a02f404794fb0a921afc2ee80fd2a76501c4d388b902fe28144e781612bca218a502c7b110da1ef42ee953b280e03f47198f43036a3c5cb6c95e51dd602f438a871f0d063c9c18e82f11902186c63d49cf9092240400049a78e2a1c7405e85491aba186c6b249a580021c743de86810e1a1a143d497352a7e11e42cf95610a1124060b087b10f7a1a0c35f85dd0c92230e4618a5491bf38cc0d98de8897b12f47a785131e8522e67f288b90b5216ac72748b99e8216bc72a48b782e24c0a300c48509b602f400087150e3a3a5c70e861d0a923a4428a86830d7e387430e8e911d2e06cc33a86011b9521b6025886c8c031ec43de8601158e1774436c11b055918763408685098e11e427e861c890b136c00087bd0d021a143d48485098e54fc23c859f09fa19fc3fec1d7274d121693584848da71ec43d482890f0234f40349282890b136c02080010e3a1a0438686851c3a3a44076848509925cec476948b08f215f48e88e8f1c7a13a428495bf036a144c0b1810d1d0a02d474086d3128615523f7c8171d391b4e01886810d0e228443f812f04c609b41a882411cf9121626d80bd00021c5438e87bd0d021ea424285470b3e2c32242ce911d2a136c24280010f621ef434187a90d7e3a3c28986d3055a046c2ec8e3d0b5a358c3f783b9130620923f7c7bd0d021a143d4859f29bd1b4e26d867f9c3a18760d98dca89b7000401e87b10d021c3434287a92e9e045426d867f0c3a1b4c242920b15be56fc6e58479036e132c74287eda93e2092242ce911d2a02f438a871d0096013c2428e3d0a8e318c74746d38e3a1a04386868502ee075c3698479235e1422369c17703ae4b0230ec67f022a5d3c02080bd0e2a1c7434086830d0a3d6474b8f4f0a9219e425b80ed0d7e3d0c289861d08f2298c2658de91ec600bc27881b70aa63c5c4a1949f2a223c0a30ec17722a6045438e870d0a1256fc30e81a103360754948467fae9e1a0434284c708f213f433f80bf1d2d19fe2c98dcb036e3a14a4f975e8b2705dc0eb916e89b718cc08a80010f621c5438e87bd09b62b7c047804f134a5c84a7d81a10a8612f49138abf1586192c0b044db8002136cba786830cfe1afc2c98519017e3a3a33fc4c72a7e15f4340868508f218ccba78041017a00f43d887150e3a1ef438f870d0d0615342ae804f092e169c2eb816f00a6020c13186051d2a372c339802f01d206dc742949f06e23a0c0b685d109763a6c8cf82e11d020b74bb4831b1cfe0bb4615460583a2081a2c9c6332a8e164c300c6330f621c5434186871abe29546b78d690c9a058460688632c22075463e826119b6092473f45938ce602fc74a44db8c661c74000974f017a1c5438686830a92) (q (ReplayFast.packedGroup 6 0x181405f859e8c0b1a0434284cb08f200f43d887a9104631e492e89d88907223c24184c7020a54fc3de87a914b5120e44781050c02223c01e86830a1e1afc26391132e9e0414241881d02fe54fc2be81b922c6012c024804d1bea37cc70086051bf5120e08287b10e2a1c343d48789090624de0cf882089071a0c024804d1c1238546fd86b50905223e287803d0e3a1ef43df870d0d0e1a14447974f1196142470b80490f3e02340ec81d31a99223e01e87b10f52515c84c8189904605f463c80cb80ce083a04fc0010312027c06580010aab1554a2b953e8aab000438e86810e1a1a142aa888f02ee24dc23c94470a1124de447974f099601ec448c7b10f5222e2447c7bd0f52167c38e870d0d021a1426484790dbe14222aac0bf020a1552302c38728cd15563de87a91e8a167a248c50f0c86196a227c50f0c8629520c6cde30a3237a2065c6830a1e1afc01e86810d0a3a3c28985191d223a5c26384bd2a7e11e46e5857d09d2549444588a112aa032cba78e95095a063471e85ad02ce17aa0c6c0bd0096044c87681e925b9032e2be87b10e2a1ef43d48e1d0b3e4de471e85bd291639749af86670cd205a40fa8e831036217204fc1890002032c04f8e8f031a1a0434284bf08f213a458686830d7e013c05e87150e3a1ef43d48e910a9223b474a84b71636167c56f8679112239720c6c6810d0a3a3c25f847909d22c3434186bf0f7a1ea425e852b1b963a5c9a981c9037238f4bab92dd0b3d027e00086810d0a06342638105097a11e4274809f1bc624fc9a9409f898e1a0c35f84972a7e12f408280bd0c02027c0e885f3282d063600085550d021a1458d822a8197062405e8001007a1ec438a871d0e1a1ea4240818d0922032c3028547089e5d3c4ec88250f16515c4b7444f819618147a984af0e3a120438a80bd0a8e1c7c341888f1e4622641cb844f1d9a0c8417a8c7e91331c54386878a911f38bc38e8715017a151c3418687111e25c42278bb8911f3d4c02080bd1dce515413a8899111e3d340b58587126e5184728810b03b6487a447c17d0e3a1a0438686850992223cb9d48999ea609d438e86810e1a1a1436984c92e7605fc447c4790afa142449b80fd284e3942369c7b10f522092302c7bd0d021a143d484c7020a54fc23c84e90c0a4d4c0dc86d32c2e167a369c1770c0a1a0434284c708f213a49a981b922dd181625e8105008202f46f684af0da637540758275111e22640b88604928305c408286049133131ca9f857d097a371c44c8dc5126f058cb444899897a371c26384810e2a1c74ba78de7282e16b45d985930a99223e07584c72a7e15f425e803d1b9222646e381bb2926225445088ad111d22666e4808b04ea03ac2578105008202f40258cc302e243b408581131b8a51840b48dd9238e0a0c6e88dcf05da084c064938311a62262369c4bd1bda131ca9f857d017a00f449b8dc90116155c3698059018e225445088ad111e371c02590ed12de044c6ec81691b891b4e25e8105007a1b4c17297651ba21ad417a8ddd285237242ab808b017a1ec43de87bf0f6e1a0c3d48dc70d3e37a40f18a01250605dc87c469f8bfe16bc34f4937897a12043d887150e3a1ef44a081d103ae371c2ee854d1bd216bc5d946d3898e54fc2be84bd017a00f46e485570116033444a88a1115a223c6e3804b21da042c089812d1b89155e08281c103763774a148dc68197120406580e901d6155c25e87831ba9032e3408685099611e427484810da6222c44a95250aae041425e87831baa24dc065893f8372180249bc2e505da5cfc6e84557899602f438a871d0aad1b4e3408685099611e42748481017a1c5438e86d303724d4c49b85578a8e37944d389d9196a0a2413f85571dce0bb47664937897a1dfc6f7488fa6f204446e29489126d1b4e24080bd111e1b4c49f80870aae25060828600927f02f424086d3111e1a0434284cb08f213a4a6f87b10192224c44480a90aae04143bf91a9204e083249bd74f1bcd155e26587150e3a1c7c2a38de513b2269c5ae855719691b4e265803d0da5223e265803d05ca5cfc4478ecd05da1b4c773488f85ca5cfc25e8783111e00bc6e882ed1ba9223e447810505ca5cfc0208ebb126e3af413988872c2e3b4249bc1052351223e082804105da1e0c44791a91db9223e13488872c2e3ba2443c4ad2ae1124634086851d22131c25e953f08f2372c274802f010e03a405493531116221c0dc8ad101920b94248973f1cfe0bb443fc7831d011246450891f0afa010474d84af111e3a54ba78e1d26f238f42488e8302d209dc43f449193063a6c2578481077212442d393c4911f12bc02087bd0f52177ca88859f1d0650cc73e82712b064b7471e422ba8ae11e20c6c48109560624000818d111e08aa465c7bd0d021a143d4847d08f213242cf488f8e3a120438a80bd0a9e151c00086810e1a1a14447850908f22e8426484f11bce19e45db488f800215564d3944684571c7438a80bd0a9e151c07686810d0a3974115886d1c7a276456f8e1d111e1324b9d84790afa13a49bc88a3128a1552447ce1d0f7a1ea42cf8e950b0e2ec2115c0ed0a9e1c74340870d0d0a14246e58479010e13c405484c9111e3a5449b86790aa5063638e84810e2a02f42a78547031a08ac3068bb484571c742408715017a153c2a38bb5031a) (ReplayFast.packedGroup 6 0x1c5438e87bd0d0218cc28c85dd0a9a358455f868f03120e443c282b28497372c0bb800108a612046e380e70f621c543de800f1b92044412583d70c3a37a42ee844f040e05840ef88628c3b05dc300c1e1040d092e0078dc9037a06fc6ee824b1bd1027e144808d006e1ec43de86830d0a0c1c06e809f03ee53748df817b0bad17be02c805b01ce0e2c9c043d780b201741eb45eb8a5e15522acc7eb06860eb22aac6830d0a55121ebc3d7029512f6229848a87f757cc0a443d7915e24d42454379872e37421acc6810d0e50bc99c8ea88563462ca34424381f202aa0f9c0f92af904ae4c1812a8313373ca198dd8826b2f146f88be4826312dc2a992a30bd104ae02380451d91027e38a871d0ff203740fb8542800300042aa809e815f0444a1140ad8f7a1ea42cf409f8002062404f8df7015e1a0434280ad29be1ef43d488170b3d02be3408685015a132c23c94df009200f438e870d0d0e5d3c74a80af1d22142425b80f5011a00b40858113026a04dc71e8b232822059c131828b04fe0a2473e8e831cfe3a040198387042603cc9c440af8efe02b60958785098e54fc07d84bd026239f43de87a92ed202b470e859f0c3a02ba056c4bd1b963a04077871f0e1a04c416e97691d361a0c4a28e8f095e011c3408685098e11e427480fb1cfa09c401e974f001e3a540568e5d1d0606b4044817918be02a48e38167111639fc1dc8e3d119e084c1268c5305ca17fcac28e9682573a6c0988e7d04e200cc024803d0d061a1c74884b902565d3c74a81f31d0217ac0798243118a560c71e811324160234bb493fd1cfe0de499d424381e6250cba78e950cf2156427484f1297e372a0f9c12b2e9e1ec43d48825025601243428687007a3a440f980f11b96023401681131c7a5d3c74a867904d603e43d887bd0d060a1c8f184bf1d1e0ee42ec85ad1b2d07ce0988e7d04d639fc10980f902565d3c74a800f1d363a4425c82710066012401e871f0f7e1a1c34281f31b960234016810b022638f40b3938907160e1c7448e83060e0a1c4c987f9078e21a44ac41f39cfe0114ba78e951d363a4425c8e7d04e200cc3408685048649544ab81f31d060ac423e857d0cf25592158c0a1163507ce74d84b91cfa09c473f80450066090c43e88d30142084c38f828723c612fc74783b9270607cc172899327d60cea121d74f1d2a05b40b38e831c7a0a1c8f184bf077207cc239945083e7397434184f1035a2eaa095ce9b1d2212e470e812b1b9603c444c81f302d205ac74196d31d2907ce0988e7d04d639fc10980451d3609c4019803d0d021a1443d8889113e090c72e94cf03e64d7a121c26b1cfe03e402486870d0a0254a35802d1c7a042c9c4838b01563a220f9c57d09d211f2095ce1d025605a40b58e8310363a52095c0490d0a1a1c01e808d005a042c70e8e911d3604c473e82710f7a1efc34087a9056203cc740826b1cfe084c0f982e5060e0df4a358e5d131e06a41ac812b113a220c9c182431d1d0d6670e8e7d06a20d6474282cb10d60fea1bece891cfa09ac73f82130216023407a8e1d0f7a1c7c3df87a91c7a04941c596d927023a141be83c1113a23041ac946302560f5c64d41f384d639fc02486850d0e00f4046802d01ea387473e87bd0f7e1ea43fc80dd03e638f409296d9291e3a141be8e8906b206d41c58b6883e71c5438e868303e60554af742b19d3604c473e827100663a4425c82b124aa255c43d889f00921a14343803d011a00b40858e1d0bde5cec2be812f10363ff22f7ce1d09723a5433c85870bdd0ac63de86810f52011c0218e8f1c7a090e25f8b0d2eae167a098ce9b00921c74386813104863a0c13b82b11c3a27bc465803102d2142407a85eb1d2a5cec2648e911d0203cc74d84b9007a1a0c2f985fb092e020c7478279008e0ee44e845eb8f621ea42ef88248563090c3d887a90db5090e74d81310d021a1c1419433047e1c5438e86810e1a1a1c4658509267255ba098c049007a1ef43408685098e03eca9f847902620a0c730808303021f8a098c683128a3a3c25784bd1b9600bc263953f0afa1a043438e830bd60aa4bbe824322da3a041a88e7f01de0ac474283711c3a18740b48131113e2cba2f5ce8304ee1a0c4a28e8f095e011c3408685098e11e427484bd1b9602b4ba78e1d13de18740b48e8101de317a056c6810d0a131c23c84e92a7e15f425e8dcb0f7a1a0c3d48e950b3e12ec0b6800f1cba06b404480ad11162554ab285eb0ce6169c74b84970a623a3c33485ad03e638f20c4c09f03123a72057d74f1c3a1a04342847909d254fc2be8dcb007a1804451888d118e02bc05680ef00123a0492b96d31d05180670e80490e3e1c3434193792a2a38f4741975702ea45048e383b916a9120e14591e28313000401e87b10f52120c300888f11be132c0c448df8c024262447c001098e54fc3de84830c021ea42cf84bd1c2e003c6f781ad1cf1180601e87b10e2a1c7cba788cb13b2223c25e89a70c0201240f081d903a6181442d88df1eda482a4ecc71d0e1a4f8249fc6870d0a0124046893e934f37cc0d98dc289070004241817f2556223a4a2c52f0d7d223eba788cb007a1c74386888f0a1124fe302802c911f03f40bf86870d0a385c024808d005a081c302c7bd0f7e07640e981248907000424190990d0a1a04a6f87bd0f52))) (q (ReplayFast.packedGroup 6 0x119438e870d00223a440768df70a0652fa008c0ab1cba044404f883b0146039c3de87bf002200740108125235a014474080eb1bee04d406084cf09060ca4051809f0156397408880110f7a1efc09280e7004246b441d80511d0203ac6fb81351cfa03041708e7f042600042f58e8f08a60aa405b84e900b2017402d8e8305e61cac9c088d31182248c458933b08d255b41a8857d264e3a52060c00108ca507406041358bd620ec1688e85035e04d4298879f0ff22f040fb8137082904d674787b10f7a3a5c2ee85af2a4d030634080c10c4e04ce30d8da081831a045ea860d17b901460108e5d0002119438f87bf0d021a1c99c8783016a507474283c7035e04d409b8b9880233974051803701ce000423286810d0e03646fb8b0901d6022c74093390f0639f4a0e83970022013c0068555098214ac1bc81fb033e0bcc5fd401180023a3c2298e9b00a2016c01a8e7f0772084c008886f124a2334a4680c1049902ae051800108ca1a04341868701563a4409982ad01b201340278df701d63a0499c8783283a0ee458f413381563a4405186810d0e04540c48df701d63a0499c81328313000405180ab1d22045470e858b08ca1ea43de85a30216039c9ac84e9013e01643d885eb2afe3a3c74b85dd261a16bc30d8d768267000470e858b08ca1ea43de85a30d025b643c18e85283a06d45e240ab8146016402d80e70d021a1c055409f8146016402d80e70d021a1c04f81331d2202ae07680f31bee3a0406c800f267202ac1be41338146039c04f9539280e000423287bd0f7e1a043d48133022a38742d1858b0452361c5e381b51d0a0b44a0e881d06f63ff465841338d060ab406c804d009e2cb46fb83b901d621fa04fc0a300021194340870d0d0e1ea404f813301b237dc0758e8126721e0ca0e81890f0a21020c4c7831cba2c243408c29031207ec29585548267027c72e80a301ce000423287bd0f7e008409291ad280e04cc1118229031a1fbca0e422980023a541bc8585001a35e42d68e8e8447008407391ad280e000416894451d0a54640d78e950b0a2f1a099c7bd0146027c01087bf024a039c8d694071cba000423286810f5215f42cd81372a32063409982d128660dfc74282f3035e2e2a099c0e7014602dc27491ad0222016402e805b0002119473e813305963a040758df70bd63a3c22984691246507440e827f05e639fc1099380831b1a046d4413381ce46b438f83371341027e72e81110146039c00087bd0e3e1efc34086871d2203b40798df71d02023413580d925324ce43a08e7f024a0aa4a038e7d1d0a0f1c099818d0afa08a474d809f1d120e2c1d18cd2826739f41358e7f0426039c3df87a906a20ddc099933b118217bc7448307164e07dc8dd8436831b4ffc17997671941062672e8b090d021a0c3438c291b7207e44b883b881b300dc34386850445028e06c80ef031206341bc800d089e3b9472180ef1dd216b4000845301d237fc74080e70f621c54051800f02ee39941038111037207840ef83d705663baa051c0ef01d237fc74080e7000211943de87a90b42388c9038bbf034a028c732888503a6143c8ee444f831a06243c1878521310de63d887bd06f217620c6c18901b203bc07480f101ce000423287bd0f7e1ea47488e511c163b9c7a6826b1d9a113c77f8387031a05dc2d08e2f13de0dec2c48eb106ae32720c6cf4d1ca21ec438a87bd0e3e1efc10681e103be074c7a785d710c60634791444f84d63b347a68e510f621c543de871f0f7e05f4796820d1e4607840e9838b1e9e175c431818d879216ac666840d02c1062606c818901e23a4407793db1dcd06260738f4501b203bc74087851d3903660c48de31b96063406c88ed03c2370c0768de5001a0de6260941681b306340c48de31b8e372c3d887bd0d061a1422785d706f2130c24f80d91b8603ac9ed8dd481b3013c6e587b10e2a1c7c3df86870d0a077c0e9860501b2036c6ee83c910c600b44708160889f37a43d887150e3a1efc3db86830d0a1ea400684a5220237942a4923d0102130c0ef91151bce37746e885ab0cee0e2c67343799b96092e0bb80e7041d06360c48de30d061a140c68de906f2003412584a486f306246f1818d1bd223b46e586830d0a48dc24f9417049714f46f280ed1b8506360c48de31b96039c3d887bd0c660634b0b85d6831b1ec43df87b70d061ea491b91008313371c00087b10f7a120422981891b8a043412586330b5e17740c68379089e370c0e4851907ad113e2d7800108a6372c02c805d01ce4f7c8ee850f07ae122c0e589251bba22cc188814d1ba20e1c8d48dd886f306342d7800108a637240df83d7183618dc60c418d8b5e18cc00084530902372c3d8871503720f5c0c68dc303be0ace431844f02c1092e6f48dcb0496370c0f082088497372c07380ed01d637946ea820f0f061ec43d4817d166906266e3805d00b6039c00084650e3a06242d785ad1bd2379c1258dc301da03ac6f28dd5099a1e0c1cb8ded1ba21ad4a3c850f291a260436c41898002114c6e381891bca03b46e1800f1b9204441598de90a2206fc1eb42b381da370c125cdcb02ee039c30041899b9600042298dc700b20174073824b1b8603ac6ea87831bda06246f485931b9204442ab814b115e24d424786b506f106263c18ded1b8600e424080010f62) (q (ReplayFast.packedGroup 6 0x2c74b918499848e111a1f4c03d10a10f5e01e885116410e5e585860d15f90d6e070803d10a22b5a111c7f50dc2207a070c35b01c2088c53e8a790c1629bcb71860d1509088e01e803928fa088c57581a30fd61f542ce85a30bbe15a42528397129226cc2d8851d09021d7ca7f4397807a00e43ea85a30f8215a40d187eb0cf620bc1cb8b150f8e1a544ca83cb067e594452f439795ee5b8c557861913c1088e0d187eb0faa20bc11189b307ae0e5cb7183e9155a18944ee43e98c16183c4eb43d78cf600e401e87c70d2a18341e585a30ad21f044ca9651067e2972111c1a3007a00e4a3e84a5093103860d18a7501c2088c24c40e194ea0d6c4da89b311e245e41eb8a1901c20fa454843d787ae5b9c56e43d792f60f5c112833f0f9e0f7492c40e181c208a456e93d114b10fa64bd83e889334bd40d1435b8346268c8b5835b093229d411192f48933268c8b584990346135c31992f489af268c8b5803d007251f424c851d03461fac038801502b6155c29f803d007251f4038801502b6135c2aa4557834600f44d1916b0076259c1c2906720aa1b84347906c8aab00f401c947d0346084c06d86970401135e01e803928fa068c20284a5109d0d6e1ad8499007a00e4a3e89a322d6135c28ec1a300e201bc0398075234a129428e453f8a7e2bac32389f88a7f18fc32c89fc8a3b068c3f5884b24ce14743a68acc894b1294575863915cd14760d187eb250a4bec427926713fe101454e829f2b31135e24c8037007a01d400c803928fa1d64a7f849d2a82135c01e803928fa2bac573860b1555135e0d187eb134645ac2528413109d129631f864b15ed126601e803928fa268c8b581a3006e29dc8bb8a712a8229bc53e860b14f1120e2238a2486b729d41ad83e992ea28621adc9a306b61f3c3e383e915b90d6e0d187eb135a24744d1919506b629641f48add276e2a444f383cb0826584cb17857f13ee1d34191918715750fa68ca897b07af296454883d713cd0d6e4d488f1044a0cfc1ad83e913b511de39986ac87db0fb44e3444f92ea288220ac55115090f5e52c83f315210ee602191ea85e700ec01e87df0e661ac20d1c2f303462c1c1dc8ab907ae5b8c59943d785e6068c3068b1887730bcc0d18b070c162c621d1c67b1879068e0d1843305550e5e581860f13d1068e0d189fb13fa1834501886527ea182c4fa437d838606ec82743799fbe06fc7e1431387a65a92188c7a50f66168a0d1c1a30faa00f401c81b9002a004c0cd930b06171f042d141a3862621940d18a97154208363068a9483470c4c038806f0372083401e803928fa005400981a30616102c188818f0c7641ec42a907c8623005403881b902b22b9c53c8147062221548254329a0f64c4c825430b80e201bc0dc820d002a056401c803706150c4e3f98763106e475c42e840506250c2e4f08a7d06162baa189c07100de06e41068015007a00e4a3e815906520c4c54993ab14d90ca6038806f0372083400a815915ce4eac53c4313807a00e4a3e81b90cd2005400981a30c660c4c19483811d821d0c50f860b14250ca60c7807100de06e410693f51cba4e4450f860d144d0c4e0c782a9079e0a4418993f5002a004c0dc81a300e201bc1068039006e0ffcb95870925d10c4e3ea803d0072168c2b485a509ae275c3078aae862319049e3430d8f921bda179c2f315aa276c3078ad28617051c87f42f385e61854179860913c10bce4ee862115ed0b861b0884285672b8c583861513d90abe3e992b0855b1d1416e426b87e6279a126ca9903122a82125ca8103122a12070c3f501c108a61f889e684472b4c31c8ad48427084c55e863f1589084e321865515d506365358a5f0c7229720c4c7d908ed038614a874328b5011602680490e4a1c64190403f807e1cdc01f90690e660384109906b008a415c0c6803f0e6645b482a81891f0a13bc50a8ab5055e1a3c82c877720d9084e0229057031a00fc399916d20aa06247c2906909821df43ba96a320b241b483382af0d1e288a0c6c739007d062601f873900824a647e240e1a0ce035625f96a2807f01047e2804520ae41a472c8e57007e03e407d80e1061a0c4c06a872721361e2a070c0411f8a00fc07d80f900f2011482b906904be1b14361878a807f01047e2804520ae41a472c8e57007e0384185821b04b241a4022905703121b0c72c80411f8a00fc070853f0a5e09ec3c54189a0d2011482b803f1cb201047e280e11cae1cec18540e181c2009401180970132477caf8849e807f01047e2804520ae41a401f8e591cae0c3418183110626560418590650e4e037c269909b08ba1e2c2a784c121461274363825504ae1d6c0c489c301064ccc0bf904e831341a40c48a73137e107c24c8135151d0626020803f008e14743a688fb136e212c3f589bd010617dc9994135832a0d34ada40c1805e01047ff40a3a3324bbc12c405d906a20e41fe40518b1e165c3e1401d8c1a2e52008c01d002238f4051803701ce1ec43d492a5041e08247a281772ebe24fc411878100a100760088e3d01ce3d140088e3d01ce2242008c01101ce3d1402e801d2ebd02ae6be952d2a6d017600880a300ba0004232871d0f7a1c343d485030b464c84a038536813f0b2c201405d8496004202cc3c103410146a2a8dff01da3b9a00ec01101ce4a92008c0a30002) (ReplayFast.packedGroup 6 0x8940708a09145a20ec01b803b1392100c7d041a384d608dc0d18a2114160fb434a89a322d6489450641a3846e068c15782e12276268c8b5922515010abe038806f00e601d4b96828f0e9e04a4417807100de01cc03a869512c226ac6ba82af014a13ac8ba89cc855f1a544d1916b244a26ac46c8129051e1cb415b822514a108de135812909d2038403282af046e0fac504423784d604a42748065055e1cb43a7823714422a6414783d909ad08de135812909d20194157872d0f8e08dc50783d3121108de3e3884d046e0fbc4ea42378f8e213434a89a322d64894536406580ca0054009801905e608da157c12901c20abc31789c8855f0d14b8883910fae00e401d918f079604a41578a2113ca267c05287932bc10abe20b874f068a5c441c887d7007200ec8c783cb107204a439681a30f8e24042bf9263064e1fa450c8a25279a286a135c039007609ac3eb82af07e2463a157c26b007a4acc39c81290e5a068c07082af072e28cc54c874f082e1f1c93187eb14d90e5e01e92b302521cb407088e10426290cac48a2e855f1f5c41d8039007600f41e5965106ea1f040a2881b0b420f4c548426b82521cb40d1826b055e0e5c25283d31265129639c84a50796516c14c83e114a512960d18397055e1d3c13581290e5a498c3f487eb14ee00e401e947d14e90e5e3e387cb05c109ae0708b10831b1fa431f8b5e8253068c070818d025209341358a3514ae284c20b8aa905e62acc39480e1146a1d3c01b803b25ee2a3414c82dd07c20c8c2a88a6e84d7147c51d826a855f0384720426b849a038401d803d055e1ca41cb8a3915ae1ab413586d115b648744db927711ba29d21cbc07100de01cc03a82f3072d0abe1578a5f0c1a2972157c03700761f2c25282af136621cc2c083cb2bbe30c2252c037007a550401c87e90fce1294a3e8ad50c1a2b4a252c01900ea1274577820d8ea653fa094c18d01c200ec01e824d26ee083451a8ab31426105c3e3872902520f2c1f88933151904a64f3812907a62a32106c03b007a09349bb883b006e147c10686ab2bbe58740a2420d87960fc410686fb0de61ca454c93bf15010836070820d094a0a4c720451f943a183450f421385261c020c6c1a3031a084c17987d701c200e401d851f231e0d141e597110722155451a8ab3064e105c2bf45558e6e20ec01c803d028a206c2ce451f841a1cbc1ec8291094b4be425244d7884220f2252c0e1006e00f451a88e12a8220f43a68a3687d7290c5198a2f0f8e593a1ebc3d9107908361068a9684271f5c554855715ae1f1c0708a3907ca0c9c20b884d0afe2a441c883452e2106360d180e1031a28e452c874f07d60c9c2a88a74831b212407082f3042628b4530874f07ca105c0c688e50d29084e17980e10f960fac1098a4324e208944d488f1265228ba109c7cb05e6084c1adc8db1565084e3a78039006e00f4aa0913b134645aca3e82132df90b8652c82f314c10abe0708037007a581c9018a350e9a550451b426b807600f436e424d8e6e1ce4509424b807a21442238b1c8347184c31689dc83130cfc1d140e192ea0382094c03900761aac1ba8323072215fa070c4a5025203840c487cd0f92068c126826b07ad068e09482af0346092c3eb80e10afa01c403a96730e9a1d1c1eb84d715922c7443586e10fea410c2fe881e855f0f2c1e789e704990626252812903460d6c1a2890703120f8c1e789d4831312941ad833d02520d1428f818901c2068c17082af0fd659cc9018a99136619ec8c68a9485c30cf409483450a3e03840d1874d0e8e0b842b5855514ee29c48218a8285c30d141708a9c8aab068c3f5833d02520d1428f80e10f4615b417081a30e8e2bfa170c7b50fae21ac39a86e105c2442228fc51f01c2068c5428aa115ea0f3cb39856b0e9a1d1c5798acf20862caa1adc1a3094a147c09487d72ca20abc3f583cb01c20d6c4f4818904d627944ea867b05223b2c2b689dc86b7068c25281292e220e443eb96510796147c15784130fd600dc01e855506b65504567874d1e26480a2abc03b007a1cf4358455583460384094971107221f5cb2883cb055e155c13585550c562a322abc41324da47522aac1a30826155c37e85548aaf038454a8609152d15560d187eb01c200dc01e82912ce63b2c3a6856d2a822b02157c2af01c1147e2aa83e50e5e04a43eb80e10afa068c00a801914f21fac20995f72c5e147c54a874d15fe20e41a28ac10d061fd43e190430af5155630980e08a7f010ca8244a581c21294513851d8c262872252c12904d6283c5068a1d068603840c48a210f9a068c20987eb0ada1e8c1e889c6825304a40708975143e182450e42af93a6188453e4129855e12941ee8129044a03843e6867b00e201cc1cf851d13a504a611282a901c200e401d812910d630e228ec0e1034620bc01c803b007a1fac1c988f5204a160c87844a581c229743048a5e889f1fdc2fe42af807a0abc4288a60855f129422780e1007600f40c487d30d621cf41578a130c52289a252c4a509ae01c403a807300de2bf407086091615135e0c483d6894b00f442884a515010abe01d803d055d0d6e0708ab70c5627a2070c07100de01cc03a80e106b6135c0c48afd2dc62acc3058b0a89af03841eb83e91616189c4f244a587ca068c209872f22761f2c4d4851f153e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a6228ec01324a2265c144855b0eae137458785432c5203e48df87a90f7a1ec42fb8f3d0bad146e92889970512156c39b875709ba576c28180ff08ca000490d9633067513ae0098759234e1fd43708fc127ee45b43eb86a889af150429c872689ab0ffc20183b506f71f5c1bd44a58b7a4b32241c17302ae05742e7939488ef1d34321856f09b2037e2d886790a35005639b820d088e1a0c415893b27a60054b6f91d927b9025e87580e301be159c04b87592a99107628784910cb618dc61144158026532a1f6c38117a501460bd80510b690fae1f083e51685002e44b8935018e002c24543e984da0baca8f43cf82f2491a1d4c1dd02ad0d6e29780de827f16540bd84c90bfa2054404881d2a1e04fc9bd857711910cf623680b7059e5272159c0470bce1784a66426b81b61d94216923a8497200c40786c0842305ec2c785b4828b15d40cd41298fee1f54b9440e180261eec945923e81bb009401481a0814b435c22190be80eb03ec3534073896611a2038c96d0fae5b52037c1e7245501960b3814a807b004c083919f126d00ee39986eb26d100e60b585ab039217b46868984806f004c0258d5280330694a434017870a51a200ac7370ea6158c371878680270064070803b007a005400980371485004e00980e1002a28cc5178343002e02941e987290f8e0ea413589c8802f004c07080151466101c5174015802e004c01c8a0f06b6005200bc01506b600e400a801301c2005c03982ab2376096450684350cc619942418a1b0ea2285a01cc013007210242078a6c80730fa407082a92ec20c9c05283e5002600e454c857f14da01cc070801704b2005400982ab10d246ec21a81f5220643f201cc3e9051e0c9c05283e501c2005c03980390d2a096454083ed049500e600c89a3135a465448e83a708920cf41c89710806f1ccc9bb4015803204a401b84e9002a01945924037825200643eb807100de01cc03a8ab90aae2ca400ac0a5002604a455280e1149a56745444013814a04a47b08b65042200643eb80390076463c1f880e100e201bc03980750026272c19389c6802700643eb80390076463c1f88211056601c400a815700de081400980e101ba00dc1e78a09055605141d9873721fe26bc51a81bb24b50f3e10880190fae00e401d918f07e201bc038820500e6038400b8259006e0c9c2418a0d04920aac7c890190766069483942b381c227cc19389f0842301c400a8b6502ae006403787d7007200ec8c782050026038406e83f12ec2029401b807300ea0acc4e989c513c23e4c80d8fd1208a021c07489cb081e429c30f91bd01860842159c01900de01c43eb80390076463c10280e107e25d8400a801303360faa126cfbd20560bd481740a580321f5c9ea812901c200e401b803b166629241268ab705660f3c8c783f1144e27a4398828f064e0294aec8dd31bae235426a8acf082a1fcc9e44415a7aa093455b8019079e1f5c01c803b231e0fc451389e9014a03845248327056601c40378037040a3e4a1e7d3d515420acc01b803b082a0f2c1e782d9144d105620a93d515422a1403980e1002e096452483ed088e2caa20ad3d501c229240948b33064e0d6c51342b385664f540948b3306b71ce40a242b381c25d82126d3d502522ccc39b8145a7aa21a40a242258e162172109c7250a0d006610993d50032299c41680e1145a04a4535803d10a221a43708a61028a29943e387370e721ddc3a58a5714160a3c19383e52bc22584275912484274f5400c821301c228b40948a6b10d2051439c976114160c9c89742138252006453580e1145a4f5401d803d0da2084c5308869028a1ce4bb08a0b064e5c1a109c03b007a11da00cd3d50252038401e885100322ccc5248b2110d21f3c0a28739144e414411283dd11ae23c49948a84803304a400c82b3007a21441098ad70c262bea109c24d01c2084c9ea8869028a1ce41ad851d14310d6e1f087cb20a2089431488d711e24ca453a424da7aa21a40a287370f9600f442880e1049a0d6c51a4019807a00e4a3e87d510a204a4070807100de005c00c807300ea09641cf84470942105420e8a8912362ca220ec07327aa21a43f981451cf61ce4368807301c2005c12c803d10a212943e2824b083a2a02252c07301c2005c12c8a0d083a120a20ac07301c2005c12c8447007a21449ea8129007629345218a2f148a21a487381450e7228221f7c8410e860fe21f6c2931da90fae01c80371e350e5e3e792ea85e710d41554237a03606cc7c94229834a421a094c129046e105c114828f0e9e0c9c1799649136e238c17b8397137624746fc82b6872f091c2238b2b04922a12179c1290fd62a143f387eb04520aa4070873510d64ee454142e1864e105c8c49648845308a409482b7144e1aac39c8323028a516c3c0878505c20a6455042e1856e08dc3a7812901c200e400b803b00e610841708a6706ea09645428391088e1fac47e8b2a85c308dc14984210e9e04a41a083cd130e262448687e50fce238c4b98b2a856f1cd4157c7d1108d08a611b874f02520f2c9ea8a270e7208a414993bf150908a611b83cb0e9e04a401b803b15420a6411482dd14ce0c8c20a426b831628fa11bc0e100e201bc0398075139629043078a3e842718a451c41a38842084a094c03d10a208dc135812901c2068c5168a091486) (ReplayFast.packedGroup 6 0x27de31c8bca933b27dc1a2899d10d62e724fbc345172a2e5c1a2899d173a18245c993f50c162e3a4fac46f005926761a28b97068a0072204c34508122decb00834508122dec4ce87b508262e7caa58b95172e18344328b9c881310244fa8407170a27ce3068b8288131ed44ce89f308122194aa549f5880e2e2a204c40708122d6a4f9c407081a2e324cec99d0816101c59b499d868a2ce42088b7a91bf06dc7cf47978352408a1ecc3d905221cbc3cb83a68e8318e497a87eb0e8226ca46cc86911bd1486244899d2d52148201ec7f500791056421920487af05f4082841481c31efc07042f985220f5a15ac8d911c61e6c15a935305f127c6397969293df045498b40138092004a11ec2170479121e08884b7090d27b638b87210a8d1a8e38e87150a8d1236289950b271e1232265c101098e5352181c30322090c1610a8305009a132c351916d2d02210ca56457f8b5a0434a7443cd82fe17f21a0c341079a1f2c2bf49e9843a09724f3c41b1719279667b81471b29278686c84f31f3527667ed909f05da42aa4dfc84913b226fc62749dd979a192c5e949db990a192c64549d993b218e431f8c4693b3315c31a8c4c93af07e40fe80db0ccd271e1a089c693ab346431a8d2093a7069480f40f981f2020a4e8c187167e59ec6004187830e38645cb4187830e063c5e949bd934e26f46138d9b0c9a369a4e6c6a30489272e4e58f7d03523e2a4e5c1ad0366404a4e4c5f30ae21fdc02994ab2dc21764330970a938f0cfc66849c5809a09fc041434f8d821f0c1a781a0938706c481049bf8c9631224dec9bd2c8e307a4dec6532cc126be7cb90c10362407a4d5c7f72dc1269e4d386470c8218ec6c949a7934e308c31a8c1c934f18fc31c8c18871b1fac1c649a18c8a19046b3499f8c923044613863d1839192657686470c8618fc60445398c9214e24cad0d50d1e432a248c4910c72191c6054993a96252cc0d048c3810201f42fe4539918628446d3430f861e43ac393451d8a3a14e4b3c498f8f960f54b1e4989868e08fa4c1cc5113062d4a4c3c7c30b36119400049838c1e31624c0d70f0fae01f414194af23b525d603b839e91f3104419f88310ade051c4ca88f9071d25ce12c827d04fe20824b8c3e505224d02145c28505160dea4b7c63f0c7236424b6c63f0c96369223dc4cb08b611ea4b3c2952d4d2586a4e951c92bb03dca3f48fd8702351427483ed0c5e23f2243c167090d1f4e2098f1325e90fee1e393850f7e0d3446d435f87aa0d7a062d4d109de4daa004c6810fa61f0a003c26726b62254062800700120fea4acc17b0b2a534a4abc1dd2b4d25560f19282929307f44ac81fa928b0a041bb44778d9e253c940848908ed1b3e30686ce9287130429795508d9f26e431c92390d9e4f544dc86390e9a213c4b387e912851b3e9ea8639137224fc4b38d00807b1f44370893b27a61b3c884881f099a060401e494399d2410c66e493f8e8e566a49bc2792bd924ce0c58bbc92471584a0a491b89ba4f9c07c84970a8d1e6e418879a921f1fcc411490d85060e7a484c99d241a45da3d1c4270f451cfe39f829907e2573411d91ed28dd064608881bd032105ce1c3931a80e305cc0ed8070920f097c13080810056127a47ec38106a63692009c01325350cae009832a91eb004c9e748e5802631e2470c01322c521de009887691bf004cb7748dd80265afa3f1c0130fc5236e00992e48543004c15045018026140246bc013198523560099556833f004c0cf48cd8026325a465c013233d2326009928e918f004c93c48c58026464a460c01325c5226600993329123004c879488f802643d2443c01321d9220e009920e90ff004c54d486f802625ba431c013251521360098d169097004c91048438026484a420c013245120f6009920a8fdf004c8e347e5802646fa016c0130059020e00980828fb320e40ce47cd80261ce49d147c58e6608fa3d1c2490ec51e4e3aa960c8efb1ef48bd80008eeb20dcb2d476580261eec1a6834b05324b923b1c6bb241a587a3adc25f258e09fc41347418cf61f3c19f899482bf1ef43d987b90f56057a39dc013099a49f2395cfe1038e414a380c1650291154e28a86750392154c8b994c6807312dc01c44eb89d64dc22dac17b0b691bf602388868df70d1462143ad8fd20eb237bc7392cd91b8e39c96828c531d5c314413fae9e04fa108c7b904211b7641c92ae8db71ca4ac443538c1e0d4a248c84909210ba620982e88db303dc79646c782e25422362c41f121d1ac6341971c86b703ec1ad44bd895212f2356c2652a3d1aae342895c8d5303a4b6d46a78fae4aea350c7d7253d0dde3eb8376807f010c01f46978fae1a8232ac17902f6209a315d55d198d18a626e90048c3b1d5caa446058fae4ea2300c8312be917be01a94a48bd7004c26882891535179e1b896d68b4b074496e458f858e55aa2c1c1c902c604342d7800b285500e633b803888eb435c87281cd1fc10fae1f383ea86bf21cc8bc834125ce1bec1d342358fee4bf2110c73f0fbe11d48c08221046a0d7cb5d801308ea15d491492130162142a2bfc7e92b29155e2b885568adb15c42f994ee8ad7162c08681632619155e027804b0be615563fb85d88a8319e486e4539a4a2265c2ad873709ba1d5c34286830002537423285472a824f9ca2e851f8662)) (q (ReplayFast.packedGroup 6 0xb2567d4070d812b360da81a920f12b26aee8b4707ca2e72563c21b04b12b163a88c908f2f1e5c83f44e3918e4c92046c049272602342714ac3836606d47c44ac1834a069c7d74abf8e8a0b7a55ec70b2d352aee1898ab9a66e0f8c617443f887e448a55bc1bb2119216642c8726952b2a543178a950c32308255ac3071b5d237e46f90c8944328848594ab38d465baa535c13b022e29aa557d07f20a606f486b4aad8b2e29e2555c7d706d62082554d0310b164492553c2cb2b912a9637480829543580c1ff4a9d827652ac01091ad151d294e3508a529537187c3048c2090530084414400782ca001a109c71304252a661a296c4905320a40fd4a97835e06dc7c34a95980e186c60249e9a34e27a41bd4a9387a20f9c1f18c3a95231c3438e8502951f1c3438e850a931326248ed4a8d87d62d5c1ee8b7693eb210c4fa8462931326241ba4a8b87660ffa1aac8fd07020d545e9468d8e3e1a32530c8370d822984af144e38f7e1ef42714a8991aa476a036c06d00d217f2542d1db06ea1efc16a4007870e001a541c021016d2a060bd9362931b0d1c1bd42cd859a2632504d1c92bc51c263848a092c36403253fc3e1173929f66aa8dca94f301441b28a5291fb0d4c47e4a77850203e253ace85035e3972351c8ed0d4529ceb4c90c094e32cf459f860d168129be05880b32a6529b61b882dc828b023c0a24467a916119c4434a6ba2a658141fe4a13942652aa167c2bd059e1c9a533c70d0e3e0b7a532c17b23ca4dd40284a618862066a52fc08f022a068205bd533016d297638892ce94b71c2cb334a5994b206d40db8f7894b33e540d9901c94af20dcaf14a558986128a169c2bf05a5294e0bd91ee94a3023ca5040e58e8a142204cc09901c92936a608200949342bc22190d2948b0ba45fb840d17f90b5616a952088c700b44208462948705d4a604a4187761f0a4c1d41d2ed2260a3bed00b203e071c7dc468f8f521df2185c7ad0615138e092883c894306f483c437d8a8a138c250432986520df47e481c7208112d61d787c2806700cc34784b527f126564ca9094947f013413d80828e571cac86b4a0d941a176251dc713053a0a549704a39806250e2062c4b101892236451888d299d03e602480f8946f0134041485d90ba19aa51ac38707311a7e0df869e946708c41bd46318bfe18c2518d07f1fc206ec8294a2f847e0dea516c281050e0dea513c3852635289638787210a11288e3b096e5260128868648445217d287e27e949a9437013c25f8082814f029ca6349d5821a05324d3d261093a264622f85a282b353dc0ac487185d60bc47dd482982ea056a21dc60d0c4e2f6a213c7372d8d00fe01f8e930cea3a62171c63f0c6a2f6a065c98526324de201fd457007d032601a9240807f20a44ea8a1b1322269c41b87b90e421c5c38787a70f161b84378803f137a14e42a18923092e4b0c3f2403f93aa1c5c4148a1b13221c3c3c586f10dc220644d3857d084e1ee439087a71eb63bb478284b701e609cc0b680c902e205dc01f8e591c6a1684018849700c6150c1718a7e81933bb4782827301e620dc39087171072032c0418cb501ee37ac2a48e13005e021c251804110e229fc5688513292203240dc82e505e210ec79449918f5e1c8438b87a702061e04412817d0fde21bc223804b0092013c2a48a7f149626447ad8f651cb21ad42d68af0934f109c33a8829084e287c4d386791eb5287e390870f106a53824d3c17f29a520a621388291266479c4d389330f721ebcb9087210e2e1c3c3d38a1f143a1e2c2e986e111c21afc24f92cb251a20d429b4a1f8e2e1c3c3c587b90f5e134426285d2943b1c5c38788170f15286e38b870f13aa205c50cd3db0f1527564148426934f1c8438b854901ee083c499c7b90f5e05c40bf85d6905319d47b4449b8c765c12213cf510f721ebc4d389330092076421388291495109e4d3893303a639cc0ec81df1e4a3d4441b8721247a109c24d840719ea062c5c6449b9ea2109c72988370f7220e466a89d507160e1424d8ecf258e3c02213c8390c722864667842718e5286620f842118d924ce4d38f510e421c5c41c8549143207440ed8e731e4a286c499863919b2107c6854933906e20e46b689331a1d286e4d38a1903b63c947a88837107218dc3218d21080e33d250cc7b90f5e3d4439087170a92292cb9088298bba175c26188290c6e190c41b8cf51072348438b870f080e3d5c7928817086e1e2c199887e90533d4452587af106a286441486392dc2187c6ad4a19934e20dc41c8d6d1a1e28644998e72943320dc66f88391a1e07542038f24934f3d4441b87b90f5e1c8438b89a71436175c729817f28f6152470684910392286250dc17102ae046c739947b1ea220dc39087170a92383424881c3143310746084a17906e19aa50ac4b108a60312509c36500a128462899497271e12f2507c1db25b90d9e3eb83670f8501c60ed8ca700e128360f485d294173f5483c81bb209128260d381ab1ef11c26384901c86fb0ca40e081bd1f85001e176800686f328241be837894133f2482081c920f9281e178838b000d280e0ef931c94033dcc7de81a51f99160e25585110b0527fe4ff84f109da3eca4ffd15f09e63ed242dc85b03c621724fecfef0a26449a4fdd1650a2a144480049f9843e2242114c2291f51) (q (ReplayFast.packedGroup 6 0x18341aa8bcb07560f841f282a70e6e189c3068839015610ec1718b4f16de1f543f4829925220e942028bb5248a1d344db89b511f6252c06f8bd70ec6091c5c187a30f2210b43ac833125e24e4c18d40dfab9a20e43fa820d0ea61a8450484810ad2134c06f43ab8d160b54153847706aa0eac15382d5107202ac5ec83e307be06dc62a8cb905320b0433390e11f3a19e486e876d09fd138eae681ef252111de87286670a360d521d5c60f17da0b54153904d0ade183c0558355275a2f941d58b770e822e2a1d5c3a517760eac20284172b521e421d5c4d90fd215bc367887508ee181c5f481850fea138a1d2c3450faa20e4213954f058211bc23988c92a2618a2160c739084e553caed846f08e60b0414d88d50d2246d216ac96f074a367a153c2a707560b5468f860f17350b561d582d50c0619cc862460387560b54301468b9b22183c5e74603a18e199c1aa855b218a19e486142d587560a9c4e382d5074b18d458a42d5854e0f445ec83ab054e0f445f689c70ade0c4c3eb83d1209a10343f4884f136e26d405583552bba460c3a28be50cf62fec0588b8b06860eb457083a50c061a2c26e8757084e11bc23988d50d22167c8da87b905a91a4609b8139005a2d74939468b8cf61fa48268667177611dc3a68be912b60834370868b0d2249848b04bfb8fd2576c9788bbb08ee2fa4223820d24c24dc4b0c49c787a22f3a325c67321c50a9e1d5860d0c4e2e54313860d17b61834153840d07a6189c306863f248a02ac1aa89b3275a21cc34a8bd48757271cb2e864b1b320eac693464b9222192c5fd49119802369a325d65d0c96363c055835517fa18cc4de8539161e4eb406d8da11222322a5fec40d248a26cc439869517d74eb46d0464b8c362f3430d8613081a192c92289b322f221cc1ec869517d6564c61f4beb86aa2bc69d68bdc938f59748268beb1a2a34a46938ca51a362bc43f4856f0f96184c68893ad1a4619ec34a89a9138e2b825f5cbeb1b320eae6d28db70c960eaa5f5cbeb0c362ff4600c61b17c52ff65e6834116e12fe643c89a297d72fac65b496387a62fe21d5c96307562f825fdcd1b0c362e5a5fcc3d117c12fde1f383d3172d2fc65e68b71172e0d045f14beb9b1e0d046d347dd8fba34a25e2cfdf038e413a5e0c0fb2d652dd63b68b74977f1ce49114bbd8e221c643c64033800200cc2f78eae85ff1d5c2ad82ff132d2ece94c80b908da024c2a44bb1ad6a54e457e4babac9a2f8a519c34714652e8627f878c973700745ce46199aa218646d34b99882e3c4cb244b93a0423e740d2907c97232e4458fcb1f05d60bc47b84b1f963e3dd25c8c871034a2e3e5c782eb05e23f2a5c7cfcf05da420a438c871205a0bb47df46018a121db439344ed800213cc2768de4856b180415a409781f6025a578caf11a0d2de63aa8e3e96eb1de43934547899a554a17fc2ff0a8d2dce93d91a096db0124027854496d30ccc19a808296bb0cdc19c808296b71f2c6574b59901a2c925aac201076607ea595d3d516552d4e3a986e10f152d2e4cb8817168f1cdcb1f497d89d61c444be4b438736020a5a0c04b03f51f4e1c987d2967b00042328a9096770e1c66b485f90be142225ac05d096a0ff242fc4df2bcd0c263fd885e85fb0bf418487269673405c17582f11fd512a64568984891b12ac2464229845240c2247c4530952123a10ec21d12e52cde26e9096966b261400588ae96672fe43218bfc965f4b748144b2996762ef43238bb68cb7046c98b46518cb62edc3288bd28cb718ec3228bb4892318ec3238bda883b107432d849118211d963df876496271eb45894af7a58e2bda569c19515a5268632389a0924702740d044eb8eae248a01ec73500790f3e02684ea822f045c1e7479d87a61e72286c1630a191a8e3518b288d1b1c5434649d582c62752108c7b30421233641c88cc91d359ac4744a9b9536309460f861318292a6e54d8c130c1a305a596c683093d126e32d849109352cae2f980aa8b7b07e42de81fe959f448c82d83852231241e361890687eb20d41fa8ace8c43183c31286211a712ca638e87150a912b3e56781a0964f3e040d9900a964b20e41da88f50f852c8e1788b219ede06cc7dc4637964218dc5de8639176918de31b864317b52c865f18bb70c9e2f4a052c0a521652c7e1768fa4963b3e9c58dc2f51f452c663ea8820911b03c44464b1592de36b2425c725043e212a589c7bb0f7e29e2588cdb30c36368a585d03d03524242188d4a708ae0c42584c2d1237201e411f4b07a17611148634a49949242ea581c6850d061c7438a96ec95b73a5c4fb8e992725278656d89e09603189c3078c8c93ef41f40d68f9c93bb4fec0fd42e393ba2f8c1718bd093bb277417189f695ff431c0d7907c959b2bfc56681af20192bfe566901c95fb41f40d4902095f72a4453c870f0e42140a57bd37104c20d1c1bb4af5822a4fa41a281a095e72bcc7c381b320192bce0d681a91ef12bc668d86171a4d2b0e0d48ac295df3e1c7c081bf1f392186430962c95db142c392821f108527ee4fd900322c92bae1ff83fd05a20dea56bcad720452ba607680f31fdd2b9e82990e503923f82571c30f14d10fbe1f783fc95bb4e5c0fd4adb89e213b47cc4a1382f6284a11ec23d0e4d290642b8a4095af06d48644ad58012571a569c1970696) (ReplayFast.packedGroup 6 0x2f8c3f489e3064606e45f080f916d22d44b208b630e5e59f4147874f056b105c4db8b5f0f2a0ad237cc33717a61be44c9cbc31053184c381d3d517c11be60c28337179a2f4c2b78be30fd20b8c4f1801f064606e42fd85f916ba2da45a88b632cfa0a3c3a78417136e26cc90a860727aa1be4381964105691f3629c8afc866f4f543e640f9866e2d7407c8b408f9b02ac3e6801f187217ec2fc882913265c0407f89c311c22d7492895c893874974a1a49938bf217ec3c28b6d16ba56cc1aa48298bf217ec3e6801f187214e44c9882913ed1f36055801f0bf617e44e187cd2ad603fc9ac925d16b9270e2fc85fb003e30e429c89932c82431c54595bd14862da4b5b499396ba2c5c4bec61b15f1256eab587cdabb60d523ced07b13a63e5a39ac3fd07fe0d1c119837a83ff52fc0ff401f803e168e9ea80aa8a2f10dcb1c43f5811e0fd4a9c430b9386431a00fcc390bf61f5400f830b106a21ac39a90e50a723a743ab897d0f122384402804915b90d0657f85a315f90c2e61c85170682145c61c801f0f3a0c2c57e89f7297e27723cec517105630e400f85391d3a1d5c4be8b4b12fe5c0228bcc390bbe206c40b851717c62f341718be117a629243f4856f080a213c4da861712962ea42d88b4709022edc106848917bd145e61c801f0f3a145c57f479d900230e400f851715fa3a642d1ce971559145e60e853882471a545ee401f9872048c00f886b0681007e0918c39003e0d0617190e4803f048c61c881b003e59041718a491516431a00fc8010bf6205c40d812317c22f344f18be3030a17e461c8341172e20e40ca819711ea0b8c52483b30776014400f434186821e744ad41238bf217ec61c812310d60adc9fa85170de208bc4be88e113260eccade45178e6a0adc435878f0f121d5c3ac8bc10a2e290c21b82008a2f290c5aa4123824630e41aa830b932e08be29c90e4824730e440d88171002048cb20822f06aa2d1c29c90c6845f1f542fc85fb15160ffc20195bd1072065c47a8b2514f221045198a4301062d5406992990a725ad2091c8010bf6205c40d87d50bf230e4091830b107206540cb95a3003e29940b0851711e9007e39c829905be568c3ea86a706aa2d1c9d680b3134e007c041822f13e90c2e06e830b27d204540d0801b011e1f32185ca590d1e023c52881a10b461b04a7d8a1c82471ce440b881b06160ff4091811506e2068404d808f05b90c2e61c83b306aa29245a385388247205c40d87d50bf230e406e83fd2b22048c23c8b470a725ad42928aea82471a3c1fe937d0e720c2c2d18aeb06f61ee4a5081232d6a0afc00d88db0a71310e16f874506a920a694c882927e530fe3ea85fb1056111c3fa821d06e5270e4e18f9c987b14e44fb4a4d949a07fa619d1391866419261dc81b103a55849ed878e94cf1f045334c39a7b63d14ab09197186e4f8c68e83548d633c0c7088eeb1cae001c3584c37977a205c6064c33870e443a618cffb22724484832910f000f03ac0034c2f85e20bd487d400d8e2a00342a647118e221c643c34c2b9a4e30a630d8d1a984f1c5c3908548984b1f5c8ed8c238f6a208260fd08b206a06947d64c1d96960d5260cc495249d264693f84971321305e5c895d496332c644614c15a0f206fc8244a939526434a601cc0320f6072c82041c39faa070c83c4a6791920f2216cca6706ce0b624c3c7a90f7e1ef44c34c1384e609d48984a8f800211945474c05980a438a607c2172e6d2d86044808b1eed0df61be8b612af5303638887190f150df63ab85492af61b841be4c0b81de03ac7ba4c09a1724342409c81329e9301e389871b0f153016872867721bd300e0df81c52095010602380411fb11c061c28700814f021c0534c01984a186c60f4bfd90824af40164bfb8f961d3c5af49db93b6324a5cdcbe12a5e2f4a5b0c4c50a89195ea9c8a588ab319246cd8c270cae35ca0c5cda51b32349c67d818b0ab124464888db696873e540d6907888ff54d46a796571b0511f623f847d0102520a19ec10706792c560808b1508d90cf619e82cf162b49d427f4a93a0fa06f482749d99526276433c8fdd05da4282583c4d916c12b263d387af10492a4e85586792159282640587ff0f85271e080935892e3434433c90ce92df5b049f948478e260c6a06fc0df0f521c3442387bd0f7e1edc3d88987015525b63f487eb19cd037e15b80de92bf1cbc4b8495b96e256445ee43d9881a49144d9917910e60f6247dc39d16851d8e5498ac88e830e741cd86028d2357e41bb468b8f561ecc40f464b91c2207a237cb07215d0e961d2846e8c0715942b180828a8301fc9a4451b852e00b223bc27524a911ce871867921bd11be2a090e087f7192c87243a58ce619d486d42c184665c3a153c83905321ce43b283fb03de4a8206fc35501be0a9c16083a5075718ccad98538874b0a9c06f83a4858320e414c954f0a72199c86340df81be0a9c1aa80ab075620e41f283e107ce2d445e98be316e22f3417187e9058257342b78bb7030a13644af96f487570d5405588391b3236946db8be10ade25b43f483e307be06bc62d8cbf05824a444d2840505ab13644af968a81bf0a9c06f82d50c4e0b8c1d242d581be0a9c16a83a5a18e199c3ab883901560d543ea84272a9e486c2378473054a2324314884d294e261a06fc3ab0c4e)))) (q (q (ReplayFast.packedGroup 6 0x183c65c43efa4d207bc98243ed8e66563a1ecc6270c1e36b21d5c0b92d8602ea1d1c5db0f0d0cde57983b314550cbe3ab9299161e2eca195c67d0e961e6a153c417082631b20c4c7f1031109ae207874b25ad09561ef8cca83171f440c540dd8fae0372129c7f50dd2094c3ae422184aa1ba436540dd91f6208a022c417065d00f60228d25008a2d9400f8bb7179a01145cb803d17be0374155403d808a1d5411088670079088600f8be1003e0114434801501f103762198b630ea22e1200fd3d5008a2d9406e8d27003e01148dd82ab0cca10cc13540dd808a2d94022801f23760aac332843304d630a200fc045003e46ec15588690dc207bc0f184310446209c3eb87d527fe15ea036c137024901169ea804517a601b406e834517c22f8c5e687e90c262f0c1109641054e268c8b588792c920614ada8b62854f2f8434a8af10701088602280dd00da278c00f95cd25220fc40ea80de81bb01145f08bcd17c62e5c06e8b5105c60f6206ec045172e01b45f08bcd17c60b8c5e98963081a4914309861713662f0c5d488732306048a036c04517c22f8c5e687e916e20a9c06e806d04422d445f08b710f96100caff8b632c965952170c7b5104508863e5804517c62f343f4882f13c62eac5c2833f05c62f4c42786170c2615bc4da8ba9178623c41d1822117b90a9e0228be116e22f8c5e6818517a60a9c5a88bf922750a9e0228bcd01ba2f4c2b782e313c623d441c82a7030a2f8c14c954f160e2eda153c04507d903e65d4861717a503760228bf117c1011602280f901ba369cb7186151b0903e6022891081bb1864022c0dd07560fcc31783ab12da03741a288390c5a138cb2082e106560a7c09a842d2df256d4aa784d309c201140c280f91b3213e46d240f981f2186c6b49177054e1bac28042e187de0cdc17044e392da4a44271873f2b9a10140c281eb109e2c3c4d992150f920f9c15347c99b3236948c28d708ae715cc95e462d8c5e0eac06e86330a7258ec587862d252207acae6462f875603741aa83f387e60ada316cc4b137e24544ed44f98ade181c43a89b922ee4bd466d43aba7aa0eaa1fbc39312150eae06e962709f2100c1f783550c5a03e41d587e907ee0b861708c908c5b0cac09a842d2df24fbc022884289f3589c06e8839003e0a641aa80ab01f21fa427c8b17197e312c6d2856f0266553c6b8917709b226cc31692151922181c0c288dc8c5b2e641c98cfa89f303e43f488390c362be465b84f919160cac09a842d2b2e4e44b4a8843134a08548bb9181054d13e63e5874f082e498c3948bea87ef1cbc30d8cb717f6322a1f7cc5b0c36313a1edc75920e20382193c0ed2ace124a186d14b20ba16ac8a640dda7aa03720c5c3ef2a8504ce3d8898681bb037469381331a22184c68d4133ac8a03746948d271f8e04cc68a8d290d2a268c8b587dd248904ce69193ad0c5e341a06ec0dd031636da06ec0dd1b3633f4099830d1b0904ce06e83db026633f419389a91b361fc41a188331b6219ec3e388ed15c10c9e34a8db102674eb4bb740dd87b6007c4b680dd02660c9c7e3862d0f9213e46708d812b221d1c3f043278fae25b41ed84470dc21fd412388251f8e0e441938ce10c2633b2099cfc707ee03744b683db0c5a1f1c09986f9a75a0d52316d63d19f21d1c480962f19ee564461a43f781ba007c7e387d712da0f6c22386e10fea091c412839107ee0c9e1a196ad071903761ed80dd0df258f43168ce081bb25b41ed8fc701ba58f464f958c81bb1f2c19393ad01b9062e67d841f03151f86b398c408df31f245ad46118b0e40e227cc7c90f8e35fa193c7cb0f8e32f2049c0bb235a2c5427c87370126140a15ac29f0fc101b6b1395cd2c81007e9ea801f00da1994155843108660c9c15a8bcd176e2e145cb8b630ea22f7a193c2ab086621a4223820d29860c9c01588c30c210c9e2fc8573187d0ad6615826b81f209ac4d28b110c362b1467d426b99da322c6d187511ad101b69ea806d173601b45f08be3179a1fa400f8633037217ec2fc86f916a21cbc4a5866717a609ac5b1874f051e5904b3e83270569252e00f806d0bf61be45f08b510bf2278c5f18b970cce2f4c4f8861716c62ea45b48b4a91db15bc6d3406da7aa252c0368839003e0d5439b86670eae2d2caed862927e623b4a4e47959072294a036d3d51296007c333806d18720ffc3ca494b8df202aa3cacacd12b2109c1aa457b87fa2b321d6c759066238fa1a7c7b5272d0cde30d8794854f26cc30d8873066d03763178cac80db007c319806d17c6278c5e680dd172e23d43338bd313262f4c2b787570fd2177c2fd85f904d62d8cb3e89b512964f542d883550902486c31440dd80da2f8c5e68185081a2f4c1d68343170901b64ad834f1872007c0f7895b00da465c3338a8101ba0a9ca9c93d51456104c67d83f78c3633b2153c8f5032a20e43ab8739054e1d948e4846110225c9c4008b58869f361430a8da681bb007c4ad8a81232e07bc61c80dd2a723f1c51540dd81ba02ac41a87d1280e1d0c1fb8ec110021b042bd834e92b74f544ad426ba30e09ac0268b6892b7007c33386f912b630723cacc8b122a313a37cc01f0cce17e42fd8c1d16ba2c5c57c925d15610cde34a8da081f3363c30d8d98803f46ec61c801f066e2f341718bd30df2264c2fd85f927aa) (q (ReplayFast.packedGroup 6 0x372c74281b11c39128686084a12091006e011801b00420a6c46d467d8e721d54ae5810128150b363b782cc8c4b1dac3bb955c8c33452c33c91488b7b43242de9022892f2b0c7bd81ad201d1006081831e87f3550426e849705fd0fd63aa87570cd90fbe34780aa831730043078627184101767708e051df23b140038e4a80b3189457280591656062a02cc059031601740a89029031601643a18625048a0fd41f787f887eb54e43fb87d107ea4bfa1f7c62500b219f40c5405da7aa244402e818b00b218941f7883907f22b9449e43f9a7fe05e44e4812887df01741f7805908020fe430c440183160fbc312805927fe05e409489c9106a100455d8f1e8ebb165c3ca405d8c4a590c02e80590f2d01761f7818b0c4a01648ff93ff02f2017401094d90252272441c8401157643221f7c3ef0eba075c312915d00b240a21f7c18b0fee1d7402c880f106a0fbca0387d10d8257a2407c75d0c4a4574485818a8ff302ac2b894ee8f8303ac503475d8c4a2b943a1c18b0c4a01643cb867da7fe05e468981288c3319f430c46258c4a01640c587f70fa21cf659588228dcf10b4369c29f25110b863d682e08d7f32241e046b7a06a06a484541b78d6e06dc0da8f7e8d331a640d781b520291ade7d781b320711a6684681a92071189602c818b150e02aa2dec1a720fd147e8648f9f0362408a1dcc165077108961129128893f125437343af83523f221d5d0631ff244dc8868007223d0af659c912321fa0bd47f74225a24e3fbc8928a11210d07ce3898eda82831d5cabc878c813f3dd47d28f83000e3eaa034c4c102022c548d68753109d01761d593f502810166435818b044a1d0c0c5809f00b20af493583af14b2147c02e866103e64864435806907fa100c0ca8197076a0edc8e182c5093d147e0c58b2b00b20ebc0c582bd24d6296402e86610e861dec3c087850ede1fdc435882526ca1b4c50683fd2aba444447685052d790ebe0c582bd0cc21afa15ec86b00b20af43128af2857b016404f818b0cc21d0c3bd87810f0a1dbc029944f0fc254040fc83af0a3e29ac0bc82bc8a3f50c402e80530ef61e043b7883f0a3e0fe4b4883c92b161ed43df87c11626480434c85d901aa166a28fc331280e44121d7c05d151e218c882833107f10af61fe8b2b2bf2581202cc09f031619843a180ff075e147c143882f254a07e4ab596d922ba0af402c876f2ad603fc9ac82c70ef61e1440d87f7101e15b401d8a0d009e2c345488a6f0e42137c3e18ad32bc5147e435862510d61d0c0c58661075e027c3ae87430ef61e043b7818b0b7a07e456486d300a64e9456643af8a3e1fe204fc1e3013e07bc0c587e115e621ac33083fd16560eba04fc1ef0e86078c35b921910d605e404f8acc8d6f1d0c3bd87850ede1adc02e93a5167a2a9a35bc1f503de1d0c0f1818b0cc21cf456686b701fe1dec3c0876f0da62b24afc896f293a0af419883c7283520f610d960e84b71b0c12d474390d61d0a0a0d13d028201dca7247438e8620f243cc879257d1d0e3a189118316198448586bf8fee50849f4915d0ae21f54506859b104a1b8435f475d8eba242e2b680aa8ebb508408a93e914be15c43ea875d0b3523c608089608e871d0c41ec225031505463fb8053135605423a1c90b1072062c3308625015623f4478856d0be6155c48884030e8602c4426474388060a6439c818b0fee2bcc16e83af2c0a29ac3d6807d02f220943759366893f203c41e87430b9608321d7c839075e10b44888141227a00a4013899900fe01f412c8447093d24463fb85710faa166c09985909217062c1fe88f10c4a0896055822511eb014c2b64625831619840ee85011382515c05588fd0fee15c42b685f30bb205dc05f8625196a2892478c18b0fc22b3402988f10cc202ac47e87f70ae21f542f9859b0e6e176427e8b530d7d23c6029822490c74dfc2848863079104c627781308e7f431439f90c691db20e4b1148dd85860b5c39348cd8cee174244cc5d5009e226243cc7a50f56175a433c5150925213e012849e8dcf0a5437382dc88ab11542e94833a0e606a480c40598f8215e402c482f82a60e7a3f0ca97168516fe83d81a9203d0ee61c283b8871316fc1c446e7a5de466c18b46cb8dce1b2a3eed371233647f23e9c5f70bea020a373c6e715491f263fc969687d70fac56543f3a80e0fca022c40d00891e6e13e9198852f0a5c448475d8be615c43fb8a0d032e2332312d4570c4a1a1459645db87be176a39ec8650e79016604780588ba312dc2e84151a27a050499381508e874b1c4fc93e48e7f19dc861473d8156062c3318571135617cc3ea80530b3d1ba69f7937c8cfb0f4455c462f8baa3ec42eb84c526c908964d580aa8317062c11243f385321d0c52d8a5d0e4d089600f822507e518b605f817723ce1e3230cc619211915ee6048a490cee42da122c07912e908962bd8869044908f612282850e7a08f2312c177295508962bd87f307be1d54155885b086208941fe90c88c332b0481c4225a33a08921a9c1810bf908961a9818b8af621943f9818b1d8210c411246158a824aaa1a9c353007915ee2bd93d507b200f22bdd3d5007a15ec1f945db87a20f9c654457ba7aa00f44e783df0c7e1f4c313860f19e514060338a0489f305c40ad44e38c4a183c6a0440f88422dccb5843f38c4e) (ReplayFast.packedGroup 6 0x13c405d40a781d2029a020c1650081088639c876484171d7c11041b18572303a0cfc7490a41058625582b282671fcc511412b8fe223e206cc55d123502ee078855280d71cbc17c404184d228d2019c4ad0afd004608384cd033d00360ec92dc80030004280804080030104006956100010036006975f0001003602092ad00030034000846515221c34130400d80820044ab0800c8023003400880410e2a1c3450c4011801a010438a870d102e17ac3c6400d80821ec43d4800d020a22e4020800d07ae5d7a006c00d0f621ea40088825254e0102008c00d0f621ea400887811045004602092a7001b1ec43db87a900222094099974100221ec43d4882500d60034000846515221edc099803280d7590c0204011800211943d887b70f5200444118133152221ac29b403389da2e8c0358000802300cc020800d0d061a1c47288190dda04acbc1835106d60da49fe8010815b4f541aa404180822cac006800108ca3a7443480ad084e0b8c3338e96815b3a744358354808302b4baf8040815b26340564041801a000423287b702662a44a008040815b3a7443580ac816f19a4218866680d71614616404180021a04b2c8bc28067000425884b31e99004600084651ebe503c7aa8ef11c7205ac07989611471003e02c8208801b003400880bf0022003c006899927b62cac38a871f00663d1440d820900f2019c07b919703720164a09831b0d4604dc443926b03a2075435896dd0a7100ce3868999001a4f6c38a878c80232664595800d137e3d12007c00d0dbe2662006c999000211943d887150e3a1ef438f87bf0f6e1a0438686830d0e1a1405b84cd001a00cc00892d914ea2a0408a800f0be6010440d88170f0a0ddc16c92e122da01ac03c831b005a51e4272886902c233ac85e850a808300cc46f8011806600344cc8a7515be00442ab8a80802300340198999016e29d4080935909d221b40088adf009a05ec26680010d061a1493f85fd0afa3a7440d8817122a0d6402040338002266400680b700664b641b884650e1a1c7c3408e9d102e1e1416e898280672664006817b016e133459585fd0afa1a0c342927f000204040198adf10da527cb6c935922a20134008891509d225b4020c5ef1d1d00ce006899902f602dc2668b2b0bfa1a0c342927f0f621edc019834123761c5438e8539137a153402c813701b100ce006899902f602dc2668b2b0bfa04042be86830d0a49fc00084650f621edc74e881b102e06c4a03929901765e042748a9d04c60dc474d93fb0022245402080328363266474e80b7165621a4333855b06a9003605b89990e3a2cac33f810103620fbca03869310ca4a645d8800d0a7106c64cc80b7099a2cac347835311861efc340868707de501c3498865047e19ac1bd8058816f266459580b713320004232871d0e1a06c428382af14ea2a041058354855f266405b81b125b20004232871d0e1a141c4d287b1155621ac47e4261855e0d520d8c1b1133202dc337817b000211945488261297e52dc0fd42618362266405b866f04c23a5c000846515222c0cad3879f06f22a54432841c84c306c44cc8b030e2a473c29c8e96836302dc38f87bf1d3a06c432482610d7e29d400781ef0d1a3a24155804502c1098602c8999103602dc4d286830d0e0dc49f88467001e07bc1304649836201644cc8e9d10361efc34086870c92264a337c00108ca045441f46498e1a1c544d28999016e1e2c00084650f621ea457d8aa68363266474e80b7036229d400786a30cde215415541b1933202dc0d892d92b4e3a7440d89a50d061a1c1b893f1001e1a8c337885504c31a34130893c836302dc4cc817b0002119438e885d027a465c54140b793322cac33f80b700b226643df86810d0e192404781b11036476c584837a907f2a445314649816e266402c87bf0d021a1c4b181b110360dec168823f0d1e230a0d8c9a50e2a1c343c340b793322cac0d880b71d2e21a44de41b1816e266438a91cf0c92058205bc9990cfe2cac4cc800108ca1c740d8808f016d06c60d8883f10ca19aa41fc963133206c440d89a512ea19bc351945f130e4a620d8c99916561ec438a89a9036220fc53e49a98f621ea44d28821133226e44d440b7816e26fe3479196937326640ce86690cd63d2ca2f86a2935326a4351866893531edc9e2808c934b266400084650e1a205c7608a9106a9192658186491ecd217642e8999026e0364559485d9332000423293272dd62a44a5f86a2907f20fc42e496d92c225b24ccc7b70266168a4c9c3772672510a4c6c7b70e1a04ccba082af0155261e38a870d2d4116262c4812e815b02b405549758e3e1efc42a83c915d525b67518edc92c73a1472e81a71c39258613682671d41256eae78822858f0b1c9de494b9cbe06bc7434467809619fc4a5811308cd252e3db813328a219fa49ec70d0e3a000423285030d023a0c71e941d13c22cec73f49159d06059471e450b8e2a1c7c285831d008a3a22285c00108ca1c7438692990a62142c5e0491183d20672485c7592411218e9b8898d04b121669be95b8909f4c64286483f83de4ae241ac76b2df520be399916c869f1f5c1a7480f9082167a090c7bb0242536a3fcc7670ee652723e8c75517411e5e3da8b128e8720e41de885889af0ecc56b40998e4e135c04c45278eae1c9c293878c8363))) (q (ReplayFast.packedGroup 6 0x416c2458105099a012e51b808321fa0c5c17a822c807304ec82d81b90b5605ac84381d303aa3fbc025817702fa40c44c28039115622bc8948889112e021c7d4806909fa2aa2043d0312246416c24581b9010e03a4a6386a90562143c17290fd0a8213a4054886300b1012ea2b850102d6421c09d905b0b56059c021848b0096053c1078cb528ee02fc0738fa90afa44a401788cc82d704ec82d85ab037205ac89482658276416c08880651156227c05f933f206105ae2d58677090d053e03081d50276416c2d581670372012c0b58acf029e22cc49c80bf268a17b20b5c04b28ee18cc09d896521de09c4132912f21fa01341eb91290cee26ac01e404b83aa448c0e98fef0276416c2d585df0c66122c818810d007244a4082816b010628dc02590fd062e0bd451e448b80fa01e410790b2887f04ec82d816503721c040a591230b5e078c89643a9837219741abd12713fa14440f0912c864f132c3ab8356846b14c404b416ba062129c26684c7098244ac89296d1224e05ac22985190b52122c498889f025a1624114c35100b104ee0018fef02e20824107813b03a2077489681b901fa04147d4822912f244a2001c171000504ee09d8983223608d488c8a0f087d04ee77985a5210e044c0b8813b0fae4adc9fd83a9041e02fc0dc81d90b9244b407e91291fde449c4fd8fa90cea13c425583268277044c0b8813a846b3bcc27c945100a60d8c11a42a7854e323a27cc11309f1064e0c980c690f313a4278887893a7046c0e892b681030204131849d08a203224e4d47524c23fbc574850f292523fe34995e890f34d0c7d444fd89fa4d0a3e7c11503a64c52251c5ff035a022447f43579de6040427e873280371ce400d4069a9f205f488c817120b6049c03b807f1de621e41ab85a70b5a449c29584a300d21ce449d43578f9e213c0d481b506ae421c88d915121dd21e682d85df225a19cc2d585a310f200f460d4471821a11c41ab96cc90cf0454047953b2522068224dcae910cd107624d841c859f1cdc26e8757132e1a8c16793f293871dac16749bfae320dea3d1cb8b17da2f3c5dd87a317d10b1e07f82c6884310844f349b99656417a0a4c11107160522158c1c707160ac4a4c49a98e2a066a341c68318e926962959544933304342c5812c91e707dca40484f909e2612025c04b206d0e5e1ee905111e60e5a4c9c6630079193e8ca916b07a6193cb8d483b907602aa48bc43d07891bce21487eb0f960f844c985810de6480c48b89ba932710a44d68917923a46422a8c39307c21f2c2a884490de64f0448b44e39a86138c5d2498d83aa57324c3c7f70faa15c42ab498386ca014a4c0c317008925fe0228c1e835725fc0d58fa71f063dd40038fa4835706ac222908492ff3eac0d59088808b4dcc02249758ede157215bc2b706a925be5f1860b17b523960dc88e515f9146e3d387b90b3d0116022896e89f70a6c28d44f589f613d42ae400b81da144c00547cf82ce0434a81898489a3134438897248a931d5c2a44407973e101c5c6467b8d26066a17ec2fd0f1917be39c85ee825719ec3e7812a92df31c42038c7692db0b848ed4963875a258637690eb238524f6b9b837683470f4c0d1491ba7f6476a48ac483104523e63fb88910d4123c604a955e91db0ff420783fe91cb569c1bc48dfa3620c54187474381f64772000c0010e85006e000801a8ed300043b44835800220d246ec00111e11fe600087f88c4b00043124121800204823e8c0010fa10fe600083f88cfb000433e4099800202621a7c001069d0b3600082cc8a4f0004293423d800208f2034c00100d1236e00088ec871300041c448c3800223723aec0010eb922e600091ee8f2b00043ca40938002024a409c00110250d9e0008366867b000419e4887800225ba436c00114110b0600082c085ff000417f42cf80020b3a435c001162921960008b7490bb00045df483f8002284a25ac00109690bf600082fc8c030004300481180022e823f8c0012b951f0e0008ae28f7f000453042d380020b4a3dec0012bc51ede0008a56882b000420a415980020562038c00100e10c3e000830e86070004181430580020c123d8c00129b51ea6000898089070004241424b8002092a3bac00129cd1b7600086dc8ecb0004b7c40978002025a3a4c0010ee90846000821080a300040284235800208d22dac0010b691cce000897e8e4f00049d2471f8002236a38ec0012c651c56000955c8e1b00049c846ed8002565a2c8c0010b211b06000954e8c3b000430e46a180021a82358c00129691a8e000949c8a530004294469380021b02347c001295d1a3600094a88d0f00049ee45c980021722342c00125f91a0e00093948d0300049c9467f80024e72337c00125d9047e000811e8c9b000440842198002086227fc00109fd19260008a688c5700048f245cb8002172a2d9c0010b6517be00091c88aff0004315455d80021c9a2abc0010f85154e3fb80dc8a431c4c38d87868a171d64b554507800220dc52044ed8e661e2a272c3e717dd119e133826d21d1103e39c8295066229b497841838272060a1f7c14722fe413a1edc00102f2492c409436f800220e435091ee86b30d645e8864d17b50d66329865917950d4e2068b7a8683300c54942f98002201c1b742b384fe27a2157c74f081d098614f83da8177) (q (ReplayFast.packedGroup 6 0x1fdc1938128874f0d0c1d347dba52257343eb88370e721f4e38a87be8cdf114c33743dba7aa29c2193c5710faa2a1c1ed856c84e30c9c138424f864e093a09dc327027513ee19384fa8f830c9c47c4011864e00422a9c3270aa5037619380dc87af0c9c1eb479b864e21623a4c327101d1b2e19386ca8e830c9c3e9473b864e299a38fc3270e811bee1938bfc8c970c9c32546bd864e23ea06fc32701bd180e19386028d630c9c5b446ad864e2d72341c327109517c61938a888bdb0c9c5764463864e118a2f5c32713e91056193841484430c9c11040e1864e03822edc3270e75174e19394f08b930c9c2f545ab864e23822d4c32711b1162619387e28a9b0c9c38f4541864e235229dc3271969146619388ca8a030c9c37d44f9864e2322278c327118d138e19388c4898b0c9c46044a9864e224224ac327111d1236193888289170c9c43f4489864e21ba243c3271099114e1938842888b0c9c420443f864e478a016c3270059020e1938082851321a414442ff93e62e2a144c755239e0a242ad92f30556215c35080b7015715c4055428985fe0fc43aa87370f1a1e1c144843f02063d2c19d443f868a1f5c41b843f088a16cc9d9444585fe20dc15583b10d8202dc8dd443f88e60c9c39b87550f1a1e1c14482ff106e1c9c1f88345055610c4217805b067610fc03d87fb0d0a236442f443f906e10bc1d883b32662575c360815d016e0de217fc327068a1f5c39b8755106e0bfc4a687fb0e9223042bc89a8875316cc05b42ff868a58543eb8737055610c48dd801525922bdc41b87f3237621a422386691232440417f435780a2476a193c32706ae189c4be439f803e016a1abd3d5162e0c9c3078b0485ef1d3c17b844507190cae90a93d8851f0a3c1954327864e4f544f5432793c618344ef43178e9a257a0fac1f5090503569a792bf0b3a174c3ef80d48563292433a90b6852f0f4c1f38b7a84cb137413242718fae23542ab42658e8a1572127c7450aba0a6c14b422d822a1ec2112cb830c2e2df2024c54d0092118a109c3130426176c5ce42138bb60f841e98b6a82d71ce41989687042a0b6a0a7ca5526aa207a09fc58f14b104ee270802109f602c4300411788323352066c7db275d031e9df8b84810f2b6c47240698d06170c96640678fae1ac482f405ba7aa062c59f404f807a2cfa026c1c70f8100d685980350411012e35e853b26a900d601a90b280730d942ab4035837204ec82d8039225a075c0f081e3210e3fbc8918111006a43f418b82f50716012c44a88ad119e1c04a3486ad223240c4877836d00b21e42025c1b90276416c01c912d03c2075c84381e32246012c01a90fd009a44ac0bf8fef05ea0c5c045848b28e21aa406680e715d23ea443b9129224e133424494f1088e291a026c38b1fde0bd42d381670b5a052489388b1115e234c44b947100b62ba412791290d66166201ac039225a078c0f0804f006a086c9444035809e0b94026804b0b4e04ec82d8039225a075c843811103c6448c0f08fef091606e4779803500ce44ac0bf83cd29e23d142be87d51f521aa444a88a1115a1c0488c880923320e7c0678351108214342ab81172061019e025813b20b616b4893848b007244b40f181e1009e12548cc94e30f1100d602782e5009604ec82d8039225a075c84381e11fde078c021848b0372129c033912b0b5a449c26084c5097e44a4897912515d200d4a3888952a22560c88c82710f3643bc51d831c80cf00e489681e303c2122c0eb90871fde448c26684c9098644a4892912708a653ac246404f8916096401c912d03ae078cb488039225a078c891848b04be4a1c022404b807244b40eb908703c23fbc045813b20b604440f191230372012c8958065115e225c027912915d2525ca4c9471018e449c87e82e50a1e241c01c912d03ae421c0dc813b20b60444025912b00ca22bc44b81e11fde013c8948ae903c6448c045949921fa51c4172912f261e4dc4877404f807244b40dc81d7210e012c132912a809704ec82d8039225a075c0f1912303c23fbc24581b902fe053c02781050095013e0dc8039225a075c0f0814f02fe421c0f1813b20b6122c8948067009e21dc2dc94f1232e45c47d48069224a13bc27180e504264fd4b018aa10ec6446a034c5b91392256444a84a92061019e01c912d03c244a4574813b20b6075c843811103c6448c7f781b91de6449c11283570956021c59a88af20621c0409f9118807304ec82d848b007244ac0bf8069210e019c7f7804901ee004c43b80832252449c26485af224a52f448f89690751019e01c912b02fe04ec82d848b00ce169c2d7912710ee0414452803c80cf02f40348039225606e4033814f899a1324261822480cf04ec82d8069210e00e4895848b00ce53c4ab08fa922521454a4a406780d204ec82d9087022206e40278067224e146404388af087e4a9488c4087912e24d4a639497097a3ea48948327224901a601c912b02fe04ec82d848b03a63fbc03491290a2a021c818947726de15f443c8675224a00f425885a70be202ec4428fa9224e013c65a408783a63fbc03491290a2a2ba40ea9123007244ac0bf813b20b6122c0dc8163021a160c893804f098621dca788fa9298e225445088ad02961c042d39119232e09142be94f280d3075489181d31fde00e4895817f0276) (ReplayFast.packedGroup 6 0x24940188f1f023e2054609913302d2018a089c21915a902a68a6914722921444846914306120f0c0e29635015253242a240a99666304420f8bfe80e305c40ad92cd116e42340388faf0112044c81c8ac1021600148a681b903b23fd40748099119618f431a819280e303f40b8820e800b43240ee84a52192077400280711f5e03c45b39148800b00147d78071884a4322002c0712266452c0b683e908524234864817103ba02a48a385cd072e54ac4ab8029021640e49ae914908860d742779145000a09bca304443805e44cc8a5816d0afa58c4002947504de535c7fa887b09d2558a054c3e9211a022401780712266452c0b684292192077402384ad08861bf492a887d1116228c490945901520aa4274846b0afa4b7481c9631003257ac87b835114f611f49fb914f0d12441c35a86d688d701c4899914b02da12b401780470886495445183e9211a43240ee935f25ba40e2221c3e9211a02242148071226643240b881dd04e609dc96e826f2236453c182851922910fa64e990c880e343240ee8f1f09061eb403883e90852046c4889357078110a686481dd25ba40e48468ac1084b03f4363407183ba01c21f4c3e91fea43240ee83db00e2450c0e0842393a64232038c07100f246a21f4d0c901ee1b1a182d1452c622852137d13304de0c1487b4397896e0e3c9ae914881df45142358043229e45142d68167095e0154077911b095e00bc24784bd0d661ad436a850f220e4c1c9cd80e91fe903be257802f01de23021c5c44300690c168998f1f04d209cc13b91072236453c1828029072d0016023800528ea451a0a4c1b903be074c8a1908d0716052446883e88743130c1e685c120ba169c0bf844f0742453478f853b10ee3ebc08280f722923fd4b128515298e225445689850b6a40e21d0c4c30b720f321cbd69d0d4a0c141a4813723b50b26164869d2e310e3e25684b3228e115c8a2435d911a4d7a035cb89171a2d143a3806a864f0a0424542f3899a0f3206ac57101a90a160dc8234843b169c1cf421b8202020a0c7c4572ab21a6ca7186c30436428c2ae4187913e4cfa0b2c27b0915051e26485c92aea2734142802b042e174c55f949a818f407c0da90c080bf031c104805f13de3e5a02fc20925ba031c08a805b2096017c86981c9262a3f5a02fc0c725ba08248258043005e1f6402d8099031e527c02f90b502ca087486882f3030e54146849255028e15f4481942106a20e620c3c26f030e4252179c0e901e23f5cabf90ce843b2a04108859727d24dbc2f987970c9a0dc44ca86af13c9063e0508a72818f082483d8099018e08240d68f96830f09cc13490a70bce4272063c20900b6031c34081870b7e02620c3d2dd090a0ca2063c839018d048e962923702e2543495b40f981f210a42128c9281f331bc2158cfc818f061c73540c38fee15c437c409981321e440618331052a1ce45e9804f03724f5438180c717c620dc8dd88690fe63f0429386690c260c9c6bd40c797a6013c38180c7172e2fdc21140c7a7aa1c0c5e9804f0c2635ec07c80c7179903e606180990f221d642f784d327aa1c0c5e9804f0ca6184c6bd82950e7256dc2b789b30c2e48544398ba90c0e4eb4070818517ba5c0c1e340c397a6013c9ea87032c8203e45f186131af6030c5e695b70c2e26cc5d493ad10e6048a061c703009e03e45f193d517a6184c6bd80c3172e031e2b887f70d42031a07cc0990f22030c4208b9681874f54b2083a107fe013c0dc83a1033a2f4c0c78423211a21a45f14099809e02645f187030186031e5b886f31709030e0638b97068a02645f1874f009e0b940dc93d50e062f4c30995b11af626cc30b887317524eb45ee869507964eecb204099818e2e5c3818099051203e204ccbd3018e2e5c5c28b71072616a45ee833f072e2d4439c804f037220e48dd875505ca0a6404c870307c223543f9886905564f540958bcd0cbe2edc06186131af61f544c38571096a08747f340c7818e0e84172804f03720bca063c2930e060f4c5f1874f018d013e9ea838f1af60d745cb805b009e1b6c3308bb713262f8c5e9870317ee193c30b89a317521a54578438f90522f4a1aec04f17a64f54381883906ba0d144c386131af50d7602d86db13262f8c0278b850fd619845db874d0c662dc4929805b170a1b6c4c98be308261c0c5e9805b009e1b6c3308bb70c66184c477833f0f96264c5f187eb0e9a169c42989b5153e0f841c9838f01960d7236dc04f0db61fdc2d1857113561be635088f48db746ec5f18b9717a64f543818b850db62f7437c952c91ab091c124844717bd234e4b881ef07491f4e41b87d725221f4cae64409881201ac4ce48cf8d4210e235dcbbb0d762fa2466c8c5179d232e9ea88c9979e231e5e688c58c1a2f2a460c275260d0e8e2ad87570e6e0e8c4cb48b386620a54b32425587ce0952452d3e3041d22462ba834d0aad223e4b78bae910b1fd435043f78fd60fda36ec4dd0db913b637584ec9107158435e40dd81ba01fc325487f866e21e659081cd2d6921be16184fe90b306d483b4741a0f6069c80f45dd89521772271c74109c51f0e07d87c290af3c2447b9190909b07cc1eb97308fb71d543ed484b8eaa17ba421d3d50a6d210621782aa901f42bc0778f9c8ff71c6c38980fb0c911f8e866803c82b32cac0ba81588fbf))))) (q (q (q (ReplayFast.packedGroup 6 0x134020800d2292002c81c817f00e6018c36f8ac080c74234002905d001640e40868163025a519c44e8ad1116a0f6c0f081e31fea450c045806308360642039c00520ba002c81c810d02c6010c0dc81bb037a3fd48a1945f1406255436c8faf158214f401a913301e2451c139976280c703b4a38404d85ca43240268041000a41740059039021a058c0318ff5041206e40eb908d28e22254450812d045204ba031c1e129910136864800d2292039c076961703c23fd2020d0c929f2002c81c80410992018a020c57d001a4524002905d001640e408681630062010c86483cd0b4e052c45888af120a011c89980290082441c0b2803501e609cc92a84ab228e27041d04047800a4174005903902c600c40218489103a00d48a780f3097211da014c351000a4174005903902c600c402191331e5e0c9c01a80f304e64954a8d84b9228a051c8a7400da1924e9c014802f211a001482e800b2072058c023914303be078c7fa914d011617fc34f969f228e169c006404783721334082817f0106001482e800b2072058c02380110fde1af44868035220e43dc02681491fe9011e002905d001640e48998a271e5e0a041c5402f80161a62014c00b005e4324023914509fa3ebcaa180290b4e001482e800b207204340b180af09d201cc0a580cb115615f444495251fea074c54d40af8b4e001482e800b207214dc2be80cb00e706e49d34047a19200a42d3800b2072001482e80731f5e011c2c584f30ad6032c8a385b912865892023c0290b4e432403984e908ca169c002905d001640e40b18abd0b1626642b580cb113a451c0dc892f0b7245348d19625008e1072039c00b2072001482e8f1f0ffa1dd4b12858b0195018e2c59144808f143c29784bd228d00a6005802f2a8600a2017d56115ad00a601487fd219100a68a6800520ba00a48a385af119100a600590c9001b13340bf810505e6020c3ea8311134e264429682530d96082c4b9400ba192011c00590c9000a4174006908d0052039c08180f701fa00d47fa8faf037600bc031914b02ce12dc057850f0a26451c930914500e622ac4578889112e0304a39832528e101ce005800d211a00a407390c9020600d407b8ff501fa3ebc0178063229612dc057850f00f6144c8a3849d0056001482e81bb00f20444032807328e24ec41728259220d01ce864802901fa3ebc005800d211a039c081803501ee3fd40178063229612dc057850f0a26451c930914509de01ec24e8451000a41740dd8b61112a224c493888900e653442f0839e815f001482e81bb0222524c44a88ad2b06522413a8267228e02a68a78071a2aa441a031c00d211a432401480f701fa2d847d78ff500f6153c005800520ba0f344ac857d228a27fc9cf81ad0a1e144c062914708a2530a014d44d21910036864926b2192002c0bb8005229a19d40068029061a306c10380f72c4900a6864800d13de3ebc8a69477000a41742ca9145096202ec3e78ff4801b453433a803d0017432410490c90052002c006947700c63ebc2be800520ba452c0b391450b4e075c0e9914d1fea011c07486770a2a04c2031c1152d9e4c5c0ea8866805342340059145001a452c2c2800b228a001482e8111001a452c25981670b4e018cabb400d801a165c422800b219200a4023c0bf229100a61aa854f0dbe1412006c5f51e3e16d48648177089d002e78f90c9001a1654264817700150036002800d229a452c2d390c920ba51247d78021211a26aca3b4021837e128a006c021001a3ebc8a585a7219200a4023861900e2164c8464071a192001482e81770222022403288af112e45bc864817703c2078c7fa914301d21aa4a4c82f1220e446c081827b146e286c263914729224522023d0c900b6075c84681ad013100a68a5800520ba06e40148071211a06ec0238ff480e300bc002905d02ce432402196cf0b26452420080f10ba200d4137826d06da43da014d0c900c642342c98618804315f48648f1f125600a40108119284a1fdc1384063a192001482e81b903760c7c07b8ff4808f2cc4864400da296432478f800d00c6011c2be814312561f5c3fb862a808f011c2d390c9000a41740579423211a042c0eb931680c743240bb861922de19842654047800a417478f81b90d023fd44f78ab6801b432407e8177094e12dc25d84ad071e020c8a4914f228e1b944d2400b889e16d2002d0c9000a453403891490016011c28a800d1fe9011e00592dd001616948468071229200148a680470b4e06e40ec8ff501da124c44d89130cb9002e0058005008e02a40e8806281ab2b0484640a9815240e40b8820501fa2b0421140a98016452c0389149000a453433b809880e302fc00280471282002c031d039211a452c8a686990ce6049c2c3933f0b46229c06a894709d218c2023d31f116e4234005914b000a45340dc81d91fea022c9fd908d2072043c34c933f0bfe54c2005c17100e2002c023815522dd011e00584cd11ae04144e9908d00e2170c2e08171000a45340ab81db0bfe28a48a1914722660e2c2e48a3f0d9a453c88383830d6a33c2005c9d3211a01c42e091470b4e00148a691490956144402381b903b23fd4005896b0cb9011e002914d00e217048a391490a2212ac4e980470b6e170c2d38f1f18ea01a496e8029023a40e40548a4f006a03cc0899145097a) (ReplayFast.packedGroup 6 0x1d1493982db05be08e405880b3088a1622076d3d501d9030e06189aa81db2dbc5bb80eb8c1a0262074c3fb0131039e3ea86e10fea08342238825093a09f422f843f0b41038e7e08697116503760e9820881ab038c3ab864881971f1c0c640c981122c8c11b40c5a21e44841768ffa80bf016c07c805e81831eb461140418caa010205dc7d701b902be3f5963681531d640b5409387a65c6a046c8370cf9022e3a090c081130cdc52c40858ef6221a006c7ab001902063dc824e80e7104c2a8407190720fca032c2110eb9018e108879480c31cdc130405590722242026c7bb069d012e4618a84808f26243758c24808717e42fd8082808314642ed8826806b0b843d687b50b922082018d275012500be2a082710d0a0b0425440298a660c3c3fd852880431ebc3dc85d6802f1fdc39e400d8f6615c4347400b848a0812002d0c9002e039c78f80051fea03b407480eb22923ebc88d87710e6613dc19e4005801a452c002905d001640e40868f1f00421dd4340908d037207841868065030e22aa010c017001a452c002905d1e3e3ebc078914900524534186820903a60084846402983c214c491b8096802f00c48998029001a452c01785e1002e452433b914d219201847fa800520ba002c81c810d254e00d402081b903ae078c032908d228622bc04582f12ca5010610490c88063002c006802f2c6200a48a585e1002e452433b914d096e4324002905d20720434018839104de0ee4020402fa192001482e800b207204340b1802f001a452c002905d008e16b48a385a70052005c8a48677229a12dc005903902c600c40218f1f11464954026913308e209a4139827721ee441c88d914f042a1b0c12d804b059245a417d855c809b001482e8043001640e40188163001a452c00b9149096e228c92a80470b5a451c2d390c9254e00d413a82670151011e006914b0052005c8a48677229a43240308ff5000a41740059039021a011c44e88a9009a0192023c00520ba002c81c8163021a4324017c12d025e0d440074017805200348a58071219200a402a804700c6451c260800d2296001482e800b207204340b180431e3e04142b3873709d2005c2d385e324c212742cc9171228a11443a98081019211a42ae8083125a05f44539133025e09cc13b83511e5e446c8a782b90479005e023800520ba002c81c801729f2032a00bc105008e00348a5800520ba002c81c81630086005c017808903ae46a4899827304ee446c3c1914e80c700348a5800520ba002c81c8163008612b42d68047011243240828063228a0adc2748ad90a950156006914b001640e42c38005001a452c82e8085228e16b4287800b207201cc864810502c6010c0448063228a015425e408980624c1a042c029001a452c295807080e70184014800d2296002c81c800520ba178c25685e5002e451c065852b2c490186006914b00520184038c6732299018e26380ba80c300a4006914b001640e4002905d1e3e018425384b70bc617948a48017050a032a030c063228e01c48a490c903c249ac07b800500163c7c84680850a1e02347d7807300c200a4006914b001640e4002905d017604340b18031008606940449461015e11440b0408581ee00348a5800520ba002c81c965f0f3e00940428faf15820c1403980af0177098c137817d010502be08681630062010cac194ec80e703dc91a4071801a452c002905d00163c7c29890c903c21e7c11a8faf098e133cb1880ee80c7432478f81e100c6130411a40638052003430c4061801a001482e800b2072058c8a2963109de0d72014c00d2296001482e809900520c342d6914700c2432400590392a0e257406a406180520034002830d21923fd482e804d0052087404c404d838e010645f914280530264006914b000a41740059039021a058c00b80290082098c02385e912a6227c097835129fa4322023c00d2296002c30840418132005c006914b000a4174005903902c600c429f40298132005c006914b000a4174005903902c600c40219505226600348a5800520ba002c81c816304de4514b1885e912a2254c454889f13aa0e549c34017801a452c002905d001640e4086816300c212dc25984bb095a0e3c8a49145229e451c56b83d72266005c0a688b1120a00a479783988053287c0db4017800a417478f8387031e441a006c00520ba002c81c810d02c6010400b908d00e24324006812d09b62b02006c00d229201348a6800520ba005c84681bf00e2016c8648063001640e444e88a3115226142d7863d0c7e451c261804700522fcc74f8bf480e3001482e804d229a005c84681bf008200348a4800b207204340b190c900c6016409680cb28ce227445185af15a222a48a384c3008e44cc38083872286441c0ef816509363fd2031c00520ba01348a68017211a06fc020800d2292002c81c83510a1a213c44e88a30b4e16bc454914728d2130c0239133184a0e1c0384017809a4534020800d2292002c81c800520ba018c0dc90c903a607547fa914301da160c8a384c3015e01641a8850d113a228c454801700e502be0059039000a4174006914900c60104026914d2192074c7fa80ed0b06451c26181d5228606e40868163025a519c451838500e7011c8994063a1925324026914d001a452400296250cea016a026c04d24d64322026d0c9211a)) (q (ReplayFast.packedGroup 6 0x1f5c01c41119002206c1ab40f981f22d32055cb8f21020bd47e640a78e2e59fa037c27f0fc90136026891a80b72e1c30d8cee80a31d9c3b9855c809f004402783450f1e20e40288805103a0d5a028c011009e07cc85e8345078e016c0288e3f00de0d143eb88390fee261c34981490c0901be008804f00a21e3439b8e3f153207cc85e8345078e016c3eb806f02ca1fcc28380bb26120444084406fa376037a02dc78f0dc21bbc0f581e703de050402d40518022013c3c786e10dde0d140f983c7217a1d5c028879303ce07bc02dcfb102d5014600883450f1e20e440e8168809f0044027806f014e02ac08f8521217a0144096879280a3029c0558011023e148485e82430e22013c037813927f64bcc1a281890fae17bc02880430c960cec3f995c502ca3014b20907700b5014608f80a7068a1f5c028814d103d014619a8011023e148485e80a70156013c0378839068a01443f9843d025b07bc3f1411f814e02ac41c804f027204dc0378011068a1ddc3b585ab0dd60cd408f90bd0afe46ec21e816b100a014208fc345107213e40d8881306ed02ae008834510720f1c278871b0a42204c1f681b106ed029e0278345002220e405383c70e3614841f681b105f20dda053c04f00de0d140c480110fae20e408a8a8126c6573c03b8655020e0ad4312816502d6066a037c3450fae20e43fb89870aae1314108895a809f0d1402796150eaa476c0c4801100de0cec35e8739201101be0278755068a01bc0c480a7217a00441f691b508620ce4acf823e814f0ef4155406f868a46d4008806f078d013e1a291b50022013c05383c6809f0d148da8011009e42f4053c71b00df0fb40d8404f868a0ef405380ab009e1afc3fb843d066a02ea027c01101560d148ed806f048630140b680ab002230141a291b50372571402782c70a3d02ae053834523b64bcc3eb8839015620242ab40a7868a0ef40b280a7137a0d148ed806f048646d42c7830b0259029e0c08243068a46d48ed92f300221f5c0dc95c5023e0b1c223851f2192202440e82e30f221c442a4814f0f460f944fd9007014e3eda0c0c3bd068a476c0088165180a00f4602806f048605b6573805a82cb1afc335414b907243ac07d871d01a90476573811c82930d1441c819b2b3e1ea43e28714823b05240024113963e2c747b940e9985e3fa41758fec80eb20e42a682a50059004600887d700ea01fc03b839d020e03a42a9877f20bd041e434890e81d301d41ce86a7002205dc06f407580ea0e6c35380110fae1bc482f882710d2047203ac011068a1f5c41c860300ea1fdc24a84c5130e14042ab82270aee041c08991db236a01bc07485cb029655fc1fa820d234e0c6c21e88690cbe1a2caad876881d3180c2ea84c1010604042b08a592ab6219407441138fee20e434641078a321e1440f407580220d1403a91bb0226041c15a90bd078e089c06f411380ea46ec0088345022646d408ec0bf01bd044e03a81652376180c008834502da020c2d584c70abe214408e97310226037a0b2c075237600440b2816d820a037a0b2c34506ee180c00880830b56131c2af882710a204763b68839023a08fc3998070823b00ac011821709ce219203ac0750106157c02440758ac2012633380b7055500461a287d71072133403a804923b646d40c080110506020c0098561103a206cb9883cf217a1e4c18d843d0752473a024c34502f601240c485da809305941a2880906ee20041e787f7100a1fcc08e817b00ea1334b989685078e04543c9843d190e0c6c2a380950e860d6c00982310bfa25640244165868a20e4028411d868a20e494890bd2b520144404880510020ddc0b2973080eb0d1441c8075252242f496a82a502da01449b7880510a22004b988809023905b603a90bd0e364fbc9488345031901d6266834500ea061c2b282b680eb01d41de84cd02f605b439c86ad2b420b7c11c821a82db20e41a280512b8a2004404816d02ca0dda03ad5612b8a13341a287d7107257341e393850e361c94152818d02f60844028844f026e1654a91846300ea0e240fd83730b3106368ed91b500220a0c11f881b298906261438944830f1af48ed416d868a4bcc0b691db0e3e0d520b6c3452ac220e40288809144105ae602803c82d31e3c402835682cf05ec06f4165820e4ef20b1c6811461058607e87f082b70ffc002409381262eba0abc40708260d4a0aac3df07ce32fa0a6c7af130e1fcc06f414b868a125435f414989ca0f6a005c17d0015051e3eb88250fea27a20a1c1ad03523dfa098c70b108d002e02c800a825f2e3c842412d95ce0f6a093c7c101bd047eae2937080e30a640388c42823b05ec8a986e915ea24f208cd0d123f6434a089d0bd05ce0f1a088d675012a55cc08a8748821f0d8c2c8410d906e21a43ef410b8c1a024a07cc093019b4f540758b56815f0b3caed40a1930e0d942b64093969e1cdc05784dd0ab656ccaed91e10c6602845ea80cd17b64f545ec87c724e25d644d1879122d6465436e8093172903ce41582ce815f02bc065d3d517b102be5a7872f176a03345ed874d062e0f945ca8839015e10249d6898701322f540658bca815f2d3c07687cb015e2e0a066cb4f019a2f6407883e510d20012078c3ff0512100a077c18901d902c63eb85730e8a1f5c93980b1053613ec09b87488163) (q (ReplayFast.packedGroup 6 0x10c08080830d7a2b240bd825a80871f5c28588b3081e0da40a389b90086168a11cc7d70a16130414a87390eb21bb446e845d116612741b489b8843b04cc43480bd038b10ec04c419f821602f6099886902ae00740e882290fd60d0c0e286c50e0a253c54f80bd088e091c1c69723072203b437087d7104a177c1068481026621a40e887eb013226e4465863f0b6215bc06540bd838a08a4099886903a204bc3c88099003a08643a393bf2ce60a34118821d02e604cc434812f0f220714114801d03a208643a3967304620cc43f5834302ae1c148fc8a9f0fae02f412386b9071a1b441c889b9119609dc06bcb47015902f60998869025e1e4411481d1003a07143a3967304620cc49df87070fd60d0c0ab870523f21b14940875901325a54ad29687087202f406d80d703e207dc10b86430a46067c24085dd11950876198873903a21d6416d91a72d2a5a1c21c81df01b607dc11e90c6838b04cc43481d1025e1e443ac8099003a0f2c09a82710e720cc414a82db0346469cb4a86e32d0e10e40ef80db03ee08f423788190571068e39c8331052a0b6c11c87d725e21d64370820d0a16130446e81010f761af4041946d23b504be0ab801d0526068c0e882290e9e1fac9128343277e26dc4da88e3153e04bc17b84990431068e04c801d03460f4c04c8dfd24f626b44dd86950c3e48945e48be7275a223a0d1c01d171a068c174872d16fa187c9d68b808267056c1758739043a0bc48dd82ab0eaa1e4400e8133086a08a410b8663038a232c3eb875104321b8400a925f2aa90bc62d487910132007417882f38c1a2f52178d59d13e50bae10e8791045f00742108739045e0f4c00281732b220ba45f3959d17190ba61e9829303461d3c39493bf00b508be14981d104521d3c3f59225277e26dc4da88e3153e25dc0978218843b20ac3ac815b0e720cc41d686ed052a0b2449d88dd25e205cc1b487d71046005cab083cf13625a1cb4a88f30a5246ec117401d8132007410e42e786be26cc1ea830124de45f2066c0cd169d0b3e309861701f1062e0c583da8217042c05642cd8c4644ec30f80f885070a0c8f883c885931d6439c8295075a2374459402b90720fc401542c791ba142a160cfc102b50ae639b871f0f1501b61a4806c809b4fec8ed804d02ea57e214dc98d25210a3e8dd8538850f1c3c39182dd046d0a1641b87f3107d07260e48fd685070a7c94a416782ce0262085c0990216168a140c4390eca10f213fc237026a1cfa13ec55f110503c69ea80f084f74f545464277a7aa1aea0aad3d502a909d69ea82fe84e34f541894213a7aa084a137d3d511d909b69ea929284ab4f5412a418ba7aa062a134d3d507d5099e9ea83d884cb4f5439a4263a7aa11fa130d3d52c8109769ea8b0084b74f545754259a7aa2a8212bd3d511f9094e9ea960484a34f541c0424fa7aa1102121d3d52a5908f69ea8f8e846f4f541ff4235a7aa33ca118d3d516ad08a69ea8b8a843f4f545e7421da7aa2e7210dd3d5178d08669ea8be8842f4f545dd4215a7aa2eb2108d3d51a3d081e9ea8cfa83a34f545f641ada7aa32420c8d3d517c906269ea8ce282e74f541fe416f859a5992016c34d0059059e0dc8188816b026424881910ca102469ea80b505960244550414382ee059a021c4c3008615844d34135a7aa1d8a08fc1f301225c2208ece5f035a3732071d3d5080503863b7877b0e29025e1d78fb8806f050c80a81b31f19009e0e887370e3a13843ac829f0d56038441c842709fe00dc216842f0f8619b420e93d5085a0a7c41c8209004e567c1e392f1005a046c08e4027a7aa082495c89f7023e02641fd806918ea1f5c01380e3080500de9ea829f0eb220e427f85650ac61cdc38e84e101c2109c1e491f5012e04d4229816f006e4a94a9e80bf23860c8410a84d482df4f548d980f12afe0cc424f4037a7aa1cdc2138759053e03841e491f50aca00dc333957f238606ec2014037a7aa1cdc38e84270eb20a7c2708563107213fc07083c923ea025c09a84530aca00dc3c48319271a271441e840303761af401e82b307f604e45404037a7aa109c2b287590e6e038414f83c90ac647d438e84e1107213fc04b813508a600dcac381b906620c0c20185ed06a20dc41b4816f2d6a445c89f903f02e641ba0b7d0290c6d00de9ea829f0eb2470c10086e70642094420180370d62095c0b789e8812f1c7414f88390eb2258404b91c5063a09ec9ea95bb08061234442825c840b4f544e788cc83a31d6439b85030a0a1e341d696fe838f4444412415ba7aa056a0e2d3d500b203b41fe8005062629fa0dfc7f50d92588435040d98e6e1d5c06c41bd9356168a0ddc7f7165602ea0dbc07700f6101402287590d6259c206cc99701b20e8a0d8c731051d03e607c8b48805300a446f41ab8356307a0c9c97505bd06463b08264831f55cc0cd811b113100beae681970f8100ae0158023005d06361b082e0831319145944187934215620c0d33511b9045e1748a450816045a0b6c5df0cf20e940ef9158825f0d0c124874b23ed02ae055812e82d30f8c1ee80ec82cb1d6417e415b8ec6056a0a7d0e50396414a074c04329dd027e04f8fa6818b03a4062414d86d24b1c10f414980ee42a209bd573082904c627f89c6823f0de408f412d8eb21e2cab7882f0261047e0fd83da8073) (ReplayFast.packedGroup 6 0x2646068bbd102e0e9206ac209015a46ec2d187d5135626f441c818b06f2015439b8029237613a43408aef087a0a04172830700c22cdc6068bbd20ea203c94b8077048a1ffc07188b9208e0aa45c9827311d20cb203ac1730392412a003c0070cee0eaa003d06122163fdc88e8007226900be0c5829910721ce4434802f02020ed41d982090152470c908957302a2035408d92dd0cb6066c03a809d01c21c54336816f0ea624dc06281c30f2103560c5814b01aa19aa0a8c18b02b22034134814b978a434a080c14b245a052c41c81011002203433d414b8e720a6441c809d011e064a080c20910d2037c434829910721fdc05686c12b3e19b409d889881ab1fdc14c88390cda006c42e84a90a6900be1048869053220e401783f101520354165810102631b0405640d58c6621a439c883901aa1db438a89bd16561fdc0c741018c66062c0b3810102a221fa06ac86901aa1d5c20e40d58e7220e438a956f10161ffc33d40a987660ed41f88739053220e40a5868104ea1c6405480d52ad201e427682412cc902a619888b32d2a13b41bf402f907202a434092f1005d02a643487390152046c908959f00ea1072054c633031641dc434818b026202a4978823c81530a6405490bc82630554323825500020742054c3bb10d20a6441c843d0f260cc437680a9026255bc246886c84ef1bcc5c1415582aa026213ac299107221743768282847b0a641f890bd047a10f201cc723007107f61d9801080ab0d040fe818a80a701540ce8052842706d43be41cda79641220e1c879145505ce0e481cd1f85014e0b9827504263a1c13a82130386014a0e0c63303161ebc3dc8a170cda2cac2ec853d1a55014e13b82750426007402a818b04f612840298709011641e474381c10d023f5213dc275042601548638855087109de10980048387007402a818b182a070c02986810e1109d602a820884e315b42d14181959a2bcc43782d7030109be20987eb10ad09a62d9866a84c72064603425d90721b0430e851d09f221b45a341c788ae529c0e3402d869600b20d6c79104ba322c30d81ac84a71884131424f84a61a8439d85a2848355cc1204065a6460194b79424d90e2093211ec7f30fb504ee3a2813a841720dc10541c983960722048d6d9012102a614e80a884730004480406d8aea01b2117c26904f500363dc800c844b10144c0421d8e6e0fe2106c7f709c504ee012813a84171cdc3e841f18fee18ba01cc03905b1075639b8600839f1cdc40841a39a4a21820cfc60d0c3602620c3c82d136a26cc57088730dea16020abc1570eb5059632c81cf110222ec37f832a82af59a49638b1904bd053e2298764826f1fcc2188e5a8267104c4da89bb153e24741c68449048e0c8c924412f8eae157c2688c048203061c4cf40d78e4a59da066c2c506f501c62ad8070817b18a405640b5829e435a04ac095245902064d689bb22f901ae035823680e320dc8dd886905561cdc964816480d71a84071405580b20072017d56900e1000603583e107ca0f9c1e983cb01da267400083db00aa020435f83c703aa02d4015843110720b8c06f811121c900ae01787f7005502d61f383e5019902061f3806b07ca0a641678b4e80ab4a44066400180aa0f2c03581b92b3e0f9c1e983e101da267441c83e5019a0a64ae692a1038a1fcc350848d0b46026410480ad130e09d410280b50e8a00041f7405580d60f9c1e983e101da267441c808307ce21241ac88c707ce015403583d307c203b44ce83cb0372212494b8185010222f45c14081837221241f383d307c201ac076899d07960f9406692a1087a10643f39297030a20e42b782d5117a0204112405580d60f9c1e983e101da26741e581b910924a5c0c287d707ca02f406692a1087a231c45e8b831712089430987f50ebe2e0402a8136817b01ac1f383d307c203b44ce80939072020e4c385a281031c345bf406b87ce007202dc57908a60202021c7390ef209fa00ec093003a026402d806b03a2010c3d787f70fea1ffc4658229025e086431f92850f2226cc8bc897b0462142c04186ed0a9e085c269879880b7016c00e809303a21034080815b01ae010c3fa8219045e1e441608295066202f436883cf12121e8410b410191961fdc02140f980fe01dc2fb855281af10e49324093813201ac085873900861ebc3da87b30fee1fd40978791052a1d6419886ed012602f48d396872d2a07ac0f880d711ba4bc41378173024a08cc22980ac81af0cc43ac83ad0ffe55ba05ec759052a1ebc39c82c911661ffc163409382ae232c1ed82090cd610e432090d280d71fcc021405b8fe604ca021c133013221a400e8157017a010c06b806b01260a5c5c68b7f1712190c48082e700b656440764093826621a405e804301ae01ac0ab8099003a08744c7810101da26ccac8887301261a54179409387a60072035c1570132007409a806b0c3e188c30680f905220e9c93d89bb0202024c1274101a50a48743218bb881af02f40858043026621a4097879102ae0264198829501061bbc378877f01ae00fc080843904123a2a080c7a101b619848e089ec81af04cc434812f0f221c3405640838f220cc406b4043826621a409787910dc2067c19880d7043a08340998869025e1e44370819f0a1613041058447017a055c00e863705ce03b40d182390f76)))) (q (q (ReplayFast.packedGroup 6 0x3c023823701671c6c151829f068a270417794c5109a28ba023c047254e2132023c9c1008d0286516833a811b03f493a4071876210dc14a823680ab0054585403b8f4a1eb43eb824f00a500b6557818a802b00eca24803b002a00b49fd805500e207ec0fc866704ae1cdc07984270ab613744ac968d00ae266c25f86e1038d01c600a802d01950156016803b00aa01a450b868080ab00ec94c8015005a4fec02c95cd00aa18cc0fb803d0c4e183c13382350422275c1e88343055e06b202ac03b25320164ae68015005a4fec07a94bf00aa25247f984370b4614e414a831502723a6427f80e8805b00b402c87f7011a20ac03880f90d1902363fb802d00b21f5c01d808d0c56168c2b885f3249a261c0508367021e0d1c34887f90df60ada046c02d0076252c2d180590fae0dac4dc8839046e04e42d580b304ad00b600a803b00d24b742d187d50ae217cc2cd855508ae01c40e085f30ae21f543fb92dd03161a044c3862b0652233c21c91ff005a1fe4412407190561f7a00ac03b106e21a400a894d03164b740b14015802a01a40388668802b4fec4348755106e00ec02c813703460aac21980150d461ce439b8237056d00563f98755106e005404680b8802b1cdc00a899b02ae02ec2b280ff0f1902ee3eb862b006202ecad285eb0b6900ee08680590fae048c3f0836b0216048cb80810d00b2048c3f0836b06ca0dc408e87d704ae576c01d80c30cce30f2061cb2b130e26e4061877f0a09048e12b8737024602fc9a3862c8247095c086805902ee479c3eb80bf114a3034512850509be13843ff85410b2219fa086c2572bb601a4336883700d219b443486690fbe168a085c285020d03be41c8286807300e4b3140ed8d6e06bc0da901081d710dc022803281c30af40d640a7808a10dc86b406f8e461c5c053831908aa034403740d99382515c29d81770101017e00f805e819719ac03440c3a8a22c3423d8554801b05e4858800d0fee202406f400d80c60dbc00680de816309c433540af8dbe02c42d1409990fe2962042c8592ba10206b21825a800f001c61840738b8e19aa00ec21303990026b5a81cb164d000600080d9031602040e880cb0ca6007441c8073046203843c8842b0012026433683f52086086449f89b70362085439b95db0c52109c2ad80af0d824a64042971f0d461714603802d10d9026600480010132032c061801c8013000406580990102074406c818b01c21e4421586cf10ea01cc33580090c1656cc10a40e18002032c06c818b01020744070821f0cd601a40c281650451038600e829f000220e40708131042d038604c80010196007406c80810a1e19b4061c0c30c12086a004c0010196085c26c80d9031602040e88653043e19c400493d881b3007400080cb000202040e8809900e608c431c80d90f221d3c20b91f3136e238c4c58247045209ac07040d98002026406c83452b6a10b40c282292b52000404081d10c7220e4209860b0d9e182410a887504361d9426993d90142087a070c447043103660398001046205a4076808103a2026406582290c720fdc1c9833f25ea1e4414f842d026502060a8805316ca0544039805301c600041188169019602640c5820901c218ec20890c1048609448638855085e043400a80d90cd101ce00e800101961ce403981d10eaa1fcc5b280e10b521f4c0c5819101da04ac10f810d048501ce03980010196212414c88390486094436086670fbe261c2f9813b090d01ce00080cb10620a6441c91bb03a2090c04c8251018618e410293ad0d821fa42b78191042e1364b7a89b5136648549ec81852b9a03bc1144009830a01a2000c0010132002446240018216007414c809910720004098819f17690006091860d22ee26cc00088730c461a545d38bd500c34eb42d14009813203ac5c181230fd6104c0a58081003a20e400080eb169e00ac3fb80ed0f9601cc137833f0646091c2238bd72a2e188c11c8249030e2e9c5ea87910ad20184004414b8552042a040c1230316106400080990c8e020448e844d0646112c1c88209003a03ac085814b04ee03b20a5c3f12b9a00bc51041238132052c0918151803a0a24056414b82a2052c0c580ed01320b344d6891d2e2e03845c641518296007441c81c5109621a48dd80ad0b461f7c964414b803a2d940e241238c1a2f6a002c005009e08ba073ca2d05161e3a014c739052a0b2419883ad12c600a41e7968e81c301c48dd866901c2081c11a810d0c120622070c071237619a4086883a80e302b48dd86650cbe21a441b801524a2265c26e807101b2270c10e407580ea052a043c7550fe61eda019c1bd010e062c02a820301c2419401e908f01ee4a947a29457041e27048ad817702da40ec92181a928ce00cc00e8c3322ae5a44a7191c10a5e168c0e380e681c306f407087552db904063aa93d681c3021c0c580e1007903a62d5956e81c30b8c102863f04cd021e0dc806981c2014c3eb808700d24b742d1859f257e057a06ac23723b501a607080530fae021c06a806881c3168c04380c325ba05740af807d00ee03a206ac209106e035420e8e9881ab03542ad80ac81ab20dc41c8087007e274473a841d184e048c72f4087810e08248dd843900a9021e0c585a3041226ac05691bb137a20e41bc868100aa1cdc01480d5068a09740438509156a) (q (ReplayFast.packedGroup 6 0x6410480590536009400a8437008a57540d685a317220764036403586d2590c1564031806200b412b800f0032082402c829b004a000c1058437008a0152018c015006d00b600a802d0d3200b40078015059600da016c0190412016400789c1004a005495388632b4a4f6c12b87d70536515c011873900061dbc09d87810f0a15743a4892909be217c13685f0804b008c00786ed0032005410494571382016414d803509c2137c2a080250a7603640be91da804b006410480590046003c376803509c2137c2a0875900061b04198802d0e72005416e80250466083c3378171024a1ecc02d9611006100d600c820900b2000c3ac800f0662515c01186ed0e7200540b082dd047652b40128f450b3a168a012c00f0e720cc400182dd0032008c37680f7020a5a3c60686e1234d008e0118257004a1c5c00c800f00060cc4104802d83c2078c18e40259072014c3dd87170032003c00a806900460cc4b1d8025008e476c040802d149637ac71a81a51ce900b63dc87af0f4e2cac4dc80211266076c03740259382515c38b8e3f2ac2235c0108aa2804720dc3dd88390032005402284371c5239ac0d381a51e1a02046ef4019801e0054011806900b2573401a802500321c5c39087bb04ae00b45a3963b0ab613ac2a1828b0fca00fc01e815301d500b600c8023002a2bf41388a4a80330054579800f004601a401680190e72000c01d855d006a016400a88dd297e2ef4606968f10321b841594019805a0094011800f00d20164ae68019086e07fa01dc025001e008c03480592b9a1d6402b402d804a003c011806900b2573400186c1005a1d643e48018805b00d4007802300d20164ae68739000600542ae84e109be15045668af304b6012c0e74025a376008e007802310d200ecae68025066200b2012c0230076018400795cd10d2000c00a8acd15e6009403d825b07360e7440c80570a16180c12b407b8fae21a43dd836100a221744dc8666804b003c00a8af3159a0b44ae688690e421c640c08c0d10321b84159825b04ca0d2422987330dee06dc0124061801e00ecae6802310d2005421c81170b7d00ee0118869001e000c02c8053007610f41e482210cd900ee029800f0e72008c43480590cd6005433686dd0ada210a011c023006b0054566800f002a0b2c579402d801e00547f98019008a0244045402380c220ac0078015004600b4ae68034805b20ac011806100b219ac21e8b2b0fee00ec48a802c80c320ac00780150eb206041d64057802a00d60228025886e16fa011c00f002a1d540c08b78801f00540118af3004a003c11b883900b20d1404185a3006a00940078237000609640f18b65004600544e594ef0a72582c12b4035804a01640078237068a56d4177800304b2077c0f18b6500460054ab0837d006314e44e54025821a008e01a800f000609643c98237107221ac01880ff09da01e403d80e3068a01a400a85a3130e015c05c8025004611e411f859d06f6206c04f4057a59203c41404035801e005402c803526425364b218023046e27041a2837b00c208fa01ac057001e00d45b2823680af0164007801501fe09b41a295b5014100d602c800f046e20e41a28083001e000c02c8259046e4a6400f8035011a07ec04b80ab103602dc02b8256815711cc04fc81d0f1d025e38f846c811b016400782371072000c12c87d7002a07d419787cc806b01640078035046e0d1417280152b824a641bd9371002a025c1768832806b016400782372bf606b2007c015159a003c00a89c1006a03f436f92a523b6262437595f8806b000c00792db026a005424b40338eaa21a43f9885a801f000c00a805900a60f1400780330b7a20e407e8793006100ce02c80150065003e02c8015001e00ce1048708801f014c00183c7069a4e1402c8069078a215448b814f045e1e4c41c818b25324c8401893c31415000e00a8003159a003c071800f00060054019823705460d1401a8af30e361c8c389886b0e4e301a019c00f0e361c8c019886b023d00ce0019700801f000c00a800f05862bca00cc015086e01143ce400f8006005456640038e4a1c6c3918015001e46ec00c85ef0dda10dc02280ed001e006439287230dda46ec38d85ef008a10dc4e08967002a0b0c15d95d50066000c5c881ac8033003c03489c128ae01648dd871b0e26005400c823700e20a8c152829f068a02cc3e082ef003e00d43c588d70066183c153403590321bac4df4019802a003c0348059003202348dd80bb006a027c353801104c5027e00a8437026a25fa01ac06900b20054afd8135092d006695382ef27b6476c1ba85bb2bf1003e00a800f011a006409a8237092d0066007808d002a08240f181e113820a7c0d68ac705de2e44055824d182e28040d28b1a801f0054007820903c607840ee81b9138221a4392871b0e460aa42f786ed12ce011401a82c305a60aecaea8c171816119c19688eb11ce22845688047013e1aa47df8fcf1fc600647f84047a54a2064082956e806b005400787250e3617bc43487230dda01144e089670412078c0f081dd00b206e415b8035008e012e38f88192add011e39187250e36005402581aa806b4a9c969400f8e4a1c6c00785ef00a6011c05d92a7006a476a05dc1f3109a55844b640478e4a1c6c2f780530e460b4c15d81f3109a55840c6837a801f) (ReplayFast.packedGroup 6 0xc0068007022a068404e801b013600743b4813d10ca04a4a608687017e0024aed8565190e199c00c401d800e006c05f80530f5e1ee44158785003a00e409a8e86803b0dc4077401b8006001c08a81a1013a095c007c7370a11001e0048007001e20ac40d851b0b45003e02987d70006007c00788ff0012001c00d801d00a61f5c001801f001e1a4c3ac800d14b2089c8f3820f019e068200fc01b0012001c029800304fa1c7c4e3861514b20076029823706d222ca00dc009000e014c0018045086e006c13e871f138e1854515401b803a003e0078009000e006c00688030fee2024403816b23ce1e3a00ec2570e6e000c02987d70d2623fc3cd400f80a60024003839b003600343eb800303ae07bc00782b70e6e180c00e801f0eb21d5c0228667135e1fdc47f401f80a61f5c00187b10f7a092c4038786803b014c00480070736003400d800f056e180c00181ed03de075c3dd882b1d1646d440c8045027e04b2007c0090036000c0f681ef03ae08dc8e180451d16002400d800303de07b411b91c3008a001c0eb800f1006435a007c0090036000c0f781ed046e470c022805303ae1f5c47f8a2a8013000c8dd94090555001e0048007001e0b843c095f8801f014c00e80d4800f002401284470036001c010801f00060034a6080530046003c0f680290b5600644138ac92bf2010c1bd91db0f1608dc15f96950a5223c2014c00303da03ec0db8118801f006c00480070042007c011802500060034a6081b900a61f5c112805d0052435c3b987ff001d00a600d8009000e00840128225003e008c02995f906f6476c11b82d11455008e012800303d607bc011402580a6009437882792bf20dea012c05313d21b840a34023886e1d64029831b2d0e056c038827f23b61dfcafc4021801a014c3eb80030fee417c41187730dc216ac15987670f0206dc010843703ce07ac0f780d70541008602987d720be1fdc411877f0f021b84159800d0b56000c010811b03ca57a4084402180a61f5c82f87f710461dfc3c0800d0b561b84001802103da034c0f840218fee06e402987d70006042402e88fe800f002400d800d00a61f5c00189d3044e49ac06e89c123ce083c0828007007a1fdc7e9905f00421dcc007c7670f79001e0dc8053001e476cafc86e1056606dc003400f846e09948e180a3008a001a004c00f046e0024ab093db0dbe02b461b80e48013003c00180090036003c11b8003004607bc0f68a2b23860112011cb2b2d6a0a3caed825680370824002400f801a003c52c956127b630dc4528256801f014c8ed83492bd2000a006c053000601f403b839d001a08dca9c800f1312476c37595f902fe2962007c07f00a60e74006823702f604e43eb8107001e000c03b9539028603e482f877f0dd6217c15b400f8e6e094a006c739001a014c3eb8003001e1e043b5882b003620143de401b8e72003400787811056000c3b5871500a603e43c1801b066201147f9839d05c2007408a817700be234c0cc400f8e720034029839d0006003c56495f9104e1dbc116801d86f60b148ed400f80a600341ce817f02f6003c06080cd1849003e39c801b066201147f980030ede0484063825b1455003639c801b00a60e743eb800d0dc21fd400788248037014c3eb808700050036006800f8bf6168a006c00d000a014c1ce8003001e07a400d400f801a001439c8053073a01f4001800f003e007408d81e503ce4fec4858045014e04643b6877f12462b24afc804d05a60dea00ec053073a006e0c185a2803300143ac87570a2d003e029839d0fae000c3fb80f920be054c3b380210f790036029839d00ee01f400189d3044e05fc0bb926b01ba082415589e90372089402e95a5001a07c400d820c801b014c1ce81b9055608941d58c310ce6007a004c52504b50016002819d00050016001800f001a00240028019003900160028009001a000c01790a922fe01cc2e7807700d6195a004c00d001e0014001802f0316002403a90a900ee54e404c4009801a003c00187d903161a0400480950005003600780030316045496e800d262a01d2006c005001e000c08a87d92b560064001800d00461eb43da83bf00c601444124023a7de000c1e0802501360444093400f800a000c3ec83b307761e4c0078115004615fc0068773004a044403380de804b000c9f49421130e037a011c00f25ba000c1dd83b3000a00bc3ec818b004641dc117826103fa04441d240238006512c007c00307661f64007868114b1003e0588003000a00bc00183b3080a062c0448085011e05248d6400580061f64011800f0006008c1d980048047008c00180250052351c854922b00ee0b840168a59254254e2016c023000600940148d472456209c08d95ab0fb20edc41a80a48053062c001801d01c602a4395401d80061f640c58a59018e1a0400e4025804a008c001942122ba2a1c3354009801228aa012c0030fb200940c540238316000c3ec8023004b11d405a8681165d008e001804f00330edc00187d90cda00563608256801f00a421e4003805a000c12b800f0032082402c8739002a02bc16f40158046095c0078031027600b40018019041201643eb829b002a00d413280250dbe1d242d14025801e00641048059053600540018257005a00d413289c1004a218c011803103aa114c019802d001e))) (q (ReplayFast.packedGroup 5 0x24006804f07660edc0058b65007a003c008956b002a1d6419980130f06006400d8a4d04020c841ce8175028d006e01e83330026036c29c800900061e0cb5a8019a93e010200ac00b000e00f40018009009e0ecc1db8195068a20e4aeb94c1149a5adcb15812f14ee433434186868023003c0058007007a000c004800d009e0edc00980110012001c373918701a20054b5983fa802b1d64003883909ea009a008c00b0012001c006804f001e0042009c00921990046003803d0012000c1fd90cd14862d54478852f0179003e00380030012003402783b710720052006c00700162d9400181971072003c00c80110f0a004c01e800d076e006c00ac01500910036003834510724fbc088800c80371dec3b780070d42000c0ca83450fae002446d84610036018c2fd85f910360dec53b8a4c803700241d24013800e0d140494011800e0d1441c80830032003c00480070016000c3eb803d002207b402486d3035a004c5a395af056e032403187ec8027001c36980090efe1b8440b966913b10046005803d001e002400888190efe205c2bd4011801e002c0048019002200f41d2800b003200240078011007a206c1584011800e1a8400181950fae00243bc876d0022236c24684610036007403185fb103628cc0098a4c803b001c00887d700062094a4f859c8037001c0018011076e1a840cb87d71072163427a84c708b2220c4124019801e001c0058b650fee200c400803d04ae001c001800901be0edc41c86c10a72199c1d287851491003e0038003068a20e41d981110016001c00183b300122d941a288390106037a006c009024e001a005c009000a21a400387f30012000c02783b31cb500260018227000e000c004800d0032002c007810301ba08244e0805905360ad419d834506f61d6419091a7276a45b2007c00d0032002c004800301ba08244e08c19001d002e00c800d0012000c4e98007001605f461d82090fae0d149c581d70202039c111945723ce242c0a081ad0eb63ec429c80c4803304149529561001a00643c18826801f016443180e0801b006c006810504124a94007401ba54e1dbc00180070f024f6c08180090412016414d81d3068a1a9c0508a2d076e051c190400d801a0066104800f8012001c00180590536074c37381ad068a54ec1bd87dd049a06cc089400d800e000c00588190fae4a446068c072a7642f41b49529001a003c421400d8006001c00592912a761f5c61d80090b3e003c2ce845b04550026001926b000604540bb813d000e5b3c1a28839130e0aac10481d328ae27048f380bf0dce0df40d68539018a097c37081be800f001c0018a5f04ae) (q (ReplayFast.packedGroup 2 0x1f5420283bd0a0e1a4c0a2808923fe0192006c0070012002c02c80050fe61d5441c80030e721c5415587d50f7d002e00480071072000c1a2800b07e2013c088802f10d200ac06f400b800e000c0058197068a1f5c004800d009e0edc1d9800f0f8206ec00b8b2b00f2088c0a68759066a59ba007c003000e) (ReplayFast.packedGroup 1 0x800900160164002800d0006508400382ab10d2135a006c00b001a038c00380090016016400287f31072000c15588692376)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38509 : (runProg 6 (evenMask 217) (s38509,get4 s38509 0) p38509).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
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
  have Z228 := (m.sepC 5 (by decide))
  have Z243 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z264 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z289 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z301 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z307 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z328 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z332 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z347 := (m.upC 7 0 [5, 3, 39] (by decide))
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
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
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
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z662 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z671 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z672 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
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
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1164 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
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
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2571 := (m.upC 49 0 [51, 53, 57] (by decide))
  have Z2575 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2577 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2580 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2600 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2601 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2721 := (m.upC 52 0 [53, 54] (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 60] (by decide))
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
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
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
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3915 := (m.poolC true [26] [1, 2] 1 0 (by decide))
  have Z3931 := (m.poolC true [38] [1, 2] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [1, 2] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [1, 2] 1 0 (by decide))
  have Z3974 := (m.poolC true [13, 14] [1] 1 0 (by decide))
  have Z3978 := (m.poolC true [13, 21] [1] 1 0 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3990 := (m.poolC true [13, 26] [1] 1 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4010 := (m.poolC true [13, 41] [1] 1 0 (by decide))
  have Z4018 := (m.poolC true [13, 44] [1] 1 0 (by decide))
  have Z4020 := (m.poolC true [13, 44] [2] 0 1 (by decide))
  have Z4022 := (m.poolC true [13, 47] [1] 1 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4026 := (m.poolC true [13, 49] [1] 1 0 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4048 := (m.poolC true [13, 62] [2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4090 := (m.poolC true [14, 44] [1] 1 0 (by decide))
  have Z4094 := (m.poolC true [14, 47] [1] 1 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4143 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4210 := (m.poolC true [22, 38] [1] 1 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4218 := (m.poolC true [22, 42] [1] 1 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4222 := (m.poolC true [22, 44] [1] 1 0 (by decide))
  have Z4226 := (m.poolC true [22, 47] [1] 1 0 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [2] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 38] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [1] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 38] [2] 0 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [1] 1 0 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4491 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4534 := (m.poolC true [38, 50] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 61] [2] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [1] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [2] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4736 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [13, 38, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [14, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [14, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [22, 38, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [38, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5903 := (m.poolC false [18] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5981 := (m.poolC false [5, 23] [48] 0 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5983 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5996 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6026 := (m.poolC false [5, 63] [48] 1 0 (by decide))
  have Z6028 := (m.poolC false [5, 63] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6098 := (m.poolC false [6, 63] [48] 1 0 (by decide))
  have Z6100 := (m.poolC false [6, 63] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 63] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 63] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [48] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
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
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [48] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [60] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 63] [48] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 63] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [48] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [27, 46] [48] 1 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [27, 63] [48] 1 0 (by decide))
  have Z6532 := (m.poolC false [27, 63] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [29, 63] [48] 1 0 (by decide))
  have Z6568 := (m.poolC false [29, 63] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6598 := (m.poolC false [30, 63] [48] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 63] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 63] [48] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 63] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 63] [48] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 63] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [48] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6686 := (m.poolC false [43, 63] [48] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 63] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6706 := (m.poolC false [46, 63] [48] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 63] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 63] [48] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 63] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [6, 10, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [6, 18, 46] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 63] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 29, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 30, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [27, 34, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [27, 46, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h16 h32 h46 h64 h78 h91 h96 h109 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u110 := (R u46 Z2348 46)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s38509 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R u124 Z3084 124),(R Z7021 u64 64),(R u1 Z9 1)⟩,⟨Z756,Z4104,Z756,Z756⟩,⟨(R Z1551 u78 78),(R Z4972 u112 112),(R Z1551 u78 78),(R Z1551 u78 78)⟩,⟨(R u46 Z2302 46),Z6058,(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨(R u68 Z173 68),Z3355,Z7320,(R u68 Z173 68)⟩,⟨(R u68 Z1008 68),(R Z4346 u91 91),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z1765,Z5266,Z1765,Z1765⟩,⟨(R u121 (R u117 Z2538 117) 121),(R Z6302 u16 16),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨(R u68 Z373 68),Z3581,Z7579,(R u68 Z373 68)⟩,⟨Z1160,(R Z4632 u109 109),Z1160,Z1160⟩,⟨Z1969,(R Z5501 u91 91),Z1969,Z1969⟩,⟨(R u53 Z2729 53),Z6512,(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u68 Z592 68),Z3793,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1343,(R (R Z4803 u78 78) u91 91),Z1343,Z1343⟩,⟨(R u46 Z2141 46),(R Z5769 u112 112),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨(R u120 Z2903 120),(R Z6749 u16 16),(R u120 Z2903 120),(R u120 Z2903 120)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u124 Z3100 124),(R Z7079 u16 16),(R u65 Z28 65)⟩,⟨Z864,Z4166,Z864,Z864⟩,⟨Z1568,(R Z5034 u109 109),Z1568,Z1568⟩,⟨(R u46 Z2361 46),Z6118,(R u46 Z2361 46),(R u46 Z2361 46)⟩⟩,⟨⟨Z228,Z3415,(R Z7418 u16 16),Z228⟩,⟨(R u117 Z1065 117),Z4414,(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z1815,(R Z5325 u91 91),Z1815,Z1815⟩,⟨Z2601,Z6350,Z2601,Z2601⟩⟩,⟨⟨(R u65 Z430 65),Z3621,Z7657,(R u65 Z430 65)⟩,⟨Z1181,Z4686,Z1181,Z1181⟩,⟨Z2002,(R Z5565 u109 109),Z2002,Z2002⟩,⟨(R u117 Z2749 117),Z6570,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R (R Z650 u78 78) u109 109),Z3868,(R (R Z650 u78 78) u109 109),(R (R Z650 u78 78) u109 109)⟩,⟨Z1447,(R Z4838 u78 78),Z1447,Z1447⟩,⟨Z2186,(R (R Z5817 u109 109) u112 112),Z2186,Z2186⟩,⟨(R u57 Z2928 57),Z6796,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z3205 u110 110),(R Z7173 u16 16),(R u4 (R u1 Z89 1) 4)⟩,⟨Z914,(R Z4226 u112 112),Z914,Z914⟩,⟨(R u32 Z1608 32),(R Z5150 u112 112),(R u32 Z1608 32),(R u32 Z1608 32)⟩,⟨Z2408,Z6184,Z2408,Z2408⟩⟩,⟨⟨Z291,Z3488,(R Z7444 u16 16),Z291⟩,⟨Z1108,(R Z4522 u109 109),Z1108,Z1108⟩,⟨(R u68 Z1851 68),(R Z5402 u112 112),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨Z2647,Z6412,Z2647,Z2647⟩⟩,⟨⟨(R Z491 u78 78),Z3690,(R Z7732 u64 64),(R Z491 u78 78)⟩,⟨(R u57 Z1242 57),(R Z4749 u78 78),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2023,(R Z5672 u109 109),Z2023,Z2023⟩,⟨(R u117 Z2787 117),Z6634,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨Z719,Z3935,Z719,Z719⟩,⟨Z1495,(R (R Z4860 u78 78) u109 109),Z1495,Z1495⟩,⟨Z2224,Z5903,Z2224,Z2224⟩,⟨(R u121 Z2944 121),(R Z6900 u64 64),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3261,Z7259,(R u4 Z157 4)⟩,⟨(R Z969 u91 91),Z4290,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u65 Z1703 65),Z5182,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2445,Z6238,Z2445,Z2445⟩⟩,⟨⟨Z330,Z3539,(R Z7480 u16 16),Z330⟩,⟨Z1127,Z4584,Z1127,Z1127⟩,⟨(R u117 Z1907 117),(R (R Z5466 u91 91) u112 112),(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u124 (R u120 Z2697 120) 124),Z6460,(R u124 (R u120 Z2697 120) 124),(R u124 (R u120 Z2697 120) 124)⟩⟩,⟨⟨Z546,Z3739,Z7815,Z546⟩,⟨Z1315,(R (R Z4776 u78 78) u109 109),Z1315,Z1315⟩,⟨(R u120 Z2066 120),Z5719,(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u117 Z2846 117),(R Z6688 u64 64),(R u117 Z2846 117),(R u117 Z2846 117)⟩⟩,⟨⟨Z740,(R (R Z4022 u78 78) u112 112),Z740,Z740⟩,⟨(R u32 Z1513 32),(R (R Z4887 u78 78) u112 112),(R u32 Z1513 32),(R u32 Z1513 32)⟩,⟨Z2243,Z5998,Z2243,Z2243⟩,⟨(R u121 Z2981 121),(R (R Z6945 u16 16) u64 64),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u124 Z3088 124),(R Z7036 u64 64),(R u1 Z13 1)⟩,⟨(R (R (R Z807 u78 78) u96 96) u112 112),Z4122,(R (R (R Z807 u78 78) u96 96) u112 112),(R (R (R Z807 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1555 32),Z5003,(R u32 Z1555 32),(R u32 Z1555 32)⟩,⟨(R u46 Z2349 46),Z6074,(R u46 Z2349 46),(R u46 Z2349 46)⟩⟩,⟨⟨(R u1 Z180 1),Z3373,Z7344,(R u1 Z180 1)⟩,⟨(R u68 Z1015 68),(R Z4366 u91 91),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨Z1782,Z5284,Z1782,Z1782⟩,⟨Z2560,(R Z6314 u16 16),Z2560,Z2560⟩⟩,⟨⟨Z384,Z3591,Z7597,Z384⟩,⟨Z1164,(R Z4648 u109 109),Z1164,Z1164⟩,⟨(R Z1974 u110 110),Z5526,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u53 Z2736 53),(R Z6532 u64 64),(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨Z603,Z3801,Z603,Z603⟩,⟨Z1355,(R (R Z4808 u78 78) u91 91),Z1355,Z1355⟩,⟨Z2151,Z5778,Z2151,Z2151⟩,⟨(R u120 Z2907 120),Z6769,(R u120 Z2907 120),(R u120 Z2907 120)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u124 Z3104 124),(R Z7094 u64 64),(R u65 Z32 65)⟩,⟨Z887,Z4184,Z887,Z887⟩,⟨Z1572,Z5045,Z1572,Z1572⟩,⟨(R u46 Z2365 46),Z6136,(R u46 Z2365 46),(R u46 Z2365 46)⟩⟩,⟨⟨Z250,Z3422,(R Z7426 u16 16),Z250⟩,⟨Z1076,Z4474,Z1076,Z1076⟩,⟨(R u4 Z1822 4),Z5338,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2607,Z6364,Z2607,Z2607⟩⟩,⟨⟨Z459,Z3637,(R Z7677 u64 64),Z459⟩,⟨(R u32 Z1190 32),Z4692,(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2007,(R Z5571 u112 112),Z2007,Z2007⟩,⟨(R u53 Z2758 53),Z6592,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u46 Z659 46),Z3876,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1470,(R (R Z4842 u78 78) u112 112),Z1470,Z1470⟩,⟨Z2194,(R Z5826 u109 109),Z2194,Z2194⟩,⟨(R u121 Z2932 121),(R Z6828 u64 64),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3211,(R Z7192 u16 16),(R u68 (R u65 Z115 65) 68)⟩,⟨Z935,Z4246,Z935,Z935⟩,⟨(R (R u32 Z1628 32) u64 64),(R Z5158 u112 112),(R (R u32 Z1628 32) u64 64),(R (R u32 Z1628 32) u64 64)⟩,⟨Z2412,Z6198,Z2412,Z2412⟩⟩,⟨⟨Z304,Z3495,(R (R Z7452 u16 16) u64 64),Z304⟩,⟨Z1115,Z4530,Z1115,Z1115⟩,⟨(R u68 Z1859 68),Z5411,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2660,Z6422,Z2660,Z2660⟩⟩,⟨⟨Z514,Z3718,(R Z7758 u64 64),Z514⟩,⟨(R u121 Z1271 121),(R Z4756 u78 78),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2027,(R Z5685 u109 109),Z2027,Z2027⟩,⟨(R u53 Z2818 53),(R Z6650 u64 64),(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z723,(R Z3982 u78 78),Z723,Z723⟩,⟨Z1499,(R Z4867 u78 78),Z1499,Z1499⟩,⟨Z2230,Z5966,Z2230,Z2230⟩,⟨(R u57 Z2952 57),(R Z6917 u16 16),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R u124 (R u120 Z3295 120) 124),Z7275,(R u68 Z161 68)⟩,⟨(R u4 Z978 4),Z4308,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1734,Z5207,Z1734,Z1734⟩,⟨(R (R Z2449 u109 109) u112 112),Z6258,(R (R Z2449 u109 109) u112 112),(R (R Z2449 u109 109) u112 112)⟩⟩,⟨⟨(R u4 Z335 4),Z3546,Z7492,(R u4 Z335 4)⟩,⟨Z1132,(R Z4592 u109 109),Z1132,Z1132⟩,⟨Z1924,(R Z5479 u91 91),Z1924,Z1924⟩,⟨(R u124 Z2701 124),Z6474,(R u124 Z2701 124),(R u124 Z2701 124)⟩⟩,⟨⟨(R u4 Z560 4),Z3753,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1325,(R (R Z4784 u78 78) u91 91),Z1325,Z1325⟩,⟨Z2083,(R (R Z5725 u109 109) u112 112),Z2083,Z2083⟩,⟨(R u120 Z2891 120),(R Z6708 u64 64),(R u120 Z2891 120),(R u120 Z2891 120)⟩⟩,⟨⟨Z744,(R Z4042 u78 78),Z744,Z744⟩,⟨Z1517,(R Z4896 u78 78),Z1517,Z1517⟩,⟨Z2264,Z6018,Z2264,Z2264⟩,⟨(R u57 Z3011 57),Z6968,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u124 Z3092 124),Z7059,(R u1 Z18 1)⟩,⟨Z811,Z4136,Z811,Z811⟩,⟨(R u32 Z1559 32),Z5011,(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R u46 Z2353 46),Z6090,(R u46 Z2353 46),(R u46 Z2353 46)⟩⟩,⟨⟨(R u65 Z207 65),Z3382,(R Z7369 u64 64),(R u65 Z207 65)⟩,⟨(R u53 Z1032 53),Z4382,(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1790,(R Z5296 u112 112),Z1790,Z1790⟩,⟨Z2577,(R Z6326 u16 16),Z2577,Z2577⟩⟩,⟨⟨(R u1 Z398 1),Z3596,(R Z7604 u64 64),(R u1 Z398 1)⟩,⟨Z1172,(R Z4654 u112 112),Z1172,Z1172⟩,⟨Z1982,(R Z5544 u112 112),Z1982,Z1982⟩,⟨(R u117 Z2740 117),Z6542,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z620,Z3830,Z620,Z620⟩,⟨Z1394,(R Z4815 u78 78),Z1394,Z1394⟩,⟨Z2171,(R Z5794 u109 109),Z2171,Z2171⟩,⟨(R u120 Z2911 120),(R Z6780 u16 16),(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R u57 (R u53 Z3122 53) 57),(R Z7117 u64 64),(R u4 (R u1 Z37 1) 4)⟩,⟨Z892,(R Z4196 u91 91),Z892,Z892⟩,⟨Z1595,Z5086,Z1595,Z1595⟩,⟨(R u46 Z2370 46),Z6150,(R u46 Z2370 46),(R u46 Z2370 46)⟩⟩,⟨⟨Z264,Z3428,(R Z7432 u16 16),Z264⟩,⟨Z1090,(R Z4488 u112 112),Z1090,Z1090⟩,⟨(R u4 Z1831 4),Z5380,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨Z2611,Z6378,Z2611,Z2611⟩⟩,⟨⟨Z466,Z3644,Z7695,Z466⟩,⟨(R u120 Z1212 120),Z4708,(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2012,Z5586,Z2012,Z2012⟩,⟨(R u53 Z2763 53),Z6602,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z669,Z3881,Z669,Z669⟩,⟨Z1475,(R Z4849 u78 78),Z1475,Z1475⟩,⟨Z2210,(R Z5842 u112 112),Z2210,Z2210⟩,⟨(R u121 Z2936 121),(R Z6855 u64 64),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),(R Z3235 u64 64),(R Z7200 u16 16),(R u4 Z144 4)⟩,⟨Z944,(R Z4254 u91 91),Z944,Z944⟩,⟨Z1659,(R Z5166 u109 109),Z1659,Z1659⟩,⟨Z2416,Z6210,Z2416,Z2416⟩⟩,⟨⟨Z315,Z3503,(R Z7456 u16 16),Z315⟩,⟨Z1119,Z4548,Z1119,Z1119⟩,⟨(R u68 Z1864 68),(R (R Z5424 u91 91) u112 112),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2666,Z6430,Z2666,Z2666⟩⟩,⟨⟨Z523,Z3725,Z7769,Z523⟩,⟨Z1288,(R (R Z4761 u78 78) u112 112),Z1288,Z1288⟩,⟨Z2031,(R Z5692 u112 112),Z2031,Z2031⟩,⟨(R u53 Z2822 53),Z6664,(R u53 Z2822 53),(R u53 Z2822 53)⟩⟩,⟨⟨Z732,(R Z3988 u78 78),Z732,Z732⟩,⟨(R u32 Z1503 32),(R Z4875 u78 78),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2235,Z5978,Z2235,Z2235⟩,⟨(R u124 (R u121 Z2973 121) 124),(R Z6934 u16 16),(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3327,(R Z7293 u16 16),(R u68 Z165 68)⟩,⟨(R u4 Z986 4),(R Z4326 u91 91),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1744,(R Z5221 u91 91),Z1744,Z1744⟩,⟨(R Z2453 u109 109),Z6270,(R Z2453 u109 109),(R Z2453 u109 109)⟩⟩,⟨⟨(R u4 Z347 4),Z3566,Z7514,(R u4 Z347 4)⟩,⟨Z1137,Z4604,Z1137,Z1137⟩,⟨(R u46 Z1939 46),(R (R Z5483 u91 91) u109 109),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u124 (R u120 Z2710 120) 124),(R Z6490 u64 64),(R u124 (R u120 Z2710 120) 124),(R u124 (R u120 Z2710 120) 124)⟩⟩,⟨⟨(R u68 Z577 68),Z3763,(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1331,(R (R Z4792 u78 78) u112 112),Z1331,Z1331⟩,⟨(R u121 Z2112 121),(R Z5736 u112 112),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u120 Z2895 120),Z6718,(R u120 Z2895 120),(R u120 Z2895 120)⟩⟩,⟨⟨Z748,Z4050,Z748,Z748⟩,⟨Z1531,Z4936,Z1531,Z1531⟩,⟨Z2270,(R Z6028 u64 64),Z2270,Z2270⟩,⟨(R u57 Z3015 57),Z6983,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u124 Z3096 124),(R Z7069 u16 16),(R u65 Z23 65)⟩,⟨(R u65 Z845 65),Z4150,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1563 32),(R Z5021 u109 109),(R u32 Z1563 32),(R u32 Z1563 32)⟩,⟨(R u46 Z2357 46),(R Z6100 u64 64),(R u46 Z2357 46),(R u46 Z2357 46)⟩⟩,⟨⟨(R u65 Z214 65),Z3388,(R Z7411 u16 16),(R u65 Z214 65)⟩,⟨(R u117 Z1058 117),Z4398,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1805,Z5312,Z1805,Z1805⟩,⟨Z2585,(R Z6340 u16 16),Z2585,Z2585⟩⟩,⟨⟨(R u65 Z422 65),Z3616,(R Z7642 u64 64),(R u65 Z422 65)⟩,⟨Z1177,(R Z4670 u112 112),Z1177,Z1177⟩,⟨Z1995,Z5558,Z1995,Z1995⟩,⟨(R u117 Z2744 117),Z6562,(R u117 Z2744 117),(R u117 Z2744 117)⟩⟩,⟨⟨(R Z646 u78 78),Z3841,(R Z646 u78 78),(R Z646 u78 78)⟩,⟨(R Z1418 u60 60),(R Z4820 u78 78),(R Z1418 u60 60),(R Z1418 u60 60)⟩,⟨Z2182,(R Z5800 u112 112),Z2182,Z2182⟩,⟨(R u57 Z2920 57),(R Z6785 u16 16),(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R u121 (R u117 Z3149 117) 121),(R Z7136 u64 64),(R u68 (R u65 Z63 65) 68)⟩,⟨Z901,Z4214,Z901,Z901⟩,⟨(R (R Z1602 u91 91) u96 96),Z5109,(R (R Z1602 u91 91) u96 96),(R (R Z1602 u91 91) u96 96)⟩,⟨Z2404,(R Z6166 u64 64),Z2404,Z2404⟩⟩,⟨⟨(R Z279 u78 78),Z3446,(R Z7439 u16 16),(R Z279 u78 78)⟩,⟨Z1103,Z4510,Z1103,Z1103⟩,⟨(R u4 Z1837 4),(R Z5395 u109 109),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨Z2635,(R Z6400 u64 64),Z2635,Z2635⟩⟩,⟨⟨Z482,Z3652,Z7702,Z482⟩,⟨(R u120 Z1224 120),(R Z4737 u78 78),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2018,(R Z5664 u109 109),Z2018,Z2018⟩,⟨(R u120 (R u117 Z2783 117) 120),Z6622,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z705,Z3885,Z705,Z705⟩,⟨Z1484,(R Z4854 u78 78),Z1484,Z1484⟩,⟨Z2220,Z5855,Z2220,Z2220⟩,⟨(R u121 Z2940 121),(R Z6886 u16 16),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3257,Z7235,(R u4 Z152 4)⟩,⟨(R Z964 u91 91),Z4274,(R Z964 u91 91),(R Z964 u91 91)⟩,⟨(R u65 Z1692 65),(R Z5172 u112 112),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2420,Z6224,Z2420,Z2420⟩⟩,⟨⟨Z322,Z3531,(R Z7462 u16 16),Z322⟩,⟨Z1123,Z4567,Z1123,Z1123⟩,⟨(R u53 Z1885 53),(R (R Z5456 u91 91) u109 109),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R (R Z2691 u56 56) u60 60),(R Z6446 u64 64),(R (R Z2691 u56 56) u60 60),(R (R Z2691 u56 56) u60 60)⟩⟩,⟨⟨Z541,Z3730,Z7784,Z541⟩,⟨Z1305,(R Z4767 u78 78),Z1305,Z1305⟩,⟨(R Z2056 u56 56),Z5707,(R Z2056 u56 56),(R Z2056 u56 56)⟩,⟨(R u120 (R u117 Z2836 117) 120),Z6678,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩⟩,⟨⟨Z736,(R Z4008 u78 78),Z736,Z736⟩,⟨Z1509,(R (R Z4881 u78 78) u109 109),Z1509,Z1509⟩,⟨Z2239,Z5986,Z2239,Z2239⟩,⟨(R u121 Z2977 121),(R Z6939 u16 16),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3341,(R Z7297 u16 16),(R u68 Z169 68)⟩,⟨(R u68 Z999 68),(R (R Z4338 u91 91) u109 109),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1761,Z5257,Z1761,Z1761⟩,⟨(R u46 Z2465 46),(R Z6290 u64 64),(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u68 Z366 68),Z3574,(R Z7538 u64 64),(R u68 Z366 68)⟩,⟨Z1153,(R (R Z4624 u109 109) u112 112),Z1153,Z1153⟩,⟨Z1957,(R (R Z5489 u91 91) u112 112),Z1957,Z1957⟩,⟨(R u53 Z2724 53),Z6500,(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u68 Z586 68),Z3786,(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1337,(R Z4798 u78 78),Z1337,Z1337⟩,⟨(R u121 Z2125 121),Z5759,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u120 Z2899 120),(R Z6733 u16 16),(R u120 Z2899 120),(R u120 Z2899 120)⟩⟩,⟨⟨Z752,Z4086,Z752,Z752⟩,⟨(R (R Z1547 u78 78) u96 96),(R Z4955 u91 91),(R (R Z1547 u78 78) u96 96),(R (R Z1547 u78 78) u96 96)⟩,⟨(R u124 Z2282 124),(R Z6044 u16 16),(R u124 Z2282 124),(R u124 Z2282 124)⟩,⟨(R u121 Z3036 121),Z7004,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u124 Z3085 124),(R Z7026 u64 64),(R u1 Z10 1)⟩,⟨Z757,Z4114,Z757,Z757⟩,⟨(R (R Z1552 u78 78) u96 96),Z4978,(R (R Z1552 u78 78) u96 96),(R (R Z1552 u78 78) u96 96)⟩,⟨(R u46 Z2304 46),Z6066,(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u68 Z174 68),Z3357,Z7323,(R u68 Z174 68)⟩,⟨(R u68 Z1010 68),(R Z4350 u91 91),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨Z1768,Z5276,Z1768,Z1768⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z6306 u16 16),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R u68 Z377 68),Z3585,Z7580,(R u68 Z377 68)⟩,⟨Z1161,(R Z4642 u109 109),Z1161,Z1161⟩,⟨(R Z1971 u110 110),(R Z5502 u91 91),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u53 Z2731 53),Z6522,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨Z595,Z3794,Z595,Z595⟩,⟨Z1346,(R (R (R Z4805 u78 78) u91 91) u109 109),Z1346,Z1346⟩,⟨Z2145,(R Z5772 u112 112),Z2145,Z2145⟩,⟨(R u120 Z2904 120),Z6755,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u124 Z3101 124),(R (R Z7081 u16 16) u64 64),(R u65 Z29 65)⟩,⟨Z871,Z4167,Z871,Z871⟩,⟨Z1569,(R Z5035 u109 109),Z1569,Z1569⟩,⟨(R u46 Z2362 46),Z6122,(R u46 Z2362 46),(R u46 Z2362 46)⟩⟩,⟨⟨Z243,Z3417,(R (R Z7422 u16 16) u64 64),Z243⟩,⟨(R u117 Z1067 117),Z4416,(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z1816,(R Z5326 u91 91),Z1816,Z1816⟩,⟨Z2602,Z6354,Z2602,Z2602⟩⟩,⟨⟨(R u65 Z431 65),Z3632,(R Z7659 u64 64),(R u65 Z431 65)⟩,⟨Z1182,Z4688,Z1182,Z1182⟩,⟨Z2003,(R Z5566 u112 112),Z2003,Z2003⟩,⟨(R u117 Z2750 117),Z6578,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨(R Z651 u109 109),Z3873,(R Z651 u109 109),(R Z651 u109 109)⟩,⟨Z1450,(R Z4839 u78 78),Z1450,Z1450⟩,⟨(R Z2187 u110 110),(R (R Z5818 u109 109) u112 112),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u57 Z2929 57),Z6806,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3206,(R Z7188 u16 16),(R u4 (R u1 Z90 1) 4)⟩,⟨Z915,Z4230,Z915,Z915⟩,⟨(R u32 Z1611 32),Z5155,(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨Z2409,Z6186,Z2409,Z2409⟩⟩,⟨⟨Z301,Z3489,(R Z7447 u16 16),Z301⟩,⟨Z1110,(R Z4524 u109 109),Z1110,Z1110⟩,⟨(R u68 Z1853 68),Z5406,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨Z2649,Z6414,Z2649,Z2649⟩⟩,⟨⟨(R Z492 u78 78),Z3691,(R Z7740 u64 64),(R Z492 u78 78)⟩,⟨(R u57 Z1248 57),(R Z4752 u78 78),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2024,(R Z5673 u112 112),Z2024,Z2024⟩,⟨(R u117 Z2788 117),Z6642,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z720,Z3971,Z720,Z720⟩,⟨Z1496,(R (R Z4861 u78 78) u112 112),Z1496,Z1496⟩,⟨Z2225,Z5954,Z2225,Z2225⟩,⟨(R u121 Z2945 121),(R Z6902 u16 16),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3263,Z7260,(R u4 Z158 4)⟩,⟨Z970,Z4291,Z970,Z970⟩,⟨Z1706,Z5185,Z1706,Z1706⟩,⟨Z2446,Z6242,Z2446,Z2446⟩⟩,⟨⟨Z332,Z3540,(R (R Z7482 u16 16) u64 64),Z332⟩,⟨Z1128,Z4586,Z1128,Z1128⟩,⟨(R u117 Z1909 117),(R Z5471 u91 91),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u120 Z2698 120),Z6462,(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u4 Z548 4),Z3741,(R Z7822 u64 64),(R u4 Z548 4)⟩,⟨Z1317,(R (R Z4777 u78 78) u112 112),Z1317,Z1317⟩,⟨(R u120 Z2068 120),Z5720,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨(R u117 Z2847 117),Z6702,(R u117 Z2847 117),(R u117 Z2847 117)⟩⟩,⟨⟨Z741,(R (R Z4024 u78 78) u112 112),Z741,Z741⟩,⟨(R u32 Z1514 32),(R (R Z4888 u78 78) u112 112),(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2247,Z6002,Z2247,Z2247⟩,⟨(R u121 Z2982 121),Z6950,(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u124 Z3089 124),(R Z7038 u16 16),(R u1 Z14 1)⟩,⟨(R (R (R Z808 u78 78) u96 96) u112 112),Z4126,(R (R (R Z808 u78 78) u96 96) u112 112),(R (R (R Z808 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1556 32),(R Z5004 u109 109),(R u32 Z1556 32),(R u32 Z1556 32)⟩,⟨(R u46 Z2350 46),Z6078,(R u46 Z2350 46),(R u46 Z2350 46)⟩⟩,⟨⟨(R u1 Z186 1),Z3375,Z7353,(R u1 Z186 1)⟩,⟨(R u68 Z1016 68),(R Z4368 u91 91),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1787,(R (R Z5285 u109 109) u112 112),Z1787,Z1787⟩,⟨Z2571,(R Z6316 u16 16),Z2571,Z2571⟩⟩,⟨⟨Z387,Z3593,Z7599,Z387⟩,⟨Z1165,(R Z4650 u112 112),Z1165,Z1165⟩,⟨(R Z1975 u110 110),(R Z5534 u109 109),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u117 Z2737 117),Z6534,(R u117 Z2737 117),(R u117 Z2737 117)⟩⟩,⟨⟨Z609,Z3803,Z609,Z609⟩,⟨Z1358,(R (R Z4811 u78 78) u91 91),Z1358,Z1358⟩,⟨(R u46 Z2154 46),Z5782,(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨(R u120 Z2908 120),Z6776,(R u120 Z2908 120),(R u120 Z2908 120)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3105,Z7095,(R u65 Z33 65)⟩,⟨Z888,Z4186,Z888,Z888⟩,⟨Z1573,(R Z5066 u112 112),Z1573,Z1573⟩,⟨(R u46 Z2366 46),Z6138,(R u46 Z2366 46),(R u46 Z2366 46)⟩⟩,⟨⟨Z251,Z3424,(R Z7428 u16 16),Z251⟩,⟨Z1082,Z4478,Z1082,Z1082⟩,⟨(R u4 Z1825 4),Z5339,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨Z2608,Z6366,Z2608,Z2608⟩⟩,⟨⟨Z461,Z3639,(R Z7681 u64 64),Z461⟩,⟨(R u32 Z1196 32),Z4702,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨Z2008,Z5575,Z2008,Z2008⟩,⟨(R u53 Z2760 53),Z6594,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨Z660,Z3877,Z660,Z660⟩,⟨Z1471,(R Z4844 u78 78),Z1471,Z1471⟩,⟨Z2196,(R Z5831 u109 109),Z2196,Z2196⟩,⟨(R u121 Z2933 121),Z6830,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z3232 u64 64),(R Z7193 u16 16),(R u68 (R u65 Z116 65) 68)⟩,⟨Z938,Z4248,Z938,Z938⟩,⟨(R (R u32 (R Z1629 u16 16) 32) u64 64),Z5163,(R (R u32 (R Z1629 u16 16) 32) u64 64),(R (R u32 (R Z1629 u16 16) 32) u64 64)⟩,⟨Z2413,Z6200,Z2413,Z2413⟩⟩,⟨⟨Z306,Z3498,(R Z7453 u16 16),Z306⟩,⟨Z1116,Z4532,Z1116,Z1116⟩,⟨(R u68 Z1860 68),Z5417,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2661,Z6424,Z2661,Z2661⟩⟩,⟨⟨Z515,Z3719,(R Z7762 u64 64),Z515⟩,⟨(R u121 Z1279 121),(R Z4757 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2028,(R Z5686 u109 109),Z2028,Z2028⟩,⟨(R u53 Z2819 53),(R Z6652 u64 64),(R u53 Z2819 53),(R u53 Z2819 53)⟩⟩,⟨⟨Z724,(R Z3984 u78 78),Z724,Z724⟩,⟨Z1500,(R (R Z4868 u78 78) u109 109),Z1500,Z1500⟩,⟨Z2232,(R Z5970 u16 16),Z2232,Z2232⟩,⟨(R u57 Z2953 57),Z6919,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R u124 (R u120 Z3301 120) 124),Z7280,(R u68 Z162 68)⟩,⟨(R u4 Z980 4),Z4310,(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1736,(R Z5208 u91 91),Z1736,Z1736⟩,⟨(R (R Z2450 u109 109) u112 112),Z6260,(R (R Z2450 u109 109) u112 112),(R (R Z2450 u109 109) u112 112)⟩⟩,⟨⟨(R u4 Z340 4),Z3547,Z7494,(R u4 Z340 4)⟩,⟨Z1134,(R Z4594 u112 112),Z1134,Z1134⟩,⟨Z1931,(R Z5480 u91 91),Z1931,Z1931⟩,⟨(R u124 (R u120 Z2703 120) 124),Z6482,(R u124 (R u120 Z2703 120) 124),(R u124 (R u120 Z2703 120) 124)⟩⟩,⟨⟨(R u4 Z561 4),Z3754,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1326,(R Z4785 u78 78),Z1326,Z1326⟩,⟨(R u57 Z2086 57),(R Z5730 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u120 Z2892 120),(R Z6710 u64 64),(R u120 Z2892 120),(R u120 Z2892 120)⟩⟩,⟨⟨Z745,(R Z4044 u78 78),Z745,Z745⟩,⟨Z1518,(R Z4897 u78 78),Z1518,Z1518⟩,⟨(R Z2266 u60 60),Z6020,(R Z2266 u60 60),(R Z2266 u60 60)⟩,⟨(R u57 Z3012 57),(R Z6970 u64 64),(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u124 Z3093 124),Z7065,(R u65 Z20 65)⟩,⟨(R u1 Z814 1),Z4142,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 Z1560 32),(R Z5013 u109 109),(R u32 Z1560 32),(R u32 Z1560 32)⟩,⟨(R u46 Z2354 46),Z6092,(R u46 Z2354 46),(R u46 Z2354 46)⟩⟩,⟨⟨(R u65 Z208 65),Z3384,(R Z7399 u16 16),(R u65 Z208 65)⟩,⟨(R u53 Z1038 53),Z4386,(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z1796,(R Z5297 u112 112),Z1796,Z1796⟩,⟨Z2580,(R Z6328 u16 16),Z2580,Z2580⟩⟩,⟨⟨(R u65 Z415 65),Z3613,Z7605,(R u65 Z415 65)⟩,⟨Z1174,(R Z4656 u112 112),Z1174,Z1174⟩,⟨Z1984,(R Z5551 u109 109),Z1984,Z1984⟩,⟨(R u117 Z2741 117),Z6544,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z621,Z3833,Z621,Z621⟩,⟨(R u32 Z1395 32),(R Z4816 u78 78),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨Z2176,(R Z5795 u109 109),Z2176,Z2176⟩,⟨(R u57 Z2914 57),(R Z6781 u16 16),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R u57 (R u53 Z3123 53) 57),Z7118,(R u4 (R u1 Z38 1) 4)⟩,⟨Z895,Z4198,Z895,Z895⟩,⟨Z1599,Z5087,Z1599,Z1599⟩,⟨Z2401,Z6158,Z2401,Z2401⟩⟩,⟨⟨Z270,Z3430,(R (R Z7433 u16 16) u64 64),Z270⟩,⟨Z1098,Z4490,Z1098,Z1098⟩,⟨(R u4 Z1833 4),Z5381,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨Z2613,Z6382,Z2613,Z2613⟩⟩,⟨⟨Z469,Z3645,(R Z7696 u64 64),Z469⟩,⟨(R u120 Z1215 120),Z4730,(R u120 Z1215 120),(R u120 Z1215 120)⟩,⟨Z2013,(R Z5655 u109 109),Z2013,Z2013⟩,⟨(R u120 (R u117 Z2780 117) 120),Z6606,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨(R u46 Z670 46),Z3882,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1476,(R Z4850 u78 78),Z1476,Z1476⟩,⟨Z2216,(R Z5845 u112 112),Z2216,Z2216⟩,⟨(R u121 Z2937 121),(R Z6862 u64 64),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3237,(R (R Z7201 u16 16) u64 64),(R u4 Z145 4)⟩,⟨Z947,Z4258,Z947,Z947⟩,⟨(R u1 Z1663 1),(R Z5167 u109 109),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2417,Z6212,Z2417,Z2417⟩⟩,⟨⟨Z316,Z3505,(R Z7458 u16 16),Z316⟩,⟨Z1120,(R Z4558 u109 109),Z1120,Z1120⟩,⟨Z1871,(R Z5429 u91 91),Z1871,Z1871⟩,⟨Z2669,Z6438,Z2669,Z2669⟩⟩,⟨⟨Z526,Z3726,Z7771,Z526⟩,⟨Z1299,(R Z4762 u78 78),Z1299,Z1299⟩,⟨Z2052,Z5693,Z2052,Z2052⟩,⟨(R u120 (R u117 Z2833 117) 120),Z6666,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩⟩,⟨⟨Z733,(R (R Z3990 u78 78) u91 91),Z733,Z733⟩,⟨(R u32 Z1504 32),(R (R (R Z4876 u78 78) u109 109) u112 112),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2236,Z5981,Z2236,Z2236⟩,⟨(R u124 (R u121 Z2974 121) 124),(R Z6935 u16 16),(R u124 (R u121 Z2974 121) 124),(R u124 (R u121 Z2974 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3331,(R Z7294 u16 16),(R u68 Z166 68)⟩,⟨(R u4 Z987 4),(R Z4327 u91 91),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1749,(R Z5227 u109 109),Z1749,Z1749⟩,⟨(R u46 Z2455 46),Z6272,(R u46 Z2455 46),(R u46 Z2455 46)⟩⟩,⟨⟨(R u4 Z353 4),Z3568,Z7515,(R u4 Z353 4)⟩,⟨Z1139,Z4614,Z1139,Z1139⟩,⟨(R u46 Z1942 46),(R (R Z5486 u91 91) u109 109),(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u53 Z2721 53),(R Z6492 u64 64),(R u53 Z2721 53),(R u53 Z2721 53)⟩⟩,⟨⟨(R u68 Z580 68),Z3775,(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1334,(R Z4793 u78 78),Z1334,Z1334⟩,⟨(R u121 Z2117 121),(R Z5737 u112 112),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u120 Z2896 120),Z6719,(R u120 Z2896 120),(R u120 Z2896 120)⟩⟩,⟨⟨Z749,Z4054,Z749,Z749⟩,⟨Z1533,Z4941,Z1533,Z1533⟩,⟨(R u124 Z2271 124),Z6030,(R u124 Z2271 124),(R u124 Z2271 124)⟩,⟨(R u124 (R u121 Z3026 121) 124),(R Z6991 u64 64),(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u124 Z3097 124),(R Z7070 u16 16),(R u65 Z24 65)⟩,⟨(R u65 Z849 65),Z4154,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1564,(R Z5022 u112 112),Z1564,Z1564⟩,⟨(R u46 Z2358 46),Z6106,(R u46 Z2358 46),(R u46 Z2358 46)⟩⟩,⟨⟨(R u65 Z218 65),Z3390,(R Z7412 u16 16),(R u65 Z218 65)⟩,⟨(R u117 Z1059 117),Z4400,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1808,(R Z5313 u91 91),Z1808,Z1808⟩,⟨Z2598,(R Z6342 u16 16),Z2598,Z2598⟩⟩,⟨⟨(R u65 Z424 65),Z3617,(R Z7651 u64 64),(R u65 Z424 65)⟩,⟨Z1178,(R Z4672 u112 112),Z1178,Z1178⟩,⟨Z1998,(R (R Z5559 u109 109) u112 112),Z1998,Z1998⟩,⟨(R u117 Z2745 117),Z6564,(R u117 Z2745 117),(R u117 Z2745 117)⟩⟩,⟨⟨(R (R Z647 u78 78) u109 109),Z3854,(R (R Z647 u78 78) u109 109),(R (R Z647 u78 78) u109 109)⟩,⟨(R u124 Z1435 124),(R Z4821 u78 78),(R u124 Z1435 124),(R u124 Z1435 124)⟩,⟨(R Z2183 u110 110),(R Z5801 u112 112),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u57 Z2921 57),(R Z6787 u16 16),(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3158,Z7142,(R u68 (R u65 Z64 65) 68)⟩,⟨Z908,Z4218,Z908,Z908⟩,⟨(R Z1603 u96 96),Z5113,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2405,Z6170,Z2405,Z2405⟩⟩,⟨⟨(R Z280 u78 78),Z3462,(R Z7441 u16 16),(R Z280 u78 78)⟩,⟨Z1104,Z4514,Z1104,Z1104⟩,⟨(R u4 Z1838 4),(R Z5396 u109 109),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨Z2639,Z6402,Z2639,Z2639⟩⟩,⟨⟨(R Z487 u78 78),Z3684,(R Z7711 u64 64),(R Z487 u78 78)⟩,⟨(R Z1229 u96 96),(R Z4740 u78 78),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2020,(R Z5665 u112 112),Z2020,Z2020⟩,⟨(R u117 Z2784 117),(R Z6626 u64 64),(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z716,Z3886,Z716,Z716⟩,⟨Z1485,(R Z4857 u78 78),Z1485,Z1485⟩,⟨Z2221,Z5856,Z2221,Z2221⟩,⟨(R u121 Z2941 121),Z6888,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3258,(R Z7237 u64 64),(R u4 Z153 4)⟩,⟨Z966,Z4275,Z966,Z966⟩,⟨(R u65 Z1694 65),(R Z5176 u112 112),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2421,(R Z6232 u64 64),Z2421,Z2421⟩⟩,⟨⟨Z327,Z3534,(R Z7474 u16 16),Z327⟩,⟨Z1124,Z4570,Z1124,Z1124⟩,⟨(R u53 Z1888 53),(R (R Z5457 u91 91) u112 112),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R (R Z2692 u56 56) u60 60),(R Z6448 u64 64),(R (R Z2692 u56 56) u60 60),(R (R Z2692 u56 56) u60 60)⟩⟩,⟨⟨(R Z543 u91 91),Z3732,Z7788,(R Z543 u91 91)⟩,⟨Z1310,(R (R Z4769 u78 78) u91 91),Z1310,Z1310⟩,⟨(R u120 Z2059 120),(R Z5709 u109 109),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u117 Z2843 117),Z6680,(R u117 Z2843 117),(R u117 Z2843 117)⟩⟩,⟨⟨Z737,(R Z4010 u78 78),Z737,Z737⟩,⟨Z1510,(R (R Z4882 u78 78) u109 109),Z1510,Z1510⟩,⟨Z2240,Z5990,Z2240,Z2240⟩,⟨(R u121 Z2978 121),(R Z6940 u16 16),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),Z3351,(R Z7298 u16 16),(R u68 Z170 68)⟩,⟨(R u68 Z1002 68),(R (R Z4340 u91 91) u109 109),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1762,(R Z5260 u109 109),Z1762,Z1762⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z6292 u64 64),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u68 Z367 68),Z3575,Z7575,(R u68 Z367 68)⟩,⟨Z1156,(R Z4626 u109 109),Z1156,Z1156⟩,⟨Z1962,(R (R Z5492 u91 91) u112 112),Z1962,Z1962⟩,⟨(R u53 Z2725 53),Z6502,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u68 Z587 68),Z3787,(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1338,(R (R Z4799 u78 78) u91 91),Z1338,Z1338⟩,⟨(R Z2131 u109 109),(R (R Z5761 u109 109) u112 112),(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u120 Z2900 120),Z6738,(R u120 Z2900 120),(R u120 Z2900 120)⟩⟩,⟨⟨Z753,(R Z4090 u109 109),Z753,Z753⟩,⟨(R Z1548 u96 96),(R Z4960 u91 91),(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R u124 Z2284 124),Z6050,(R u124 Z2284 124),(R u124 Z2284 124)⟩,⟨(R u121 Z3037 121),Z7006,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R u124 Z3086 124),(R Z7030 u64 64),(R u1 Z11 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4118,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1553,(R Z4994 u109 109),Z1553,Z1553⟩,⟨Z2310,Z6068,Z2310,Z2310⟩⟩,⟨⟨Z175,Z3359,Z7334,Z175⟩,⟨(R u68 Z1012 68),(R Z4362 u91 91),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨Z1770,(R Z5278 u112 112),Z1770,Z1770⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6310 u16 16),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R u68 Z378 68),Z3586,Z7586,(R u68 Z378 68)⟩,⟨Z1162,(R Z4644 u109 109),Z1162,Z1162⟩,⟨(R Z1972 u110 110),(R Z5508 u91 91),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u53 Z2732 53),Z6524,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨Z599,Z3795,Z599,Z599⟩,⟨Z1347,(R (R (R Z4806 u78 78) u91 91) u112 112),Z1347,Z1347⟩,⟨(R u46 Z2147 46),(R Z5773 u112 112),(R u46 Z2147 46),(R u46 Z2147 46)⟩,⟨(R u120 Z2905 120),Z6761,(R u120 Z2905 120),(R u120 Z2905 120)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u124 Z3102 124),Z7084,(R u65 Z30 65)⟩,⟨Z882,Z4170,Z882,Z882⟩,⟨Z1570,(R Z5040 u112 112),Z1570,Z1570⟩,⟨(R u46 Z2363 46),Z6130,(R u46 Z2363 46),(R u46 Z2363 46)⟩⟩,⟨⟨Z248,Z3418,(R Z7423 u16 16),Z248⟩,⟨(R u117 Z1069 117),Z4418,(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,(R Z5333 u112 112),Z1817,Z1817⟩,⟨Z2605,Z6358,Z2605,Z2605⟩⟩,⟨⟨Z436,Z3633,(R Z7666 u64 64),Z436⟩,⟨Z1183,Z4690,Z1183,Z1183⟩,⟨Z2004,(R Z5567 u112 112),Z2004,Z2004⟩,⟨(R u117 Z2751 117),Z6580,(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨Z657,Z3874,Z657,Z657⟩,⟨Z1455,(R Z4840 u78 78),Z1455,Z1455⟩,⟨(R Z2188 u110 110),(R (R Z5821 u109 109) u112 112),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u121 Z2930 121),Z6809,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R Z3207 u110 110),(R Z7190 u16 16),(R u4 (R u1 Z91 1) 4)⟩,⟨Z916,Z4234,Z916,Z916⟩,⟨(R u32 Z1617 32),Z5156,(R u32 Z1617 32),(R u32 Z1617 32)⟩,⟨Z2410,Z6190,Z2410,Z2410⟩⟩,⟨⟨Z302,Z3491,(R Z7448 u16 16),Z302⟩,⟨Z1113,(R Z4526 u112 112),Z1113,Z1113⟩,⟨(R u68 Z1854 68),Z5407,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2658,Z6416,Z2658,Z2658⟩⟩,⟨⟨Z493,Z3692,(R Z7747 u64 64),Z493⟩,⟨(R u121 Z1268 121),(R (R Z4753 u78 78) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2025,(R (R Z5680 u109 109) u112 112),Z2025,Z2025⟩,⟨(R u117 Z2789 117),Z6644,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨Z721,(R Z3974 u78 78),Z721,Z721⟩,⟨Z1497,(R Z4862 u78 78),Z1497,Z1497⟩,⟨Z2226,Z5958,Z2226,Z2226⟩,⟨Z2946,Z6914,Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R u124 Z3291 124),Z7262,(R u68 Z159 68)⟩,⟨(R u4 Z973 4),Z4294,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨Z1712,Z5186,Z1712,Z1712⟩,⟨Z2447,Z6246,Z2447,Z2447⟩⟩,⟨⟨Z333,Z3543,(R (R Z7487 u16 16) u64 64),Z333⟩,⟨Z1129,Z4588,Z1129,Z1129⟩,⟨(R u117 Z1913 117),(R Z5472 u91 91),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u120 Z2699 120),Z6466,(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u4 Z554 4),Z3743,(R Z7831 u64 64),(R u4 Z554 4)⟩,⟨Z1320,(R Z4782 u78 78),Z1320,Z1320⟩,⟨(R u120 Z2072 120),Z5723,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u117 Z2848 117),Z6704,(R u117 Z2848 117),(R u117 Z2848 117)⟩⟩,⟨⟨Z742,(R Z4026 u78 78),Z742,Z742⟩,⟨(R u32 Z1515 32),(R Z4892 u78 78),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2253,Z6006,Z2253,Z2253⟩,⟨Z2999,(R Z6958 u64 64),Z2999,Z2999⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u124 Z3090 124),(R Z7053 u16 16),(R u1 Z15 1)⟩,⟨(R (R Z809 u96 96) u112 112),(R Z4130 u91 91),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨(R u32 Z1557 32),(R Z5005 u112 112),(R u32 Z1557 32),(R u32 Z1557 32)⟩,⟨(R u46 Z2351 46),Z6080,(R u46 Z2351 46),(R u46 Z2351 46)⟩⟩,⟨⟨(R u65 Z202 65),Z3376,(R Z7361 u64 64),(R u65 Z202 65)⟩,⟨Z1023,Z4374,Z1023,Z1023⟩,⟨Z1788,(R Z5290 u109 109),Z1788,Z1788⟩,⟨Z2575,(R Z6318 u16 16),Z2575,Z2575⟩⟩,⟨⟨(R u1 Z389 1),Z3594,Z7600,(R u1 Z389 1)⟩,⟨Z1167,(R Z4651 u112 112),Z1167,Z1167⟩,⟨(R Z1976 u110 110),Z5540,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u117 Z2738 117),Z6536,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨Z612,Z3806,Z612,Z612⟩,⟨Z1363,(R (R Z4812 u78 78) u91 91),Z1363,Z1363⟩,⟨Z2164,Z5788,Z2164,Z2164⟩,⟨(R u120 Z2909 120),(R Z6778 u64 64),(R u120 Z2909 120),(R u120 Z2909 120)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u57 (R u53 Z3110 53) 57),Z7098,(R u65 Z34 65)⟩,⟨Z890,Z4190,Z890,Z890⟩,⟨Z1593,Z5072,Z1593,Z1593⟩,⟨(R u46 Z2367 46),Z6142,(R u46 Z2367 46),(R u46 Z2367 46)⟩⟩,⟨⟨Z253,Z3425,(R Z7429 u16 16),Z253⟩,⟨Z1087,(R Z4482 u109 109),Z1087,Z1087⟩,⟨(R u4 Z1827 4),(R Z5356 u112 112),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨Z2609,Z6370,Z2609,Z2609⟩⟩,⟨⟨Z462,Z3641,(R Z7686 u64 64),Z462⟩,⟨(R Z1205 u56 56),Z4704,(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨Z2009,Z5576,Z2009,Z2009⟩,⟨(R u53 Z2761 53),(R Z6598 u64 64),(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨(R u46 Z661 46),Z3879,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1473,(R Z4847 u78 78),Z1473,Z1473⟩,⟨Z2198,(R Z5837 u109 109),Z2198,Z2198⟩,⟨(R u121 Z2934 121),Z6839,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R Z3233 u64 64),(R Z7194 u16 16),(R u68 (R u65 Z117 65) 68)⟩,⟨Z940,Z4250,Z940,Z940⟩,⟨(R (R u32 (R Z1630 u16 16) 32) u64 64),Z5164,(R (R u32 (R Z1630 u16 16) 32) u64 64),(R (R u32 (R Z1630 u16 16) 32) u64 64)⟩,⟨Z2414,Z6202,Z2414,Z2414⟩⟩,⟨⟨Z307,Z3500,(R Z7454 u16 16),Z307⟩,⟨Z1117,Z4534,Z1117,Z1117⟩,⟨(R u68 Z1862 68),(R Z5422 u91 91),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨Z2663,Z6426,Z2663,Z2663⟩⟩,⟨⟨Z517,Z3721,(R Z7767 u64 64),Z517⟩,⟨(R u121 Z1280 121),(R Z4758 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2029,(R Z5687 u112 112),Z2029,Z2029⟩,⟨(R u53 Z2820 53),Z6654,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨Z725,(R Z3986 u78 78),Z725,Z725⟩,⟨(R u32 Z1501 32),(R (R Z4869 u78 78) u112 112),(R u32 Z1501 32),(R u32 Z1501 32)⟩,⟨Z2233,(R Z5972 u16 16),Z2233,Z2233⟩,⟨(R u57 Z2954 57),Z6920,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),Z3317,Z7290,(R u68 Z163 68)⟩,⟨(R u4 Z982 4),(R Z4314 u91 91),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1738,(R (R Z5214 u91 91) u109 109),Z1738,Z1738⟩,⟨(R (R Z2451 u109 109) u112 112),Z6262,(R (R Z2451 u109 109) u112 112),(R (R Z2451 u109 109) u112 112)⟩⟩,⟨⟨(R u4 Z341 4),Z3550,(R Z7500 u64 64),(R u4 Z341 4)⟩,⟨Z1135,(R Z4596 u112 112),Z1135,Z1135⟩,⟨(R u46 Z1935 46),(R (R (R Z5481 u91 91) u109 109) u112 112),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u124 Z2706 124),Z6484,(R u124 Z2706 124),(R u124 Z2706 124)⟩⟩,⟨⟨(R u4 Z566 4),Z3756,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨Z1328,(R Z4789 u78 78),Z1328,Z1328⟩,⟨(R u57 Z2089 57),(R Z5731 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u120 Z2893 120),(R Z6712 u64 64),(R u120 Z2893 120),(R u120 Z2893 120)⟩⟩,⟨⟨Z746,(R Z4046 u78 78),Z746,Z746⟩,⟨Z1519,(R Z4903 u78 78),Z1519,Z1519⟩,⟨(R Z2267 u60 60),Z6022,(R Z2267 u60 60),(R Z2267 u60 60)⟩,⟨(R u57 Z3013 57),Z6979,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u124 Z3094 124),(R Z7067 u64 64),(R u65 Z21 65)⟩,⟨(R u65 Z840 65),Z4143,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1561 32),(R Z5014 u112 112),(R u32 Z1561 32),(R u32 Z1561 32)⟩,⟨(R u46 Z2355 46),Z6094,(R u46 Z2355 46),(R u46 Z2355 46)⟩⟩,⟨⟨(R u65 Z212 65),Z3385,(R Z7402 u16 16),(R u65 Z212 65)⟩,⟨(R u117 Z1053 117),(R Z4390 u109 109),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1799,Z5302,Z1799,Z1799⟩,⟨Z2581,(R Z6330 u16 16),Z2581,Z2581⟩⟩,⟨⟨(R u65 Z418 65),Z3614,(R Z7611 u64 64),(R u65 Z418 65)⟩,⟨Z1175,(R Z4666 u112 112),Z1175,Z1175⟩,⟨Z1986,(R Z5552 u112 112),Z1986,Z1986⟩,⟨(R u117 Z2742 117),Z6550,(R u117 Z2742 117),(R u117 Z2742 117)⟩⟩,⟨⟨Z637,Z3835,Z637,Z637⟩,⟨Z1396,(R (R Z4818 u78 78) u109 109),Z1396,Z1396⟩,⟨Z2177,(R Z5796 u112 112),Z2177,Z2177⟩,⟨(R u57 Z2916 57),(R Z6783 u16 16),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R u121 (R u117 Z3136 117) 121),Z7128,(R u4 (R u1 Z39 1) 4)⟩,⟨Z897,Z4206,Z897,Z897⟩,⟨(R (R Z1600 u91 91) u96 96),(R (R Z5095 u91 91) u112 112),(R (R Z1600 u91 91) u96 96),(R (R Z1600 u91 91) u96 96)⟩,⟨Z2402,Z6160,Z2402,Z2402⟩⟩,⟨⟨(R Z275 u78 78),Z3441,(R Z7435 u16 16),(R Z275 u78 78)⟩,⟨Z1100,Z4491,Z1100,Z1100⟩,⟨(R u4 Z1834 4),Z5388,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨Z2623,Z6394,Z2623,Z2623⟩⟩,⟨⟨Z470,Z3647,Z7699,Z470⟩,⟨(R u120 Z1218 120),Z4732,(R u120 Z1218 120),(R u120 Z1218 120)⟩,⟨Z2014,(R Z5656 u112 112),Z2014,Z2014⟩,⟨(R u120 (R u117 Z2781 117) 120),Z6610,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u46 Z671 46),Z3883,(R u46 Z671 46),(R u46 Z671 46)⟩,⟨Z1479,(R (R Z4851 u78 78) u109 109),Z1479,Z1479⟩,⟨Z2217,(R Z5846 u112 112),Z2217,Z2217⟩,⟨(R u121 Z2938 121),(R Z6873 u64 64),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3247,Z7212,(R u4 Z147 4)⟩,⟨Z950,Z4260,Z950,Z950⟩,⟨Z1680,(R Z5170 u109 109),Z1680,Z1680⟩,⟨Z2418,Z6214,Z2418,Z2418⟩⟩,⟨⟨Z317,Z3527,(R Z7459 u16 16),Z317⟩,⟨Z1121,(R Z4562 u112 112),Z1121,Z1121⟩,⟨(R u53 Z1874 53),(R Z5430 u91 91),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨Z2670,Z6440,Z2670,Z2670⟩⟩,⟨⟨Z532,Z3727,(R Z7775 u64 64),Z532⟩,⟨Z1300,(R Z4763 u78 78),Z1300,Z1300⟩,⟨(R Z2053 u56 56),Z5697,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u120 (R u117 Z2834 117) 120),(R Z6670 u64 64),(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩⟩,⟨⟨Z734,(R Z3994 u78 78),Z734,Z734⟩,⟨Z1507,(R (R Z4877 u78 78) u109 109),Z1507,Z1507⟩,⟨Z2237,Z5982,Z2237,Z2237⟩,⟨(R u124 (R u121 Z2975 121) 124),(R Z6936 u16 16),(R u124 (R u121 Z2975 121) 124),(R u124 (R u121 Z2975 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),Z3337,(R Z7295 u16 16),(R u68 Z167 68)⟩,⟨(R u4 Z989 4),(R Z4330 u91 91),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1755,Z5233,Z1755,Z1755⟩,⟨(R u46 Z2456 46),Z6284,(R u46 Z2456 46),(R u46 Z2456 46)⟩⟩,⟨⟨(R u68 Z361 68),Z3570,(R Z7521 u64 64),(R u68 Z361 68)⟩,⟨Z1146,Z4616,Z1146,Z1146⟩,⟨Z1951,(R (R Z5487 u91 91) u109 109),Z1951,Z1951⟩,⟨(R u53 Z2722 53),Z6494,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u68 Z581 68),Z3778,(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1335,(R Z4794 u78 78),Z1335,Z1335⟩,⟨(R u121 Z2119 121),Z5752,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u120 Z2897 120),Z6722,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨Z750,Z4074,Z750,Z750⟩,⟨Z1535,Z4951,Z1535,Z1535⟩,⟨(R u124 Z2276 124),Z6034,(R u124 Z2276 124),(R u124 Z2276 124)⟩,⟨(R u124 (R u121 Z3027 121) 124),(R Z7000 u64 64),(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u124 Z3098 124),(R Z7072 u16 16),(R u65 Z25 65)⟩,⟨(R u65 Z851 65),(R Z4158 u109 109),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1565,Z5028,Z1565,Z1565⟩,⟨(R u46 Z2359 46),(R Z6110 u16 16),(R u46 Z2359 46),(R u46 Z2359 46)⟩⟩,⟨⟨(R u65 Z219 65),Z3412,(R Z7414 u16 16),(R u65 Z219 65)⟩,⟨(R u117 Z1062 117),Z4402,(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z1813,(R Z5317 u91 91),Z1813,Z1813⟩,⟨Z2599,(R (R Z6346 u16 16) u64 64),Z2599,Z2599⟩⟩,⟨⟨(R u65 Z427 65),Z3619,Z7654,(R u65 Z427 65)⟩,⟨Z1179,Z4674,Z1179,Z1179⟩,⟨Z1999,(R Z5561 u109 109),Z1999,Z1999⟩,⟨(R u117 Z2747 117),(R Z6566 u64 64),(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨(R (R Z648 u78 78) u109 109),Z3861,(R (R Z648 u78 78) u109 109),(R (R Z648 u78 78) u109 109)⟩,⟨(R u124 Z1436 124),(R Z4824 u78 78),(R u124 Z1436 124),(R u124 Z1436 124)⟩,⟨(R Z2184 u110 110),Z5810,(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u57 Z2922 57),(R Z6790 u16 16),(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z3180 u64 64),(R Z7144 u64 64),(R u68 (R u65 Z65 65) 68)⟩,⟨Z911,Z4220,Z911,Z911⟩,⟨(R (R Z1604 u91 91) u96 96),Z5146,(R (R Z1604 u91 91) u96 96),(R (R Z1604 u91 91) u96 96)⟩,⟨Z2406,(R Z6174 u16 16),Z2406,Z2406⟩⟩,⟨⟨Z281,Z3465,(R Z7442 u16 16),Z281⟩,⟨Z1105,Z4518,Z1105,Z1105⟩,⟨Z1839,(R Z5397 u112 112),Z1839,Z1839⟩,⟨Z2645,Z6406,Z2645,Z2645⟩⟩,⟨⟨(R Z488 u78 78),Z3686,(R Z7717 u64 64),(R Z488 u78 78)⟩,⟨Z1235,(R (R Z4743 u78 78) u109 109),Z1235,Z1235⟩,⟨Z2021,Z5670,Z2021,Z2021⟩,⟨(R u117 Z2785 117),(R Z6628 u64 64),(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z717,(R Z3915 u91 91),Z717,Z717⟩,⟨Z1487,(R Z4858 u78 78),Z1487,Z1487⟩,⟨Z2222,Z5862,Z2222,Z2222⟩,⟨(R u121 Z2942 121),Z6889,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3259,(R Z7256 u64 64),(R u4 Z154 4)⟩,⟨(R Z967 u91 91),(R Z4282 u109 109),(R Z967 u91 91),(R Z967 u91 91)⟩,⟨(R u65 Z1698 65),(R Z5177 u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2423,(R Z6234 u16 16),Z2423,Z2423⟩⟩,⟨⟨Z328,Z3536,(R Z7476 u16 16),Z328⟩,⟨Z1125,Z4582,Z1125,Z1125⟩,⟨(R u117 Z1900 117),(R Z5462 u91 91),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u120 Z2693 120),Z6450,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R Z544 u91 91),Z3733,(R Z7796 u64 64),(R Z544 u91 91)⟩,⟨Z1311,(R Z4773 u78 78),Z1311,Z1311⟩,⟨Z2060,(R Z5717 u109 109),Z2060,Z2060⟩,⟨(R u117 Z2844 117),Z6682,(R u117 Z2844 117),(R u117 Z2844 117)⟩⟩,⟨⟨Z738,(R (R Z4018 u78 78) u109 109),Z738,Z738⟩,⟨(R u32 Z1511 32),(R (R Z4883 u78 78) u112 112),(R u32 Z1511 32),(R u32 Z1511 32)⟩,⟨Z2241,Z5994,Z2241,Z2241⟩,⟨(R u121 Z2979 121),(R Z6941 u16 16),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3352,(R Z7304 u16 16),(R u68 Z171 68)⟩,⟨(R u68 Z1004 68),(R (R Z4342 u91 91) u112 112),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1763,(R Z5261 u112 112),Z1763,Z1763⟩,⟨(R u57 (R u53 Z2518 53) 57),(R Z6294 u16 16),(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u68 Z371 68),Z3577,(R Z7577 u64 64),(R u68 Z371 68)⟩,⟨Z1157,(R Z4628 u109 109),Z1157,Z1157⟩,⟨Z1963,(R (R Z5493 u91 91) u112 112),Z1963,Z1963⟩,⟨(R u53 Z2726 53),Z6506,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u68 Z589 68),Z3789,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1339,(R (R Z4801 u78 78) u91 91),Z1339,Z1339⟩,⟨Z2136,(R Z5766 u109 109),Z2136,Z2136⟩,⟨(R u120 Z2901 120),Z6745,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨Z754,(R Z4094 u112 112),Z754,Z754⟩,⟨(R (R Z1549 u78 78) u96 96),(R Z4965 u91 91),(R (R Z1549 u78 78) u96 96),(R (R Z1549 u78 78) u96 96)⟩,⟨(R Z2290 u112 112),Z6052,(R Z2290 u112 112),(R Z2290 u112 112)⟩,⟨(R u121 Z3039 121),(R Z7008 u64 64),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u124 Z3087 124),(R Z7035 u64 64),(R u1 Z12 1)⟩,⟨(R (R Z806 u78 78) u112 112),Z4120,(R (R Z806 u78 78) u112 112),(R (R Z806 u78 78) u112 112)⟩,⟨(R u32 Z1554 32),Z5000,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨Z2321,Z6070,Z2321,Z2321⟩⟩,⟨⟨(R u1 Z176 1),Z3372,(R Z7342 u64 64),(R u1 Z176 1)⟩,⟨(R u68 Z1013 68),(R Z4364 u91 91),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1773,Z5283,Z1773,Z1773⟩,⟨(R u121 (R u117 Z2551 117) 121),(R Z6312 u16 16),(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨(R u68 Z379 68),Z3589,(R Z7596 u64 64),(R u68 Z379 68)⟩,⟨Z1163,(R Z4646 u109 109),Z1163,Z1163⟩,⟨Z1973,(R Z5525 u112 112),Z1973,Z1973⟩,⟨(R u53 Z2735 53),(R Z6530 u64 64),(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨Z602,Z3799,Z602,Z602⟩,⟨Z1349,(R (R Z4807 u78 78) u91 91),Z1349,Z1349⟩,⟨(R u46 Z2149 46),Z5777,(R u46 Z2149 46),(R u46 Z2149 46)⟩,⟨(R u120 Z2906 120),(R Z6764 u16 16),(R u120 Z2906 120),(R u120 Z2906 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u124 Z3103 124),Z7085,(R u65 Z31 65)⟩,⟨Z885,Z4182,Z885,Z885⟩,⟨Z1571,(R Z5041 u112 112),Z1571,Z1571⟩,⟨(R u46 Z2364 46),Z6134,(R u46 Z2364 46),(R u46 Z2364 46)⟩⟩,⟨⟨Z249,Z3420,(R Z7425 u16 16),Z249⟩,⟨Z1070,Z4420,Z1070,Z1070⟩,⟨Z1818,Z5334,Z1818,Z1818⟩,⟨Z2606,Z6362,Z2606,Z2606⟩⟩,⟨⟨Z440,Z3635,(R Z7672 u64 64),Z440⟩,⟨(R u32 Z1184 32),Z4691,(R u32 Z1184 32),(R u32 Z1184 32)⟩,⟨Z2005,(R Z5570 u112 112),Z2005,Z2005⟩,⟨(R u117 Z2752 117),Z6590,(R u117 Z2752 117),(R u117 Z2752 117)⟩⟩,⟨⟨Z658,Z3875,Z658,Z658⟩,⟨Z1469,(R (R Z4841 u78 78) u109 109),Z1469,Z1469⟩,⟨Z2189,(R (R Z5822 u109 109) u112 112),Z2189,Z2189⟩,⟨(R u121 Z2931 121),Z6820,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z3209 u110 110),(R Z7191 u16 16),(R u4 (R u1 Z92 1) 4)⟩,⟨Z917,Z4236,Z917,Z917⟩,⟨(R u32 (R Z1627 u16 16) 32),(R Z5157 u109 109),(R u32 (R Z1627 u16 16) 32),(R u32 (R Z1627 u16 16) 32)⟩,⟨Z2411,Z6194,Z2411,Z2411⟩⟩,⟨⟨Z303,Z3493,(R Z7450 u16 16),Z303⟩,⟨Z1114,(R Z4528 u112 112),Z1114,Z1114⟩,⟨(R u68 Z1857 68),Z5410,(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨Z2659,Z6418,Z2659,Z2659⟩⟩,⟨⟨Z512,Z3696,(R Z7753 u64 64),Z512⟩,⟨(R u121 Z1270 121),(R Z4754 u78 78),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2026,(R Z5681 u109 109),Z2026,Z2026⟩,⟨(R u53 Z2817 53),Z6646,(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨Z722,(R Z3978 u78 78),Z722,Z722⟩,⟨Z1498,(R Z4866 u78 78),Z1498,Z1498⟩,⟨Z2228,Z5962,Z2228,Z2228⟩,⟨(R u57 Z2951 57),(R Z6916 u64 64),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R u120 Z3292 120),Z7269,(R u68 Z160 68)⟩,⟨(R u4 Z976 4),Z4306,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨Z1729,Z5192,Z1729,Z1729⟩,⟨(R (R Z2448 u109 109) u112 112),Z6250,(R (R Z2448 u109 109) u112 112),(R (R Z2448 u109 109) u112 112)⟩⟩,⟨⟨Z334,Z3545,Z7490,Z334⟩,⟨Z1130,(R Z4590 u109 109),Z1130,Z1130⟩,⟨(R Z1919 u109 109),(R (R Z5474 u91 91) u112 112),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u124 Z2700 124),Z6470,(R u124 Z2700 124),(R u124 Z2700 124)⟩⟩,⟨⟨(R u4 Z555 4),Z3749,(R Z7841 u64 64),(R u4 Z555 4)⟩,⟨Z1322,(R Z4783 u78 78),Z1322,Z1322⟩,⟨(R Z2078 u112 112),Z5724,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨(R u120 Z2890 120),(R Z6706 u64 64),(R u120 Z2890 120),(R u120 Z2890 120)⟩⟩,⟨⟨Z743,(R Z4030 u78 78),Z743,Z743⟩,⟨(R u32 Z1516 32),(R Z4893 u78 78),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2255,Z6010,Z2255,Z2255⟩,⟨(R u57 Z3010 57),Z6961,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u124 Z3091 124),Z7058,(R u1 Z17 1)⟩,⟨(R (R (R Z810 u78 78) u96 96) u112 112),Z4134,(R (R (R Z810 u78 78) u96 96) u112 112),(R (R (R Z810 u78 78) u96 96) u112 112)⟩,⟨(R u32 Z1558 32),Z5007,(R u32 Z1558 32),(R u32 Z1558 32)⟩,⟨(R u46 Z2352 46),Z6082,(R u46 Z2352 46),(R u46 Z2352 46)⟩⟩,⟨⟨(R u65 Z206 65),Z3380,Z7367,(R u65 Z206 65)⟩,⟨(R u53 Z1027 53),Z4379,(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z1789,(R Z5291 u109 109),Z1789,Z1789⟩,⟨Z2576,(R Z6322 u16 16),Z2576,Z2576⟩⟩,⟨⟨(R u1 Z392 1),Z3595,Z7602,(R u1 Z392 1)⟩,⟨Z1169,(R Z4652 u112 112),Z1169,Z1169⟩,⟨Z1977,Z5541,Z1977,Z1977⟩,⟨(R u117 Z2739 117),Z6538,(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z615,Z3823,Z615,Z615⟩,⟨Z1364,(R Z4814 u78 78),Z1364,Z1364⟩,⟨Z2166,(R (R Z5789 u109 109) u112 112),Z2166,Z2166⟩,⟨(R u120 Z2910 120),(R Z6779 u16 16),(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R u57 (R u53 Z3116 53) 57),Z7109,(R u4 (R u1 Z36 1) 4)⟩,⟨Z891,(R Z4194 u91 91),Z891,Z891⟩,⟨Z1594,Z5074,Z1594,Z1594⟩,⟨(R u46 Z2368 46),Z6146,(R u46 Z2368 46),(R u46 Z2368 46)⟩⟩,⟨⟨Z254,Z3427,(R Z7431 u16 16),Z254⟩,⟨Z1088,(R Z4486 u112 112),Z1088,Z1088⟩,⟨(R u4 Z1828 4),(R Z5375 u112 112),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨Z2610,Z6374,Z2610,Z2610⟩⟩,⟨⟨Z464,Z3642,(R Z7687 u64 64),Z464⟩,⟨Z1211,Z4706,Z1211,Z1211⟩,⟨Z2010,Z5579,Z2010,Z2010⟩,⟨(R u53 Z2762 53),(R Z6600 u64 64),(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u46 Z662 46),Z3880,(R u46 Z662 46),(R u46 Z662 46)⟩,⟨Z1474,(R Z4848 u78 78),Z1474,Z1474⟩,⟨Z2207,(R Z5841 u112 112),Z2207,Z2207⟩,⟨(R u121 Z2935 121),(R Z6847 u64 64),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R Z3234 u64 64),(R Z7199 u16 16),(R u68 (R u65 Z118 65) 68)⟩,⟨Z942,Z4252,Z942,Z942⟩,⟨(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R Z5165 u109 109) u112 112),(R (R u32 (R Z1632 u16 16) 32) u64 64),(R (R u32 (R Z1632 u16 16) 32) u64 64)⟩,⟨Z2415,Z6206,Z2415,Z2415⟩⟩,⟨⟨Z310,Z3501,(R Z7455 u16 16),Z310⟩,⟨Z1118,Z4546,Z1118,Z1118⟩,⟨(R u68 Z1863 68),(R (R Z5423 u91 91) u109 109),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨Z2665,Z6428,Z2665,Z2665⟩⟩,⟨⟨Z518,Z3722,(R Z7768 u64 64),Z518⟩,⟨(R Z1282 u91 91),(R (R Z4760 u78 78) u109 109),(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2030,(R Z5691 u112 112),Z2030,Z2030⟩,⟨(R u53 Z2821 53),Z6662,(R u53 Z2821 53),(R u53 Z2821 53)⟩⟩,⟨⟨(R Z728 u16 16),(R Z3987 u78 78),(R Z728 u16 16),(R Z728 u16 16)⟩,⟨(R u32 Z1502 32),(R Z4874 u78 78),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2234,Z5974,Z2234,Z2234⟩,⟨(R u57 Z2955 57),Z6923,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3319,(R Z7291 u64 64),(R u68 Z164 68)⟩,⟨(R u4 Z984 4),(R Z4322 u91 91),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1743,(R (R Z5215 u91 91) u112 112),Z1743,Z1743⟩,⟨(R Z2452 u112 112),Z6266,(R Z2452 u112 112),(R Z2452 u112 112)⟩⟩,⟨⟨(R u4 Z346 4),Z3564,(R Z7511 u64 64),(R u4 Z346 4)⟩,⟨Z1136,Z4602,Z1136,Z1136⟩,⟨Z1937,(R (R Z5482 u91 91) u109 109),Z1937,Z1937⟩,⟨(R u124 (R u120 Z2709 120) 124),Z6486,(R u124 (R u120 Z2709 120) 124),(R u124 (R u120 Z2709 120) 124)⟩⟩,⟨⟨(R u68 Z574 68),Z3757,(R u68 Z574 68),(R u68 Z574 68)⟩,⟨Z1330,(R (R Z4791 u78 78) u109 109),Z1330,Z1330⟩,⟨(R u57 Z2095 57),(R Z5733 u112 112),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u120 Z2894 120),(R Z6716 u16 16),(R u120 Z2894 120),(R u120 Z2894 120)⟩⟩,⟨⟨Z747,(R Z4048 u78 78),Z747,Z747⟩,⟨Z1520,Z4919,Z1520,Z1520⟩,⟨(R Z2268 u60 60),(R Z6026 u64 64),(R Z2268 u60 60),(R Z2268 u60 60)⟩,⟨(R u57 Z3014 57),(R Z6981 u64 64),(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u124 Z3095 124),(R Z7068 u16 16),(R u65 Z22 65)⟩,⟨(R u65 Z843 65),Z4146,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u32 Z1562 32),Z5019,(R u32 Z1562 32),(R u32 Z1562 32)⟩,⟨(R u46 Z2356 46),(R Z6098 u64 64),(R u46 Z2356 46),(R u46 Z2356 46)⟩⟩,⟨⟨(R u65 Z213 65),Z3386,(R (R Z7410 u16 16) u64 64),(R u65 Z213 65)⟩,⟨(R u117 Z1056 117),(R Z4394 u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1802,Z5305,Z1802,Z1802⟩,⟨Z2582,(R Z6338 u16 16),Z2582,Z2582⟩⟩,⟨⟨(R u65 Z421 65),Z3615,(R Z7631 u64 64),(R u65 Z421 65)⟩,⟨Z1176,(R Z4668 u112 112),Z1176,Z1176⟩,⟨Z1988,Z5557,Z1988,Z1988⟩,⟨(R u117 Z2743 117),Z6558,(R u117 Z2743 117),(R u117 Z2743 117)⟩⟩,⟨⟨Z639,Z3837,Z639,Z639⟩,⟨(R u32 Z1400 32),(R (R Z4819 u78 78) u112 112),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2178,(R Z5797 u112 112),Z2178,Z2178⟩,⟨(R u57 Z2918 57),(R Z6784 u16 16),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R u121 (R u117 Z3142 117) 121),Z7132,(R u68 (R u65 Z62 65) 68)⟩,⟨Z899,Z4210,Z899,Z899⟩,⟨(R (R Z1601 u91 91) u96 96),(R Z5101 u91 91),(R (R Z1601 u91 91) u96 96),(R (R Z1601 u91 91) u96 96)⟩,⟨Z2403,Z6162,Z2403,Z2403⟩⟩,⟨⟨(R Z276 u78 78),Z3445,(R Z7438 u16 16),(R Z276 u78 78)⟩,⟨Z1101,Z4506,Z1101,Z1101⟩,⟨(R u4 Z1836 4),(R (R Z5390 u109 109) u112 112),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨Z2634,(R Z6398 u64 64),Z2634,Z2634⟩⟩,⟨⟨Z476,Z3651,Z7700,Z476⟩,⟨(R u120 Z1221 120),(R (R Z4736 u78 78) u91 91),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z2016,Z5661,Z2016,Z2016⟩,⟨(R u120 (R u117 Z2782 117) 120),Z6618,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u46 Z672 46),Z3884,(R u46 Z672 46),(R u46 Z672 46)⟩,⟨Z1481,(R (R Z4852 u78 78) u112 112),Z1481,Z1481⟩,⟨Z2219,(R Z5852 u112 112),Z2219,Z2219⟩,⟨(R u121 Z2939 121),(R Z6882 u64 64),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3256,Z7224,(R u4 Z148 4)⟩,⟨Z956,Z4266,Z956,Z956⟩,⟨(R u65 Z1689 65),(R Z5171 u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2419,Z6222,Z2419,Z2419⟩⟩,⟨⟨Z321,Z3530,(R (R Z7460 u16 16) u64 64),Z321⟩,⟨Z1122,Z4566,Z1122,Z1122⟩,⟨(R u53 Z1879 53),(R Z5448 u91 91),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R Z2690 u60 60),Z6442,(R Z2690 u60 60),(R Z2690 u60 60)⟩⟩,⟨⟨(R Z540 u91 91),Z3729,Z7779,(R Z540 u91 91)⟩,⟨Z1302,(R Z4766 u78 78),Z1302,Z1302⟩,⟨(R Z2055 u56 56),Z5701,(R Z2055 u56 56),(R Z2055 u56 56)⟩,⟨(R u120 (R u117 Z2835 117) 120),(R Z6672 u64 64),(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩⟩,⟨⟨Z735,(R Z4002 u78 78),Z735,Z735⟩,⟨Z1508,(R (R Z4878 u78 78) u109 109),Z1508,Z1508⟩,⟨Z2238,Z5983,Z2238,Z2238⟩,⟨(R u124 (R u121 Z2976 121) 124),(R Z6937 u16 16),(R u124 (R u121 Z2976 121) 124),(R u124 (R u121 Z2976 121) 124)⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3339,(R Z7296 u16 16),(R u68 Z168 68)⟩,⟨(R u4 Z990 4),(R Z4334 u91 91),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1760,Z5234,Z1760,Z1760⟩,⟨Z2459,Z6286,Z2459,Z2459⟩⟩,⟨⟨(R u68 Z365 68),Z3572,(R Z7530 u64 64),(R u68 Z365 68)⟩,⟨Z1151,(R (R Z4622 u109 109) u112 112),Z1151,Z1151⟩,⟨Z1954,(R (R Z5488 u91 91) u112 112),Z1954,Z1954⟩,⟨(R u53 Z2723 53),Z6498,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u68 Z583 68),Z3780,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1336,(R Z4797 u78 78),Z1336,Z1336⟩,⟨(R u121 Z2123 121),(R Z5753 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u120 Z2898 120),(R Z6730 u64 64),(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨Z751,Z4082,Z751,Z751⟩,⟨Z1544,(R Z4952 u91 91),Z1544,Z1544⟩,⟨(R u124 Z2278 124),(R Z6042 u16 16),(R u124 Z2278 124),(R u124 Z2278 124)⟩,⟨(R u124 (R u121 Z3028 121) 124),Z7003,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u124 Z3099 124),(R Z7073 u16 16),(R u65 Z26 65)⟩,⟨Z859,(R Z4162 u112 112),Z859,Z859⟩,⟨Z1566,(R (R Z5029 u109 109) u112 112),Z1566,Z1566⟩,⟨(R u46 Z2360 46),Z6114,(R u46 Z2360 46),(R u46 Z2360 46)⟩⟩,⟨⟨Z225,Z3413,(R Z7417 u16 16),Z225⟩,⟨(R u117 Z1064 117),Z4404,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1814,(R (R Z5320 u91 91) u112 112),Z1814,Z1814⟩,⟨Z2600,(R (R Z6348 u16 16) u64 64),Z2600,Z2600⟩⟩,⟨⟨(R u65 Z428 65),Z3620,Z7655,(R u65 Z428 65)⟩,⟨Z1180,Z4676,Z1180,Z1180⟩,⟨Z2001,(R Z5564 u109 109),Z2001,Z2001⟩,⟨(R u117 Z2748 117),(R Z6568 u64 64),(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R (R Z649 u78 78) u109 109),Z3866,(R (R Z649 u78 78) u109 109),(R (R Z649 u78 78) u109 109)⟩,⟨(R (R Z1441 u91 91) u96 96),(R Z4825 u78 78),(R (R Z1441 u91 91) u96 96),(R (R Z1441 u91 91) u96 96)⟩,⟨(R Z2185 u110 110),Z5816,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u57 Z2927 57),(R (R Z6792 u16 16) u64 64),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨Z88,Z3197,(R Z7171 u64 64),Z88⟩,⟨Z913,(R Z4222 u109 109),Z913,Z913⟩,⟨(R u32 Z1607 32),(R Z5149 u109 109),(R u32 Z1607 32),(R u32 Z1607 32)⟩,⟨Z2407,(R Z6176 u16 16),Z2407,Z2407⟩⟩,⟨⟨Z289,Z3467,(R (R Z7443 u16 16) u64 64),Z289⟩,⟨Z1107,Z4520,Z1107,Z1107⟩,⟨(R u68 Z1848 68),(R Z5401 u112 112),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨Z2646,Z6410,Z2646,Z2646⟩⟩,⟨⟨Z490,Z3689,(R Z7731 u64 64),Z490⟩,⟨(R u57 Z1239 57),(R (R Z4744 u78 78) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2022,Z5671,Z2022,Z2022⟩,⟨(R u117 Z2786 117),Z6630,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨Z718,Z3931,Z718,Z718⟩,⟨Z1490,(R Z4859 u78 78),Z1490,Z1490⟩,⟨Z2223,Z5868,Z2223,Z2223⟩,⟨(R u121 Z2943 121),Z6892,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3260,Z7257,(R u4 Z156 4)⟩,⟨(R Z968 u91 91),(R Z4286 u112 112),(R Z968 u91 91),(R Z968 u91 91)⟩,⟨(R u65 Z1700 65),Z5181,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2444,(R Z6236 u16 16),Z2444,Z2444⟩⟩,⟨⟨Z329,Z3538,(R (R Z7478 u16 16) u64 64),Z329⟩,⟨Z1126,Z4583,Z1126,Z1126⟩,⟨(R u117 Z1903 117),(R Z5463 u91 91),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u124 Z2694 124),Z6458,(R u124 Z2694 124),(R u124 Z2694 124)⟩⟩,⟨⟨(R Z545 u91 91),Z3735,(R Z7807 u64 64),(R Z545 u91 91)⟩,⟨Z1313,(R Z4774 u78 78),Z1313,Z1313⟩,⟨(R u120 Z2062 120),(R Z5718 u112 112),(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u117 Z2845 117),(R Z6686 u64 64),(R u117 Z2845 117),(R u117 Z2845 117)⟩⟩,⟨⟨Z739,(R (R Z4020 u78 78) u109 109),Z739,Z739⟩,⟨(R u32 Z1512 32),(R (R Z4884 u78 78) u112 112),(R u32 Z1512 32),(R u32 Z1512 32)⟩,⟨Z2242,Z5996,Z2242,Z2242⟩,⟨(R u121 Z2980 121),(R Z6943 u16 16),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),Z3353,(R (R Z7306 u16 16) u64 64),(R u68 Z172 68)⟩,⟨(R u68 Z1006 68),(R (R Z4344 u91 91) u112 112),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1764,Z5263,Z1764,Z1764⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z6298 u16 16),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u68 Z372 68),Z3579,Z7578,(R u68 Z372 68)⟩,⟨Z1158,(R Z4630 u109 109),Z1158,Z1158⟩,⟨Z1966,(R Z5498 u91 91),Z1966,Z1966⟩,⟨(R u53 Z2728 53),Z6510,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u68 Z590 68),Z3792,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1340,(R (R Z4802 u78 78) u91 91),Z1340,Z1340⟩,⟨Z2138,(R Z5768 u112 112),Z2138,Z2138⟩,⟨(R u120 Z2902 120),(R Z6747 u64 64),(R u120 Z2902 120),(R u120 Z2902 120)⟩⟩,⟨⟨Z755,Z4102,Z755,Z755⟩,⟨(R (R Z1550 u78 78) u96 96),Z4968,(R (R Z1550 u78 78) u96 96),(R (R Z1550 u78 78) u96 96)⟩,⟨(R u46 Z2299 46),Z6054,(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨(R u124 Z3083 124),(R Z7015 u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38509 ok38509)
