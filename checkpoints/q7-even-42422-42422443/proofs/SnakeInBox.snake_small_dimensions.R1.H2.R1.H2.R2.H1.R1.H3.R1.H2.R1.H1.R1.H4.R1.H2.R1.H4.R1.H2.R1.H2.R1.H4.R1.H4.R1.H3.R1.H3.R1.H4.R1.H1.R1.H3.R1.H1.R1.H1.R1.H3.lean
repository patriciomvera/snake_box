import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1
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
private def s36276 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3473719) (lf 8191210153817619808312) (lf 286725)) (node (lf 125905692598437) (lf 102266661453876) (lf 125905692598437) (lf 125905692598437)) (node (lf 35738356228129) (lf 1022425976996937748) (lf 35738356228129) (lf 35738356228129)) (node (lf 140202699612375) (lf 5903633721598635327502) (lf 140202699612375) (lf 140202699612375))) (node (node (lf 1006739467) (lf 3318163) (lf 1006739467) (lf 1006739467)) (node (lf 90673421238057828838834188) (lf 963872580610555962) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 5973352521) (lf 1130507970812559392) (lf 5973352521) (lf 5973352521)) (node (lf 909355) (lf 693635712649740308) (lf 909355) (lf 909355))) (node (node (lf 14161191059) (lf 12080685108) (lf 14161191059) (lf 14161191059)) (node (lf 6863008549520194945170) (lf 139651667968076) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 999913480378695822) (lf 1130507972423172152) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 8389566549) (lf 7969840199041750106134) (lf 8389566549) (lf 8389566549))) (node (node (lf 14698373275) (lf 16912523388) (lf 14698373275) (lf 14698373275)) (node (lf 1116994424628740264) (lf 1130481581190922252) (lf 1116994424628740264) (lf 1116994424628740264)) (node (lf 119311441649815) (lf 1130525566220091472) (lf 119311441649815) (lf 119311441649815)) (node (lf 3416479) (lf 8191201133424225517600) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1204363) (lf 3178821) (lf 7969885255928744820796) (lf 1204363)) (node (lf 15503532199) (lf 8412670159695316156468) (lf 15503532199) (lf 15503532199)) (node (lf 4765294659) (lf 828744801452490774) (lf 4765294659) (lf 4765294659)) (node (lf 1859779) (lf 693632414114856974) (lf 1859779) (lf 1859779))) (node (node (lf 9887797105876965343236) (lf 3309929) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 8707655931444491223180) (lf 125356808634426) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14698504387) (lf 1022413883442593828) (lf 14698504387) (lf 14698504387)) (node (lf 8389501029) (lf 7969840197942238478356) (lf 8389501029) (lf 8389501029))) (node (node (lf 14295408787) (lf 113258757996608) (lf 14295408787) (lf 14295408787)) (node (lf 103915996881045) (lf 9372081009808703979598) (lf 103915996881045) (lf 103915996881045)) (node (lf 6107603027) (lf 1022421581634715708) (lf 6107603027) (lf 6107603027)) (node (lf 8121032793) (lf 6493974574551758274586) (lf 8121032793) (lf 8121032793))) (node (node (lf 103364831641740) (lf 1144052852877934716) (lf 103364831641740) (lf 103364831641740)) (node (lf 105015911211163) (lf 1022431474018287628) (lf 105015911211163) (lf 105015911211163)) (node (lf 12691900403601361141784) (lf 5903624713299868942348) (lf 12691900403601361141784) (lf 12691900403601361141784)) (node (lf 3211535) (lf 8560036937906308562980) (lf 3211535) (lf 3211535)))) (node (node (node (lf 122887) (lf 3457359) (lf 999906875724759108) (lf 122887)) (node (lf 11342766245) (lf 9372080995515052818484) (lf 11342766245) (lf 11342766245)) (node (lf 97926681115943860034904068) (lf 1022439171270885398) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 57731273252903) (lf 6936768483318561112078) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 927820697673220230) (lf 3219847) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 104465417191566) (lf 981901273039798336) (lf 104465417191566) (lf 104465417191566)) (node (lf 130306155323589) (lf 1022418281623388198) (lf 130306155323589) (lf 130306155323589)) (node (lf 8523735143) (lf 693636812161368086) (lf 8523735143) (lf 8523735143))) (node (node (lf 963870385950048390) (lf 1144026463994478597) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 105015777091763) (lf 125358687682646) (lf 105015777091763) (lf 105015777091763)) (node (lf 51132995624981) (lf 1044938474623098940) (lf 51132995624981) (lf 51132995624981)) (node (lf 2072827) (lf 8191210137324945391642) (lf 2072827) (lf 2072827))) (node (node (lf 6375858203) (lf 963864884029161516) (lf 6375858203) (lf 6375858203)) (node (lf 103916399665325) (lf 1022418280012775438) (lf 103916399665325) (lf 103916399665325)) (node (lf 104576584825608357357961242) (lf 8191075021639542636556) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3211553) (lf 999889283538714660) (lf 3211553) (lf 3211553)))) (node (node (node (lf 598033) (lf 3539287) (lf 598033) (lf 598033)) (node (lf 1417387) (lf 9298086854736732602422) (lf 1417387) (lf 1417387)) (node (lf 98531217821735768159698950) (lf 1130517866014703642) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13282196222757233557544) (lf 8191237152325639897102) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10805715085) (lf 1105925) (lf 10805715085) (lf 10805715085)) (node (lf 11879686313) (lf 1144039658134208576) (lf 11879686313) (lf 11879686313)) (node (lf 100949364644900102929465414) (lf 1022420481317765168) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 811091) (lf 7305658333195195957270) (lf 811091) (lf 811091))) (node (node (lf 10805780629) (lf 1144030862511161428) (lf 10805780629) (lf 10805780629)) (node (lf 66524279136309) (lf 139653278580836) (lf 66524279136309) (lf 66524279136309)) (node (lf 1761367) (lf 138001863376964) (lf 1761367) (lf 1761367)) (node (lf 8523800639) (lf 7305703374689027883040) (lf 8523800639) (lf 8523800639))) (node (node (lf 12013854883) (lf 119858310889516) (lf 12013854883) (lf 12013854883)) (node (lf 69823350956087) (lf 1130525561790906382) (lf 69823350956087) (lf 69823350956087)) (node (lf 68725718556749) (lf 8191201122429109239820) (lf 68725718556749) (lf 68725718556749)) (node (lf 3326247) (lf 8191183127821809025072) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 155659) (lf 3227961) (lf 936849883737489464) (lf 155659)) (node (lf 8412490009117514285188) (lf 1026919677798383668) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 4362592289) (lf 137998642151444) (lf 4362592289) (lf 4362592289)) (node (lf 122610177982670) (lf 7010438366023221690382) (lf 122610177982670) (lf 122610177982670))) (node (node (lf 9597722763) (lf 3424613) (lf 9597722763) (lf 9597722763)) (node (lf 95119232770189) (lf 112162668904506) (lf 95119232770189) (lf 95119232770189)) (node (lf 5302231115) (lf 1130512368859136032) (lf 5302231115) (lf 5302231115)) (node (lf 109412288176133264657432618) (lf 6936696429023057936404) (lf 109412288176133264657432618) (lf 109412288176133264657432618))) (node (node (lf 12013756563) (lf 1144013270459334708) (lf 12013756563) (lf 12013756563)) (node (lf 33538930286613) (lf 116562057658446) (lf 33538930286613) (lf 33538930286613)) (node (lf 12396576851988690042896) (lf 1022431476971077688) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 7852433461) (lf 8191210135125922136086) (lf 7852433461) (lf 7852433461))) (node (node (lf 12684894363) (lf 17046741118) (lf 12684894363) (lf 12684894363)) (node (lf 1116994424494424216) (lf 1022405085738827788) (lf 1116994424494424216) (lf 1116994424494424216)) (node (lf 122609976533143) (lf 1022439175700070488) (lf 122609976533143) (lf 122609976533143)) (node (lf 3211529) (lf 882793494069411872) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1597587) (lf 3293509) (lf 972880879779774524) (lf 1597587)) (node (lf 8486322021408760414342) (lf 9298122882434240004148) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 14161584323) (lf 1130506870629826582) (lf 14161584323) (lf 14161584323)) (node (lf 59930430971941) (lf 6936696425724523053070) (lf 59930430971941) (lf 59930430971941))) (node (node (lf 11610988683) (lf 3285391) (lf 11610988683) (lf 11610988683)) (node (lf 11879669927) (lf 139650460008506) (lf 11879669927) (lf 11879669927)) (node (lf 51132458688525) (lf 1130506871569350692) (lf 51132458688525) (lf 51132458688525)) (node (lf 8389500973) (lf 7969885233938512265236) (lf 8389500973) (lf 8389500973))) (node (node (lf 14295670933) (lf 1089600) (lf 14295670933) (lf 14295670933)) (node (lf 846776247694688404) (lf 119860995244116) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 14430150867) (lf 891816086956720188) (lf 14430150867) (lf 14430150867)) (node (lf 113643491687329514818043960) (lf 7231844337501482516506) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 6375612443) (lf 7600869300864496861228) (lf 6375612443) (lf 6375612443)) (node (lf 9224227823600260169882) (lf 1044959917515800588) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 136903762026649) (lf 5903633720499123699724) (lf 136903762026649) (lf 136903762026649)) (node (lf 3227925) (lf 6936804524210208047140) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1171591) (lf 3244369) (lf 1044957166320730204) (lf 1171591)) (node (lf 11879653541) (lf 102266795671606) (lf 11879653541) (lf 11879653541)) (node (lf 954875284410613892) (lf 1130491477735243802) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 128108608413863) (lf 7969822180245194080270) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 3288473615) (lf 3441021) (lf 3288473615) (lf 3288473615)) (node (lf 35737416605737) (lf 14362001472) (lf 35737416605737) (lf 35737416605737)) (node (lf 1062963875027697860) (lf 1022421580158320678) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 15906709681) (lf 6789122477532624715798) (lf 15906709681) (lf 15906709681))) (node (node (lf 3825410071) (lf 963883579015348302) (lf 3825410071) (lf 3825410071)) (node (lf 101717107859607) (lf 8486529212276024311894) (lf 101717107859607) (lf 101717107859607)) (node (lf 51132995510293) (lf 1022431477373730878) (lf 51132995510293) (lf 51132995510293)) (node (lf 2072701) (lf 972862188082102298) (lf 2072701) (lf 2072701))) (node (node (lf 6375858191) (lf 7822338316140471222316) (lf 6375858191) (lf 6375858191)) (node (lf 139100906021037) (lf 1130506870092955662) (lf 139100906021037) (lf 139100906021037)) (node (lf 122610245066955) (lf 7231916387398939181068) (lf 122610245066955) (lf 122610245066955)) (node (lf 3359011) (lf 7010609516003201613862) (lf 3359011) (lf 3359011)))) (node (node (node (lf 79791760605869320014184452) (lf 3277145) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 1400995) (lf 119858981978166) (lf 1400995) (lf 1400995)) (node (lf 963883583311200390) (lf 1130525562596212762) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15638257833) (lf 999877188910809102) (lf 15638257833) (lf 15638257833))) (node (node (lf 14027071633) (lf 94567060209708) (lf 14027071633) (lf 14027071633)) (node (lf 3959857203) (lf 113263388508236) (lf 3959857203) (lf 3959857203)) (node (lf 122609573945547) (lf 1022431476434206768) (lf 122609573945547) (lf 122609573945547)) (node (lf 2056419) (lf 6936768487716607623190) (lf 2056419) (lf 2056419))) (node (node (lf 14563942553) (lf 1135024762902249558) (lf 14563942553) (lf 14563942553)) (node (lf 66524279119897) (lf 138555109113976) (lf 66524279119897) (lf 66524279119897)) (node (lf 48934106488855) (lf 1130517868967493702) (lf 48934106488855) (lf 48934106488855)) (node (lf 17114808510) (lf 6936804522011184791584) (lf 17114808510) (lf 17114808510))) (node (node (lf 29140078338083) (lf 138550008840236) (lf 29140078338083) (lf 29140078338083)) (node (lf 8523341883) (lf 1022401787740766228) (lf 8523341883) (lf 8523341883)) (node (lf 1826911) (lf 999876089399181324) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 8191210149419573297200) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548899) (lf 3391803) (lf 7674701321951836094524) (lf 548899)) (node (lf 1368103) (lf 113261777895476) (lf 1368103) (lf 1368103)) (node (lf 35738221944865) (lf 1130488178931875862) (lf 35738221944865) (lf 35738221944865)) (node (lf 1144036915530088654) (lf 8191029986742780477454) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 10403045515) (lf 3359079) (lf 10403045515) (lf 10403045515)) (node (lf 103915728511117) (lf 8412643141396086767674) (lf 103915728511117) (lf 103915728511117)) (node (lf 6107521035) (lf 1022435873407041568) (lf 6107521035) (lf 6107521035)) (node (lf 1941675) (lf 8560009907512451268628) (lf 1941675) (lf 1941675))) (node (node (lf 46732801122323) (lf 12214919222) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568025198314593337364) (lf 9298140911126400680014) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1513254010118275088) (lf 972878682836893752) (lf 1513254010118275088) (lf 1513254010118275088)) (node (lf 8523800663) (lf 891795195766030358) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805747853) (lf 1035953267681312868) (lf 10805747853) (lf 10805747853)) (node (lf 94905178124558541550665770) (lf 1022413881831981068) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 999917328870719638) (lf 138003608223836) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3326217) (lf 891800693324169248) (lf 3326217) (lf 3326217)))) (node (node (node (lf 172037) (lf 3260743) (lf 8191237178713918963774) (lf 172037)) (node (lf 3825541159) (lf 136351522422836) (lf 3825541159) (lf 3825541159)) (node (lf 8338874188302428700867) (lf 1022425977131155478) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 107598678076771388835266596) (lf 7674566188674247294990) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 13758734477) (lf 3424627) (lf 13758734477) (lf 13758734477)) (node (lf 11879637135) (lf 954875276826345536) (lf 11879637135) (lf 11879637135)) (node (lf 51132458639373) (lf 1022425978070679588) (lf 51132458639373) (lf 51132458639373)) (node (lf 1941709) (lf 999880487445692436) (lf 1941709) (lf 1941709))) (node (node (lf 5838921751) (lf 126452897726528) (lf 5838921751) (lf 5838921751)) (node (lf 34638441930775) (lf 136353669906516) (lf 34638441930775) (lf 34638441930775)) (node (lf 14698602707) (lf 1022431477239513148) (lf 14698602707) (lf 14698602707)) (node (lf 16711876792) (lf 738675007458410522) (lf 16711876792) (lf 16711876792))) (node (node (lf 4228128783) (lf 8412526040109193527340) (lf 4228128783) (lf 4228128783)) (node (lf 68723839311931) (lf 1022401787338113038) (lf 68723839311931) (lf 68723839311931)) (node (lf 136354006220952) (lf 8191029985643268849676) (lf 136354006220952) (lf 136354006220952)) (node (lf 3162391) (lf 7674692301558441803812) (lf 3162391) (lf 3162391)))) (node (node (node (lf 57349) (lf 3375445) (lf 57349) (lf 57349)) (node (lf 15637815465) (lf 963870381587300406) (lf 15637815465) (lf 15637815465)) (node (lf 1026937276964839556) (lf 1130500273828397082) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 1908841) (lf 7674692289463813898254) (lf 1908841) (lf 1908841))) (node (node (lf 5435957261) (lf 3359103) (lf 5435957261) (lf 5435957261)) (node (lf 1369129474381414416) (lf 1135026961187029056) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 1062962225558880396) (lf 1022431475763118118) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15839592624) (lf 7305631311597431685142) (lf 15839592624) (lf 15839592624))) (node (node (lf 5972893717) (lf 1135020364855738446) (lf 5972893717) (lf 5972893717)) (node (lf 105015642742935) (lf 136354072559706) (lf 105015642742935) (lf 105015642742935)) (node (lf 119311307530389) (lf 1022439173955239998) (lf 119311307530389) (lf 119311307530389)) (node (lf 8389500989) (lf 6789140497428692369440) (lf 8389500989) (lf 8389500989))) (node (node (lf 1297071879269580816) (lf 113261241024556) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 16980091061) (lf 1022425976594284558) (lf 16980091061) (lf 16980091061)) (node (lf 1126021967331868874) (lf 7231952416195958210572) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3227941) (lf 882796792604295206) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1187973) (lf 3391835) (lf 1187973) (lf 1187973)) (node (lf 12550758539) (lf 139650191573046) (lf 12550758539) (lf 12550758539)) (node (lf 8486466157489704943750) (lf 1022408385615937568) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016041) (lf 6936651393026784149524) (lf 16712016041) (lf 16712016041))) (node (node (lf 1543675923) (lf 1026915279751708679) (lf 1543675923) (lf 1543675923)) (node (lf 12550840499) (lf 117661435084876) (lf 12550840499) (lf 12550840499)) (node (lf 122609573945487) (lf 138000521199664) (lf 122609573945487) (lf 122609573945487)) (node (lf 1859763) (lf 6936804516513626652694) (lf 1859763) (lf 1859763))) (node (node (lf 6107127819) (lf 1144034161046044762) (lf 6107127819) (lf 6107127819)) (node (lf 94300641436780481642561560) (lf 9298194966416557129828) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 103367511432038939215151126) (lf 138001997594694) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523817025) (lf 7969822190140798730272) (lf 8523817025) (lf 8523817025))) (node (node (lf 55528894341157) (lf 9372080991117006307372) (lf 55528894341157) (lf 55528894341157)) (node (lf 17114325179) (lf 1022408384810631188) (lf 17114325179) (lf 17114325179)) (node (lf 69825364451407) (lf 6789068429939049660430) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375413) (lf 999895880608481328) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 7674728343549600366652) (lf 1138823)) (node (lf 10847144912192706764806) (lf 9298086853637220974644) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 4362543153) (lf 1022407285433204758) (lf 4362543153) (lf 4362543153)) (node (lf 811075) (lf 6936669404126758780942) (lf 811075) (lf 811075))) (node (node (lf 13624369291) (lf 3506535) (lf 13624369291) (lf 13624369291)) (node (lf 130303739076749) (lf 117660227125306) (lf 130303739076749) (lf 130303739076749)) (node (lf 13758980235) (lf 1022439171941974048) (lf 13758980235) (lf 13758980235)) (node (lf 2056363) (lf 7674674278363839266836) (lf 2056363) (lf 2056363))) (node (node (lf 83418980840614172431630340) (lf 12483354682) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 99517816152213) (lf 139651802185806) (lf 99517816152213) (lf 99517816152213)) (node (lf 14027432081) (lf 999900278990553144) (lf 14027432081) (lf 14027432081)) (node (lf 7986667575) (lf 8560226081394077073430) (lf 7986667575) (lf 7986667575))) (node (node (lf 846764701211852940) (lf 1144040758115811430) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 94905178124557991190806554) (lf 1022421578413490188) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 12691760790363645214744) (lf 6051171644292049518604) (lf 12691760790363645214744) (lf 12691760790363645214744)) (node (lf 3260685) (lf 8560226086891635212320) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1220741) (lf 3440973) (lf 999903577189875774) (lf 1220741)) (node (lf 7046766629) (lf 9371972909123995729972) (lf 7046766629) (lf 7046766629)) (node (lf 55531042086981) (lf 972859989528608790) (lf 55531042086981) (lf 55531042086981)) (node (lf 1062977070778040516) (lf 6936714440123032567822) (lf 1062977070778040516) (lf 1062977070778040516))) (node (node (lf 9961593089371192508422) (lf 3252619) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 12819193999) (lf 1135019264605519936) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939107644646129676) (lf 124805576359972) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 15906676909) (lf 6936669408524805292054) (lf 15906676909) (lf 15906676909))) (node (node (lf 819738705199775878) (lf 954875280248963148) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 65425170161703) (lf 9298185950421209350228) (lf 65425170161703) (lf 65425170161703)) (node (lf 14698569875) (lf 1130522266342981692) (lf 14698569875) (lf 14698569875)) (node (lf 1024123) (lf 8191183115727181119514) (lf 1024123) (lf 1024123))) (node (node (lf 4228079639) (lf 837764092986343468) (lf 4228079639) (lf 4228079639)) (node (lf 35738221977645) (lf 1022407284896333838) (lf 35738221977645) (lf 35738221977645)) (node (lf 51133398278171) (lf 6789122472035066576908) (lf 51133398278171) (lf 51133398278171)) (node (lf 3408159) (lf 8191210142822503530532) (lf 3408159) (lf 3408159)))) (node (node (node (lf 598023) (lf 3408215) (lf 598023) (lf 598023)) (node (lf 3959791659) (lf 1135007169977516086) (lf 3959791659) (lf 3959791659)) (node (lf 98530627489893313900199942) (lf 1022420479841370138) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 66527500738633) (lf 855762000700489742) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 9731956877) (lf 3473791) (lf 9731956877) (lf 9731956877)) (node (lf 11879686289) (lf 16643981376) (lf 11879686289) (lf 11879686289)) (node (lf 44535523106831) (lf 137999850111014) (lf 44535523106831) (lf 44535523106831)) (node (lf 958547) (lf 6936714444521079078934) (lf 958547) (lf 958547))) (node (node (lf 10268893333) (lf 14227767301) (lf 10268893333) (lf 10268893333)) (node (lf 855784546461073558) (lf 9372081016405773746266) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 118761551708308) (lf 1022431477776384068) (lf 118761551708308) (lf 118761551708308)) (node (lf 139105000063164) (lf 7010510433512864399392) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 11208532131) (lf 9371873825534146887724) (lf 11208532131) (lf 11208532131)) (node (lf 35738356244535) (lf 1130522263255973902) (lf 35738356244535) (lf 35738356244535)) (node (lf 9224371956382669815962) (lf 8191183108030599725068) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3162407) (lf 7305739412282139934768) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1384593) (lf 3539291) (lf 1384593) (lf 1384593)) (node (lf 33538393350157) (lf 9372062982216054931510) (lf 33538393350157) (lf 33538393350157)) (node (lf 7047028807) (lf 846764697520144416) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 675621314140225556) (lf 893003) (lf 893003))) (node (node (lf 1812127763) (lf 837768495797583924) (lf 1812127763) (lf 1812127763)) (node (lf 12282388643) (lf 125358016593996) (lf 12282388643) (lf 12282388643)) (node (lf 122609439662223) (lf 846777891659677752) (lf 122609439662223) (lf 122609439662223)) (node (lf 8121131109) (lf 8191183113528157863958) (lf 8121131109) (lf 8121131109))) (node (node (lf 12550627475) (lf 15436144742) (lf 12550627475) (lf 12550627475)) (node (lf 136901614297241) (lf 138001326563388) (lf 136901614297241) (lf 136901614297241)) (node (lf 119311441748167) (lf 1022435876628267088) (lf 119311441748167) (lf 119311441748167)) (node (lf 3195139) (lf 7010609512704666730528) (lf 3195139) (lf 3195139))) (node (node (lf 99517145063587) (lf 9371765743541136310324) (lf 99517145063587) (lf 99517145063587)) (node (lf 35738356260913) (lf 1022420479438716948) (lf 35738356260913) (lf 35738356260913)) (node (lf 6376054863) (lf 7969660050658608447502) (lf 6376054863) (lf 6376054863)) (node (lf 3506485) (lf 8191201146618365050936) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 90119) (lf 3522871) (lf 7674728341350577111096) (lf 90119)) (node (lf 125906229469349) (lf 9371783757939645825076) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362592313) (lf 1022431474555158548) (lf 4362592313) (lf 4362592313)) (node (lf 140202699612367) (lf 6493929531958414721038) (lf 140202699612367) (lf 140202699612367))) (node (node (lf 1812045835) (lf 3514795) (lf 1812045835) (lf 1812045835)) (node (lf 97318390292645) (lf 12482773050) (lf 97318390292645) (lf 97318390292645)) (node (lf 7047094345) (lf 1022424878290599968) (lf 7047094345) (lf 7047094345)) (node (lf 811083) (lf 6051252713483388846100) (lf 811083) (lf 811083))) (node (node (lf 10403111059) (lf 12080701492) (lf 10403111059) (lf 10403111059)) (node (lf 1482805) (lf 9371981929517390020684) (lf 1482805) (lf 1482805)) (node (lf 999912930287337614) (lf 1022424879901212728) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 8389566517) (lf 846759199492243478) (lf 8389566517) (lf 8389566517))) (node (node (lf 981886983751221386) (lf 16912449543) (lf 981886983751221386) (lf 981886983751221386)) (node (lf 1116994424628740248) (lf 1022398488668962828) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 122609976631495) (lf 1044959922079203408) (lf 122609976631495) (lf 122609976631495)) (node (lf 3514795) (lf 855771896305139744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1335435) (lf 3195205) (lf 891816086486958140) (lf 1335435)) (node (lf 12282290339) (lf 9298113875234985246772) (lf 12282290339) (lf 12282290339)) (node (lf 97322144410151951708749891) (lf 1022418280549646358) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1859747) (lf 8191048001141289992206) (lf 1859747) (lf 1859747))) (node (node (lf 81000834017446539126980612) (lf 3342697) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 8707709976289488486540) (lf 126456320278586) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698504331) (lf 1022418281489170468) (lf 14698504331) (lf 14698504331)) (node (lf 7315693645) (lf 846758099980615700) (lf 7315693645) (lf 7315693645))) (node (node (lf 12147957909) (lf 117656804573248) (lf 12147957909) (lf 12147957909)) (node (lf 846777897163571364) (lf 117661971955796) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 6107619411) (lf 1130507972691607612) (lf 6107619411) (lf 6107619411)) (node (lf 8121032761) (lf 6789122479731647971354) (lf 8121032761) (lf 8121032761))) (node (node (lf 2214813719) (lf 6862999537914772619308) (lf 2214813719) (lf 2214813719)) (node (lf 9224227824150620029098) (lf 1022435872064864268) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 136903762043093) (lf 6051198665889813790732) (lf 136903762043093) (lf 136903762043093)) (node (lf 3244303) (lf 6936768495413189017636) (lf 3244303) (lf 3244303)))) (node (node (node (lf 188423) (lf 3490127) (lf 999907975236386886) (lf 188423)) (node (lf 11879653543) (lf 837769590544482358) (lf 11879653543) (lf 11879653543)) (node (lf 117111747289283) (lf 1130525562327777302) (lf 117111747289283) (lf 117111747289283)) (node (lf 108203214782563847118798918) (lf 792711605917188110) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 1187857) (lf 3375485) (lf 1187857) (lf 1187857)) (node (lf 104465417158798) (lf 14227767360) (lf 104465417158798) (lf 104465417158798)) (node (lf 114912724033677) (lf 846767996055027750) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449927759) (lf 8191048005539336503318) (lf 7449927759) (lf 7449927759))) (node (node (lf 1253401) (lf 1144026464464650316) (lf 1253401) (lf 1253401)) (node (lf 101717107957911) (lf 136353804124246) (lf 101717107957911) (lf 101717107957911)) (node (lf 51133264076869) (lf 1044959920737026108) (lf 51133264076869) (lf 51133264076869)) (node (lf 2089211) (lf 7969876230037792391194) (lf 2089211) (lf 2089211))) (node (node (lf 4228046863) (lf 11543248940) (lf 4228046863) (lf 4228046863)) (node (lf 12685107381) (lf 1130504671069667342) (lf 12685107381) (lf 12685107381)) (node (lf 104576584825608357357895706) (lf 6936714439023520940044) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3244321) (lf 6789194543922755797030) (lf 3244321) (lf 3244321)))) (node (node (node (lf 335897) (lf 3178841) (lf 335897) (lf 335897)) (node (lf 11611234467) (lf 116560447045686) (lf 11611234467) (lf 11611234467)) (node (lf 118211393151171) (lf 1022435873004388378) (lf 118211393151171) (lf 118211393151171)) (node (lf 15638257893) (lf 891790797719519246) (lf 15638257893) (lf 15638257893))) (node (node (lf 11879456909) (lf 810742499852582956) (lf 11879456909) (lf 11879456909)) (node (lf 11879686289) (lf 1135033558256894016) (lf 11879686289) (lf 11879686289)) (node (lf 100949364644900102929432590) (lf 1130507971886301232) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 811059) (lf 747680007689912342) (lf 811059) (lf 811059))) (node (node (lf 12416393365) (lf 14362386518) (lf 12416393365) (lf 12416393365)) (node (lf 35737953558553) (lf 136354877866086) (lf 35737953558553) (lf 35737953558553)) (node (lf 52232775721031) (lf 1022439174357893188) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523604031) (lf 7674638256163890004000) (lf 8523604031) (lf 8523604031))) (node (node (lf 12013887651) (lf 125355869110316) (lf 12013887651) (lf 12013887651)) (node (lf 8523358271) (lf 1044959917650018318) (lf 8523358271) (lf 8523358271)) (node (lf 1567303803656110156) (lf 8191210129628363997196) (lf 1567303803656110156) (lf 1567303803656110156)) (node (lf 3375405) (lf 7010609521500759752752) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 548875) (lf 3277113) (lf 8191291218610912624696) (lf 548875)) (node (lf 8412526037914533249156) (lf 1135006070465888308) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 35738222010417) (lf 1022439171136667668) (lf 35738222010417) (lf 35738222010417)) (node (lf 139652943790294) (lf 7231799294908138962958) (lf 139652943790294) (lf 139652943790294))) (node (node (lf 10403029131) (lf 3457381) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511141) (lf 9298077849736501100602) (lf 103915728511141) (lf 103915728511141)) (node (lf 6107537483) (lf 1022431475360464928) (lf 6107537483) (lf 6107537483)) (node (lf 1941731) (lf 7674566191972782178324) (lf 1941731) (lf 1941731))) (node (node (lf 14161240211) (lf 100064618348598) (lf 14161240211) (lf 14161240211)) (node (lf 31339638464533) (lf 117661569302606) (lf 31339638464533) (lf 31339638464533)) (node (lf 12396576851988690042896) (lf 1130517868027969592) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 8121147479) (lf 7969876227838769135638) (lf 8121147479) (lf 8121147479))) (node (node (lf 10403094669) (lf 17046683655) (lf 10403094669) (lf 10403094669)) (node (lf 1531963) (lf 1130491476795719692) (lf 1531963) (lf 1531963)) (node (lf 999917878962176198) (lf 1044959922616074328) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 3227913) (lf 8191237162221244547104) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1597603) (lf 3342661) (lf 8191327249606954909756) (lf 1597603)) (node (lf 1384489) (lf 119858847760436) (lf 1384489) (lf 1384489)) (node (lf 13624729795) (lf 855766399216762902) (lf 13624729795) (lf 13624729795)) (node (lf 57731139018789) (lf 7010483402019495477262) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 13758472331) (lf 3482023) (lf 13758472331) (lf 13758472331)) (node (lf 12819243179) (lf 9298194943326812946490) (lf 12819243179) (lf 12819243179)) (node (lf 51132727140421) (lf 1022421580024102948) (lf 51132727140421) (lf 51132727140421)) (node (lf 7315497005) (lf 8560181044298291658772) (lf 7315497005) (lf 7315497005))) (node (node (lf 7822230218758660702340) (lf 524295) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 846777897163456660) (lf 8412697198885266473044) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 14698586323) (lf 1022425979681292348) (lf 14698586323) (lf 14698586323)) (node (lf 136904835801273) (lf 7305631313796454940698) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 2214780943) (lf 7822230229749414133804) (lf 2214780943) (lf 2214780943)) (node (lf 1548349) (lf 1022398488803180558) (lf 1548349) (lf 1548349)) (node (lf 136354006221012) (lf 6493929530858903093260) (lf 136354006221012) (lf 136354006221012)) (node (lf 3277077) (lf 7010609514903689986084) (lf 3277077) (lf 3277077)))) (node (node (node (lf 1237127) (lf 3260753) (lf 1237127) (lf 1237127)) (node (lf 12416524453) (lf 9150422830154240180278) (lf 12416524453) (lf 12416524453)) (node (lf 1026932878448541828) (lf 1022407285701640218) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 127558852821190) (lf 8191183109130111352846) (lf 127558852821190) (lf 127558852821190))) (node (node (lf 5435957263) (lf 3473789) (lf 5435957263) (lf 5435957263)) (node (lf 35737416605713) (lf 1135024762163740736) (lf 35737416605713) (lf 35737416605713)) (node (lf 936861435992506508) (lf 1022424878693253158) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 15906513073) (lf 6936696430122569564182) (lf 15906513073) (lf 15906513073))) (node (node (lf 5972893719) (lf 13825515598) (lf 5972893719) (lf 5972893719)) (node (lf 105015642841255) (lf 9372081014206750490710) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632900) (lf 1130517868430622782) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 8389566557) (lf 999883785980575770) (lf 8389566557) (lf 8389566557))) (node (node (lf 10551960982613844508694) (lf 112161729380396) (lf 10551960982613844508694) (lf 10551960982613844508694)) (node (lf 16980091067) (lf 1022421578547707918) (lf 16980091067) (lf 16980091067)) (node (lf 122610245066907) (lf 7674638245168773726220) (lf 122610245066907) (lf 122610245066907)) (node (lf 3424547) (lf 8560136018197622521894) (lf 3424547) (lf 3424547)))) (node (node (node (lf 1187975) (lf 3293529) (lf 1187975) (lf 1187975)) (node (lf 1532075) (lf 125356540198966) (lf 1532075) (lf 1532075)) (node (lf 1035941177349128326) (lf 1044959918455324698) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136904835915945) (lf 5682272796012252938260) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 14027202705) (lf 11543814188) (lf 14027202705) (lf 14027202705)) (node (lf 3557187619) (lf 7896161338824648720460) (lf 3557187619) (lf 3557187619)) (node (lf 114912858300559) (lf 1022435874480783408) (lf 114912858300559) (lf 114912858300559)) (node (lf 2056403) (lf 7010555464011580047382) (lf 2056403) (lf 2056403))) (node (node (lf 14564139161) (lf 1144031962157006934) (lf 14564139161) (lf 14564139161)) (node (lf 94298575369917379513745432) (lf 139654620758136) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 65426915254295) (lf 1022435875957178438) (lf 65426915254295) (lf 65426915254295)) (node (lf 140204511576254) (lf 7010591498306157215776) (lf 140204511576254) (lf 140204511576254))) (node (node (lf 29140078370853) (lf 139649520484396) (lf 29140078370853) (lf 29140078370853)) (node (lf 8523341879) (lf 1022405086275698708) (lf 8523341879) (lf 8523341879)) (node (lf 52232909938767) (lf 5534689832924518449166) (lf 52232909938767) (lf 52232909938767)) (node (lf 3244337) (lf 7674728336952530599984) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440955) (lf 7969849227131725791292) (lf 77978150488493595035746308)) (node (lf 10846928731713944436742) (lf 8412643138097551884340) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 4362575921) (lf 720658410395402262) (lf 4362575921) (lf 4362575921)) (node (lf 1859683) (lf 5903651735997144842254) (lf 1859683) (lf 1859683))) (node (node (lf 11476787339) (lf 3408231) (lf 11476787339) (lf 11476787339)) (node (lf 130304812916909) (lf 9298086856935755857978) (lf 130304812916909) (lf 130304812916909)) (node (lf 13893214411) (lf 1130522264463933472) (lf 13893214411) (lf 13893214411)) (node (lf 1859787) (lf 8191093040436098662420) (lf 1859787) (lf 1859787))) (node (node (lf 46732801155093) (lf 1135007170716205110) (lf 46732801155093) (lf 46732801155093)) (node (lf 93091568025196665124454420) (lf 125358150811726) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14027448525) (lf 101161714286648) (lf 14027448525) (lf 14027448525)) (node (lf 8523800631) (lf 8191246163922941165590) (lf 8523800631) (lf 8523800631))) (node (node (lf 12684894357) (lf 1144039658604183652) (lf 12684894357) (lf 12684894357)) (node (lf 94905178124558541550665754) (lf 1022418279878557708) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 127558583386204) (lf 1777753) (lf 1777753)) (node (lf 3178765) (lf 8560181050895361425440) (lf 3178765) (lf 3178765)))) (node (node (node (lf 303109) (lf 3293511) (lf 8191246185913173721150) (lf 303109)) (node (lf 7046766631) (lf 138550545711156) (lf 7046766631) (lf 7046766631)) (node (lf 1613893) (lf 1130512368188047382) (lf 1613893) (lf 1613893)) (node (lf 130307766132933) (lf 720654011879129102) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 7527046280383705464964) (lf 3473779) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819243151) (lf 981896874993221696) (lf 12819243151) (lf 12819243151)) (node (lf 59929625468941) (lf 1022431475628900388) (lf 59929625468941) (lf 59929625468941)) (node (lf 1941677) (lf 5903651740395191353366) (lf 1941677) (lf 1941677))) (node (node (lf 84023517546404981246148614) (lf 138547525812288) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 65425170178103) (lf 138552693194836) (lf 65425170178103) (lf 65425170178103)) (node (lf 14430134467) (lf 1130517868296405052) (lf 14430134467) (lf 14430134467)) (node (lf 136904768684216) (lf 8191147086930162090010) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 6375612431) (lf 8486313016404165951532) (lf 6375612431) (lf 6375612431)) (node (lf 33539064504365) (lf 1130488178395004942) (lf 33539064504365) (lf 33539064504365)) (node (lf 136354006204568) (lf 5903651734897633214476) (lf 136354006204568) (lf 136354006204568)) (node (lf 3211543) (lf 7969840206738331500580) (lf 3211543) (lf 3211543)))) (node (node (node (lf 139271) (lf 3424597) (lf 139271) (lf 139271)) (node (lf 15637881001) (lf 12214337590) (lf 15637881001) (lf 15637881001)) (node (lf 1630279) (lf 1022418280818081818) (lf 1630279) (lf 1630279)) (node (lf 66527500755045) (lf 7969840194643703595022) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 3288604689) (lf 3383707) (lf 3288604689) (lf 3288604689)) (node (lf 1369129474381381648) (lf 1144034160575987776) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1062963875027648652) (lf 1130517866820010022) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 129757943038128) (lf 720658409925640214) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 3825475609) (lf 1144027563506122757) (lf 3825475609) (lf 3825475609)) (node (lf 855785096552530086) (lf 138553095848026) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 117112149942421) (lf 1130525565012131902) (lf 117112149942421) (lf 117112149942421)) (node (lf 8389369917) (lf 6936714450018637217824) (lf 8389369917) (lf 8389369917))) (node (node (lf 10805772432) (lf 8412643133699505373228) (lf 10805772432) (lf 10805772432)) (node (lf 16980091053) (lf 1022431474152505358) (lf 16980091053) (lf 16980091053)) (node (lf 1126021967331868826) (lf 7674674273965792755724) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3260709) (lf 999890383050342438) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1253509) (lf 3440987) (lf 1253509) (lf 1253509)) (node (lf 1417261) (lf 8486529194683838267446) (lf 1417261) (lf 1417261)) (node (lf 4899528773) (lf 1022413883174158368) (lf 4899528773) (lf 4899528773)) (node (lf 1117020816129425576) (lf 7010438369321756573716) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 1812111379) (lf 1135001673158066220) (lf 1812111379) (lf 1812111379)) (node (lf 12148170915) (lf 119860458373196) (lf 12148170915) (lf 12148170915)) (node (lf 122609439695047) (lf 1022439173015715888) (lf 122609439695047) (lf 122609439695047)) (node (lf 1728691) (lf 7010591492808599076886) (lf 1728691) (lf 1728691))) (node (node (lf 6107389979) (lf 15301910628) (lf 6107389979) (lf 6107389979)) (node (lf 101717107974297) (lf 9372081021903331885156) (lf 101717107974297) (lf 101717107974297)) (node (lf 103367511432038939215052822) (lf 1022439174492110918) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 8389599297) (lf 828750298540867616) (lf 8389599297) (lf 8389599297))) (node (node (lf 88253503491431971867082756) (lf 7822239241346715402292) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 17114325175) (lf 1022413882368851988) (lf 17114325175) (lf 17114325175)) (node (lf 6376087631) (lf 6936642382528994508814) (lf 6376087631) (lf 6376087631)) (node (lf 3391797) (lf 7010609525898806263864) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 7969876248729490063420) (lf 1204359)) (node (lf 10847144912192639614982) (lf 9371873829932193398836) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 4362543137) (lf 1022408384944848918) (lf 4362543137) (lf 4362543137)) (node (lf 811043) (lf 7010456380421731205134) (lf 811043) (lf 811043))) (node (node (lf 7453250302387237781643) (lf 3178857) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 130304812884109) (lf 9150548933142830039098) (lf 130304812884109) (lf 130304812884109)) (node (lf 13893198019) (lf 1130525562998865952) (lf 13893198019) (lf 13893198019)) (node (lf 1663147) (lf 828743701471100948) (lf 1663147) (lf 1663147))) (node (node (lf 10182981059645083369476) (lf 1135009369739460666) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 103916265447589) (lf 8486529207877977800782) (lf 103916265447589) (lf 103916265447589)) (node (lf 114912791199888) (lf 1130525564609478712) (lf 114912791199888) (lf 114912791199888)) (node (lf 2039929) (lf 972859989058846742) (lf 2039929) (lf 2039929))) (node (node (lf 87971266199692) (lf 1144040758250029158) (lf 87971266199692) (lf 87971266199692)) (node (lf 105016045559987) (lf 1022424876948422668) (lf 105016045559987) (lf 105016045559987)) (node (lf 12691900403601495457816) (lf 6493893502061884063756) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 3293453) (lf 999887084515459104) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1351813) (lf 3457357) (lf 8560289153779092930622) (lf 1351813)) (node (lf 3825606697) (lf 9298194940028278063156) (lf 3825606697) (lf 3825606697)) (node (lf 97926090784102505085681668) (lf 1022435872735952918) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 1062977070778040484) (lf 6789149494732342476814) (lf 1062977070778040484) (lf 1062977070778040484))) (node (node (lf 9731956875) (lf 3424633) (lf 9731956875) (lf 9731956875)) (node (lf 12819161231) (lf 1144026463994478656) (lf 12819161231) (lf 12819161231)) (node (lf 114912724082885) (lf 137999715893284) (lf 114912724082885) (lf 114912724082885)) (node (lf 16980484301) (lf 7010456384819777716246) (lf 16980484301) (lf 16980484301))) (node (node (lf 963853893275631750) (lf 13691297868) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 93696104730989123407855654) (lf 9372062998708729348180) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 8043744303020015894674) (lf 103360737542204) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1040507) (lf 7010609509406131847194) (lf 1040507) (lf 1040507))) (node (node (lf 6375563287) (lf 102266124582956) (lf 6375563287) (lf 6375563287)) (node (lf 68723839311925) (lf 1022408384407977998) (lf 68723839311925) (lf 68723839311925)) (node (lf 51133398212635) (lf 7231844329804901122060) (lf 51133398212635) (lf 51133398212635)) (node (lf 3490079) (lf 8191246171619522560036) (lf 3490079) (lf 3490079)))) (node (node (node (lf 204805) (lf 3424599) (lf 204805) (lf 204805)) (node (lf 3020251147) (lf 112162400469046) (lf 3020251147) (lf 3020251147)) (node (lf 98531217785703672605851654) (lf 1022424877887946778) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282128667113555558440) (lf 8191210130727875624974) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 10805715087) (lf 3506559) (lf 10805715087) (lf 10805715087)) (node (lf 1450157) (lf 16912449600) (lf 1450157) (lf 1450157)) (node (lf 61029271347279) (lf 1044959919260631078) (lf 61029271347279) (lf 61029271347279)) (node (lf 958515) (lf 8191093041535610290198) (lf 958515) (lf 958515))) (node (node (lf 10805780631) (lf 14228168788) (lf 10805780631) (lf 10805780631)) (node (lf 1515577) (lf 126459138850916) (lf 1515577) (lf 1515577)) (node (lf 972894631594852500) (lf 1022435875822960708) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16980590780) (lf 6789194540624220913696) (lf 16980590780) (lf 16980590780))) (node (node (lf 11476967587) (lf 116559775957036) (lf 11476967587) (lf 11476967587)) (node (lf 4362592315) (lf 124804099964942) (lf 4362592315) (lf 4362592315)) (node (lf 51133398294605) (lf 7010609501709550452748) (lf 51133398294605) (lf 51133398294605)) (node (lf 3211559) (lf 7674674293757002055728) (lf 3211559) (lf 3211559)))) (node (node (node (lf 1384601) (lf 3244381) (lf 1384601) (lf 1384601)) (node (lf 33538124849165) (lf 9372080996614564446262) (lf 33538124849165) (lf 33538124849165)) (node (lf 5436416069) (lf 1022420480244023328) (lf 5436416069) (lf 5436416069)) (node (lf 892971) (lf 8191029990041315360788) (lf 892971) (lf 892971))) (node (node (lf 10134659219) (lf 98965106720820) (lf 10134659219) (lf 10134659219)) (node (lf 12282388627) (lf 126457528238156) (lf 12282388627) (lf 12282388627)) (node (lf 999913480378728646) (lf 1022420481854636088) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 8121131093) (lf 8560117995003019984918) (lf 8121131093) (lf 8121131093))) (node (node (lf 14698111123) (lf 16644087928) (lf 14698111123) (lf 14698111123)) (node (lf 136901614280873) (lf 124807724097604) (lf 136901614280873) (lf 136901614280873)) (node (lf 119311441748119) (lf 1130522267685158992) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 7305757417884556427296) (lf 3227907) (lf 3227907))) (node (node (lf 99517413499043) (lf 837768491032854580) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738356260897) (lf 1022421578950361108) (lf 35738356260897) (lf 35738356260897)) (node (lf 8523604055) (lf 666610816350584846) (lf 8523604055) (lf 8523604055)) (node (lf 3522869) (lf 8560136028093227171896) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 155655) (lf 3178809) (lf 882806688208945208) (lf 155655)) (node (lf 125906229502117) (lf 918833285130879028) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356162593) (lf 1022435872601735188) (lf 35738356162593) (lf 35738356162593)) (node (lf 140202699579599) (lf 6789077437138304417806) (lf 140202699579599) (lf 140202699579599))) (node (node (lf 2885787659) (lf 3375461) (lf 2885787659) (lf 2885787659)) (node (lf 103915728511147) (lf 1135009369000771642) (lf 103915728511147) (lf 103915728511147)) (node (lf 7047159881) (lf 1130511269347491872) (lf 7047159881) (lf 7047159881)) (node (lf 811051) (lf 6493974571253223391252) (lf 811051) (lf 811051))) (node (node (lf 12013723795) (lf 1135006071204577332) (lf 12013723795) (lf 12013723795)) (node (lf 33538661834789) (lf 9372062994310682837068) (lf 33538661834789) (lf 33538661834789)) (node (lf 1712209) (lf 1022425979412856888) (lf 1712209) (lf 1712209)) (node (lf 7852564565) (lf 8191201127926667378710) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805797013) (lf 16912539772) (lf 10805797013) (lf 10805797013)) (node (lf 9150418326558640242840) (lf 1022399588180606988) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 122609976631447) (lf 124809066020952) (lf 122609976631447) (lf 122609976631447)) (node (lf 3383707) (lf 8191210140623480274976) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1597579) (lf 3227973) (lf 8191246184813662093372) (lf 1597579)) (node (lf 15503515811) (lf 117659824472116) (lf 15503515811) (lf 15503515811)) (node (lf 13356277955) (lf 846759199962005526) (lf 13356277955) (lf 13356277955)) (node (lf 1876069) (lf 6493974567954688507918) (lf 1876069) (lf 1876069))) (node (node (lf 9887797121270128132100) (lf 3359083) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 8707709974640019669132) (lf 136351925076026) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 8043708269824413548682) (lf 846766896543399972) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7315693613) (lf 8191210134026410508308) (lf 7315693613) (lf 7315693613))) (node (node (lf 14295441557) (lf 119855827861568) (lf 14295441557) (lf 14295441557)) (node (lf 846777897163571348) (lf 8412679184486756958292) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6107586627) (lf 882808887701962812) (lf 6107586627) (lf 6107586627)) (node (lf 8120901689) (lf 6936696432321592819738) (lf 8120901689) (lf 8120901689))) (node (node (lf 2214813711) (lf 810742495222071340) (lf 2214813711) (lf 2214813711)) (node (lf 9224227824150619963546) (lf 124803965747212) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 119311441764505) (lf 8191020978444014092300) (lf 119311441764505) (lf 119311441764505)) (node (lf 3178773) (lf 7674638258362913259556) (lf 3178773) (lf 3178773)))) (node (node (node (lf 319495) (lf 3178833) (lf 999913472794525776) (lf 319495)) (node (lf 12416524455) (lf 7600896327959819272246) (lf 12416524455) (lf 12416524455)) (node (lf 125908377182403) (lf 1044959918186889238) (lf 125908377182403) (lf 125908377182403)) (node (lf 108203214782563847118798886) (lf 8191147080333092323342) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1140973581) (lf 3391869) (lf 1140973581) (lf 1140973581)) (node (lf 104465014505614) (lf 1135023662652096576) (lf 104465014505614) (lf 104465014505614)) (node (lf 130306155323533) (lf 1022420480646676518) (lf 130306155323533) (lf 130306155323533)) (node (lf 8523735119) (lf 6125039690877872898070) (lf 8523735119) (lf 8523735119))) (node (node (lf 1677910037) (lf 1144026463994478599) (lf 1677910037) (lf 1677910037)) (node (lf 105015777091751) (lf 138552827412566) (lf 105015777091751) (lf 105015777091751)) (node (lf 51133264076821) (lf 1130531062436134972) (lf 51133264076821) (lf 51133264076821)) (node (lf 2056411) (lf 882790195534528538) (lf 2056411) (lf 2056411))) (node (node (lf 6375530511) (lf 1135001672419377196) (lf 6375530511) (lf 6375530511)) (node (lf 139100906021045) (lf 846754801915494414) (lf 139100906021045) (lf 139100906021045)) (node (lf 104576584816600607743361050) (lf 7674584201973245181964) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3277089) (lf 6936804525309719674918) (lf 3277089) (lf 3277089)))) (node (node (node (lf 598041) (lf 3211609) (lf 598041) (lf 598041)) (node (lf 12550774955) (lf 117659958689846) (lf 12550774955) (lf 12550774955)) (node (lf 127007486173379) (lf 124804905271322) (lf 127007486173379) (lf 127007486173379)) (node (lf 136904835916005) (lf 8560226076996030562318) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 14026940557) (lf 810742499986800684) (lf 14026940557) (lf 14026940557)) (node (lf 1466419) (lf 1144040757645852736) (lf 1466419) (lf 1466419)) (node (lf 100949364644899552838074382) (lf 1022424879364341808) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 679987) (lf 8191102048734865047574) (lf 679987) (lf 679987))) (node (node (lf 14563877013) (lf 14362402902) (lf 14563877013) (lf 14563877013)) (node (lf 66524816023607) (lf 138553901154406) (lf 66524816023607) (lf 66524816023607)) (node (lf 52232775720983) (lf 1044959921273897028) (lf 52232775720983) (lf 52232775720983)) (node (lf 115457101795695841518534718) (lf 792721501521838112) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 8338730055520019054755) (lf 126455380754476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 4228341815) (lf 675621314609987604) (lf 4228341815) (lf 4228341815)) (node (lf 1567320846287716428) (lf 8191237151226128269324) (lf 1567320846287716428) (lf 1567320846287716428)) (node (lf 3440941) (lf 846773493143404592) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 286739) (lf 3309881) (lf 972878680756518968) (lf 286739)) (node (lf 8412526040113556504708) (lf 1144013269854847028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 35738222010401) (lf 1044959918052671508) (lf 35738222010401) (lf 35738222010401)) (node (lf 139652943790286) (lf 7305586271203111387150) (lf 139652943790286) (lf 139652943790286))) (node (node (lf 11476770955) (lf 3506533) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 9371864826031473524794) (lf 97318390243469) (lf 97318390243469)) (node (lf 6107553867) (lf 1130517866417356832) (lf 6107553867) (lf 6107553867)) (node (lf 2056429) (lf 720657310414012436) (lf 2056429) (lf 2056429))) (node (node (lf 7748434236364146507923) (lf 927841587856785462) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 9298122896727891165262) (lf 33538661720085) (lf 33538661720085)) (node (lf 1513254010252525584) (lf 972878681226281016) (lf 1513254010252525584) (lf 1513254010252525584)) (node (lf 8121147447) (lf 882787996511272982) (lf 8121147447) (lf 8121147447))) (node (node (lf 12684845205) (lf 17046757502) (lf 12684845205) (lf 12684845205)) (node (lf 34638710399003) (lf 1022407284762116108) (lf 34638710399003) (lf 34638710399003)) (node (lf 999917878962176150) (lf 122052435230812) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3260681) (lf 8560172043696106668064) (lf 3260681) (lf 3260681)))) (node (node (node (lf 7158066364012550996100) (lf 3162439) (lf 8560262131081817030716) (lf 7158066364012550996100)) (node (lf 2751782949) (lf 125356405981236) (lf 2751782949) (lf 2751782949)) (node (lf 14161600707) (lf 1022421579084578838) (lf 14161600707) (lf 14161600707)) (node (lf 107598678076773038304280644) (lf 7231844330904412749838) (lf 107598678076773038304280644) (lf 107598678076773038304280644))) (node (node (lf 11611021453) (lf 3359091) (lf 11611021453) (lf 11611021453)) (node (lf 11879669903) (lf 9372062984415078187066) (lf 11879669903) (lf 11879669903)) (node (lf 44535388872717) (lf 1130507971080994852) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941733) (lf 7969930269934786052116) (lf 1941733) (lf 1941733))) (node (node (lf 1237015) (lf 1105984) (lf 1237015) (lf 1237015)) (node (lf 1499191) (lf 125358553464916) (lf 1499191) (lf 1499191)) (node (lf 14295916739) (lf 1130512370738184252) (lf 14295916739) (lf 14295916739)) (node (lf 16712007896) (lf 720660608948895770) (lf 16712007896) (lf 16712007896))) (node (node (lf 4228128791) (lf 8043591158634331406380) (lf 4228128791) (lf 4228128791)) (node (lf 35738222026805) (lf 1022399588314824718) (lf 35738222026805) (lf 35738222026805)) (node (lf 119311374647448) (lf 6936651388628737638412) (lf 119311374647448) (lf 119311374647448)) (node (lf 3293461) (lf 7231970443788607258660) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1368199) (lf 3293521) (lf 1368199) (lf 1368199)) (node (lf 15637749925) (lf 9297996782744185028662) (lf 15637749925) (lf 15637749925)) (node (lf 1026937276495052932) (lf 1022408385213284378) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 127558852821158) (lf 8560117990604973473806) (lf 127558852821158) (lf 127558852821158))) (node (node (lf 2214731789) (lf 3506557) (lf 2214731789) (lf 2214731789)) (node (lf 11215908654132547092496) (lf 1144031961552699456) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 8707800064226900869260) (lf 1022425978204897318) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15638077617) (lf 7010483406417541988374) (lf 15638077617) (lf 15638077617))) (node (node (lf 2214797333) (lf 13825531982) (lf 2214797333) (lf 2214797333)) (node (lf 105015642841239) (lf 125358956118106) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726246480931749908) (lf 972881979761164350) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 8389566525) (lf 6125057710773940551712) (lf 8389566525) (lf 8389566525))) (node (node (lf 1318945) (lf 9150503889449974857772) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 1022424877082640398) (lf 12685058221) (lf 12685058221)) (node (lf 122610245001371) (lf 792710506405560332) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178789) (lf 855775194840023078) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1253511) (lf 3342681) (lf 1253511) (lf 1253511)) (node (lf 1400971) (lf 136351656640566) (lf 1400971) (lf 1400971)) (node (lf 1035945575395639430) (lf 1022407286104293408) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16712016101) (lf 5903633724897170210836) (lf 16712016101) (lf 16712016101))) (node (node (lf 7674638256168252850316) (lf 11543085063) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3959873587) (lf 116561923440716) (lf 3959873587) (lf 3959873587)) (node (lf 122609573945543) (lf 1130522265537675312) (lf 122609573945543) (lf 122609573945543)) (node (lf 2056371) (lf 792716003963699222) (lf 2056371) (lf 2056371))) (node (node (lf 1269787) (lf 14630838362) (lf 1269787) (lf 1269787)) (node (lf 94300641405253634983526424) (lf 139654889193596) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 52232641372183) (lf 1130522267014070342) (lf 52232641372183) (lf 52232641372183)) (node (lf 8523849849) (lf 7305739403486046912544) (lf 8523849849) (lf 8523849849))) (node (node (lf 55528357437477) (lf 9298194935630231552044) (lf 55528357437477) (lf 55528357437477)) (node (lf 12819325111) (lf 1130491477332590612) (lf 12819325111) (lf 12819325111)) (node (lf 69825364451415) (lf 5682263785514463297550) (lf 69825364451415) (lf 69825364451415)) (node (lf 3260721) (lf 882802290162434096) (lf 3260721) (lf 3260721))))) (node (node (node (node (lf 1138821) (lf 3473723) (lf 855787289467928636) (lf 1138821)) (node (lf 10847144904496058220550) (lf 8486430114392524308532) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 4362575905) (lf 1022405086409916438) (lf 4362575905) (lf 4362575905)) (node (lf 827491) (lf 6493947546356924235790) (lf 827491) (lf 827491))) (node (node (lf 13624270987) (lf 3424615) (lf 13624270987) (lf 13624270987)) (node (lf 130304007577741) (lf 9371873833230728282170) (lf 130304007577741) (lf 130304007577741)) (node (lf 13758980291) (lf 124805307924512) (lf 13758980291) (lf 13758980291)) (node (lf 1859755) (lf 6789194534027151147028) (lf 1859755) (lf 1859755))) (node (node (lf 10182836929063844724740) (lf 102263641604154) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 103916265447603) (lf 136353267253326) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912858316945) (lf 124806918537272) (lf 114912858316945) (lf 114912858316945)) (node (lf 7986798679) (lf 936831192039817238) (lf 7986798679) (lf 7986798679))) (node (node (lf 12684894349) (lf 1144039658738401380) (lf 12684894349) (lf 12684894349)) (node (lf 94905178124558541550600218) (lf 846753702403866636) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 66526426882133) (lf 1044959923018727518) (lf 66526426882133) (lf 66526426882133)) (node (lf 3195149) (lf 936836689597956128) (lf 3195149) (lf 3195149)))) (node (node (node (lf 565253) (lf 3342663) (lf 8191291221909447508030) (lf 565253)) (node (lf 3288670245) (lf 139650057355316) (lf 3288670245) (lf 3288670245)) (node (lf 55531042021443) (lf 1022431474689376278) (lf 55531042021443) (lf 55531042021443)) (node (lf 128108474179749) (lf 8191075022739054264334) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 1171471) (lf 3506547) (lf 1171471) (lf 1171471)) (node (lf 12819194023) (lf 13690830912) (lf 12819194023) (lf 12819194023)) (node (lf 100344827939109294114947140) (lf 1022435873675477028) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16980484325) (lf 6493947550754970746902) (lf 16980484325) (lf 16980484325))) (node (node (lf 118207768879251) (lf 139646903238720) (lf 118207768879251) (lf 118207768879251)) (node (lf 31339772698647) (lf 139652204838996) (lf 31339772698647) (lf 31339772698647)) (node (lf 14430134419) (lf 972880880249536572) (lf 14430134419) (lf 14430134419)) (node (lf 136904768684216) (lf 6936804518712649908250) (lf 136904768684216) (lf 136904768684216))) (node (node (lf 6375858209) (lf 9371756731943835041836) (lf 6375858209) (lf 6375858209)) (node (lf 68723570860085) (lf 1022405085873045518) (lf 68723570860085) (lf 68723570860085)) (node (lf 1794139) (lf 8191048000041778364428) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 846766896073637924) (lf 3293463) (lf 3293463)))) (node (node (node (lf 204807) (lf 3473749) (lf 204807) (lf 204807)) (node (lf 1400875) (lf 1035927976698970166) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 1130504671874973722) (lf 56630687899719) (lf 56630687899719)) (node (lf 57731273498697) (lf 846754801445732366) (lf 57731273498697) (lf 57731273498697))) (node (node (lf 5436088337) (lf 3408255) (lf 5436088337) (lf 5436088337)) (node (lf 11215908654132547092496) (lf 15301640256) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 1695823) (lf 1022435873809694758) (lf 1695823) (lf 1695823)) (node (lf 15839396016) (lf 8191075027137100775446) (lf 15839396016) (lf 15839396016))) (node (node (lf 5972959257) (lf 1144027563506122759) (lf 5972959257) (lf 5972959257)) (node (lf 855785096552530070) (lf 139652607492186) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 119311307415701) (lf 1044959920871243838) (lf 119311307415701) (lf 119311307415701)) (node (lf 114852565098911132447113276) (lf 6494001599448057430048) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 2617548835) (lf 8486430109994477797420) (lf 2617548835) (lf 2617548835)) (node (lf 1135011022429913260) (lf 1130517865209397262) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 1126021967331803290) (lf 7969822179145682452492) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3309861) (lf 6936804530807277813808) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1384581) (lf 3473755) (lf 1384581) (lf 1384581)) (node (lf 33538393350181) (lf 9150611981338590085174) (lf 33538393350181) (lf 33538393350181)) (node (lf 5436416071) (lf 1130500274231050272) (lf 5436416071) (lf 5436416071)) (node (lf 893027) (lf 7231799298206673846292) (lf 893027) (lf 893027))) (node (node (lf 3422724115) (lf 1144008872278605868) (lf 3422724115) (lf 3422724115)) (node (lf 12148170899) (lf 9298140910026889052236) (lf 12148170899) (lf 12148170899)) (node (lf 113813078204559) (lf 1130525564072607792) (lf 113813078204559) (lf 113813078204559)) (node (lf 137454121795762) (lf 7305739397988488773654) (lf 137454121795762) (lf 137454121795762))) (node (node (lf 50031738707987) (lf 15301927012) (lf 50031738707987) (lf 50031738707987)) (node (lf 136901614297269) (lf 9372081023002843512934) (lf 136901614297269) (lf 136901614297269)) (node (lf 103367511432038389123694614) (lf 1130525565549002822) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 211114689232960) (lf 8191183119025716002848) (lf 211114689232960) (lf 211114689232960))) (node (node (lf 88255274378863047984037892) (lf 100067638165556) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 139650796044470) (lf 1022418280415428628) (lf 139650796044470) (lf 139650796044470)) (node (lf 8523604059) (lf 7231790287708884205582) (lf 8523604059) (lf 8523604059)) (node (lf 3424565) (lf 7969840217733447778360) (lf 3424565) (lf 3424565))))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 882808887232200764) (lf 1335431)) (node (lf 11342766243) (lf 8043735278220454035508) (lf 11342766243) (lf 11342766243)) (node (lf 4362477601) (lf 792716004433461270) (lf 4362477601) (lf 4362477601)) (node (lf 1876195) (lf 7231817309306648477710) (lf 1876195) (lf 1876195))) (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 6936768500368374268044) (lf 9298122885732774887482) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14698537163) (lf 1044959918857977888) (lf 14698537163) (lf 14698537163)) (node (lf 1126029664382959786) (lf 7010609506107596963860) (lf 1126029664382959786) (lf 1126029664382959786))) (node (node (lf 10182981059645284720644) (lf 1144016568860000314) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 103916265447573) (lf 9298185947122674466894) (lf 103916265447573) (lf 103916265447573)) (node (lf 1728595) (lf 1044959920468590648) (lf 1728595) (lf 1728595)) (node (lf 66528440295481) (lf 999881586957320214) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 103364831690900) (lf 1144052852743716988) (lf 103364831690900) (lf 103364831690900)) (node (lf 105016045559963) (lf 1022425976460066828) (lf 105016045559963) (lf 105016045559963)) (node (lf 103972048106303450790821912) (lf 6936615359831718608908) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (node (lf 3326221) (lf 6789149506826970382372) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1613957) (lf 3490125) (lf 891820484533469252) (lf 1613957)) (node (lf 7046832169) (lf 9371981916323250487348) (lf 7046832169) (lf 7046832169)) (node (lf 97926681079912863791333380) (lf 124804636835862) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1062975421309026468) (lf 7305658328797149446158) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 13892722831) (lf 3449251) (lf 13892722831) (lf 13892722831)) (node (lf 104465417191590) (lf 13825065024) (lf 104465417191590) (lf 104465417191590)) (node (lf 114912724082829) (lf 1044959919126413348) (lf 114912724082829) (lf 114912724082829)) (node (lf 16980484269) (lf 7231817313704694988822) (lf 16980484269) (lf 16980484269))) (node (node (lf 7896026202252887867526) (lf 13691314252) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 93696104730989123407855638) (lf 119861129461846) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1744981) (lf 124807186972732) (lf 1744981) (lf 1744981)) (node (lf 1007707) (lf 7674692296060883664922) (lf 1007707) (lf 1007707))) (node (node (lf 4228079631) (lf 9371783753541599313964) (lf 4228079631) (lf 4228079631)) (node (lf 68723839311917) (lf 1130494775464869902) (lf 68723839311917) (lf 68723839311917)) (node (lf 52232909905995) (lf 7674566187574735667212) (lf 52232909905995) (lf 52232909905995)) (node (lf 3522847) (lf 8191291207615796346916) (lf 3522847) (lf 3522847)))) (node (node (node (lf 204817) (lf 3473751) (lf 204817) (lf 204817)) (node (lf 3959775267) (lf 9371864823832450269238) (lf 3959775267) (lf 3959775267)) (node (lf 98531217821732469624815622) (lf 1022425977399590938) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 108807751456828358694338600) (lf 7969876223440722624526) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 11879456911) (lf 3539327) (lf 11879456911) (lf 11879456911)) (node (lf 1450153) (lf 17046683712) (lf 1450153) (lf 1450153)) (node (lf 52232238784527) (lf 1022418282294476848) (lf 52232238784527) (lf 52232238784527)) (node (lf 974931) (lf 6789149499130388987926) (lf 974931) (lf 974931))) (node (node (lf 12416393367) (lf 14227767303) (lf 12416393367) (lf 12416393367)) (node (lf 35737953558581) (lf 136354743648356) (lf 35737953558581) (lf 35737953558581)) (node (lf 117112082825364) (lf 1130522266879852612) (lf 117112082825364) (lf 117112082825364)) (node (lf 139105000063164) (lf 6936768493214165762080) (lf 139105000063164) (lf 139105000063164))) (node (node (lf 12013838499) (lf 117659287601196) (lf 12013838499) (lf 12013838499)) (node (lf 69823350956091) (lf 137998239498254) (lf 69823350956091) (lf 69823350956091)) (node (lf 68725718605909) (lf 7231970430594467725324) (lf 68725718605909) (lf 68725718605909)) (node (lf 3227943) (lf 7969822198936891752496) (lf 3227943) (lf 3227943)))) (node (node (node (lf 756688309946728580) (lf 3277149) (lf 756688309946728580) (lf 756688309946728580)) (node (lf 90673421238059478307651620) (lf 918836583665762362) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 5973286981) (lf 1130506871300915232) (lf 5973286981) (lf 5973286981)) (node (lf 909411) (lf 5903651739295679725588) (lf 909411) (lf 909411))) (node (node (lf 10403094675) (lf 927840488345157684) (lf 10403094675) (lf 10403094675)) (node (lf 12550824099) (lf 136353133035596) (lf 12550824099) (lf 12550824099)) (node (lf 936862535504150670) (lf 1130506872911527992) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121131061) (lf 7010609507207108591638) (lf 8121131061) (lf 8121131061))) (node (node (lf 12550627467) (lf 16644104312) (lf 12550627467) (lf 12550627467)) (node (lf 136901614280857) (lf 15234719836) (lf 136901614280857) (lf 136901614280857)) (node (lf 122610110881991) (lf 124808529150032) (lf 122610110881991) (lf 122610110881991)) (node (lf 3260675) (lf 7969840204539308245024) (lf 3260675) (lf 3260675))) (node (node (lf 125906229436579) (lf 7600896326860307644468) (lf 125906229436579) (lf 125906229436579)) (node (lf 4362592317) (lf 1130507970007253012) (lf 4362592317) (lf 4362592317)) (node (lf 8523604047) (lf 8191020979543525720078) (lf 8523604047) (lf 8523604047)) (node (lf 3408183) (lf 7969849224932702535736) (lf 3408183) (lf 3408183)))))) (node (node (node (node (node (lf 286727) (lf 3211577) (lf 7674737348549831868472) (lf 286727)) (node (lf 6641602578041397330052) (lf 12080119860) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4362592305) (lf 124804502618132) (lf 4362592305) (lf 4362592305)) (node (lf 1144036915530088654) (lf 6936651389728249266190) (lf 1144036915530088654) (lf 1144036915530088654))) (node (node (lf 1812062219) (lf 3391845) (lf 1812062219) (lf 1812062219)) (node (lf 97318390292621) (lf 1144016568389730362) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663051) (lf 1022425977802244128) (lf 1663051) (lf 1663051)) (node (lf 614443) (lf 6789122476433113088020) (lf 614443) (lf 614443))) (node (node (lf 14161207443) (lf 1144013270325116980) (lf 14161207443) (lf 14161207443)) (node (lf 33538930286629) (lf 9372081008709192351820) (lf 33538930286629) (lf 33538930286629)) (node (lf 44535523156041) (lf 1130512370469748792) (lf 44535523156041) (lf 44535523156041)) (node (lf 7852564533) (lf 855766398747000854) (lf 7852564533) (lf 7852564533))) (node (node (lf 10805797005) (lf 17046683653) (lf 10805797005) (lf 10805797005)) (node (lf 1116994424628641944) (lf 1022401787203895308) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 118211661586583) (lf 138003205554264) (lf 118211661586583) (lf 118211661586583)) (node (lf 3178761) (lf 7674728328156437577760) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1335443) (lf 3260741) (lf 8191291220809935880252) (lf 1335443)) (node (lf 15503646887) (lf 9150548929844295155764) (lf 15503646887) (lf 15503646887)) (node (lf 13624713411) (lf 1022420479572934678) (lf 13624713411) (lf 13624713411)) (node (lf 59930430971973) (lf 6789122473134578204686) (lf 59930430971973) (lf 59930430971973))) (node (node (lf 9887797121270329483268) (lf 3457387) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 8707709976289488437388) (lf 138550948364346) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1679437) (lf 1022420480512458788) (lf 1679437) (lf 1679437)) (node (lf 8389501005) (lf 8560172037099036901396) (lf 8389501005) (lf 8389501005))) (node (node (lf 117110136316053) (lf 524293) (lf 117110136316053) (lf 117110136316053)) (node (lf 828761849185206420) (lf 9371909876321398472788) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6107586579) (lf 1022424880169648188) (lf 6107586579) (lf 6107586579)) (node (lf 66527500640313) (lf 7010483408616565243930) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 4228128795) (lf 7527082324569524437036) (lf 4228128795) (lf 4228128795)) (node (lf 9224218816401005428890) (lf 1022439170599796748) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 136903762043033) (lf 5682272791614206427148) (lf 136903762043033) (lf 136903762043033)) (node (lf 3195157) (lf 8191147092427720228900) (lf 3195157) (lf 3195157)))) (node (node (node (lf 581639) (lf 3211601) (lf 999917870841036888) (lf 581639)) (node (lf 15637749927) (lf 7896044233139708969014) (lf 15637749927) (lf 15637749927)) (node (lf 125908377247941) (lf 1022405086678351898) (lf 125908377247941) (lf 125908377247941)) (node (lf 108203214782563297027211302) (lf 6936804512115580141582) (lf 108203214782563297027211302) (lf 108203214782563297027211302))) (node (node (lf 2214731791) (lf 3416479) (lf 2214731791) (lf 2214731791)) (node (lf 1450033) (lf 1144030862041055296) (lf 1450033) (lf 1450033)) (node (lf 130305886822541) (lf 1130506871703568422) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906709713) (lf 6493974572352735019030) (lf 15906709713) (lf 15906709713))) (node (node (lf 2214797335) (lf 1144026464598868044) (lf 2214797335) (lf 2214797335)) (node (lf 105015777091735) (lf 139652339056726) (lf 105015777091735) (lf 105015777091735)) (node (lf 48933972254741) (lf 1022424880303865918) (lf 48933972254741) (lf 48933972254741)) (node (lf 2056379) (lf 8191246166121964421146) (lf 2056379) (lf 2056379))) (node (node (lf 6375858199) (lf 1144008871808335916) (lf 6375858199) (lf 6375858199)) (node (lf 12685107373) (lf 1022420479036063758) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825607806998102042) (lf 8191093036038052151308) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3326241) (lf 828753597075750950) (lf 3326241) (lf 3326241)))) (node (node (node (lf 598057) (lf 3227993) (lf 598057) (lf 598057)) (node (lf 11611234443) (lf 9298122883533751631926) (lf 11611234443) (lf 11611234443)) (node (lf 127008023109831) (lf 1022439171539320858) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016103) (lf 972855591012335630) (lf 16712016103) (lf 16712016103))) (node (node (lf 11879587985) (lf 837764097751072812) (lf 11879587985) (lf 11879587985)) (node (lf 3691421747) (lf 1144052852273938496) (lf 3691421747) (lf 3691421747)) (node (lf 114912858300615) (lf 1022425978875985968) (lf 114912858300615) (lf 114912858300615)) (node (lf 111830139851395718072385586) (lf 6789194535126662774806) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 12416458905) (lf 1026938371845161046) (lf 12416458905) (lf 12416458905)) (node (lf 66524816023605) (lf 139653412798566) (lf 66524816023605) (lf 66524816023605)) (node (lf 65426915254343) (lf 1022431477910601798) (lf 65426915254343) (lf 65426915254343)) (node (lf 17114808542) (lf 8191147090228696973344) (lf 17114808542) (lf 17114808542))) (node (node (lf 1351717) (lf 136350985551916) (lf 1351717) (lf 1351717)) (node (lf 69823216705591) (lf 1022399588717477908) (lf 69823216705591) (lf 69823216705591)) (node (lf 1567320846287667276) (lf 8191291194421656813580) (lf 1567320846287667276) (lf 1567320846287667276)) (node (lf 3457325) (lf 8191201142220318539824) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 548883) (lf 3359035) (lf 999900278654992440) (lf 548883)) (node (lf 8412526040113757855876) (lf 112162266251316) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 4362575929) (lf 1022401787874983958) (lf 4362575929) (lf 4362575929)) (node (lf 139652943757518) (lf 675618015605342222) (lf 139652943757518) (lf 139652943757518))) (node (node (lf 13624254603) (lf 3539301) (lf 13624254603) (lf 13624254603)) (node (lf 130304007577765) (lf 113262180548666) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107521091) (lf 972865487086747680) (lf 6107521091) (lf 6107521091)) (node (lf 1941707) (lf 8191075026037589147668) (lf 1941707) (lf 1941707))) (node (node (lf 1220629) (lf 12214902838) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 119860592590926) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1513254010252492816) (lf 1022435875017654328) (lf 1513254010252492816) (lf 1513254010252492816)) (node (lf 8523800679) (lf 8191237156723686408214) (lf 8523800679) (lf 8523800679))) (node (node (lf 12684845197) (lf 1035953267547095140) (lf 12684845197) (lf 12684845197)) (node (lf 32439015923739) (lf 1022408384273760268) (lf 32439015923739) (lf 32439015923739)) (node (lf 972895731106496662) (lf 124809468690524) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 3293449) (lf 7674737335355692335136) (lf 3293449) (lf 3293449)))) (node (node (node (lf 106501) (lf 3211591) (lf 999902477678247996) (lf 106501)) (node (lf 3288670247) (lf 126455917625396) (lf 3288670247) (lf 3288670247)) (node (lf 14161633475) (lf 1022424877619511318) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076773038304280612) (lf 7305631307199385174030) (lf 107598678076773038304280612) (lf 107598678076773038304280612))) (node (node (lf 13758505101) (lf 3391859) (lf 13758505101) (lf 13758505101)) (node (lf 12819243175) (lf 9372080998813587701818) (lf 12819243175) (lf 12819243175)) (node (lf 51132727140365) (lf 1022424878559035428) (lf 51132727140365) (lf 51132727140365)) (node (lf 2072813) (lf 8191291198819703324692) (lf 2072813) (lf 2072813))) (node (node (lf 5838675991) (lf 125353386082368) (lf 5838675991) (lf 5838675991)) (node (lf 34638441930791) (lf 126458065109076) (lf 34638441930791) (lf 34638441930791)) (node (lf 14295916691) (lf 936852083230507068) (lf 14295916691) (lf 14295916691)) (node (lf 16712007864) (lf 8191075029336124031002) (lf 16712007864) (lf 16712007864))) (node (node (lf 6375612439) (lf 98967589650476) (lf 6375612439) (lf 6375612439)) (node (lf 35738222026797) (lf 1130485979371716622) (lf 35738222026797) (lf 35738222026797)) (node (lf 1117012018962530456) (lf 675616916093714444) (lf 1117012018962530456) (lf 1117012018962530456)) (node (lf 3326229) (lf 7305757420083579682852) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1630343) (lf 3342673) (lf 1630343) (lf 1630343)) (node (lf 12416589993) (lf 927841584031465526) (lf 12416589993) (lf 12416589993)) (node (lf 8412670172895966150788) (lf 1022413882771505178) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 127008761233574) (lf 7010609502809062080526) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 3288473613) (lf 3539325) (lf 3288473613) (lf 3288473613)) (node (lf 1369121227708629008) (lf 14630469696) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1062963875027697804) (lf 1130512369261789222) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 15839592656) (lf 7231844335302459260950) (lf 15839592656) (lf 15839592656))) (node (node (lf 3825410069) (lf 1035941173053407310) (lf 3825410069) (lf 3825410069)) (node (lf 100617327796375) (lf 126458467762266) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307530437) (lf 1022435875420307518) (lf 119311307530437) (lf 119311307530437)) (node (lf 8389501021) (lf 6493992592248802672672) (lf 8389501021) (lf 8389501021))) (node (node (lf 4362346521) (lf 9371864818334892130348) (lf 4362346521) (lf 4362346521)) (node (lf 139100905971885) (lf 1130511268139532302) (lf 139100905971885) (lf 139100905971885)) (node (lf 120410684874907) (lf 8191147079233580695564) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 8191210143922015158310) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1384583) (lf 3359067) (lf 1384583) (lf 1384583)) (node (lf 12550758563) (lf 138550679928886) (lf 12550758563) (lf 12550758563)) (node (lf 1035945575865442438) (lf 1130493677161185312) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 136904835899561) (lf 6789077440436839301140) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 1204243) (lf 11543830572) (lf 1204243) (lf 1204243)) (node (lf 12282405043) (lf 9371900864724097204300) (lf 12282405043) (lf 12282405043)) (node (lf 114912858267791) (lf 124806381666352) (lf 114912858267791) (lf 114912858267791)) (node (lf 1859795) (lf 8191147084731138834454) (lf 1859795) (lf 1859795))) (node (node (lf 6107127827) (lf 1135026961925505114) (lf 6107127827) (lf 6107127827)) (node (lf 94300641436780481776779288) (lf 9150621013826612281444) (lf 94300641436780481776779288) (lf 94300641436780481776779288)) (node (lf 103367511432038939215151174) (lf 124807858061382) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8523849793) (lf 7674674284960909033504) (lf 8523849793) (lf 8523849793))) (node (node (lf 55528894308389) (lf 9372062976718496792620) (lf 55528894308389) (lf 55528894308389)) (node (lf 140200551866551) (lf 1022407285298987028) (lf 140200551866551) (lf 140200551866551)) (node (lf 6376087639) (lf 5903624714399380570126) (lf 6376087639) (lf 6376087639)) (node (lf 3309873) (lf 936845485690978352) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1204357) (lf 3506491) (lf 8191210156016643063868) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 9150512901047276126260) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 35737953509409) (lf 1130491477466808342) (lf 35737953509409) (lf 35737953509409)) (node (lf 843875) (lf 6789095451536813932558) (lf 843875) (lf 843875))) (node (node (lf 11476885643) (lf 3457383) (lf 11476885643) (lf 11476885643)) (node (lf 103915460010125) (lf 116560715481146) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698520779) (lf 137999447457824) (lf 14698520779) (lf 14698520779)) (node (lf 2056395) (lf 7674638249566820237332) (lf 2056395) (lf 2056395))) (node (node (lf 10182981044251920580612) (lf 12483338298) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 101716973740181) (lf 138552290541646) (lf 101716973740181) (lf 101716973740181)) (node (lf 14027448465) (lf 138001058070584) (lf 14027448465) (lf 14027448465)) (node (lf 7986798647) (lf 8191291199919214952470) (lf 7986798647) (lf 7986798647))) (node (node (lf 12684796045) (lf 1135033558995271782) (lf 12684796045) (lf 12684796045)) (node (lf 94905178115550791936065562) (lf 1022420478901846028) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 12691900403601495457864) (lf 5903597691702104670220) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 3244301) (lf 8191291205416773091360) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1155205) (lf 3375437) (lf 8191327250706466537534) (lf 1155205)) (node (lf 3825541157) (lf 8486529193584326639668) (lf 3825541157) (lf 3825541157)) (node (lf 55531042054213) (lf 1130517865746268182) (lf 55531042054213) (lf 55531042054213)) (node (lf 130307497435301) (lf 6493992582353198022670) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 5301739535) (lf 3539315) (lf 5301739535) (lf 5301739535)) (node (lf 11476983951) (lf 1026932871938015296) (lf 11476983951) (lf 11476983951)) (node (lf 100344827885064449117683724) (lf 1130522264732368932) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906676941) (lf 6789095455934860443670) (lf 15906676941) (lf 15906676941))) (node (node (lf 118209782145171) (lf 139647037456448) (lf 118209782145171) (lf 118209782145171)) (node (lf 34638307581975) (lf 9150611997831264501844) (lf 34638307581975) (lf 34638307581975)) (node (lf 14698569923) (lf 1022435875286089788) (lf 14698569923) (lf 14698569923)) (node (lf 2056315) (lf 7010591495007622332442) (lf 2056315) (lf 2056315))) (node (node (lf 1812127759) (lf 100067101294636) (lf 1812127759) (lf 1812127759)) (node (lf 68723570860077) (lf 1130491476929937422) (lf 68723570860077) (lf 68723570860077)) (node (lf 52233044189211) (lf 6493974566855176880140) (lf 52233044189211) (lf 52233044189211)) (node (lf 3326231) (lf 8191201135623248773156) (lf 3326231) (lf 3326231)))) (node (node (node (lf 335879) (lf 3490133) (lf 335879) (lf 335879)) (node (lf 3020251171) (lf 1116992771199598646) (lf 3020251171) (lf 3020251171)) (node (lf 56630687948871) (lf 846761398985261082) (lf 56630687948871) (lf 56630687948871)) (node (lf 57731273498665) (lf 8191201123528620867598) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 5436219409) (lf 3441023) (lf 5436219409) (lf 5436219409)) (node (lf 11879686313) (lf 15435874368) (lf 11879686313) (lf 11879686313)) (node (lf 52232238784583) (lf 124805710577702) (lf 52232238784583) (lf 52232238784583)) (node (lf 15570960560) (lf 6789140491931134230550) (lf 15570960560) (lf 15570960560))) (node (node (lf 5973155865) (lf 1144027564110495822) (lf 5973155865) (lf 5973155865)) (node (lf 828762948696850582) (lf 9372063002007264231514) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 118761551708356) (lf 1022425980218163268) (lf 118761551708356) (lf 118761551708356)) (node (lf 16980590828) (lf 6789149504627947126816) (lf 16980590828) (lf 16980590828))) (node (node (lf 87650737709102135901454371) (lf 9298086849239174463532) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 1564735) (lf 1022435872199081998) (lf 1564735) (lf 1564735)) (node (lf 1126020317460381850) (lf 828739303424589836) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3326245) (lf 7010591507102250238000) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1253521) (lf 3490139) (lf 1253521) (lf 1253521)) (node (lf 26941055082509) (lf 9150620988537844842550) (lf 26941055082509) (lf 26941055082509)) (node (lf 5973286983) (lf 1022418281220735008) (lf 5973286983) (lf 5973286983)) (node (lf 1007725) (lf 7674521155976508391444) (lf 1007725) (lf 1007725))) (node (node (lf 5570207763) (lf 1144008872412823596) (lf 5570207763) (lf 5570207763)) (node (lf 12550856883) (lf 9371927886321861476428) (lf 12550856883) (lf 12550856883)) (node (lf 122609439694991) (lf 1044959919931719728) (lf 122609439694991) (lf 122609439694991)) (node (lf 8389599349) (lf 828744800982728726) (lf 8389599349) (lf 8389599349))) (node (node (lf 50031738707979) (lf 15436128358) (lf 50031738707979) (lf 50031738707979)) (node (lf 136901614297257) (lf 9372081032898448162936) (lf 136901614297257) (lf 136901614297257)) (node (lf 122610110882003) (lf 1044959921408114758) (lf 122610110882003) (lf 122610110882003)) (node (lf 3162371) (lf 8560118000500578123808) (lf 3162371) (lf 3162371))) (node (node (lf 88255274414891845003001860) (lf 9297978767246163886132) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 35738356260921) (lf 846758100450377748) (lf 35738356260921) (lf 35738356260921)) (node (lf 69825364418639) (lf 7674512145478718750734) (lf 69825364418639) (lf 69825364418639)) (node (lf 3473717) (lf 846777891189915704) (lf 3473717) (lf 3473717))))) (node (node (node (node (lf 1597575) (lf 3490115) (lf 8191237177614407335996) (lf 1597575)) (node (lf 12282306727) (lf 116560312827956) (lf 12282306727) (lf 12282306727)) (node (lf 1597507) (lf 1022413882503069718) (lf 1597507) (lf 1597507)) (node (lf 1892579) (lf 7305604285601620901902) (lf 1892579) (lf 1892579))) (node (node (lf 9887652990688889487364) (lf 3260777) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8707709976289488486564) (lf 119859250413626) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 13893197963) (lf 1022408385884373028) (lf 13893197963) (lf 13893197963)) (node (lf 1941613) (lf 7231970434992514236436) (lf 1941613) (lf 1941613))) (node (node (lf 12147925139) (lf 1144016568994218042) (lf 12147925139) (lf 12147925139)) (node (lf 101716973625493) (lf 9298194954321929224270) (lf 101716973625493) (lf 101716973625493)) (node (lf 5839167571) (lf 855787289937690684) (lf 5839167571) (lf 5839167571)) (node (lf 66528305946681) (lf 8560289131788860375062) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 103364831690892) (lf 1144052852273938439) (lf 103364831690892) (lf 103364831690892)) (node (lf 105015911276699) (lf 1130512367516958732) (lf 105015911276699) (lf 105015911276699)) (node (lf 12691900403601495359512) (lf 7674485122781442850828) (lf 12691900403601495359512) (lf 12691900403601495359512)) (node (lf 3162383) (lf 6936723459416915230756) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1105927) (lf 3440975) (lf 8191291225207982391364) (lf 1105927)) (node (lf 7046897705) (lf 9372062981116543303732) (lf 7046897705) (lf 7046897705)) (node (lf 97926681115941660810297348) (lf 137998776369174) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 65427989127207) (lf 6789194530728616263694) (lf 65427989127207) (lf 65427989127207))) (node (node (lf 13892706443) (lf 3187075) (lf 13892706443) (lf 13892706443)) (node (lf 96768433111182) (lf 1135020364117164096) (lf 96768433111182) (lf 96768433111182)) (node (lf 112713566560397) (lf 1022413883576811558) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906480301) (lf 7305604289999667413014) (lf 15906480301) (lf 15906480301))) (node (node (lf 963870386017198214) (lf 1135019265344110668) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 93696104730988573316399126) (lf 9298140915524447191126) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51132995625029) (lf 999902478013808700) (lf 51132995625029) (lf 51132995625029)) (node (lf 1007675) (lf 846761398515499034) (lf 1007675) (lf 1007675))) (node (node (lf 6375563279) (lf 918828887084367916) (lf 6375563279) (lf 6375563279)) (node (lf 68723570810925) (lf 1022413881966198798) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825608357357961290) (lf 720652912367501324) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3178785) (lf 8191327236412815376420) (lf 3178785) (lf 3178785)))) (node (node (node (lf 335889) (lf 3490135) (lf 335889) (lf 335889)) (node (lf 3959775243) (lf 113261912113206) (lf 3959775243) (lf 3959775243)) (node (lf 98531217821735768226848774) (lf 1022431474957811738) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13282196222757367775272) (lf 882783598464761870) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 14026940559) (lf 3309953) (lf 14026940559) (lf 14026940559)) (node (lf 1450129) (lf 1135032458745249856) (lf 1450129) (lf 1450129)) (node (lf 52232104501263) (lf 846773493613166640) (lf 52232104501263) (lf 52232104501263)) (node (lf 974899) (lf 6936723451720333836310) (lf 974899) (lf 974899))) (node (node (lf 14563877015) (lf 14228185172) (lf 14563877015) (lf 14563877015)) (node (lf 31339772813353) (lf 138553766936676) (lf 31339772813353) (lf 31339772813353)) (node (lf 118761551593620) (lf 124807723843652) (lf 118761551593620) (lf 118761551593620)) (node (lf 2089087) (lf 7010555469509138186272) (lf 2089087) (lf 2089087))) (node (node (lf 11476983971) (lf 9298122878036193493036) (lf 11476983971) (lf 11476983971)) (node (lf 4362592311) (lf 1022439170734014478) (lf 4362592311) (lf 4362592311)) (node (lf 68725718605901) (lf 7674692288364302270476) (lf 68725718605901) (lf 68725718605901)) (node (lf 3309863) (lf 828759094633889840) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1138699) (lf 3342685) (lf 1138699) (lf 1138699)) (node (lf 90673421238059478307651596) (lf 927843783054721082) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 7047028805) (lf 1022421579755667488) (lf 7047028805) (lf 7047028805)) (node (lf 909387) (lf 7231817312605183361044) (lf 909387) (lf 909387))) (node (node (lf 12013707411) (lf 954862086109429812) (lf 12013707411) (lf 12013707411)) (node (lf 12550824083) (lf 138552156323916) (lf 12550824083) (lf 12550824083)) (node (lf 999913480378728590) (lf 1022421581366280248) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8389566565) (lf 7674692293861860409366) (lf 8389566565) (lf 8389566565))) (node (node (lf 14698111115) (lf 16912449541) (lf 14698111115) (lf 14698111115)) (node (lf 833265998702641304) (lf 1022395190134030348) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 122610110881943) (lf 1022439175163199568) (lf 122610110881943) (lf 122610110881943)) (node (lf 3293443) (lf 846764697050382368) (lf 3293443) (lf 3293443))) (node (node (lf 99517413531813) (lf 7822257255745224917044) (lf 99517413531813) (lf 99517413531813)) (node (lf 35738356228145) (lf 1022424877485293588) (lf 35738356228145) (lf 35738356228145)) (node (lf 122610245099727) (lf 5682272792713718054926) (lf 122610245099727) (lf 122610245099727)) (node (lf 3424567) (lf 855785090444673080) (lf 3424567) (lf 3424567)))))))
set_option maxRecDepth 524288 in
private def p36276 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x83c520917783e232a2322c7430c8a2db28bac7150ade2174321514b8eca452c4a8516d908e45ae4608794a2c7345c20d8c96a28b2b1455c84390bb63582586c4571ae924ce2f489330bda17c44b48b0d00fa351606e84fe926717a44b78b3f00fa17dc06e84ff162119163a2864516a5249606e807c8c8b16f439586670ce2194447386150e6e1bb43a38aa716ca1b0438789250b4e057c2d48b45166617b4291870515b60f743b288d911ae22ac45e889711621914373821105da0d5c5374925930a2412485c5a7120b0b7c03e48f982d223ce073807c8b7b239c36886cf0e5e45ac12780eb0b7a26044c2807c8b7b1d0c2de8929114f1dbc4c445bd8dfe1a84075872f049e45ac30a807d0b7a1d0c344c76f131916f637490a50c9a093c03e804f0e8a1d0c39b8747126e245449289310d821c3c16d915311d20f5c12c83b71a8a0f541ba890b05da435440a8813103222ac45e881d114e22c446e86890dce16f43b248e78dd21d1c8a2916d22c619b436886cf0c721cbc31d824f01d600f403e90a5009e193447988e7122a24c46a283b7076a23a410288fa91cf1ba4326804f0e861d1c4738d450ede266a473c3bd07760ec4473820511f123ce374864d009e1d1c4cb891b126635141d783ad11e608144824d459a8a331c3208d2ca2e7012415f517181d201f28b7c0ad054545b68b5866d22c545ae396916982d61cba8b3c97312ea01f28b2c69922c145168a2916396be1d0c8a8516181be0b028a8d15116c1457e82d87fca2bb16843c6c0690f1a21a28abd1570f15456e24081550b4214448acc86722af22e4424515585c601f28a9c699214a01f402482c48fa322e43e849959326265403e51518ede2b528a2c6e90e8e19b48a286d10c760a2c1ea514f8e861a643a383f506ee0dd41bc834507aa0b6c36a82bf229b037c03e514b91b24484887514982d601f243bc7110bda148c2e088771106205c46d83950d021d928a3c5f116194516374866d0e5e0c6c31d514384b20edc1ca514185b60b023aec7410eb944fe1ca91310b8d44f6298842d08d144ee1ac83530206057409d5139a226175c34e85390a6e099c131802ca26f10b42128556a26b0bfc17e90dca1cb1d0c87251338e7a0bb40b990670b8244c640c881d10f144be3a18768a2231c6488847578e8a1d5a896c7410ead44ae07381d290b722f442d51298a561742421c8831085449e0b5824f224b03ac03e5123903a2062890c8ab112d435639f83e721a9447e39f82ed07ca0e4288ec4670c95446e83c88c2a2331cfc1ec90d4a10b1cfc1ed8173222e0e4c3439084a22f0f6c82b46478c2e191a88ac0dd0181444e34986ef0bad4446098833ea21f115c321510d888600b2885c24f0711442628984fca20f125c29585d6a1bf1d1c82883a720a60bf417f90dea20b1e3403450518e8e1a6c137827120a1440e3e1910191722022406c881101943fe29185708f0b1e143f150fd8d621b3a87dc8a70d1143e635990f7893a1a72462c7470ba61bcc1d447818f02231287ac26b0d3943ce3a383f10ed543c63798558a1df1afc05882a290df234c43750ed88ce4132834c3cb0e8e41a2875c103028143a6296852f0059439e24f849b005943961f88768a1c70fcc3b448a58f0a2294344505590ee415484147838f0621da870c8c710e1437e25184a10059437624c8495005941de83b8870a1af435c46b50db8c42188c016483b915620ea86cc5210bb616fa86bc8bd1129191e22b864690bb225c455885ca1ab0bb41c850d390de234c46150d181f604aa867c3ff06d543361b7806910161e36454878ca197109423550c9807a023c25f80b2a18f00ec12081d9041543161a3837ea1871e9c46087c0a18314c42e940ff820203fc37a50bf85e20e8a85ec26d0d3942ee2bb86f4a173042c2a785cb0a7542de01c816300f942663249098a16b076410450b3849a19ca858c04f0856124c23450ad8c3a18842254f8da15a3e3423d8f98a15f13cc2158468a15b120c23f8f86a097412c237846d09da1094264504b89e6412a855c74704ca1a72854c16b2149429e249869c9e9b08bc11a8f4ca133013484c50a5809a091403e50a38476102c1b550a18b9a1a7284fc2610d7e427624b869ca13723043f45099845200ac2365097809e01f284ac61f21271d0c37a509186520dfa847c18503120ca2846c191032a0ca23e7c8c10f9d42261209088a117059c0e95089809a0764114482d917e20b236dc739210e170c1c9886f0db61e144618754a10f1ce440788170f0a1e0c46188770b82170c36c86790ea9421637285c48eb31d0435a8758a1071cec38983eb0ec9420683f875511861e1440788ad07221a14373507f8cea19ec373839120fb22c445e8812a0f701dc2d6507991a6203a83bc78111a9413e82785d88707185438386a5070541d61788328a0e721bc29084390f0a21442a550718c3a18e2837c1e7058e09f213fc2c704fd41b63a284970bad41ae094819ca0d31aec3ae506782e60e62832c1310395418e3a285310bfe12742e850618e8a14c42ff849d0bb1417e30e84470c79417646a905b918e20421c1c1f10c610e061c1807b0701416639e85210bba16fa82bc73d02e60e52468c8d311a141563c188daa0a7175c37983a6a0a3175c827c5370a7200b2826c61f044e193a825c42b08e1) (ReplayFast.packedGroup 6 0x12dc41c8bfd0e621bac85b8558934b27ec4dc83b5134927ee1db83bf13f520e640486cd0ce220e434c8bfd0e62189403e90b702ce05745f68c9319c6113464b8545084a305c64986eb0b1e32242b48b2299c72fb46498c850a8e1d0c499483990121cc436686ff0cce19c441c4c7581a60742628c0350a8e314408b8c6f90ca1e9e46087a69263266c3b7893090731d143a187370d321d1c5fe807d06fa0de441c864512661dbc2ee8b54907324cc6378add15ae2a0c5678a0714a61c3c290883898df1dbc204841516aa2aa45b38a3514e214841748717210124ce59a87958ede2b0a25bc8e70b7a118c40486cd0a0a199c33886510c4a01ac06180e501d2037c28b8519096e11444998d6119e2325c20e8795181310e455a483985d20ed41f390808f2b1d143a18b2916122cd42f8860d181112de38d873106b61bfc35086250c2a1bac34c87470a7a338c3a985590aae043c219844b219618b40158889111622f445588390fee12dc63a8b8b18fa0c741058c6f0542345a25bc7530e3633b43b78ab50e8a177c5878795091212da676c7450e8632de5aa85df16011e563ca8ced02aa336467a4795821e0d6c34c87470f2a055469c831d04160a8465b8d1784ee26bc4dd82e906211e5601781d10f821f0c46088b90f2a219c67a8bd91a72020418e809f041609dc65b4cf58e8a1d0c2cd85a10ac211dc5554ce38a7a1bac6c3855719e2325c0aa90cb083a35c423b85a119b3219c45c88969557181c5554cbb8f2a426c16a4aab955635d2628c47d0b4130fe8b58788912f1f0c0e848098d9a1c6c395889701d2037c28b85191012168c61f8c0912662f740d98c96987f1d143a1860c98133644499cc55197520263a287430c0e2aac4998d1b19ea326c5f08153101206ac62148098476030c03b806b05a61fac45c880906de0cb409f48978e561b3433386710d32225c2d48bfd00f9225e44b862508a21c6c628807d028605a40af8165187e302465dc745195b2ca42f08af2987f3154604cd6119e2345c64b8c0901a630fc8b1823b05a61fac45c880906de0dc4196830b211232ea61fc6ed06ae30fc52d843914c531562ef85dd15d930fe66c8c3f066a345a628c69917f9225e34c8513112e2ff6024804d057d225e3a2874300fa169c0b48607155624cc44b4bcf96322d1c22b8b6695571d0c5558b0d961a2c642f58b46961b17b42f88b0a95571d143a18a4d96aa2c3c2fb8b3c93db1d143a189df95ba2b3c2f68ac8912f1d143228d90902301a43c588b90fd60b4a322cacf0bba2b0a231c5bd0cce19c447387450e86191436a88970e62261423189ed00fa169c0b485a913be144c40849ed8e621d143a180e90a2e14644ef85a31023181c237893310222b8a4efc6250e8a1144555916312372d4c57f85db1665118e398891b00fa037c231491b8b4e2c32231c699057e17a4398891b0e8a1d0c34b874707ea0d444f6850313be118c58649ed8bd21cc43a286eb0e8e27b42d385a30b2201f423590cb01ca146401280290306293455581bf18a2106462a4aab8e8a2aaa5a5c15f02712c4688087ea961b1d143a18a9d96da2d4c2f68b44949b2e045ee8bcf09622bfa4efc51700fa169c305846d0a05246e398891b1a02338c20c8ada92371d0c376874707ae246c526807d02be0d544ef4a4d87ae459244bc6450daa16f43388699112e0f5c48d8a4d06f2458403e4a4d8e861d1c4efc9df15ce2abc1ec8a7a92370f5c3a186ed0e8e012c02689a112360d641f389129477431c15e49f785d20bb44fb49d7917a1ffa44bc5bd0e56191436a86670ce2239c5868a4d169601b41be816702c605741bc8a3b0452008c44b874707aa144c05981a0912f28ec114802b0c4a083c44b86eb08d6163c4eb8a9d0e8e0f5454289c5157e282c22b83b31a59293656d86450daa037c0748699149a2a741a282be961b16f439586450daa199c33888e70c4a1a645868adb169603941518b1105412d2e34c807d214a45ca59fc707116322f445886e696231d143a186eb0636082c015801d00fa03a428b8a4d08d643142c789ed0c0e24ca3f9c8c70fe52c3631287450dd61a64036816702c60de451d822903b200ac15080b10896157454e8aaba28a2b4254ec7430e8e0fd45264a939172219a530c8bf0f3d2936671841d190128ee3a186990e8e28a61fa82bc926724cc64d49ed8e8a1d0c4f68b59164217ac5a549ed93da451c59f49ed8bda17dc5884933883a33d2408c7450e862b9c5688abf159617c458646458b7a199c338865111ce1b34322873122f224cc1be816702c605741bc82db0e8e277c312820f1022225a4efc9df150a0f9c52c49df87ba0f8452648118e8e0f5453082b31021225e3a383d513da2b8c55588971475204630a87370dd61a5c3a389df145220444eb4a61990232b45fe8d23082a0c3450549df8e1e1b042c789df0b1928a638786c109fe13f44efc5e908a61d9486b864293af1d1c1ea8a9d159628a44ef8897875a45da408c70f0d82452c3b288d911aa22ac46388971022443c5498abf13ae298412c83af21a9452e2fb8b16926719c4333873122f21b3432886150e8a1cdc375869705be454c03e909707ae0acc02589970b1e13f4360870f1266452c4b4517ba21e448440a51798e8626843a38aaf0c4a0b7c16d8ae700fa27c41be83af07aa)) (q (ReplayFast.packedGroup 6 0x1d9c3b483d70ffe1bc434e8b8117c11ffe44a890f007200ec193835b11d63044300891712c60bb43ff89209823005c00a8bed83062f860398071007200dc0e9819a8fff204c38c8131117a1ffc19e491d923a24a25eccfa91db20cd47cf4bb78bbe32e248ec9810606242c23188a707aa0eec48e890b007a12dc4758bb703e225ca5dbc073060601d41bf803b1f520d74487491d921600f425b90e3176e0eec38187390d421dbc48e88f517b20ba40f882590806101c187827d17bb1fdc3f3c8ab0fcd2f6648e88f505d207c412c8391101e234c3f187f104fa106418748a7a1ca229c4c04bd58cce19341578bae979f123482c4bc9807200ec5fc8ca7061633ea5e1cec91c4e06dc7914bbd8cce19325d9cbb313010a16142869c976f1dbc4c94bb38ede24a25d7c6670da10fbe1f78768973f08fc8664b8b8a4617b42e04841915621025c0c017002a17340c14aab807200dc0d049ed8af21bd249cc1f1127126e6174830e92930c0437a49398d4a185438383b905ce0d743178931861e222e44588ab0fed248612c83af2231242e01b803b05b609841504905911222f43f248f385ce0d7419d48e7a0fa1b9a44ac03900760bbc1ba83268f3f07c46534737845a336a34cc2ad05660ea234bc069187e029a31cc26b07da0b122dec52b0ab912de30e84b68a1b225445e883e896f19b431c446388c6260425b84630ede1d0c4c444dd9156222a25bc92908c71a5c26e85bd0ce212dc36a88e708c61a6447986250e861bb43a3850d0ede1cdc640890b07ea1cc416f82af00fa057c1ab47378e861d1c1ed8aa88a1b1b5447987430a1a0acc6408add0e8e0fa4541450d8daa23cc6468bb7019624142868845117e1e7c05c8081010e2e2c624818f192e1d4c63e40b9808202e234bc8e70c2a16f423186ff096e1b5434c84dd12421cdc20d85930cce19c432887450e861a5c49880dd00fa169c4f68ac9157a2b745678ad70a461b048ba84530c1613ea498c8e70b7a118c37f84b70daa1a6426e89210e6e106c3388905920a1d143a186970b4e182c27f8abc924313742de8671096e1b5447384630d32189439882df00fa248449c815d186e24c40d68d4a927301f40a180d50a1a212c45487c503a11436287850d090211d423d84a71ada3574212844a92631d0c3a3890a92431d0c3a3841508120b7c16d807d06fa0f544858d228f1722e43c58068922b143c486d15700d11cde33386710e5624143a185a702be16a449987450e861cdc3768747121a1dbc20a8409168e2d9c5548b551a02148c38a85dd055e42041ab82ed14e124363a2874313da182c68d4867911222f4464480982ba01f226ec4d50b7a19c425b86d511ce118c34c88f30cce1d143a3886708d6009401484dd191a060c88a8c61034a2f5226ec4d50b7a199c4738463096e1a64433846b004a1b5488a85bd0ce2118c25b86d511ce1a6443384d50cce11bc865846b004a00a426e880892170fd416f889186f201f226ec7450e8e060c44884dd03522eca448c89117c22ecc2c481a3175d22460d581a518221624634480991222022479c8f910721cc2448c6eb0bd2137447987310b1a20e40ae889091e723e42d38891924a2eda404c8090e6223e42be8c9a90131cac41c8c93190a202464b486789aa239c2de8463096e1a6436a86710e8a1d0c44888f30e6220e4433890b09ae24343088c9a8f6322fc3d8490d8e62242c26b84d909aa1d143a1890d01ba181c5f0490d8e62135403e815d06f21d143a187470c220fd462181ad1aa5242e41c84d50e8a1d0c3a38c8d121601f40ae8379186e06b40d7861107ea354a485c4d50e8a1d0c06e8bd509be18446c048678b7a19c425b86d511ce118c34c889111e61cc441c86eb0e3615842c7815d00fa030c07180dd121635ec646847702aa167c43388b90f8612dc2de86710daa239c2318699107232340e88415081234cc8a78d4a921711d426c8bd9176e2e040aa859f10ce22e44248511095e2f72479c6670ce2242c26a8743179e1dbc564845715ad224626a88e70b7a118c25b86990daa199c33886510c2a1d143a188f30e5623e46838c89083622442d18ad715ba2b3c49986c30e1e17c424690590c86448443a48f3896e35a447385bd08c61a6436a86710dd61c6c3988d6d090220e464480d502aa23cc2b0858f0b3e0574433807d1172038c4248b9f0a2212bc6b848f389aa22463a28743155520e60b388f2901310cc3a186eb0d2e12ac2a184c90aae2ac43b78aee8d331b5437f86a10cce194430a87430e6e1bac34b804b0092013c27e869907562024395858f121a24c4361883908ae35a46b68715221e22444698885118618b43aa84330956150c2648557127122be46388af0dcd20e64b5876f1245202634b8049009e13f4026804b0e861bb41ab8911101230dc5d78c3309b220e2404c6970092013c27e8809121b1d0c41cc9570ede2482404c809009a012441c833519a613645de48399a1613645e14809809e01346838335199d1a6634b8049009e13f4026804b0dda1a641ab88091a6633f45e48cc71a5a30a419a84d91219202640487430e8e20e234cc7430e8e1cac34c88091073247c3b7891490130ec41db82db11d11a66375804b009e163c34b804909fa34cc69c8bc91a5a30a426c8569129112de47384630b7a19c434c86cd1012) (q (ReplayFast.packedGroup 6 0x44a63c187caa0cf10e4833511d8206057409c511582d616ca889c265074d22661e183a69087093c1bf44e5891a148c449889921c2210c42f85c709ca06dc2ba510f8f121f7c109510784661e2a87dc26b074543ae86885c2a1c70fa440c8d74a1b30ba41c950d783e223aa866c5292199412e351904aa0cf176c833889ea1a72354870889ea1a3434c3aa50cf8d521d52866c4470aad432e0488d70a18b024406046b58d6a44b2860c62d217f152c85cc857111942d635b844720e142be128807ca15b1aec896509b8a46177c84cc48b0b7d420611d90cca0ff148483ec48d0b7d419e2a5885310e5414e0818138a09f1e243f782d4a09710e43164fd58d421d5241fc83f10b615ba794c42508d936463bb877c913f122c44f48eb8e0e23aa34bc02f0d2d361e3a291389b031cfc89f4c9b8e72420260bc2d919352e2e1f2913293f72e0489d48778e7e21da46fc745209d19de33b907e91a703548ad48c78e2a443a460c23b219d22fe027904a917b120428748bb8e8e414a45cc73f20cd22de1de89fa916b1d1460b43ef8e860fba459c74321c51a663a386989073093c41c48ad8e762e2a455c73f228522a60ae90c4913f1cf486c48878aee42e21cac73f072918b630a862c822b00c408a46438c2e190a0fac03303e907de01981f683e700cc0f9443d806a10f221dc035087510fe01a843e814700bc05140a5805e029204fc02f013d028601780a0814f00bc0534133808604ca08cc031023108560228214842f011410b4213808a084a10dc04504350476018811c888300d42204219808a086208dc0310235045e018811688b7011c22d445d808e117222cc04708b11186023846088bf011c22f4883918e221a3c8c8d30f211e3e469878e802722a400948279152209a3e9c8a90fa51e664548798909722a444f47ed91521fb2418c8a91095209645488308ef722e43bd481d917220923eec8b90fb91ea645c87a89007207440147fb903a1fea3dec81d0f79108e441842290bf220c42f48579106215a41ec88310791eee44187ba914722ac87d41d7917a075a444c8bd11751fd645e87f490a722f4429487f917a222240dc81b10fd20ae40d882a9143206c451486d903621b2427c81b109d20d640d88349103220445047ef91021fba3efc8810fbd1f5644087d49047220446f477991821de240fc8c110451dde45f87768fb322fc3ec46e7916e1b9a3e5c8b50dcd1f2645986e68f2322b43734423903e108a0ebc7cb03ad1e3e3e481d680d31e4403447898f1e01a23c3c78900d11df63c3806880271df4009477f8efe004a3bdc77b00251de63bc80129af710e435187050972027415281e70c61206640c881d11ba1d926bac5f507d205cc1c986e50e760e5434386df0d021d94438c8d5118e21c42e343918e7e0e421ccc73f07310e4e39f8392872f1cfc1cb47558e721d523b2c73b0ec9170e39e85c28b8f1cf42e345bf8e7a16fa2e0c73d0b81171639e85c48c5f185431746318c2a18c2215c04f0855325e0248c969697012c5a54d7180924452614c51318512476358891c88c71d042314d6d809e44f26b4c2612281358601c90d09abb013c8654d4b809643aa69cc745218134ce3a390be9a5b013c8574d23848242d268dc247213108a6026822888db013c2364471809e11c2235c04f08d511a6027846888df013c23747678e861d9a3b5c7430ed5082601d82088bab1d142ea45d38e8a174a1d4c747075117663a285d88ba31d142e845d78e8a175a68bc74522511d6e3a0875a83cb188c0f244318c4210c2327c61f0c9d04ee025813a827b012c09e41418096050209fc04b027d030602480c0816700dc059412b807204aa09cc04b027118ee30e863a8c9b187c326464b8c3e192a103c03b040d083e01d820e841700ec105420d80760832225c03d0895112601e8448889f00f4227444d807a1132228c03d08a10e8e3a383a2874b1d1c1d243a78e8e0e9a31ec61d0c79331e0248cc696b31ce45ac4d0b8e8a441a00ec03b003912de35684b692171acc4854d078e8a444a680c03d21591dde3bb8012812b025434e4cfd88da188421686f499eb1bd40868ce299e31a54138826f0dea33b629985350059338e34a8ce298a305446284ce38d26026c86d4cd399a63da420c8f5c99a7106c20e8fd4999f06840ce808b0165331e06f84eb192d326e13080df01ca0afc84482a0885710ac2354c97812a03025dec61f044e2ef2649c61d0c761cbc1258c32991b19b43964c898d4a07c413e4c858bea2d4a5acc73d0e762d62640c61f0cce447263ec41b1ec931a62d4873098c3106420e8f7497c30de45f04c498b461cc261fc5290ab530de0af815d0e6130ce396872f02d60dfa614c49309fd305e29586f497c30ddc03e4bd58ce20ddc397401d80de00741054b81809601341ac49779c5a3b3c0db8f2892973cb476981b71c65247628986d49203389420c8e26901f053c86647858f0a203a475c615110a1fc4317830f0ca20d6c39748a78dfe1a8430a8739110a1fc44618631062615243aa48958c3e2ef23b4c92913021dbc3b447ff8c3e2f523b4c03d096e01cc038807522ce185448588a708c62474480889513121da43b3890f0ffe1a541558bd50da2194460886030c02245c47589771296258c49087170d8645ea3ffc90b114e118c48e89011312) (ReplayFast.packedGroup 6 0x4c6a995cd1d082e33da994cc951a2a105c677532781ca146a585c5fd16154c96125820aa6471c1c315830ea64331dc636830b17d54c7e98f8c77083231ca98fc41b083a33726c4cd731b1215a4620531d85b61b4298dc0fd0116436a98cc17f02f600b298bc5ed15311e363c68598a62b1ae4838531382be160409e5311884a1132987c82710d1161e2c386f4a61b09141144d6182b23582985c1d9040d4c2635f82a49bc337847db82771fcd4c1e07180eb09994c16358851901c2133a981c6cb0d394c0629185c6a5ff10e496f52fd892e174297dc24b041d4be6013820aa5ef199c36743c58d5e0f143ae51b5a136177c8da519983e24662463c617118d4bd60e18e28a5e7056c09d52f18de6172c82883a8a5df0b9c38c8790a5db057409f52eb8a62162a86fc5cb21bd225e3c58896a5d310cc31652e782623bf2972c0cf059a027c8b587e893730d9c4dc52e391461f228ccd23105ce4662970c4dd10e94b7e31684b525bb20f444652db849a083a96cc17324054b5e1ad85930e614b563a192d385de1bd2968c25907214b3e22384b684e31bcc9538271074d4b3624b84a108954b2e1f59064a5930c842af4205840a1ae414f52c782d24b1607481d2a5870bd408f8324a5830a9c15181fb04ce00b295fc52b23294af60c08d0aa57705942d652b983024ade298906ca3631ae48d852b58af64ace1a686f4a56319c43b4807ca55f276c4f085dd13d14ab618581f2a55704f4954c107020a1bd2269c15f0b0204ea265c4d30d1e132a953c2fd04de0e9a952c11525470dac950c80d0f5949ce2398421022e49cc21d529f8c82085294ec6b90c754a6e06a88490a12135491e445f8c82085422f88350fc1429e22684490d6e429a94cc7d904254a5e01780d10ef918ce31984c108954a569278786a5271a4434d84cea523059c06d922ca51f1b1c34e528d882a074266cc06700c6017c66c8598a5170c7c09552898e5619cc31e872b250f1ab43395285906a1eda941c10f0616151c2ad832714413c4e02380431e254a063c487ef059d49fe93387cca4fb10ec415879ca4f701ec2d8527980ee16c293bd273022d49d624b8d16a4e720ac3d7527188f21e2a262c68f0d360a7a25ec4bd098a1a7210fc04d02b203ec03e821f027149be0a880f10ad204ca936c1d500ba017c3ef880d0faa085c1b6865303ed49ae2a786f4a4d344843e452678fb20852915c0d92455499631a844ca4c7042437a526181e2045a92fc1dd0415497608a8009013d496e1a186f4a4b310641b852578faa1e6a92ad205022d494e0798116a4a313b42c48468a49f1e9c08b524d80ca019c0fb92470239492e0fb9249842e1f643e652478faa1eb2922c33503aa085a921d16b0f4149063b68adaa47f020405c523d81120364060523b8de20d5a91cc249041548de0949235864a0ca4919c24b041148c6173835d061d48be073908aa45b00f403e522b811202ca914cb2f0bba2d3a913c9bb077a2a9a912c70d0e16299a911c163063a0e22910c22f0431487e116850aa43b058c194521b9ad633543208d8aa433151408b5217868e04fa330c7891102198290ac10d005926960ea81f2851b0a3410449a3981a0c3465e48b7934a22dc1d883bb1345484e01e803709990bae3a391ee83d30bac0f48312a4030bdc900521184520afa907c15b027d48360db8e2a8d7b0f7c35e520b87520bfc0a051b98e0246e2904c51f236d433e38090cea40f1a8c8e752058f321eaa901c2e9075a0e4a900c3ed23ff09ac1d451fd891612e235ec1310e3247e21e4c6bd07921d728fdc103027547e61ae91f785ce0cf28fac37523c947ce098833ca3e31af43ae51ef85ee1bd28a9c59322a5119e233864aa3db07c4383862ea3d70b9c45851e98d0e0e628f3c61511611b7e36f8764a3cb0bbc19251e386ea1cc28f0c67b0ea9477e17783750645477613082a2a3b7098416051d9819a029a8ebc173072d475629486f4a3a707c418751d18a4217028e7c4390c6147361e182f11219472e1e18d32a39304a4192505585da0f9482a51c7a1ce1a728e2ccf1074d470e34185bea35f1c0c35491aea383022401651bf8d8246b446b9082a37b0b9c38191aca3771b1484151b98d4e1d528dbc1310b2a15c28dac6a721a115d609884570ae946ce0ac8138a0ab21e43c1912311b622e43409082971705cc5c585c10d0241528d8c2050c7546be1df8754a35b185c38b88b0a35704a42ad51a984b20edc88f511185da44428d3c07b0b65469617283a2a34745042b850ff826243fa8d0c69b0545467e098871921fd46761768392a337057c09f51998ff61b9a8cbc4930c1146560948558a3271a1c2e351918a5215628c7c167070d2c4658882d4a31b0bc41925113878e444a8c5c15b0271462610286b90c79461e03b85b2a30b125c8ab51838d7a46061e9875ca2ff0ebc12c8394a2fb147c2a5517b873a0fd28bcc1690b6145de13283a2a2eb0bc437a490d84d60e9a285c90d0a1545ce1328d32a2cb09bc138c27121d1458e0fd829ea2b710a422451578d7e02c426751538ca21cb28a7c6650c95452e2958556a28f060486f5145884a11a28a1c1a30ae1443609482f3221a15728a0c85f0f9544fe2948556a27b09b405d82c0a277058c1bf5139887620ac03446f98df218b2899c73b07d20ba43b288af11a9)))) (q (q (ReplayFast.packedGroup 6 0x1b0c463523f818a48fa146c2490519485e0ae9216a37717f48dd48878852221a231c68d08c5348e01d8d22a95709641f383909c9706ac0d78e4aa8e70bd4a395135a1ba44d40bc83a693731bf44dc54a996664ea6a558ac2a3bb05449d4518185b647721e7d4a90d3e0f3c8c08b330d422cb4561895f12b652ac33694050e5e324c1718be0a95f1d6459654ad892e17521e7d4a90d3e52b459983cf0eb952b656194a90d422cb48d8866d29571dcc59854a993b61a9459686a90d6a2ccaa53d131072d529683b876481db06140c580eca9471dbc59a5149849e4522a1cc44b004a02ca2cdc449287211322cbc59700ca166aa50c48101ae1df2a4fc5530de95276021814b0f15526e8388208a93307540fa549784da0252a4ac0df09e24312a49c6d329231a3c27f548f8c6a082a90cc0f302a24862a46c23f2917055c3c554898d661b4a921d43d248602e2a43c30b0239521620e82d4a90710740e8548188360742a3fc03d01ca130c03e801f089551f63f687c4a88b0394a22547b84a24492a3cc099012e1a72a3bc269005951d626a846aa4ff075493f93a0a8e70bcc0165471898218dc2254a6194c202e2a37c0e5034151b6075851aa8d713c4a34c0df0a35519e24994658d621a728b8c15b22e10cfe176833f22be0e42987d30f087545d63a39174a1cf0bcc17a90e6a8c7444c855946182fa05e486d545f8d62124c9db8c28a2fb17848be545d891212d23ded2cb0f7a2374841545582b6515409d85390ba1516e17b90faa8b3188430e844ca8af036c862545582b64e9c8fd85d6a8a714c430085d0a4c3051493054518b1204eaa27c15d068e04e2a26d105289721a42cf54498892507c21384faa88f1ab431d4b258c562c92513c7270616289aa22c4c30165510e03d807903a5117e06084d508bd5106326846ca87f12bca1ec0812879417e35b905ea87b0314050543b824216caa1cc6b70c750a26144869ca82b135ca0a543783aa084aa1ac4f9247950ce41a8068a863040c0cc542f998e1a72a16c641043150ae28c844a854f16042d8429d853a1a4415352638216498a942c133250a11729e1c16927854c3e9878598870b05ac3958384a85311749de843ea84f1924114542582d616c2a11c16b0b5950860b5872b0b5d493e2ce924f10c9507e2128448a83b130c28d541b82d216b2a0cc0d1095a0282a0bc0830141505623a8458a827094c03e540da81a3902a08c52b0bad503e0b4940d81b6074aa05c16903a55026897860aa80f09141bf54058cda1ab43685403a55204eaa00c4d50a114ffe3e081d0a7fb03ec09d53fb86821bd29fcc24d212d4fce8b5881f27e54fde29585d2a7eb094c1c453f3896210ec00580a0a7e3011c93853ef85e242ea9f6c017003601f29f5c015003201f29f4c7ab0f5e1e6440d80a10bc601fc2da8182a4bb45ac92e52a1a54204729f3c4b101414f9603b85b10a5216ca9f1d2a927614f86074851aa7bf109c22553dd89da15f423453db808e108489c53d995f22d342ef8b5ea7af04ac18b86f4a7ab193479453d381ca130c9e58025084e02cc144928e811f0534929408d811a023c34e53d18afe4f129e7c15f0afe16b29e6c03103a21f043e187a70f16001408b53cb8c6a112a985c7530bcd0906120930aa52b00c494a53c9806205442409294a78f1084320845a8147020425680a2a6671acc99953c582be47ea9e1c03701c201f29e0c4eb0d394efe239842108b210ec9dec81f105d4eee24984faa77318143b351f1879e47c2656c429089d246e9dc8cad12354ee662a891a89eb13d434e53b7855a1a729dac0f30a9249ca92bc0a524ae26929d9c0f306160452215c64908554ec60af857f02754ebe3ef8216a75b03cc9d5c1510a8a4ea608b8c6f0b314e9e2c2810702754e960818b4aa74712742eb53a1845a07540fb539f89f243129cec5290b46156a9cdc51b27331ac4268539789f245129cacbf10c823002449c5691889220e4418892a7274e4c670841719f54e4e206841119b94e4604890daa70b1a549c2538f86ea4c929c6c04b009a48ea9c5ca8307ce0f745295389a6d6328c67d830d17e94e1e0638bd2a70b0a949b882a2a7072fac0a88c90a703190450a537f821a436a9b4d3651aca11ec6c14737a6d21cdc65e537d861a26929bdc155029a30129bcc7ab022d4dde01d803705494dd606693738106027a9b8c61d0c4648e29b7c0d701922f4a9b6c30d144127ce19a89f2a6d74dac5fc830717dd4dae184830b194d48761c0921d070d4da611c8233193d4d9e01a8033195d4d96241847f1ab14d869b08786a6c7033406a8ba0a4bb1e9c92e53618f4e04729afc031006a2ffa9aec31f26494d6e02280411775336e9ad8cf7045e336a9adc23d046632fa9accc010ad22f9a9abc0f318a14d564518815072d4d4e03c807707114d46255854315d94d3e23a8786a69b0d944fa534b8c3a187c9a4c2530ce54c9630e862326494d1e83c87f098a7314c625830b17d14d16277846aa68718ac6415341808e010c618533f8dde187c310858f0b1a13b4235533d8a92288268ecd1d0e421c8c6874d1d9a3a1c946c5533b8de2187c311822907e60d5299cc6870b894cde30e8623049a082a860c6a30872430299ac4f124794cce17186d4a66342b4680532f8c3e18842be846ca65b039436a531b8072) (ReplayFast.packedGroup 6 0x29bc1d685951a1a535a87fc77307b6545c43c86b129622d142ca870b0bde1ac4a5888b32b2a29bc4f490ff075e54fc88b55178d622d4ca58959a90f321e4804c7730d621beca8b959f0e7a148435890e511662a9c5008a490e1a1d7435a918307562a8480489baab3f2d4c54f959d87961d72a8bc6b12962563c5534a1184b2360243cd12f07ae1d9c2f493b90ee61ac445995172b3656743ae86b5230628441d581730a4255246c0887904b2448c90189aeab3b05cc29086fb162e29bc4fb95490e1a5472acdcb530d6a460cacd4a1194222744a5f8b12ab3728ac4f094bf1699545e35894b12b2a2d4c58b951713d1566630087668d0b1a1445752d987b64b62acbc3db0721557616d82612ab956561e6958aab270f6c1ca5591892e41b468394778a6e14e4a3b869ca42700f401b80712736484aa87c6b10a26543a88bc259222d563e17883c321f53e0e72c8f0703563e0aac6c51309261332ac5c2db04c243ba6c0c48d02e60f6c2f98d80ab13144c2499156ab0f1a9c57c558582e653d2ac1ca6f0762292271fc1ab1c7d56061e5945aa1f70fc487d437385de048c1b98324aa471484a915513807a00ec31e54efa9de544aabfc3f129b14d361b3934ca0cf148483351db84c2476ca72923d2afb0764150557b892e133aabcc181239955de0c083c3033d55d630b86c3091a228a837d06f0c7555ce37586ef28cd55c60278ced0b0e0432ab7c7a910912bde2f085dd15ed555617687012aa955b61788cf1113155ae21c86510a96164cab35569a8e61bd2696c7010e72147ca9046e3a61234b4a6746858d0a1b8c1c855558a3e5552ab2c6512ac9559e1ba8732aacb0d6c39955638bba4742a73c5dd29cd22661788898a8bb10e4a2e55618e3247caaafc47d289955760f382a0aab712244515559836e39a2aabc7dd042d555638c8c9aaaa70d741885551a0f221bc1d885dd2109553e026804f0c9d546e290951aaa9b05b4900554ba2da1422aa4c17329f5548630b9520aa8f1f7c3bf4949805200ac4a455458a0a12d2a3bc26d28ed42e685c8630aa871cfc17689210e32239aaa0c4a3094251cc01681fb064554fe42f8816aa7b1a94316553b87b2467296ed2dd23f954e62a588570f9526e635583ad0df607c421c89b9111618c2a9bc5310de954d636188a4a3fb176c8fe553385f600b2a98c259075a09f45ee89b8aa5f1a1c1ca552d875a26e2a95c44d0995374e11383569ba3374c2558dd0aa53529ca7a5527a456066aa92c8130b8a1a0c4585523aa3a53d2a90c7151161532617994c8aa3f03f4095551d8e7e21cc43c88b122461a141cc54f58bb653d294dc78b2535139622b84e5118d546e24685c4a993098ca6455198d1e1a6c1525517875e09642908173091a3602a8ad23d033d537ea6f8182aa27112431e551188924622a87c493099d54360148182a9e7498c0c150098c2a46626ebd009095a375a84ec6b1213947ae2ed94f29ddb1c348f54e439eca390c0d58eecaa17038c05955099ece3c840dd8ec69d9f1aac4514e2d9c5a071476755079c523b2c0e28f80aa0b040ca274427884e1292a81ce331da607147cd5501aa023c140d98e06aa0306bc0d58e569c97392c7ba8ec9038a389a725ce4b1df206cc70254ff816206828b9ce6d1d1e07146f743c1878245caa7ec1a31de553ee29085f3091a171aa7cc1b31c0553de03c8077070d12fe25f84c70d3953ce382843929e653d629094f4a2530b9c8944d7b89ba20ec6bd54f589161712a79d2e10c6153c60d080e3199d53be0fe802ca8b70fb4a2d4a79884e11224fcc9f9147e0d7453c54ed82ca04aaa75c15f027553a611382bc93f30d9c1b289f8a9cf14842e2442f885e14ea462c8c50d361752a72c2bd1ae20b12a71c223057d538624d90a6a9bf009429d54dd8d661b528b1c26322c535b617781fb1ad92cee3b9876f1675536e0ae813aa9b309ac69954d785da05cc29188e72339535616d86b30da20a7c328904d83ce18ba6b6c26904460792696d04d1ada34b42eb462f8d421bfc31754d3a99e4c642e985d50a725346251802ca99f14dc25085d0a99b125c05894cb8d7e1342a64c1fb03c9531e1789112a98b531437985d0a98b17542e88537064607ec98c54c3a0b60e62a60c6b304ca0a7a9aac73f26a952fe1d681f125a24d1c4dc54bd84c252ee359869ca61311a482650ab8d66127485552398d7e4c2491c82a2a1d7122c2ef90eaa5a30ba41d992d0a9731c1c40a881309ba1fd43178723061d4f360a693cca38b1d1c8e2530f88fa4c3aa5bd32f0de9493e0a8924ea7b711cc9ed5257845a495a9ebc16327ad4a960a792a489cb17cc27251b78e3246da8dfc73b237d33c63a38cf099fb013c67e548d890a52328bec70122f94fbe3a393eea96b08cca1653f3819a4fca3dec5fb0f794c5e98b8a9ea59717ec965528984a64a22904c7192411087e01c821e971717d45c550e38bea438a833c70520cd52ae17694aaa90f053ca435171809645c29d9c14f27654f1e23f93c68147032c051537d845a4df2a59c14d022d4a461299290a53f08cc94f52ad846e4ab2920c771248141562fa905483af186c0eb478f8c361e3a211c619084522f606b88bca91f0934a4754b187a21d729fec15927f90e161298384a84f091ca1349a5845a26929c2c68b27094a2e0b1928a918f)) (q (ReplayFast.packedGroup 6 0x343624b94c48b2b0e9468695230b293bb61b091f69a1b0e942ca8eed24820fc456e46858d5a53ba2cac685075616541d28a8305da3bb41eb86fb07a60f444e18a0706c24b4440987f5061e07c4a6846858eb616561d28adb15061c3477683d70df634342ca83ab1dda0e94a988a8305da1c341eb86fb2b322b2428f868510b2567c9044595874a2b6c541870d1dda0f5c37d85951a1b2b3c29085dd267116561d28adb2a621d0c541870d0df61c6c29e95990b562b2428f859513860984ada8ad50c3a1ab4ac590f71a191656176873f076e46a42ca8812ab6b0bb439f861511621e444098885235234444e15531874a2a0cada8eed07ae54c2adac3a52b67490456e55b1893a1742ad4c61f2a6d549600d95a8a6730bb439e81732a3a549499c55af8d661b4288dd11b072156b630e8b60ab570edc8d4911ba2361d52ac6c98d0eda2612909c6b1007a00dcac69212ab5301b409555a7849e42daad2c5210a3e2cf28e1c8c9118622c443791c2ab47079c14055a1a5520502aced05b0f0247841c85583a47a525426752258d5a4892a99c49d29794bae30092eaa6734ce41cc5523871654ca776d5231dda560aac8c73f04b23b3e2448eceaa470e948eb8a53150644bc56e83e72a46560a341c6870d06239c45c5583874a2b6c897876d15b954761f282ed02e65472a9fd3b9157954d66918356a68f07c48f6888b062547c6174825903e20e5c9a38312a28717ec8a151d7874a47c48eb9581150554ce7768a82aa630e94a91c6af0d6a52c456a8a070eba0f4c4e194b98d4a52e28ebd1f123ae0e9435786b515aa52c4503875d07a6270c35283e92971545e45888730b7d52e617483b325a207c4a5c55138e76185c36092e2a9ab41e444254d18d6a2b529bbc3d10eb547c68f883a515b5489633186d0a3e71d14358959093eb0edc4fa90cea3e31db48ebc3a511662b728dbc1730bba415c40b91230f06233c3aa867929cd41c63569070a2831acc15050f384460d4a2ecc6f31a9a12842ec509fa99e53442e84d1382fe128c2ec4c8f844653924fbc6b30545218630b95348b2b1bec28f85950e1634d445845e5a0f2475a1ecc0db01810e962f283d9079240342f283d904ca344c0c083c707e20e921ecc3d90ee627dc55343d98bca0f648c1900c87b31dcc43088b307b227de8c185e487b3323c9a686fb2a2e29bc4fb9225168a0f6487950098bc2326a430cd130bca460c4304d4d85f254ca686c6b904c20b6c36a93270545323e2f291f10bca344c6478181298d323e80491412b060d9438685e50df61c6c29e91b70b56353439f83b107b20bb45a2851f0b2a1054098833d0ffa22bc686909f191d46de4308d12a283403480486fb2b4235343b98a6f244a2d141b283d905da43ce28f86850ffa47ca804c5e523e222cc8064d1184c253524dcc69b0942128c9bb802c90c3566480645e5aa4617944308d1107960f443b886b5155227ac5808a3513722d82688c861201927d688d88aa90c32184879871b0a7a2184a9183cb078627d4ad085ab269a0e0437d85e90ee629bc5198b45244a0b9c28f859524123444686914093eb0fbc430c8b3236e344cacc8767269a17a44fa8a01153229241ef813124120b9c385833d100621824fac5e92a460eac37d89f5136e277438683d905da482428f868510b127d638d853d0b56548c1ea934d0702179437d86b52012147c2ca8d0d2a62550c4fa89b914d5402653283d9201146dea9183d12b3a548c1e888b32b4235348db8766a9df544ca7751b78bd21dcc5378b451242147ca9f91b6ab43566468955238eb640348729522ab3b1dcc4f4553194b62bc428f9542aa47548c3ad900caa471d6c3b98d130df61c6c29e8dd5154e27a4acc85ab168a147c2ca8d352a8622cc5375227a0f24b42689c771244e344c8068eed8d5e5672689cd130eb6344c1e592269a2754c43b99523244e179437d871b0a7a246c5a98a3307de1cf42908367070229bc6898eed10e6227cacfc5e90ecd54c6ac79226aa47179458090e5244d546621c8a2ca97f17ec59e5227a44e51de357912ca44f40342f286fb11661dcc5378aff16a62a9c38683d905da05cca91509fa11603a49994dd59baa489a342c73f20b61a12834cd0728ee175a585c5fb16151aee3a2909e8bcb179483495188bcb546435d85e52b3e1dc45548a350d6a1d745b083d313d652fc35281f1080e54c283bd07720f942f686e90bcab3f21e4a8c559b8a324292a8cc5e520192c3ea8c85fd0bea2c3aa8ccb550be62c62a8bc3b1075a28ca87fd0ff14660ee44f450ff87760ef44d7500da4821dcc5b64ffda9920764a8c4fdd832e133a7b8c617091a54d2724d45f123937561d883af13d135363b98aa698731d0c84f487d8c061d9a43cc6bb296117962f288790ee61d0c8568981130a2a9c0c090511a0e42722f2cc3910f21c6c29e95990b5616d43b98743094e0f6c6a6859511660e049a68ffd1a1e403484e85e505560ae443e8fdd1c921e6420e8413287a3dc47fa81951ba935365a286b52306402261cc8790e7e1c6c29e95990b561dcc35886fb29622d141ed851f0b2a1c2c4598a6f06ca0bb4098833d0ffa22bc6a68d0d242e30e2804ca25168252fc4ee4879a0120f6c43c87732a2e43fc3b986b1116644b49a6871b07020f6c39f853d0b561bec5198b45244a) (q (ReplayFast.packedGroup 6 0x159e2ef848b040a1e0caff8aa502e6567c2e144b9879a2cc425385e12c024074a0f9023097202748c044b98bc234ec3538701040a215c41e95ff154a47f425c8b510d0e121c2448b1520c62d0c28f917d0ace15342b495f7021e3c0c536945506e647ec0ce51898c3e18743394ffd92fa25ec219918916ba10e457e86bf016213447fe90dcac0310cc21c918916b94466b008b6a9ce3232c26e91ec840b08145b48ad92306584a102cad92bfe2a9440b83b1040a446453687f98e9222cc6f1420595b2584c44687f9146208141e68d1116b91fe656c96132bfe2a9416d867b04aa0ec43a486b30ff2233438187551bc61b544598a6d2462079c15080b1264e2bf443e8e70ac2f1a8c37f96158bbe1d52b09c81713ce57fc552892114da22cc5b58de307ba1abc96894b1146158461268208ac1f0bf413783a8abff439456c8de307961d6caff4e718bbe2d426f9ce71035637cab06c4952781582e7278f7903563bf290ec2452439582619483250496463ab03ce4703563bc2b02c4450ab9170643788d10b86170433f86dd0ec9191e3618646ac07417c5ae56018ede2b62affcde315b157f6045802caa6f1d14a9b55fb83ce481aafcc3e90bfa1d92afbc2ed0e721b9c473912316d60e44afac3e52be722cc53655bf87b62b62a77c03b00720c9a80dc4a3092e53ba750cea10a92406a3e8c4932b7d001e11a82cd0fd61f443c5800703e557c621b86590c5957be29181730b8d46063599180a8db1b3ca3686d0abdb0e9459a55eb8502033c13e55e982a60744881836aabcf17cc5e7cbcf0bba4342898d1312a9157963898764abc7148421c85db0a991b7e39d86c50912228c40a88d90dbe0e4296ec43925ba481aa79c7d31015239e39d82ed11ce4352a70c71320ed533643e8b50a3471cfc17681310e32468a272c71509c952962f7909aa89b178482588670ea94f26364869ca7831ac487a48ad8bda5294456516f8cda1b5a893c49d0c06174281dc443299940361b2833ca0031ab43369405191a1b3c893872e9fd31acc8b74fcf8b4618227dcd47929e504ee010813a948f1ab424984472bb529160f183008d970b9c38488ae8b0f194482544678a52168c2c643d3948a119c52342ad881210747f48415202e106c800824f289a354c6a895e31d4a05342c3807702ba05ac1e98f09206e1dc402180f118a240c47e786cb1f7214f493087af0356068c4368e5b1e82168486282ad2782120481a4fb99aa635440d581a31cb63d0486282ad29c24eda365c6b10d5a1b243658451089640ec81a853d00564f2410482391f713f3e204841d05b63fa22c3c4090836400420a9017083a3fa412795e31d4a05340188d531aa2161c181831b07a23ee4806838724ca3c2402180f1022a1e943d587d90fa651340d58e5b009203741588fcf03aa08b49d08215220a195403e903b0d921da2a26cd531aa2035406390351cb64fa615686cb285d49969548138a01b102420a90170836400420e8fe90b0e0f441ba876b1bc740345b4876f16d5161e12795e306fe0e242c38de30522063c9008597a8ee0f522c3c71b1d4a093c6a98d5124ca40e42c38f090b2e40dc93181ab1cb62494158903106b2152425882f727d24982492c03d009203748a4459781e2314481881ab007a396c02489248b0f033438d814d0062354c6a88343069227ec7e78561289a40dc2a2859710ca45ac3d394b300124f9c81891d50b0d51362bd86f4a4cb02740e6819a8b0f158401e9037008a012c38d8d531aa21bd439685870a6651ec8199265206a11d47dc822d2899578e6a98d5102c6063418e92231e820dfc0d18f0906864ff46b0949f0a52168c2ab43d38812106c800815d1e1201dc20e8fe9049e354c6a88415202e1dac0d581a31cb63d0415690c52072578c1e883d30d6a28d44f58b61041e07c47dc55e396da40345b582db28ce0df41ea8b010302177c5aa55e1a09610e496e519987724662aefc4972425577624995db8a261322aecc1290651575e0c09060a9a30f0c094918ca5d3148c2f5907c9ee33dc4461427f8d4a124c289950f25d2027413f52c9a0be111c9645225a9a2575c56e506f8d5a4894331906eabaf51dc80655d581e24a52102c26105b60f3410255d38916228aae8c3b50762283293fc22d24fd3dc639e8f70a1eb1d1c87a51cf8e0a473a87bc74521ed42763a2909cab9f1d14ad452078e0a481a825c705209547b635291eca523012494855bd87960604ade88baa5070d6c94153e9819a4fa222fc23308bd24c635291ed03e224c2ae6c6b10da1572e33190b4ab93053494a55c782d60e1aae2c5e12aa9570e1158214ab830b6c8ed46758a4217748e187550cea19e4458887320b156fe28984faa5fb14c497e55ab8d5256aa43ccad30bba176c573887915751e163c28390ab7b1a3c3ae548985b65222addc3ad061d56e6212844aa3d3416c87091e8a63b1acc98e52e98da6132432892e8a3d347a42e355b783b2523aaadc6a72ab556d6225855ca1a7434c3b25077851e17c483b449fa456542c24f84feaa7310cc2ae553184c20b6c15e5523a246237440b87830a4617b43b2867f0b8d53463b68771298b51dc56d5339ab222052147c6c50be21d92141c283051e1a72904c0fd29d947de30a84392a71475e0558499099d16560ac813c874b0e948eb859514a5) (ReplayFast.packedGroup 6 0x1874310942b17c122466f188910d162f543b48b7697ab1a2449b4b778ca21a2c36780eb17c12246328861d0d16187c5b989a1133a2dd43298b770d9e1b445ea872f01d62242aa0c6f106aa0abc91d5343a68631b2a97c191030a338aa91c2db05415486345875caa232dcc0f889f0a99b00cc11b88968acf1a4c3458566a723188c31093909a5b34b4409545585d20ed418753f997e6151c67253bd8d1606543ae539383e2271a58ac61f16294e4698c8d06a6574cac64e5339831a04840cb8ce2a4831bc415982b106a548769c98c7b18ee102c639428b8c3a188c14591cf849208228d9c35105811e1612c82e9082e10043c28c88a2fb0ba4383825903e232245ee830ea24f32e43158d5ea2330024a594d1d8e6634740e5511182064e42884cbbf036631ca86ad5ed0395378e6f18adca19349040e54a3f947e28e43298a3ca17b1a4436850959bc656ccaff5085874a2b0a811c3a503953ff63b78b329d471c3c83b4d878a520baa6c0c5a30e5935b618e837e983b19c403e4c138a622d0a5f2c49d0a052dae0278049092644225b4c68f09d21b3a5b1c6670c952d4601d93f88233046400681f691e71c4c1f088f29687012c0278590966314c43a286f52b522c56310846a89671dcc0e5448f891e171a254c4b30952228a57ec335042d2b6607d91b2954b124c261842509f929b680e8ea30a8e40a2407c8d520b6235c3fa88d90fce1374352825905d20ecc968870703e247b486a827d061e57ac18983dd0c6211fc11e880e948f148ca904a31aa5e1b6a4f3c7112a4526e61f2911092fb3b1c20c8ec892f74ef422e46e3834a396a370c52b224d1a162f685232a4647a41cc88d50d021d92323c2e90e06446a2eac7110bf61d9225cc7150c8d09fe3a28693094655a20e5c27f16a257fc5528b6303962da48c186b513ce2d7435284b90baa2bf434282e90e0e4b440f88815102613743fa91cf0c620c4c5988433021e16f2342c1cb0dc22da22eac1cb215a2da225cc3ab0eb5081638787648397446425c816d2bfe2a945b185d513ce22ac40989d704fe2d4410287bb116629b4acc8b430262533458a85f903962b64aff8aa505da1c6420d833c8c7b172c3b345d58c7a1754518463d897205b45b1827f16a257fc55282e9076a44641c988b32b322b644098a6d1686275c37145d592f625f413f8b51097205ec0bf90db0e8a52f41e6868f094226e4aa09473299207ec6b6921c897309fc5a895ff154a18f424b8afd0d0a28c42ea83cd15b2291c1d8959909724afc094917903391a1634289e715b22d8caff8aa525a2204c4eb82e904fe2d445239599168622cc53686e382621c641ae833c8d0b09fc5a8863d223256645a18ad92be657fc55283b50e060ba413f8b51093a125c34d868f16c604c438c835d067a1ff43f9923103ce0b6c15093270da918f65b1827f16a257fc552897d12f6175c29585390a622cc45a1863d13ce1a14536814102621b8c51883b52aaa178457e86bf1b0d1b8e13f8b510a562cc429b85392b2a0f34a888afd1ffa32b42f08f0c8c7b09fc5a885d70a562cc438085310a3a2d8c13985d50c7a28c43718a6c96c757fcadf8aa48dc72d0caff8aa505d209fc5a8873f25a2204ca908b630dc621f488c46e384fe1b8c5a8485f9a0e1d142eb84a109461fe66a686f48c7b2d0caff8aa50baa28c417489e7076e09641f2911f02621c6440989d7067a0d7456c45d59b02279c35495ff154a0edc12c827f16a2081442f897d16d62d0c811851d0a562cc431e87f920361754a2a85e90d0a29b409895ab0e32304c2b88c250a8a064c5f247f993ce57fc55283b704b21aa45b590230a3a2d0c6c08b5d0c2a1fe4609d5ff154a0edc12c8c128c7b279caff8aa5076e09643548b6b204614745a18d810c7a2d7430a868514da304e38c95f696d709fc5a895ff154a25f44bd853120c634e483685d7162a17a43008afd0942128c5b5947307d2573c36f861716c518f66c095ff154a279c1db827f16a2408c2958b310c7a2bf42f095ab0ff329b4342c7f915b118f6aff8aa5076e408c13f8b5112fa406c31e85370a5614745a1897b0d6e02ac88c91d7033e066c268832102464ff42cd8ad928f657cc09895431826107460e463d84fe2d4429b85390a3a2d0caff8aa5076e096439f897d12f600b40fe86850d6e446431e887d2bea45144598a6d05da447c098871910260cfca9082110c9e2d8a342c97d04fe2d4429c85370a561a1280dc5370a7214ac347901aa04709fc5a88d072bfe2a9412c897d12f641b42e985d715fa127425084a3162a183ca3992d5212a29b45b1911f0c2e1b0c99c4d8184fe2d44683874512fa25ec381870114622cc495f852b02524fdc2eb855d0942128ca3990bb24f243248bc819a84ff09fca3b8b688dc34ddc51845c38be6170a2b3c0ab09a109feaff8aa515b20f6c0b98a470ace2bf43a183b1040a1e0c4be897b0d62567cab18b31210a1d2c3a7902313ce09648bf8815102609fc3fa8b15091a360428e86e10dca22cc291935514da2d0c3618b630c3e45f451891d505e60bd485e910ca2fb48c40f381f12c0542160b983b1210e4212811d5ff154a2b641ed8173148e159c57e95951462480c40987f50e0602c435883b1116629b4aae9230948f1d246f1427f8fce137435895ff154a0964523827f16b9))))) (q (q (q (ReplayFast.packedGroup 6 0x12410482db057d264e49b86f1064a1a544cd83a7147a264c65b9180947b1bc434a899b074e0e2430f89370646422451e8aaf2306242c5144a3d93361a2c1d7875d126e1bc4a7792c321b60e2430f832321120c9434a868b13e202a467182a305662b6467f8cc9066a30b24cdc9370de253bc19280fd21b60e2430f8323211202441c4869528c20fd416249998d2a187c4cd89992a422dd45728a3d076258cc1dd8aa3176e518444c4a3d8c3e2b9449b83890de233ec1ae8a3d2c6b0c8c192908915b258bab19c61f1332266c1d78acd154558c61ae81f1194558be613833519894e569ca8c0cac5b58846b35619ac32321ab15c24f0d261bbc34584cf0ab2038c85b562588f211dc6c556219b061904668561998e2190464e561788fe12146ad55bf995e4e846654d6d82c635b2a91d3391ac1544630f8623261953562358d56a8ff355c3158cb092732e6c5d18547170524de49c83890d161b4412794632962535449b947ea9ab24e43968de2a8ff24e434586d10d9e03ac8a487691bc5518e6198380a7f34d0c64e49ef8d2a1bc434583a7031627ba4b8c70512e130de9fc8cea959b1a54378962092734d2c30f83890c46094c11486510d2a18743458989131a2d845388add289a30741be8c37266e28d449c89eb05b62b3414f544d8d2a1a2c16f95bf057d4cb60ae93ed289d24de49b92238d122682909c38914e1473e8f694d525a12f568c189ea91ef23d447b8c1c96771a2c368934b263d268e1289188932b1a2c8964389a8ee0e22485c61d0c46473a448cb9b095e356243ccc7304ea31ea1c4cadd1bc60e244d0890b10f21a2c44895cf01c64cb2448c38910f20dd4520938f121622443458995134651346a14995871221e41ba8a411342242c448931b032e1a543788d43074e0eb45574389921621e44488b3b0712265434586d1006e038c5ea8be087134d2c3458389049e1b421c4c1630d2a1bc491183891a860ec465b891f03160e9a65bc0370d2a1bc498d83a7132602a408f90da9677378c59d890b10f21bbc30e862106ee0dd41bc947f2bea484c65b844d0e56156259dc90b10f21a2c4ca8cb716760dd4a26c6d124270a440c7920107a92cee4ca88911aca3034377855d1b26152459d4cb7921600dc44886f10c3a1a2c3118d4307760ec41de8bb706520a343684bb78d261bc43458a031212518c4da4995932a516c4ca890b031e48024cac87904a6242c01b835b0c3a4d2c1ba8379176e0b1c0718be1132a0b6c48488f7123e264c8be4bb790f2242c01b86950d161b540728bfd17c12e065cb8d27095a34c24c9c3b1077a26f2485c90b1bc525c6350944c9217242c43c88910c3a1a2c9c7837706ea0de44b8899304e60f54a8883bd1a86329cae7899503e224224c9c87912164e3c1ba89710d2a1a2ca91887906ea224434588f707aa27c4ae788b71a8525c634a868b12e20b7c15083d513e222dc67086d5083a03a463d497184e60f54a8883bd194e2e5c13b82df19c1250e65b8b6c92171bc41f692011702250ca30890b11e9250e37883ed1702480443c86930d2a18748e5818128c2484c9928907133a264c4b8894303e22edaae7c379256156fe06f86d4a42b03a436a4a47971231cc13b8c6c93df0a9447b88f528c125863b989ee90f358644b0931f2b9e58644b095bf271a1bc449a8a47064e0f340948197138e2b1c9c888792c052b4e6078bb10356311a523ca0d126a187457095cf2c322584adf938d148e2b341ea89c728c207c46368c190346312a566c6ef0d2a1bc434586230c420a840cb80a9031e4852523ca0d15ce1ce430e8ae10dfe24d430f8ae52b9e58644b095bf07564e3434a868b0c461884b1282a101620f1c0548abb150e4e4401682e915a604dcb0b8acd148e2322b12c9352b9e58644b095bf271a0f54a309200ab7f1bc430e8323243a2b84adf8ae692c35864ae7938d0d2a1bc430e868b2a822584191962515c22b9c49a8a0d271203ec86d9629194e07c44e380a9054958a650689350d261bc434595d1077e2a1ca3189c6ac4f31b463b830718f55896af98c77081e31eaaf9c4152be5258616d95cf271a1bc44b083d529de0c9c0c6811f032e4904671496187564e3444886930dde1a5430e83ed2402472c0c69461242600f44ce89071326250c2ae87030d4251344b055118c3a2b9c4f88a41155e0ebca888ca6ac335864aa0962382b644aab10d461074d587e03c9188ac334e34378868b0daa03a4b0c83572c3b056c0e956198d161b4430e861f2c32091c0b487310ce5586e6538ce104ee2e5ab0cc61d0d16187c36a86d101d2091c9588672ac271a4c37785d1161e363ab01ccef197209dc5d2560199ba328c13b8b92abff08dc11d8ca0abef10cc2ad4cab995633fc1858bfaabeb1a2c36a55cf8c3a188cae7824905b608222e1c48d0b8557ce20d8cfaabdb2ed45e0840d178d573eae7942b049a4622ae7d5cf0e5e00ec9c6861d0d16188c338961126661b5403e8c372a81573e39892c70e5e1b3498f8adc85ab08ec06982d491231944448872f1bc556fe34a868b053e4874506879f138d56ce261844aa2ab1874311803b0492455410455a98c3e18842c0846cab3f327c3158ccaaad31a4c34584c92722246aab1d461075155762aa9458a8571a2c36848918ca21a2c44886d08f3f0efc3cf4b77807a) (ReplayFast.packedGroup 6 0x26f6022804319960d246174699821e349c3e0809d0d161d749468c8302ce039c34c932522164e14657827b061a239495846998de21a6419443f78c461874125820906da359436693331ab22d445e4436da6ca11e407589bc859703446ac40018462011430e8623059600e453a8aad147e2dd45ea8c8301ce05841fb836d100a202c3ec8213000207548828caf04920a345cd80c5179a012403e4bd5955a2dd451f8a750462011430e862308360dbc402880b0fb2084c00081d5220a32bc066828d17352dd60a181532256320a5b9c045195e4d9c0ea910e955b0b2c196833515b230ba53ac2cb06b6084430e861f147e2dd4617923b066a2ab46b2872f14ea195453b4aad86b60b2c5ba8c2f066a28fc03280610d26268c39886cd02ca35645b984750606355c5568b15265e35125bac039009605645ae8d65134651ec5ea873085970d6c5db8b75066a30bc1658b5d1aca268c39886cd17ab56a46ac8bc988ea355a165c35b176e2dd41978d470596320c5ea8bc917fe32bc185814f26be08c402291051016306e51f837097ab031c5ab4bc98596106c6414b5dac2e11e41b1d5a91aad0b2e1ad8bb716ea0cd46178bff195e0c2c0ea814f26be08c4108804516ba005c00d80ef02b628fc08a87a50f561eb43ec87d3101a0854adf837105960d8c882947b0caa35925dbc6f105160c949b84b7597fe053c9af82310422011465781d50616084c3ed87d90f9e2014adf836b06da0b2c5ba877d0cb235925b9c23126e232bc0ea82130fb220149b38045176e320c1fb8bc917fe053c1b5836d05961c6c5b9877c97934dc45db8c8302c244aa5dbcd5901aa054c65781d526ce08c402282130fb220143be936916ea106c1b743f786064dc4657830b07ed0d8e07382cb06c62ab251fca3f16eb1c6c4d14b7393464da24f7c18501f627ba556cd59046201141b6880510161f64109800103aa44146578475007609244ded0971aad0d8e0738231008a0cd41b18b5d185e005c00d80ef01f62ffc9af81150f564414857936885972ab465781d50832339420d82cb19061f644de9623185d0b2e20d8c8305962f340628b9b081e2b925aec32d066a462c61743f7860e2ffc0c98d268597106c64187cd059620145568caf00ba08c41598d47065e0fdc1b68d270616064c5ff42cb955a0b2a5abc2b317992ab65568ce501a6033c2058c8317362b960ca8d26955b0a2c2078d2685970d9c65789a504e60b2c6728aad1ab203445cd8ae101962f32570c6930d162b1e264922a955b1b3451fc7231ac928f64d182d319c928a69ae932517fe0c0c0a6811493f333f46ab49ef8096338a4dec231066a084a4dacd630ed626863b1835e93271a548d9890892c3031c0698bbe926f00e4a97493596ba1dc456a49318072548a48fc2472311241e0d58bb091d723ac3b4c1a3034a2eb21afc35f07ae1da490986950de2241c49a83e52ac62a1a483c35f07be484a3b4c69500920134162469985b6242a2a0c3df07ca2a1a1c4c68b0daa03a4958435fa4262b741c4854111ee0d7c145891f126e1bc434586990ed21cbca2682db07aa0c9c091922325611da648f8de28d33150448f909516da1a243458769071223dca2689370e5e1b3439886930de2187430f8621256231a42d3844d2ad211b4a30869909fa183cb0948f78c3e188c12182288a830e244d089ef07ea0d7c2a083c3146923ae60a81b71769150648f835f126e18743118303137a15045b98ae7155e0f1c106963113e11506a15830306be24dc1c48651266e27bc4da83c70a822b744fc8961263e0654b0045418d2a0e2448482bf06064cdc32887030e720b9c1d589370c26187430f873113260f1c47b8ae515c2271c48387170d4247b44989347193e23ac43f83350f22232460c875502be04fc2a085a3158d23de49b873106064cdc1ae931f032a036c0b4960111ed283601c86230c42024407e802c93df1a5415e89091aa926f61c589b586061a5448f835f126e0e2434583d5136a0a840cb83f5195526d634a861f211228a24d0c6512855267612c911a933341e4475491f86be0f445ea861d230624dc311820d123e328c51a89072c6256b248fcadd06ba28d2484c61f0c4623d6123822886bf266447a835f1a41241e506939315c10d7e49b8cfb12120d7c4838bc91599241e1c48937123e33ec48489071599247e3788cfb0c3e58d21afc93707121bc448f8c2706be2b64192435f86be28d24c9c38907e9247e1af893719f60e24378861d0c3e188c19a8cc50452422412383231a861cbc51f435f926e33ec48483890c3e188c1ae835f123e331411482bb055e422403d8bc719c2329c9c48993184e06dc62c931b172e09dc04092e4932703ec09c491f926e33ec1b08303071218743118335184e247c09c807b02b2082c9b5491f860624dc67d861f0c4203ec081936b18b24cdc6a186411a5611ac23695a920c21ccc5ab817315592426025804d2c5d23d649b861d0d16264c47a801d12124e243ae89a1077e0ed44f7891e91eb264c4ce918311ea24d450689c707662b3454348f591ea241c4da83af159a280a47ac3b9075a23d456689bc933b28f45ba899d14820eb45668aae96eb0eec1de83b1120e2eda51ed62915cd264e4c98adc9337306c62286411861264e1c4861f126e1bc419190890d2a1874311899300de)) (q (ReplayFast.packedGroup 6 0x93c36681f11aca08e40f589bd00621874885871b0312320c0a6836d0cc107ae109916b18b61fac5cd837903d633921bcc0cf07824dca0f5c1eb16e90db64b9836c83d7316c3f58b9b01e626f416882130f4e45ac018861d029a03349ba8a29022a0f04657830319ca07c40f5824f0d9a3594a3188b306be24d44b9871b06f20db433047eb98b627e43f54a7599ca1b346b249bd808a26f4a888cca93f327e46728a7515ca03cc10987a7022a0c0c1869325195d29d60b382d101ca00dc10987cf028a30bc85291711996092c65781951a4e09d49be49f985a200dc07982130f4e093c4fc8115028a45c461749f98c4618741468caf061a2b923f5cc8318b61fac0d28bcc8fd7320c62d82d1266a06a46b144f9895e029a168c2d12be90f0630e862304e609dc9198cae85a3084c3e782d1199611548b583c1179a1fac5cd808113f2320c04f8273121613e465749f9878226d65e681b11a8e2d5c0d28c2f2a0a316a3f5c3c1179a1fac0c78c5b032a069464147eb8c4618741468caf0782093c1688ccb04261f3c3d3810f0d2a1bc46938329061a4df413987eb0116316c0798115028a30bc45482c48fd71a4c34584c92a151ece186811487ef1a4c3458291158d0f061688ccb04261f3c22a869907ee0f04641814d0f651ed64488d5e8f6732bc11682b31a8e2dcc89783eb06bd1a66024824f042645ac30e862300764c94104828d060609cc5cd925d26e6051462d9111185d0f0610987cf05a2332c65783c1173613e627c8d2704f64df227ccb9b04261f3c1688ccb08aa45ac0c48c5b1abe2244a0b43c1832a2b841e08d2688ab356430e862301ae032c06880d519ca2f345cd8c83032a0a345708d27195e0f06139937c85a30fdc6ac82d101ae032c67282b117990b461689511069230bc0a283451a8e26f4018878b0fd62ab44da8ce485a354441a28d47069230bc1e087b50fde0b4467282b114e90b461229511068a351c30e8623046a32bc8638209063609cc69383f905a10f06a8883451a8e0d24617832d0d2a2ab467282c1038e06b40dc82351ac6320c62d8caf01b64e7c01d8d57215249bc6ad4213821e00c437786950f66084ca888349068a2ab419689bd185e13e46a38ce50582051407881c7035a06e40998d631906316c2b080db292a4e7c6ac8d570aba035c93787871ab608f4a108d648427332c22a8c2f028a1a64018804509f21e1c06183c1021e084c5cd8bd513f235625eac6f10c3a188c06b80d519ca320c127828d032a059c84849f984262e6c01b8ccb08aa30bc0a28699006201143d984f90f0e043c37786f10dd2187c4fc8d5b267e33f46ab926f066e351c5ab8ce501a603246418bcd009202240c3937e93f3332c22a8c2f028a1a6401880450f6613e43c3810f0dde05ac4fc8561179315742d649f982d603c40a28133066e351c5ab8cb719c913e6617861f0c420fdc27c87e91aca11e46ab846b09da13bc6b181c517991fa6129872b231113e637886e90c3e1fa46ad42139996115461781450d32011401886f10dd2187c27c821302d6059c6ad8c83019a1e1c1fb87e988ee4cfc4fc44f981861e1c1fb80df01d233821fbc61d0c3e13e46ac42139996115461781450d320114018821319ca033c3f48bc91ac606ec0d78c5b19060624693827908260b32109c455185e084c5ea8bcc8427084c165c2b31a8d084e6658455185e051434c80450fb600c419b821303aa06e40e38caf18b6358c01d83f7292a0b2c3c344558f4211546a38cab19ca33ec127932c99f7187c31080dd01d6038c5e68d59173648fc26a84d929a932ae0ae8ccb008a00c434a861f0c420b1c11782bf19f632ac05e80db01be11ac6418d591aae05349a74cab82ba11546a38cfb199608bc022803119fe320c0a68cab0f0d33fe0ae81d299f7030c65bc0d303a6320a655cb5d1aca094c99644f989024da427c8d5a936b035c20382d288ab115434a83d7057911561eb8455225e0d7a22ac7631ac6093c0ae83c11996011444e803106fe0e1c4da8d5908aa32ac6ad815109021a643c34cab8e364cbc3958d571aca4da432082330cbd26d60ae824f070e1b34075872d27da15fc09e44558de2187431180d501a2320c5cd828d21190f066658455068e351c4da832d0fb61bbc37886e90c3a187c1e0806302a2356ca5b8d57285a359427cc72b26910f061a38d47065a1f6c018861d0c461a646558d6516ba28fc10981d5195e00ec992824b04120c6c1e08d2709f22f3406480c519f513e6025861f0c42444462d838d154619046ab84f90b1211c2655ccb702ba012c19687db1956094c01d807c99f72e6c1468ce48d331874311805f045a08bc1198caf19ca3594145828d0d322e6a65bc15d009632dc116822f195e45546724cb781860cb402287db0c3a187c3c38b5d1aca4d249c78caba86e32ba22ac32d199601143ed87b300621bc4374861f185e0d640a280f1026615845ab8ce5045e32ac6b18cb71792030c67e87871aae11549104bc99792074c670cbcd0356320a65bc14501e204cc2b086f10dd2187c0b58cfd1ab649bc6ab4bc983a6320c06981a30f0e316ca4a8d59273e2f22655c5610c3e18842b6846d1aad2d5e5ea8b56985b422c6414bd583562dd69178c82955b093c30f862304520abc1a482b11a8e30bc53ac1c3179928fe02282330f0d) (q (ReplayFast.packedGroup 6 0x436a22ac6930d16576a1b1c0fb27610b2e6b18d5f0596316c2db86930dde174430e868b0c460d8c8c194b10df50d8e349868b06c613446b18d5f0596316c2db86ef0ba200045ff861d0c46246c09484550df708346578b4d145607c44f0445580022ffc09482cb18b60d8c6b19385032606a464143639ac6357c1658c5b0b6e1a4c37785d100022ffc34581971a4e1d743a98b52859700045ff8213179a358c0c281b31905084e0248a0c83e7187c310846c83d709ec13c8caf1216339207bc599074a167a000c00103d6340c087823b046e33945db8cae800303dc6ac81eb1a06053c0008c2f01e2084c5cd82cb022a1eac0f987d301ae11546728ccb2a8223da165c1eb1a061874311830306160c246578d27052e0832109c001185e03c402180f71ab207ac681814f021e00c430e862301a207cc08a8303061632bc5db9337041a33949b482730832413a0f9c0f1008635640f58d03029e00c430f86210f4a1eac3d8910526d211d46ab846d0ac204cc19683351212332a000c0f71ab207ac681814f0062012c10982cb0f5600040f98bcd00821e1c8b58363195e0c2c9d9811518b603bc37d87638c46188401b95fc86c703dc6ac80010062084c0f58d03029e07cc5e680410f0e45ac16587ab0096188c310803b06c60c0c08a80ef01e600b462d808b0df72e6c3da943c86c707ac0878bb719ca0104681814f00621874311820d04e64a020f9c0f71ab2000416587ab0426012c0f58d03029e00c430e862306c633940f98caf0076444462d80f3022a0c0c18490c7266e08346938ccb1aca09cc14b8a3f173645ac1b641f385961eac1b18ce501ee35640008213009607ac681814f00620c2c9d9811518b6001400691110f0e00dc3e78b9b04ee07ca1b1c04b03d6340c0a7810f176e32bc18593b3022a316c077911100e6490409c400183d6340c06b80cb19ca2f340008362859703dc6ac87d30596035c065845519ca2f341b1c2b119950b2e01880f71ab2084c0f58d03029e44140238d57000a187c310846d2b5215846ad91dd0a8a357a109c48108ea0d8c6ad40f783d6340c0a7810f00621bc410980f718b603cc1658303064e04545db87ab0f5a33943f6880d0df62f3402080c9220a10641b8871b036e30bc51e8b5d1ac91bee0f5810f0de20b2c1938bb719ca340c20c80df01ee316c07981eb1a060b2c181810f0de20c9c109861f254a0cb48448ccb066a30bc37d961d19051bee07b8c5b01e607ac68182cb0606043c3788327029e04543d387c1176e31d467242cb81ee316c07981eb1a06084c0a782cb022a1eac3f686fb19061d8c672841701a60b4a3b1c6fb190607ac681841b03d603dc62d80f31a06053c16581150f5a20341098c1a8df707ac68180e90df6000466588f72c3a550237dc6fb195e03dc62d80f303d6340c0a782cb022a1eac3cc8ce50ec62e6c3f5c27706d91d8e67286fb195e03dc62d80f303d6340c0a782cb022a1eb440687ab0fa6084c3f5876304ea2b923b1c1eb1a06053c30e861f136226cc4d281950ec6332c6938d6521460cb448447eb8df61a543458195053d1d8e0f58d03029e194c92c46fb81ee316c07981eb1a06053c16581150f5a20343d587990426043c30e8623176e4cdc1068ce51aca09cc1b68b9b052e349c20586618e460dc21b6c083019e027a165c0f718b607ac6818213029e043c01886ef0de21ba430e861f0c4618841858309195e349c01d8bb7266e007410690c7052e33946b2827319962e6c067804526e61e5c3c593f116ba355c9a28cf481ef07ac68180f719060b2c18481891a4d0b2e0f5810f0d261bbc378868b0c4618841658b9b0cc232bc193836d1a4e4e1413d88e511c64c646af855d09a226b44d585db134d198607b8c83059607ac08786950c3a1a2c3118bb70cc208340c482a28cc307ac378810f064a0db607b836c859703dc0c38c8281ef03dc06680c717362f3401b8049292a44446b181af185d03de0f58d03083603da109c23f047629d207bc1eb1a06053c0e881eb1a06053c0878b7b0c26187430f87c30f8a44043f680f5195e2edc672823b01ee0c0c1b8871b0e4642cc6b240f783d6340c0878bb719ca08ec30e8623041a09cc16640f58f8644043e087cf0f4e053c01882370616521c08a837106d6001400680f701ea1c3437d878b03e607dc3c886a5110a57c20f5c2cb19ca084c64181eb021e107433046998d464b7a330c6ef0d16188c3108d5f0aba44b44968ac312522b6c98c85dd159d0f0626a845886f3034ca4142d1847a4fc2109c2cb19ca07ac168821322d6043c34986ef0d1606240c38d27173613446af855d0eba09e4067809f01022f34a4a85d112350b2e0f582130f4e187431182cb173600dc045828d031e32bc693830d030e320c0a6811501de03c486d804b185d0b2e0f5821322d60de41658bcd0102027c139890b195e09ec693836d136a0b2e1bc82cb05a21b346b281eb04261e9c0248699012232bc11c922f1906053408a80ef01e2436c617807316ba04e4158832d16e6332a1bcc0cd16e90b2e0f58303264a32bc1868d27059603341b6c18919050b2e16881eb042645ac1b6809f01022f34a4a8d630ece0d7c3b182ca86db0c0c9928caf05a21b346b28239137a00c40f8836d028605ac6ad96170e4219821b6c303264a32bc1868d2705a2) (ReplayFast.packedGroup 6 0x3272285c129024204943ee8b89018a00bc05a861d0c46012c99c8ce3270a414c10689fd065a31b464e86cd132631cc6388235286d02e605a8001007a1bbc30e868b0c3e188c31080b90a16321c0278d5d2622112c25389b1135613b428a8b891932195ca1e81c503921e5c60a8c7f220256a40818c910ab24654a27812526722b649c2820d18ee01f463d875d065a43fcb13815704560daa4d8c61d0c42112c988861f1aba013c05a86930dde13fc99789bd0ab24c6c4d88c46937b1a4c34584ce8a17000430e86210a1626ac22584a7136a29845ce49b58c3a188422589a98c3e253e2898d5c8caf013c37786f10dd2338c09085592b5233d2285c0b500021a4c377861d0c3e1884226850b129e3572285c0010a1602d434984fd0c3a188422586950de2188c3d1915714523004b088187032a4ef4658908d1a560e9c4d4450b8f4626d405a86930dde1a54378861d0c3e284c27e8d77180228a468084a7030e02c40ca93bd0bae317469583a70cae142c58f8aa3076e275232bcb1d13a60edc548450b8062120c06580410cae142c0a28151186235ac0df89bd1ae5284e34986ef0c3a187c6ae931109fe4cbc2ac49b5816a1a4c377861d0c3e359c6ae9311129f13fc997811b8f46156205cc001136a29d408d80b90f47064451440b98172046c22980b50d2a1e8c4a781671426039c162803d2149284e05a86950581253e3498453016a13f434a82c11a12300c6c1803d0de2187430f8bb719660c9c1858a15142623f4b1086530486285c47c87328f47300c34980b509fa1bc430f87a3055e58b44a78d09176e32cc193830b1429253e30f894f007a20e23d1c68b0da5046e30e86210896129c530811a8f430514aea411b9356046c5c380e9036e58745c2411ba8b203a456340b988a602e406280c90f4226ac3668b9081731874310844b094e1134229811b0f2e1e8ca1e87a101d226ac05c8087170e2b1e37781d3030a05a42ac47a18c3a188422580b5158d046e3d486210c3a113429e8453016a1bbc34a868b0c462b843d080090102021c57289ab170e06140c4855917060a8c3f4811b2c224e223d0c0b508a61874310844b094e113430f80b90f4245ac0508ae501d2422c0e9807b18d219ca572c61d0c42112c563c69309fa2e8434986950de218743119157030e4ef40ca81912c222b1a570c61d0c42112c34986950de2188c3668a2922ae061c9de8195032213f41468ac7874e0ca46988c03135232ca556c477291529d630e8621191626ac2258b89094e298604080c5248528f61a4951093fb11e43ee80410dde164ca46855918ee4d746368239293a305456c832d069252d463849b5936a32544da89fd000128666c28569187928361db875493fb1a4c22980b50a0a13f451486930d2a1bc430e8623030e4ef40ca8191074e34f46038d0122ae48d430e8623041a26a465c49b58d26114c05a850509fa11d400086950de2187431189b5141a28a40c393bd032a06441d38c5917d234048ab9459246e083462589a9861a27f450c83b7135128a6349861d0d161884267844a926f048449b4a0d988e28340658b89010212bcaa580a0941b1a4c05a850509fa1a2c0c7875d162e063c4fcc75318f526f62bf8608936b187431089b5094e112a4dac4750196021c2848a61108926ce39281ca936302d4349861f1aba3ca427f858911d526b634589a30da926ae30e86212b6526966c489a50ac6159461849a59ad615b461d497382b647ea49ac04b02061d8a448cc9d03d632421c2caf502e62a2a0f5c72d0e42072a000c00117fe224407d8159070a07ac3d880390dde357c2ab9391134922461c281eb0f621a4c377868b185e24d46af855711221d7448d933f099122460f58d5f00022ffc1c287b1126a1bbc2ab89a7190606340d18c5a8f631bbc165c04b009e163a0f5c385059615fc61787b103d60134665806f070a0b2c6af932f1aae00045ff86930dde187c0c285d7134e25e42d18641231235920f5c2cb1abe00045ff8039135604a409090db0ace25cc6418191032624dc5cd93851a4e51ac0f58891139525ce1c282cb0afe25ca4d5c385059615fc61789351abe00045ff87b1134f1a4c34589a6934b00e434590db0256159ca58891a925309d418389ae91cb48a45b24385859600045ff861f27fa23946658929265e05941c28d5724764d749448d650c82269449a85ad024226aa4d2c92911ca00045ff93fd02ca0e1491d8c2f009201ac5e681ab185924a60008bff27fa30bc49489a4870b00045ff93fd185e0e14494cd07030a1ec63d88c82870b0b2c9978d5711ca332c34986950c3e18242d68385009213f44bc86411aca1b345fe438585964cbc6ab88e5199600045ff8129024224a41c28d650c8226ae0008bff0072436c2b38d5f0d16187c8968b4f15f6177c5b2492980022ffc9fe8c2f0072048486d85670596182499788e51996357c3458d03066a44b449487b50e5e145c95849298d2613f4044889114b523960008bff0596013449a89a502ca24a4a88890911c926960008bff1abe1a4c377868b0aae269464189a78322064c268875d123526960008bff27fa25ce3d88c2e926b00045ff8039272124a69fe860b12520d148974929a676091c472c72f0b61238e02491c08f6b05942d847b180022ffc0d181ab18b6084c5e646fb81f6)))) (q (q (ReplayFast.packedGroup 6 0x14f430f8909027232fc99f8c1f008a3ca42c58ce6958f0004345861d0c42112c34984cf0d9a02e45ae844d0242129c0e6803d0c464e34016807f014245ac53ac7c1263e07423cdc2bd01720074000868b0c3a18842258693099e1b345ae86ef089a156409084a7024a00f4311879b009604e4016807f014245ac3e0889114ea1b340e6873116760742448cb7726950b5620b82d48f37000401e801d0c3a188422586ef089a15640929195266e1a2c34984cf158e0af405c86cd16ba28a4253853d0c3e4cfc58f8f29112232d413b80a70f361fbca424ac78d9a57fc11a822f1946566c64f4891a682224413b8c190b1632c2448d3410d2e029c23b916b18621f040d181d118ba10440d58213031a2f1a15ec0b9003a0004345861d0c42112c34984cf0d9a2d74377844d232a4cdc5148559024a14f430f8ba317222e340aa8235057a4cfc5c28f2900862e742c5c47715c10af63668b91266e2e3411a80b902aa2d74514804b057a24c45cb841104ea0b360e8947d05990af605c815500021b345c88b5d0c3e037c4d8922d173a094c02384771726087e20b8896803b02e4000803d0dde2b1c4d594590ab20494090801d00962b9409c821f0186034c066807d16fe2e441279240843f000401e8ac713561bbca2c8559024a048400e8139065a2b943108623009600b403f861d0896129c05c861f043e018c0aa8a7517ae2e8c9ae83491362028465a8cd524361e5c0ea9556843f000401e8ac713561bbca2c8559024a048400e813915ca1884311804b005a01fc9c8861d0896129c29e858b043e084c5f18bd716fe4ff424280a10ac222442cc421f800200f402586ef28b215644d586950de2338c06f807d043e0d4c12782bc8b170004a2c8121024a04e4025800128b204844d580b9039a00f4377861f065a0d1c1a88b1d19c626c49fe858b09e20fcc3064b1d842606345f18bd716fe2f04af6935b090a00bc3938b9e95cb000456394590dde156409086210c4600f400e804b005a187422584a7024a465429e89ab0172187c05a893119c64e14829820d27fa158458e8ae5129e2d5a572ca29018e0104572943d0f2e1e2c0aa8a752a0a06c46a74b1d809608ac39b807d06a203ac89e4ae594522ea45d18b8d02aa2dca00ec001158e51643778559024204948ca861d0c42112c4d5803d0d2a188c57280b5163a083400e933924712c7605c80c70c3e000499f8f2916ae2c7c9a094590a7a26ac5148b1d17522e8c5c28b9d171a15a45b9c2390f192c7600089ab145202e4063861d0c42112c253803d0c3e188ca1e87970f1608ac39b804d045200b403e80eb227a06acaff834518452b9630f8001158e4cfc79494590dde15640908125232a14f44d580b90c3a188c58e8213031a2b949c2820c963b02e400089ab28b214f437785590c3e4cfc7948b5716e600f430e8b1d15ca00746714b1d81720334017861f00024cfc79493410c3a188422584a7135600f4311804901be00b403e807f04562c725b9cb7f170a084c57a4b5d81a603345c84b1d963e2c725abd6251ad612146bb4b1f82aa051c61d4b1d8f0e45ac0508b8515eb068c5c34ae594524d045f18bd717722dfc5d68bd1090a055411c80cd15c315a43c64ac780021a4c377861d0d161884563945908963f742ac4ac780022b1c345875d15c2187c025804d009e25e4477892d0f62261490d899b12ca0ef42b48d2a95c327540004ac78d261874310915708952ab602380451999286650c8d6e952301bc4ea4a7582aa29860a98d0e945300cc0178b8c942f03549c34a15806200cc5f749fd965e194c59649ef874a287a449cd8b112635da4eac03d0dde1874345862128b2112c2ac91d70242436a28acc4508f230c208dcc7f18da0ac463881d501de2fac37786f1182a043419b818f253231ec3d287b2817302e4000811b0a2a2ed2448c79910d1145628a861d0c42112c06f89ab112255740cd85132189224628a889113562e24017861d0c42112c25394590a7a325406f80490dde187c3668c73019e27544f78c910ab2084c62393730f2e1e7440d930b0bc631ec2db8c9909e23574643804713fa31b411a8aad18ee284e12990b693fb0c8499b49ef93561b344ea8b8918e6033c30e86210896129ca2c853d2aba1fa45f58c77029e029c3cb87a9023a0c0c99b932093ab187431182732c22291a28ac0490d26187434586210a1611344d6851508964cc42d484cf01b24ac24e9c72f0e46072a28ac61d0c42112c4d6844d00921a2c398962b0da9046e0008515023526c62778d5c8f4703840e9411b80021e8c08d49938d1644ac36847a381d2516437785590b3b05840e94515a58e167408d450b8d161b3a08dc6ef0236516205cc0010172142c0009459000214543d186ef0b3a156249bc22f04f24b922cec68b0c3a18842258693099e0384a0545158a2a03a42ce4657a712240a2cec6ef2816156228ac001135602d401e89ef0002557430f84d51aba14544d286ef0b1e02d44b289368a2b557430f8d5d0dde163c34981850bae1822285c61f09aa357464384d909be322c64c861d0c42112c25389ab171250f43cb87a928b214f4377850b17d615640cd926127a23052285ca9313562e24062802f28b214f401e861d0c4655740948c9108ee142c60a8569293a052c115859d04161c6c63691890472) (q (ReplayFast.packedGroup 6 0x2fcc0698d01094e187431189ab170602d460687e917ea054c20b81d10f8245ac053827304ee58445f740b580020074aae8239007a1a541fd8bf502d61bec05a80df057d0fee23c823900020074aae8bf3047a26ac5c1802f0172011c0698153043d02d623c823900020074aae8bf3047a26ac5c180b9008e034c68084a7039a00f40b580b5175601248a6824b17de09dc34b819b028e44445f340b5800200740b5803d214a08e434a80b5057d08e6000801d2aba340401e86930d161da426780eb0d9a08e4606851518020fec11f823317ea42a45f843fb817208e4000801d2aba0fec5fa81530ed22e0c066802f0d16340434984cf0d9a3034253804708f24fc444b8797080250f45fd82b317550fee05c876900020074aae823917060334017868b1a021a4c26786cd181a03ac253803d124a45245d5804b007e013ca1e8be718021e5c0a392708473000400e868b2aba34043498769099e1b3405c86f10c3e08e406680c717522dfc4d882b1124a2e745c78bb7064e2e4c3208b8d061628ba11cc001003a516429e8239017205348b587c103a20fec68084a70f3a206c2f185b50bce1cdc3b7877306be072c7e787668e6f00043458d010d261da428984ce8a2b00043458d010d261da44d484ce84731a2c0008d010d261da4267861f0f421cdc11c894f173908e63d08737047202e40a68001003a1a2c68086930ed2133c36684a728b214f401e880d287a028403f800300124a543d481af0a2a012cad490db0206317228ac61f0a2a26c45d647a9803a000430f889113621ea462e489197a24cbc5ef47a98c3e26c4a4a8d728f4300043458d010d261da426786cd094e516429e80b9007a2ea4406943d18d62f8c0249495222236540d78c448e6f011c05c814d00621a2c000801d1a021a4c3b484cf01d6129ca2c853d007a11e411c87a10f0e4a543d38009023a02841818b8526e2012c5c69149290e2e4a11cc68b0002007468086930ed2133c075803d047e08e41198737172642a45c7473780021a2c68086930ed2133c36684a7017250f48ec827312161cdc1588bb887f7000400e868b2aba34043498769099e1b3425394590a7a02e46038ba51b2622440a680cd1ade011c23c83fb287a02848ec8bdb001209cc158929512161cda1fdc001003a1a2caae8d010d261da426786cd1b2622446b7847901722e940668c07029a00c4a2c853d0f2e45ac3d493f10f8228fc930823f03a230f41fd8d149123000400e87690d16340434984cf0c3e26c499795a917b6363c0e28c3c901b03340479205282d1da6406818f01c6188c30e828d000226ac00e955d1a02129ca2c853d017200f437786f10ed2035450b8d7d180632cc62f804901120ac4492808f21b6334468487ad0f5e0434185881b02be178c03e85b704a235fc6c1857f24da0cb409f4769901a063c000801d2aba02e43b48be9112206945d548918c4618741468001003a55743b48bef1356300c406818f142a340425380b9007a1bbc378804901120ac449290db17e22fd40868045045a054cad48c0108ea4a6a3b4c80d031e038c00089ab003a557401e86930dde1bc43b480490112249486d810d02be56a406084fb248215fc09f4769901a063c07186230c3a0a3400089ab003a02e401e88fd22921da444881a5181e188c30e828d00020074aae80e3007a4524406818f18a626ac62f86f1064e1a4c30f815f2b5201f427e82510486313462e8c6b09b24e02448c0b9029a000400e94590a7a2f045d88bd317722eb411b95a917a2011c23a88908ed302e4096876891fb02e402588fd0ed31da448348fd81722eb40d28c0e901b038c311861d051a00044d5801d2aba02e401e86930de20ca4548880d124a452450b804b009a013c27e8ae1163a30c45d68c19184e136418688fc963b02e40a680011a02129ca2c853d24c21eac3d787a703561f4c40d87c117b62ee45dd8bc726fa179c1de81d095c302e45e981ab18692b1e23a9104901b000400e94590a7a2a4405c814d0c461874146955d271204743d6880d13562b8402f80d5142e342456382b106d633441978ae585663522570c001003a516429e8a9101720534311861d051a55749c4811d0f4e1f04af981d0958f34242068d309523000400e955d0c4618741468a1501c626ac05c803d18062fe406a8a910096057cad4914900fa30045fa822b008e11d40a9840d112d2a4605c8001003a55744d58c0301aa2fe4311861d051a2fbc5f38a912a824e245fa88f7046e10345f883352bd12a4605c8001003a557449281ab175528a630e862319b60a3439b43fb947a1cdc1458cc507f633241579505189a06941598bba93ab2ab451e9340912303cc94a479b84a648b237dc6950c3e188c1228229214a0d1407591608b17012c37d42bd890214248ac8598803b02e4000803d0dde1874310801d089a112c29e8559232a04942539337057a26ac0c580af152227548c490970096012401f804d0e362c7c50b858b1af232d46b58bd719aa11d401984d9243d162e4698c5f034630d215ec01d0dde1884000861d089a465499b85590242049422580b90d261a2c2678a290d9a2d7415e879b19d632840aa88911212162c1168cbe91234cdc000868b0c3a18842258693099e1b34650869505422b1c4488975120607c4477458b8d9a33ac310861d089a) (ReplayFast.packedGroup 6 0x187c63b95410e5e0cd43918a7685a312c42a18aea82674cfc0f940b5816a2e745c2801d1712000421986930dde04cc0c28ba50bae2e1c4d38557265e0fda099c0b5173a07cc3778001086602d45ce8133174e4cbc2ad8b85003a2e2400084330d261bc434582d1170e06242688ba50eba246c8318b3085a306e40db8b9916fe02e45d080d705662e42099c0b5173a00745c480c30dde17a40f9940b0b1902d65c280b5170603c41688441026607145bf41338ada0004210801d1712017403080c3218a135422c81c7106a2e643db82bb02662e3c19a908b172511060dd8b8685a302d400e8b8908822dfc2ce8ba101ae2e441588b8f05a22e0c5c2800108661bbc378816702d22edc5c995411272156c5c68327061627ca168c01d05a22e222cecba7003a2e242208b7f016a0174061946b094e502c5c28b8301e20004219893924e5110605a8b85003a2e2406180cb01922e845c8844103a61b345d48b830de2059c0b4933f176e2e4c19387331746289c5c64441803a2e2400084330dde15842b48ba302d22f221fbc1bb174d0b4606181d2816b00745c480c30b39007606680c7003a4d8c5bf80b5170a2bd4a4a81af174d02d6066801d016a4d8c3668ba9018e2dfc1588b8f01722e7432083f70092444416843f78002187430f803b131e18ac5c642d1819a00745c380b5018e2dfc15981a71731007605a80d501860004219801d142e0fdc0248089056234c466882d10882317c15981a71a911106311861d051a32cc00084330d261a2c98d8c0326fa09cc26480b285a3035400e80010c4602d430e828d1966285c1588cd103aa012401b808921b603bc21983f700ba1f343e987ab088230d41688ae4888334c401b858b0f66300a168c05f066e4a6200ec0b5018e007416882af1796110449a81a7176111065e581ad17590b46063801d08822f5c1688bd1000202d43668be30c4618741468bb90c56187c5dd86410b6e1cb45b745b78d9a1c845f14441818e00741688bd1000202d43668be30c4618741468bb90c5600dc061861f08822eb41fd8bbb0c8226448a4954117820cd4539444188820004063801d05a22f4421080b50d9a2f8c311861d051a2ee4315803700c2030c30f804b02be452403e8bc104862eec3208b1b0a2a20a421f853d279e1d9c4198bdf06be17dc22e451583aa018402f87df0faa220410b93a106c21972220c001018e00741688bd1084202d43668be30c4618741468bb90c5600dc03080c30d2613542818441009614549e7815f0a7a01f421f824310422eec41693c68a2b00dc00e8623016a187414680c717720b44220804b09aa2f4400086cd17c618ac03080c308661bbc3788bd70a2a2eec1218a3d00fa2f040ac92831755145600084210c564f1c41787cf103e4e8421f83030a7a151c6b08baa888313540638bd1018e2eb40008421016a1b345f1862b00c2030c30e861f08822f5c99f856908b22d244b3882f0c82207c5dd843f11ee090c2a3954100fa058c5d54441818e2eb4000862b016a017c061861d0c3e0fec5dd93c70c8220cc4c887df229249145e043fb809a23dc8a4954085a3031c05a801d00021b345f186230c3a0a345dc862b03e62c542768bdf000210cc377861d17b6418c16889352b522ec45eb85570b6e150c59542d197be06bc5d6401d803a02e62778b14803b1a2c05a80b9031e1d74000843300924c6c377855d0d2652542e8893502da00dc04490db01de0ac436686230c3a0a34063861f0b220b4426a801d08820fec5f38c0b17de2fc4600862b0c8215b45a44441987a06bc6c743fb80ba0184000861d0a92045c3d287ab105a209c1fd8b2b1672177c22043fb800210cca3f93c72b3d007662281af00390b4605a80891ae108e638982ed0d0902e604480b51ae202d436684f1017208e4159876b1342355211cc623016a187414684d509e213bc05c81a9056200046268c4b18ba4f1c0ea88330fbe4a7a05cc0b518ce069c1598d50816b034c4b08b5d01aa33a405a81af247a13c467940b5983e24d499a8c4f035233ca00ecc6b17c652546ca4001817202d40a680310472000468084a728b214f41fd89ab16ba1a5c3d4801d0f821f0c28a8b9105a22e7200ec0b900020fec4d5823916ba02d40a68d01094e516429e81d1003a1e9c28a811724c22e4439b80ef170a1014a278b98803b02e405a814d000200741fd89ab04722d740e8803d0ed205ac37d841d0f411ea61fd89b500011e8634b80b9047200041fd89ab16ba02d40a68031003a073430f8cbf147e11e4673932f136244246794769817202d40a6800107f626ac11c8b5d03a202e40e68239263d1cde11c80b91722105c5c94697817200041fd89ab04722d7405a814d039a1a5c39b8a750172000411c8b5d016a053468084a728b214f43d38515023a2e4c181830b266e2e3239bc697017200041fd89ab04722d7405a814d1a02129ca2c853d039a2ea4995851527fd1a5e05c8001003a0fec4d5823916ba02d40a68d01094e516429e87e9175233dc28a87c1290514568b587a7223202821fdc2392be902d6000801d2aba02e405a932f2b52302c0d78be6816b000400e955d1a02129c05c823917e6034c60080b5180611d4288884f0f8e21343f783fb03a2018c16943fb80020074aae80b9047210745f940b5817208e4000801d2aba))) (q (ReplayFast.packedGroup 6 0x38d40dd8e00807b3d441868f68802f439400b40399e4e48347664017807a00e42de8c10802b047c4c4895b002a439448b401580e601c400a81d3116656648978aab0b5a0f5c1d580171302243c4b195c52bbe24ea00bc07300ea0f441bf8730802b005c00a90e517d9047e811895a8237180c06040b58d52267202fc70521810166235859080af0bbca9b40538bc227d2028c4390705001eaa891b711864782002d43d09b2552a001c00300a236c2001c00304e6001c02f832d008238440228ee505763c241588eef000a015c13b8edb04820c0c18d83211df239ec1ff92a480a3000c1398007008238440228ee505763c241588eef016a014c02c8057245606540cb84c71e3a3b5473d8f0f0a9210149e64003800e02d40208e11000636c406c8089053604cc0594003808a3b940208e1105763c241588eef080e010470880451dca0ac4777800300ae4b92003c0451dca010470882bb1e120ac4777800300ae3c141fc811f000e4b946d8400782363b540228ee5008238441588eef023e0aec78483f9016a0144029805500b204cc915829903223b6c73d830d000d04ce35880b48237011477280411c220ac4777811f05763c241fc811a823f02d40208e11008a3b94139827504f23b6c6d88d230d6e48aa08dc0411c22011477282b11dde014c02a80570599017e0208e11008a3b9415d8f0905623bbc028805300aa016408d90891db6017c13981331e0a0a741fc8007061a39ec0c58191023d04ce02f80b5053636c413980411c22011477282bb1e120ac4777800300ae0f34972840507fe3b5477c8167280d017e0228ee50236422476d80411c220aec78482b11dde23b413b82751b623c1402f8195023f3b0c0d38ed48237011477280411c220ac477780b50d1e3c4c6218c410c923c7ca5e86b10d5a348c9158edb1b6209dc478862b2b723c3a05ac0411c2201147728f131886310415b82b109ea1a7421586d081574ab4030d2472765017e13a818f1e0900ee6b085510de900de35192fe801b007400084330dde1bc430e8623001a00dc60a8191030e065461e8be70aba0434613854905a22eb4064803b183e31141468c19211a18ac9b6403b806e032c0648c350d9a307a01bc00d003a000421986930d2a1bc434580370322062c0cb8c47192a1d7463d83a70076017c64584c9019612ac5da89f915160e342ce405f803a003401b81910076062c62388eb0c46187414680010866064436693f90de2062c34a8197074e31ec345875d0c3e0ac416880b92c32047c5518a37076a2dc201dc00d006e062c00e8191032e1bbc34985d718e603245da82d10242047c01d935d266e31dc4e98c9c80771a2c3ae8c950d2a0a7c6368879255d00de006801d00ba018400084330dde00dc0c3818f17d632542ae80f10a92045c3d2882d007631cc06480d7176a322c05c9495190e326491e84210ada0f0201dc01d18f62fac006800108661bc430e8623051a017c636832902362ed201bc00d003a1bbc378810d05a2110437786f1021a00ec006803700ba030c00084330d2618743118195277a15742eb80ab019603242db80b5051a1b341fd908d026606dc6324133800210cc377855d0c3e239448d84a70ace436c0279395009e0004078854924e623fc695830d196102d60db8c4e81571bbc34985d7000210cc2ae93bd05a201745d58bdb176203c42a4891b094e49cc0dd88908077003401b800108661a4c37786950de2187431186210ab600ec146805f0266043422c8195277a42342eb83a7016a2f5c5d58bdb178e2ee42a3830d11fe27fc50e8a23005a0edc2ef80a90156272205ac6f1001a00ec02f813308b2065437786230c3a0a3484693bd000210cc2ad80cb0b6e1b3405a8d8b180a32d469b8d850c560c3499e45b78dde1a4c2eb800108661a2c264891b1af902d6311800d0c3a0a3437780010866156c99f81f30d9a02d46038bef26b230342a18b24816b0004219861d0a8e02d46bb8d2b196251fc9b640b581e202d222cc01d088323ac62341338c46187414686ef000210cc2ad801d0de2061c0c78c9117d631b45da8c7b0652151c08dc30d0196288464586cd27f1017e311800d0c3a0a3400e805d00be1bbc37882d1021a061c159811a8077007401d8c7319222fac06480d701e22ed464580b9190e02d62b480b48077003437786f1030e0434168803b08822f5c2b48132888315840648ceb03e615a46734133977e2f44099936e8077018401d80c9175603c405a8bd685a300dc311862111c502d603080010a8e477201dc001086633ac5f98c3701e24772006c00108661bbc05a80cf0076110499f81f3001a339c60f8ceb0ad2155c00084330d261a2c26882d119dd003605a80c5003a030c22c800d065a23dc8458c15176a31c419b859d856631fa006c459016a031400e80c3001a0ac48458bb48b1b21b407b400d88b21104366803b267e07cc00e805d00c2017c06180010b1a422c6488c712c32321c210856908ba4a14419800d275d163622c801d0186422c60a4459888200ec3668d1c888300ec05a80d1003a030c645908b1a1235e41fbc731136500ee05a80d1007600746458169019e44ac674403b8076030ca05403b816a033c062801d01860004219861d0c3e2ed4639804901721b341588c712c320fdc8a4803b27f2263a1fbcc9d182a) (q (ReplayFast.packedGroup 6 0x308e2fa94be823f378408f827504f6373a08fc11f1b8d005e1d98016911716dc4458382961b3ec413b8dde95d72bac71c82771b391506586854114e12c361f583e91491005e17491cf25a2194440a88130e6a13743fa835b002d29365868a4c983f3b0c0d58e22983b01ec2d64c1b857250ba22ac4551c91306625084a3005930561798208945f04c45174c1386ea1cba10fc23b043d0e4617483ad072109fe250827e98231bd42ab8433000130066009194981f01dc1bf465f87be0b9c39e8523026222bc3fe91f8858b36ac0d58d9a853710e485f9206844f09ac1f6822724020a6ca72809105890046320865f113620b43ec845b0022085a605c24d04a60c9a601c51705be02f448bc9170da930061e1827082670ba40994ac18bda2d4a559c5a303952ac65598ac10bbe2ac2559c5dd0bc22aca214c42908990406a0885d7020204aa5ffc4c308912fee06b851097830e9c95386f105fe2f0233ec67f0cfa545a5fad419095a49f25f9c89f22a6419a5f8c2ef06452fbe018814d01a61df254dc1650aaa16b2365c6cb11a91b963338baf25ee553c397872d02d61ea22b7c6e50725114e5b1866708a61cb42c9856e9497199c5d78bbd131230ca1e9c4d507a6292c8768a9a87a7199c5de83d2840b1b041024bed8bba123439b951b0cf6529a4e9c08d0165262612882430c991e16022954713a5101638381f10f0a288c4c48405244e1fc25f4c73d2ba52f9e33686ce97cb19e42df4be18cda46c25efc24b06fd2f761f0907697ab03fca7642cd8e060b3241fc31317ba0a0237dc02b03b612fc22544e18e2a115c36185eb091a148c41f84e0802b005437d4bd3802a4ce22c5c0150b152f3e00a914c959b00545664bcd802a4e425e5c015183909fe00a827e8ff300543fc485f802a217a5e4c01520012f0600a91c6977f00546864bbb802a35325dcc015213d176600a85d8976f00548344bb5802a47ca5d9c0152ae12ec600a956c975b0054a784bab802a534a5d1c01522e12e7e00a9134973b00548734b9b802a51ca5ccc01522912e4e00a91469723005498c4b8f802a51ea5c6c01525e12e1600a92c0970700548b24271802a09c25bfc01521bd2dee00a91c496ef00546764b75802a44325b9c01519e12dbe00a8cce96bb00545f048f9802a23e241cc01510712d5e00a90509693005486e4b3f802a43a259cc01521b5237e00a88de966300548524b2b802a42a2592c015212d00b600a802c80fb005403e4b1d830a2c722cecb250b3a3fbc2568fec8b3b12c42ce4b259b9a372c2558dc8963f12b46d74b1d831247d458e80e701d2036c03580790dae1b543338691163e423c1799210963f47d436a869111c60afa58ecb1d21161cba58ec01515ea30741be8b1b82d21cc257ac06d03a52bae13c82751b312b9613c82751b892b86377953900012b1e37f8fd49557005437682ff05fa09948e34a918dde1bacad04a77802a449253ac6b32b8119d639c867486b3011c1ac4661847e19823c2c3af0f09191e1da86468d0b1c443424a738d46517251fc153290128de38095e6915b1c444564a2f8e1a4032513c701179d190eaae864294470ecc8be4a1d8e065152506c6a9141924c60258930942f036c8454a158d8a57e24ffc7052bc5139636184e493f71a8caf049f98d464b724fac5ef233d259e1d9896693e71a8c8f54115828a04523f7c0df0fdd0a6e1f6829a93a708b4a1b448f8a4a123a4e4c6212c1926d63018be4920f14a448340038086000a4d9c601182526c639f94d693571c148fb49a98046476a22fc47908bd268639e91c2933b1c448a149998e1e544a4c8c701236d263ea2c90a693130ba4add49818e72556a4b3c70723e1258e4d593d292c300d49ed495b802a094447c411581e20452324c64919f90d6606a8ac686a70d641a9810729b5253e3b890849177060445d493b9e92399c0db8f1a9273069470749258a52168c2ac49178d1e13f2487c54901e20514939490b9b7e3e542568f88920f013c02585a30b1d23fe4c288fd8ede24b247bc1b1035a3842478c98d125a1dbc476d4771309227e44f92e120951156000843308a9239e28986b109261324219800121e9238e00a90890cce4c748008d2281570754055489789ee1a72330c41b0cc122462bf919a90db05749d3925b24c9219e17791d485531ac45b188950c3e118c5d792f7055242c4981436d84f20db2049ccc70182146c0499464909b0054a09436b829e0c2c1b5480d884211cc21f480984960c7c97c928a8fdf13bc060459b8aaa4a2ca10859b08524f5a321c55502ca16cc2d6872b01fe4f5c94585330b350dde1bb83528a1b190c28684e08fd309ec92b47cd84b20ebcacb47c7a192378a3dbd0c303a11ece00a807d2292094439747a9802a03aca3d91490e5d1e86356866d0c751da600a804b10111cde38085dd21a2539a34bd2d103e226622fbc8950cce44bc1a2872e8b6f1c1c8e9459d895e3faa27ac7010be22f3a22cc2e7026511062ee87010d4e434444f442b887217841e843fb84d60fb4a7443f98cce30ca1e8d1af10ce0e0a00ac01528ee2eca1e0c6ff23690e36333872c85a31c4c47342cd8bda46d215bc259075e0e4214dd20105ee43b411389fa802f4c8c1c14015802a005c4c441338c2a2cfa08fc2791f4d01d635390ea80e706fc0db8ed480e3) (ReplayFast.packedGroup 6 0x7543c24e5184623f2a712d1690b59380e4e183bf140d36be20a840f1eb52b4649e89850bbe25b2180c34b0602078c15f4ac59dfe39440db8f3c9573038c3d94ab7883a167253ec4f7276d281691e819a937f281455b8a7d239e26fa558cab1158a2ae42ed8ad09b4b0c74397497792ee36bc0d281a31c15317637a872f062a30ca4a5cc5d129606940d18e02929738940db8ec6927303743d9412d9b4a04b449c894a9ccf102420d8fd69c8b3d2c0d18f1c9c8306b40d88e069c7b3b4c0e18e329b5b12bc6d64e37811602ca718d4591c39293e5e685cd149d316e8448c5b064d38a67f38f5d035e3ba270ec68b0d26132270ac68b0d26134260acc15064937de5a48a43060d305660a832a821b1bc4377810c8b2b03ec2ca4df1956a2b6c2f08ac29bdf01b42d641fb83f600b2527c17f0b96293c37a4ded9d1a3684a1f8dee9b4b04b47604ce182be3382149cda5035e068c799428585260a126f1c2511899327e9978c9e9bc3124ca6542a58d161a5415242958a56533c93a95b4850f0a1c14a869c9bbf4d4c96a94f69aaf1a3c8d048b7967e22da693cd271aad376612c9354916f58140164337916e43fc56d42999de23fcc19b8fc485130a641444dcf8a9e30ea183c02d167e10c201ec03d1d063a1c1838e888523066c148819c9b7b011c02280411c79343e6878dbc9aaf355c73681491d0d373630081829a1f034c6874dbd9a1e035c0678dbc9b97371c2524da3806200cc0178da29b9306b47524dc7804a54321a5c1e106960c026e2c331066e3f1a651c331066e3d5a01ccca3007136fe4a4846a821b043459c49498c4225226dbc241262a431a6d7ce1d03563af26b2c1b31bfd126e280849b08d92c6e0218d64807300e458d8e1303863aca6d5c32f1d89369675a81a91ddd367e0d181ad035e3d021a0c3410701349e0a68d269b3b08d411d8f509b3705ac9fa4d998f5e206c2f3400b806a1e2c3cb84b127ce002c89c4d0d9a1a2b6a6cbc4751f25362611b830b19ed35fe11d830919ed35ce61a81829acb011c0228ee09ac70134121807c9abf11ec24184751d4e4f547554d5b9ab63b5c1868ef0807b00f4184830b1ea5356e184830b1db135361be837b00f933d66a68cf49ab300c49b04d57829e05340a28ec8858b0b146db4d5588f610fa626c0491899354606180c7009201f26a7c14d023a1e9c3e08a3e9a9b35340d281a31bd5353673681b71bdd328e58d8ca3036206b46ff4d49a2060dc26a3c249049e0caa687cd0f019a03546e54d0f9b6e03447b140c59a1e38940628db6818f031c6a380d10196365a6a3cdbd018a38c2063c0cd01aa031c6cf4d45835606bc7224d2782a6051c7374d218092036403e47b7829a1eda679c12919e6472268ece251d8e07147b34d0f819a031c6cd41fd83fa112a540c4a7287929fe5518a7f118e2a024d8c7191361139655f8ae309ca2b42686cab50bbe2b3a673c0e519cd342604881989a073a2c73b81ab1bed02364e9808d00d62e6a680c41319a533fe7378e87035637c267ec23b19ed33ee56d83b7138533de0a792a106e133d66f68e7d035639aa04ac26d012a0afa679c24b065133ae0268cea814f09dc0534cf18192033c6cb42c386920b0a676d14508d210b6216855c99d72e6c01681d9065133a60d981ab1cf5339e9f5944499cb188c34586f129360c9a671c14d023a430c63a4ce1820604f266dc52923291ede3db811c99ab16240a04cd185de0d5a667c14f25460472666c6b12bb9332e253853d283d33263a187450c15331618c86f4996f1a742e68fb8996b16145484cb382a65332658c15f164932be17b8b72995738a479281b71d95328e75d8f270356386a58dcb1b037a069c0dc8e00963700e40d281a31c1101ce0388073034606a47084071963601cc0384b1b9c263acc0e28f2e95d7106c20e8e94801f31442a38009001e2fd213dcaeb1c82366c13d8e3694af422c58d81d294ab50447e74a518d220afa527c4311735290e221802c8edb05cc43790792326415a3b0c173047119e60b380e9109919d6130861d0d721a721e9c5f50bba19d41e98783119a236c867820515ae1d243af87c70cce4c744e143d38bea19d429085dd0eda1c0483f91d10b7e05b40b986790cfe1d5446188d1040a175484183d314ae293c5288c8114a90f4e9008aa307a629fa33ac7490ebe1f1c65187010bea1d8433a82e507d20fac1eb85dd0ebe32ac461886f23a205b465791ff148532be9008a8299572b1c8a84ca38bba1c0429084b70cda10cc98e89c3219e2324429854b0b261cb25e7c049179d32860ed8206993f1a4c27e4119829e0c2c08c4c99809e284a643c0e52839320e08194da98ff4aa49794c678ad203c49274c5f8a5656c2039c1a500e5317670a8f2103563ad2482c1f11912241490345758a3e1c642ba4c35804630d262dc1e1045131664db813113b904b6096894b034606ac7104c539f0e12c46de4c4fa0ba52aa616cc2d13c11d5e3ab868f2821313606e807c9847308c5a385ef16a9312e31a92da988331046218c4b06163abc2578eb09897403c257900a98873ef42578fc0988336946ec830b1b8d30ee219844b0002252261bc70f21c530d6010830098630134123807c985f1c1483994f48d2f0ba41d98696961b19446c04ae595ca2c32616c5ed13b928e638287091471)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xb7c3d944f592322a7c55382d709e926265548b55131a2db45b38b1905ae27ac12c86a91ee2433a4a5ce69034a3d2a468c5a71312553c53b92f68aef0b7416f807c87f70fec872947707f61d9c2bf8577225e4ee4acc87430b4e168c1d588d10da21b5439586710dea4b1c7448bcf05ca2f0c5948ac3152e252c0b98419083a3c8a5e1cbed1296106420e8bc297fb14649584a7398c23f8420d8f6691a31d9c2be8b630aee50143a185a70b461a3c34886b10d6611441ea843125aa42ec18a82f505e62ff439788f5005a2f2c05d82be87f751dc1fd85a31157324c59a43fba8ee0fec29888ab20c63c848ba88d10ede2c5c519870907560f1c0c089e9240229bc8dd82e706ba235c3fa92310b6e079c3d08b5e91a30fec2988f2122ea168c468906307562db458c8b01146a1c0478d86a70eaa232c41d8a731e4a0f1c4f54f2588562d8435690f49e430fec468906311561d1479083e30ede168c57f8aa7162e1b142fe8f2516ca185c10288d909ba56444f486b3297a098453c86af096e4c9c5af95fb05413c9657f85a316c62ef42be941f07ea12dc818843916bd3c862d183fb11a2418c3a283ab16da2c645808aa90e023c6c3538755119620ec53994bd07aa27ac02b95ab14e129ce5808a790d5e12dc2828a7316c123461fd92b911a222ac1fd83ab25fa17a42be8b630ede0f8c5538b65040a235482d8f21240654ec519805714dd23464c685a70b463c92455c3fb0a621d142d183ab15ba2b6c38088ab1be22ad483186a7157a1d542fe88c311a246ec5298f3d23de2a0a79ec3e9040a3cce5de8ad691572b6c56e83fb123a2af42fe88ab25722a0a455c6b107d23c84455912311ba2ebc1028ad6915722ac35d89c29e4305b495b46af8d1e1b521fdc5a30d5e3c8479986af0796168c3578f211ea2168c3578f2107563d242fa83e307f61dbc58b8c81123a2d9457f8bdd8d821c3c86943fb8756168c2d386af1e423d243b7898507f63c9448d43fb87c61dbc2908bdd20ee29bc38783fb16c93c8659a83ab07962d542c9852116da1c042ee8c37163224747904c378bba1c0429085f320fa289c43986a110a62d842a58433096d1abe2d183ab1e7a3e1c76286af175e2a5c5948c37165d3e1e79e9477040530de3608c368407080c7a8cb531e571dbc56742038e76169c2d183ab0b263d247a88f2b1236080a7a8c76f154e44c46ba4f4987a62b6a542c3e915093cf62d18b3528ee0eac56e8b6d15522d54003c7010bba0f6c0034f3387963b162d18c939ffa2b0a617c703143d2f763898bdc87c329bc5b283e104092fa676289c30d522b6a4d5c66d1925080e3b78202871f2ba421c8b1284072bfc5538985162e32045b286170d821c3c1c78b5f0f421ab433682030da6145c03e438f8a421c1421c86a3185e26ac2a5838f17d22152795c91d0ede2c5a792d5cd0cdf1ac43368bcb0a3202bc24a42038cde080a790cb010d4e1d5446488530a9610cc21c84b716c13c7e35089e28d2f1a9434b4f1b8bc22c0227aca97151e26ec35484f4992f325c9db44cfa7162b7224ac495099d24e602489389e3305a48954495892a54aa76bc5a527d53afe155869c9c5f169c3d44e1faa063b5c78e81ab1cd138360df8e2a9acb072c1d28aec9a271084239845c983f20b422e407380e638bc76881b71e5501ce0398e1f03563afa039c1a503463832038c07300e2307c0d78d648bb3344c2ec4f13979a246a77dd5b90ab92aae3788aaa86a71bcc1a9459baaba166a002c475000929d60118a749ddf5404a8344f981a213e2053c0cf014d01ce0b680728ec30f9c3b04ee78e7a55d2617c5db185d1b9635786e491c70134471466182a619821b5c23706d53abe1169244993f327c7574ee58a5a58126cdc72b1b353b8e11694988cdf19bc1004bb3804e2eca5bac6f316e91436361850c800b03440024bbf879a2efa5dbc745176d2e7e34d8b9e9b2f120c6cb4ee18f8628fa71fce3f1dcd36e67a882771b713b5e0d781b31c1d3b4e0d481b31c413ad658085e116692e762808eb509fe013c5ce4ec785d649925f6ca8315b62b3c55e817317d93b165698add157a17c4567420384060f5275ec95f130a17744b6494f8396253c86a46458c8a2b6a75ac50113da3abe34984fe9d570cc41978ee29d17460c058891a9bcf182c307849d282130b661689ea9bcb37948228de9095a41026cecd9d1e9e08dc7ad4c539eea102c7c044bf8866000415c84be9217314c4854dd19ba212bc25890029bcb3a2c6f284ab1bcd3a2e25784b1207d314e7458c529b833e6c7cb84af1b810b5e16c82d700f93a9e0c0860a95170efc1d98a8a9d4b0e7c1fa4e9b849236a2722c14d1d35306660c94108403080494e4db3953e177c5534da9982a083a68ecd1d1a8b39140d481af1d8134767968ed303763e6a680cdb31b5206ec6e0474b8e961d4c68e862c99a734046694d1d910a41e41c94cf19a8a3472062ccf1018936be24587369a8b3514a7c8eee99a736bc6694a7fa24229fa149c2932a113a263a18e889d1712bc2558dba9d131bd41cf8fb89d07328434e4e4d9c9a06ac77d4e7d916608a273bc1ab1e3118de65086370d39373e6e7855c9cdf172ca6f49b994a626e45644e6d892e465a07ac0f503a12b4e56d8abd159e289c56148eb91d62b4a678c0d319e139ae35f82a28f0b) (ReplayFast.packedGroup 6 0xab43a788e705c214f42ee8ea315a50b8600b82ad03fa239c303902b1f021f1c38d86b1094e0a3c46990270a320b845648ac3157a133c5258ad708de103e22b902485c33e043e3876f0836107433b8ff91fce093c5ae86cd18650ab64738a4c851f07f400b8b4516a62db4147891b0f8e0ab43058aff091617b42918adb1f02106c204841d1ff221c47f385c7175a05b4092812904e20bac42142ad802e07f45a28b530e8e099435982ad0c0e3a9c5e042ad96da17b456d8f81083a0b6c7f3428f96da2d145a985ed0e22148c56d81fd002e239c3038b171f02123420482ad083a0a3c7f388d50566438472b81a50b8d07f63a98017168a2d4c56d8b6d0a462b043e5891b15fe122c0fe87c7082a103c1fe841310e215ac2e3860702da3d9c7ba819d05c20b8c85b48718e2221cc3c1885b11b6114c1028b6483fb43fc8358129232a05f42af90750a5a07f459f47cb968a2db43888ac116a6148c56d801707fa239c58b848d051e235487085c702da4a9c5cf93c08df71234438828e8cfb0ee44f8456b8d6609943a38bc1297605b424385c6899f4b3c6009195025205f4296855f034246540948b9b0dd62cfc37d832883f74654094906b0de614bc29681a10652022c0fd43e18ede2aa200bc239002e0f847bf87c7099e107420d8fe51fee093c16f856a87c31f1c11c84cf0cfa2d145538b5316da17b41ee91e314de0bb4342816d033e41ac745891b255e0aa4490905d07c119f63e38239099e1dbc33bcb551286177459a8129232a068437980af239233cc2b5c37d00f9133e56489df099e182c81744cf95b62b745418acf0bba2b0c09491f5033a294c267816d13ce467200bc239002e34ec33b85bb047234ec33b90291efe107420d84091fca3fdc80a824f11523c0c2b58b4516a62db45f688768ad71dbc7518b47146a148c2b582e90e06326a33bcb5915922b3c5418add15b6281c4ef87110a460ba438187cb13421e0c5f28754802f08e43e3867d002e16ee47e8aa8802f3a245a28a3316a62db4388852305d20f74342816d0b76067c0ce8ec516663a2c38492af17d219dc12c8017102a26645af87e720de2d92762c09d146604947628aff1e4227a45f48259002e1aac40a8b5f0fce568c3d04f21815a3c5e5e5872c9d8b02c496789e9002e2d7a744c76f1d4628d44a185dd166a4b3c8a88e89002e562c4f54e898812100c2038f5d14460b6c4f5467d96b22b245678a8315ba2b6c5038d0d0bba148c388870305d22b0c3a792cf22a218543c8958b21ae270a11cc7c71cf6478c11c867d082a3a243b2c60b1f3519f673d8b5915922b3c5418add15b6277c52984cf0a461c443a683b705da19f44e1876517c2235c8f39150847339ec762875307fa2d145538b5316da29bc1d782ed13d21a1411c816d02523a2c0cf4239a3ea0674537816d04713b1673d8acf15b617747624e899d120ec454e4ec59a1a2a0c5618adb076e04a4a7f89c29d471dbc5aa4e89a62e2aa273dce7b1c5e2a0c1da8a069cf72a9c51983ad15b538be1d883bb1401385e71a81c31da90fee1fd9202973b144c5ce891c9b9312f436a4ba1800212c42558ba09b67000421980b11c29024e06f8092992736cc5444c619e3a55647a54c378d62475c5ba4bfd9d6e385c0d58f2297db05cc5a94be994664b444f44b43968606b40d58e5896873c1c0d88e0e91573c5c0d690348f67372473d421d843a0afa1fdc8130fea54b2101c203132a0fea1eac95f12ea10e449e42038b460feca2c80010d261bbc30e868b0756080c4c2895f168625d42f486a1087224f42648513129a289c4b6959917d1080e1fd8bcd0b46516430e85a70f66246c1ea87671b1e080c1af8c85078e0f0c3b784f515850f565e685a30b4e51643d9891b000215fc2be88ab1ade24e47178ab917b635f45d284ad0009080e2d185a707f651643d9891b0ece363c10183d5161d1ece349868b17da4c1c3d94bed8d161b445fe86d497d323c45e64bc392722f3c36a48ab8d161b4436a83890cde51ac48d8bdb187a06ac64a420387f60d7c1018ec487f751dc1fd9599115513d64e18a07156a10ac56a43fb89ea0f2c1fd4989855a3e121fdc4f50b460fec5618ffd11a3439459a43fb89ea0fec4c2892d21ca1a221fdc3fb0b4e13d43a382d711a244bc3b3839b217523462c989891ea2164c4c483ab1e921dbc1d583fb09ea164c4c48f490e8e32141f18bc3078623425e1cc8116ca1c3c36090d315fe1ac4a2f8513092615f45ced3b709f9234651983e3190a14845ac85a70b46183458b8b9d14de2f0c48d86b111a22d9410288d521c25534a7d4bc387c614845de8bec973b0cb4389835d2376210c68c86ca93130eac5aa8b6d186e27ac29085dd0e022c6486788c910a6152c21984b716c210e46668b0089eb51dc27a83fb0b4e168c1d588ab225e18141eb8bc3130a24644b6895f129a264433d8a3691fb1dbc55348ab91fa22aa27ad47709e922ae2d38bc307f513d63b385a309ea22aa367c049009e140227ac3fb0ece1b3c27a88fd07ab118c2d382d707aa24e47178b9c8d9f169c2d18ebd123638bc36744f58ece13d447ec9850af323f44c644f58ece0fec2d385a307560b5c1ea8be90f6601e42bc898909ea0f743b78b530a422fb65b28ea3162d1b3e358866f0d9d15e62318b630cce15e46098c5c9787)) (q (ReplayFast.packedGroup 6 0x317613582c08b3f1c942cf432f8986507a14cc32f05323bf419a8fc898a71a4436a4c2fa9221b52616d58d0395160e2c18dbe982308fc72843318b1e56e42ab432f85320cc41978ede981f077cabe4c099b8a3aac77b4c019802054c7224c019ee6053c746436183964d341b08a0697db14a42c74be9846a08ec1178f9c97cf01044084be59e9a3d541168f4e978300046038c6526ae36125dfca5315ba2b3ca708abc976f169c03e4b9f9b563b221b0c36114a527be4f781ca971b12042cf4b6980f2303a35bd2db049a1adc7414b4383e21a94140486184b21cfc43044d989b23ab214bc44720be0a5c6f04b0b8d5a2f9a57ac4091ecd116638c84588cd70884335864c95a735343984883910618b234cc6b305b64c7436a86510a0a1a62112c2250c9d2b06172911a8a1b115c286468585d21a12555c51f24d12a763808c2e945b1c0c37f8a2c94eb1dcc5414a6d85b6537233bc76f1505103620686769497106463e4a4398261cbc1bd8c5c85fb125c9cc426f84de0bf40f24a3b9b8612b47d649df8de6277a3fccb6909f910b62368f290859174e2e987f91f0910362068ff9082e3f9a4f8c8771e4e071c7594937810224da008c23300211bbe37795f70001277e5c183a893730494094837e93432e342eb410b821639ba4ccc6f10dde30424a1c42527950806adc8201164923f60358af486db0db445481b91c2119d633a82611475236e1268da891a7033c11d827886db06f4454427984f232ec1b644ff9662510224dc4ff2926199c24d48ad81d2422a2e9c7f90ba522a672d8f41036e3c22369d14521624e62208c6b10da51036208840d1fc11b8e45481a70dc522a67a081b11c451fe63fc8d9f1d8606d475d4877837607047664871820a0d340a047f9834e068c78447cb834a068c703477199d237f23b2c9e10bbe272a3a8ce5b1e1206ac7c244c9a7be1322303c60714d91b7e5858b470bf22c6235fcb431c7a3e0a355c6a12b0d191e51585df141d181e75085430a8a3a7a141c2831d35174e79781b91da916ee3768354899f1afc6ab90ef09a2099c1318a42899356e428144658a561562207c0e51c6d0d7e38086ff0e0628820fcc1f9064508e63548f1e843b09a410e4017881e005c37786f10dd23044345875d08ca2b3420780170dde1bc43748c110d161d741af8001047234dc69e85431ff911c66d9891a88cb0004219861d159e2b6c4ef8ac3089e177466686071b1d113e56a8c091585103e5e680178eb6005a1b9ca8315aa281c4b389c282671cfc09941fd85de0dd4a9a91de83f7175c2e9849d0c1d005e00b8b9303f616ec0fe81fb099e37543e380170e8a103c22789eb0d5209641ed8647202a28d41fa82ef06ea477c1b9956728060d5c3368d22889f1dbc207cdd5168a2db422785fb205d1016134909c83fb07ec2dd840503fa07ec00b84650ede533c5a383db09922c642fc901707ea4c24238840f16cd13263a28c5f166a392478d446583f60f6c20284cf03fa005c5a28b6d13d217ec12c8d3f20562eac134909d15fe1aac36f8b1718be43dc59986ad0a86114480f440583f616ec0fd8017099e113c3b784051bce2ed475a440583f607f426783db002e113c3b789eb0c1e1d142e5817f08ca0fd43fc8b4709923c6c59a8559080a44dc9fe8f7d1d9615a47bd44c9893a1d1428986b1099255ec25f8aa4880b4afc51a914b080a11145b044658c1e3de423293fd03163bf4a878ddb03562c042578e4f09e24042232d0131d3a15642a28b34889f2db41ee89e90c1e17a4227816d08ca45fc89188dd0ee208140e58b65044a2252227c60f093a379c0cf819d176a175c5db8b3327fa48ac57f85370d5a2d7c227843912ed11961ee816d172245fc89188dd0ee208140e58b6508ca2d8a267c0170eca2eac131828f14ea098c1fa82db115246020fec1fb1baa39ec00b84cf1baa1acc0fe8baa83f7005c3a881fb15ba2a0c56485fb205e133c3e589c283f72b6c5418e7b076e270c0fd8ac3204639ec56e8ac915060fa42fd91e314a60fd409890391e0e183c65a8d4b27451d4600b875110ee2b745648a8307d217ec438901707ea0b6c130918117560a3c454d23d29c521de00b87510bd21d94438c9c315061f2e56e87c707d209643e5911f25a2294c8f18a068f970fa4409912313ae23741028ad7112a2ef410889b88ecb133c00b475195b62a0c73d83b7138607ec5618df1204656248c287510c1e2efa3a8c37d06f617b23a6c67106f61cd233bcc531ecd17b628c807c8ad73c040d58e52899f1d14a99860e85c3098c01642ad8a56379c2e9428f8e8a43e20fec2db22c5005e0fe80170c16308c8174017851e07f400b82ad05c21f1c26784150ec9133e1708ac9159e2b7456d8ab51386426c2918711077e21cc3c18a0710b6236c2298ad7040a0f5ca6c42e193be30b41de8a9c855b0a3c0fe801716b21f1c1568a4d0c0e36347cd841515922b3c56e8adb156a2af484d85230e221d34439907711620f5c1729176855b1acc132874715562f048bb816d07ae0ab420a841305b63d92156c6b315922b3c56e88ad0d820b6c5d78ad6851f07f400b8b5911ce29343038f9b1b1a40bc20a8abd15922b3c56e8adb25d2123436287110a461d443a6887510e641dc45188b107ae09548d241fd851e07f44a1876f1a1907f614781fd002e) (q (ReplayFast.packedGroup 6 0x43400a872f0d9a04b402787e9001e012464f804b001a00fc00d800108664dc415294ed0b4638743b1804f0002187c4b28979129a24f422b84ab1acd0a960869371002a04b407a86568517106c6c4412d821a005439782510d9a003c07a868b0eba0a2c9b8812d02ca2f0c16b8ab9193e2c545668337170104b600084331c3a4e24570812c85171bc4192832302ca455200ac10d01ea003c00084330d1605ac395824f0eba0f049ae850301d600543d48b250ed22dc4152828b0252068c1ea8e150316341c75e8c6487ab000430e83d4854b187c227428b801e05ac28183c1021a093c07580150f5203d43b48bcf26ba05ac345875d0c3a210c475818b054a0a2a1e0c0f5021a1bc430e862307820ca414681a0878303d4007810d049e05ac00084330c26387400a87a9179e36cc0b5868b0eba1874421828b85160f02309cae1021a003c0b580010c3a140c1ea87a88a07003c395850a878305ac1ad82c7108624bc47d88e90c72288c48c428b91661a244c2410d81ea1bc408683c105160c8c397861d0c4628f2145c0f507820a2a227c99b12f10f06007868b0e561b42145d21d0d2a1a2c3ae872f266e0a7c1e0412d8002187450f9519141d043634586d1021a03d4345875d001e1cac98f828b0b4604b4686844f02524cda227c10f0d2a1bc43458323053e113a096c12d001d113e34986950c3a341c5e688bb02da246449788fb12ce23a21e0c61d140e2b6c56a879f13850a2e007861d0e564c7c2278000825b32541e08cee821b1a2c36880f5001e1bc4395931f064a4cdc9c48a0681eb000421980f50c26043407a800f02ca187c310820308da0eac349861d0d1644b409680eb0a361ea449c8503031a17a468381f2825b043407a800f02ca04b46d2818d127224c4475412d8c3e1884007820308da1fa408680f5032e0594096828b0e5609446f185ad1aa21d8c5d0893d17a51d8e64a8cb91a2a1d8c65947e9800211cc23d8d6681eb0434007820315c203d471886cd1c4903d6570800f04063894570800f040637bc345912d021a0a2c3958bcd12362df464a80f50ec7106c68a4213800210cc349939b28d201ac5e9410d8d161b440008433021a084c309c1971c29084e086800f02ca1a2c89686711786003c10181650b5a084c3098ad117a5184e0c68d06821b003c1018ae11bde16b40af8613000210cc70a818f0ace0432309c00f04062b846f7868b225a3c4c109ccef001e080c64a868b04261b441e0c0010c3e18842368d6f08e6011c00e871b006a1cac68a815321020cb44848cd723360cd461e4213992a107467740f58c26325468a8c071972300400e80f483e725944c2897512da0f0449e400f801e1cc2096cbd105622ab2095c231045e3372007c72d03e6003c0b1812d02560dd430f8623261a084c34a86cd057d04b63b1819f001e0c740f986e91332003c6b09525000210cc349868b0ec6134468381630e5a44b4426891b01be04b23b1c68b001e1ba44cc81970eba07cc0728d0702c61cb4129884d19321da43d889651d7a2862266ccfb150507ce007935d02c6000421986e90c3a1a2c30f86230c4207cc0c680fd02560c0c1ba930d133238743ae818b07aa2f34016891b00fe35f465c8ba51a7a335c25687e883e7003c00084330d261ba434581f3099a2664683819f063a35846958c9518ca1bbe0d18c3c83e7000421986e903e6324464589991c3a4d4464a41f3801e000421986e90c3a1a2c4cc8e1d1a0e44b448d8197193634f2007c9d5001e1bbc4ea800f0342187439686cd0d1644b431189350ec64cfc514891d03e6269451ecdb32c21269649a86950de21a2c194829f066e06045668609134a2592377c72d0d9a1a2c89686ef000210cc349861d031e13441ea8bcd1236361460385471c8a1a5434582a12c06276a514cbf91a6e03c461349d5801e31ec38d8c051782066c4ca80e51a0e00743778001006a10cc30f891b11ca3af42b3810d02ba28f44268a2913aa07cc05c856126b6557c5eb8c6293ab000401a89d5178e486c2a1915c980b1c6c6238000801f1bbc00084331af238746988763001e2e8457685430a9230123b1c6ef000218741ea8bcd0e361a2c0c787630eba03bc48d8c511b0934c6683800108663874377871b178234ae4ca891a993710542274c73803a322c06b8c72978f326c0004b81800210cc5c08d31172e2f1c0028d2a825703f43748999025531466288c06988f32445f59357188d34de38d80011a6e31445fc4a619c4e29846484bd1808e01045e84e458c3a188c99b83cd2c2135e6000847b08fa35e25ebc1a517ad31ee9bd9382801f1c6c0008d851afa301c0078ba496e30004219861d0c3e325463d961927f21d4c5b84e3d849a0c8a713c15702aa31da4fec1cb074a27f270cc1cb12ea194c4bc4e1180de4622703d17908c913de27b84f1276e1b52702c23f046208dc7d04dfd90161fb41694de7967e15626f0c7452141376e30692b70c1d37566ea81b9035a3c8a6eacec9034e3ada6e2c69d09d21b525fecbfd1b8a389c0db8ec89b8b06940d18e049b7f39347bb4dab9ed60cd47ac4da99b1a1c947fd4d8d8e461c847fa4cf3ac0e3da265dceb90356386265ac6d7250e1b5264dc47308fa35aa63ec6b12af51d2e350874a98bf08ec11a8fa8912f0ae444b4bfba8fa0b4a427c84f17f5) (ReplayFast.packedGroup 6 0x3c9a1b6c1a90366386a1b4c6e31f090cde241851085af1fe428042a5aa1e1b4a14dc16d06d90a364d088c484f330a426442758de61762109c1a910ed082e20e8e6683db12ec53c412d8e8a293a095c7190cbd04661f289b081eb0bd45ba40b9881635fa05ac0d503a1026604c8dca815704246b940898bf215d201fc2370231004623b8c66801f1c1414d400d80661e12005c479002100063458693000210cc006800b001e01b404485b315c200fc0c9818503221d7468384d115a1022613a800f979a02ac005808902d200fc006800108661a4c34585b315c204a40c98191270a2b34268800e8157002c0448169007e0034000868b0b662b84094819303224e143ae8acd015612c419b8b968157000421986930d160034044800b02d216cc570819109a2064c566875d02524e140f6824d1346283c4e58a8b2c3502264ca80ab011200fc5e686e91332002c00680010866187430f86211236129c70a8ccd030e11ac4fe80011b1630346358d7702a24ed2055cbcd0dd2266401f800b000210cc4d34089932a00fc5e686e91332002c006800108661bc430e8623123611c470a961126960654846938913dd00fe01f8089001605a44c94089801605a4006861d0c3e268c2d98cef26922b8468a8193030a064469e812d18ca234c5d2403f80160004219803f1c3a38540c88187032a02ac05a403f8dd22664006861d0c3e0b5c6c2800b000202240c98185032231945d28083017200fc6be40b99a7a0034366934b231233bc096822b019e09e201fc47d007d02266c28c0702a202e45d2800d0002361423e86e9133202246b240ab801a1b349a59189123e093405540b9980e3614000854700164ef43748999001a52a205acd850002301c2a38d93086638543748999001a187431195cd051a1c848938b36811312b46be86cd2696462448f8cef1a2a08ac0678419078100fe25680d1283245b4288400b801a187c005804d009e384401f961912f100fe005800d0c3a187c70c800d001638440258049188a06ac5f1401d983e1df2005c00d000210cc30e868b0c4602d401f800b1b66159c59c808915c200748d385b317d607b4a4d816b0a923274672934326422882044c1652875007600580b5094e00fc006861d0c3e2b844fe800d00022b848d385b303da057c6068c45035e243c6ca932f1aed002e04480b9007e002c00e8ae102522f34328800107aa12c45c480f5159a4e1400740f595c2084c5e9818d09e22e1c0d48ba68173002c328850a8113188c310803f001600745708121005a04a45e68651032e02a4566800f8c461874106868b0eba0cdc00793d8803b003430e861f13f9002e01f80b50002188c31080890a7a2b840058c9d003a0484094802d00fe02e45d484b101421e5c3ce916b103a206c3e080f5003a00340e585e70ee6074207ac00100ca051c21d8c45084256a46bb40b98c46188405c802c8017003405a808915c2002c3da803f134604ac28d89951676418c686400b816a022457081650a7a00fc00680010d2a1874345861f0c46188407a8c9d1916268c09581ed186211ec2558c73269208ac1268c7118ee31b40228121005a01fc1058b89148e0a84005925706d22732105c197015221e44e540f595c214f400084330c3e188c310801d054a4da46c184ab024204a4016807f01722ea45fa93f30842211c6bb94750a1102e6345819701521d742818d42811300fc05a800d0b56461c8d381ed0112360c28d90631a55022600680010956359201fc0b5001a00042198c95071214f4570803f094e38543da931b18ca1bbc2b080010afe56a42c58d8f1ade02249df84df17b500fe00680b507122b8422787b502ca02e46c986230c420484094802d0c2603d403c851b132a00fa07ac00108661874311820b14ee449c07a46138d16065c054875d1a7a140e5668336889f02d41c48ae102ca02e428543d5801a072c30e861f15f2194c57d40b9992a00740068001006a187430f89a3025607b46779349186208ac68a932919ae054c0228811000211cc23d8d6f1afa4cbc05c95a91c3d0f0666b804519de000401a8810871302d4006861d0c3e469c0f682d793fa364a0f6c00d231102d6006861f0dd2266430e89fd016a1ba44cc8001006a1874345861f1b2632746c5801d08fa150c0aa8b2d12ba2f3459489951666246c23885df255e07b43c689610bde15846bb88bf1b2907b630e8623045607b41048cbc816b1ba44cc800d000210cc30f862105ae129c70e8ccd0d9a4d2c48f846b14c202d40e583a5165e2c241c4842112c2115c00e930f19210e266b587251a090b5e3748999001a4d2c4ca81cb1e2636143928d14854b00344d64275801a3844027804b0c3a187c3d889651c32224a095c00d2c3d04360758b98816b04ac65f823b198100fe9dc87c6802b0edc05a400d802a23f40064015821a0a94006803f02d200543d4872f0d161d741c440ab9a7a33bc68a8cd71972301c632827501550a96006801501d21a2c0b3884d10721b4200ac015001a57d44ad850a825b34f468a840b19dd043601f8203001a064c570941a807f00fc39640f58d2a187434582a12c06278a01fc00d002a19e439840158e6257d400680e702ce3c5a007c001194e18ac6a1400d802a043407a86f10c3a188c39786cd025a00341928323051a26f409483d4801b)))) (q (q (ReplayFast.packedGroup 6 0x3c4ae44a298902055c3c44a23863e0902510c045220d22d69d288b52789287e9fe8ad91ac228662bd88ea93df03eca2749db8aa2184a33ac4f101250a7614e8d570ce9274e2bd865e8a1312bc284956f022d258692a943e92bf13b48a2495d95b24ff44acc3430af6184a4a7c86d0d5a50e2499ccc70dea48aa479c253164923461e3958a91471aa44e947ff9d9a106c77947f98bc246e21afc6a706be1d523e4c70513f91c7e77f8dad1e0515c62268606867b0cf438f85708c7318e45a547bb9c3e1d4c77747b183960e961d2825a8f2b3d5c71d81ab1db91d2616d82610e861bd489787670daa21e427482bf045200ac0118c0f01621292292ca5701ce4852279c6d5225e1d9c3a184f311d10f561df85b6879f18e40a042a18a521fe212dc2a1152e1e5459983d5143e2b0c12d83b90792276a12dc3d5143e0a8454b879516660f2c12d8707295d096e3ca8b330e92096c59786e5129d096e1ea8a1f05422a5c3ca8b332b02298c561835d0e922cd41f5871305ce09acade8b290bea1cec1e7895912ba185c36091bf040a149429388d911ae1fd44eb9231062223cc19e81d524c21e943bb84911146096c50c479592661d2615090e5152d0f561508a97078a2b0c59982a1152e1dbc46842a194422b0c1d882a10f2a2cd451e87430e920e2c1e783d527721d9c8979599161217a4594848d02e601d457694a90d621ec462b88b32b16298c4ed82ed1bb21b0c3ff8b2e87ab2884150874912c2287c1ea8a632952100e8fa92bb23c50f565918ac307b628841d882a10f2a2cd451e874312c2287c4af832d05da1c6409889ef0ece30942f481191652100c28e827f0dea276c4908813102e275c3dd85d7067a05b420d83d48807257c5108ac327522f24596871905da0a8451e873f0f92550c26e8d1113b50a865118a2114524ea43338b2f0f2a2cd43b385e914c60bb45618a3d0e86258450f873f0806290c18a831b0c260a8428e89db235a204c4904a4396122cbc39882030d2611bc591941b0262115c768841b1de928f64af86f70dfe072c5e48b2c94531e544598b34944728843a494a90e5a1cbc10194228f2b1e54510cb3312c24ddc50f4961a8ee2b0c599876f166a22cc5998ac30ede2cd44af94a917922cb41818a9d075a0ba4531835d1442204c3fa92310b6e079c4ed82a18d661d9c2f4846305b609845368403054225849934a2196662b0c3b78b35295244bc1eb87670bd2480c96889db05b61acca6e8403175e305c0b9851b0f0a2ca250cd18313b51db66ed94ac88072b0ca518ac307b60ec44af93a917924ee443e8b2d16462ca437f8403118628622b7d07902e60f6c2b7876c94332b0c3a483cf0eaa1dbca548c55166a44bc23186b1123a124c4744a0d93de3c0a332c665229e15f439649b9a8ee2db2430cd811892249433889b88b731b0c30b848d0e7e1aa412c8dd910c24b8c46185b914192826331864d0482511a4f7c141020a27ba501c3e90bea2f724fec6170e2a2aac46344038a461db2105c20b13fa100c2038f5a93fb082c7b584191ebd174e344838085c3342c0bd903b04ce0b821b4cc53057d084e2e98369042527c647486d493df2b64976832493db1854383812a93ab574454383bb1405274e1de8a26939b29b44dec6f5198e35a24d8c3c3231926b63868eec8bcb05cc38082e9076a1d5439b88c30d0e17924d3cb770d3926966278204934708ec588836e93431cc418a87b2933719442f3499981be431236dc1730db500060008de0912f000444b44f7800213da4cac001251d264e00093c892c300046e449398002371235bc0010d6d24d600089ec92630004521492f80024aca48fc00127d1243e0008cc4880b0004202490980022e72143c001050d0a3e000828e91f70004a5d48eb80024b4a141c001050523a60008ebe91a70004a01428580020a12462c00114f918de0008636917f000495548bb8002377a144c001051122d600092b49127000465b408d8002023204ac001012921e60008c1a90ef000463f486d8002274a433c00117a92176000886c90970004433483980024f02049c0010125206e000925a8ff30004849403b800200ea02bc00100ad1fa60008d868f670004a9b47b180023ee23d4c00121e91aee00086ba8f3f00045d9479d800251e23c2c00118711dc600090f68ec7000484e46f5800252f2378c00121551bbe00094968dd30004a4f46e38002519a369c00128bd1a7600091748d3700049f7469580024eda349c00127c51a2e00092628d1300049fd465f80024f5a32bc00123a9194e00092d48c7300049544623800249aa175c00105d512f600084bc8c43000445a40ff800203fa30fc00121751876000869c8c27000437a4467800214a43a38c4908ce057476345e78112217446343d38ede0f4a2ecc6b125ed168634387368b1740dc78484810b4231bc930450380021a4434d85028aeb050409f802100ee03022b3c4450411142e425944a8a0713dc27e44e589ca2b2a268d3fd007113266c68da9205912b61f18a8488e333d42a38976889f1c0c37f8a08887733aca6444218ee245ca205c00101ba325a1eac3df20c90f061f183eb14b1084e2e9821313e2367c75d4389848e316a1b6c7b31d1d0da60da89f0837b0da40de81c1036a072470941bd86d21b8c79781bd1c690da61b4836d1c1a) (q (ReplayFast.packedGroup 6 0x373c2324883954e23fc2bc88b31106188461a8767225e1b842958743094e30ec8a5855d0b5204842bb8301247a0f6433a8a83156e242a441d5990dc214ac3a18129257e1574676843311fe16a4310827f05e6504425c8ee516c615dc58e8aa3120619444414903825214ac39786d7126251bc42f48838d4e2a3c54c8aa1118e1bfc44148ff94ea072a47ec0971a1523e642d8572885f009401080a9085d23c638290b90a9523be0c092008e932d8c333838d0e5e15f460e907b06fa2c92334c6b3263a19c433387488c9b314c33c90bc844319a4110864c91db057c36d41f9888a00b200cc01903f1008e00c802285c3006417048e18032269a086c0190219237e00c8ad28cf3006433c48b78032379a458c019176d21ee00c89de851b006414648738032569a42fc0191a99005e00c80168bdb00642f644cf8032133a2bbc0190aed19be00c866e909b006461b4275803209d2420c019183104b600c812c860f0064183479b803222da3a9c0191bed1c5e00c879a8db7006453b46cf8032256a361c01910991ade00c8a128c5f0064ae7460780322f2a13fc01904fd17e600c901a8bd7006442f45e380322e4a2bcc0191791143600c8bba8a0b00645dc4501803232ba274c0191769138e00c8bb089c300645d544c180322e6a25ec019278512e600c8b90888f00645c7442f80322e12182c019170509c600c827085fb00645bf42cb803248b214bc01916f5080e00c8b7681eb006407a41f380322dca0f5c01916b902de00c88f880fb00645ab407380322d22037c019167d01b600c88de805b0064016406b803201f2027c6b10ec610bc30e404d809a328c6d5404d973e3b32025c4930e8642d482f829725921ada024c1c31d85007e0d78e2a803351dc00c401ba1c24c0200cc8ff0032006c4c685930596007c025954f12f2185ca3b8985009a259438a804916d624f4a5285ef10ea21cc26e804f191a2a5a027c9650a46261439e85b512ea07cc37f862f075622c40f382e5060a5764481404b8b2619440f54049aa9e25e438a850500d6146c4a6848d0bd60124286401faa9e164c026806b28ee007c28d896d13664af46858763257e05b412a8979130a25344b2891912060ba41da8397102a448446380498ca21b6a00dc0190036263402594772a9e14f4026850500d6013c02488e112f225b44c289b513661d4c28d894d12ca129c95e8d0b00e61b0c22b87150bf2178c48c816d12ea21ec897862107ae0b941c9881510262104890885b09c612e44638573016e19540978a20809716d4025947715a1012eaa78979009a14148568985040613845b5894c8037006400d898d28ee013c024804b2a9e01b44cb896f136a26cc4a8896908ae3c4409888b3122501b6026806b00da007c28d406d809a144c039896d12ea4af43b186ff0d42246412a912f00da18841eb83b1158101b64d9954f009e012402588fd129a25e449184571cc63c440d58f90803f1b844b6401b8032006c4c6804d003e51dc4c28a97094e01ac28d806d00de1d9c27491670d5a23c200fc01f127a01b4035806f22ce01ce22384b7152d007e38b84c080370064026801b003e01cc17e84bd098351dc49f44bdaa9e013428290ad132e13845b5895085fb0bf49dc88ec85fb2bc4856896880e701cc101ca97120e2592039c04d0a0a15e4aa7894d09c225e200fc505009e251c8568c2d0a26241c5b1897912ae13844b5401b803226342539477153a241c31285b50ece17a44c2896503e6426c439885b13ea24441f786cf1cf500663d8804d00d6013c024801f0032146ca3b898d136a1d9c2f48985096e013c5b1897912da24f44ba850104b5006600f898d215a01343a1954f0ece12dc28985e9003212f4058825511fa253400d896d136637bc4c2897912ca096c49688ef08ae0ef4039818f0316181a00dc985091a25e411c8ee710ea416412d40198ece44bc9cc82fd07e223f400d8019040613040c1819a89831d0c00d801900de549436787310cbe35b4260842e840701b400d80190b5a080c260cdcd033d007e026801f089211340f684c1131a23c63a1912f11d25012476c06b009a146c38bd0ad13091b6eaa790b50e5a38622bccb6b12790136476804d225e15e2026c8ed009a2a5a16bc5df0db501364788b0b2a9e23b416b8979125a25d437f86c30c2e013402483f114da0da415588b3123223bc48883b104b246a438b82ed102a16e44c0896d0ec624f2367c04d00962a1a16bc2d71299140621c804f009a177444f903d0c823f4216bc501155651dc4788049009e13f424e82d70cda2dac3678605125a26140f983b121ca2462555d477153b261454bc1cb0ee624b2280c04f009217a4280894c9517178412d42cb8a520b2a543c37519a101ce0278049009601ca542c19f2412068253ece2d036606bc7054a638cc61932520c77314a507e65cd86128047008c5cd8d4d03f1275693d95c686ff059c1bf49ab93aa2abc1d68ae69213275452044d189a20672344c6890e6113ce35887670e861824736851309e624223a0c6ad1355140e3a08ccd0dc6144c22a93110a0529867c58e6103563c3a52bc153149f034c10f4331a3220cc41a68ad8812b025406043318a520cc24d0c2031341291e3538dae8853040c8c543198c6a0c6448786e90851274e07d89d30279290e23b93aa947b) (ReplayFast.packedGroup 6 0x33e40a7814917ee2b64612405598ae01545fb8145184a054469a80a100b72de431c40558142017402d805516f2186c30c81911a762e540418ad9184a052c07c8d350eee1e4c9f386431a4904de30d86150371028602e80630c36185c19681371a6a05440a5815717ee309467c818501f60d0c1a48c571986085c3ed916b014106e6181831f061902865bc81911a762e5404180a127ce129c69286e922b6197a09bc32d00b60154031861b0c32185c09b8c25028a2fdc0dc8cc3042e1f6c0c28332837304dc612814919f205145fb83451a3e06140dc8c568667315c07c877901060c4e0c88b94861f061462b430d83ee329209bc32d00b60154031861b0c32185c09b8bc5061a03bc08180fb18ae2fdc043814f0ef233e43ed8349042e330a186c32d00ca018c5bc861b0c32185c97984d30ac215ec69488eb08ba20cc3ef8217061d04de032806316f2186430b80db026e4bcc26985610af634a4475845d10661f7c186830f99860d241a78cf90076053c5fb413780ca018c0a1861b0c32185c0148021026e03ec0608bf709aa053c67c8349198608543f0883508b634a447984fe861b186c30b821485ab2b242fd8adc850322a410cc219037e06ec70442199c36071475d420d8e8e16ec2a041ef87c60f6c1ef8aa9240229c20f4cadd07d20fac541920114a50166294805883af11ac975417783fe01aa0b8c2d528fa31d20b7d13f1aba2fb2089c54524c1027e29c802c806f189401b81130a0600dc08988e7166a28d45b68aa90d42027a099c2db04c24502089cb3503ae14843128a39006e129c2da8b0f02ee51dc0998a1b12aa254c590817302e205bc3508a9511a227641df91af03e2017c1e888cb1192230c21b84350fce1fd443785bf0d0e2d0c64495eb014208f43cb878b0ef6044c0f44133a8ee2cd40eb85b5161e00dc83f8783119a04ca0ebc5dd137105de59a803728ee28d42da8b0f23a21e0c466862514722db43508755235e0ed455488d113d504ce51a813303ae23440bb867d15cd05de8d7817683af26ac48441778776271a099cac716d90446900945b02da0eac39b409f8bba1792042c839139209ac90083ed093205e4647802c806f2cd486a8111010a027c51a85210bb61c1c21c80370266454c2a54133878e09942ed848b10aa1acc6bd4085810a2aa204fc085022200dc51a8a8d0266027c315862723062c1c09982650e8e1c1c55d83bb0eaa23243fa923114ba0bdc889816d0e6e121c47d41338bba05da04fc085151a044451a8707013e214c46481d7230604cc58341d78d420f24583409f8e0e460c58386a1013e18c443f88c902671d541dd8aba813f1484383854d061a0f1c3128451203902160888037146a1c1c2da81330c52075c461808515de460c5838af7076a1d52042c1d71186214441b8037026618ac51a81ef0c5200cc174811104e61c1c312848b041a2cd429085db23fa27fc2e2854b096a0344186848504321e1c8b59373013e0214a944219a306267a0ebcb35160221bcac2401380264de2099c133022228d444281d7240e2cd2106c5df076a0d7a0ebcaef02ea05de8c18b0682eb0ba41da88a6826728d4088813310de561459a41338b6a2bbc8c18b070d422bdc2f24111806e28d438386150e7a083459a8521077225144a089cf151a1a940f882e9076609641e58133191257ac140823d02220e0c05081130f2e0c4c4b387dd0fee1fc40ba84dd20f21e4431892d1086a1dec3c78339043104ce1d982e903e2148432887070fca1fd4099830f06b61c743978b04822309641d982e903e21a9429087070f161df43cb87d90856044424882810fca1f8c43f87f5026641e4187839725a205dc19982190c62075c21a8776843318fc10c449187060282215c25907660ba40f886a50e0e259c41f817701410f2e2908659090a11fc32a8b0511e22c0c2ee86e5160d0e0e1d9808309220e0a1dcc20d166a28d44f58aa907660ffc56e420d9602096c56e89eb0bb610e4351848b146a1c1c312842b03e201441dc89f313f22234447816d013a20f43fd84b5246208349008a7a841b0f2c953820d147629c465682ea884717bcaf74257878e530201bcb35006e2c0202fce71235d00de2908a350e0e185439e848b0872176c35189fb113e412c02f8037110a2234240886f10ae53d44ff85c5010604444c5825710d217bc07b425781a200bc41887990a1e027c26d84d7114a108c12b80128b8b14842ed843913fe05442a543ff84b20ba421c8051120a222c44283ff244d0e0e290825905d2259c1cb8815102e13743c183830a92171234cc52f05fe184a2c7c4930f51160e2fb846f05f20bec3a944898cce23d41b4408991fe1d9c2f4912f11661d0c2538089153256649dc8a9f091215e448344898b1e160a044c8ff0af223fc3b388b315062924550887510fa2a3c24486b504b610e43829477154e178434c89bb077a433c21588c91402216c3a48089154521d655088b314922a0c3b385e9094e2a7c29189ed14024ddc6498aa721321bfc8da887507560ef426e8d111375241e5508bf304b5240e28b885e8ccb181c28b80bd1806346c1b4458f8cca168c198c3310cad160e2948c490b46195c42e858f0b06357418b939c91ff23fc441d477154d1d5e9fe919b1522156235ac52b0e86129c441875b26ee22cc3ab86b5031a))) (q (ReplayFast.packedGroup 6 0x31e40d98d3f16f22172004c03b198600240ae83471a3e018c6928029045608bc66f82cb01ce03740a78c78805303ec5fb80310012057401d8cc3008a00a469a832d00aa186c30c8617042e1f843ec87df106a051c125815719be06e46978481252e1e245ca80c301962c945e28d29247a135422d41b981d61da20abc009028e092c196861b0c2e00ec66182170fb203ec5fb8031068e347c02280291a6a0154a508d2f17461da463c80df029f06c45e24147865a186c30b803b1986085c3ed87cf00c63494004815d005234d430a8ca51dc609cc0a38481090a34bc6a0844704a6337c67382771729051e196861b0c2e00ec66182170c2a002407d87e111421f7c5fb803100c634940ae8045005234d402a878901861c5c6a087210cb903ee0318d2500120d0c01d8cc3065a2de430d86170c2a03ec3748d6125160c0c652822d2495018e004803b198600a469a832d0c36186430b861508fa053c5fb80fb00c608b4652928b0a7a051c21f414f805234d423e803b19860cb430d861700ba051e41487df0435002601d8cc3005234d4196861b0c2e33e411882170fb6207c0a38bf700123494052c47d00b9002667c803b198608c4196861b0c2e085c3ed87cf028e2fdc0a68ca523ca00a469a87e11142022c6a087a722d601546258635291e09cc015844d279614f425380b1022e2e5400480a4829b186c30a830b03ed051e0148d3519f20cb430d86170076330c11882170fc222840458d410fb21efc3ed916b16f205640318d25028e35842a9892f1a3e053463c81850322315c5ca802f029e09441268cdf0fd632920a7c32d0c36185c01d8cc30462085c3ef8045005234d40358ba3018628a4697414d80aa100463a81d119be030c12882ca828f0c645f84063865a186c30b803b1986085c3ed881f005234d430c8615007f11f421f85431a7500ee5bc834f007600fc0ac86130a52234a01fc03b06a2347c1a48cf9069e00a469a832d00aa2fdc8f28063100e227401f8d250116350412395b7194a0c2c1b588c10802337c63c815b01ce01aa045c6170c2a1c9c11f84850cb900fe0148349069e00ec8f28063105e2fdc29e8cf91a6a2de430c86170c2a10cc23e843f105220ac3ea87af007e32946db8613187e14ac3248d2908ba116c2b184d50c1234fa031cbf70a7a33e45bc86150f4e1f3c01f8ca503b2184c037852917ee34d469d921918ae25cc04581a080bb186430a8547087d00ee3d883490e6200a60af803b00520174661834919f2479411f8237047635046528cdf18620b64120405d805201745bc823100c6256467c4063846208cc67c94211a8100a6014805d02be16b2014c029065a186c30b80631986085c3f08835007618642b0857f0b0234fc694941508c234bc26a84df178a48f44cc819880530cb430d861700c6330c10b87e1106a2de430c80290ac215fc2c08d3f1a5250542308d2f09aa137c0498bc480530cb430d861700c6330c10b87db0f4e011402e803b17ee00c40af8b790c3225cc62b80f30ef2021c0418bc5172a53ac69d830d00520bec2a48d25089216bc69084bf06ed041e12180b681431604694804700aa052c23c943280c70d3c02e8b790c26057c031405d80762fdc1968b790c36185c29e805d18f202842a7881b125e33e48f28d1f029e1004667830b194a041c10b81b9198656dc6a041078fb61e9c0478c5727a206d469f40a180ba31e429e803b17ee0cb430d86170c2a34940a381070692330c0a682170fb61e9c40f94b3101a03bc050410799f23494083814f00ba31e429e832d16f2186c30b892f1a3e10040ab815f00aa18543ed87d9103e2014406836f1a521c6c153414f96f208c40a74107820e15eca75414d8466366c6a041478a7a00ec5fb832d00aa186c30c86170c2a0c0c8f28349198604743d287ab0fb2209c10b8067087d017601d8b79028e47d402e41478a7a00ec5fb832d00aa2de430d8615029a35043678cdf063e20ac0328d250a9e051c40d892f194a317c67c8d1f061607dca7988c0863f05346a0853d00762fdc5bc86150f5e1f5c1868c5712e615ec18f8d25028e206c652803f19f10c7e08184d31a5225cc2b086190c2e0194239897a829b053429e803b17ee06e46928065104220ac3d7830d105a315c0a58972861b015492941b9865a2de430d86170a9e206c67c823f02af085c0a7ccc3069e184a0a6c53d00762fdc02a8b790c2a1f6c3f087a70f9e207c41a80651a4a153c40d8cf9007e32940a38d41029625cc9298c568297186430b85610b0234a423c845c828f1b3ca478c4b049a00ac0ed84bd1cd64f2a09bc22f0466337c3678d4080cb057c30c8615087e3554406847f1a5e34a46a080e90b02181c8bc403b8076019202ec84b22f100ee02e8cf902be2de41158231046e330c652803b121e01ac2a8857b20f5019607d832d16f2186c30b861500ca358429e85551a4a00ec66182170fb6207c40680a189a634a201dc34f007501960af8b7911d604a4031c57b0b5901765bc895c80ab2de430d861700c6015463c814d02aa054c0a38bf71a6a33e4612805d065a0d0c1a4803b1986492409b405d80aa31e40a38c25029a2fdc07d815319f2055469a806502862de430c86170c2a16544e993130ac214f42aa8d292852349202ac0a100aa10a46128145030a2fda02ac0a100aa) (q (ReplayFast.packedGroup 6 0x8430c86150052355201ac021006a186430a80631a8211fc21e808b18f2023c67c809d0012309402180550c2e18540868cdf047a034c03488a10cb5023e0458c790c32185401080631a8211fc21e8165006a00246128617047e032466f808f1a5e03ac36d8d630492330c65287231d5e197445087e08117185430c802100c6350423f843d0322028a031c165004200d430c861500c610fc29e80a11a5e111c66f80a519f2032463c80e9011503260048c250086015452740a5814234bc30c86150042018c21e81650d860394051cd3b09622e52050c6150c320084031808f08790276697808f895634ea045c6070b65018e0b2861b0c2a019c23d84731a5e34a42238cdf00ba31e402d80e90fb62d443e78ca503ea09dc189405d801230940d181ab035e315c5e294951a7d008601a8009184a20a441087df004231e402e806708fa11ec23f84731a6a34bc6a08d2900c62fdc03080df00cb06ac5e2406380123094021861b0c3203c43bb81ab00fe1fbc5e240618012309430d861702ca1adc6188cf915fa330a02ec02118f220ac01a803b801230940218055035606b45e28d1f0566337c0698069045e0aec6614021904200d4010803b1a6a151c00e8bf6807720a43ef805b103a1e5c4158821006a0024612804300aa186c30c803b1a5e502c06180e701b603840348cdf178a2e5409b823b046a028c0408cc319f232941398777144603c45fb403b82d220a43ef805b004214f4410882d1102002461286170c2a03a403585b3283608ac38d85610cba344c6a0803b1a51016e0048c250c2e11f423d847f08e634d46978d411a5205a4074803b986219e45a88cc319f23abc652402190561ebc0048c25004249845fb4021904200d400ec009184a010c30d8619032206145ca8c57010603e43bb40098012028400480210852315c079801d1a4a015430b920f0ac200ec4178d131a52160469a854724ee029201dc021003a349440f80a51a6a0194014c5491a75008663c8009004234d49d2889118ae06a469f402180122b645fb801d1a4a015423e854700ba207c41588650f5e166404785611a96315a00ec009003a462c082920f16f214d4309401d8052337c02a8c79003a1f141bc401d803a34bc0048619104a00848cd88910ac2160469f94151a510086412800915b22fdc63c8031003a34bc0148cdf00aa186430b8d3509020084694806108ba33e42b092ec804300746978d35090220c4010800915b200a466f803b0ac2451426a88bc807734d45fb8c5700674eb469d402180122b645fb80310052337c00e8d2f01ae0154214911d274a352c63c8cf91a6a158411d8481016e21ac43487d511020d64882814d011634a40228ca51a82330c0ec9426803b007469a800900b500760148cdf001201540318c7901a600840198ad917ee00ec0ae8cf90476105c00e84c300c234a4197853d01ba4f34652848512863502030c0d3008e11dc10f401d8052337c0318021006600ec0ae8cf9047631e4069805516f201845e2809d1a52011c00e85630cea34fa04ec061178a018c0048ad91a121fba030cb950052337c0318021006600ec0ae8cf9047631e40048ad901a60154020809d0282158400e8d29084a4944030401d8c32185c23b801c8077002456c806b20a603940cc4033806200bc5fb8b9502b203940354021845601ec03c806318f200a466f80090c3618648298139027e2b6462b802101de04142b08bf7006600c467c8717166235046618485008a00ec5f78bc5010e1dda031c02919be002402a861b0c32056c5d1842901d208ac62b920f23162b642b0802101de04145fb8031006633e438b8b311a82330c242804500762f1406480871b2100ee30d87ef08be34a2019cbf70c2e18540198d41049a30c465280cb198500ce010856116f2186430b84850116226c416845d0f3e34a2014c009005200ec67c803318f2056c5d18447045609246a08ca500c634d4045889d0f9e0534050cad917ed018e0048063233500ce0048033039a028206ec237029a491ca4340a18b2a352c0ce4033805200ec67c8063006634d2031c0eb02be23b42238d63045609246a08cc300c6329201dc24f037100ce01480330ac200ec05b84851a82111c09a80a0816f015407b40a186b62fdc014800916f2186c30a84771a5233542128d3f0c660284652830b249a14f40d981ed0d2a2f12050c4250c6a4f2c25d8282807700a4435888101161b346a040338ac203ac02a815910e6111c0358d6319f235041158249198632940318d350e4e1214285808a805300a467c803b006602842b08c791a5e34d424080d51a6a31e402a80f715263b82050c03b18f202845e280b70206069462b40b780120502050c009007631e41598d1f0282040c0d38c56813b0274a184033807631e40148cf91a5e00245bc815f006635046f18bc5117e15fc030c1b31a7d00ce0af80d50012015430d8619047e120c0198ca5049201ac62680e3178a2e54020802f252e0204050877701de04f2019c23f001200cc0508ce10b2a315c5fb8061029900ee0148cf90012185c30a803b1a6a1b3c05b81071a8230441248cc3194a018c2ca8bf701970c2c93f40638066185c30a814b01421454419403b81ce056c0148cf90c36185c6b1806b198608ac1288d410116499c44d4029849e1da406e8bc501ce) (ReplayFast.packedGroup 6 0xcd480740e39012068206ec26513ed03564ed94ec81a745cc6748deb035e1082068c1632a3d032e3a1861c800305ec0c08a450001032639d87130d96420a05bc40715e902a603b8079123619bc2f690fc814f03fc2cd40a587ce2692051c4690c9d0286664860b0b9623aa04ec6150e060ba439f851f0f2205d2047c53708610236353848b05ad022e2a4825a810f02c4267408385ea213203fc3cd085d01a63a3869880cf18dc10740658dda0232030cc150cda1cba02ec5a900d5016e36f875080ab182c109403b981200ea021c52906a500fe38c833e80773f346048f07066a3ffa01ac68b030500ce25780cd27e6211c28840239162164443385330046080a012cad911d63582010c5e113d1007634a86d0801300ac2b34005800a00ec5fb80211a6a007402e8c791a7615140048b95030e00d462b4009804234d401d8bf71a761514002805d18f203a400e8009184a03c401f804300aa186c30c86170226004c3d2807f010220b45e287ef00660302010c021004a2f140028b79012500860028025178a037c0108d290012309430d86190c2e13542788d3f0ada118441987df035e071c63c8d1f02d20aec03595c3198500960108d29004a2e540048c2500762fdc078803f000a010c30d86190c2e02043bf87790fbe20bc02d84d508c201a422d805d026235040338c79042e05a40748c311985016e0028009184a00fc01d8bf701e200945ca80430c32186c040877b0f2e017463c8a8127c100860048c25000a0084692842527ba34fc02d80211a4a109400293dd1a7e01840048c250376266462b40618012309400284ef00b707145e240258012309401d8bf701e20084692800500aa2de426180e5004a14f40328561190e13544a780a90d66045c03087a51a8220b40348d292b72016c31d40698c32185c23c845a80cb009429e800501ca008469284c30012309401d8bf701e201545bc86190c2e321c26a894f0152045c03087a500ba20b463c846102d208046944025800a00846928bff004a01842618451288a1ae40f68b79051218ea030c00500423494a22827301ca00ec5fb8009184a2de44b18ca500c21f4c3d58115061633e4031c16b0d85018601d8bf70c36185477192ad19862cac67c403b800a00ec1878005001230945bc81bb036e34fc33a8bc4803b158400e405b81ca130c212914528e2139c144886c803b00140108d2500120074612403f800a00c40178bf7172a064401dc05d18f100762b285691a7e257c69440059a7600fc01d800518f2002461281ad1a3e0acc66f801d1a6a008469281af1a7e221c02d8b951a5e0154257806117ee155407e94ed06f22de43e0916b014e243c6524061800a31e45ca8d2f095e03540108d250012309402a841d016a1f043e2916b0f4e20c427c80a7022a0cdc1398ca50606312c6a0405b807600fc697800518f203540108d25001230940218b79031603645fb81ad035e48f468f8d3f05760acc25f8897273e330c66f8e370d7234a4117845108ea14f451e403f800a31e40048065184900ee0028c79001230940d18c5680530ac414c40058042349400e8d351a5e0024612804300aa186c30c8169000a315c07c8029172a00bc06880830ef21ddc3d28793007e2f1406d806b045600ec3c38bf708ea505c9298ccb1a5100fe00481b7184900ee30c861b001230940028c5701f200a45ca802f0086020c3bc87db1a5e034400e8d3500aa01e4115878700c2120c6a04029805206445fb4029803a34d40048c25000a315c07c804300aa186c30c8031005214f40098087281e2f1201ac009184a010c02a861b01f200c430c8013010e2f1408b87a5105a01fc30b81bb1a7e0f64a1a803389aa118469440298042349469d8005005229e4228915b0eb2175c48d40298042349400e8d351a7612f400281690c2e131ca0d85b3256e1d7433588e4800b00fc00e8d35000a34ec29e8009184a06145fb80f102d234bc02180550c36185c0688961022e2f143d280db0fb201ac1158215252a330c2418c311a81001600e8d35000a1584a0d40059a7600140108d25001230945bc8d3f038a071c5e28d1f28ae0ae44c79449084a4eea002c01d1a6a34bc30c86172836061c2be8b951a5203442578475000a11745e2882d28ae2114a00401d8012309401a8c79003a03c407c830f17ed007601a8c7900b634bc2408009184a010c30d8619005200cc62b801d178a02dc4318777010200fa00ecd2f006a31e4014803318ae00745fb8055030e515c5ca84d51a76034424085450a1100ce00e8bf7090200ca00ec05b090200846928009184a01540c28c57036e2f1400e8863171a167c01d405b806200bc1898bf6805300d463c8d2f001230940148bc5036e315c69d8055030a2fdc2a28961007f061c5ca4029801230942b280291a7d00ee3908cf92522350201acd2f09020024612803517ee00ec0d78d3e807700246128031007606ac5e2802900aa163201acd2f0902002461281a3035606b462b8bc51a3e0acc69d8cdf03162e5401784af109e00ea014c0211a4a002461285610ad24e5c6944021805234d430a8619004200fa014c0210c32185401a8bf700b600a421f405b80c634bc0348c7902d203a4035822b006a2fdc23f847300b6350469487db0cf22d443e78cf9029a3292034c06300ba34ba031c03517ee))))) (q (q (q (ReplayFast.packedGroup 6 0x38c2d1810284f72784059d599096602cc4e588b3136e277443e912f0ece13a43b189d1055203fc15590bd13ca266c12d40b3916612cc4ee874301ba26dc62c83df0e3243944dd95c504b621f43b3852b0c421d5c4e885e9016609fc95f85d70b2609ec0b689e52a76115c47c8812816726dc25389af0b2e30d41ae8ef116d2068c059871e81bb0de41b7835f077a0eac3b7806b01ba27aa1bcc36f07760dde3b78a3485c70b8c7f440dd85b603721b7d0e506bf1dbc1af83b115510dae094852d0a5e10ec037435f877a0ec44dd83b106be2a24aca8e2e86bf0ec404441478fd2218209dcd972b723e32060c13b018103ce630814701e506fe1af8f2d1c6606fc7cd435f9da6252a0aec51f0e2217ec0ae4359ab9a146a1aac0770b4e237a0d2cf791c9e582c0d290531e750d3e17a82f3098210943a94349876e16e2129c253231d0b3e1678e0329890d0e1e1806a867f290413943398ee62b2219bc7450dea098416d8a6d139a12842518cc7057e0fd4111809e84f72d8c2d18ced08d204a44a4420d85ce554a0c8c3d7041905263b38a4c820305842d8940b01d2036ca0d846327fa04a40c981850e3603842aa84cb0aa2039c061807902c21abc36b8c5322de040439586130322497c19c859d033a106417b8337029209ec0db8f3f12523cc20a4c149138204c44d1405f95aa281c02f89c286731b5c33386af06621d9c52a84fd08da00ac73e8368866f3c5458f8f0c866712bc258901886632ad4580876f04950cbe2f182fc86532c0454589b8864b296c2f08272820b04142d843238956377200fc1c5003d0c860c594450abd0c7e082860710861cd218eca7d14c1027e3a2809f0031042e3a2957702160c7409a85cb03350bfe2e4827e833f0bfc0cf89bb077a220a0cfc3b1033d0c6639c91bc815351dc0544315a8ee1912189d47707810c3ea3b84ac861b51dc27242ffa8ee133217ed4771cf50bdea3b8d0c85b351dc6f842d7a8ee18ba169d47707090b3ea3b90fe859751dc48d42a7a8ee3212151d47716b10a76a3b8b5e853751dc56f4299a8ee271214bd47714b10a36a3b8a66851351dc5a94283a8ee260a140d47712fd09cea3b8a6e84af51dc5194251a8ee2b8a127d47716c90936a3b8b44849751dc57f4249a8ee2c5a123d477157d090ea3b8aca847f51dc50541a9a8ee27a20d1cb690a35048e68081a30352048a0d1cdb1034636d211ec07d2c1e0a341d484a109460bfc01642358e8a14dc4a4400d81e20032119c7450ec61bd4059419182c2064489589f684570bbc8f293fd1ba507061ba81c1025208ac190840280174124005904284570dd41e68bf0833f51dc4f483af15b5045e11f82330f29042e0cf81a10216045a10fc2f707da0d5210ecc690c0e07da10dc577043908665028070842f51dc5b68215a8ee17ec5a24021a8ee0082104d4770f8d080630a820084070ebc88b42018e3207f63839198816f02dc4c441f783d61cba0fac089151107be1ef8a7083db057c46941e983de07a20edc4191b720b3a0eccdfd06e107463068b0f207107061e691e48377188417d82f9108106e62868620834f0ba41f48392829f1cf40a7419d9ba2375c802418787ba2064901416f87c617d4869416b84a6571a0b3ca6d24550576384913282af0fa40b9868482131bcc17c81090a09053e17683e50a461a0c21185232a390536a8a84d080930a6c14080491c45052e6ea8f3729fa3daa0a3c1bb037e383a09ec2f12c1104e6240949c826f05ac39585b0826b0c543094127831a005a091c1af1b4d045e07e865e82270ec404640ed8752063c1d140e38e8644bc2d18c8d066101ae076806b01c6049c8c8812281c7038c3d8406b81c61ec403580e3078a1f1a035c2f10046045c36b806b01c60fbc089406b80f201ac605411385e20e1c8e440ed822604a4076406b80d61adc71e4113822e038c17880230dae1d1c1928c0b02d601ac9f2861281db038c17880ed222a0c92076c1650b65038e011811718a634cc1eb82f1074e1b5c35783c50e8e45bca6e86d50d62038c39586130d160c8c66991c90a3a22d4b08818103fa00ac558853b0d3624d43b384fb177d038e091873105e2008c08b8c53074e05f447086d711be1d1c32b8d3329ba19c48b780ed01c6036408940ed8652079415d80ec82470bc487d8016822f045c0918576822f0bc487d82f1064a0f143e3837d0aed008e1e2957f0045045666387a88047008c3e340cf819e0b4a011c02301bf0df4091918c8047008c3a6802305e21d1c06f81f3052e1ecc30985330bda1d1c0be872d132a181c28b84a481bf037c3b38023258a005a089cd230412076c15f40df80d60bc43a385170c120bf4309402385e2008c192832902d604341258bcf01be47d439590bd020f238c15f40df85e2008c192816b0e8e16cc32b85b08047059401181290b65008e3ad816505e21d1c0948a1f04d655e4963889902fa16b434d89350046037c28c891b1c3d041630386d682071d0c3b3873110ba0e3427993b902dd03fe0bf86210c021b8435880f50b06000207dc2f921e503e610c81c7039207046ff40f78392071c70740f39c42071476040efa072071472c40eb84c20a8c346829c81bb095c06e80e101d6531c13283a705ee064407781d302d243c439887b081df059c5ef40eb830e0372072cf1d1fa6) (ReplayFast.packedGroup 6 0x3e3c6a7900680bb1d0c295861301361a4402e887d28d901763a1852b0c26026cadc8183012e1a44219852b0ca61d0c30982f311ea194417a802d083e05b4172827f0d3a0c0c29e86f506b2584409492bf0c024f440b5832b0312063c0ce871b0ce244bc02e85a907ae27c447480c3179e0036693875f001a020408e8e4315062b543a594c4823b08ec0ec40cf9b3a0dc467b880b1b423a143f680ce8103349c67f811d0f5a208c3ba400d9a4e003467f811d0f561fb4040841d1c7d02066ce81db1eb5003620d897d120210641628f551d0a3d3c04083350019067693d86728307193c15a912e81370d3c47e876280cb14ac3a186ad0cc6572c8388613088a060c8d88065003209fc134879d0dde026a0c1c663263a28220b8c2891e562d520a9c4ef0125012610981530091056679484fb0fa24f7a0aad08b0e61054e3b580db2816422c39882088273057c04388d2826f01c4109820907ea0aec543411f998e1aba07cc5e9184656c436f4045a41e588c90b82c2803f011400f8e0903663b32024c0f9009102fe611860b0117022c3a840b985b604cca98916f218d02c6359811514d9029e8728208804b06842aa80250b3a06744858cb302e2141c57240918dae118c34586670ce245bc38d81370d5e314ca05941b020212f4982842d05c613f403088db01221d9c065912f0c120604310834b14a1024629e860f0dbe0a5408f82531fe2403c81780b91d6101ae30790c501220aec536907b014e02c4035839f041e188c0f283068163024468b8182814f45ec1ce83570de60d62045c8f71c2d016e307805a810f286431c406d816239ac043826304ce4a4c09088b7258e0682017c02f04ad01a60348903027101a60a98513115a0e043b383f500d201c48bd8ea50af209e418e806d01a2034c0458e1e80db119c3108e1f0f760efc17b406982a60e043b383f50576118c48f940504d613ac47d92fb04de02fc2898933008e13bc456815500da03f423380690e5a0c1c053819a82ab0e042318933008e22b48bd8ea50e5a1a2c06a81a082a7145c0f581398ece082207ec2cb1a3903deb058e4101f903be07780f71cd2070c78e40fda5ea3b2a066d5cd0dae56bc20740478d8e21e2022c01f036a072470040419de23cd40db8e468067079c3d08b60805f0ddc5034025831a062c0c280fd1f6a3d4c6e18ca9019a00bc020803327fa056402285611f5606d47db949506c64e9ca288fb11f6600947d784af02aa120429e80470f1a0af466c84d521960ea2019c041031a062c6e181851ea63ed476c81ad035e3eac7db82b3292a3ec409c8fb302a614f42aa8fad08f600ca0a9cf531f46370c0668ca9150a0c0c0d581531f52105c108822f17b257a20d5c3170c3e508436b4139831a3ed40c28f53008206bc7db94951f62062c6e184af035a3eac1598fa3005e033424082bb1f3e08bc09c88490a21054e15d8f9e808b063402082b31f46062c6e1802f195206147a982bb15b2056445a89ef069a3e7c5f88fb31f520114a8f8a570dd211f47d64041831a062c6e1802f030a3d4c0668ca91c7206ac02081b103664ff456c8fab1f6e15842c28589068e0d4445a80251f5e3ea47cf8fb30a7a11dc0a982310f1903c6078856914850f2e295827f28210f2628c8ed680fb06043a2876d00fa1b8a170c2e10ec50f163a289cc83f31ac42c7808480df22dc037812103f2155a197c3ab065d0f063539614877f0a24139824d077e095a1bec1a906fa270a1dfc9ed053903ae6b8923d01d507167f38ee91c520714a06439582e60e521dec5f10df5044e1ed811282e3105c0b843b387660ffa0e3c64704ad007e0e3801e86d70f341b540df8786037a13ac3c70bc50426084827482d71cac0b5408f8942023a1cad087072a19ec51840138062004a1ddc4f5298905c60a98170809f1bac0274095881602520fec61503f9088e381822283af060415640598c0201649d281d68773147c977400781ba001a115c37504550ec691e8382813b07c404e43af87d64b2c3de87b90d02530a00dc5fb25961ef43dc867f00350d662e88182861746d42208b26861315ac7be429b85363bba0d5cf531c7206ac76c403d807a33cc6f9830b1ab606ac71c429b9c960c24069429986ee095a11fc23f053207c414d42018a460802199c8c5081506460c88d5286470ccc19142bf9e7e3c0c0db8e5484a71d940d4410d82d20afc1048743021a0d642d982531b36212c09b4359a2561b5a086c2bf04120ebc0748679021a0d6215fc169076248bc598864d057d0ec639580e901ce1b5a1d3c0e9074d0ebe9dc9178857f285c15f40c59a1e525406243a9875210241d783a9080e3d721d7c3fd07530ea41d784151fc50ebe20e83a99ebe104c7bc43a781ce036c61743978a3e40221c9ca4b1ee610747ef4127830a049a1bcc51306f10e1e0c0823c84d309a4136809e870b054c6a480b4870732ac3e58cba81df03bc783436f80be53121a9cf1d207206b47cd4223821e08320bed20107da516c0c6817d06a6088c45b427b86de02cc872827b01ba096c3d889bb0af20f6c0b98991047216821bec0b306df1dbc4f540b381ba1d0c13d80b306de1dcc4ee81cb0bde1d9c2bc912f0c12278c37f91b513961ac4736851313e10de63a18767225e1ac473689f086df02cc081c77303962acc08180e286bf)) (q (ReplayFast.packedGroup 6 0x1ec43b3860125da180c00080090e8615e400f874911be0bfc396845108de1bd4328808f04d226540128a1701c200b40c9825b007a2bc452d8ae90bce2bea01ec19f057e0c8c562402d84b600b401e80410a8a3c347a281b71cbd01067858e5d036e3d0a01ecdf51cea06dc73f402d871e00b42a485431bf21364754402d9276151c73c8dfb036e3a02012c0010ece1804301912f003e1cb417f8743001215e4228874908de023c13489950dea237c9768025007a00b412d403d84d2059c15d80bb0332027c260831b03c900b64bb8cf508e2152449d402586f64bb46b6810b033e03641c1401fa5da068c5b48a6d21160c7c0b18058801b007c0454001a25e00943b1800105565732000c0092b3216ac60e907b281600943b387430d26018c303816510fa15e4897874307e21e1420296110002184c193863d00b10006897876305560ad4136840511661e141f882b904aa1ac4379906d05ca15e4b0886672b3221f42378651225e0f5c3b3871b0e8605b43458001005a0c0c030812d083e0eac0c78433018a003401e804104721c0402e8755223629fc465405d95061d2c56a4041852e094412185e7048d00f61c986510082199c89783d70af200f4441829d049e092439f87c8807b1ce4380803d154627f4547403dab261d2c40a91210079010689783d70af22d04126874b1531009600495990b5621f483d87430a3622cc02086d7004a18f4862861306d2078424440258012566483d85ab10fa146c02086d7020a0594a118767225e0094459889114da0fc4a058059071228141b4405985fa165c1d8819880830024acc85ab225e41ec1f8940b0ece1d0c15580410d92181c4c9889302ca128c04d40418012566471285aa804b199c44a82af0dad00263a1852b0c2600240c085e3073608f2004c0090e8614ac3098059004a15e402e8041225d017629585eb05f60be40bf806f0f6a1e6a02cc52b04fe0bcc09494111dca12e2020c2fd0e861d9c29580090c261ab40009411012e009443885790a56174c1b08bfd0082064c70340258dc21d0c29580090c26180469c8109299e019402c400980ba00943b386010c06020405a818102f605fc2e680090d6203fc1709583065e165c0d080c7019a0fcc07d80f709724ec4221855e819b1d0c641942501ee0c844f840c78eae0e041b08cf280131d9c01280b50e86173437a8008807b2d6c5a088c7162500263a1805d004a02043b380b50302173406380cf0c06180429580d503422dbc91e844b00f201dc00491fb065e033407584650e5600f2075c8bb007b334c01e8a0681ab017401280b50302165a063c0c70b2e2eb2067c0250b79031e1428287034102d62958d0b28221284ada409b83360a44a8540818ece1804012852b01021194a078f19258e157404d80a38312024204dd2cd282102063b38601004a381a015c1a1247a3bba012c081021e01743708125013605b40c0817f031a0cbc01284e10c0247ec05180f7219603ac1d4802b06f9028e04d802509c21734300812523f612e402e80810dc20634197817f0302062c090852b0e860f5c06380b50146072c86590c513320ae44fb88bb18fa0df466981f5140e52e456a40c78e8615544a483070b6217dc23740a38e860c240518cf3016a0d0488588bb27ea1ba49cd86d6816b1a244a440a386b60fda012d5990102026c0c693fd02fe06040b686e1021e0174197802501ee432c07583a906e500ae5038a8312ce2b52012c05d065e14ac040809b031a4ff405a802b02fe06040c5812502421b843a180250146031c067846927ea16c41128cd319e62b2456b8abd0396115c3929020819f1b5cae6844b0f6a072c26488bb2735031e015910b19e60d8428680d506ae077c0e589930991028e01581b90c42078c180821b132630ca012c09b031a0174197852b01024ff405a85d107ae00ac0c0818b0dc2432c862899905760ae406289f700f222cc20286d701464b6c234913b0ca232d458d8cd30e6226fc0128abc816b17343b3409b82421b84040805d0e8650449fb88410d1e18049fe832f0136025c1c181970c420e6c0ee81330b2d026e11e814d0072165c19989a8812f1a3c199811e810305840c2941122564b14357405d825216f4295827f282214ac13f87430c26026cadc945308660bcc17286530d3a0c0c29e816d00ba187434f86b3010219444c989952c221d9c89783d71a9604a495f816b06560eac0c4818f1a4e031404b871b0ce22d8c1148b1b018e02d4067837d03ea09641cc88150fce09f408b8237045a3f0a08bc1171d2a2bac1c241179ab21edc23a841b1fb1033e5f28e85022e3d8205acb1b1a4e2fa405a80cf1d0e3db408bc4751ab102d620e8bfb0169031e69380c7022e3dbc067c419019d045e20e811d0f6e3a62063cf631f4a3a5c1458fda812f0df40e581f504b20e6440a881309ba275c37c8a6b15aa28bc5a0408182fe14ac32995991a961d0c02e8129257e020458e872f10be24c416f80cd0341020629586530ece1d0c30982f505e600b4acc887d013656e4325827f0c3a1acc181853d1c0e275493c927b1a4e046c28d8233045200246de80c71b46025c0408cff1a06357c3c591050f861e5c40581170cc237b208bca3f1d2102060408d58812f045c7028dbe810302046df80971a9e04ea04bce651cee3e62040c4790906) (q (ReplayFast.packedGroup 6 0x308c0478d4b028204fc8e6802700f6081c3d08017062a017406840558056010c0058767008e239c35887470816045436a4017802e3e6c02a81bf00ee351202ac39d2072021404340479846096c04780250596005c1d583c3019e0a643848047073a40e41f18b55061626e2023c2cb01fa06fc9fe9526808700ac12d95a5011e17a4304860b07de15e40208059068600941dd82cf077e1fe4220873911922d3459e8459145500363b38071001600341ce80168057002c04780430c121d9c52680550056011c2ac405d8ede0efa023c76700560bac3a3812915b2049c03882b3247a0a4c091837d04ee024c36a808b0d62310c012402b8ece1d1c00b83ab073a017401580710aa6065c02f80470e59017e03484cb0049017690b873080ab010c00580550c121d9c175805d0426049c2ac405d8aea352c0de40558086002c304876700aa45142a9817d149a2a44043836d206e3c240e880f12065010e00590e50c160174021805580aa21ec093855e80ab0bac02a855a8087017400590e50c16010c175855900ab2b64093821280870174047800b00aa4394611860b0a7a1c6c37983052ae6154c07691cb074600946e083ab019e073c0218075010e0db42c588aa808714b402182410f42112a02ec05521ca182c02f805c80d3157c0cb8de480bf02f416f849a80bb0fb402a90e50c16002c1a18b0b071a0c7c0ac81250abd015687285170016182c02a805d0d9a1cd40fb92ed00d2003202ec0551846182c28b853d00161c6c62e805d00e233c4034839d024e392c14d840d19fa034a02ec747242e08741e740559846182c28980250a2e002c0478747022a247c1a186c70e6a07dc9768069016e0b3c067400b8e8e017c005912f00aa16a40f6860b1846115402e8577016e0bdc1a94055a836002c02f8055278a44bc3a3860b18461154165835280ab002c02a920123350156897805480bb4b1c895940f0935002e035805f00f2144c28b805d011e002c2d682cb02ca057c68e839d16dd002e02f80790ece308c289851700ba135438d808f0e8e16a404881ed0c0e15dc0a9806914e60aec17b8fd301ca002a048c74703da0244038407980be023c3a38b0b00d61d9c22a8025184601e46f2922b093e30ba03cd5b916c60562035d0e50c15017602f8169258e0404035941b2256503c02e842d122d01ae02f83a72815017e0478747012a16a40f686090292028c035805f22561e8c0e9810d258e503c08086d722de1abca6892db260a0354079405f811e02543048149014601ac3a381ed068601c4159811f01261b5c8b786510cce366c539830d011e20e417b805e80d71d9c3a381ed02f20e8404882b328ae43144cc82bb023e45bc1a183ed00f22da444a846f00d502461ce874703da16a40488343059e3bba048d12b258e0242051c0950c121d1c0f685a9009202fc006912b258e028a05fc74703da18240248149011e09aca2b89992196047c8e586d722de02dc41c865105ee0dba04ac095225e184483d941b017e4f140af80c10379025604a83ed23350256a0d834320f618240478747012a05e41ce94ed16de1824a0d907b0e8e02540bc83a1073e1d1c0278612812b03f403886b10576025205fc213218a02fa015c02b073a086206ac0251882071a068c2a316aa2d845388b4713d6080451a40cf95ba53145648a07059a2b3a066c21d05ae07da063c2570722220a062c06322be1af2009c25d04be004a05dc007155102d66098651209a477a058c30f0fd20c4a04fc41b2989026e2f98288804b0094125408d879a0232012c331004a12cc55a4025956a018404d8ab50002038c578857915e62be401289ed1512283c1e183430d3a2c74138409b80022ad406e825b05961c0457987b10ece15e489785e90d562be451387550c2a2ba446488c32772275c0308af10d7a0cb404d8131141a283a04dc3d704b61c0400082cb156a037439c955507722a241e18a0e812f1acca6e89390a35023e16d83c70e8e1bd4262945b04ca029c0588106811b098435982db053e07fc8b182e31162023411483f52a610236333885f0e65022e36a86d70d5a4b6a043c08707d60f8c529405980b2294a043c1ef15b9020604393c480ef4ff450240759a96482a037c2a7137101963b78a7080b3016419f81ca80c3018402c84b280c70f6c96840598af222cc535805900021d9c304806101ba1a840818a5f14d228dc12d4061916609ca02cc8b304e615e453587670c0a17a4020800100b101763338b6309da1b5a02cc0dd0dfe296c53291b514d101063b3860506f100f601e802527720de43b385e910fa09cc2bc8a6b02e61bfc020807514b501061db8669136d00f69dc83790ece17a443e8af1049a44bc1eb808d02260edc33489c0805b15dc33240258a4605cc3b385e9225e0f5c17691e90ffa2164ab092d713e9007e2f781730a461c2c176814f02620f948f487fd10b20cf200cc3c3027900260b9808905a500060168767003e17342e586030c020004004874302fe00f4012857900321bd42cb403d80121ec40168743001200043b386010c06007c2e585cd02fe15e400c82fd04b615e48978767003e172c00080090e861cc4344823501a215c200cc74911be0064396846f00ee10c43378450805b060400fc01f00021cc4012401f9166007a012c0090f61007e27490e50012) (ReplayFast.packedGroup 6 0x162004c0010012011c14440098012007c00c8a7500321bdc00485ef0a461cf400a871b065a0d84385808f059e46d40128773140e0b9c01f86e7100644bc1eb9560807f00f400a871b065a0e041b080090262158400086151a3230840028ad50c12466c02540198012005438d832d07020d8409885610e86095ca6286fd02560f3c61040158012000400a8289298a018400f958f110500560008773159e1dcc37b803d02520024385871b002601640a780191505004e004856100020fcca0487668013004c9dc80150492004c01e87430012095c42582730e1a14a434e8883298a0d94020803f04aa09640d486b3079a0b8c16d8743007a195c17982f5019601cc022829f0b4a05da01fc001051200f4294869d11061d0c425827307ca195c1728129117220544098ee713ae093c19d8221042200fc5318efb0c9d010600080150512004c01e85290012095c34e888302e61d0c425827307ca026c246870d0cae0b9433d869f1172204c40b88890f06171c36c91950b26169439485770ca21b4200ac0130ee61bdc01e80090e86281c4258a5327721c3455e8015138601041e682db04c21bd4171851b0d5d005601e85290d3a2a0c3a1884b14a60f9432b82e500022b3c00a834905ee2b5c110803e80270ce4126400980120ce4004805505d20ed437e83030e3600f429e80010ee6010c8978acf125612342f983d7072a05cc3a790d9102a204c40b87f513ae1e0c459848f0b8e0d8419f86dd0a4e2874188833b135a08b40ea814524c2004c3d28ee724cd01560048773225e0fc454140478ee62b3a021c7732a7d00261268009004a010ca6280610492011c8728882808f0f7c000809b05121bf401e853d075a4b640b9856f1026205c3f889d70f0608344d685c31b324982021c605008500269dc94c5094e0c0c38d8061065a0e041ef804721ca0c0c38d82cf007a0e041b38001051200242cb8f3501560a82023c0010492026c1b382890e361d0c05382db04c21bd4441800901320fec79c81e7026602b404b401980320d0a00bc35f002d0116359803d00021d0c16d86f500fe109c1b591aa80871d0c22a4041807a04a41e6803f1a8e01b201fc03d0a521d0c32b919501060f2407a403d807e00043d8825b0512148401e94c5049201841968041035243940cf8a11110501060008668807f00043d8803f116619a201fc8b3225e0fc43d88059007a1d9c2f4825b0002067c01f8a8313762a7c4518a8e807f44bc1eb87670bd2096c01f85dd072900fe01f82ed0f62005c89783d704b61c042bc873900022d3456789e1056e56ac12c8815102602a426e87e700820b1c16e8c891162237c51540418af200045a686b1175e57345a78651235a14fca9e403f8ece17a412d87010002009416584412b56278201ec7670c0a005a018c343163a138a014d5e50baa0a32010c02901ed003e2d5907b183a005ca118217001e009448e8031007a182c3e88cb1004100f624985130d621d1463e8695199a2a9422640318a262c2a010cc290da60acc0c8400f8b56506c60e80172846129c00786ad096e1e8453c8449153616b40af802100620b2c3058dc71a3900c6a1185ab183a003c35687a1094e12dc53c8a9b004216b40af915b002e506c3a2803111d615041fa803d09ee1afc16c83250ffe04c4126403da2b629e42e840318e8a1bd403340218e8e002c37889b119421872007c4a70b56005c10b94230b26114414e84390d4600f4018874703021bc424e9579007e003c19480210bae1cec12682570a3a1c440fe81ed043e09ca01fc2d9048608fc28f88f0801f005c14e8217094e114421c80310b2609340d4851f001e07c4abc8256807b129c2d58017042e506ca1184390062127401f8439007900fe00b8217094e10e401887450e0a1854a0d859305b20ca41878883049a147c8d1827300822ef437a824f0042081446b88d510b6416c01f40419106005c10b85930c2a1c14126851f234609cc187873b0872129c7c58bbd0dea093c01086c1040a09641d988d90952095c6dd80a1027248ac4bb403f933a45fa01ed005013e3e22018c2cb0c16410200bc017225d00b62d48577005a1b5c481872e8057199c44a83f9048a1cba00bc7670bd215e41f9800107ae182402c8041004a005c1f886690112067c01e8b3d05122b3c5a689e10e3204c4ae286ab0dfe185412c89212a8600fc12d881510261474108812909ba216c2ac855d112a164c2198b4f0ae61904316401787e61d9c00086090082009402c85e90af2005c015873d006253145648ad5140e113c38c8523213618548944031802e1d9c00086090082009402c85e90af20efc51686ab0bbe03743aa91b50882232454c8b41144a096c3fa808f06ba0b9c1ea80b2805700041f88a9e802f01643b380010c1200f43348b3d13c22b3c0628a2a8007510c3048767184600ac00b80032116038406d80451fe237a473480f301de062458e902f06fe24dc1a28fd2802f039c00b402b81d2005a001c6090ece000c0e980c301b600ac9fe812701e500ae61190471d62403c7f890451cd200c40a8823b09022f9a001c6090ece308c0a1815b02c2000c8238eb1201e3fc482280310476035c2408810804f0b2c35884950cda104200bc00b02aa0036005802b00861d9c02388e7010a010c02a800d0056002c3b3804711ce)))) (q (q (ReplayFast.packedGroup 6 0x448c467853104fe0fd406e874504b61fe401286b106aa1494337801d0349009e005871b1342000a011c01700260004002801700161c6c001801b0716006413d80dd14e228d48d4870310261fd400f401980020fd43a28261011a006200dc001002e002c38d8003000a006c13a83e080370004002801707c2000400b800504f61aa406e800b0e36000cabc807d003629c451a8703003e1fd44648755028e0ca200fc001000a0d74173800b0b6e00cc918401b800a1dbc00bc00100161c6c0018005137209cc00b88832af209d4aeb807d059e095c0d4824905ce0d748dd88d70fea16dc14e86ad096e19b43d4872d0942168c22440178002002c38d800307160fd41e28016803326f46b4828f247a02e200bc00104e60bb44dc800b0e36000c00281a90f9a448c46e91bb002b418c12440138ede0012008c24f014a06a2006c27b0d760092002c0010412001438d8002800b000456e800507d207a40c08a82800b000400680110f62096c009800504ea01f413583bb0d5a19b43b8946c8027000456e87130e1e3ccc5294005800200345038a8305fa004412d94c50e061d1456e801314a60fd44e689c30b2e09648d495ab000a448c16c82d111ba125c28e851f2376174456485ff1579004e000800d15ba2a0c503801104b61ec45de857915ae2b5430b86c102ba2b240098a1520c62af2009c001001a281c54182e905fa00441d294c50e062b74493892b11aa203cace89c30d760b62008c001001a281c56e832f002223bc541800b177a18840dd8ad7021205b4360870f0bd220640d3401180021d1400881d7070e178c1cd865680230004529800d065e1d1491283f5039621844e683cf1592165c973400d800255e45418add298a00443d8800d00ae294c04689c32352448c83188dd23762af2006c0010022096c3d8957915062b741f48745298a0b5400988eb00122ef429b819f15ae09a4102876311aa003401240138002004412d8ac90a3e2b7438882d5298a1c043d8957915060fa43a2873914a60fd409882ed237e2b5c22983cf10b230ac4574011800255e45418add07d20c0c3a2853d0a560f2c95f812902da020400585a9124a23ac2bb8ac914a60fd409882ed075e39cc6718eea801b1e043fc400b80020822004c0570381001e2bc8b60800700040e580071846182c004808f00160034001898b13722d544c38add168e09ec06e8011146a1c0c8da80250026096c967801901a1004e00089b91146239c58c401181ba1d1c0e583c301be008c46990271e0a40ac89581c501ae120409782c9122a228c8ae4003800e072c0098f2b0396001c0098009011e000c16783d30ede00040e580070012023c12d837d059e0034a21800b0e8e182c6118a07019e00949678ad5041e07c47db8fbf0326065474982a510ee3eec0088eda800700040098009001a002c30583c301be008c0e9912b01b6126c3b7800305ee1ac436a401380020024006800b0c16308c144824d298a1c4429183e3002600541e180df0046074c3d1912b01b6126c124802720ed0056009825b04ae005c00a8bbd049d004e12681cd0026005c00cc17d05d5005e12b94c5049a510c139837f241e04c41ae8ef88027534417883c306ea2434139816d00350026004825b0026005c144824d298a220c187876102ae05cc139825713ce0704101837c802f004c795867707d205cc3b78ac90ec2055c4f38a53140e35d40e0819e80270004004825b0c16308c4dc8b5515ba2d1c55480dd02e6044c01286b1259e2d8430a86ff0232019423180cd08aa14640578b190bb2475c1528b67006a115c7a34009800200244dc8b5501762b72004c009002e3cac1e9876f033e2b2454181c10ec2294a004c289049a220c187801f0ec2055c0b9824f04e6095c4f3822b075635d2003c1cb0012096c003801305120064441801f049e3204124954920aa2ef4139401f910605cca6283e30a421b04501870f004a438c1de819f2b12092200cc001002601bc14480310a42095c00a824f190215e4124829d0d8a1854064822704e50056a6285210c2e1b0438780c902de09cc0fc80248027004c00b808f059e005200bc2fd002b0f4c795401380623cac1e985210bba17d43b783ab033e2a0c5f083e902e62e2c56a85c114a6221405a40078002096c4dc8b5515ba001c06e8aa90e8e023c13d86a9146e2c646408b6700260bc427181f302da1b8c5238024802700044dc825b01ba177486788c90d521d1c2908a35006e0c645b08a710d5a140430e84870221002600081cb0a522acc004801319b60bf400a8aa913722d5451a8add05d24b6438188151026448c26e87f5119e0f0401290cd0ab244fc5b0810f08661a84316956506210056000800900260bf400b801501620a24441806f1aea448c46e838d040a093a00bc001005d00560048015227e10cc64680131e561dbc5418ad507d205cc1748b0d0e95005600480131e5617d43b78a8307d20e52009c0010fd209cc0328a528013051c000800915522a0c3b78882801300042948009065a004c4dc8713232a00044dc82fd21c61b04015824e80270004294800902e60cb40438cdb05fa467489188dd00260004196808702e60bf48ce88130fea1dbc51a82230ab1004e000832d010e2b742fa820500562b5a004c1710003000401e8009002e072a004c0090026) (q (ReplayFast.packedGroup 4 0x9ec0f3827505b6098409983f505820a3c91e401b800a1dbc00cc0010022005c043800b0e36000c00289b9042e093413982570d7a20043fe89d709ba416c46b8029040a1a0412780c705521d040eb8275004a0a7412d805103510046000801b0032096c005871b000655e400b8005066e0e340cf801104f6019400080050ede2aa45a38b6723520bb46964011800226e410b82730022220a00dc0010032096c005871b000655e41fa8017010e1d14002942303da41eca0d801d001e082c00d80dd0042019200dc001002e0064043800b0e36000cabc83f50e8a07b483d941b003a096c0078005079a006c13d401d8002183c02d90c50091006e0008019002e506c005871b00061d140f6942304b655e41fa80050416007400d85370e5e173c1348992803b00041fa941b2846082c09b814b0072183c20d82b1001e0134032401b8002006400b941b183a002c38d80030e8a07b4a11825b2af20fd4043800503f603e40b6818d031e26243078749001e543c62d802500a62a2c01d8a4880330004005871b000655e41fa8017010e1d14002852b055a4afc07c83c50b52067c2bb8019031204d410540198002405c016860e802f002c38d80030046005c2d192be802f0004043801700360014005871b00060e2c00c827b0046009c3d982e50f9a) (ReplayFast.packedGroup 3 0x3743a28a351552006412d801304f61aec37a80250652121c3fc89710872232c328883b2a8a5222009c1f100c641e40ba40078002002c0098006801b00040058013000e00040098017146a0044005871b000623bc55482e9000a0f6c3818b47177a2d9c38a80dd0032096c04e8397001900661ed8745037618840bf850d09421bd434b827a802f0004009800501ba002c008871b00061d1417788eb0c42147429c853704b609a4380804f004a0ca43fc88c910a6005c5b0956b12e1005e3a286ad0bf21872008c001000a00640328001000a006406e8011002e002c38d8003003628d45a387030d7a1ff43f9801f2462))) (q (ReplayFast.packedGroup 2 0x23643b180250e623b3c0078248801b000400389b900161c6c001800d0bfa005410a400d8002001c008800b0e36000c477888304ae26e45de824f0e1e1b0400283e305020a0c102818711b2203c0b684dd035213a40dd931d004a161c12d4007800a1dbc00080070d420044005871b0006003402b88ef000a) (q (ReplayFast.packedGroup 1 0x600080071372002c0088bbd049e1b0430b800507c61cec38d80030e8a0034abc82ef06ea015c00488eb1106188410b81a90a6e096c102825904d2) (ReplayFast.packedGroup 0 0x16001c00085790539)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36276 : (runProg 6 (evenMask 217) (s36276,get4 s36276 0) p36276).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H1_R1_H3_R1_H1_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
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
  have Z143 := (m.upC 3 0 [2, 1] (by decide))
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z145 := (m.upC 3 0 [2, 11] (by decide))
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
  have Z147 := (m.upC 3 0 [2, 35] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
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
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z253 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z254 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z263 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z290 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z304 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z310 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z317 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z323 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z329 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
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
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z614 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1033 := (m.upC 20 0 [21, 4, 52] (by decide))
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
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1157 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1166 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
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
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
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
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z1985 := (m.upC 38 0 [39, 46, 54] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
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
  have Z2738 := (m.upC 52 1 [53, 48] (by decide))
  have Z2739 := (m.upC 52 1 [53, 60] (by decide))
  have Z2740 := (m.upC 52 1 [53, 36] (by decide))
  have Z2741 := (m.upC 52 1 [53, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3068 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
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
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3218 := (m.upC 62 0 [63, 58, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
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
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3946 := (m.poolC true [47] [1, 2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4140 := (m.poolC true [21, 31] [2] 0 1 (by decide))
  have Z4162 := (m.poolC true [21, 47] [1] 1 0 (by decide))
  have Z4163 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4167 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [2] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [1] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [2] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [1] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 38] [2] 0 1 (by decide))
  have Z4436 := (m.poolC true [31, 42] [2] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [2] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [1] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [1] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [2] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [2] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [2] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 61] [2] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [1] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [2] 0 1 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4561 := (m.poolC true [41, 47] [1] 0 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [2] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [2] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [1] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [1] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [2] 0 1 (by decide))
  have Z4665 := (m.poolC true [47, 61] [1] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 61] [2] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4669 := (m.poolC true [47, 62] [1] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [2] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [21, 38, 50] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [38, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5914 := (m.poolC false [29] [48, 60] 0 1 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5956 := (m.poolC false [5, 6] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5972 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5989 := (m.poolC false [5, 29] [48] 0 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6004 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [6, 12] [48] 1 0 (by decide))
  have Z6040 := (m.poolC false [6, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6044 := (m.poolC false [6, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6060 := (m.poolC false [6, 27] [60] 0 1 (by decide))
  have Z6061 := (m.poolC false [6, 29] [48] 0 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6064 := (m.poolC false [6, 29] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6072 := (m.poolC false [6, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6080 := (m.poolC false [6, 39] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6101 := (m.poolC false [9, 10] [48] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 27] [48] 1 0 (by decide))
  have Z6129 := (m.poolC false [9, 29] [48] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [60] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6173 := (m.poolC false [10, 15] [48] 0 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6185 := (m.poolC false [10, 23] [48] 0 0 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6189 := (m.poolC false [10, 27] [48] 0 0 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6193 := (m.poolC false [10, 29] [48] 0 0 (by decide))
  have Z6194 := (m.poolC false [10, 29] [48] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6197 := (m.poolC false [10, 30] [48] 0 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6213 := (m.poolC false [10, 43] [48] 0 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 27] [48] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6253 := (m.poolC false [12, 29] [48] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 43] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 29] [48] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 29] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 43] [48] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6361 := (m.poolC false [17, 29] [48] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 43] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 45] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6409 := (m.poolC false [18, 29] [48] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6493 := (m.poolC false [27, 29] [48] 0 0 (by decide))
  have Z6494 := (m.poolC false [27, 29] [48] 1 0 (by decide))
  have Z6496 := (m.poolC false [27, 29] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6500 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6506 := (m.poolC false [27, 34] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6510 := (m.poolC false [27, 39] [48] 1 0 (by decide))
  have Z6512 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [27, 43] [48] 0 0 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6515 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6517 := (m.poolC false [27, 45] [48] 0 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [27, 46] [48] 0 0 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6537 := (m.poolC false [29, 33] [48] 0 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6541 := (m.poolC false [29, 34] [48] 0 0 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6545 := (m.poolC false [29, 39] [48] 0 0 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6548 := (m.poolC false [29, 39] [60] 0 1 (by decide))
  have Z6549 := (m.poolC false [29, 43] [48] 0 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6553 := (m.poolC false [29, 45] [48] 0 0 (by decide))
  have Z6554 := (m.poolC false [29, 45] [48] 1 0 (by decide))
  have Z6557 := (m.poolC false [29, 46] [48] 0 0 (by decide))
  have Z6561 := (m.poolC false [29, 51] [48] 0 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6580 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [48] 1 0 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6656 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [39, 45] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [5, 10, 29] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [6, 10, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [6, 10, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [6, 10, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [6, 10, 29] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [6, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [6, 10, 46] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [6, 12, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [6, 27, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [6, 27, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 29] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 29] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 29] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 23, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 23, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 27, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 29, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 29, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 43, 45] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 27, 29] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [27, 29, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [27, 45, 46] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [29, 30, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h15 h48 h64 h78 h87 h96 h100 h110 h112 h120 h122 h123
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u79 := (R u15 Z705 15)
  have u23 := (R u87 Z1129 87)
  have u53 := Z2719
  have u117 := Z2720
  have u119 := (R u120 (R u117 (R u87 Z2836 87) 117) 120)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36276 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3577,Z7702,(R u1 Z6 1)⟩,⟨Z903,(R (R Z5333 u48 48) u112 112),Z903,Z903⟩,⟨Z1612,Z6142,Z1612,Z1612⟩,⟨Z2439,Z6902,Z2439,Z2439⟩⟩,⟨⟨(R u1 Z176 1),Z3756,(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1101,(R Z5512 u96 96),Z1101,Z1101⟩,⟨(R u4 Z1836 4),Z6316,(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2729 53),(R Z7064 u110 110),(R u53 Z2729 53),(R u53 Z2729 53)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4286 u48 48) u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1282,(R (R Z5692 u48 48) u112 112),Z1282,Z1282⟩,⟨(R Z2028 u119 119),Z6500,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨(R u57 Z2952 57),Z7252,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u78 Z635 78),(R (R Z4666 u48 48) u112 112),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R Z1442 u96 96),Z5956,(R Z1442 u96 96),(R Z1442 u96 96)⟩,⟨Z2224,Z6664,Z2224,Z2224⟩,⟨Z3331,Z7450,Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3632,Z7749,(R u65 Z28 65)⟩,⟨(R u87 Z950 87),Z5376,(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R u1 Z1663 1),Z6189,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),(R Z6928 u110 110),(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩⟩,⟨⟨(R Z250 u14 14),Z3799,(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1125,(R (R Z5566 u48 48) u112 112),Z1125,Z1125⟩,⟨(R u117 Z1914 117),Z6354,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2758 53),Z7132,(R u53 Z2758 53),(R u53 Z2758 53)⟩⟩,⟨⟨(R u78 Z473 78),(R Z4428 u96 96),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨Z1331,Z5752,Z1331,Z1331⟩,⟨(R u57 Z2089 57),Z6534,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u64 Z3069 64),Z7295,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R (R u78 Z704 78) u110 110),Z4732,(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨Z1487,Z6006,Z1487,Z1487⟩,⟨(R Z2268 u48 48),Z6733,(R Z2268 u48 48),(R Z2268 u48 48)⟩,⟨Z3384,Z7499,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3684,(R Z7812 u110 110),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z999 68),Z5417,(R u68 Z999 68),(R u68 Z999 68)⟩,⟨Z1738,Z6222,Z1738,Z1738⟩,⟨Z2623,Z6972,Z2623,Z2623⟩⟩,⟨⟨(R Z329 u79 79),Z3868,(R Z329 u79 79),(R Z329 u79 79)⟩,⟨(R (R u87 Z1179 87) u119 119),(R Z5609 u96 96),(R (R u87 Z1179 87) u119 119),(R (R u87 Z1179 87) u119 119)⟩,⟨Z1962,Z6406,Z1962,Z1962⟩,⟨(R u53 Z2817 53),(R Z7184 u110 110),(R u53 Z2817 53),(R u53 Z2817 53)⟩⟩,⟨⟨(R Z545 u79 79),Z4509,(R Z545 u79 79),(R Z545 u79 79)⟩,⟨Z1368,(R (R Z5796 u48 48) u112 112),Z1368,Z1368⟩,⟨Z2143,Z6561,Z2143,Z2143⟩,⟨(R u121 (R u117 Z3136 117) 121),Z7367,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u15 Z721 15),(R Z5118 u96 96),(R u15 Z721 15),(R u15 Z721 15)⟩,⟨Z1531,Z6058,Z1531,Z1531⟩,⟨Z2318,Z6790,Z2318,Z2318⟩,⟨Z3470,(R Z7561 u110 110),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),Z3724,(R u4 Z154 4),(R u4 Z154 4)⟩,⟨(R u117 (R u87 Z1053 87) 117),Z5462,(R u117 (R u87 Z1053 87) 117),(R u117 (R u87 Z1053 87) 117)⟩,⟨Z1791,Z6272,Z1791,Z1791⟩,⟨(R Z2692 u56 56),Z7013,(R Z2692 u56 56),(R Z2692 u56 56)⟩⟩,⟨⟨(R u68 Z371 68),(R (R Z3946 u48 48) u112 112),(R u68 Z371 68),(R u68 Z371 68)⟩,⟨(R u120 Z1221 120),(R Z5642 u96 96),(R u120 Z1221 120),(R u120 Z1221 120)⟩,⟨Z1998,Z6454,Z1998,Z1998⟩,⟨(R u57 Z2926 57),Z7220,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u68 Z583 68),Z4586,(R u68 Z583 68),(R u68 Z583 68)⟩,⟨Z1398,(R (R Z5842 u48 48) u112 112),Z1398,Z1398⟩,⟨Z2189,(R Z6616 u110 110),Z2189,Z2189⟩,⟨(R u64 Z3218 64),Z7427,(R u64 Z3218 64),(R u64 Z3218 64)⟩⟩,⟨⟨(R u65 Z851 65),(R (R Z5165 u48 48) u112 112),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1560,Z6092,Z1560,Z1560⟩,⟨Z2365,Z6845,Z2365,Z2365⟩,⟨Z3506,Z7640,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3583,(R Z7719 u110 110),(R u1 Z12 1)⟩,⟨Z913,(R Z5346 u96 96),Z913,Z913⟩,⟨(R u64 Z1616 64),(R Z6156 u110 110),(R u64 Z1616 64),(R u64 Z1616 64)⟩,⟨(R (R Z2449 u79 79) u112 112),Z6908,(R (R Z2449 u79 79) u112 112),(R (R Z2449 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z202 65),Z3778,(R u65 Z202 65),(R u65 Z202 65)⟩,⟨Z1108,(R (R Z5525 u48 48) u112 112),Z1108,Z1108⟩,⟨(R u53 Z1874 53),Z6324,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u53 Z2736 53),Z7072,(R u53 Z2736 53),(R u53 Z2736 53)⟩⟩,⟨⟨(R u65 Z430 65),Z4312,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1300,(R (R Z5710 u48 48) u112 112),Z1300,Z1300⟩,⟨(R Z2052 u48 48),Z6510,(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u57 Z2956 57),Z7262,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u78 Z681 78),(R (R Z4670 u48 48) u112 112),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R Z1446 u96 96),Z5970,(R Z1446 u96 96),(R Z1446 u96 96)⟩,⟨Z2233,Z6678,Z2233,Z2233⟩,⟨Z3352,(R Z7464 u110 110),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R Z7759 u110 110),(R u65 Z32 65)⟩,⟨Z967,Z5388,Z967,Z967⟩,⟨(R u65 Z1694 65),Z6196,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2573,Z6936,Z2573,Z2573⟩⟩,⟨⟨(R u78 Z262 78),Z3823,(R u78 Z262 78),(R u78 Z262 78)⟩,⟨(R u87 Z1156 87),(R (R Z5571 u48 48) u112 112),(R u87 Z1156 87),(R u87 Z1156 87)⟩,⟨Z1933,Z6364,Z1933,Z1933⟩,⟨(R u53 Z2762 53),Z7153,(R u53 Z2762 53),(R u53 Z2762 53)⟩⟩,⟨⟨(R u78 Z485 78),(R (R (R Z4442 u48 48) u96 96) u112 112),(R u78 Z485 78),(R u78 Z485 78)⟩,⟨(R Z1339 u122 122),(R (R Z5761 u48 48) u112 112),(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u121 Z2112 121),Z6541,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3076,Z7299,Z3076,Z3076⟩⟩,⟨⟨(R u15 Z709 15),Z5077,(R u15 Z709 15),(R u15 Z709 15)⟩,⟨Z1499,Z6022,Z1499,Z1499⟩,⟨Z2284,Z6749,Z2284,Z2284⟩,⟨Z3415,Z7512,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3691,(R Z7849 u110 110),(R u68 (R u65 Z115 65) 68)⟩,⟨(R u68 Z1008 68),(R (R Z5424 u48 48) u112 112),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨(R Z1760 u100 100),Z6236,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2649,Z6987,Z2649,Z2649⟩⟩,⟨⟨(R u4 Z340 4),Z3876,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1193,(R (R (R Z5618 u48 48) u96 96) u112 112),Z1193,Z1193⟩,⟨(R Z1971 u110 110),Z6414,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u120 Z2898 120),Z7191,(R u120 Z2898 120),(R u120 Z2898 120)⟩⟩,⟨⟨(R u4 Z554 4),Z4520,(R u4 Z554 4),(R u4 Z554 4)⟩,⟨Z1375,Z5802,Z1375,Z1375⟩,⟨Z2154,Z6578,Z2154,Z2154⟩,⟨Z3158,(R Z7388 u110 110),Z3158,Z3158⟩⟩,⟨⟨(R u15 Z725 15),Z5128,(R u15 Z725 15),(R u15 Z725 15)⟩,⟨Z1535,Z6064,Z1535,Z1535⟩,⟨Z2332,Z6821,Z2332,Z2332⟩,⟨Z3477,Z7588,Z3477,Z3477⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),Z3729,(R u4 Z158 4),(R u4 Z158 4)⟩,⟨(R u117 (R u87 Z1062 87) 117),(R (R Z5481 u48 48) u112 112),(R u117 (R u87 Z1062 87) 117),(R u117 (R u87 Z1062 87) 117)⟩,⟨(R Z1813 u100 100),Z6284,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 Z2699 120),(R Z7031 u110 110),(R u120 Z2699 120),(R u120 Z2699 120)⟩⟩,⟨⟨(R u68 Z378 68),(R Z4140 u96 96),(R u68 Z378 68),(R u68 Z378 68)⟩,⟨(R u57 Z1242 57),(R (R Z5656 u48 48) u112 112),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2005,Z6470,Z2005,Z2005⟩,⟨(R u121 Z2939 121),Z7228,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u68 Z590 68),Z4616,(R u68 Z590 68),(R u68 Z590 68)⟩,⟨Z1410,(R (R Z5850 u48 48) u112 112),Z1410,Z1410⟩,⟨Z2198,Z6632,Z2198,Z2198⟩,⟨(R (R (R Z3259 u119 119) u123 123) u128 128),Z7434,(R (R (R Z3259 u119 119) u123 123) u128 128),(R (R (R Z3259 u119 119) u123 123) u128 128)⟩⟩,⟨⟨Z869,(R (R Z5176 u48 48) u112 112),Z869,Z869⟩,⟨(R u15 Z1569 15),Z6106,(R u15 Z1569 15),(R u15 Z1569 15)⟩,⟨Z2401,(R Z6878 u110 110),Z2401,Z2401⟩,⟨Z3546,Z7657,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3591,Z7735,(R u1 Z17 1)⟩,⟨Z917,(R (R Z5366 u48 48) u112 112),Z917,Z917⟩,⟨Z1620,Z6172,Z1620,Z1620⟩,⟨(R Z2453 u79 79),Z6914,(R Z2453 u79 79),(R Z2453 u79 79)⟩⟩,⟨⟨(R u65 Z212 65),Z3784,(R u65 Z212 65),(R u65 Z212 65)⟩,⟨Z1116,Z5536,Z1116,Z1116⟩,⟨(R u53 Z1891 53),Z6330,(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2741 117),Z7080,(R u117 Z2741 117),(R u117 Z2741 117)⟩⟩,⟨⟨Z450,(R (R Z4344 u48 48) u112 112),Z450,Z450⟩,⟨Z1311,Z5730,Z1311,Z1311⟩,⟨(R (R Z2056 u48 48) u56 56),Z6515,(R (R Z2056 u48 48) u56 56),(R (R Z2056 u48 48) u56 56)⟩,⟨(R u57 Z3011 57),(R Z7274 u110 110),(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u78 Z689 78),Z4676,(R u78 Z689 78),(R u78 Z689 78)⟩,⟨Z1469,Z5982,Z1469,Z1469⟩,⟨(R Z2241 u123 123),(R Z6692 u110 110),(R Z2241 u123 123),(R Z2241 u123 123)⟩,⟨Z3359,(R Z7470 u110 110),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3647,Z7773,(R u4 (R u1 Z37 1) 4)⟩,⟨(R u4 Z978 4),(R (R Z5400 u48 48) u112 112),(R u4 Z978 4),(R u4 Z978 4)⟩,⟨Z1706,Z6206,Z1706,Z1706⟩,⟨Z2585,Z6940,Z2585,Z2585⟩⟩,⟨⟨(R u78 Z274 78),Z3837,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨(R u87 Z1161 87),(R Z5588 u96 96),(R u87 Z1161 87),(R u87 Z1161 87)⟩,⟨Z1942,Z6374,Z1942,Z1942⟩,⟨(R u120 (R u117 Z2782 117) 120),(R Z7167 u110 110),(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩⟩,⟨⟨(R u15 Z512 15),(R Z4452 u96 96),(R u15 Z512 15),(R u15 Z512 15)⟩,⟨Z1347,(R (R Z5771 u48 48) u112 112),Z1347,Z1347⟩,⟨(R u121 Z2121 121),Z6546,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z7316 u110 110),(R (R (R Z3101 u122 122) u123 123) u128 128),(R (R (R Z3101 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u15 Z713 15),Z5082,(R u15 Z713 15),(R u15 Z713 15)⟩,⟨Z1504,Z6038,Z1504,Z1504⟩,⟨(R (R Z2293 u100 100) u112 112),Z6761,(R (R Z2293 u100 100) u112 112),(R (R Z2293 u100 100) u112 112)⟩,⟨Z3422,Z7525,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u4 Z143 4),Z3707,(R u4 Z143 4),(R u4 Z143 4)⟩,⟨(R u68 Z1015 68),(R Z5434 u96 96),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z1764 u100 100),Z6248,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2666,Z6995,Z2666,Z2666⟩⟩,⟨⟨(R u4 Z347 4),Z3880,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨(R (R Z1206 u23 23) u56 56),(R Z5630 u96 96),(R (R Z1206 u23 23) u56 56),(R (R Z1206 u23 23) u56 56)⟩,⟨(R Z1975 u110 110),Z6426,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R (R u120 (R Z2907 u119 119) 120) u128 128),Z7195,(R (R u120 (R Z2907 u119 119) 120) u128 128),(R (R u120 (R Z2907 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u4 Z561 4),Z4548,(R u4 Z561 4),(R u4 Z561 4)⟩,⟨Z1384,(R (R Z5820 u48 48) u112 112),Z1384,Z1384⟩,⟨Z2166,Z6590,Z2166,Z2166⟩,⟨(R u64 Z3173 64),Z7400,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R (R Z5141 u48 48) u112 112),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R u78 Z1545 78),Z6074,(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨(R Z2342 u110 110),Z6831,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3491,(R Z7608 u110 110),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),Z3735,(R u68 Z164 68),(R u68 Z164 68)⟩,⟨(R u117 Z1069 117),(R (R Z5493 u48 48) u112 112),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z1817,Z6298,Z1817,Z1817⟩,⟨(R u120 Z2710 120),Z7043,(R u120 Z2710 120),(R u120 Z2710 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4167,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u121 Z1268 121),(R (R Z5673 u48 48) u112 112),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2012,(R Z6480 u110 110),Z2012,Z2012⟩,⟨(R u121 Z2943 121),Z7238,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u15 Z614 15),Z4646,(R u15 Z614 15),(R u15 Z614 15)⟩,⟨Z1420,Z5855,Z1420,Z1420⟩,⟨Z2212,(R Z6640 u110 110),Z2212,Z2212⟩,⟨(R u64 Z3271 64),Z7439,(R u64 Z3271 64),(R u64 Z3271 64)⟩⟩,⟨⟨Z882,Z5192,Z882,Z882⟩,⟨(R u87 Z1594 87),Z6118,(R u87 Z1594 87),(R u87 Z1594 87)⟩,⟨Z2415,Z6890,Z2415,Z2415⟩,⟨Z3563,(R Z7682 u110 110),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,Z7742,(R u65 Z24 65)⟩,⟨(R Z942 u23 23),Z5371,(R Z942 u23 23),(R Z942 u23 23)⟩,⟨(R u64 Z1624 64),Z6178,(R u64 Z1624 64),(R u64 Z1624 64)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z6922,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩⟩,⟨⟨(R u65 Z219 65),Z3791,(R u65 Z219 65),(R u65 Z219 65)⟩,⟨Z1121,(R (R Z5552 u48 48) u112 112),Z1121,Z1121⟩,⟨(R u117 Z1907 117),Z6338,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u117 Z2750 117),Z7122,(R u117 Z2750 117),(R u117 Z2750 117)⟩⟩,⟨⟨Z464,(R (R Z4396 u48 48) u112 112),Z464,Z464⟩,⟨Z1322,(R (R Z5737 u48 48) u112 112),Z1322,Z1322⟩,⟨(R u120 Z2072 120),Z6521,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨(R u57 Z3015 57),Z7281,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u78 Z699 78),Z4706,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1473,Z5994,Z1473,Z1473⟩,⟨(R Z2264 u48 48),Z6717,(R Z2264 u48 48),(R Z2264 u48 48)⟩,⟨Z3376,Z7477,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3674,(R Z7791 u110 110),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u4 Z986 4),Z5407,(R u4 Z986 4),(R u4 Z986 4)⟩,⟨Z1729,Z6213,Z1729,Z1729⟩,⟨(R Z2607 u122 122),Z6949,(R Z2607 u122 122),(R Z2607 u122 122)⟩⟩,⟨⟨(R Z304 u23 23),Z3854,(R Z304 u23 23),(R Z304 u23 23)⟩,⟨(R u87 Z1169 87),(R Z5596 u96 96),(R u87 Z1169 87),(R u87 Z1169 87)⟩,⟨Z1949,(R Z6386 u110 110),Z1949,Z1949⟩,⟨(R u117 Z2786 117),Z7178,(R u117 Z2786 117),(R u117 Z2786 117)⟩⟩,⟨⟨(R Z540 u79 79),Z4476,(R Z540 u79 79),(R Z540 u79 79)⟩,⟨Z1359,Z5777,Z1359,Z1359⟩,⟨(R u121 Z2128 121),Z6552,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 (R u53 Z3110 53) 57),Z7350,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨(R u15 Z717 15),(R Z5102 u96 96),(R u15 Z717 15),(R u15 Z717 15)⟩,⟨Z1511,Z6046,Z1511,Z1511⟩,⟨Z2302,Z6782,Z2302,Z2302⟩,⟨Z3462,Z7536,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u4 Z147 4),Z3718,(R u4 Z147 4),(R u4 Z147 4)⟩,⟨(R u53 Z1032 53),(R Z5441 u96 96),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z1787,Z6254,Z1787,Z1787⟩,⟨Z2680,(R Z7005 u110 110),Z2680,Z2680⟩⟩,⟨⟨(R u68 Z361 68),Z3884,(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R u87 Z1211 87),(R (R (R Z5635 u48 48) u96 96) u112 112),(R u87 Z1211 87),(R u87 Z1211 87)⟩,⟨Z1984,(R Z6436 u110 110),Z1984,Z1984⟩,⟨(R u57 Z2917 57),Z7205,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u68 Z574 68),(R (R Z4561 u48 48) u112 112),(R u68 Z574 68),(R u68 Z574 68)⟩,⟨(R Z1393 u123 123),Z5837,(R Z1393 u123 123),(R Z1393 u123 123)⟩,⟨(R (R Z2185 u110 110) u122 122),Z6606,(R (R Z2185 u110 110) u122 122),(R (R Z2185 u110 110) u122 122)⟩,⟨(R (R Z3206 u122 122) u128 128),Z7414,(R (R Z3206 u122 122) u128 128),(R (R Z3206 u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z840 65),Z5147,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1554,Z6084,Z1554,Z1554⟩,⟨Z2347,Z6836,Z2347,Z2347⟩,⟨Z3498,Z7636,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),Z3741,(R u68 Z169 68),(R u68 Z169 68)⟩,⟨Z1090,Z5507,Z1090,Z1090⟩,⟨(R u4 Z1828 4),Z6309,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),(R Z7049 u110 110),(R u53 Z2724 53),(R u53 Z2724 53)⟩⟩,⟨⟨(R u1 Z398 1),Z4260,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u121 Z1276 121),(R (R Z5687 u48 48) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2021,Z6493,Z2021,Z2021⟩,⟨(R u57 Z2948 57),Z7245,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u78 Z631 78),(R (R Z4656 u48 48) u112 112),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1430,Z5914,Z1430,Z1430⟩,⟨Z2217,Z6654,Z2217,Z2217⟩,⟨Z3319,Z7444,Z3319,Z3319⟩⟩,⟨⟨Z892,Z5326,Z892,Z892⟩,⟨Z1608,Z6130,Z1608,Z1608⟩,⟨(R u15 Z2419 15),Z6896,(R u15 Z2419 15),(R u15 Z2419 15)⟩,⟨Z3569,Z7694,Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3579,Z7706,(R u1 Z8 1)⟩,⟨Z905,Z5339,Z905,Z905⟩,⟨(R u64 Z1613 64),Z6146,(R u64 Z1613 64),(R u64 Z1613 64)⟩,⟨Z2441,Z6905,Z2441,Z2441⟩⟩,⟨⟨(R u1 Z180 1),Z3763,(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1103,(R (R (R Z5514 u48 48) u96 96) u112 112),Z1103,Z1103⟩,⟨(R u4 Z1837 4),Z6318,(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2731 53),Z7068,(R u53 Z2731 53),(R u53 Z2731 53)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4288 u48 48) u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1288,Z5701,Z1288,Z1288⟩,⟨(R Z2029 u119 119),Z6502,(R Z2029 u119 119),(R Z2029 u119 119)⟩,⟨(R u57 Z2953 57),(R Z7253 u110 110),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R Z651 u79 79),(R (R Z4667 u48 48) u112 112),(R Z651 u79 79),(R Z651 u79 79)⟩,⟨(R Z1443 u96 96),Z5958,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2226,Z6666,Z2226,Z2226⟩,⟨Z3337,(R Z7457 u110 110),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3633,(R Z7750 u110 110),(R u65 Z29 65)⟩,⟨(R u87 Z954 87),Z5380,(R u87 Z954 87),(R u87 Z954 87)⟩,⟨Z1680,Z6190,Z1680,Z1680⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6929,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩⟩,⟨⟨Z251,Z3800,Z251,Z251⟩,⟨Z1126,(R (R Z5567 u48 48) u112 112),Z1126,Z1126⟩,⟨(R u117 Z1917 117),Z6358,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2759 53),(R Z7133 u110 110),(R u53 Z2759 53),(R u53 Z2759 53)⟩⟩,⟨⟨(R u78 Z478 78),(R Z4436 u96 96),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R Z1336 u122 122),(R (R Z5754 u48 48) u112 112),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2095 57),Z6536,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u64 Z3070 64),Z7296,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u15 Z706 15),Z5074,(R u15 Z706 15),(R u15 Z706 15)⟩,⟨Z1495,Z6010,Z1495,Z1495⟩,⟨Z2271,Z6734,Z2271,Z2271⟩,⟨Z3385,Z7502,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3686,(R Z7827 u110 110),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1002 68),(R Z5418 u96 96),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨Z1743,Z6224,Z1743,Z1743⟩,⟨Z2634,(R Z6978 u110 110),Z2634,Z2634⟩⟩,⟨⟨Z334,Z3873,Z334,Z334⟩,⟨(R (R u87 Z1180 87) u119 119),(R (R (R Z5610 u48 48) u96 96) u112 112),(R (R u87 Z1180 87) u119 119),(R (R u87 Z1180 87) u119 119)⟩,⟨Z1963,Z6409,Z1963,Z1963⟩,⟨(R u53 Z2818 53),Z7185,(R u53 Z2818 53),(R u53 Z2818 53)⟩⟩,⟨⟨Z546,Z4510,Z546,Z546⟩,⟨Z1370,(R (R Z5799 u48 48) u112 112),Z1370,Z1370⟩,⟨Z2147,Z6562,Z2147,Z2147⟩,⟨(R u121 (R u117 Z3142 117) 121),Z7372,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u15 Z722 15),(R (R (R Z5120 u48 48) u96 96) u112 112),(R u15 Z722 15),(R u15 Z722 15)⟩,⟨(R u78 Z1532 78),Z6060,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2319,Z6796,Z2319,Z2319⟩,⟨Z3471,Z7567,Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u4 Z155 4),Z3725,(R u4 Z155 4),(R u4 Z155 4)⟩,⟨(R u117 Z1056 117),(R (R Z5466 u48 48) u112 112),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1802,Z6274,Z1802,Z1802⟩,⟨(R u120 Z2693 120),(R Z7018 u110 110),(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u68 Z372 68),Z4126,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨(R u120 Z1224 120),(R Z5645 u96 96),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2002,Z6460,Z2002,Z2002⟩,⟨(R u57 Z2927 57),(R Z7223 u110 110),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u68 Z586 68),(R (R Z4594 u48 48) u112 112),(R u68 Z586 68),(R u68 Z586 68)⟩,⟨Z1400,(R (R Z5844 u48 48) u112 112),Z1400,Z1400⟩,⟨Z2194,Z6618,Z2194,Z2194⟩,⟨(R u64 Z3221 64),Z7428,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z5172 u48 48) u112 112),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u15 Z1563 15),Z6094,(R u15 Z1563 15),(R u15 Z1563 15)⟩,⟨(R (R Z2370 u14 14) u48 48),Z6853,(R (R Z2370 u14 14) u48 48),(R (R Z2370 u14 14) u48 48)⟩,⟨Z3527,Z7643,Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3585,Z7720,(R u1 Z14 1)⟩,⟨Z914,(R Z5350 u96 96),Z914,Z914⟩,⟨Z1617,Z6158,Z1617,Z1617⟩,⟨(R (R Z2450 u79 79) u112 112),Z6909,(R (R Z2450 u79 79) u112 112),(R (R Z2450 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z206 65),Z3780,(R u65 Z206 65),(R u65 Z206 65)⟩,⟨Z1113,Z5530,Z1113,Z1113⟩,⟨(R u53 Z1879 53),Z6326,(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2738 117),Z7076,(R u117 Z2738 117),(R u117 Z2738 117)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4320 u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1302,(R (R Z5718 u48 48) u112 112),Z1302,Z1302⟩,⟨(R Z2053 u56 56),Z6512,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u57 Z3002 57),Z7267,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u78 Z683 78),(R (R Z4671 u48 48) u112 112),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1447,Z5972,Z1447,Z1447⟩,⟨(R Z2236 u123 123),Z6682,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3353,Z7465,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3641,Z7760,(R u65 Z33 65)⟩,⟨Z970,(R (R Z5390 u48 48) u112 112),Z970,Z970⟩,⟨(R u65 Z1698 65),Z6197,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2576,Z6937,Z2576,Z2576⟩⟩,⟨⟨(R u78 Z263 78),Z3830,(R u78 Z263 78),(R u78 Z263 78)⟩,⟨(R u87 Z1157 87),Z5579,(R u87 Z1157 87),(R u87 Z1157 87)⟩,⟨Z1935,Z6366,Z1935,Z1935⟩,⟨(R u53 Z2763 53),Z7156,(R u53 Z2763 53),(R u53 Z2763 53)⟩⟩,⟨⟨Z490,(R (R (R Z4443 u48 48) u96 96) u112 112),Z490,Z490⟩,⟨(R Z1340 u122 122),Z5762,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R u121 Z2115 121),Z6542,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3098,Z7300,Z3098,Z3098⟩⟩,⟨⟨(R u15 Z710 15),Z5078,(R u15 Z710 15),(R u15 Z710 15)⟩,⟨Z1500,Z6030,Z1500,Z1500⟩,⟨(R (R Z2289 u100 100) u112 112),Z6752,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3417,Z7522,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3692,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u68 Z1010 68),Z5428,(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z1761 u100 100),Z6238,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R (R Z2660 u119 119) u123 123),Z6989,(R (R Z2660 u119 119) u123 123),(R (R Z2660 u119 119) u123 123)⟩⟩,⟨⟨(R u4 Z341 4),Z3877,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1196,(R Z5623 u96 96),Z1196,Z1196⟩,⟨(R Z1972 u110 110),Z6418,(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u120 Z2901 120),Z7192,(R u120 Z2901 120),(R u120 Z2901 120)⟩⟩,⟨⟨(R u4 Z555 4),(R (R Z4526 u48 48) u112 112),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨Z1378,Z5816,Z1378,Z1378⟩,⟨Z2157,Z6580,Z2157,Z2157⟩,⟨(R u64 Z3170 64),(R Z7392 u110 110),(R u64 Z3170 64),(R u64 Z3170 64)⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5131 u48 48) u112 112),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R u78 Z1536 78),Z6066,(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨Z2334,Z6823,Z2334,Z2334⟩,⟨Z3481,Z7595,Z3481,Z3481⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),Z3730,(R u68 Z160 68),(R u68 Z160 68)⟩,⟨(R u117 (R u87 Z1064 87) 117),(R (R Z5488 u48 48) u112 112),(R u117 (R u87 Z1064 87) 117),(R u117 (R u87 Z1064 87) 117)⟩,⟨(R Z1814 u100 100),Z6286,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2701,Z7037,Z2701,Z2701⟩⟩,⟨⟨(R u68 Z379 68),(R (R Z4162 u48 48) u112 112),(R u68 Z379 68),(R u68 Z379 68)⟩,⟨(R u57 Z1244 57),Z5663,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2007,Z6474,Z2007,Z2007⟩,⟨(R u121 Z2940 121),Z7229,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u68 Z592 68),Z4620,(R u68 Z592 68),(R u68 Z592 68)⟩,⟨Z1415,(R (R Z5851 u48 48) u112 112),Z1415,Z1415⟩,⟨Z2199,Z6634,Z2199,Z2199⟩,⟨(R (R Z3263 u119 119) u123 123),Z7435,(R (R Z3263 u119 119) u123 123),(R (R Z3263 u119 119) u123 123)⟩⟩,⟨⟨Z875,(R (R Z5177 u48 48) u112 112),Z875,Z875⟩,⟨(R u15 Z1572 15),Z6110,(R u15 Z1572 15),(R u15 Z1572 15)⟩,⟨Z2412,Z6884,Z2412,Z2412⟩,⟨Z3547,Z7661,Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3593,Z7736,(R u1 Z18 1)⟩,⟨(R Z938 u23 23),Z5367,(R Z938 u23 23),(R Z938 u23 23)⟩,⟨(R u64 Z1621 64),Z6173,(R u64 Z1621 64),(R u64 Z1621 64)⟩,⟨Z2507,Z6917,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z213 65),Z3786,(R u65 Z213 65),(R u65 Z213 65)⟩,⟨Z1117,Z5540,Z1117,Z1117⟩,⟨(R u117 Z1900 117),Z6332,(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2747 117),Z7092,(R u117 Z2747 117),(R u117 Z2747 117)⟩⟩,⟨⟨Z456,Z4364,Z456,Z456⟩,⟨Z1313,(R (R Z5732 u48 48) u112 112),Z1313,Z1313⟩,⟨(R u120 Z2059 120),(R Z6517 u110 110),(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨(R u57 Z3012 57),Z7275,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u78 Z690 78),Z4690,(R u78 Z690 78),(R u78 Z690 78)⟩,⟨Z1470,Z5986,Z1470,Z1470⟩,⟨Z2242,(R Z6694 u110 110),Z2242,Z2242⟩,⟨Z3372,Z7472,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3649,Z7779,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u4 Z980 4),(R (R Z5401 u48 48) u112 112),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨Z1712,Z6208,Z1712,Z1712⟩,⟨Z2598,(R Z6942 u110 110),Z2598,Z2598⟩⟩,⟨⟨Z277,Z3839,Z277,Z277⟩,⟨(R u87 Z1163 87),(R Z5590 u96 96),(R u87 Z1163 87),(R u87 Z1163 87)⟩,⟨Z1944,Z6378,Z1944,Z1944⟩,⟨(R u120 (R u117 Z2783 117) 120),Z7173,(R u120 (R u117 Z2783 117) 120),(R u120 (R u117 Z2783 117) 120)⟩⟩,⟨⟨Z517,(R Z4464 u96 96),Z517,Z517⟩,⟨Z1348,(R (R Z5772 u48 48) u112 112),Z1348,Z1348⟩,⟨(R u121 Z2123 121),Z6548,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R Z3102 u122 122) u123 123),Z7340,(R (R Z3102 u122 122) u123 123),(R (R Z3102 u122 122) u123 123)⟩⟩,⟨⟨(R u15 Z714 15),Z5083,(R u15 Z714 15),(R u15 Z714 15)⟩,⟨Z1505,Z6040,Z1505,Z1505⟩,⟨(R (R Z2294 u100 100) u112 112),Z6764,(R (R Z2294 u100 100) u112 112),(R (R Z2294 u100 100) u112 112)⟩,⟨Z3424,Z7526,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3710,(R u4 Z144 4),(R u4 Z144 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z5436 u48 48) u96 96) u112 112),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1765,Z6250,Z1765,Z1765⟩,⟨Z2668,Z6996,Z2668,Z2668⟩⟩,⟨⟨(R u4 Z351 4),Z3881,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨(R (R Z1207 u23 23) u56 56),(R Z5631 u96 96),(R (R Z1207 u23 23) u56 56),(R (R Z1207 u23 23) u56 56)⟩,⟨(R Z1976 u110 110),Z6428,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u120 (R Z2908 u119 119) 120),(R Z7198 u110 110),(R u120 (R Z2908 u119 119) 120),(R u120 (R Z2908 u119 119) 120)⟩⟩,⟨⟨(R u4 Z563 4),Z4549,(R u4 Z563 4),(R u4 Z563 4)⟩,⟨(R Z1389 u123 123),(R (R Z5821 u48 48) u112 112),(R Z1389 u123 123),(R Z1389 u123 123)⟩,⟨Z2171,Z6592,Z2171,Z2171⟩,⟨(R u64 Z3174 64),Z7401,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩,⟨⟨(R (R (R Z809 u79 79) u96 96) u112 112),Z5142,(R (R (R Z809 u79 79) u96 96) u112 112),(R (R (R Z809 u79 79) u96 96) u112 112)⟩,⟨(R u78 Z1546 78),Z6078,(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R Z2344 u110 110),Z6833,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3493,(R Z7627 u110 110),Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),Z3737,(R u68 Z165 68),(R u68 Z165 68)⟩,⟨Z1076,Z5494,Z1076,Z1076⟩,⟨(R u4 Z1822 4),Z6302,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2716 u100 100),Z7044,(R Z2716 u100 100),(R Z2716 u100 100)⟩⟩,⟨⟨(R u1 Z392 1),Z4184,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u121 Z1270 121),(R (R Z5680 u48 48) u112 112),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2014,Z6482,Z2014,Z2014⟩,⟨(R u121 Z2944 121),Z7239,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u15 Z615 15),(R (R Z4650 u48 48) u112 112),(R u15 Z615 15),(R u15 Z615 15)⟩,⟨Z1423,Z5862,Z1423,Z1423⟩,⟨Z2214,Z6642,Z2214,Z2214⟩,⟨(R u64 Z3277 64),(R Z7440 u110 110),(R u64 Z3277 64),(R u64 Z3277 64)⟩⟩,⟨⟨Z885,Z5317,Z885,Z885⟩,⟨(R u87 Z1597 87),Z6122,(R u87 Z1597 87),(R u87 Z1597 87)⟩,⟨(R u15 Z2416 15),Z6891,(R u15 Z2416 15),(R u15 Z2416 15)⟩,⟨Z3564,Z7688,Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,Z7743,(R u65 Z25 65)⟩,⟨(R Z943 u23 23),Z5372,(R Z943 u23 23),(R Z943 u23 23)⟩,⟨(R u64 Z1625 64),Z6182,(R u64 Z1625 64),(R u64 Z1625 64)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z6923,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩⟩,⟨⟨Z225,Z3793,Z225,Z225⟩,⟨Z1122,Z5556,Z1122,Z1122⟩,⟨(R u117 Z1909 117),Z6340,(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u117 Z2751 117),(R Z7124 u110 110),(R u117 Z2751 117),(R u117 Z2751 117)⟩⟩,⟨⟨(R Z465 u14 14),Z4416,(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1325,Z5738,Z1325,Z1325⟩,⟨(R (R Z2078 u100 100) u112 112),Z6524,(R (R Z2078 u100 100) u112 112),(R (R Z2078 u100 100) u112 112)⟩,⟨Z3052,(R Z7283 u110 110),Z3052,Z3052⟩⟩,⟨⟨(R (R u78 Z700 78) u110 110),Z4708,(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1474,Z5998,Z1474,Z1474⟩,⟨(R Z2265 u48 48),Z6719,(R Z2265 u48 48),(R Z2265 u48 48)⟩,⟨Z3378,(R Z7483 u110 110),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3675,Z7794,(R u68 (R u65 Z64 65) 68)⟩,⟨(R u4 Z987 4),Z5410,(R u4 Z987 4),(R u4 Z987 4)⟩,⟨Z1734,Z6214,Z1734,Z1734⟩,⟨(R Z2608 u122 122),Z6960,(R Z2608 u122 122),(R Z2608 u122 122)⟩⟩,⟨⟨(R u87 Z310 87),Z3860,(R u87 Z310 87),(R u87 Z310 87)⟩,⟨(R u87 Z1172 87),(R Z5597 u96 96),(R u87 Z1172 87),(R u87 Z1172 87)⟩,⟨Z1951,(R Z6388 u110 110),Z1951,Z1951⟩,⟨(R u117 Z2787 117),Z7179,(R u117 Z2787 117),(R u117 Z2787 117)⟩⟩,⟨⟨(R Z541 u79 79),(R (R Z4486 u48 48) u112 112),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨Z1363,Z5787,Z1363,Z1363⟩,⟨Z2131,(R Z6553 u110 110),Z2131,Z2131⟩,⟨(R u57 (R u53 Z3116 53) 57),Z7353,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R u15 Z718 15),(R (R Z5108 u48 48) u112 112),(R u15 Z718 15),(R u15 Z718 15)⟩,⟨Z1513,Z6050,Z1513,Z1513⟩,⟨Z2304,Z6785,Z2304,Z2304⟩,⟨Z3465,Z7549,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),Z3719,(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u53 Z1033 53),(R (R Z5447 u48 48) u112 112),(R u53 Z1033 53),(R u53 Z1033 53)⟩,⟨Z1788,Z6262,Z1788,Z1788⟩,⟨(R Z2689 u56 56),Z7006,(R Z2689 u56 56),(R Z2689 u56 56)⟩⟩,⟨⟨(R u68 Z365 68),Z3885,(R u68 Z365 68),(R u68 Z365 68)⟩,⟨(R u120 (R u87 Z1212 87) 120),(R (R (R Z5636 u48 48) u96 96) u112 112),(R u120 (R u87 Z1212 87) 120),(R u120 (R u87 Z1212 87) 120)⟩,⟨Z1985,Z6442,Z1985,Z1985⟩,⟨(R u57 Z2918 57),Z7212,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u68 Z577 68),(R (R Z4562 u48 48) u112 112),(R u68 Z577 68),(R u68 Z577 68)⟩,⟨Z1394,(R (R Z5838 u48 48) u112 112),Z1394,Z1394⟩,⟨(R Z2186 u122 122),Z6610,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R Z3207 u110 110) u122 122) u128 128),Z7423,(R (R (R Z3207 u110 110) u122 122) u128 128),(R (R (R Z3207 u110 110) u122 122) u128 128)⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z5150 u48 48) u112 112),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u15 Z1556 15),(R Z6086 u110 110),(R u15 Z1556 15),(R u15 Z1556 15)⟩,⟨Z2353,Z6839,Z2353,Z2353⟩,⟨Z3500,Z7637,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),Z3745,(R u68 Z171 68),(R u68 Z171 68)⟩,⟨Z1093,Z5508,Z1093,Z1093⟩,⟨(R u4 Z1831 4),Z6310,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2725 53),Z7050,(R u53 Z2725 53),(R u53 Z2725 53)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4264 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u121 Z1277 121),(R (R Z5688 u48 48) u112 112),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2024 u119 119),Z6494,(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u57 Z2949 57),Z7246,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u78 Z632 78),(R (R Z4662 u48 48) u112 112),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1435,Z5923,Z1435,Z1435⟩,⟨Z2219,Z6656,Z2219,Z2219⟩,⟨Z3321,Z7446,Z3321,Z3321⟩⟩,⟨⟨Z895,(R Z5327 u96 96),Z895,Z895⟩,⟨Z1609,Z6134,Z1609,Z1609⟩,⟨(R u15 Z2420 15),(R Z6897 u110 110),(R u15 Z2420 15),(R u15 Z2420 15)⟩,⟨Z3570,Z7695,Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3581,(R Z7708 u110 110),(R u1 Z9 1)⟩,⟨Z908,(R Z5340 u96 96),Z908,Z908⟩,⟨Z1614,Z6150,Z1614,Z1614⟩,⟨Z2444,Z6906,Z2444,Z2444⟩⟩,⟨⟨(R u1 Z181 1),Z3775,(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1104,(R Z5519 u96 96),Z1104,Z1104⟩,⟨(R u4 Z1838 4),Z6320,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2732 53),Z7070,(R u53 Z2732 53),(R u53 Z2732 53)⟩⟩,⟨⟨(R u65 Z427 65),Z4308,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1293,Z5706,Z1293,Z1293⟩,⟨Z2030,Z6506,Z2030,Z2030⟩,⟨(R u57 Z2954 57),Z7254,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u78 Z679 78),(R (R Z4668 u48 48) u112 112),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1444,Z5962,Z1444,Z1444⟩,⟨Z2228,(R Z6674 u110 110),Z2228,Z2228⟩,⟨Z3341,Z7458,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3635,Z7751,(R u65 Z30 65)⟩,⟨(R u87 Z956 87),(R (R Z5383 u48 48) u112 112),(R u87 Z956 87),(R u87 Z956 87)⟩,⟨(R u65 Z1689 65),Z6193,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2560,Z6934,Z2560,Z2560⟩⟩,⟨⟨(R Z253 u14 14),Z3801,(R Z253 u14 14),(R Z253 u14 14)⟩,⟨Z1127,(R (R Z5569 u48 48) u112 112),Z1127,Z1127⟩,⟨Z1919,Z6361,Z1919,Z1919⟩,⟨(R u53 Z2760 53),Z7142,(R u53 Z2760 53),(R u53 Z2760 53)⟩⟩,⟨⟨(R u78 Z479 78),(R Z4440 u96 96),(R u78 Z479 78),(R u78 Z479 78)⟩,⟨(R Z1337 u122 122),Z5755,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u57 Z2100 57),Z6537,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u64 Z3071 64),Z7297,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u15 Z707 15),(R Z5075 u96 96),(R u15 Z707 15),(R u15 Z707 15)⟩,⟨Z1497,(R Z6014 u110 110),Z1497,Z1497⟩,⟨Z2272,Z6745,Z2272,Z2272⟩,⟨Z3412,Z7506,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3689,(R Z7837 u110 110),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1004 68),Z5420,(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨Z1746,Z6226,Z1746,Z1746⟩,⟨Z2635,Z6979,Z2635,Z2635⟩⟩,⟨⟨(R u4 Z335 4),Z3874,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨(R (R u87 Z1181 87) u119 119),(R Z5615 u96 96),(R (R u87 Z1181 87) u119 119),(R (R u87 Z1181 87) u119 119)⟩,⟨Z1966,Z6410,Z1966,Z1966⟩,⟨(R u53 Z2820 53),Z7189,(R u53 Z2820 53),(R u53 Z2820 53)⟩⟩,⟨⟨(R u4 Z548 4),Z4511,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨Z1372,(R (R Z5800 u48 48) u112 112),Z1372,Z1372⟩,⟨Z2149,Z6564,Z2149,Z2149⟩,⟨(R u121 (R u117 Z3148 117) 121),(R Z7373 u110 110),(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u15 Z723 15),(R Z5125 u96 96),(R u15 Z723 15),(R u15 Z723 15)⟩,⟨Z1533,Z6061,Z1533,Z1533⟩,⟨Z2320,Z6800,Z2320,Z2320⟩,⟨Z3472,Z7578,Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u4 Z156 4),Z3726,(R u4 Z156 4),(R u4 Z156 4)⟩,⟨(R u117 Z1058 117),(R (R Z5474 u48 48) u112 112),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1803,(R Z6278 u110 110),Z1803,Z1803⟩,⟨Z2694,Z7025,Z2694,Z2694⟩⟩,⟨⟨(R u68 Z373 68),Z4128,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1235,(R Z5646 u96 96),Z1235,Z1235⟩,⟨Z2003,Z6462,Z2003,Z2003⟩,⟨(R u57 Z2928 57),Z7224,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u68 Z587 68),(R (R Z4596 u48 48) u112 112),(R u68 Z587 68),(R u68 Z587 68)⟩,⟨Z1401,(R (R Z5845 u48 48) u112 112),Z1401,Z1401⟩,⟨Z2196,Z6622,Z2196,Z2196⟩,⟨Z3237,(R Z7430 u110 110),Z3237,Z3237⟩⟩,⟨⟨Z859,(R (R Z5173 u48 48) u112 112),Z859,Z859⟩,⟨(R u15 Z1565 15),Z6101,(R u15 Z1565 15),(R u15 Z1565 15)⟩,⟨(R (R Z2372 u14 14) u48 48),Z6860,(R (R Z2372 u14 14) u48 48),(R (R Z2372 u14 14) u48 48)⟩,⟨Z3530,(R Z7648 u110 110),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3586,(R Z7723 u110 110),(R u1 Z15 1)⟩,⟨Z915,(R Z5351 u96 96),Z915,Z915⟩,⟨Z1618,Z6162,Z1618,Z1618⟩,⟨(R (R Z2451 u79 79) u112 112),Z6910,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z207 65),Z3782,(R u65 Z207 65),(R u65 Z207 65)⟩,⟨Z1114,Z5531,Z1114,Z1114⟩,⟨(R u53 Z1885 53),Z6328,(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2739 117),(R Z7078 u110 110),(R u117 Z2739 117),(R u117 Z2739 117)⟩⟩,⟨⟨Z436,Z4328,Z436,Z436⟩,⟨Z1305,Z5723,Z1305,Z1305⟩,⟨(R (R Z2054 u48 48) u56 56),Z6513,(R (R Z2054 u48 48) u56 56),(R (R Z2054 u48 48) u56 56)⟩,⟨(R u57 Z3003 57),(R Z7268 u110 110),(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u78 Z684 78),(R (R Z4672 u48 48) u112 112),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1450,Z5974,Z1450,Z1450⟩,⟨(R Z2238 u123 123),(R Z6689 u110 110),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3355,Z7466,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3642,Z7761,(R u65 Z34 65)⟩,⟨(R u4 Z973 4),(R (R Z5397 u48 48) u112 112),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u65 Z1700 65),Z6198,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2581,Z6938,Z2581,Z2581⟩⟩,⟨⟨(R u78 Z268 78),Z3833,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u87 Z1158 87),Z5585,(R u87 Z1158 87),(R u87 Z1158 87)⟩,⟨Z1937,Z6368,Z1937,Z1937⟩,⟨(R u120 (R u117 Z2780 117) 120),Z7158,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩⟩,⟨⟨Z493,(R (R (R Z4444 u48 48) u96 96) u112 112),Z493,Z493⟩,⟨Z1341,(R (R Z5768 u48 48) u112 112),Z1341,Z1341⟩,⟨(R u121 Z2117 121),Z6544,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z7303 u110 110),(R (R (R Z3099 u122 122) u123 123) u128 128),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u15 Z711 15),Z5080,(R u15 Z711 15),(R u15 Z711 15)⟩,⟨Z1501,Z6034,Z1501,Z1501⟩,⟨(R (R Z2290 u100 100) u112 112),Z6754,(R (R Z2290 u100 100) u112 112),(R (R Z2290 u100 100) u112 112)⟩,⟨Z3418,Z7523,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3694,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨(R u68 Z1012 68),Z5429,(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z1762 u100 100),Z6242,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2661 u119 119) u123 123),Z6990,(R (R Z2661 u119 119) u123 123),(R (R Z2661 u119 119) u123 123)⟩⟩,⟨⟨(R u4 Z345 4),Z3878,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨(R Z1203 u23 23),(R Z5624 u96 96),(R Z1203 u23 23),(R Z1203 u23 23)⟩,⟨Z1973,Z6422,Z1973,Z1973⟩,⟨(R u120 Z2904 120),Z7193,(R u120 Z2904 120),(R u120 Z2904 120)⟩⟩,⟨⟨(R u4 Z557 4),(R (R Z4528 u48 48) u112 112),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨Z1379,(R (R Z5817 u48 48) u112 112),Z1379,Z1379⟩,⟨Z2161,Z6581,Z2161,Z2161⟩,⟨(R u64 Z3171 64),Z7398,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z758,Z5135,Z758,Z758⟩,⟨(R u78 Z1543 78),Z6070,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2336,(R Z6825 u110 110),Z2336,Z2336⟩,⟨Z3488,(R Z7601 u110 110),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),Z3732,(R u68 Z161 68),(R u68 Z161 68)⟩,⟨(R u117 (R u87 Z1065 87) 117),(R (R Z5491 u48 48) u112 112),(R u117 (R u87 Z1065 87) 117),(R u117 (R u87 Z1065 87) 117)⟩,⟨(R Z1815 u100 100),Z6294,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2703 120),Z7038,(R u120 Z2703 120),(R u120 Z2703 120)⟩⟩,⟨⟨Z384,(R (R Z4163 u48 48) u112 112),Z384,Z384⟩,⟨(R u57 Z1248 57),(R (R Z5665 u48 48) u112 112),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2008,Z6476,Z2008,Z2008⟩,⟨(R u121 Z2941 121),(R Z7234 u110 110),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z599,(R (R Z4624 u48 48) u112 112),Z599,Z599⟩,⟨Z1418,(R (R Z5852 u48 48) u112 112),Z1418,Z1418⟩,⟨Z2207,Z6636,Z2207,Z2207⟩,⟨(R u64 Z3265 64),Z7437,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨Z877,Z5185,Z877,Z877⟩,⟨(R u87 Z1590 87),Z6112,(R u87 Z1590 87),(R u87 Z1590 87)⟩,⟨Z2413,Z6885,Z2413,Z2413⟩,⟨Z3548,(R Z7663 u110 110),Z3548,Z3548⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3594,(R Z7737 u110 110),(R u65 Z20 65)⟩,⟨(R Z940 u23 23),Z5368,(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R u64 Z1622 64),Z6174,(R u64 Z1622 64),(R u64 Z1622 64)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z6920,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩⟩,⟨⟨(R u65 Z214 65),Z3787,(R u65 Z214 65),(R u65 Z214 65)⟩,⟨Z1118,Z5541,Z1118,Z1118⟩,⟨(R u117 Z1903 117),(R Z6334 u110 110),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2748 117),Z7107,(R u117 Z2748 117),(R u117 Z2748 117)⟩⟩,⟨⟨(R Z461 u14 14),(R Z4372 u96 96),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1315,(R (R Z5735 u48 48) u112 112),Z1315,Z1315⟩,⟨Z2060,(R Z6518 u110 110),Z2060,Z2060⟩,⟨(R u57 Z3013 57),(R Z7279 u110 110),(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u78 Z692 78),Z4692,(R u78 Z692 78),(R u78 Z692 78)⟩,⟨Z1471,Z5989,Z1471,Z1471⟩,⟨Z2245,Z6702,Z2245,Z2245⟩,⟨Z3373,(R Z7475 u110 110),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3651,Z7784,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u4 Z982 4),(R (R Z5402 u48 48) u112 112),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z1720,Z6210,Z1720,Z1720⟩,⟨Z2602,Z6943,Z2602,Z2602⟩⟩,⟨⟨Z281,Z3840,Z281,Z281⟩,⟨(R u87 Z1166 87),(R (R (R Z5591 u48 48) u96 96) u112 112),(R u87 Z1166 87),(R u87 Z1166 87)⟩,⟨Z1945,Z6382,Z1945,Z1945⟩,⟨(R u117 Z2784 117),Z7176,(R u117 Z2784 117),(R u117 Z2784 117)⟩⟩,⟨⟨Z523,(R Z4466 u96 96),Z523,Z523⟩,⟨Z1349,(R (R Z5773 u48 48) u112 112),Z1349,Z1349⟩,⟨(R u121 Z2125 121),Z6549,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3104 u122 122) u128 128),Z7343,(R (R Z3104 u122 122) u128 128),(R (R Z3104 u122 122) u128 128)⟩⟩,⟨⟨(R u15 Z715 15),Z5087,(R u15 Z715 15),(R u15 Z715 15)⟩,⟨Z1507,Z6042,Z1507,Z1507⟩,⟨Z2295,Z6776,Z2295,Z2295⟩,⟨Z3428,(R Z7527 u110 110),Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u4 Z145 4),Z3712,(R u4 Z145 4),(R u4 Z145 4)⟩,⟨Z1023,(R Z5438 u96 96),Z1023,Z1023⟩,⟨Z1773,Z6252,Z1773,Z1773⟩,⟨Z2669,(R Z6997 u110 110),Z2669,Z2669⟩⟩,⟨⟨(R u4 Z352 4),Z3882,(R u4 Z352 4),(R u4 Z352 4)⟩,⟨(R Z1208 u56 56),(R (R (R Z5632 u48 48) u96 96) u112 112),(R Z1208 u56 56),(R Z1208 u56 56)⟩,⟨Z1977,Z6430,Z1977,Z1977⟩,⟨(R (R u120 (R Z2909 u119 119) 120) u128 128),Z7199,(R (R u120 (R Z2909 u119 119) 120) u128 128),(R (R u120 (R Z2909 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u4 Z564 4),Z4551,(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R Z1390 u123 123),(R (R Z5822 u48 48) u112 112),(R Z1390 u123 123),(R Z1390 u123 123)⟩,⟨Z2177,Z6594,Z2177,Z2177⟩,⟨Z3183,Z7411,Z3183,Z3183⟩⟩,⟨⟨(R u1 Z814 1),Z5143,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1548 u96 96),Z6080,(R Z1548 u96 96),(R Z1548 u96 96)⟩,⟨(R Z2345 u110 110),Z6834,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3495,Z7633,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),Z3738,(R u68 Z166 68),(R u68 Z166 68)⟩,⟨Z1087,Z5496,Z1087,Z1087⟩,⟨(R u4 Z1825 4),Z6304,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2722 53),Z7045,(R u53 Z2722 53),(R u53 Z2722 53)⟩⟩,⟨⟨(R u1 Z395 1),Z4186,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u121 Z1271 121),Z5685,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2016,Z6484,Z2016,Z2016⟩,⟨(R (R (R u121 Z2945 121) u122 122) u123 123),Z7241,(R (R (R u121 Z2945 121) u122 122) u123 123),(R (R (R u121 Z2945 121) u122 122) u123 123)⟩⟩,⟨⟨Z618,(R (R Z4652 u48 48) u112 112),Z618,Z618⟩,⟨Z1424,Z5868,Z1424,Z1424⟩,⟨Z2215,Z6644,Z2215,Z2215⟩,⟨(R u64 (R (R Z3289 u48 48) u56 56) 64),Z7441,(R u64 (R (R Z3289 u48 48) u56 56) 64),(R u64 (R (R Z3289 u48 48) u56 56) 64)⟩⟩,⟨⟨Z887,(R (R Z5320 u48 48) u112 112),Z887,Z887⟩,⟨(R (R Z1602 u79 79) u96 96),Z6126,(R (R Z1602 u79 79) u96 96),(R (R Z1602 u79 79) u96 96)⟩,⟨(R u15 Z2417 15),Z6893,(R u15 Z2417 15),(R u15 Z2417 15)⟩,⟨Z3566,Z7692,Z3566,Z3566⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R Z7744 u110 110),(R u65 Z26 65)⟩,⟨(R u87 Z944 87),Z5374,(R u87 Z944 87),(R u87 Z944 87)⟩,⟨(R u64 Z1626 64),Z6185,(R u64 Z1626 64),(R u64 Z1626 64)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z6924,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩⟩,⟨⟨Z228,Z3794,Z228,Z228⟩,⟨Z1123,Z5557,Z1123,Z1123⟩,⟨(R u117 Z1911 117),Z6342,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R (R u117 Z2752 117) u119 119),Z7128,(R (R u117 Z2752 117) u119 119),(R (R u117 Z2752 117) u119 119)⟩⟩,⟨⟨(R Z466 u14 14),Z4418,(R Z466 u14 14),(R Z466 u14 14)⟩,⟨Z1326,Z5741,Z1326,Z1326⟩,⟨Z2083,Z6526,Z2083,Z2083⟩,⟨Z3061,(R Z7287 u110 110),Z3061,Z3061⟩⟩,⟨⟨(R (R u78 Z701 78) u110 110),Z4730,(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1476,Z6002,Z1476,Z1476⟩,⟨Z2266,Z6721,Z2266,Z2266⟩,⟨Z3380,Z7490,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3677,(R Z7799 u110 110),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u4 Z989 4),Z5411,(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z1735,(R Z6218 u110 110),Z1735,Z1735⟩,⟨(R Z2611 u122 122),Z6964,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u87 Z317 87),Z3861,(R u87 Z317 87),(R u87 Z317 87)⟩,⟨(R (R u87 Z1177 87) u119 119),(R (R (R Z5601 u48 48) u96 96) u112 112),(R (R u87 Z1177 87) u119 119),(R (R u87 Z1177 87) u119 119)⟩,⟨Z1954,Z6394,Z1954,Z1954⟩,⟨(R u117 Z2788 117),Z7180,(R u117 Z2788 117),(R u117 Z2788 117)⟩⟩,⟨⟨Z543,(R (R Z4488 u48 48) u112 112),Z543,Z543⟩,⟨Z1364,(R (R Z5789 u48 48) u112 112),Z1364,Z1364⟩,⟨Z2136,(R Z6554 u110 110),Z2136,Z2136⟩,⟨(R u57 (R u53 Z3122 53) 57),Z7356,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨(R u15 Z719 15),Z5114,(R u15 Z719 15),(R u15 Z719 15)⟩,⟨Z1515,Z6052,Z1515,Z1515⟩,⟨Z2306,Z6787,Z2306,Z2306⟩,⟨Z3467,Z7554,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),Z3721,(R u4 Z152 4),(R u4 Z152 4)⟩,⟨(R u53 Z1041 53),Z5453,(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z1789,Z6266,Z1789,Z1789⟩,⟨Z2690,Z7011,Z2690,Z2690⟩⟩,⟨⟨(R u68 Z366 68),Z3886,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R u120 (R u87 Z1215 87) 120),(R (R (R Z5637 u48 48) u96 96) u112 112),(R u120 (R u87 Z1215 87) 120),(R u120 (R u87 Z1215 87) 120)⟩,⟨Z1986,Z6450,Z1986,Z1986⟩,⟨(R u57 Z2921 57),Z7216,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u68 Z580 68),(R (R Z4563 u48 48) u112 112),(R u68 Z580 68),(R u68 Z580 68)⟩,⟨Z1395,(R (R Z5840 u48 48) u112 112),Z1395,Z1395⟩,⟨(R (R Z2187 u110 110) u122 122),Z6612,(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R (R Z3209 u110 110) u122 122),Z7424,(R (R Z3209 u110 110) u122 122),(R (R Z3209 u110 110) u122 122)⟩⟩,⟨⟨(R u65 Z845 65),(R (R Z5158 u48 48) u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1557,(R Z6088 u110 110),Z1557,Z1557⟩,⟨Z2354,Z6840,Z2354,Z2354⟩,⟨Z3501,Z7638,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R (R u68 Z174 68) u100 100),Z3746,(R (R u68 Z174 68) u100 100),(R (R u68 Z174 68) u100 100)⟩,⟨Z1098,(R Z5509 u96 96),Z1098,Z1098⟩,⟨(R u4 Z1833 4),Z6312,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2726 53),Z7053,(R u53 Z2726 53),(R u53 Z2726 53)⟩⟩,⟨⟨(R u65 Z418 65),Z4272,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1279 121),(R (R Z5690 u48 48) u112 112),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2026 u119 119),Z6496,(R Z2026 u119 119),(R Z2026 u119 119)⟩,⟨(R u57 Z2950 57),Z7248,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u78 Z633 78),(R (R Z4664 u48 48) u112 112),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1436,(R Z5939 u110 110),Z1436,Z1436⟩,⟨Z2220,(R Z6658 u110 110),Z2220,Z2220⟩,⟨Z3323,Z7448,Z3323,Z3323⟩⟩,⟨⟨Z899,Z5329,Z899,Z899⟩,⟨(R u64 Z1610 64),Z6136,(R u64 Z1610 64),(R u64 Z1610 64)⟩,⟨(R u15 Z2421 15),Z6898,(R u15 Z2421 15),(R u15 Z2421 15)⟩,⟨Z3574,Z7700,Z3574,Z3574⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3582,Z7712,(R u1 Z10 1)⟩,⟨Z911,(R (R (R Z5345 u48 48) u96 96) u112 112),Z911,Z911⟩,⟨(R u64 Z1615 64),(R Z6154 u110 110),(R u64 Z1615 64),(R u64 Z1615 64)⟩,⟨(R Z2448 u112 112),Z6907,(R Z2448 u112 112),(R Z2448 u112 112)⟩⟩,⟨⟨(R u1 Z186 1),Z3776,(R u1 Z186 1),(R u1 Z186 1)⟩,⟨Z1105,(R Z5520 u96 96),Z1105,Z1105⟩,⟨Z1871,Z6322,Z1871,Z1871⟩,⟨(R u53 Z2735 53),Z7071,(R u53 Z2735 53),(R u53 Z2735 53)⟩⟩,⟨⟨(R u65 Z428 65),Z4310,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1299,Z5707,Z1299,Z1299⟩,⟨Z2031,Z6508,Z2031,Z2031⟩,⟨(R u57 Z2955 57),(R Z7261 u110 110),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u78 Z680 78),(R (R Z4669 u48 48) u112 112),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R Z1445 u96 96),Z5966,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2230,(R Z6676 u110 110),Z2230,Z2230⟩,⟨Z3351,Z7462,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,Z7756,(R u65 Z31 65)⟩,⟨(R u87 Z961 87),Z5387,(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u65 Z1692 65),Z6194,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2572,Z6935,Z2572,Z2572⟩⟩,⟨⟨(R Z254 u14 14),Z3806,(R Z254 u14 14),(R Z254 u14 14)⟩,⟨Z1128,(R (R Z5570 u48 48) u112 112),Z1128,Z1128⟩,⟨Z1924,Z6362,Z1924,Z1924⟩,⟨(R u53 Z2761 53),Z7150,(R u53 Z2761 53),(R u53 Z2761 53)⟩⟩,⟨⟨Z482,(R (R (R Z4441 u48 48) u96 96) u112 112),Z482,Z482⟩,⟨(R Z1338 u122 122),Z5760,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u57 Z2102 57),Z6538,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3072,Z7298,Z3072,Z3072⟩⟩,⟨⟨(R u15 Z708 15),Z5076,(R u15 Z708 15),(R u15 Z708 15)⟩,⟨Z1498,Z6018,Z1498,Z1498⟩,⟨Z2278,Z6748,Z2278,Z2278⟩,⟨Z3413,Z7509,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3690,(R Z7843 u110 110),(R u4 (R u1 Z92 1) 4)⟩,⟨(R u68 Z1006 68),Z5422,(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z1755,Z6234,Z1755,Z1755⟩,⟨Z2639,Z6982,Z2639,Z2639⟩⟩,⟨⟨(R u4 Z339 4),Z3875,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1182,(R Z5616 u96 96),Z1182,Z1182⟩,⟨Z1969,Z6412,Z1969,Z1969⟩,⟨(R u120 Z2897 120),Z7190,(R u120 Z2897 120),(R u120 Z2897 120)⟩⟩,⟨⟨(R u4 Z551 4),Z4512,(R u4 Z551 4),(R u4 Z551 4)⟩,⟨Z1373,(R (R Z5801 u48 48) u112 112),Z1373,Z1373⟩,⟨Z2151,Z6570,Z2151,Z2151⟩,⟨(R u121 (R u117 Z3149 117) 121),Z7380,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨(R u15 Z724 15),(R Z5126 u96 96),(R u15 Z724 15),(R u15 Z724 15)⟩,⟨(R u78 Z1534 78),Z6062,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨Z2321,Z6803,Z2321,Z2321⟩,⟨Z3475,(R Z7584 u110 110),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R u4 Z157 4),Z3727,(R u4 Z157 4),(R u4 Z157 4)⟩,⟨(R u117 Z1059 117),Z5479,(R u117 Z1059 117),(R u117 Z1059 117)⟩,⟨Z1808,Z6282,Z1808,Z1808⟩,⟨(R u120 Z2697 120),(R Z7027 u110 110),(R u120 Z2697 120),(R u120 Z2697 120)⟩⟩,⟨⟨(R u68 Z377 68),Z4136,(R u68 Z377 68),(R u68 Z377 68)⟩,⟨(R u57 Z1239 57),(R Z5652 u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2004,Z6466,Z2004,Z2004⟩,⟨(R u57 Z2929 57),Z7227,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u68 Z589 68),Z4600,(R u68 Z589 68),(R u68 Z589 68)⟩,⟨Z1407,(R (R Z5846 u48 48) u112 112),Z1407,Z1407⟩,⟨Z2197,Z6630,Z2197,Z2197⟩,⟨(R (R (R Z3258 u119 119) u123 123) u128 128),Z7431,(R (R (R Z3258 u119 119) u123 123) u128 128),(R (R (R Z3258 u119 119) u123 123) u128 128)⟩⟩,⟨⟨Z864,(R (R Z5175 u48 48) u112 112),Z864,Z864⟩,⟨Z1566,Z6102,Z1566,Z1566⟩,⟨(R (R Z2374 u14 14) u48 48),Z6871,(R (R Z2374 u14 14) u48 48),(R (R Z2374 u14 14) u48 48)⟩,⟨Z3531,Z7649,Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3589,(R Z7727 u110 110),(R u1 Z16 1)⟩,⟨Z916,(R (R Z5356 u48 48) u112 112),Z916,Z916⟩,⟨(R u64 Z1619 64),Z6170,(R u64 Z1619 64),(R u64 Z1619 64)⟩,⟨(R (R Z2452 u79 79) u112 112),(R Z6913 u110 110),(R (R Z2452 u79 79) u112 112),(R (R Z2452 u79 79) u112 112)⟩⟩,⟨⟨(R u65 Z208 65),Z3783,(R u65 Z208 65),(R u65 Z208 65)⟩,⟨Z1115,(R (R Z5535 u48 48) u112 112),Z1115,Z1115⟩,⟨(R u53 Z1888 53),Z6329,(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2740 117),Z7079,(R u117 Z2740 117),(R u117 Z2740 117)⟩⟩,⟨⟨Z440,(R (R Z4342 u48 48) u112 112),Z440,Z440⟩,⟨Z1310,(R (R Z5725 u48 48) u112 112),Z1310,Z1310⟩,⟨(R (R Z2055 u48 48) u56 56),Z6514,(R (R Z2055 u48 48) u56 56),(R (R Z2055 u48 48) u56 56)⟩,⟨(R u57 Z3010 57),Z7269,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u78 Z686 78),Z4674,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1464,Z5978,Z1464,Z1464⟩,⟨(R Z2239 u123 123),(R Z6690 u110 110),(R Z2239 u123 123),(R Z2239 u123 123)⟩,⟨Z3357,Z7468,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3644,(R Z7763 u110 110),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z976 4),(R (R Z5398 u48 48) u112 112),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u65 Z1703 65),Z6202,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2582,Z6939,Z2582,Z2582⟩⟩,⟨⟨(R u78 Z269 78),Z3835,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u87 Z1160 87),Z5586,(R u87 Z1160 87),(R u87 Z1160 87)⟩,⟨Z1939,Z6370,Z1939,Z1939⟩,⟨(R u120 (R u117 Z2781 117) 120),Z7160,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩⟩,⟨⟨(R u15 Z500 15),(R Z4448 u96 96),(R u15 Z500 15),(R u15 Z500 15)⟩,⟨Z1346,(R (R Z5769 u48 48) u112 112),Z1346,Z1346⟩,⟨(R u121 Z2119 121),Z6545,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R (R Z3100 u122 122) u123 123) u128 128),Z7304,(R (R (R Z3100 u122 122) u123 123) u128 128),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩⟩,⟨⟨(R u15 Z712 15),(R (R Z5081 u48 48) u112 112),(R u15 Z712 15),(R u15 Z712 15)⟩,⟨Z1502,Z6036,Z1502,Z1502⟩,⟨(R Z2292 u100 100),(R Z6760 u110 110),(R Z2292 u100 100),(R Z2292 u100 100)⟩,⟨Z3420,Z7524,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3696,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨(R u68 Z1013 68),(R Z5432 u96 96),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z1763,Z6246,Z1763,Z1763⟩,⟨(R (R Z2665 u119 119) u123 123),Z6992,(R (R Z2665 u119 119) u123 123),(R (R Z2665 u119 119) u123 123)⟩⟩,⟨⟨(R u4 Z346 4),Z3879,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨(R (R Z1205 u23 23) u56 56),(R (R (R Z5625 u48 48) u96 96) u112 112),(R (R Z1205 u23 23) u56 56),(R (R Z1205 u23 23) u56 56)⟩,⟨(R Z1974 u110 110),Z6424,(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R u120 (R Z2906 u119 119) 120) u128 128),Z7194,(R (R u120 (R Z2906 u119 119) 120) u128 128),(R (R u120 (R Z2906 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u4 Z560 4),Z4536,(R u4 Z560 4),(R u4 Z560 4)⟩,⟨Z1381,(R (R Z5818 u48 48) u112 112),Z1381,Z1381⟩,⟨Z2164,Z6582,Z2164,Z2164⟩,⟨(R u64 Z3172 64),Z7399,(R u64 Z3172 64),(R u64 Z3172 64)⟩⟩,⟨⟨(R u15 Z764 15),Z5137,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1544,Z6072,Z1544,Z1544⟩,⟨Z2339,Z6826,Z2339,Z2339⟩,⟨Z3489,Z7602,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),Z3733,(R u68 Z162 68),(R u68 Z162 68)⟩,⟨(R u117 Z1067 117),(R (R Z5492 u48 48) u112 112),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R Z1816 u100 100),Z6296,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨Z2707,Z7042,Z2707,Z2707⟩⟩,⟨⟨Z387,(R (R Z4164 u48 48) u112 112),Z387,Z387⟩,⟨(R u121 Z1265 121),Z5671,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2010,(R Z6478 u110 110),Z2010,Z2010⟩,⟨(R u121 Z2942 121),Z7235,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u15 Z612 15),Z4644,(R u15 Z612 15),(R u15 Z612 15)⟩,⟨Z1419,Z5854,Z1419,Z1419⟩,⟨Z2210,(R Z6638 u110 110),Z2210,Z2210⟩,⟨(R u64 Z3268 64),Z7438,(R u64 Z3268 64),(R u64 Z3268 64)⟩⟩,⟨⟨Z879,Z5191,Z879,Z879⟩,⟨Z1592,Z6114,Z1592,Z1592⟩,⟨(R u15 Z2414 15),Z6886,(R u15 Z2414 15),(R u15 Z2414 15)⟩,⟨Z3550,(R Z7674 u110 110),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3595,Z7738,(R u65 Z21 65)⟩,⟨Z941,Z5370,Z941,Z941⟩,⟨Z1623,Z6176,Z1623,Z1623⟩,⟨(R u57 (R u53 Z2518 53) 57),Z6921,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩⟩,⟨⟨(R u65 Z218 65),Z3789,(R u65 Z218 65),(R u65 Z218 65)⟩,⟨Z1119,(R (R Z5544 u48 48) u112 112),Z1119,Z1119⟩,⟨(R u117 Z1905 117),(R Z6336 u110 110),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u117 Z2749 117),Z7112,(R u117 Z2749 117),(R u117 Z2749 117)⟩⟩,⟨⟨(R Z462 u14 14),(R (R Z4394 u48 48) u112 112),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1317,(R (R Z5736 u48 48) u112 112),Z1317,Z1317⟩,⟨(R u120 Z2066 120),(R Z6520 u110 110),(R u120 Z2066 120),(R u120 Z2066 120)⟩,⟨(R u57 Z3014 57),Z7280,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u78 Z695 78),Z4704,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1472,Z5990,Z1472,Z1472⟩,⟨(R Z2263 u48 48),Z6716,(R Z2263 u48 48),(R Z2263 u48 48)⟩,⟨Z3375,Z7476,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3671,Z7788,(R u68 (R u65 Z62 65) 68)⟩,⟨(R u4 Z984 4),Z5403,(R u4 Z984 4),(R u4 Z984 4)⟩,⟨Z1726,Z6212,Z1726,Z1726⟩,⟨Z2605,Z6947,Z2605,Z2605⟩⟩,⟨⟨(R u15 Z290 15),Z3841,(R u15 Z290 15),(R u15 Z290 15)⟩,⟨(R u87 Z1167 87),(R Z5592 u96 96),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨Z1947,Z6384,Z1947,Z1947⟩,⟨(R u117 Z2785 117),Z7177,(R u117 Z2785 117),(R u117 Z2785 117)⟩⟩,⟨⟨Z535,(R Z4468 u96 96),Z535,Z535⟩,⟨Z1358,Z5776,Z1358,Z1358⟩,⟨(R u121 Z2126 121),Z6550,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3105,Z7344,Z3105,Z3105⟩⟩,⟨⟨(R u15 Z716 15),(R (R Z5095 u48 48) u112 112),(R u15 Z716 15),(R u15 Z716 15)⟩,⟨Z1509,Z6044,Z1509,Z1509⟩,⟨Z2299,Z6781,Z2299,Z2299⟩,⟨Z3430,Z7528,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u4 Z146 4),Z3713,(R u4 Z146 4),(R u4 Z146 4)⟩,⟨(R u53 Z1030 53),(R Z5440 u96 96),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z1782,Z6253,Z1782,Z1782⟩,⟨Z2670,Z6998,Z2670,Z2670⟩⟩,⟨⟨(R u4 Z353 4),Z3883,(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R u87 Z1209 87),(R (R (R Z5633 u48 48) u96 96) u112 112),(R u87 Z1209 87),(R u87 Z1209 87)⟩,⟨Z1982,(R Z6434 u110 110),Z1982,Z1982⟩,⟨(R (R u120 (R Z2910 u119 119) 120) u128 128),Z7204,(R (R u120 (R Z2910 u119 119) 120) u128 128),(R (R u120 (R Z2910 u119 119) 120) u128 128)⟩⟩,⟨⟨(R u4 Z566 4),Z4552,(R u4 Z566 4),(R u4 Z566 4)⟩,⟨(R Z1391 u123 123),Z5836,(R Z1391 u123 123),(R Z1391 u123 123)⟩,⟨(R (R Z2183 u110 110) u122 122),Z6602,(R (R Z2183 u110 110) u122 122),(R (R Z2183 u110 110) u122 122)⟩,⟨(R (R (R Z3205 u110 110) u122 122) u128 128),Z7412,(R (R (R Z3205 u110 110) u122 122) u128 128),(R (R (R Z3205 u110 110) u122 122) u128 128)⟩⟩,⟨⟨Z833,Z5146,Z833,Z833⟩,⟨Z1553,Z6082,Z1553,Z1553⟩,⟨(R Z2346 u110 110),(R Z6835 u110 110),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3496,Z7634,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),Z3739,(R u68 Z168 68),(R u68 Z168 68)⟩,⟨Z1088,Z5500,Z1088,Z1088⟩,⟨(R u4 Z1827 4),Z6306,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2723 53),Z7047,(R u53 Z2723 53),(R u53 Z2723 53)⟩⟩,⟨⟨(R u1 Z396 1),Z4188,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u121 Z1274 121),Z5686,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2018,Z6486,Z2018,Z2018⟩,⟨(R u57 Z2947 57),(R Z7244 u110 110),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z619,(R (R Z4654 u48 48) u112 112),Z619,Z619⟩,⟨Z1429,Z5872,Z1429,Z1429⟩,⟨Z2216,Z6646,Z2216,Z2216⟩,⟨Z3317,Z7442,Z3317,Z3317⟩⟩,⟨⟨Z888,Z5325,Z888,Z888⟩,⟨Z1607,Z6129,Z1607,Z1607⟩,⟨Z2418,Z6895,Z2418,Z2418⟩,⟨Z3568,(R Z7693 u110 110),Z3568,Z3568⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3629,Z7745,(R u65 Z27 65)⟩,⟨(R u87 Z948 87),(R (R Z5375 u48 48) u112 112),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨Z1659,Z6186,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6925,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩⟩,⟨⟨(R Z249 u14 14),Z3797,(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1124,(R (R Z5559 u48 48) u112 112),Z1124,Z1124⟩,⟨(R u117 Z1913 117),Z6350,(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨Z2753,Z7129,Z2753,Z2753⟩⟩,⟨⟨(R u78 Z472 78),Z4420,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1328,Z5745,Z1328,Z1328⟩,⟨(R u57 Z2086 57),Z6533,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3068,Z7290,Z3068,Z3068⟩⟩,⟨⟨(R (R u78 Z702 78) u110 110),Z4731,(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨Z1485,Z6004,Z1485,Z1485⟩,⟨(R Z2267 u48 48),Z6725,(R Z2267 u48 48),(R Z2267 u48 48)⟩,⟨Z3382,Z7491,Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z88,Z3683,Z7805,Z88⟩,⟨(R u4 Z990 4),Z5416,(R u4 Z990 4),(R u4 Z990 4)⟩,⟨Z1736,(R Z6220 u110 110),Z1736,Z1736⟩,⟨Z2622,Z6971,Z2622,Z2622⟩⟩,⟨⟨(R u87 Z323 87),Z3866,(R u87 Z323 87),(R u87 Z323 87)⟩,⟨(R (R u87 Z1178 87) u119 119),(R Z5606 u96 96),(R (R u87 Z1178 87) u119 119),(R (R u87 Z1178 87) u119 119)⟩,⟨Z1957,Z6402,Z1957,Z1957⟩,⟨(R u117 Z2789 117),Z7181,(R u117 Z2789 117),(R u117 Z2789 117)⟩⟩,⟨⟨(R Z544 u79 79),Z4508,(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1367,Z5794,Z1367,Z1367⟩,⟨Z2141,Z6557,Z2141,Z2141⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z7358 u110 110),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u15 Z720 15),(R Z5115 u96 96),(R u15 Z720 15),(R u15 Z720 15)⟩,⟨Z1518,Z6054,Z1518,Z1518⟩,⟨Z2316,(R Z6789 u110 110),Z2316,Z2316⟩,⟨Z3469,Z7558,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),Z3722,(R u4 Z153 4),(R u4 Z153 4)⟩,⟨(R u53 Z1043 53),(R (R Z5457 u48 48) u112 112),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z1790,Z6270,Z1790,Z1790⟩,⟨(R Z2691 u56 56),(R Z7012 u110 110),(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u68 Z367 68),Z3891,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R u120 (R u87 Z1218 87) 120),(R Z5641 u96 96),(R u120 (R u87 Z1218 87) 120),(R u120 (R u87 Z1218 87) 120)⟩,⟨Z1995,Z6453,Z1995,Z1995⟩,⟨(R u57 Z2922 57),Z7217,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u68 Z581 68),(R (R Z4564 u48 48) u112 112),(R u68 Z581 68),(R u68 Z581 68)⟩,⟨Z1396,(R (R Z5841 u48 48) u112 112),Z1396,Z1396⟩,⟨(R (R Z2188 u110 110) u122 122),(R Z6614 u110 110),(R (R Z2188 u110 110) u122 122),(R (R Z2188 u110 110) u122 122)⟩,⟨Z3211,Z7425,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z849 65),Z5163,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u15 Z1559 15),Z6090,(R u15 Z1559 15),(R u15 Z1559 15)⟩,⟨Z2356,Z6842,Z2356,Z2356⟩,⟨Z3505,(R Z7639 u110 110),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z175,Z3749,Z175,Z175⟩,⟨Z1100,(R Z5510 u96 96),Z1100,Z1100⟩,⟨(R u4 Z1834 4),Z6314,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2728 53),Z7060,(R u53 Z2728 53),(R u53 Z2728 53)⟩⟩,⟨⟨(R u65 Z421 65),Z4276,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1280 121),(R (R Z5691 u48 48) u112 112),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2027 u119 119),Z6498,(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u57 Z2951 57),Z7251,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u78 Z634 78),(R (R Z4665 u48 48) u112 112),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨(R Z1441 u96 96),Z5954,(R Z1441 u96 96),(R Z1441 u96 96)⟩,⟨Z2222,Z6662,Z2222,Z2222⟩,⟨Z3325,(R Z7449 u110 110),Z3325,Z3325⟩⟩,⟨⟨Z901,Z5330,Z901,Z901⟩,⟨Z1611,Z6138,Z1611,Z1611⟩,⟨Z2438,Z6901,Z2438,Z2438⟩,⟨Z3575,(R Z7701 u110 110),Z3575,Z3575⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36276 ok36276)
