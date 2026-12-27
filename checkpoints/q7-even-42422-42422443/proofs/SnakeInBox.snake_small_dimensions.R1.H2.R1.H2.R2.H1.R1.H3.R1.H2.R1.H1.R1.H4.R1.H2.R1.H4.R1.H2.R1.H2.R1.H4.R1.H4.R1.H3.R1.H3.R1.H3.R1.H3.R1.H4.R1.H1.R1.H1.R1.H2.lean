import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s29747 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3309929) (lf 999920072951316492) (lf 155655)) (node (lf 88859811120685952419553286) (lf 1035953267547095140) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 16040714383) (lf 112162668904506) (lf 16040714383) (lf 16040714383)) (node (lf 1941681) (lf 675616916563476492) (lf 1941681) (lf 1941681))) (node (node (lf 1812045835) (lf 126452897726492) (lf 990883187419037716) (lf 1812045835)) (node (lf 96218744414351) (lf 963882476215304220) (lf 96218744414351) (lf 96218744414351)) (node (lf 123709622509769) (lf 139654889193596) (lf 123709622509769) (lf 123709622509769)) (node (lf 8121032761) (lf 1022413882503069718) (lf 8121032761) (lf 8121032761))) (node (node (lf 12013756563) (lf 14630838362) (lf 972862187813453850) (lf 12013756563)) (node (lf 94905178115550791936065562) (lf 17046683692) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967070935) (lf 8265105217603160948794) (lf 14967070935) (lf 14967070935)) (node (lf 3260681) (lf 1022418282294476848) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 1026932874152804428) (lf 972874282441359408) (lf 18143888236557)) (node (lf 127008023109831) (lf 9150404811357684154414) (lf 127008023109831) (lf 127008023109831)) (node (lf 16712016101) (lf 9150611994532729618510) (lf 16712016101) (lf 16712016101)) (node (lf 3326265) (lf 1130531064717836382) (lf 3326265) (lf 3326265)))) (node (node (node (lf 1597579) (lf 3252619) (lf 7231844330904412749838) (lf 1597579)) (node (lf 3288670245) (lf 360476) (lf 3288670245) (lf 3288670245)) (node (lf 1728595) (lf 125358016593996) (lf 1728595) (lf 1728595)) (node (lf 2007251) (lf 120955675107340) (lf 2007251) (lf 2007251))) (node (node (lf 80999653353768227677749252) (lf 5637505029) (lf 8191201126827155750932) (lf 80999653353768227677749252)) (node (lf 1450153) (lf 126450682986524) (lf 1450153) (lf 1450153)) (node (lf 12765696389844702937114) (lf 8043708257722201391158) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2056315) (lf 1022420479841370138) (lf 2056315) (lf 2056315))) (node (node (lf 10256777027746147745798) (lf 17046683653) (lf 846764695037116448) (lf 10256777027746147745798)) (node (lf 34638576148527) (lf 113255335444524) (lf 34638576148527) (lf 34638576148527)) (node (lf 123710025212065) (lf 9372062984415078187066) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227927) (lf 138003474743352) (lf 3227927) (lf 3227927))) (node (node (lf 14966595727) (lf 1117005966212005966) (lf 1044938474622795836) (lf 14966595727)) (node (lf 15638012103) (lf 9298077843139431333934) (lf 15638012103) (lf 15638012103)) (node (lf 109412288176133264657432618) (lf 1135030259721961556) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3293511) (lf 666609714825691148) (lf 3293511) (lf 3293511)))) (node (node (node (lf 581639) (lf 3473791) (lf 999877188910563342) (lf 581639)) (node (lf 8560118009301034123428) (lf 13825064988) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 52232775721031) (lf 15033172052) (lf 52232775721031) (lf 52232775721031)) (node (lf 8121131093) (lf 124804099719182) (lf 8121131093) (lf 8121131093))) (node (node (lf 13892968591) (lf 819750793317302277) (lf 990879889018322966) (lf 13892968591)) (node (lf 34638441930775) (lf 1144037459110920220) (lf 34638441930775) (lf 34638441930775)) (node (lf 139103053766861) (lf 8486484158687564480566) (lf 139103053766861) (lf 139103053766861)) (node (lf 1139548160517701820) (lf 120957017284640) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 2214797333) (lf 1026920779659116598) (lf 747687702258040868) (lf 2214797333)) (node (lf 14161584323) (lf 1026940568519524396) (lf 14161584323) (lf 14161584323)) (node (lf 1859779) (lf 9298140910026889052236) (lf 1859779) (lf 1859779)) (node (lf 3227941) (lf 138003205521470) (lf 3227941) (lf 3227941))) (node (node (lf 1297089471455658000) (lf 139646903238740) (lf 127558113624126) (lf 1297089471455658000)) (node (lf 14698520779) (lf 8043744282121173909550) (lf 14698520779) (lf 14698520779)) (node (lf 1941613) (lf 9371954913417183887446) (lf 1941613) (lf 1941613)) (node (lf 3408215) (lf 8559982881516640485388) (lf 3408215) (lf 3408215)))) (node (node (node (lf 1253511) (lf 100059182235653) (lf 990876590349172756) (lf 1253511)) (node (lf 33538124849165) (lf 1008906378532012060) (lf 33538124849165) (lf 33538124849165)) (node (lf 122609976631495) (lf 138553095848026) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986798647) (lf 1022407285298987028) (lf 7986798647) (lf 7986798647))) (node (node (lf 11879587985) (lf 12214902838) (lf 6936696432321592819738) (lf 11879587985)) (node (lf 11511308765289750265880) (lf 1008901980485435436) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 69825364451415) (lf 7600977394952135344186) (lf 69825364451415) (lf 69825364451415)) (node (lf 211114689265784) (lf 1044959919126413348) (lf 211114689265784) (lf 211114689265784))) (node (node (lf 7969822190145161576596) (lf 1026922976333217799) (lf 7231952430489609371686) (lf 7969822190145161576596)) (node (lf 1026930679425286276) (lf 117659421818926) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 128108608413863) (lf 1144027563506171982) (lf 128108608413863) (lf 128108608413863)) (node (lf 3178801) (lf 138003474858054) (lf 3178801) (lf 3178801))) (node (node (lf 1351717) (lf 1008926172358901850) (lf 1351717) (lf 1351717)) (node (lf 14832738445) (lf 9371981913024715604014) (lf 14832738445) (lf 14832738445)) (node (lf 8523735119) (lf 9372063002007264231514) (lf 8523735119) (lf 8523735119)) (node (lf 3277151) (lf 8560081960708442816524) (lf 3277151) (lf 3277151))))) (node (node (node (node (lf 286739) (lf 3441003) (lf 6493920524759159963662) (lf 286739)) (node (lf 127005875298467) (lf 1144039658134208517) (lf 127005875298467) (lf 127005875298467)) (node (lf 15101190345) (lf 119859250413626) (lf 15101190345) (lf 15101190345)) (node (lf 958547) (lf 1022407284762116108) (lf 958547) (lf 958547))) (node (node (lf 11476770955) (lf 139646432673797) (lf 7969786154746709934100) (lf 11476770955)) (node (lf 1071953480082866318) (lf 1135019264605519900) (lf 1071953480082866318) (lf 1071953480082866318)) (node (lf 136903762043033) (lf 8264979114614571089974) (lf 136903762043033) (lf 136903762043033)) (node (lf 136905775456473) (lf 1022424877619511318) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 46731190509587) (lf 15033491552) (lf 999920073890840602) (lf 46731190509587)) (node (lf 1126003273486450858) (lf 1116992771199516716) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 14967038159) (lf 8265123232001670463546) (lf 14967038159) (lf 14967038159)) (node (lf 3260685) (lf 1022425978875985968) (lf 3260685) (lf 3260685))) (node (node (lf 33537051025421) (lf 1144026463994478597) (lf 999920075367235632) (lf 33537051025421)) (node (lf 8486466157489772093574) (lf 7600896323561772761134) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 136904835899561) (lf 9372062995410194464846) (lf 136904835899561) (lf 136904835899561)) (node (lf 3473723) (lf 6493893502061884063756) (lf 3473723) (lf 3473723)))) (node (node (node (lf 7158066364012550996100) (lf 3219847) (lf 6936714440123032567822) (lf 7158066364012550996100)) (node (lf 7046832169) (lf 119852807585820) (lf 7046832169) (lf 7046832169)) (node (lf 14698602707) (lf 139651667968076) (lf 14698602707) (lf 14698602707)) (node (lf 2023635) (lf 1022439170599796748) (lf 2023635) (lf 2023635))) (node (node (lf 918813498284261508) (lf 119852807585797) (lf 999880487445446676) (lf 918813498284261508)) (node (lf 3691405347) (lf 981902372551442460) (lf 3691405347) (lf 3691405347)) (node (lf 122610379350219) (lf 9371873831031705026614) (lf 122610379350219) (lf 122610379350219)) (node (lf 1007675) (lf 138003474497562) (lf 1007675) (lf 1007675))) (node (node (lf 12282175639) (lf 837769595309211702) (lf 882793492458749984) (lf 12282175639)) (node (lf 1432213954964701238) (lf 1135020364117164076) (lf 1432213954964701238) (lf 1432213954964701238)) (node (lf 15101305049) (lf 8043708269816829296716) (lf 15101305049) (lf 15101305049)) (node (lf 3244315) (lf 1130511271226540092) (lf 3244315) (lf 3244315))) (node (node (lf 14966513807) (lf 1144027564110495822) (lf 999920076172542012) (lf 14966513807)) (node (lf 1777865) (lf 8043708253324154880046) (lf 1777865) (lf 1777865)) (node (lf 1941707) (lf 1144039658134208596) (lf 1941707) (lf 1941707)) (node (lf 3457357) (lf 8559955859918876213260) (lf 3457357) (lf 3457357)))) (node (node (node (lf 1630343) (lf 3244417) (lf 6124994653782087483412) (lf 1630343)) (node (lf 3959808043) (lf 15033171996) (lf 3959808043) (lf 3959808043)) (node (lf 103367511432038939215151174) (lf 16912449620) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980582645) (lf 1130512367651176462) (lf 16980582645) (lf 16980582645))) (node (node (lf 2214731791) (lf 963865983540641797) (lf 8191147084731138834454) (lf 2214731791)) (node (lf 93696104730989123407855654) (lf 1117019159478976540) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 138553499295962) (lf 8486511180285328752694) (lf 138553499295962) (lf 138553499295962)) (node (lf 8523735103) (lf 1130525562998865952) (lf 8523735103) (lf 8523735103))) (node (node (lf 5972959257) (lf 1135007170581987382) (lf 846766894060372004) (lf 5972959257)) (node (lf 1613893) (lf 1144037459110920236) (lf 1613893) (lf 1613893)) (node (lf 107598678076773038304280644) (lf 9298185946023162839116) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3227943) (lf 138003608223806) (lf 3227943) (lf 3227943))) (node (node (lf 1319057) (lf 981902375571374166) (lf 8560289158177139441734) (lf 1319057)) (node (lf 14698504331) (lf 9371909855430677545006) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 9150621006130030886998) (lf 8389501005) (lf 8389501005)) (node (lf 3178841) (lf 6936696424625011425292) (lf 3178841) (lf 3178841)))) (node (node (node (lf 1253509) (lf 102263641554972) (lf 6493974571253223391252) (lf 1253509)) (node (lf 1433647) (lf 1135007169977434140) (lf 1433647) (lf 1433647)) (node (lf 9076798002144061571222) (lf 136354475212896) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16712130775) (lf 124804502372372) (lf 16712130775) (lf 16712130775))) (node (node (lf 1543675923) (lf 12483354682) (lf 8191075029336124031002) (lf 1543675923)) (node (lf 16711622839) (lf 12214255660) (lf 16711622839) (lf 16711622839)) (node (lf 12913288357932669026390) (lf 9371864826031473524794) (lf 12913288357932669026390) (lf 12913288357932669026390)) (node (lf 3195139) (lf 1130506871703568422) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 1116994971229945914) (lf 990895283255083046) (lf 50031738724379)) (node (lf 47834057990211) (lf 126455514972206) (lf 47834057990211) (lf 47834057990211)) (node (lf 8781695141208057757862) (lf 8486466157483194499150) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3309873) (lf 120960775381080) (lf 3309873) (lf 3309873))) (node (node (lf 88255274378863047984037892) (lf 1117012563281772634) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 43435743043599) (lf 102266795671606) (lf 43435743043599) (lf 43435743043599)) (node (lf 2089199) (lf 9298194964217533874272) (lf 2089199) (lf 2089199)) (node (lf 3490145) (lf 990895281510252556) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 1335429) (lf 3285391) (lf 6124994650483552600078) (lf 1335429)) (node (lf 8486322021408760414342) (lf 1135033558861054054) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15101173961) (lf 136351925076026) (lf 15101173961) (lf 15101173961)) (node (lf 974899) (lf 1022418279878557708) (lf 974899) (lf 974899))) (node (node (lf 13624270987) (lf 1089580) (lf 828743699457835028) (lf 13624270987)) (node (lf 26941189365777) (lf 981897974504865820) (lf 26941189365777) (lf 26941189365777)) (node (lf 1008925627905540248) (lf 918834385179476022) (lf 1008925627905540248) (lf 1008925627905540248)) (node (lf 136905641107641) (lf 124809334931478) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 10182981044251920580612) (lf 15435874309) (lf 6494001599448057430048) (lf 10182981044251920580612)) (node (lf 1126002723126591642) (lf 981886979388424236) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1843297) (lf 8412724206189379584058) (lf 1843297) (lf 1843297)) (node (lf 3293455) (lf 138003474677808) (lf 3293455) (lf 3293455))) (node (node (lf 33537050976269) (lf 963883575726948357) (lf 972878680487870520) (lf 33537050976269)) (node (lf 5973286983) (lf 8412553062806469427246) (lf 5973286983) (lf 5973286983)) (node (lf 893027) (lf 1117010363385823316) (lf 893027) (lf 893027)) (node (lf 3350935) (lf 990869992742436876) (lf 3350935) (lf 3350935)))) (node (node (node (lf 565253) (lf 3441021) (lf 7969741115451901263886) (lf 565253)) (node (lf 12416524455) (lf 138546786959388) (lf 12416524455) (lf 12416524455)) (node (lf 14698569875) (lf 123159127523406) (lf 14698569875) (lf 14698569875)) (node (lf 2056371) (lf 1022399588314824718) (lf 2056371) (lf 2056371))) (node (node (lf 43433863553039) (lf 126452763508780) (lf 8191327227616722354196) (lf 43433863553039)) (node (lf 12550856883) (lf 1135024762163740700) (lf 12550856883) (lf 12550856883)) (node (lf 122610245066907) (lf 1144014369366638646) (lf 122610245066907) (lf 122610245066907)) (node (lf 2056379) (lf 1022413883174158368) (lf 2056379) (lf 2056379))) (node (node (lf 118209782145171) (lf 100064618512438) (lf 1044923081460006944) (lf 118209782145171)) (node (lf 12416589985) (lf 136347495596076) (lf 12416589985) (lf 12416589985)) (node (lf 1013431976714764448) (lf 1117004865827668044) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3490077) (lf 138003474776124) (lf 3490077) (lf 3490077))) (node (node (lf 122056529363086) (lf 119855693643860) (lf 120959432949822) (lf 122056529363086)) (node (lf 5302231115) (lf 9371873826633658515502) (lf 5302231115) (lf 5302231115)) (node (lf 1958091) (lf 1144050653250650196) (lf 1958091) (lf 1958091)) (node (lf 3440975) (lf 6125012663782550487052) (lf 3440975) (lf 3440975)))) (node (node (node (lf 335877) (lf 113258757996549) (lf 990874391325884436) (lf 335877)) (node (lf 12550791339) (lf 16912449564) (lf 12550791339) (lf 12550791339)) (node (lf 122610110882003) (lf 125358687682646) (lf 122610110882003) (lf 122610110882003)) (node (lf 8523817079) (lf 138003474399246) (lf 8523817079) (lf 8523817079))) (node (node (lf 3288604689) (lf 1026916381478387758) (lf 882787994900611094) (lf 3288604689)) (node (lf 828762948696850582) (lf 1144050653250650140) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 1826911) (lf 9298185933928534933558) (lf 1826911) (lf 1826911)) (node (lf 140204511772910) (lf 1022418281489170468) (lf 140204511772910) (lf 140204511772910))) (node (node (lf 12416393367) (lf 927843783054671877) (lf 999889283538468900) (lf 12416393367)) (node (lf 55531042086981) (lf 1135043453861691436) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229092) (lf 9372081008709192351820) (lf 9003074085041039229092) (lf 9003074085041039229092)) (node (lf 3391789) (lf 1022435875822960708) (lf 3391789) (lf 3391789))) (node (node (lf 2617548835) (lf 1026938371845161046) (lf 2617548835) (lf 2617548835)) (node (lf 12249124496039062568972) (lf 8412724199592309817390) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 2072813) (lf 9372062999808240975958) (lf 2072813) (lf 2072813)) (node (lf 3342681) (lf 8191075021639542636556) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1384593) (lf 113258757996572) (lf 7969714097152671875092) (lf 1384593)) (node (lf 34637770743847) (lf 102260219002908) (lf 34637770743847) (lf 34637770743847)) (node (lf 1777753) (lf 136354743648356) (lf 1777753) (lf 1777753)) (node (lf 17114783927) (lf 1022435872601735188) (lf 17114783927) (lf 17114783927))) (node (node (lf 1812127763) (lf 13825515598) (lf 6936768489915630878746) (lf 1812127763)) (node (lf 1116994424628641944) (lf 688172) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 15101321435) (lf 9150512904345811009594) (lf 15101321435) (lf 15101321435)) (node (lf 3416479) (lf 1022425978204897318) (lf 3416479) (lf 3416479))) (node (node (lf 10404369013426299748362) (lf 927853678659469317) (lf 999890383050096678) (lf 10404369013426299748362)) (node (lf 98531217821732469624815622) (lf 7527091332868290822190) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 66527500755045) (lf 8265123242996786741326) (lf 66527500755045) (lf 66527500755045)) (node (lf 3473719) (lf 1022439175700070488) (lf 3473719) (lf 3473719))) (node (node (lf 1026913085091496068) (lf 1144034161180262490) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12322920488879339945998) (lf 117659958689846) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16040911055) (lf 9298194966416557129828) (lf 16040911055) (lf 16040911055)) (node (lf 3457381) (lf 120955674804236) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 1335431) (lf 3424627) (lf 990876589946519566) (lf 1335431)) (node (lf 2751782949) (lf 1144050653720461432) (lf 2751782949) (lf 2751782949)) (node (lf 1679505) (lf 13690896460) (lf 1679505) (lf 1679505)) (node (lf 111830139851395718072385586) (lf 1130511268005314572) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1155085) (lf 102263507337260) (lf 8560117993903508357140) (lf 1155085)) (node (lf 1369121227708629008) (lf 1144027563506122780) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1117015867454455960) (lf 9298077847537477845046) (lf 1117015867454455960) (lf 1117015867454455960)) (node (lf 1121531563521802424) (lf 1044959918186889238) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 10000416900) (lf 16644087928) (lf 7969786161343779700768) (lf 10000416900)) (node (lf 68723570860061) (lf 963882476215304236) (lf 68723570860061) (lf 68723570860061)) (node (lf 6510288929) (lf 9150611983537613340730) (lf 6510288929) (lf 6510288929)) (node (lf 3277077) (lf 1022424879901212728) (lf 3277077) (lf 3277077))) (node (node (lf 10805797007) (lf 981897977390645326) (lf 8560289150480558047288) (lf 10805797007)) (node (lf 7047159881) (lf 7600977388355065577518) (lf 7047159881) (lf 7047159881)) (node (lf 909355) (lf 1135026961187029076) (lf 909355) (lf 909355)) (node (lf 3342661) (lf 6124985642184786214924) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1613957) (lf 3359103) (lf 8560081961807954444302) (lf 1613957)) (node (lf 15637749925) (lf 1144009971319816220) (lf 15637749925) (lf 15637749925)) (node (lf 12544308436063486623764) (lf 138552290541646) (lf 12544308436063486623764) (lf 12544308436063486623764)) (node (lf 9224480056518695862450) (lf 1022408384407977998) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 11745239183) (lf 139647037456428) (lf 5903651740395191353366) (lf 11745239183)) (node (lf 12550824083) (lf 1135026961187029020) (lf 12550824083) (lf 12550824083)) (node (lf 9224362949183415074970) (lf 9150548930943806783542) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 139104127525053) (lf 137999447212064) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1677910037) (lf 981884780365135877) (lf 990910676015448096) (lf 1677910037)) (node (lf 12349472928) (lf 1117010363385823276) (lf 12349472928) (lf 12349472928)) (node (lf 811075) (lf 8486466156383682871372) (lf 811075) (lf 811075)) (node (lf 3277089) (lf 124807723647038) (lf 3277089) (lf 3277089))) (node (node (lf 53328528777233) (lf 126452763508820) (lf 120960775290942) (lf 53328528777233)) (node (lf 6107553867) (lf 1026916379263664174) (lf 6107553867) (lf 6107553867)) (node (lf 2056395) (lf 9371927891819419615318) (lf 2056395) (lf 2056395)) (node (lf 3424597) (lf 693631312589963276) (lf 3424597) (lf 3424597)))) (node (node (node (lf 598033) (lf 229381) (lf 6789095454835348815892) (lf 598033)) (node (lf 837765199679471754) (lf 927841584031383580) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 135804653084887) (lf 123159932829786) (lf 135804653084887) (lf 135804653084887)) (node (lf 8523800679) (lf 1130531059349127182) (lf 8523800679) (lf 8523800679))) (node (node (lf 1187983) (lf 1135002772669693998) (lf 7969885235038023893014) (lf 1187983)) (node (lf 1107986675685179542) (lf 837765192095219756) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 53332690001999) (lf 9371981917422762115126) (lf 53332690001999) (lf 53332690001999)) (node (lf 8523849849) (lf 1022425978070679588) (lf 8523849849) (lf 8523849849))) (node (node (lf 14563877013) (lf 963872583764852794) (lf 990888686185218086) (lf 14563877013)) (node (lf 125907840311491) (lf 102266258800686) (lf 125907840311491) (lf 125907840311491)) (node (lf 108203214782563847118798918) (lf 1026933971449708622) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3408175) (lf 1130525565414785092) (lf 3408175) (lf 3408175))) (node (node (lf 12013838499) (lf 1135024762902249558) (lf 12013838499) (lf 12013838499)) (node (lf 14832738507) (lf 9298185929530488422446) (lf 14832738507) (lf 14832738507)) (node (lf 16980484301) (lf 9371954915616207143002) (lf 16980484301) (lf 16980484301)) (node (lf 3473755) (lf 6936768482219049484300) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1646761) (lf 119852807454725) (lf 738671706910261268) (lf 1646761)) (node (lf 91277957943849737030778894) (lf 1116994970222805020) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 66526963769429) (lf 138553901154406) (lf 66526963769429) (lf 66526963769429)) (node (lf 2039929) (lf 1022405086409916438) (lf 2039929) (lf 2039929))) (node (node (lf 12013707411) (lf 1106004) (lf 846761396502233114) (lf 12013707411)) (node (lf 34638576115755) (lf 15301640236) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101321423) (lf 981886979388637242) (lf 15101321423) (lf 15101321423)) (node (lf 3383707) (lf 124809335062566) (lf 3383707) (lf 3383707))) (node (node (lf 14698111115) (lf 963882479369502796) (lf 990893084902883376) (lf 14698111115)) (node (lf 127008023060679) (lf 8043600166933097791534) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835916005) (lf 9371927887421373104206) (lf 136904835916005) (lf 136904835916005)) (node (lf 3211577) (lf 122060555444318) (lf 3211577) (lf 3211577))) (node (node (lf 1368103) (lf 1135030260326170720) (lf 1368103) (lf 1368103)) (node (lf 13893197967) (lf 126456051843126) (lf 13893197967) (lf 13893197967)) (node (lf 16040714415) (lf 9372081023002843512934) (lf 16040714415) (lf 16040714415)) (node (lf 3424615) (lf 990899679556829196) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 155659) (lf 3342697) (lf 1044956069225103372) (lf 155659)) (node (lf 127005338443943) (lf 1035953267681312868) (lf 127005338443943) (lf 127005338443943)) (node (lf 8781650092016033906830) (lf 113262180548666) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1908913) (lf 1022399588180606988) (lf 1908913) (lf 1908913))) (node (node (lf 1812062219) (lf 136348502523932) (lf 8191102047635353419796) (lf 1812062219)) (node (lf 792729753094504590) (lf 1008918473160097820) (lf 792729753094504590) (lf 792729753094504590)) (node (lf 136904298930391) (lf 7600896327959819272246) (lf 136904298930391) (lf 136904298930391)) (node (lf 8120901689) (lf 1130500273559961622) (lf 8120901689) (lf 8120901689))) (node (node (lf 14161240211) (lf 15033171973) (lf 120956614328346) (lf 14161240211)) (node (lf 94905178124557991190806554) (lf 837769590141796396) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 140202699612367) (lf 9150548933142830039098) (lf 140202699612367) (lf 140202699612367)) (node (lf 3293449) (lf 124806381420592) (lf 3293449) (lf 3293449))) (node (node (lf 33537319477275) (lf 1035940073407561804) (lf 120958090723376) (lf 33537319477275)) (node (lf 7896134315035445444742) (lf 9297978763947629002798) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 15638241481) (lf 9298185947122674466894) (lf 15638241481) (lf 15638241481)) (node (lf 3359035) (lf 5903597691702104670220) (lf 3359035) (lf 3359035)))) (node (node (node (lf 1335443) (lf 3424633) (lf 7969714093854136991758) (lf 1335443)) (node (lf 3825541157) (lf 100059182366748) (lf 3825541157) (lf 3825541157)) (node (lf 5839167571) (lf 126457528238156) (lf 5839167571) (lf 5839167571)) (node (lf 2007219) (lf 124809334849548) (lf 2007219) (lf 2007219))) (node (node (lf 81000833945388945089052676) (lf 8926167084) (lf 882786895388983316) (lf 81000833945388945089052676)) (node (lf 1450129) (lf 136347495596060) (lf 1450129) (lf 1450129)) (node (lf 12765696388194831515674) (lf 8265069186607118663734) (lf 12765696388194831515674) (lf 12765696388194831515674)) (node (lf 1024123) (lf 137999044558874) (lf 1024123) (lf 1024123))) (node (node (lf 84023517546404981246148614) (lf 17046741118) (lf 7969840204539308245024) (lf 84023517546404981246148614)) (node (lf 69823216705591) (lf 963883575726948396) (lf 69823216705591) (lf 69823216705591)) (node (lf 15101321433) (lf 9372080998813587701818) (lf 15101321433) (lf 15101321433)) (node (lf 3277079) (lf 1130525564609478712) (lf 3277079) (lf 3277079))) (node (node (lf 10403111055) (lf 1135020364721520718) (lf 990899682778054716) (lf 10403111055)) (node (lf 1646789) (lf 9371864819434403758126) (lf 1646789) (lf 1646789)) (node (lf 1958125) (lf 1144037459110920276) (lf 1958125) (lf 1958125)) (node (lf 3342663) (lf 7969660049559096819724) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1171591) (lf 3506559) (lf 1044913185855356942) (lf 1171591)) (node (lf 1400875) (lf 688156) (lf 1400875) (lf 1400875)) (node (lf 52232775720983) (lf 15301640276) (lf 52232775720983) (lf 52232775720983)) (node (lf 8389566565) (lf 137998239252494) (lf 8389566565) (lf 8389566565))) (node (node (lf 7600842263877932630150) (lf 819750798753185838) (lf 6936723451720333836310) (lf 7600842263877932630150)) (node (lf 31339772698647) (lf 1117018059967332380) (lf 31339772698647) (lf 31339772698647)) (node (lf 139103322218701) (lf 9298140897932261146678) (lf 139103322218701) (lf 139103322218701)) (node (lf 2089087) (lf 124809335013408) (lf 2089087) (lf 2089087))) (node (node (lf 3825410069) (lf 1035927978779656246) (lf 792723698531827748) (lf 3825410069)) (node (lf 13624729795) (lf 1117012562409111596) (lf 13624729795) (lf 13624729795)) (node (lf 1859747) (lf 9298167931624653324364) (lf 1859747) (lf 1859747)) (node (lf 3309861) (lf 14764761150) (lf 3309861) (lf 3309861))) (node (node (lf 1297089471455625232) (lf 139647037456468) (lf 1044957166320730174) (lf 1297089471455625232)) (node (lf 13758980235) (lf 8265105211006091182126) (lf 13758980235) (lf 13758980235)) (node (lf 8389501029) (lf 8486529212276024311894) (lf 8389501029) (lf 8389501029)) (node (lf 3424599) (lf 6125039685380314759180) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1384583) (lf 100064618266652) (lf 8191048004439824875540) (lf 1384583)) (node (lf 90673421238059478307651620) (lf 1026920777309929500) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 122609976533143) (lf 139652607492186) (lf 122609976533143) (lf 122609976533143)) (node (lf 7986667575) (lf 1022413882368851988) (lf 7986667575) (lf 7986667575))) (node (node (lf 1319057) (lf 12214919222) (lf 720660606935629850) (lf 1319057)) (node (lf 1405189058262794264) (lf 1116988373152940076) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 69825364451407) (lf 8265060181606887161914) (lf 69825364451407) (lf 69825364451407)) (node (lf 211114689265760) (lf 1130500274633703462) (lf 211114689265760) (lf 211114689265760))) (node (node (lf 1269787) (lf 1026922978682372154) (lf 7969822193439333613606) (lf 1269787)) (node (lf 1026932878448541828) (lf 119858445107246) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 131407143297191) (lf 8043744299713359953998) (lf 131407143297191) (lf 131407143297191)) (node (lf 3211569) (lf 1022439174492110918) (lf 3211569) (lf 3211569))) (node (node (lf 55528357404707) (lf 1026940570734198874) (lf 55528357404707) (lf 55528357404707)) (node (lf 15906480269) (lf 9298276001523035996206) (lf 15906480269) (lf 15906480269)) (node (lf 8523735087) (lf 9372081016405773746266) (lf 8523735087) (lf 8523735087)) (node (lf 3318163) (lf 990893082486964236) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457387) (lf 666610814337318926) (lf 77978150488493595035746308)) (node (lf 127005875364007) (lf 1144039658604183652) (lf 127005875364007) (lf 127005875364007)) (node (lf 1695945) (lf 123157785346106) (lf 1695945) (lf 1695945)) (node (lf 958515) (lf 747674510601535500) (lf 958515) (lf 958515))) (node (node (lf 13624254603) (lf 139646903238684) (lf 990888684977258516) (lf 13624254603)) (node (lf 1071953480082833550) (lf 1144026463994478620) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 136904298930377) (lf 9150422830154240180278) (lf 136904298930377) (lf 136904298930377)) (node (lf 136905775456441) (lf 1022425977131155478) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 46731190542357) (lf 15301640197) (lf 1044956070164627482) (lf 46731190542357)) (node (lf 1126003273486450842) (lf 1135007169977434156) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 17114587351) (lf 9150566947541339553850) (lf 17114587351) (lf 17114587351)) (node (lf 3162383) (lf 1130512369932877872) (lf 3162383) (lf 3162383))) (node (node (lf 18143888187405) (lf 1144026464464650316) (lf 846777889176649784) (lf 18143888187405)) (node (lf 8486466157489704943750) (lf 7896044228741662457902) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 16712016073) (lf 9372081009808703979598) (lf 16712016073) (lf 16712016073)) (node (lf 3506491) (lf 6936615359831718608908) (lf 3506491) (lf 3506491)))) (node (node (node (lf 106501) (lf 3375485) (lf 738668408375377934) (lf 106501)) (node (lf 7046897705) (lf 123151745122332) (lf 7046897705) (lf 7046897705)) (node (lf 14430134467) (lf 13825114190) (lf 14430134467) (lf 14430134467)) (node (lf 2023603) (lf 1130525561656688652) (lf 2023603) (lf 2023603))) (node (node (lf 112159649513604) (lf 119855693643820) (lf 1044916484390240276) (lf 112159649513604)) (node (lf 3959840803) (lf 1008923970718318620) (lf 3959840803) (lf 3959840803)) (node (lf 122610379350171) (lf 963870381587464246) (lf 122610379350171) (lf 122610379350171)) (node (lf 2072827) (lf 1130525562596212762) (lf 2072827) (lf 2072827))) (node (node (lf 14429659287) (lf 927841584031383557) (lf 972865486348337184) (lf 14429659287)) (node (lf 12685090993) (lf 1144027563506122796) (lf 12685090993) (lf 12685090993)) (node (lf 123709890961569) (lf 9150512914241415659596) (lf 123709890961569) (lf 123709890961569)) (node (lf 3277083) (lf 1130512370738184252) (lf 3277083) (lf 3277083))) (node (node (lf 87971266216078) (lf 117656670355540) (lf 1044956072446328892) (lf 87971266216078)) (node (lf 1908937) (lf 8265069182209072152622) (lf 1908937) (lf 1908937)) (node (lf 1941675) (lf 1135033558256894036) (lf 1941675) (lf 1941675)) (node (lf 3490125) (lf 5903633720499123699724) (lf 3490125) (lf 3490125)))) (node (node (node (lf 139271) (lf 3277185) (lf 6789077440436839301140) (lf 139271)) (node (lf 3959775267) (lf 15301640220) (lf 3959775267) (lf 3959775267)) (node (lf 103367511432038939215151126) (lf 17046683732) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712114405) (lf 1022435872199081998) (lf 16712114405) (lf 16712114405))) (node (node (lf 3288473615) (lf 963865986829303854) (lf 6936804516513626652694) (lf 3288473615)) (node (lf 93696104730989123407855638) (lf 1135033558256893980) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1135030266232520908) (lf 9298167919530025418806) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8523604031) (lf 1044959918857977888) (lf 8523604031) (lf 8523604031))) (node (node (lf 5973155865) (lf 1135007170716205110) (lf 990895283120865316) (lf 5973155865)) (node (lf 55531042021443) (lf 1135032458745249836) (lf 55531042021443) (lf 55531042021443)) (node (lf 107598678076773038304280612) (lf 9371972922318135263308) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3260711) (lf 127558583386174) (lf 3260711) (lf 3260711))) (node (node (lf 1843361) (lf 1008923970718318597) (lf 999920078051590232) (lf 1843361)) (node (lf 1679437) (lf 8265123225404600696878) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 9298194958719975735382) (lf 8389500973) (lf 8389500973)) (node (lf 3227993) (lf 720652910354235404) (lf 3227993) (lf 3227993)))) (node (node (node (lf 1384581) (lf 112159112134684) (lf 6789122476433113088020) (lf 1384581)) (node (lf 34637904994343) (lf 1144014369366392860) (lf 34637904994343) (lf 34637904994343)) (node (lf 9076770979996205891734) (lf 138553498501216) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16712130743) (lf 137998641905684) (lf 16712130743) (lf 16712130743))) (node (node (lf 1812111379) (lf 13690830853) (lf 8560009910810986151962) (lf 1812111379)) (node (lf 136901614297257) (lf 12482723884) (lf 136901614297257) (lf 136901614297257)) (node (lf 123710025195735) (lf 7896134307331279798330) (lf 123710025195735) (lf 123710025195735)) (node (lf 3260675) (lf 124805710331942) (lf 3260675) (lf 3260675))) (node (node (lf 50031738707987) (lf 1135009369605242938) (lf 882796790993633318) (lf 50031738707987)) (node (lf 56630687948871) (lf 136351119769646) (lf 56630687948871) (lf 56630687948871)) (node (lf 9076843046387410583718) (lf 9150548944137946316878) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3309875) (lf 124809335472216) (lf 3309875) (lf 3309875))) (node (node (lf 10773348921001831055364) (lf 1135026961791287386) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 52232104534031) (lf 112162400469046) (lf 52232104534031) (lf 52232104534031)) (node (lf 1958095) (lf 9371981940512506298464) (lf 1958095) (lf 1958095)) (node (lf 3514795) (lf 8191201122429109239820) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3482023) (lf 7305586271203111387150) (lf 1597573)) (node (lf 8486322024707362447494) (lf 1144040758115811430) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 1679561) (lf 138550948364346) (lf 1679561) (lf 1679561)) (node (lf 811091) (lf 1022420478901846028) (lf 811091) (lf 811091))) (node (node (lf 11476885643) (lf 1105964) (lf 7969822183543728963604) (lf 11476885643)) (node (lf 11215841098488869093392) (lf 1008919572671741980) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1117015867454570648) (lf 7896125297933001785398) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 136904835801273) (lf 138003474464790) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 10182981046451145187332) (lf 15436128358) (lf 747685503234785312) (lf 10182981046451145187332)) (node (lf 1548349) (lf 1116994970222805036) (lf 1548349) (lf 1548349)) (node (lf 6510338137) (lf 8486511182484352008250) (lf 6510338137) (lf 6510338137)) (node (lf 3522833) (lf 1022439173015715888) (lf 3522833) (lf 3522833))) (node (node (lf 10478020867438799962124) (lf 963883578881130574) (lf 120958627594296) (lf 10478020867438799962124)) (node (lf 7047028807) (lf 9150422825756193669166) (lf 7047028807) (lf 7047028807)) (node (lf 893003) (lf 1135024762163740756) (lf 893003) (lf 893003)) (node (lf 3547567) (lf 5682263784414951669772) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1155205) (lf 3473789) (lf 990883187016384526) (lf 1155205)) (node (lf 15637749927) (lf 139646432804892) (lf 15637749927) (lf 15637749927)) (node (lf 46734814781461) (lf 125358150811726) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859795) (lf 1130485979371716622) (lf 1859795) (lf 1859795))) (node (node (lf 9961448974183116652550) (lf 138547391594540) (lf 8560262109091584475156) (lf 9961448974183116652550)) (node (lf 12282388643) (lf 1144031961552699420) (lf 12282388643) (lf 12282388643)) (node (lf 9224371956933029675210) (lf 8043744286519220420662) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2072701) (lf 1022418281220735008) (lf 2072701) (lf 2072701))) (node (node (lf 14429905047) (lf 963870381587218437) (lf 7969885240535582031904) (lf 14429905047)) (node (lf 12617973936) (lf 138546787287084) (lf 12617973936) (lf 12617973936)) (node (lf 1859683) (lf 1135019264605585484) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 1130525564877914172) (lf 3178785) (lf 3178785))) (node (node (lf 122056529330318) (lf 123154228576340) (lf 999906875724562494) (lf 122056529330318)) (node (lf 5167996995) (lf 963865983540953134) (lf 5167996995) (lf 5167996995)) (node (lf 1958059) (lf 8265123247394833252438) (lf 1958059) (lf 1958059)) (node (lf 3457359) (lf 6493947545257412608012) (lf 3457359) (lf 3457359)))) (node (node (node (lf 598021) (lf 9060057116) (lf 5903651739295679725588) (lf 598021)) (node (lf 11745452171) (lf 17046683676) (lf 11745452171) (lf 11745452171)) (node (lf 119311441748167) (lf 136353804124246) (lf 119311441748167) (lf 119311441748167)) (node (lf 8121147495) (lf 1022439170734014478) (lf 8121147495) (lf 8121147495))) (node (node (lf 10035244966473436872716) (lf 1026916381612605486) (lf 972859988790198294) (lf 10035244966473436872716)) (node (lf 1107986675685277862) (lf 1144052852273938460) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 53332690034775) (lf 9371972910223507357750) (lf 53332690034775) (lf 53332690034775)) (node (lf 140204511772894) (lf 1130506871569350692) (lf 140204511772894) (lf 140204511772894))) (node (node (lf 14563877015) (lf 927843786745823290) (lf 1044925280483262500) (lf 14563877015)) (node (lf 97926090784102505085681668) (lf 1144050653250650156) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 9003074083391570215076) (lf 963883575726997582) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3440941) (lf 124809335308356) (lf 3440941) (lf 3440941))) (node (node (lf 3422904355) (lf 1117010364258517078) (lf 3422904355) (lf 3422904355)) (node (lf 1495254455082893324) (lf 9298167915131978907694) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 1941709) (lf 9372081014206750490710) (lf 1941709) (lf 1941709)) (node (lf 3359067) (lf 8560009903114404757516) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1646737) (lf 5637373957) (lf 990879888884105236) (lf 1646737)) (node (lf 34637770711055) (lf 963872580610506780) (lf 34637770711055) (lf 34637770711055)) (node (lf 53332287348821) (lf 138553766936676) (lf 53332287348821) (lf 53332287348821)) (node (lf 16577781975) (lf 124809334915092) (lf 16577781975) (lf 16577781975))) (node (node (lf 3422740499) (lf 688133) (lf 792718200973688858) (lf 3422740499)) (node (lf 1531963) (lf 14362001452) (lf 1531963) (lf 1531963)) (node (lf 123710025162959) (lf 9298086856935755857978) (lf 123710025162959) (lf 123710025162959)) (node (lf 3449251) (lf 1130512369261789222) (lf 3449251) (lf 3449251))) (node (node (lf 12550627475) (lf 927853682350473292) (lf 1044926379994890278) (lf 12550627475)) (node (lf 118210990497987) (lf 7600878309163263246382) (lf 118210990497987) (lf 118210990497987)) (node (lf 66527500738633) (lf 8486484171881704013902) (lf 66527500738633) (lf 66527500738633)) (node (lf 3506487) (lf 999917872787210328) (lf 3506487) (lf 3506487))) (node (node (lf 1026913085091496068) (lf 1026943869269082208) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 12322920488879339913230) (lf 119858981978166) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16040911023) (lf 9372081021903331885156) (lf 16040911023) (lf 16040911023)) (node (lf 3506533) (lf 999876089398935564) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1597575) (lf 3473779) (lf 6051252710184853962766) (lf 1597575)) (node (lf 3288670247) (lf 1144052852743716988) (lf 3288670247) (lf 3288670247)) (node (lf 1843401) (lf 117661435084876) (lf 1843401) (lf 1843401)) (node (lf 2023669) (lf 1022425976460066828) (lf 2023669) (lf 2023669))) (node (node (lf 24740957888523) (lf 112155286667269) (lf 846758097967349780) (lf 24740957888523)) (node (lf 11879702697) (lf 117653516222492) (lf 11879702697) (lf 11879702697)) (node (lf 1794139) (lf 9371864823832450269238) (lf 1794139) (lf 1794139)) (node (lf 9187586568371679461560) (lf 1022405086678351898) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 10201768068) (lf 16912449541) (lf 990888685782564896) (lf 10201768068)) (node (lf 68723570745373) (lf 981896874993221676) (lf 68723570745373) (lf 68723570745373)) (node (lf 1585320401457315872) (lf 9298185936127558189114) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3293461) (lf 1130512370469748792) (lf 3293461) (lf 3293461))) (node (node (lf 14966595739) (lf 1008919575154917454) (lf 882808885621538876) (lf 14966595739)) (node (lf 13490512069) (lf 918829987132964910) (lf 13490512069) (lf 13490512069)) (node (lf 811083) (lf 1144034160575987796) (lf 811083) (lf 811083)) (node (lf 3162439) (lf 6493920523659648335884) (lf 3162439) (lf 3162439)))) (node (node (node (lf 122887) (lf 3383707) (lf 990895281644470286) (lf 122887)) (node (lf 12416589993) (lf 12214255644) (lf 12416589993) (lf 12416589993)) (node (lf 102762974708232082422267924) (lf 139651802185806) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 2007157) (lf 1130494775464869902) (lf 2007157) (lf 2007157))) (node (node (lf 13892722831) (lf 11677319173) (lf 990876590483390486) (lf 13892722831)) (node (lf 837769598262853778) (lf 1144034160575987740) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 9224371956382669815962) (lf 9298122883533751631926) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1139548161054703836) (lf 1022424878290599968) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 2214797335) (lf 981884783385329718) (lf 999920074293493792) (lf 2214797335)) (node (lf 103366442483872) (lf 1135024762163740716) (lf 103366442483872) (lf 103366442483872)) (node (lf 811043) (lf 9150548943038434689100) (lf 811043) (lf 811043)) (node (lf 3293473) (lf 138001997414462) (lf 3293473) (lf 3293473))) (node (node (lf 1297054836503805968) (lf 136348368306260) (lf 999917870841004094) (lf 1297054836503805968)) (node (lf 6107521035) (lf 1035923578652622894) (lf 6107521035) (lf 6107521035)) (node (lf 2056363) (lf 8412724221582542372950) (lf 2056363) (lf 2056363)) (node (lf 3473749) (lf 7969687071156861091852) (lf 3473749) (lf 3473749)))) (node (node (node (lf 79791760605869320014184452) (lf 1089564) (lf 6936669407425293664276) (lf 79791760605869320014184452)) (node (lf 33538393350181) (lf 100061195714588) (lf 33538393350181) (lf 33538393350181)) (node (lf 122610110881943) (lf 125358956118106) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800663) (lf 1022399588717477908) (lf 8523800663) (lf 8523800663))) (node (node (lf 10805715085) (lf 1144009971319816197) (lf 6125039693076896153626) (lf 10805715085)) (node (lf 1107986125593821334) (lf 95663149137964) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 69825498701911) (lf 9298276005921082507318) (lf 69825498701911) (lf 69825498701911)) (node (lf 8523849825) (lf 1022435873675477028) (lf 8523849825) (lf 8523849825))) (node (node (lf 12416458905) (lf 963872583899070522) (lf 8560081975002093977638) (lf 12416458905)) (node (lf 125907840344261) (lf 112161863598126) (lf 125907840344261) (lf 125907840344261)) (node (lf 108203214782563847118798886) (lf 1035941170838667342) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3440943) (lf 1044959921273897028) (lf 3440943) (lf 3440943))) (node (node (lf 11476983971) (lf 1144031962022789206) (lf 11476983971) (lf 11476983971)) (node (lf 13758980237) (lf 9371972905825460846638) (lf 13758980237) (lf 13758980237)) (node (lf 8523735143) (lf 8486529214475047567450) (lf 8523735143) (lf 8523735143)) (node (lf 3490139) (lf 792710504392294412) (lf 3490139) (lf 3490139)))) (node (node (node (lf 7379454317793767374980) (lf 123154362794012) (lf 6789149498030877360148) (lf 7379454317793767374980)) (node (lf 97318524510375) (lf 1135009369000722460) (lf 97318524510375) (lf 97318524510375)) (node (lf 103971162662587912732344344) (lf 139653412798566) (lf 103971162662587912732344344) (lf 103971162662587912732344344)) (node (lf 8121131113) (lf 1022407285433204758) (lf 8121131113) (lf 8121131113))) (node (node (lf 10403111059) (lf 14362386518) (lf 7969840201240773361690) (lf 10403111059)) (node (lf 94905178124558541550665770) (lf 15435874348) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 17114603743) (lf 1008908577555513402) (lf 17114603743) (lf 17114603743)) (node (lf 3178761) (lf 138003474595878) (lf 3178761) (lf 3178761))) (node (node (lf 14698373275) (lf 981896877879017548) (lf 846773491130138672) (lf 14698373275)) (node (lf 118211393151171) (lf 8264961095818015064110) (lf 118211393151171) (lf 118211393151171)) (node (lf 16712016103) (lf 9298167932724164952142) (lf 16712016103) (lf 16712016103)) (node (lf 3227961) (lf 124809469722718) (lf 3227961) (lf 3227961))) (node (node (lf 56628540203047) (lf 1135030260460388448) (lf 56628540203047) (lf 56628540203047)) (node (lf 14966972615) (lf 136351656640566) (lf 14966972615) (lf 14966972615)) (node (lf 1958121) (lf 124807724097604) (lf 1958121) (lf 1958121)) (node (lf 3457383) (lf 990900779068473356) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 286731) (lf 3359083) (lf 5903624714399380570126) (lf 286731)) (node (lf 127005875314855) (lf 1135032459349426276) (lf 127005875314855) (lf 127005875314855)) (node (lf 15101190349) (lf 12482936890) (lf 15101190349) (lf 15101190349)) (node (lf 130857723297968) (lf 1022401787203895308) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 9597722763) (lf 138547391594524) (lf 6936768486617095995412) (lf 9597722763)) (node (lf 1071953480082866342) (lf 1035940071326973980) (lf 1071953480082866342) (lf 1071953480082866342)) (node (lf 123709622509721) (lf 7896044233139708969014) (lf 123709622509721) (lf 123709622509721)) (node (lf 66527500640313) (lf 1022418280549646358) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 7748434236364146507923) (lf 15033475168) (lf 999883785980330010) (lf 7748434236364146507923)) (node (lf 103916399648923) (lf 927841584031383596) (lf 103916399648923) (lf 103916399648923)) (node (lf 14967070927) (lf 9298122885732774887482) (lf 14967070927) (lf 14967070927)) (node (lf 3195149) (lf 138000520953904) (lf 3195149) (lf 3195149))) (node (node (lf 15944730714125) (lf 1135019265209892940) (lf 999895880608235568) (lf 15944730714125)) (node (lf 8486430125394151096454) (lf 9371765740242601426990) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15638241449) (lf 9298194954321929224270) (lf 15638241449) (lf 15638241449)) (node (lf 3391803) (lf 6051171644292049518604) (lf 3391803) (lf 3391803)))) (node (node (node (lf 1597587) (lf 3449251) (lf 990879888481452046) (lf 1597587)) (node (lf 7046766629) (lf 102258474057756) (lf 7046766629) (lf 7046766629)) (node (lf 6107603027) (lf 136353133035596) (lf 6107603027) (lf 6107603027)) (node (lf 2056439) (lf 138003474382860) (lf 2056439) (lf 2056439))) (node (node (lf 81000834017446539126980612) (lf 117653515894789) (lf 972858889278570516) (lf 81000834017446539126980612)) (node (lf 1466419) (lf 138546787287068) (lf 1466419) (lf 1466419)) (node (lf 104576584825607806998102042) (lf 8412643139197063512118) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 1040507) (lf 1022424877887946778) (lf 1040507) (lf 1040507))) (node (node (lf 10256777044238889312262) (lf 17046683655) (lf 990895282852429856) (lf 10256777044238889312262)) (node (lf 69823216705583) (lf 981897974504865836) (lf 69823216705583) (lf 69823216705583)) (node (lf 123710025179297) (lf 927853679062138956) (lf 123710025179297) (lf 123710025179297)) (node (lf 3293463) (lf 1044959920468590648) (lf 3293463) (lf 3293463))) (node (node (lf 14966546583) (lf 1144027563506122757) (lf 990910677894496316) (lf 14966546583)) (node (lf 14564270277) (lf 927837186387722286) (lf 14564270277) (lf 14564270277)) (node (lf 1941731) (lf 1117018059967332436) (lf 1941731) (lf 1941731)) (node (lf 3375437) (lf 990873291277369356) (lf 3375437) (lf 3375437)))) (node (node (node (lf 1237127) (lf 3539327) (lf 990910674807488526) (lf 1237127)) (node (lf 3154485291) (lf 14362001436) (lf 3154485291) (lf 3154485291)) (node (lf 48934106488855) (lf 15435874388) (lf 48934106488855) (lf 48934106488855)) (node (lf 8389566549) (lf 1022424877082640398) (lf 8389566549) (lf 8389566549))) (node (node (lf 1187857) (lf 837765197262700590) (lf 990883187553255446) (lf 1187857)) (node (lf 34638307680279) (lf 1135032458745249820) (lf 34638307680279) (lf 34638307680279)) (node (lf 1135030266232520908) (lf 9371927874227233570870) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 8523800687) (lf 138003474546720) (lf 8523800687) (lf 8523800687))) (node (node (lf 5972893717) (lf 1035927978913873974) (lf 990888686051000356) (lf 5972893717)) (node (lf 14161600707) (lf 1144034160575987756) (lf 14161600707) (lf 14161600707)) (node (lf 1876069) (lf 9371954907919625748556) (lf 1876069) (lf 1876069)) (node (lf 3326245) (lf 15235514430) (lf 3326245) (lf 3326245))) (node (node (lf 10625756950164750401552) (lf 981902372551442437) (lf 999920076709412932) (lf 10625756950164750401552)) (node (lf 14698537163) (lf 9150548926545760272430) (lf 14698537163) (lf 14698537163)) (node (lf 7315693645) (lf 9150611998930776129622) (lf 7315693645) (lf 7315693645)) (node (lf 3473751) (lf 6493974566855176880140) (lf 3473751) (lf 3473751)))) (node (node (node (lf 1646727) (lf 102258473926661) (lf 8559982885914686996500) (lf 1646727)) (node (lf 90673421238059478307651596) (lf 1035927976698888220) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 9076798002144061571270) (lf 125359358771296) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114800375) (lf 1022420479438716948) (lf 17114800375) (lf 17114800375))) (node (node (lf 1450129) (lf 12482723845) (lf 7969714100451206758426) (lf 1450129)) (node (lf 12416639145) (lf 1135002771930857516) (lf 12416639145) (lf 12416639145)) (node (lf 69825364418639) (lf 9150503897146556252218) (lf 69825364418639) (lf 69825364418639)) (node (lf 211114555015264) (lf 1022418281623388198) (lf 211114555015264) (lf 211114555015264))) (node (node (lf 32437539397651) (lf 1035930177802911802) (lf 8560118003799113007142) (lf 32437539397651)) (node (lf 1026932878649892996) (lf 123156980039726) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 9076870068535266394310) (lf 8265105228598277226574) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3244337) (lf 1130525565549002822) (lf 3244337) (lf 3244337))) (node (node (lf 55528357437477) (lf 1026940570868416602) (lf 55528357437477) (lf 55528357437477)) (node (lf 8707854107422429315212) (lf 9372062977818008420398) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7449731119) (lf 9298185957018279116896) (lf 7449731119) (lf 7449731119)) (node (lf 3375457) (lf 846753699920838668) (lf 3375457) (lf 3375457))))) (node (node (node (node (lf 1138821) (lf 3506539) (lf 7969660050658608447502) (lf 1138821)) (node (lf 6715398561535624495238) (lf 1144039658738401380) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1843407) (lf 125356808634426) (lf 1843407) (lf 1843407)) (node (lf 974947) (lf 1022408384273760268) (lf 974947) (lf 974947))) (node (node (lf 10403045515) (lf 139646432673799) (lf 8560081965106489327636) (lf 10403045515)) (node (lf 1071952929991475342) (lf 113255335444508) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 136904298930329) (lf 9297996782744185028662) (lf 136904298930329) (lf 136904298930329)) (node (lf 136905641238745) (lf 1130512368188047382) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 10182728842672787832836) (lf 15301910628) (lf 738678303980027936) (lf 10182728842672787832836)) (node (lf 1126003273486385306) (lf 1144014369366392876) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 17114587343) (lf 9298140900131284402234) (lf 17114587343) (lf 17114587343)) (node (lf 3244303) (lf 1022435874480783408) (lf 3244303) (lf 3244303))) (node (node (lf 33537319477269) (lf 113255335444485) (lf 990895284463042616) (lf 33537319477269)) (node (lf 1646665) (lf 8043618181331607306286) (lf 1646665) (lf 1646665)) (node (lf 16712016041) (lf 981902372551442516) (lf 16712016041) (lf 16712016041)) (node (lf 3522875) (lf 639588117061419020) (lf 3522875) (lf 3522875)))) (node (node (node (lf 172037) (lf 3391869) (lf 747675607630135310) (lf 172037)) (node (lf 11342766245) (lf 126450682658844) (lf 11342766245) (lf 11342766245)) (node (lf 14430134419) (lf 117661569302606) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 1044959917515800588) (lf 2056419) (lf 2056419))) (node (node (lf 112159850864772) (lf 123154362794028) (lf 990900779605344276) (lf 112159850864772)) (node (lf 3959840787) (lf 1026938369496236060) (lf 3959840787) (lf 3959840787)) (node (lf 121510733439131) (lf 1008906378532257846) (lf 121510733439131) (lf 121510733439131)) (node (lf 2089211) (lf 1022407286104293408) (lf 2089211) (lf 2089211))) (node (node (lf 12282159251) (lf 927841587722567734) (lf 120957016981536) (lf 12282159251)) (node (lf 12685090977) (lf 119852807913516) (lf 12685090977) (lf 12685090977)) (node (lf 15101304993) (lf 9298086866831360507980) (lf 15101304993) (lf 15101304993)) (node (lf 3375389) (lf 1022435875286089788) (lf 3375389) (lf 3375389))) (node (node (lf 999887088542466190) (lf 117656804573268) (lf 891820483057057854) (lf 999887088542466190)) (node (lf 15638143177) (lf 9150512897748741242926) (lf 15638143177) (lf 15638143177)) (node (lf 1958115) (lf 1144040757645852756) (lf 1958115) (lf 1958115)) (node (lf 3359055) (lf 990874390789013516) (lf 3359055) (lf 3359055)))) (node (node (node (lf 139269) (lf 3342721) (lf 675621312126959636) (lf 139269)) (node (lf 3959775243) (lf 15435874332) (lf 3959775243) (lf 3959775243)) (node (lf 103367511405016791359471638) (lf 119861129461846) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 16980549861) (lf 1130522263255973902) (lf 16980549861) (lf 16980549861))) (node (node (lf 2214731789) (lf 981880385338818606) (lf 846759197478977558) (lf 2214731789)) (node (lf 93696104730988573316399126) (lf 1144040757645852700) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 138553297944780) (lf 9371954895824997842998) (lf 138553297944780) (lf 138553297944780)) (node (lf 115457101795695841518534718) (lf 1022408385884373028) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 10268893333) (lf 1144014369970962486) (lf 882795691482005540) (lf 10268893333)) (node (lf 46734412161093) (lf 1117019159478976556) (lf 46734412161093) (lf 46734412161093)) (node (lf 107598678076771388835266596) (lf 9298194953222417596492) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3309863) (lf 138004279394366) (lf 3309863) (lf 3309863))) (node (node (lf 15100813465) (lf 1008923973201428566) (lf 8560289168072744091736) (lf 15100813465)) (node (lf 1495254455082893380) (lf 9150566940944269787182) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 7315497005) (lf 9371981935014948159574) (lf 7315497005) (lf 7315497005)) (node (lf 3277145) (lf 7969714092754625363980) (lf 3277145) (lf 3277145)))) (node (node (node (lf 1646725) (lf 112159246352412) (lf 6936696429023057936404) (lf 1646725)) (node (lf 26941189316623) (lf 918836583665713180) (lf 26941189316623) (lf 26941189316623)) (node (lf 9076798002144061472918) (lf 139653010145376) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 17114783975) (lf 1022424877485293588) (lf 17114783975) (lf 17114783975))) (node (node (lf 3422724115) (lf 13691297868) (lf 747682204699901978) (lf 3422724115)) (node (lf 16711622825) (lf 13690830892) (lf 16711622825) (lf 16711622825)) (node (lf 123710025195727) (lf 8043708259921224646714) (lf 123710025195727) (lf 123710025195727)) (node (lf 3293443) (lf 137999849865254) (lf 3293443) (lf 3293443))) (node (node (lf 50031738707979) (lf 1135009369739460666) (lf 972868784883220518) (lf 50031738707979)) (node (lf 98530627489893313900199942) (lf 138550143057966) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 9076870067985174806694) (lf 9298122896727891165262) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3408183) (lf 138003475005528) (lf 3408183) (lf 3408183))) (node (node (lf 125905424130211) (lf 1135026961925505114) (lf 125905424130211) (lf 125905424130211)) (node (lf 52232104501263) (lf 113261912113206) (lf 52232104501263) (lf 52232104501263)) (node (lf 1958063) (lf 9372081019704308629600) (lf 1958063) (lf 1958063)) (node (lf 3375461) (lf 882782497342472204) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 1138823) (lf 3359091) (lf 6125012664882062114830) (lf 1138823)) (node (lf 8486322024707295297670) (lf 1144040758250029158) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1843405) (lf 139650460008506) (lf 1843405) (lf 1843405)) (node (lf 811059) (lf 124803965501452) (lf 811059) (lf 811059))) (node (node (lf 13624369291) (lf 100059182366725) (lf 990893083023835156) (lf 13624369291)) (node (lf 11215841098488869093392) (lf 1117005965339246620) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1117012018962432152) (lf 8043699250522946633782) (lf 1117012018962432152) (lf 1117012018962432152)) (node (lf 1121531563521933528) (lf 1022439171270885398) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 83572884127876) (lf 15436144742) (lf 990883188224344096) (lf 83572884127876)) (node (lf 33539064438813) (lf 1135009369000722476) (lf 33539064438813) (lf 33539064438813)) (node (lf 53332690018337) (lf 9298167921729048674362) (lf 53332690018337) (lf 53332690018337)) (node (lf 3195157) (lf 1130525564072607792) (lf 3195157) (lf 3195157))) (node (node (lf 10478020865789331144716) (lf 963883579015348302) (lf 999900278654746680) (lf 10478020865789331144716)) (node (lf 5973286981) (lf 9297996778346138517550) (lf 5973286981) (lf 5973286981)) (node (lf 892971) (lf 1144031961552699476) (lf 892971) (lf 892971)) (node (lf 3195205) (lf 5903624713299868942348) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1220741) (lf 3506557) (lf 7969786151448175050766) (lf 1220741)) (node (lf 11879653541) (lf 11677319196) (lf 11879653541) (lf 11879653541)) (node (lf 48933972254741) (lf 126457662455886) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 1022405085873045518) (lf 1859763) (lf 1859763))) (node (node (lf 9961593089371192508422) (lf 139646432804869) (lf 999920073488187412) (lf 9961593089371192508422)) (node (lf 12282388627) (lf 1008926169741606940) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029675162) (lf 8265105215404137693238) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 14020088513050675347516) (lf 1022420480244023328) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 7896026202252887867526) (lf 963870384741597238) (lf 990900780410650656) (lf 7896026202252887867526)) (node (lf 12617973920) (lf 981902372551442476) (lf 12617973920) (lf 12617973920)) (node (lf 827491) (lf 1144026463994544204) (lf 827491) (lf 827491)) (node (lf 3211553) (lf 1044959920737026108) (lf 3211553) (lf 3211553))) (node (node (lf 122056126677134) (lf 123154362794068) (lf 972886377069330494) (lf 122056126677134)) (node (lf 6107537483) (lf 981880382318870574) (lf 6107537483) (lf 6107537483)) (node (lf 1859787) (lf 9150566962934502342742) (lf 1859787) (lf 1859787)) (node (lf 3490127) (lf 6789095450437302304780) (lf 3490127) (lf 3490127)))) (node (node (node (lf 204817) (lf 95666437472284) (lf 6125012668180596998164) (lf 204817)) (node (lf 12550758563) (lf 837769590141796380) (lf 12550758563) (lf 12550758563)) (node (lf 119311441748119) (lf 138552827412566) (lf 119311441748119) (lf 119311441748119)) (node (lf 8121147479) (lf 1130525561790906382) (lf 8121147479) (lf 8121147479))) (node (node (lf 9731956877) (lf 1035923580867362862) (lf 120956345892886) (lf 9731956877)) (node (lf 1107986675685277846) (lf 11677319212) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 53332690034767) (lf 9150620988537844842550) (lf 53332690034767) (lf 53332690034767)) (node (lf 140204511707358) (lf 1022424878559035428) (lf 140204511707358) (lf 140204511707358))) (node (node (lf 10805780629) (lf 102263507550266) (lf 999920074561929252) (lf 10805780629)) (node (lf 97926681079912863791333380) (lf 1144052852273938476) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892455) (lf 981897974504915022) (lf 1892455) (lf 1892455)) (node (lf 3457325) (lf 138003474841668) (lf 3457325) (lf 3457325))) (node (node (lf 11208532131) (lf 1117010364392734806) (lf 11208532131) (lf 11208532131)) (node (lf 12249124496039062568972) (lf 9371954891426951331886) (lf 12249124496039062568972) (lf 12249124496039062568972)) (node (lf 16980484325) (lf 8486511200076538052698) (lf 16980484325) (lf 16980484325)) (node (lf 3391835) (lf 747674508118507532) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1384601) (lf 9060384796) (lf 8191075026037589147668) (lf 1384601)) (node (lf 91277957943850287122169894) (lf 981886979388424220) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 66526426882133) (lf 139653278580836) (lf 66526426882133) (lf 66526426882133)) (node (lf 16577781943) (lf 1022439171136667668) (lf 16577781943) (lf 16577781943))) (node (node (lf 10134659219) (lf 1089620) (lf 990888685379911706) (lf 10134659219)) (node (lf 34638710399027) (lf 14630469676) (lf 34638710399027) (lf 34638710399027)) (node (lf 140202833862871) (lf 9371873833230728282170) (lf 140202833862871) (lf 140202833862871)) (node (lf 3482023) (lf 1022435873809694758) (lf 3482023) (lf 3482023))) (node (node (lf 14698111123) (lf 112159112200268) (lf 7969885243834116915238) (lf 14698111123)) (node (lf 127007083520195) (lf 819750795330633774) (lf 127007083520195) (lf 127007083520195)) (node (lf 13282196222757233557544) (lf 9150566958536455831630) (lf 13282196222757233557544) (lf 13282196222757233557544)) (node (lf 3522871) (lf 1130525566756962392) (lf 3522871) (lf 3522871))) (node (node (lf 125355399856260) (lf 1026943869403299936) (lf 125355399856260) (lf 125355399856260)) (node (lf 100949364644899552838074382) (lf 123157516910646) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 17114718415) (lf 9298276032309361573990) (lf 17114718415) (lf 17114718415)) (node (lf 3359079) (lf 1044912086343729164) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204363) (lf 3506547) (lf 6125039686479826386958) (lf 1204363)) (node (lf 3825541159) (lf 1144052852877934716) (lf 3825541159) (lf 3825541159)) (node (lf 1843345) (lf 119860458373196) (lf 1843345) (lf 1843345)) (node (lf 2056437) (lf 972854491970469900) (lf 2056437) (lf 2056437))) (node (node (lf 24740957921293) (lf 112159112134700) (lf 7969840197942238478356) (lf 24740957921293)) (node (lf 11879702673) (lf 119852807913500) (lf 11879702673) (lf 11879702673)) (node (lf 12765696389844703002698) (lf 927841584434233398) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 1121531562716496056) (lf 1022407285701640218) (lf 1121531562716496056) (lf 1121531562716496056))) (node (node (lf 1237015) (lf 16912523388) (lf 8560081971703559094304) (lf 1237015)) (node (lf 16980091067) (lf 1117004865827602476) (lf 16980091067) (lf 16980091067)) (node (lf 123710025212121) (lf 9371972912422530613306) (lf 123710025212121) (lf 123710025212121)) (node (lf 3162391) (lf 1022435875017654328) (lf 3162391) (lf 3162391))) (node (node (lf 10805764239) (lf 1008919575289135182) (lf 120958896029756) (lf 10805764239)) (node (lf 1646791) (lf 8265060175009817395246) (lf 1646791) (lf 1646791)) (node (lf 811051) (lf 1026943867054456916) (lf 811051) (lf 811051)) (node (lf 3211591) (lf 6789068428839538032652) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3408255) (lf 972855590743687182) (lf 188423)) (node (lf 15637815465) (lf 12482723868) (lf 15637815465) (lf 15637815465)) (node (lf 12544308434414017740820) (lf 14362001492) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8389599349) (lf 1022413881966198798) (lf 8389599349) (lf 8389599349))) (node (node (lf 11745222795) (lf 11678031918) (lf 6789122477532624715798) (lf 11745222795)) (node (lf 1499191) (lf 1026943867054456860) (lf 1499191) (lf 1499191)) (node (lf 123709890977997) (lf 9371909859828724056118) (lf 123709890977997) (lf 123709890977997)) (node (lf 1139548161054703804) (lf 1022425977802244128) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 3825410071) (lf 1008906381149601846) (lf 1044956070567280672) (lf 3825410071)) (node (lf 4765294659) (lf 1144031961552699436) (lf 4765294659) (lf 4765294659)) (node (lf 1876195) (lf 9371909871923351961676) (lf 1876195) (lf 1876195)) (node (lf 3326241) (lf 118753900298302) (lf 3326241) (lf 3326241))) (node (node (lf 10625756950164750401552) (lf 138547391594580) (lf 1044953867785797694) (lf 10625756950164750401552)) (node (lf 13893214411) (lf 1116988373153251374) (lf 13893214411) (lf 13893214411)) (node (lf 1663147) (lf 8486511197877514797142) (lf 1663147) (lf 1663147)) (node (lf 3490133) (lf 990876589812301836) (lf 3490133) (lf 3490133)))) (node (node (node (lf 1106053) (lf 229383) (lf 693635710636474388) (lf 1106053)) (node (lf 26941055082509) (lf 963870381587218460) (lf 26941055082509) (lf 26941055082509)) (node (lf 119311441649815) (lf 126458467762266) (lf 119311441649815) (lf 119311441649815)) (node (lf 8523800631) (lf 1022401787740766228) (lf 8523800631) (lf 8523800631))) (node (node (lf 11879456909) (lf 1144009971790233646) (lf 6493974574551758274586) (lf 11879456909)) (node (lf 1515577) (lf 963865983540641836) (lf 1515577) (lf 1515577)) (node (lf 69825498701903) (lf 9372062982216054931510) (lf 69825498701903) (lf 69825498701903)) (node (lf 8523817057) (lf 124809335046180) (lf 8523817057) (lf 8523817057))) (node (node (lf 14563942553) (lf 1008908580172857402) (lf 6936804525309719674918) (lf 14563942553)) (node (lf 918844288368394372) (lf 113261375242286) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 108203214782563297027211302) (lf 1117005965339295822) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3457327) (lf 1022435875957178438) (lf 3457327) (lf 3457327))) (node (node (lf 12013887651) (lf 1144031962157006934) (lf 12013887651) (lf 12013887651)) (node (lf 14832738501) (lf 9150620984139798331438) (lf 14832738501) (lf 14832738501)) (node (lf 7449927759) (lf 9298185953719744233562) (lf 7449927759) (lf 7449927759)) (node (lf 3539291) (lf 7969786150348663422988) (lf 3539291) (lf 3539291)))) (node (node (node (lf 1138699) (lf 125353386082332) (lf 6936723450620822208532) (lf 1138699)) (node (lf 97318524510351) (lf 1144016568389681180) (lf 97318524510351) (lf 97318524510351)) (node (lf 103972048137830297584074776) (lf 138555109113976) (lf 103972048137830297584074776) (lf 103972048137830297584074776)) (node (lf 8121131097) (lf 1022408384944848918) (lf 8121131097) (lf 8121131097))) (node (node (lf 12013723795) (lf 14630469637) (lf 990895282449776666) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 16643981356) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 122610245099727) (lf 1116994970223018042) (lf 122610245099727) (lf 122610245099727)) (node (lf 3211529) (lf 1130525563401519142) (lf 3211529) (lf 3211529))) (node (node (lf 981886983751221386) (lf 1008918475643289676) (lf 990895283926171696) (lf 981886983751221386)) (node (lf 127007486173379) (lf 8412535048407959912494) (lf 127007486173379) (lf 127007486173379)) (node (lf 15638257865) (lf 9371954909019137376334) (lf 15638257865) (lf 15638257865)) (node (lf 3277113) (lf 138003609256030) (lf 3277113) (lf 3277113))) (node (node (lf 88858040197222780681601030) (lf 1144037459580928096) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 13893165199) (lf 138550679928886) (lf 13893165199) (lf 13893165199)) (node (lf 1958065) (lf 1022395190134030348) (lf 1958065) (lf 1958065)) (node (lf 3506535) (lf 990910674673270796) (lf 3506535) (lf 3506535)))))) (node (node (node (node (node (lf 548875) (lf 3391851) (lf 6124985643284297842702) (lf 548875)) (node (lf 127005338427555) (lf 1135032459483644004) (lf 127005338427555) (lf 127005338427555)) (node (lf 1695949) (lf 117660227125306) (lf 1695949) (lf 1695949)) (node (lf 958563) (lf 1022405085738827788) (lf 958563) (lf 958563))) (node (node (lf 10403029131) (lf 138547525812252) (lf 792714902438805524) (lf 10403029131)) (node (lf 8781442908838841073806) (lf 1117004865827602460) (lf 8781442908838841073806) (lf 8781442908838841073806)) (node (lf 136903762043081) (lf 8043618185729653817398) (lf 136903762043081) (lf 136903762043081)) (node (lf 113643491687329514818043960) (lf 124804636590102) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1220629) (lf 15033171975) (lf 8191327230915257237530) (lf 1220629)) (node (lf 103916399583387) (lf 1008906378532012076) (lf 103916399583387) (lf 103916399583387)) (node (lf 17114587355) (lf 9371909862027747311674) (lf 17114587355) (lf 17114587355)) (node (lf 3244301) (lf 1022424879364341808) (lf 3244301) (lf 3244301))) (node (node (lf 33537051025429) (lf 1135019265344110668) (lf 1044931877553029168) (lf 33537051025429)) (node (lf 8486466154191170060422) (lf 7527109347266800336942) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136904835899593) (lf 9298276019115222040654) (lf 136904835899593) (lf 136904835899593)) (node (lf 3440955) (lf 6124958620587021942796) (lf 3440955) (lf 3440955)))) (node (node (node (lf 1597603) (lf 3187075) (lf 8560009904213916385294) (lf 1597603)) (node (lf 3825606697) (lf 113254932512796) (lf 3825606697) (lf 3825606697)) (node (lf 6107619411) (lf 138552156323916) (lf 6107619411) (lf 6107619411)) (node (lf 2023651) (lf 999876089734742028) (lf 2023651) (lf 2023651))) (node (node (lf 79174300680324) (lf 117656670355500) (lf 120956211675156) (lf 79174300680324)) (node (lf 3959873587) (lf 139646433132572) (lf 3959873587) (lf 3959873587)) (node (lf 122610379350227) (lf 9298086854736732602422) (lf 122610379350227) (lf 122610379350227)) (node (lf 1007707) (lf 124809334964250) (lf 1007707) (lf 1007707))) (node (node (lf 118207768879251) (lf 17046757502) (lf 8191201133424225517600) (lf 118207768879251)) (node (lf 69823216672815) (lf 1008919572671741996) (lf 69823216672815) (lf 69823216672815)) (node (lf 15101321377) (lf 7896134317226884448332) (lf 15101321377) (lf 15101321377)) (node (lf 3326231) (lf 1022424880169648188) (lf 3326231) (lf 3326231))) (node (node (lf 14966546575) (lf 1144027563976278094) (lf 8191327249606954909756) (lf 14966546575)) (node (lf 15638012101) (lf 7896134300734210031662) (lf 15638012101) (lf 15638012101)) (node (lf 2056429) (lf 1135032458745249876) (lf 2056429) (lf 2056429)) (node (lf 3440973) (lf 8191020978444014092300) (lf 3440973) (lf 3440973)))) (node (node (node (lf 1368199) (lf 3178881) (lf 5903633724897170210836) (lf 1368199)) (node (lf 3959791659) (lf 14630469660) (lf 3959791659) (lf 3959791659)) (node (lf 52232641372183) (lf 16643981396) (lf 52232641372183) (lf 52232641372183)) (node (lf 7852564565) (lf 1022425976594284558) (lf 7852564565) (lf 7852564565))) (node (node (lf 1140973581) (lf 927837189810274350) (lf 8560036930209727168534) (lf 1140973581)) (node (lf 34638307581975) (lf 1144039658134208540) (lf 34638307581975) (lf 34638307581975)) (node (lf 123160135155916) (lf 8412724203990356328502) (lf 123160135155916) (lf 123160135155916)) (node (lf 8523735135) (lf 1022439171941974048) (lf 8523735135) (lf 8523735135))) (node (node (lf 3825475609) (lf 1116992772072472630) (lf 990893084097576996) (lf 3825475609)) (node (lf 8338874188302428700867) (lf 1135030259721961516) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 57731139018789) (lf 8486529206778466173004) (lf 57731139018789) (lf 57731139018789)) (node (lf 3211559) (lf 16846127166) (lf 3211559) (lf 3211559))) (node (node (lf 1319065) (lf 981902375437156438) (lf 999920076843630662) (lf 1319065)) (node (lf 14698504387) (lf 9298122879135705120814) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 9298185951520720978006) (lf 7315693613) (lf 7315693613)) (node (lf 3490135) (lf 6789122472035066576908) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1187973) (lf 102263507337244) (lf 6125039689778361270292) (lf 1187973)) (node (lf 90673421238057828838834188) (lf 1116992771199516700) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 8191327264458147414166) (lf 126458870415456) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16712130791) (lf 1130506870495608852) (lf 16712130791) (lf 16712130791))) (node (node (lf 1204243) (lf 12483338298) (lf 990879889286758426) (lf 1204243)) (node (lf 12416639129) (lf 1144009971319816236) (lf 12416639129) (lf 12416639129)) (node (lf 12913153249393756520526) (lf 9298077849736501100602) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3162371) (lf 1022420480646676518) (lf 3162371) (lf 3162371))) (node (node (lf 32437539397643) (lf 1035930177937129530) (lf 846767993571999782) (lf 32437539397643)) (node (lf 1630279) (lf 125356003328046) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 8412679181188222074958) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3260721) (lf 1044959921408114758) (lf 3260721) (lf 3260721))) (node (node (lf 10773096719422698307588) (lf 1035947770123173978) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 1695823) (lf 9372080992216517935150) (lf 1695823) (lf 1695823)) (node (lf 1958119) (lf 9371972933313251541088) (lf 1958119) (lf 1958119)) (node (lf 3408225) (lf 7969840193544191967244) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 1204357) (lf 3539307) (lf 990873291411587086) (lf 1204357)) (node (lf 8486285992611741450374) (lf 1117019160351539302) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695889) (lf 126456320278586) (lf 1695889) (lf 1695889)) (node (lf 974931) (lf 1022413881831981068) (lf 974931) (lf 974931))) (node (node (lf 11476787339) (lf 360453) (lf 6936804515414115024916) (lf 11476787339)) (node (lf 1450033) (lf 963883575726948380) (lf 1450033) (lf 1450033)) (node (lf 1117015867454570696) (lf 7600977392753112088630) (lf 1117015867454570696) (lf 1117015867454570696)) (node (lf 136905641238713) (lf 1022435872735952918) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 83418980732527781374738436) (lf 15301927012) (lf 990882088712699936) (lf 83418980732527781374738436)) (node (lf 9224218816401005428890) (lf 927843783054671916) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 9371954918371161194702) (lf 9371927876426256826426) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 3260687) (lf 124809335144496) (lf 3260687) (lf 3260687))) (node (node (lf 33537319477261) (lf 113258623828046) (lf 882806686598283320) (lf 33537319477261)) (node (lf 4899528773) (lf 8264979110216524578862) (lf 4899528773) (lf 4899528773)) (node (lf 9150634525732254580904) (lf 1008923970718318676) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3309887) (lf 7969633027961332547596) (lf 3309887) (lf 3309887)))) (node (node (node (lf 303109) (lf 3416479) (lf 7305658328797149446158) (lf 303109)) (node (lf 11879653543) (lf 136347495268380) (lf 11879653543) (lf 11879653543)) (node (lf 14698569923) (lf 119860592590926) (lf 14698569923) (lf 14698569923)) (node (lf 2056403) (lf 1022398488803180558) (lf 2056403) (lf 2056403))) (node (node (lf 1171471) (lf 125353251864620) (lf 990910675210141716) (lf 1171471)) (node (lf 11289668611578869858322) (lf 1117010363385823260) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 121510733373595) (lf 1135007169977679926) (lf 121510733373595) (lf 121510733373595)) (node (lf 2056411) (lf 1022408385615937568) (lf 2056411) (lf 2056411))) (node (node (lf 14429642899) (lf 100064484294710) (lf 999887084515213344) (lf 14429642899)) (node (lf 12685025441) (lf 123151745450028) (lf 12685025441) (lf 12685025441)) (node (lf 15101272225) (lf 963882476215369804) (lf 15101272225) (lf 15101272225)) (node (lf 3440925) (lf 1130522266342981692) (lf 3440925) (lf 3440925))) (node (node (lf 122056529363094) (lf 119852807913477) (lf 972885277557686334) (lf 122056529363094)) (node (lf 1663051) (lf 9298086850338686091310) (lf 1663051) (lf 1663051)) (node (lf 2056431) (lf 1135043453861691476) (lf 2056431) (lf 2056431)) (node (lf 3408207) (lf 5903651734897633214476) (lf 3408207) (lf 3408207)))) (node (node (node (lf 204805) (lf 1105925) (lf 7969669061156398088212) (lf 204805)) (node (lf 11745452195) (lf 16643981340) (lf 11745452195) (lf 11745452195)) (node (lf 103367511432038389123694614) (lf 123159664394326) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 138555110105316) (lf 124809334865934) (lf 138555110105316) (lf 138555110105316))) (node (node (lf 3288473613) (lf 1008901983103090734) (lf 990895282181341206) (lf 3288473613)) (node (lf 101717107859607) (lf 1135043453861691420) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499295948) (lf 8486529194683838267446) (lf 138553499295948) (lf 138553499295948)) (node (lf 1148555360443678942) (lf 1022413883442593828) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 10805780631) (lf 918836587491065914) (lf 120957285416996) (lf 10805780631)) (node (lf 55531042054213) (lf 1135033558256893996) (lf 55531042054213) (lf 55531042054213)) (node (lf 9003074085041039229124) (lf 9298276018015710412876) (lf 9003074085041039229124) (lf 9003074085041039229124)) (node (lf 3375405) (lf 1022425980218163268) (lf 3375405) (lf 3375405))) (node (node (lf 15100813457) (lf 1026938371710943318) (lf 1044957174105440350) (lf 15100813457)) (node (lf 1495237412451287052) (lf 9371927869829187059758) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1941733) (lf 9298276023513268551766) (lf 1941733) (lf 1941733)) (node (lf 3293529) (lf 990879888347234316) (lf 3293529) (lf 3293529)))) (node (node (node (lf 1253521) (lf 113254932381701) (lf 720657308400746516) (lf 1253521)) (node (lf 34637904994319) (lf 927843783054671900) (lf 34637904994319) (lf 34637904994319)) (node (lf 9076798001593970114710) (lf 126459138850916) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17114783959) (lf 1022425976996937748) (lf 17114783959) (lf 17114783959))) (node (node (lf 5570207763) (lf 13691314252) (lf 990883187821690906) (lf 5570207763)) (node (lf 16711622809) (lf 13825065004) (lf 16711622809) (lf 16711622809)) (node (lf 140202833862875) (lf 8265069188806141919290) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326211) (lf 1022424878693253158) (lf 3326211) (lf 3326211))) (node (node (lf 10404368996933625331722) (lf 1144016568994218042) (lf 120957419634726) (lf 10404368996933625331722)) (node (lf 98531217785703672605851654) (lf 139649654702126) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1908841) (lf 9371909873022863589454) (lf 1908841) (lf 1908841)) (node (lf 3424567) (lf 999917871176597592) (lf 3424567) (lf 3424567))) (node (node (lf 92370051022980) (lf 1144034161046044762) (lf 92370051022980) (lf 92370051022980)) (node (lf 12322920488879339946054) (lf 12214501430) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 17114718439) (lf 9150621013826612281444) (lf 17114718439) (lf 17114718439)) (node (lf 3424613) (lf 972854491232059404) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 1204359) (lf 3391859) (lf 693632412101591054) (lf 1204359)) (node (lf 1384489) (lf 1135043454465704056) (lf 1384489) (lf 1384489)) (node (lf 15101173905) (lf 113263388508236) (lf 15101173905) (lf 15101173905)) (node (lf 679987) (lf 1022424876948422668) (lf 679987) (lf 679987))) (node (node (lf 7453250302387237781643) (lf 100064618266668) (lf 8191183112428646236180) (lf 7453250302387237781643)) (node (lf 1369121227842846736) (lf 1135020364117164060) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 9150593986187843141784) (lf 8265060179407863906358) (lf 9150593986187843141784) (lf 9150593986187843141784)) (node (lf 1121531563521933496) (lf 1130525562327777302) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 83572884127876) (lf 16643981317) (lf 792721499508572192) (lf 83572884127876)) (node (lf 68723570860077) (lf 1144016568389681196) (lf 68723570860077) (lf 68723570860077)) (node (lf 6510338081) (lf 9371954898024021098554) (lf 6510338081) (lf 6510338081)) (node (lf 3227925) (lf 124806918291512) (lf 3227925) (lf 3227925))) (node (node (lf 10805797015) (lf 981897974504865797) (lf 8191327247407931654200) (lf 10805797015)) (node (lf 7047028805) (lf 9371783754641110941742) (lf 7047028805) (lf 7047028805)) (node (lf 909411) (lf 1117012562409111636) (lf 909411) (lf 909411)) (node (lf 3260741) (lf 6051198665889813790732) (lf 3260741) (lf 3260741)))) (node (node (node (lf 1351813) (lf 3539325) (lf 990888684574605326) (lf 1351813)) (node (lf 12416524453) (lf 819750793317302300) (lf 12416524453) (lf 12416524453)) (node (lf 12544308436063486623812) (lf 136353267253326) (lf 12544308436063486623812) (lf 12544308436063486623812)) (node (lf 1728691) (lf 1022407284896333838) (lf 1728691) (lf 1728691))) (node (node (lf 9961593105863934074886) (lf 139646903238700) (lf 1044956069761974292) (lf 9961593105863934074886)) (node (lf 12550824099) (lf 1117012562409111580) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956933029609626) (lf 8486466144289054965814) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 139104664395965) (lf 124805307678752) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1253401) (lf 963870384875814966) (lf 8191246169420499304480) (lf 1253401)) (node (lf 12617908384) (lf 1008923970718318636) (lf 12617908384) (lf 12617908384)) (node (lf 843875) (lf 8265105227498765598796) (lf 843875) (lf 843875)) (node (lf 3244321) (lf 1130531062436134972) (lf 3244321) (lf 3244321))) (node (node (lf 1318945) (lf 125353251864660) (lf 999907975236206654) (lf 1318945)) (node (lf 5167996939) (lf 1008901980485746734) (lf 5167996939) (lf 5167996939)) (node (lf 1859755) (lf 9298140915524447191126) (lf 1859755) (lf 1859755)) (node (lf 3375445) (lf 6936669403027247153164) (lf 3375445) (lf 3375445)))) (node (node (node (lf 335889) (lf 95666571690012) (lf 6493947549655459119124) (lf 335889)) (node (lf 12550758539) (lf 918834384642424860) (lf 12550758539) (lf 12550758539)) (node (lf 122610110881991) (lf 139652339056726) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147447) (lf 1044959917650018318) (lf 8121147447) (lf 8121147447))) (node (node (lf 11879456911) (lf 1135002772535476270) (lf 999881586957074454) (lf 11879456911)) (node (lf 9076626847213796245654) (lf 819750793317302316) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 69825498701915) (lf 9298194941127789690934) (lf 69825498701915) (lf 69825498701915)) (node (lf 1148555360443678942) (lf 1130511269615927332) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 12416393365) (lf 963872580610506757) (lf 7969786164642314584102) (lf 12416393365)) (node (lf 97926681115941660810297348) (lf 100067235512366) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 57731273252903) (lf 1008919572671791182) (lf 57731273252903) (lf 57731273252903)) (node (lf 3506477) (lf 1022439174357893188) (lf 3506477) (lf 3506477))) (node (node (lf 11476967587) (lf 1135024762768031830) (lf 11476967587) (lf 11476967587)) (node (lf 1495254455082844172) (lf 8486529190285791756334) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 15906676941) (lf 9298167939321234718810) (lf 15906676941) (lf 15906676941)) (node (lf 3440987) (lf 990883186882166796) (lf 3440987) (lf 3440987)))) (node (node (node (lf 1646745) (lf 117656804573212) (lf 8560009907512451268628) (lf 1646745)) (node (lf 91277957943850287122169870) (lf 1026922976333217820) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 66526963769431) (lf 136354877866086) (lf 66526963769431) (lf 66526963769431)) (node (lf 16577650871) (lf 1044959918052671508) (lf 16577650871) (lf 16577650871))) (node (node (lf 10403094675) (lf 688135) (lf 990893083426488346) (lf 10403094675)) (node (lf 34638710399003) (lf 15033172012) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101321431) (lf 963872580610719802) (lf 15101321431) (lf 15101321431)) (node (lf 3514795) (lf 1130522264866586662) (lf 3514795) (lf 3514795))) (node (node (lf 12550627467) (lf 963882476215304197) (lf 999920074696146982) (lf 12550627467)) (node (lf 118211393167559) (lf 7896026214343152943150) (lf 118211393167559) (lf 118211393167559)) (node (lf 15638257893) (lf 9298140911126400680014) (lf 15638257893) (lf 15638257893)) (node (lf 3178809) (lf 1044959922616074328) (lf 3178809) (lf 3178809))) (node (node (lf 125355601207428) (lf 1035951068658057312) (lf 125355601207428) (lf 125355601207428)) (node (lf 14966972619) (lf 125356540198966) (lf 14966972619) (lf 14966972619)) (node (lf 17114718383) (lf 9372063008604333998182) (lf 17114718383) (lf 17114718383)) (node (lf 3408231) (lf 7305793435686459179020) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335435) (lf 3539315) (lf 6493974567954688507918) (lf 1335435)) (node (lf 7046766631) (lf 95660598984732) (lf 7046766631) (lf 7046766631)) (node (lf 1008919579920498832) (lf 123158993305676) (lf 1008919579920498832) (lf 1008919579920498832)) (node (lf 2007267) (lf 1022435872064864268) (lf 2007267) (lf 2007267))) (node (node (lf 42334217805837) (lf 113258623778860) (lf 990895282047123476) (lf 42334217805837)) (node (lf 1450159) (lf 123151745450012) (lf 1450159) (lf 1450159)) (node (lf 12765696389844703002650) (lf 7896134305132256542774) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 1121530463204868280) (lf 1022413882771505178) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 10256632912558071889926) (lf 16912539772) (lf 990893083829141536) (lf 10256632912558071889926)) (node (lf 16912982202) (lf 1144026463994478636) (lf 16912982202) (lf 16912982202)) (node (lf 15101321437) (lf 9298276008120105762874) (lf 15101321437) (lf 15101321437)) (node (lf 3211543) (lf 124809335210040) (lf 3211543) (lf 3211543))) (node (node (lf 14966595735) (lf 1026933973664432206) (lf 999902477678002236) (lf 14966595735)) (node (lf 14564270279) (lf 9150503890549486485550) (lf 14564270279) (lf 14564270279)) (node (lf 614443) (lf 1035951066443415636) (lf 614443) (lf 614443)) (node (lf 3260743) (lf 6936642381429482881036) (lf 3260743) (lf 3260743)))) (node (node (node (lf 319495) (lf 3441023) (lf 120955809021966) (lf 319495)) (node (lf 15637881001) (lf 13690830876) (lf 15637881001) (lf 15637881001)) (node (lf 1761367) (lf 14630469716) (lf 1761367) (lf 1761367)) (node (lf 8121131109) (lf 1022418280012775438) (lf 8121131109) (lf 8121131109))) (node (node (lf 13892706443) (lf 11678048302) (lf 7969714098252183502870) (lf 13892706443)) (node (lf 34638441930791) (lf 1135030259721961500) (lf 34638441930791) (lf 34638441930791)) (node (lf 139103322218715) (lf 8265123229802647207990) (lf 139103322218715) (lf 139103322218715)) (node (lf 1139548161054572732) (lf 1022435873407041568) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 5972893719) (lf 1026920779524898870) (lf 6789149506826970382372) (lf 5972893719)) (node (lf 13356277955) (lf 1008926169741606956) (lf 13356277955) (lf 13356277955)) (node (lf 1892579) (lf 8265123241897275113548) (lf 1892579) (lf 1892579)) (node (lf 3195173) (lf 124809065988158) (lf 3195173) (lf 3195173))) (node (node (lf 1297089471455658008) (lf 138547525812308) (lf 122060555403326) (lf 1297089471455658008)) (node (lf 13758980291) (lf 1135002771931168814) (lf 13758980291) (lf 13758980291)) (node (lf 9224444023323630321834) (lf 9298167937122211463254) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3359063) (lf 8191048000041778364428) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1187975) (lf 1105948) (lf 7969687075554907602964) (lf 1187975)) (node (lf 33538393350157) (lf 981884780365135900) (lf 33538393350157) (lf 33538393350157)) (node (lf 135804250415255) (lf 136354072559706) (lf 135804250415255) (lf 135804250415255)) (node (lf 7986798679) (lf 1022405086275698708) (lf 7986798679) (lf 7986798679))) (node (node (lf 1187981) (lf 1144009971924451374) (lf 6789122479731647971354) (lf 1187981)) (node (lf 1405154423445192728) (lf 981880382318559276) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 52232909938767) (lf 9372080996614564446262) (lf 52232909938767) (lf 52232909938767)) (node (lf 8389599329) (lf 1130525563267301412) (lf 8389599329) (lf 8389599329))) (node (node (lf 14564139161) (lf 1026922978548154426) (lf 828753595062485030) (lf 14564139161)) (node (lf 8412634141899923931268) (lf 11677630510) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 135805324288167) (lf 1135020364117213262) (lf 135805324288167) (lf 135805324288167)) (node (lf 3506479) (lf 124809335324742) (lf 3506479) (lf 3506479))) (node (node (lf 8338730055520019054755) (lf 1008926172224684122) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931085) (lf 9298194936729743179822) (lf 13758931085) (lf 13758931085)) (node (lf 7449927727) (lf 9298194960918998990938) (lf 7449927727) (lf 7449927727)) (node (lf 3162463) (lf 990888684440387596) (lf 3162463) (lf 3162463)))) (node (node (node (lf 1006739467) (lf 126452763508764) (lf 747678906165018644) (lf 1006739467)) (node (lf 97318524477583) (lf 927853678659469340) (lf 97318524477583) (lf 97318524477583)) (node (lf 103972048137830297449857048) (lf 139654620758136) (lf 103972048137830297449857048) (lf 103972048137830297449857048)) (node (lf 8121032793) (lf 1130494776001740822) (lf 8121032793) (lf 8121032793))) (node (node (lf 14161207443) (lf 14630821978) (lf 8191201130125690634266) (lf 14161207443)) (node (lf 94905178124558541550600218) (lf 16912449580) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 140202699612375) (lf 8043744288718243676218) (lf 140202699612375) (lf 140202699612375)) (node (lf 3227913) (lf 1044959919260631078) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 1008918475777507404) (lf 882802288551772208) (lf 18143888236565)) (node (lf 127008023044291) (lf 8486322024702932336686) (lf 127008023044291) (lf 127008023044291)) (node (lf 15638257833) (lf 8486529207877977800782) (lf 15638257833) (lf 15638257833)) (node (lf 3309881) (lf 127558584336488) (lf 3309881) (lf 3309881))) (node (node (lf 88859811120682653817520134) (lf 1144037459715145824) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 14966972559) (lf 139650191573046) (lf 14966972559) (lf 14966972559)) (node (lf 1941737) (lf 1022398488668962828) (lf 1941737) (lf 1941737)) (node (lf 3260777) (lf 8191327223218675843084) (lf 3260777) (lf 3260777)))))))
set_option maxRecDepth 524288 in
private def p29747 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4bb468e8eab19a60364190828917b54bb675c82e90d621b6c3658ec91dc6147c7624ee39a220c8c663499f9c763b8c1378eec930319642ed8415081a26044cf85c9076a1bd27a4c5af0b760a1403d8f490086234c975cf051dda09b472152e9a3da1db27a4c6ad05de3aac358922b1e92258c19288d2a5cf16bc8eec32b0c093d262dd85af249a01ec7a3c04305191d0641087409d57282c506807a9d5318942d7861d0b02181419586969d47036403d4ddd82be01ea68dc29f06712d2e3588d1b0d5e37743568df306261a843188625158a05a45a58ea31b8e13843ed8eab06460c946688bd905d20a7c16a819f06713a8e5a586af1bba1ac468d8ac502d21ab46f986311d460c8c66882e90f091f6e32d84e1084e127c3ed87eb0f16210c17f85990d992d2e7548b4b0d5e37743568df31e92135c2718de5081a360a5a5cb4b0a3e1abc2644ea98d62346c3568df30c6218942dd85af06460c946688bd905d20a7c14481a305a92d2e3578ddd0d62346c56281690d5a37cc2dd85af1696379426b8f7d1d523d1c1928bd9034e4b4a5a5c415169535262718d6c96971abc6ee86b11a362b140b48d491d5228145a5809f23ba3892972c2a3054201ea971c5ed05114b8617f92df09490efe15c82b7077d48ce3569232a5bf1e343c987dca5bb1ab433685ef0da1092e123824b03cd4aee95d86d08f8720943e1520da41a201a96dc15f04764b66072807aa4631aa40b49230a5af1e4c3c647fb90261fea96ac4fb23d54b4e14f8288a5a30a7c0e592cf863e0cda935c6a9064649aa966c3810ac94b2e21384d309391eb641d87aca4e314dc93852c986d61562958c25125614b1e0d3828ca413173404f9208a537027c1a883d4a50b1ac494248078faa201c94d52c58bce16fa961c7390e031c0402d51db8d6216f412a825723b54b06410877a8f9f1f3c3bfc7e30efd4afe213844a8e9f15842c746f98df21d3a95ec6b10da94aee3158308a5730c7494752b790161682367c5e90d9d4a3e35886c10d7e16ac947482d897e1afc31084b287871ac431b82b705720f0c25d46f18de220b295ac2b10f090c36358825106194ace12885be8fa720ec3e947e98702475a37bc6f70fd11b562f486d4a5630c74957c6b10612188c956c5d10d794aae35882b106114aa635882b106154a9e36d8c7c89270c9c5fd448f891e01dc24952a5863a1322188c6b106214a8e358817b250111b633b813305b5119e236862908cd157629b855ca54319bc367529f8a7e150c107529d839a0b9c19a48058fa6201494dc49d0c26168294cc6f9100a168294bc6b50b4220ac41d8804a52b1ac41865293853e0cda948c6b10d7a4a3e3118308a51b1bdc3ed528b905e1f521e1c3c700510efe1e183bf00514a2690687d4a50f49dc41f528585620c42941c5410a8600a2940c4290a0212ea3d4c8130f5147de26191f6a4ff14f432685d50aa149f6060927b84a20a223c2c67702660b5237ac5370b42201c37887590fee20f413c855d07da1b321f4c5370f0a1e2437886f50eb21fdc405827907d2157293cc63708dd0fa61f485a0a4e70ac4939475b8eb649de41287f8a4eb092413a52738b6616bc18e8308a4e30dac2ae47c58ff6204c3e2526f8b421f64409880aa4db16cc2d78308a40b4814366526b854e0bea934c249054e0c0a933c4290cee1404099846ea4cb12741e987d310761e92931c52b036549863e9925f907620aa3aec8130eb9497610685f304214906023820d0be6490292dc2e100b61df4380c8110e0107c601b822d03e1496621484b4823700d408d51d78cea475a92bc62b0c6e119292ac45108b218e2929c03502ae01ea2b1c53f0ac616fa1dec1d503dd07c60ea81f0868701241a183bd070549460ed8258a49f057c1d6924d808e08c403d524b844e0b7a08ac0f702ae0452924c3c10b7d491e02483a100f5491607b8114814f00cc0535243905e1fda39fc8290e7d48f6023923ca48308b402381d5042148fe0238231247b0844008807aa477011c11782128f37209c3cd52398d5a19949194411882201ea91bc6f910561ad291ac6a30f061e2c37c86f710561f6c24f84a10c12164c35a52338bee1b42917c6a9076a05a491786f90f061f4c918c3010c2e128a917c7a507a548b635585d50c9a1af2915c2ed05de01ea914c2e90669489e1d5807aa44b1914352865b084616462c886b510561be43c1881505f6167430c45918b221654911c61905f6488640c88250f0d487e07a81188de70d44323809f0a6a15343f786f30ea71d4c3d3921d84ce167c1ea521b80de124290cc7ab0b421bdc4065217884611cc22452158bf2100a909c17502f200a2908c83b0f05483e0e3812903654836378883ca41704cc0da520987620f4a903c6690d3147668ec84ba84cf17341335205a3de0bfa901c6b1063a1af42d58308a403176426351ff826611a28fec53d0a9d47ee33b8638a3f31abc1e084b8a3ef176436051f5874a1a528f9c6af085213f41e284b2a3e31abc21484fd078a12ea8f7c83d23db20bc3c24267813e099a8f5c6ad0da947a61538300a3cf0ac415b8210a3cb1a9c8f1c4250939478619f839b0c960d8241cc83b1071477e37b8842a3bb021c05551db8972476621784310051475e29f85f3041615b28eac3430715474e33886d6a3a313641d8836b07dd) (ReplayFast.packedGroup 6 0xac03f82270082051c318826904da257477e47118ed21f8c388495d8082084c10782bd004e496c1af838f1eb118c614b87690fc61c4405945b98d26180c2bd858d0ade16ec2d785b9091a148c20684831c86491c0228043008e0a1c4ae86311d063a5c7198e8d04da0fb44634631808618c472489f71ca918c64ae80450c4a18c402382d70b5e16ec0218287141a27dc791896f1e2927de22389f6941b01143128631008e0b5c2d785bb00860a1c785896f1e3527de35786ad132a277427189c892bb011c02180451c7639fc7798efd088e0fb44ca493d927a1b6c4a647659e2239441368efa8b73170c29a86af12ba107c262854506ca19e42dc807b026e12240ae81530d5a18c431289f70db63d547498f111e423b14018803d044e03443b282d7135232c41a7925a93ef3d547498f111e423b1406889f7007a1d961138a0d04d20a5c3b288210ef60b8a506c0310426083c15e802724b60e1c1c78f6093ef18c431282d71352325c1a88cac93533bec74982c31e4116e62dc85af0086012403084030a1212424aec6af0d5a1a84318862f0c4a16ec2d786b1080e28340228043008e012403082d7050e124423784d112ba278436d89f092df0b0c13688c292bb3ba44b789ff13ee26744ae893d064a178c32c83b9049207ec37a496f8db628544a6896f1352177c0fd866104920ee42ad9243100d3ba646f86db119d3b8e07481209d571ab47558edf9dbe134c26a84d71add3b7e76f8d7d09be370276fc4e109c63592755c6af0d5a3aac6ec8eb99ae213946d94eab8d5e1ab44b68e4d9b7213646bc496d89b613746b1477592c616344db8eab0eea25b2721c48d1987107403d496d8c4a187434c896d0b7616bc782833902ba038c03d8043008e0a247218eed04da23624b6c96d1d722836726807a8eeb3aac4db877505d225b42dd85af141a0a2406c922a941b1ab43588a0d1986348c1938b9499870c8c1908be6941b1ab43588c8d141a337a4b6c6ad0c6218943588045008e28744b682db0646252a3bac9630d263aac2bd858d0ade23444db82ef05d2247c03d80e30a8a07dc29a86ad0d4218bc312807b01be1074207841919860e2476f8775023a32047718c789dbf1abc3568c8118c2138c61c4cc38c5e189476f811d0eea13442328ee88eeb0b7435686a10d623cbc2e38cc3190231e432c877499871ac460947759e62091c35686a119860b2c3ba8793108a32042ed86cc99871abc35686a11986337c64c85db0d9a0ed49064f31854e2ff2797cb15169e2c2c5aa865d054e176c36682cb107e1dbe412876e9dbf1abc356862f0c4a3cbc235850f1dbe3c547ba8ec91c56097428c8b469e5f18bc31284d108d23ba240cc82510321862795c8210f951c2e413870a9e531f2c77bc8210e6d3ba635786ad1a92378c6c584df1ba535267748d491b6d3ba627084e51aed3b8e32c85db08d611a426883670d9a4a1c2ac49e3864a278a769c7fb0f113aae30189629d530c8466f47c58cbe11243e285588e0b20a43824e678586496a72cc15d01c201ea506c3251705258e46889b70c4a16bc30e86050d2e3b8c11d80e512c6247448f807a92c7187431286970d62258c1958a0d140f281c4734a0d806e00e479b8ed30a8e3ca2503c3171121258e072861d0c4a1a5c11d8ee30d2a1ab431685af0d6201ec92680490ace0cac174829f122a258c5038a0d129a25bc19088de941b1ac436d86cb141a3bec294895d062e22b2506c049008639642ab8f611c9214a45064e5980863e0472c8523141b09cc4674a079e9a3bb42ab8f3a93c707ec77648d1936e18b431285af0c3a3aa446885810c0a153c34b85510476039401c807b003208ec0f749639e6e3ba42ab8f2a91a326dc2d7896311a208ec2c68604936f189430e88d38b160ea434a48d192c6234415189b691a3258c75488d10b5e1ac4302857b0d26234c77b8c0c936f243c486922a91a716ec2d782e9139e48f477489b70086280c4a0828703f6234a4dbcf2f2456494c01c8e671e5210d44db49cf81c60cda4c0c0e300f5258e4b188d11d52187431286970b1a162c34c8981139e281450392e4939f1abc35682a3141a3aac36d89f309063cc428e8f3309c227444e7807a93032344754861d0c4a1a5c2c6858b1302278c0db833a930328145038f4892c72344754861d0c4a1a5c2c6858b1dee1ac44b1895f13023d2603d80e306753bde639831914953aa677185811d513b8e312861d0d2a057c34b4ea998e60bbc312861d0d3212343568c750db631925a5c60306752346312861d11a21a5c5a586030c4a187434c8e4d82ba0ce25a5ce4d11a23aa45a589e38c3a189434b858b0b1a1a6430189e31d73038c19c49e38d5e1ab475589e30db627cc241852f0a463b242068bd09c9b06dc30e862511a21a5c4f2c6030671278e4f289e300f52f4627084e31acd27ce4f989f500f528364f289e325c926064b1895f25c923467548b4b25ce08fc2c5857b0d260bbc75c86af0d4216ec2d786b106560ba450686db17a248fc7a4828513c6257c50089f3127e2344191824903f626025e8c5bb0b5e1ac402f841d01b23b8c1448f051c86084c5e8826d1dd9283635685bb0b5e2834755841d01b2379c144851904262f6c7268f4104e63bda75cc2ef25ce162c11f8ea916961ab42dd85af0d620cb419582e91d72)) (q (ReplayFast.packedGroup 6 0x77a1a3c541068d046601a81188187010c061456d8a7e15b2785c035243d04d60228134815300cc05440ad806602b208bc035022d154629e85508ad714fc2b545698a7e15a22b3c53f0acd159629f856483df00dc0f741f7806e07da0f9c03703e507d601b81f486bf00e41af435d80720d721b1c03906c50d8601c836086cb00e41b243098d620c22185c6b106150c3e358830e8aa714f42a946c18d561b0235ec6ab0d791aee35586ba9d8b1a8c7624de38d46378a3c1c0370f0516e62e785b89e0b011c94f4efd80724782373c6e700153bee04885be868b0e1c2a083450c713bde7d59047030a42e2779c639020a025a776c5b704ae095431c8ed7885610b401440978b6e16d404b928287ef0fdc28f841e8ab7176c2ad47b58d4a17841f886cd23be1ed2764c61f0c4e1a52143c043008e0a1a4cfc53f0416267a762c6a70d523432755c64b0b021a5274bc2b108d9378e35386a51bc53a4e33485eb0a7e15ec9664e519ca23a3602484669d0713dc8ff4e49a39e45542a391c48a9f192c8fa854e8d3f392434f4e7f8cd211a431086989cab04ac2448e549ca319a42338e5108d13956334846708d20e74728c3450709392626e84d71aed1a7e6bd84e31bad1a7634e861b0d3d38ee7f890a7031644b2719c39f074a0d1a715c17f03163ef2503c15302a21a6246ad0b503164002175c66b0b1a0bac34b478380c600640f9475b808a011c16d405d80da01ac02e806700d224743ad88050af62354503878293ef1a8c71547838eb624744fb806700d601a4402857b00da48f402e829f0bda235491c82850486239c49188e124d61e0c41d882b1c6527de036806b00ba019c034875b053e20142bd88d505d2389246ac29f0bda0944142923d23ce19ac174928505aa065c19c480b8a6e177c33089f68eb716bc48e875b0d4600e42dc800d0022281c45188bd121a239c49185350b86092419285e304b238cc419882b102620ec40587830b420bec1d782a51c7649ac470866b11a938ee02e801100d64a7c962820e9c6700e42dc8a11121938ae91b87829c4b0c7c1994e1983960ce24fbc1fb0ab51be637c878288ab188422a86988eb70174035801100da004c03489f7041a283401c85b91146238402e806b00220834019803700722244491865d117a243448985e3048a0c9c29a81fb22d645047ea854704ba156c3ad82749423190c2e186b58d461ad2506c53f133d27de33582e90562235416a929f041e15ec2f3869d0aca1174248840d07051d56409875493c70ee48f249c1830a3a6a4ded0dd20d206147e249b78bbe19840fd83e89353436c7e1818520cd267e2bd8667118926164c181f9051e09d24c1c57b12f7179c3024975884e138424f496f92de46823d9c8130f6525be2a3919a92cf42ac7fa818b2261258e4ae8fc9030a43824aec17f03163eda4adce691c2a062c75b494f8d52092419082fa926f1d743c44929a442186246bc2191dfd235617482d291a30ba419c48cb806e00e489f91650a8e4582462c5e70acd1b3e28586ce91471994403c5e90da120162f6829f0c091fe6174866b0d2d16e629e85b88d431fe441287b08b770ba415882d28b73192c2c0854e8b5f16e44b1857b0ade234435786ad0d4216ec2d786b10c06201420a8407119614d44f58a1b12d6284445989f91346091c32c85db0b8e135c1dc8807105e1ebc3fb883d07e2156c36680af04e607e414388d6900b15ec29a86af0d5a1a8435888050b8a228c4f58a1b12d6284445983b5048e176c2d0880b10261f64462840d134626f427191e2918b0ed44fc84d723c626f2451c5c50ade14d435786ad0d421ac432188c51145232e35688ca8fe3204c3f848059316260c4a78985113a25ec2ed82470b86190c18b86db12fa10344b984e3077248dc40248cb92461b6c48248a392aa228c4ba89c1137226c418b82470bb60ed494b48c58c86170c0198037007214d435083510a92386476b87ef104a20c435a82611121230e2ed85588dff208437f805a902f1fbc41288308f97054403d477588ae11740d94765829214641ca871d83863ca423e4625904e1c7230ec82f102e18622dcc8d10eea258c2bd89b70c4a187430185b90d321d944ae82e90b5e011c2dd8043050e1ac43e5896711aa251419092ea8f9718bc0228625009211ac2d780470b76010c14386ad0d62232c49488df118a3ba446183230f9524a62d780470b76010c143862f008a1894024846b11961ab4358899f03f62534494893d064a1f2e2068f410f963cea465c0470d5a1ac44ee895b126e278c465495d8c4a18749158698837b06f4463cef70e411c5641487148f9716bc02185bb050e0114222836b1d0638cc73f826d118d1dee30c86b524be20523b2c9b711a2258c3ba85b90a8a1abc33c80c501c6107420c8365098a3db47aa8ec50a321d941a88c1e8ecb05243b287cb10421cdc0e14765872a11fa318c737038916e6301857b0b1a151435786790d2616e402f80c501be038c20e80d9081e10644ae8365098a25bc7be8f111e4239447628e25044e00ec0a3851700fe18c40e182690eca1cdc1098821057a1dec170496f88b625bc22b8f6092df01047aa8e931e223c847288e2500620e3c09e822700fe496c31882bd135209a4109495d818a017c35786ad0a1e0e247558e2b1e463c547b28ec91caa) (ReplayFast.packedGroup 6 0x31fc3208c4aa65b3b5c234532b8ca61642994c63708d14c9e0828028a64b092413b495d87362572991c1d103cd4c868fe835b12b947ee35882b123f54c7e0ac811aa63b0944942531b884610e298cc0db01594c5e38a871ea62b03540565201a4021af2989c5e30d994c46904881f0f5a1e92987c31d25514c3612892330c560c42985c31b22cb19148b2530986164a5431585b30da14b9e2e292e6a60f1c2438c5305876a0f52981c7d30e594c063248694a5ff3bb418452fd84160b6a97dc2b10c714be60f083490aa54bde2f886730702159292dc6110d99208618e925b10421af297ac67124654bce17486490d314bc63298818a5df0acc10752ed89361322975c425093d4b9e1a8854c87eb0ee42f283f4a5c33bb4187526d8da647ac315926ca59b19cc31c52cb8b361272964c6650da54b1604280288af3192c2bc47db82d21f6a961c47508954aee23a843684c7172c18d8262a56f17248cd52ad8ce6159a950c5370cc220624bac5e512e94a7e12b9294a52f4b0c0dd528180f201d424c527d8a6e19848f152698b3a478a932c2a705f9497e91a82fca4bb08c410948218b4616ac410525b8c36188c93686d0a3cf108c8f352598e2a1bea922c24705fd490e2118436a4830224053523f82b601ea7c0c3c11f010d0631c834106b948de33685ef8bde1b5a918c7f10a91488600f82baa43f4a3424f520d83b207ba79bc0d9051115e633385790d2a1a5c23882ed08920d9c2b2856b0b463cdc0ea8550a40b0cfc1c151ff8b8a11cc323842323ef0d4421b83cd0f521eea8fac63f084e11d48f05155898645528f4c2330419479e23a8448a3cb175432686ba8b0f1bc43e0454f8b0e153a1adc5d706b647f28f1d28d101145862ea9160a3c30d447b051df8c923db41d686989efb0ec47be51d985120a2c1278210a3ab109c23a91e523a711243e187d6a3a3055c08b51cf84a20c228e6c05b0ed20a5a8e2c5711cab171472a51998d0619fc8cc4fc39f86465a7b0cf611185468641e928b1185466e93086b4a2cb172c35a46ef845608742ad46258246189437751618c9a47f28aac5d90d7544fe2d486baa1c3199436b429d853a0a6c03d480f876a203a86ec5f723d5436e2ec84c10d7542e63379232a0d30c749165067878a12fc2594fc98bb21af27e1c68123993ede2ec86c09f57109c1da849c9f0312f42594f7d8d46092418c92969eeb08d40fb4f6d8c921a5a7b2c3b909393d8621b8f598f721f5a7aac05b0ed20a62771c4eb1d0710a42594e5586a21522721c249060525d6122880c92bb0cfc1c346e78dce1bba461c3b523c91bd62f286f487d317941f4484d8d524b8241dc6a724c916463518590905f018472a47c58a6e1f12416c41b1c8520a61da92308fb71aa43ed48278d5e47621dec0370779153e29e854e904b197c96448238d5e20b2410c6ad25751bce2e686f2903f17748e843f787b20fda2adc5370ab5207633b8e8288ab18a422a481b831a257240ac03d1dc5204e29b88c28d9f1ab436748118d4a25d2125c02f0495203e35392ca8fff0c8493442ff8d520bfa2a4c5350a910436016810c8ab314dc2ac41e9805e07a20f5c02f03d5079e01781e686ab00c41aa435380620d4a1abc03106ad029601580a4814300ac05040a38056028a091c03d0245048601e8120824b00f4092411f807a047a088c02d022102ce01d80b2816b00ec05a40b7807602da0ffc03f03fd07f601f81fc822700b40894201807e0802087c02d021d1fd635491e886df01041b7437180820dc21b6c04106d91d4641787508e2720ec38947eb90761fd23dfc83b0f7d1bae40886ea8f2f20443cb474b90221d2a384c8110e111e7e40887fe8ecf20443b3470f90221c3a3c9c8110f3d1d2641087488e432084390471790421c5a069c79301a51f1e3f587c68f7b1fac3de47ab8fd61eaa398c7eb0e61203640992b68fdf209441147b9904a1ee23ccc8250fdd1e463c8879890071e4440147d18f221f423f1c79110991e8e3c887a2855f1f8c15748018fc620023c7c7e30f1d1da63f187688e9b1f8c3a647438fc61d0a374c8290dd11e5641487948dcf209c37347df904e1f7a30cc81f0c31202640e86188ed7206c30c4713902a18622d0c80f0b411c0e40685a08dfb20242d042af8ed60aba069c71301a5016e381805a8df71bf402d46ef8df6016a005c6ef00151bae375800a8ddb1bb400546e98dd2002a7a6c3250bc61a940b4824924091e363c68793108a1b323eac83d105e1f5425242fb8d520bea181c6a906050bf635482fc86031aa418046cd8d4a1b32250c6a70941129635384a4893b1a9c24e449f8d4e127a251c6a70945152e29a854a8a9b14d42a64e338a8238ca451c6ad1145201e3568806918b14fc46245af8d5616ba36ac6ad0da93d2635592ac9e831ab49504f3b845a490279bc04724b93cce06e80a69e6317e493e4f2f8d5647da794c6af25013c8e3579258822b00d408a4f21806a491278dc087014d0836023820c841f011c1074211808e084210ac04704290e1e0248386871701241c5438580920e121c1c04907050e2602483889e2b01248ea46d38d5a1b4a368c6ad0da11b5e35686d69e231ab48e94213808e084a25bc6af096d12d635784b489771abc25d44b38d5e12ca25cc6af09711afe35586be815700cc05541df8a86))) (q (q (ReplayFast.packedGroup 6 0x91c19182fa86b7160c1ad54a5a87a1592a51c4e3094152862bb83dd23f9527e96f8300a93b4a24366549b8b02192c3fc54998cea15b22f7c50b0bdd525e1d684989bbb08ec6ee5495846a07ba3b6c61d0eda0b22a49c35d28aa0d82a48c0df0159523e1d484948ad719cc2b541e9843e151c0e881e8a91b192c2a84efb81ae030c13e8efaa91715841c2548981ba3c6aa43c5b30b7a100aa42c0df07c24d22a41c6930675514e0ac9453022d52063b38738a8ff19a42375227847a489aa3ec095012616faa3dc26d143d51e606c841ea8ef17241da83cc9303053c4c052e9854e0b3497482faa8eb0ec41e654738c924552a38c6210c521a6222ac4670cd21154232546f8a8214fc319862708ca0a2e1ce838485070a2c2d98282a8db13ec2858d64a8d7143467754698af61a72a30c2b128c1519e15891cea8cb0a7c971546381b63c6aa30c2e905a9517e2f38564a8bb18a43108694a8b712e40cd84b2a8b30dac2b887c49d07140474154578e021f3423e410380f201d4248410182060402a2ac5d70aa1514e00b800f02b251461d4807aa89f0e7c03d53f781be4fdaa26c52b02ba1262a25c12328934d4c1b853d9886a0cf49a793d906ad511e25584c8a88b0074053544382be1a4c17854418ac20842a1fc0db014d50f619f839b06b90f7e1ef841e8147020405141bd827606f4090543b847e01eaa1cc2e1286f1dfc392543580fe02d606380b4a86716042e78604a86317d48f5542f875214bc24b542d801e005c03d542b801a005403d47e18e0a1f82a14c06f00e61262a13c3a901c6107aa12c61d0fee1572a11c23f0b1d043e0a0810ea843022404585be8f9f0ea40a9845b092111fe23f87cf05c5507e13980b2877b08b41de436f867a155c1b7541d81aa029a200c03301b601ea1fcc3f9080216faa0dc505096550662228120a82f03ac08641ff8e9a07faa0ac0210185504e0ac8116a43701cc90d5411843207440f5540f847e08dc2a8540d8ba60f9213ec08f04fa030a913c0e5244d502e13f820f003e030aa04c031072a1c027c9c0830165206e40d8f9303063e7aa03c4451d3150160469282a807011402382d69ccf3d2c70a8f171dd63a1c115802b019a051c73353f59cbe051475f4ee1827203a408f48d7a7ea235c7704e71829205047385401819a4ffe04080a0a7fb14f42a1933ea7f7056424c53f9874a0d829fbc3e101514fd6112821f1d994fce9f9818d030639729f9ce6502fe3a823f0c7150fc14fb69f68e13031639929f6c18d27d94fc601f803b1c714fbe04280c2a7db063c6ff53c1873e4f029f5c15f073e1262737cebb02fe3a9272dce6f088a396a9f4c80d0f120c029f3c4351ce939a673484351e714f960aa811aa7c703dc08c53e18e1602ca9efc53d0a864cf29eec5471d754f6e09d8120a7b31e5c39153d7808200f474553d58c4e18cc29f854108d611a41fd8384a7a74f4c33f86811e394f4e79286831eed4f461d6858ea79f0c049e6c59f09454f2e29e8543279308e40f953c79d7610d475f53c59cbe146473853c38a7a15041b053c18a7e150422b838690b7216c42f807a90ab215442b807aa76f00d49db53bf8c4e18d416a53bd82ae046a9ddced10a8e3c62753cec31c46062c0c08e731e423a9a9dcc0df083d234e313861f11a53d8e0bc817525053ae63618edf1d713a567b18f71088a3a529dbc0f7010e4a0a9dac61f0d754ece3ee92d705f94ec61dc84a08e9f0e843a753af8b4616ac144474f84661d3a9d6c33f06c14eae1188210a753190c5b353a7856e095418451e98ada47a42b253a58aa608e48fe4f2182b23c829d1c6010bfa16fa9d0c045008606d29cfc17b104f0f0c413539d878212f425b482782f6209c18843c38c6e0f0a413c5bd04aa095c413539ba45601ec2c6869ca7330f0425953978cde201a9cac66b05a94ade95b8faa904b14dc4125393863a476e3248f48896318dc25384b123b60c421e1c4bb07920f0a9c8c42908c94e3e1c0867308c918c637f8630a71b0ec41f7538ba54605ec2de8310a713021c94a538782f60c2a9c2c31d25554e0e2bd87f8a5f71ac497d538187823ca29bfc4eb1e454df62758f80a6f7174436053798bd24b529bbc5e91e814dd633f8436a6e720343b552f38cd64bca9b8c7ab0fe54dbe11c81f6a6db0e9c1b2536b86d646da9b4c7b307dd0b2e08e82caa6cf091c50f536583aa08329b1c62b061d4d861b38346a6bf0564248535d8b1a017403d46898d1a1a2431c412780460074093932c81ff09cc0fe40fd81fe03f431c535b8be60a129acc77f0e354d5e0aa8116a6ab054411882cf05e117fe2ff85fb0b7d043e075817f021d432621f8445026a43229a9c7a30e4d4d4621a8c42852b016c3b48294a4f3047c00481fc8acf057424b43e38cee04cc93c846c87b719d42f9820b0acd0b661ed83e30b7d0b4616c862b05a14d3e0a280e9088a048a9a6c3fd01854d2e3fd876a8e2f1c5c3864101820218e23f0c10d00060282387c70f0fc1118e1fd846307054d2604380a8a68f0b0c0e881fea62f043498b8120a68b07bc2a8534381e205bc09087210e510b5e31a862705ad4d061e2850509754cfe11a81f2a67b08dc0f9533b885211a299cc4e11e994cde1538590a66b086c10053339eba3bd42ab8f769003016c4008574a663109c2118d9aa65f) (ReplayFast.packedGroup 6 0x3fbc36694a926324c5426881b0ab235474402949118ce15bc7f785db0d963ffc3e2850506d630c2ac7c56f05ba1a1aac5d5770ba214f4355958aab1b55dc8f28c64ab1719dc214863905664e94a1e9266ab13210441f87550f72099c97c8436ab0f05d4014558582f64c3aac1d58318c91bf62e283b50a6a1a9432085e304921bf494c867f0fda39527acc4391eb212729bac35126ea3952ac0c6a52b01560e9169576ab0314dc2ed9372aaff47cc20384ceaafb17843665577aaee31aaabdc5770c0955e62f283b12531488e79e9222a9ff0ee4a7f55778db20ad6a9c8c6c84a74bf414f91d705660ad4129935aaaeb1ad42c994aeaae703040d95571899246e2ab7c5cf23f955b62b8855aa9d714dca75556b8bb61572ab4d467274e083aab3c9751065559623493eb08dd558e1248300a3ab0dac8ea556181720a0aa05c22f28150e9e1d3952d00f5557633b84290266140423454e78566539a2a8c64d0aa12af61e2955c95072a0c1a88abcaabf174435d555d8a0a12daaadc5011e4545e679691791fcd556621485010cee04cc3c2926727d611a2aabc3810ce617c48f454a58bce5292aaac4e123e952962bb94a523f9554e060828286cb0e8c1b255518a6a24a27dbc4c11f6d553e0bd8828aa9b138c4f155378d5247b4a9b554b8cea2312aa3c5e32a8d4a269448f64aa9306cc0d7808d0185551e2f08baaaa8b3164636954389c630c2959c5ed256555061d08466aa7f1884237553d88d2119c215838484a7094ca5c44ff8cde13fc369484d82d22132a9dc61f0d7954e63388806aa6f544430e546d89a236cc4f1850d28d954d61a89304aa6711d4a9354e3a8fa538a7d7c1911f5d54c6a5c91e8aa5f1f64a955521874a0d9290cd21928e91bf61da84250a6a17141a895210df954b601c80370aa554ae26a89e2a33310948cc5529876253caa6ac42329a9549e1b58448aa4b108c96155239fde44ac0c590a4aa431ee421b551f8a6e17741dc880c826304c42168104aa3b15dc1ed52f18a6e4bc2a10c62705624a140bb875b02e64a0a8bcd4210155451e8bc825d228d546ea1e91fcaa33027c7f855178b6a18e2a7ec2a70c8a53f2a2bc39928ad4e760bd939caa2b17c42b255138c8a1a8c21194d6aa23167430a82faa9fb108ca7e533b890619a499d550f8a8e0d52a86c6210971542e0c28fceaa130d44a3a4e699cd23cfaa83c39528ad54163338564aa07137c4f15501876220327bec5c90bca3df2a7fc5e5101953f63318590a9f705a4a67459fa4221f4c21281690b3d15b602380490ad91d2e0fe874b0e454cde32b9336887b00b4018843ca9af14dca6b54f98dd61c8aa7bd371260953d621b87bd101153ce29b85dd101953c60b494e529df4b7c17f54ed885218e29c8c4eb272153ae2ee9298a73b13c49ce54e989ee04cc0d74359804e0d649d254e7856a00a22cfc4a30b3e0bfa95dc4232575021e043817ca9cb05a4a6053cf8fa648449e754e3820205f2981d4c126060652a70d17d297a3fa23c7c78f0e49537e8c693bd213d5376a4f94c0a9b71e1c251859b10315366212816929a65302a6bc65f10311bb63a186eca9ab11d421c54d38d521f5c3ee881925ae167418154d1874a0d72a67c4250772128aa65c3b529953c462fb8f10a587195496152498ba64922a66c09f0b9a0992a65d26f298143ce84390f3030a3f6aa64d09f1fd2062c89254c78b9a2032a62c191224912961dc84a4a987422c87a81851fbd530621283b5094502a6a1080a8a97f02bc0d954bd81ba02b2a5dd11b211605fc87a50f7a12a43dc0c28fe2a97301241bf8028a96f0ac43c28e97296b08c410754b3a4de128aa58c0df1e354d6e105935aa5fb19d497e4207840e00a2a57c425094552b60228043036536266f08d8909be37429a2c637060a12e22afc3bd0abe15421d3d3a500f20e9c9a254258d4e109430e482782f613c4413444f8cc614dc1b5942510120b1c3e3844ea74b154c9d281eea957194432d8d909053094418845a1876a168440692d70fb220a2a54c087015534c612482a703f61dc616482750eba1dc2598caa31a62027c59854a7896a12dc21883c90051105e21783c70965104620b8410a9431744403948b8c361af29f4c6a927d126164c28a0ca887475c1ed83a107054df6214937c90471b042d48822a7131a942f18249064a20343c487d90606185c2514089815602249c45441987e0ed460c4cc38836330aa17c1cb066d1bd635286f4a84b14dca12447f829611fa9aec58b26b9432622090c8a5c31ac497052ff8d624bfa8eac65523a93bb63588eec868b01241a2483b876a20ea9ecc5d72941490e3229242837b03c40de532187224f62093c069024d47862eb93209ec310947b051998c8e47827e1d1991f85509e15394a68227050c0894981808a2602a0bc143282d0dbe1cb836ea83304fca0c532384324c8aa05c0d7281517be33685eea83b0e84a45541b82ba50ba3e7c5230f9d500611f9442a7df08cca2053e18a5e509a9d6c3c52835419e0c09400904b17744124463873a118a377c6590ddd13b627690668ab719642ad481582722052409c659102516ee33585ba8fff1aa43ff476181960a5c9f08760a6cb0214a0e422d845a4d9213ec0d704f948161cd93ac81ab03549f74f3b873648122d7c5a70b5d07560ea8f3aa94f)) (q (ReplayFast.packedGroup 6 0x20643e9859b295e05a456042078a06081a1bfc5dd089d081e1268433040e0c8c6f68dc108460c8c1908bd5054e195c354864109fe37aca6b883106fd13fe354837f1062206429a8de70b9e15dc402437fa66e2b02103c24d040e332c19183211bda42e45e9420789fe09346ea86790cae0a9c191832113fa27fc5ea8501040e37ac29b837f23c22b04abf8f6302ea05e418c8d7d0bba1cc46a285c907624fa41238b488e6317b421486af0782492474182430e623b4c3fa4ce3a6aa0a12103c29f040d241e1f5824d1a2a32243518d130a06342421286d5120e4e5c26882c51a024b0c3e0928b2a06230c677840719c5344e6b88d148b3f17e41c0948725a50dfe21484bb23723c8a103c5ed0a0210a429f854b06fe167c26784b31e4616f41e48175040e0a122cfc5ed0d5e0f049248f290126093cac3454b8ce61404214846f08ca1594095949687d7167c1f585038a0e1b521f5c503049a0fac2a58ec51995152e33c848f0d52195c153854b157e37b46df83c30f0e522ca138b468a971b6468943eb849a0fac219cdd519950fae281859f0cae0a9c9e68ded23c20fac6f485370bb6152c17e87890f0e4b5c3fd876f108a1b3426888c517a655fc6bd8de50866350a6f2c5ed0bb627e44fd84290d5e0f0474184bb02ea05e47b187312491231632b946a8e63174c1278805005215bc1ee93610ab1152ea458abe87d7167c28193cd23c237b455f82a70cae1904a4582fd0f120fac6a184cf1e8647cc6bd85e1086719c45a343eb9bda101c6bd85e1168e37b41e08e830d5e14fc2f392490486174c17e92d7108a1e2c39887890eba1fc43c3867313f227ec21486a90d9a134420384bb1af651f40ba94c717a609640ed88c50ade15dc6f285350b8e15242a58819101a10cc1f5819504ba4c92a63c24f297200a41ee8346a9170c545a353cd854e1b64560831923c24f3417e546b83f6202c34082c8a79b4b5c41b9337a6162d228f0c1631e52556c8dcc3c1099d344e5608dc11a230c64a7e45038b3e19e499b8d13279a345c27f848f1a02108c23a91b9099e201c36a861b09a2140c67785dd06d651643e291b51a2215bc8f053cd8db2345299bcd1525ba35c2995c2830466476295fc5cf2af53cf61d5841e9d8b09346ea43c38c820f0a6eac6d91999167e762859f1e7a34546ea8d089e7b13247a1824d0c824afc6658dd7157e195c21281691032534c3c38f3ca57f093432086d9257e2b046668dd90632109499b52bf8c8219e496e932b0892109499b8319272e123c95f8aaaa65709343208cbf14c233242128319265537564838d718db2345a483c4250c824b7468992f10fae4e5c36a8d012a0651aa224d2dd0cae19046ea93970daa14dc6d984d1084611d440487c70a1a11241b58d708b3f093433c89070b3e0a9c68a86d91a2e4e5c2478d01257f11d4ab8459f9996298464483190b3e20ac9858b06a38b05a479ed3cd0605241e68482a7197d1ba69f1811905720c2a338c6a9048e10e22fac3c109823a0a21cc3b1298d0f0e21184751e7a20621ddc5e10d9a20f4945954c86b719048e24355858a206215ac17b0a020f0c9c542b38bea14348f5424daaee09349c2831d0b56522c1269577261e05cc158875b02c64e1412a82570b7a0d5415a8651056610943208905189e00a423a84e110221f5c3dc87c3086e11241a48367240618841a34355aaee19e433b824d270a49cc98782b1063a473c12b82550eb604cc0b98785296e0b9c48282539dae52e423594970ac9093660582b3149205a412984252aee0af4320835b18da19446278475102213843ec87d7251a1fec3dc87c3087210dc95f844902120e3c08e8367067a3b8438f87950fde240c48386510d4e126c1aa853510320a9415586e907760934338867518ce2bdc2ed86cf8b8e1c0a338c65105aa0b6c16e81f90d0e55b42b7945f18cd0d56632835523ca0f2c263435b856629240b48253084a19c436992dd09a2143424f87d70f86319c3298c4f2a6630c2129c2b3149205a421286a72aee19043678c6d0ca224141ad8c650a6a56341898af7048e04ccac987d90fae1f743fd881925ae0a9417f846d064a07e45b2956d04a6319aac9c169299e53946189591880e307aac6c65102d219dc33c8f490c42188c099878508da55940fc84d10a12127c61887d9251a17843fd88432ada1b34633832504162d921adc2b30d4e292421281692aee1934482849b0c82479426393d906b6319cac687d725e20a943c2846d05ce1064926558da99e562e2038c308d9f19dc367558590324a342cd84a2ab0751f40be55158cea5452aacced708d50aceac182b518b20accabb958518150aceabb85d105661aec3118a492b1a190433c8af7183e0d44ac487bb2ab2562aac6d5770ba21aec31083c10966134425c86230c3e186c17986ab1d06313c2118475275a05e40d28c3105b61784a2c8c670bce4bf4104825924910ace524957709821514320867915ee307c1a895890f760accac5d2bb189d562604f83510b8e1ea41eb5583ab060ad462c9577063a302cabb83132b1a130435b958918c90aceaae92670a0204ccaac839f27d60acca26849905a20ce40d781b300ea01bc3a7829f02f2030c97b820eab1355dc2e886510c8219e4524958b091e313c23a842315ee307c123809f2b1256445b283250bc6) (ReplayFast.packedGroup 6 0x2d0459285952a122c6a628c6410cae3142680c5d106460af46809265284e49ac0b4824915be13dc0e5829f100a14c4a008e189a03479432086570f0e1054628c323054e1aa45148819084a2bd462d8d01183928a629a859d18b653c461044b78c820c8c32b82a70d5212dc62884232a6e20f451494270f0e20642cb86cd09c213945484a2994521ce45134c5195521ce454744b78ba2195c89f8c510c9a455425b83230fb62bd46848c1ca27f0c8c932942702d22bd2628c6410646195c15386a90f0e4b5c42291b9096f30b439c8c4c85970b2c79144b5896a12dc310913e85970a9c1918313097e31449bf816305fa1e1c3b787890fe24f8c9be94a909d6174435d862109da479432b81cb083a47648f0856f100a552434082caa3c3190451f8e55149547661918e3a98a312fc2e886bb0c4213b48f286410646195c15386a909e23e0425a816305fa1e1c96b8845237229145798c1b1a0231428dcc423103214d42cb91b9186547562f091b989ca1b32791c2f3063d0eee1238f230775379e2f18de68a771b640e0942f051e105429d4ded9d8a057c298453b94a2309c57f85cd013e091c6f6853aa35f16a42d886049e8701c403782f09e471be4a664ec5a91e14c26f6c3150df209926f3c5e1175d379629b934b101515f62be86730bce0de42b24dd5853e50ba6bec53506a253d229dc3bb14a10aa629d82a90e2535c60bd92a30b7a4a524ffc06f13fd344e0a681349a130eec123809f0b9a1e243d4875504ce07842a9834907ad34061dd95890f1133bea6994db23890fae29f83ea87870f0c35d4ca38bce19cc2bb856493ef19049ba459b82560bc22afc9f705f509362f392be838309340e08bf486ab1904a6a41c18382166c4108c6b0382166c95e86a30382166c41086570c8219e42688cef0992142c247855f194620c441587c30fa651b423a92c32ae23da41aa4cef8a0e166a651caf726162922483c23b24a5166e63681c1118a0c7432b8641251e48b42e88f492522188c121825106162d94193859b29520d945248af718ca307c1a8809f1fd9166e2f18327063a3d24311830b02c6130462c89070b3620f436684e32b15241e2f183270d4a185448386cd080e5512483caf718ca171c42094ff2b15166e94584250946166ca1248c598da1fae36c8c6a8ad30eaca114561808a010c0d5454b893211aa1f5c42925990f0e31084b287770c54a1341c1849a2fd460581c107d6190415386a918ce316421292a114921f5cac941c18382140c63641c1849a2fd41e1865103820fac6058641077648b418982a70d52319c62c8af70a6e109449494268777302c15383c30ca20fac32083bb18ce31646328c1f15ee10942e383b5048e56021ddcc0b07861944361840707750f0e1268bf50ca2070460582a70646152c1e18561245a0c4c33c848f0d5219046278af7084611d412392228ac30fac33c848f189e319c632856108ea15c49b691bc878719e42a5848f18160c8c153865107d6070435483c10982436c9bd8621062612e4259816309a20bf43c392d7078621146de85db0d99152e605824d03820fac2b4922d062617d419182a718ce2bdca1387890f0e1fec3b788c50a951bf60fd87870ede0b222b4c1c10bea0fac1268c6718ca307c2b8835b0fda1fac405854b89fe2d921f5d2dd07d631b2227c56f10090fae1268bf503820fac227864d23ca4f64263444f889e0fac96e854b18b2313c63295552b21157e21284231b65152e33c848f18160c8c328850f1d7246ec23a8db30e7235921f5c44f0bce14fc0e085d10d56152c1e285bf0486101c37e864d0aee0fac2af951b0ad11bf633c848f18160c8c15386510d5219041b286fd0f121e1c3f883c31a6e36ec1a88e550cfe46ba37ecc0b06460a9c0e0926b06060c4c0b18f490c424d022b0c679091e313c60f8c6508ea0d448d7454b889e179c0e085d11816093433c854b0ac20a8c37e864d0aee0fac2af89068dfb19e41268561053e551c15386510c821bf2483c569073a107a37ecc4f1862108c483454b8cf2113c2478c0b06460a9c32885e70a7e070435486ab0782130486d924926f618841218313096649ac268878725ae0f0c422957d1ac9113e605844f0a96328c97b8577080e2d9462c8c1f0dfa3192651c54b0ca24b7460583bb8646551461883bb18b1152e22785e70ce615b40e085d1049a19e42a585f50a020e041bc8561054627fc48292e493ff04ac0e39548920f1aa45b28af718ca307c12485c70a6a0ec49b945618bce18142be857f0ac2107a227c1c10cf2081c22786511816316461887398646167e27183ba840f17442f388050afa113c2a585f5040d158603780e305e20ce227fc5d1053e17b4302844926560eac060841e840f1744103444f8a1203042cf444980e202e48ec43eb8ba21934a524207853e20142b09561083d07061f58907040e0704224824d197e1b5496e939709a2332465a850d19460ee48ea41bf8dd606fa224c3eb120e0a9c32b81c1040e1aa432086790daa112496e939709a21094247844f08ea143427f4731906220ac40c87d3259513fe21286a909923da440c87d713c6127c0b48a92889f36f493e946c8383093421982070c82195c1918ded089e37620dfc739037e01540e0444f889e13fc8b28b4889ff0c64560444f884a0a9c35488311056)))) (q (q (q (ReplayFast.packedGroup 6 0x195c3208b41054e05b418c8fb71ed105b61538657059619042268b41084a1b7c0e086b3099a1aa454585c903961f7435a8831105620643e982a90a723b040b694c0968334045a08db71a824de46804db79bbe34025a0cd010c82195c15386a9084a2d046db81690daa13448ec92ea9b6f34046db85e9238a377e22685e925aa201c263861b2abd36de2268a3e96831094680844d0c820a9c35483130bd236dc0b492dd272e1b54a5084d125d61f5c9788b411a9936de68085e9062611346ef8db7238b4e5c5a0d2d51681377e5448db78ba21b0435e84c70c3613ee27d86d29a030b2c631844d05960a9c6808425089a0b2c32b82a70d520c4c6ef861d1b6e46e618a8b009f6f1094354816929ca49a4a6e4f69884a113432082cb0cae0a9c3548b1f1516091c0b491c49bbf2c7c18a8a8a9b6f2b4c9168ac69aef00740614d418cf2195c22681c108f24e5c2478641054e1aa46a08db7098a108c7b488190f624b7436a8ddf0a1a207c6bb4f819aa219042e295090f4e1e6472a835b0ade35f46fc4de58b9e15dc6be4dcb88e211d429884f709e236e25a0c1c108f2126c22684c5084a190432b8679054e1aa42478b411b9535f63398d7c8c3b190430e4d7d8bce4bdc302856505460de420f4b419ed2478c40747c18752107a30ec5351afa0d442e28b408c331b4c8f5861b0b461af229dc24926cd113622686df082a0702226c6410cae0a9c354844d0a7618640e08479272e140c30e476d878217643b6461da5ba3174626853708461b5430e84d10a1a1f04a938c2e8edb13041e1461989f61b4c30d862922aa3e04630453b889a19041658657054e1aa46408c6309823edc2fa90db23ca0c4c62b862118ea108c8fc853502c6186496b87f5048e2c02226c6410cae19e415386a9084a486429d81c108f21db40b49397091e113436a94a109a20c4c8f0476d884a0a9c35492dd0daa293428692a12372290229dd219084a195c15384fb246e43743b6853b06421b4c5b6861b22a91db63208657054e1aa45268a350a6e07ec6f283210d021db290cc2cb054e294c0b48b01080e091c18a8c3b06024b7ca7d5215864253f23eec317146516763eb87dd10324b5c2ce8300889b4e5c15386a9093610942648f6910321f5ca9585e90daa372c286844d152d478624f91d98fae1f7440c92d70b3a1fd28e2c7f50f0e56143c54dcb854e1aa421292dd23d6372c28692a11ada46e63eb952a89df13bc7c051a182a6552289fc1db042922362fb92d4889b134c0b492ea837f010401e844c82db05a40b6816b111a22240df45d58baa54b22a8c5d11602091c9168313100a15445b781e1129e1be41334207840e13fa791c4eb085247cc294938e9b4f030490a4d9987624862699c56f0e7134261908b6e9a03294c6148b0102d2091ca6e494f854e253a677cc751afa30a227ac4f526ed338e074931695bf092417d435f8ce62b7a19fc33f06bd2af62678abc98a3178421c46ed805e1bb4a084b33807e00f41664b2f8b925402514c5350b8a1b1a3b5c5b107c91b1e35485e30492203229dc1690d5219042128cee89db468436644b787aa138c94443bb808a04ac66142cb896e1b6436e82cb03823682165c4ed07760c5425b86d90dba0b2c29d8b3287770eec276c4b70db21b74165853b15490eee1dd8323054e1b1c0b482fd081a13b2363c4b70db21b74165853b1b3113b625b86d90646195c96b884509da36641ea8d5e89db12dc36e82cb0a750eee36c84b70dba0b2c29d865716660eec2068d5e896f1b7441182cb096e4dec25f8f2f245a290c61f94411832310c0b485c50a6a4e246ea8b5e896f0b2c1918657054e12dc9bd84bf1e9218ec797922d0d5213b429a8c510d8e109440c876b10121f5c3f887bd238a27dc51f46c7a6f612fc57a44ed9496316ca6c8c20896f0b2c9bd84bf09da195c18a840d096d13b636e84ed0d8e070459746c789da2bc41658f2f09da1b1c91683230cae0a9c354864114523144932926b049228840b48dd516c531463c38819084a2bd2514c5351452292a276c6dd10461b1c165922d1e5e509c3c5928d18a2310c5218c19187e14d42764c51a84e1e1c3dc87890fe231445258a47147e10944fb4c51a84e31443c346c785961b74363882383823102363c4f10c7f12fc4114421853e3862088d25902210eeea1392d7108a1e2419185e123aa364c9be8d330ce20eec29a8537051e369c1268daa85973c8c36e82cb0626108431d863f2abe1ae462091551886290c5788d091831168625f8c4089db05a412386a9076a17342d0442185961b7421084ed188116862d086c7094113b6165865706260c8c578942725ae21142068c2b07aa30fa210cce30842184c36e82cb18820b2c18984ed0d522bc46158247284e17843c48439082a3062671c6dd059631041898657059612fc8f282a70d522bc46219551284d2d063b5867f24612b7e1c0846e85970b2c36e81c08e73174440242cb85963c8a1eac5e109c61b32165c40d0596195c1ea84b794821ce452343d586260b2c25b85d1064619e468086b709862d041ea9265284e49ac0b181690486092456f84f7039617b414f8e1919c606ba1eac6570f121e2c3d48755251a0f5439c94e5182d0f5657a8c2f183a091c04f85cd04ce0ec497c83d496830c8c62887870f4e4994a13926b02d2) (ReplayFast.packedGroup 6 0x519c85c92b505624e2c4f785ef063a27aa2f7c6d905d227a21c0c0111d2e4ad4118820f0bde019c09983811432516450d86df240627f2a2cc06702661b6436e920313f128661c092b505d2004474b8231041e17bc0338133142e286436d8c6924071034a364381a56a0ba40088e970462083c2f78067026619dc9019459070251b4491948b923251d636e81c1136551b627b81cb2a91480e1589202a8d74af43ec54598c4201a4036846b24b61262a28c58b0b1a01eaa27c4bf1b954e662149398a88301940308490a4274dfc6d347f7882e484ca53467d8af6541233dc7f7251634021bfc67b0cfa0dfa33dc5dd06d61f1433d837e8c7f0c7431f543b808a0124237542f885219a425d4ff986a23fe2a12c509035d5086024944ea7d346747f88191214d0d7e21483c506bd491618a9244926f177c49b53cd8b960c6c35a53b1864653f29d6c18b1fc94e3e2cc86cca7131e243058ade894b109c2524fef9fde144c7f9537f873a0e1a938c2470abd164e32f927089771abca8b84ba8b23196436645398cc214e21ebc6130c0e183430a8590879f0f5c2c983cea6fb14fc29e858ea6ef0c5ca135375862e172c123878b106a05a435a860b06014dce29a86a9048e1b3a9b8c1c7067149e62e59278a6db14d42e283b10e054d9e1dc8702926f0c844a781fb126e09d29b0c62306154d2e11f82f0856f0adc12a8310a683188c7a4533b899e38ea99bc1fb1fa949c62ee9270a64b0a7c798531b8772528a129c2b1026619dca5b8f6904a51e3635794ec8c1f185c30783250f1a390a98bc1af011a06ca726cedf1c994be62ee9458a5e332ec0b68d048ae70d3c2b98548a3d3179c8f443a187420e1295ec53525794b9e0eb8258a5b71ad4ab38b16a5a71814072841ea3cf13dc310861b090a04ac23445f18caa479a1afc5f107020d7c0d184029aa3171404f8d5099f733ec1658caca59b0f049098f28a59733cc1658ca6903b11c440e92c299570b2c65552c388f2070295fc8c323321f6433f87f1075d4af62e38974a56717842f18b88a5432f1c1ed8cbaa52311cc98d5289a6165624419527da2fa40ec1369168a4f30c5c35a526997020c8c5c94ff9813e3fe26ccc3511b31278e8cd89e2886f108c21b496f92de452292dc6210c3613dc237443788e610da92cc6a50bc20ec440687891082496c17d5249899e4eb237ec35129ee1bf291bc6a5054e24a49355231875e205c35a47dd8bda1f72911c3c1097548661bd846ea3ff174c51c51e389c2527440851d58c9647528f0c8390ef547661d891fea3ab17a4332854e879b230c3ec87a9076a0d442e283cca38b0e7c1c3454f8b9e1604a198eab0a9e4b6c34b4fb7875650ea7c0c3c51b4d20ee2e6809f10753da609482e705a93d060ae94509e4710b40be4ec18a163d0272ac01f004605f20edc22f03b609ec1064df98e421d2493c4df380fe02ca6f2c639020212b40be4ddfa36e48148d94dcb8ba236de32486ba8223051407581109aa30ebc1a894f68ea7027c2e687529a9702aca548257061d35062bb9160877f174c4148635077e28e2680c42709be3d92677c16909aa4ec25edc4df256d2d061da880c94731ac49594847872e543a3efc18b29890d662eb83588fbb1abc924412780c2049a3bdc65b23a90fae35783ea8dfb191c97346e38cb255aa27fc4eb267511362db9420875f191c72a42078ba618120b6c4ff040e1b7c0e086410596195c0b683af0fbe172422683190d6a20c44159211129e2dbc3f785cf100a15bc14f86411c320b74343847518ad11361538ab30fba53f435a8321106228e4a89829f049a2b321d7c16d040e0b2c22686df03821acc3208657054e1aa417986e30b920ebc18c86b5106220ac3dc9211129e4b445e48bdb08ea0d4492143af95660ebc56346e38d522a2c6a58d3d063214d42e184230ef505b610382cb0c8205b418c86e30dfa172435a882b2422253c5b746fd8dc6081c0b683190596113432082a717460c84124855f0b962c7a371c2070dbe070435982f325a105b610382cb089a1b7c0e08641151617240b68ac70fba1ad4419882b2422253c51c829f049a10345668a990a6e177430ec671146515461a888050ade51d49b88e5482db081c165844d1516172436f81c102da1904153855114720c8412487dd0abd15461a885c90c82375418986b510661fc43d4835b159a3c8ca3a8a98840f081c27fc50302d913a6aa480d703650ebe211861c840f05b422682cb0cf20a9c17984e9038211e41038d51099e13fc2a88df316aa091c2e683af091e0c7c8d243af9bca47cc741955b1bf2362c1d781630a6e17749f44551854e195c165816d09d2081c2268d51099e1aa430e84231ba647cc6c58f810b523a0a27fcad3062a2d52103c2cb089a1bf48dc8207057a30a42a8856f0aee31ec37187890ff6202c27f46e3857a253c27fc4ff16dd081e1658c750fbe0af433c844d02da1bf437182cb2372195c15386a90c3a5624211878918ae253c1038b6e8fbf11341658c288dc70b2c58044e98596320428882cb0dc6211c3ef816d097e1bf48f285110936113432082cb0cae0a9c35484f1039612d46e593e329522354274842319dd235646a913a8dfb0b2c5294539854e1bf44a7416d96821b7c0e0937902d90aa6336923282db05b41658c6282db2d0436f81c126f2)) (q (ReplayFast.packedGroup 6 0x3bae36b86cb06c539f629f854304d209cc73e4ee78a7e150c059941f04d239f610a8eee940f03240688e3c929b16b42d293dd129a4954302494d929a169440289dd84661d6a4a6c29f0c4e187c46e86971e0627a419c48dd85d24eaa227c53d0a7e01b4a63858e86c714fc2a18f35129a27741b1844f042201ac50a8c1486c727744a68a0711ba0d8c2d685b70c6a07e416382bf051a305474281a3062127764a68eeb140d113e4a68f351dce113c77f494d9cfa2dbc29f8f35129a281c46e85b70c6a27740fd8311142649ca73ec53f0a863cd410a8a0711ba0d8c2db86351dca0b0473e80451a120c4449192729dd7187c1b18f350c4e3b9c34b8c7f02da312a773c5ad0b6e3b9a743c2c71d0937ae313861f0d2e1a640ac94509a631694071935c91bb2374503cf3517fd23761b18d311e962374503829f17c9281e78b86811bd5237679a8f4b1e8e34c41b186270c3e535446f88dd1e2e3bac34b82c30b164b945038e86a9ab0a7c7a54f478a7e150c1178210942b285402385ad0b6e3d1c50a54c581061d8250ac63514293d2ea628f35089e3d2a07bc0350a86150404680f700513d2e2d685b7050a3c0c7a554c78b4a0172227c5a5089d53166988b6ea94b0a9c9385253a8a24c02773cee71e0714fc2a18233042139de73e8e990aae3a2a720c5ad1e0534c61348d3103f63902698c53f0a863cd46984e418a7e31ea6f5cf171e961a0c95583ad1e7d34c610a8eea93bb0c8460781fb172d1dc66f58a3286c739042d685a506c618122efc6610bbe0c84698436384760d8c0af8f3505e21dc430f85a50d7a01741d4892725c91dc672094a686c7187c3138e410d2a0b7479a85ad0b6e18d429e85a50a7e1504a538605100a0a3c15080e50612494c3b8841508360d8c4ee94a51eb639dc7bb54a58a7a14fc2d952539c8216942d686050c6a529c2db83090662187c7a494a524a54bfe28c8f50a4a74bfc79649dd9e6a4eac929804913b952e675e8eaf0aae3b2a9d5c53f0a864eaa9e3c53f0a820e1c27e83849db33d3c2a38ed89cc33b6c21a8e60942b49cc414494d929a28540fd88de9cef39dc21a8c4aa70b4f1c72f52b5a56a3b2a939c17302ee4a0a918c6472461496e92d8f0c9a13342460a4e418c0649cc2c58e410d2614fc79a8543047e084420683a1270a52e44eecf350a7e01144a68a1511be4f540fd89dd1dea39f42228ef0a97349cc2c58e41083a248c91553858b5a14fc79a8543047e0844781c5b705093906720853f1e6a150c11f82110b5a16dc773c29f0509390693986930b4a187c1778c6d0c063b9c5b794b91e7e3c0c28c826d1d6e4e1472054b98c060bbc34985a50c3e09cc13594b71c7a4e1619680e300861af49ae4ee78a7e49cc3498f350a8608fc10885b70c6a169430f9385065a1af418494a51dcd52de75885191e194e1677a85191d5d49ce29f853d047e3cd42c7807705e137ae6f58d23063629f26f5c317062a2b4a3b8cc69169237ac68b8bd5199a194c15382470bbe07ec19087709e6b187c79a8f49296e49cc79a861f1e9252dc3138635270a0ce416989e924a952de2d685a50c0a529c9c254a3875a4aaa4e0c9c11cbb062c0c08e5ca80b08fc3ad52ab847a4df279ad4051e6a49ce11f82e90eb53cd6640940524e616dca538f352556528aa53c5ad0b4a4772a52cc8129472c0418b8c14a463170c918549d9c0e3ac412e8eac9d3b3a7474f825d1c0927064e08e5ea92f0eb49be548f80e601c49be5405a70a5014a0186270c6a0b54169814f0b5a14f42d2853f0c0a0eac071823326ba163aa36cf0f1dba097471154599e023b4412e8e109d9f088c1138ecea7bb14fc2a193dca80b14fc31386350a860b4c19c93dd85420a7c107538b8c4e187c34c445d8a7e150422e83869d9b3b342a38eeea70b189c31a82a1053e3c1416953018b5a169430252738a7a14fc93985b2a5ff146475a52738ade49ca95ad3dd1d594a162d2953aa4e7187c3fc525b9cc610d4783525584663c121d0c53f0a820e824f4c5ad0b6e27a49df51fb9dba151c7a94e9781f650124f4c19d05111e3e3c78c688eb70eac9be45b398fe31d42b88c7a8653120c98042098b5616cc30241318cee0ac474b92b50eb60e047b482090261094e1948124841308c46614131889a27a41c0867705621d6c95a93bd041220a415b8311026216cc1294209a56a4e5c22689e91d2e08c40b982092ad20c744f54ea3875212624f5c9eb18fe1e3c719c6df190127ae4f589f98dba1faa4f5d2a718d11e3e0e08da2889b095c0bb928484130e042268e97041219dc158875b1dae47ec09994b924b600a44fc878f25fa27a412984990b6238ca12ace9704120ac409992fd13d20e0433b875b261e0c749c2927302ee05cc97f825524b6094a3c7c3810cee0ac43ad92b51d2e04cc0af89eb02ee05cc4fc43298f1e0ca250dc3a91d4527ae95a815702be0e0474b82310cee0ac43ad8133062227ac098825713f12866887911b04ba3f3a50bc1c118d127e633b8209297255624f5c829056e083a12ac17302ee0e0474b92b504620c1c12a94b92ad117be348925487034ad417485ef070242e449188858db224622f7c5ef0702519c85c803500664ad4158938b13d20c74195832d1436221450b8f310dba268c4fc84e3082a13dc26688d493d30ba495a45ef8702) (ReplayFast.packedGroup 6 0x33c2231c0970a0e03b204bc463012d139e7a8844f87524fea1a2c6dd03822a7a16bc0f525050b4e36e86d9157d025e7a984c71ea603b40008e6d05ae104c04b93fb05a6132216bc0ed1ea600047368413012e10649fd858d28a509fe20384c6812f00d429f85410826101c1f0850f070a09fc9ea804501ea069404b42d38c4e4ef47b6427f8c4e18cc28781a908d5079e0f38e1703d70f84a4841e7800239b40c08748837b029c00e9356822716949da40ed9ea603b47ab80011cda4f9428b8eba81db3d5c0898f5103ce000473686270c6618d430f80ed093612eca428e1701ee06f472240f7808603da0f3c43f088206ec7a741bd9eae14fc2a081bd28de35941c583ed1e9d06f67ab83e7016a1c3c27341bb8a7e15049bf4123966e027c69b40ed82263d447ab80011cda189c319853d0a863c2c0dd8e8903fa11a470b803d1e6a04fc07689cb155636ec59b87cd013a1c0410b81e50245044e0008e6d0c4e18cc31a861f1e4212ec08993e51d75044e0008e6d0376385c0ac83a9092210fc7908ea5022603340de80ee83770f8426341138302131c1f08e16820f03c479a812081ff04ec077cf0b1d1103b623d92c308f9000600080ed1cde044c3f040ed9e7203b478380ff1e32050c3138635020e0af416982d5249603bc0ce87771d4a391438580cb04de3e4a083c1131c2e00cc07680ff020e16b431985b70c6a14fc2a185410376011c0778215051202140ce9326837703b478380ff1e323ce47778e4104d60afc5ab411380020614752818b0e2e3aea077c6270b5a16dc31a853f0a8606640cb828905aa0852076c00101da385c0c581911e963aea076c0ff1e32189c2d6853f0a8603b416b8eef045e084479c93bf033e3c0a076c001291239ba050c22f04fe3c12000c0011d4a03ac07f8f190286043438a873501423aec0768f0701a206ea076c0ff00023a940758f190286043438d877f01da4aaa050c0011d4a03ac07f8f190286043438d877f01da028416b8eef1e8e0af416f40a181de3b540008ea501d603fc78c8143021a1c643848f070226385c12e80a0822752441f08f5281df000475280eb01fe3c640a1810d0e361dfc07693cb1eb61a0417140a18102033c050409984ba2882000c0011d7603bc70b811301fe3c640a186270c6a079c722819705aa3ce473e809883cf00040cc8eba8227031c0cc8e4481df0004a318eba8003000406880cd0e3e3c1a000c0ff1e32050c00081ba81db08ac11391c4800303fc78c8dfb0a66000476a853d0a8607d2000c73725821cd439f8715028600b41118113021a0b8c16f8001001203bc07686570c821bfc0f381eb0e26171c3f6857281ff03fc38283451e0e3ccc75d8df301a21d1c3b185a50c3e215c11f875b0756113c17786bd063a1aeca15942d02fa12ac97f4857868a4c02227c5ad0b6e14fc11f875b0756113c174922b11ba0a1c44088631dde07ec42b474781be036470b8e450e8e01fc0504f338ec61c5e31385ad1e72066c7814345868a1c5c6f9c76303161f8670b94851ea50d163b183450e3f522470b43459be603fc1a28ed506623aec0a087e104c21c7a6f9c0cd0e2d1d8e6f98ebb01fe1c1475287631c2e061479983311e0d3cce067874727fd37ce75287631c2e03fc382814120ce49543a38df31e4d1d8e75287631e65471678386031eb51d8e1988f07238a1d8c92ac0eb01fe1c540c3810ca38b056c06f803301fe1cfc0a281391ea23a241d4924d13023bbc11b8ed5065a3c9c12d93229e673a9407580ff0e2a3aec7378141021937ce1958f068ec70cb479347478a7a150c12e92548a43148497f471f86563c9a1a2c23b0a7a150c0f9412383e63b5207fc71f01fe3ccc9d540ff81fe3a2407481230e3e0ea41ce8f5128323d3a091ceef01fe3a2438f86270c6a18b429f861f02463d449ea83451e9e1d1c9a741239dde03fc744871f02be048c21f8f351eae148c248412381d204e40918747858e3ce2100c23f0d261d6a0fec38d0c4e18d4316853f0c3e3d441c893d503f903fe79c80ff040239f4722846306c61b2c0d48f5688c7189c2d686d084033bbc1008f07043616b43b186270da20d8c3658f570352391406582968403189c2d682010da20d8a100ceef0e8e16dc31a853f0a821b2c7ab832b0612471430184631eb63d3c2ab82010646303a07fceef0c4e16b46f98f3901fe3c0a97fcf571e72189c2d68eea81ff3ce415e87470a7a150c8e280ff03a2495699e8ed481ff03fc0d48e44a38b086410d8ed527fa3c1a6f9c2bd0e3e37ca79ac43f0a7e150422184471ea247147a74f33859e0af46f9cee11d111c5e1988eba8133391404c8df30e2e043216bd2551e660b740fc86270c6a187c30182d70d2e3cd41698f5b0a7e251c66a85571e9e0e7497242d785ba189c30f815d029e1a6c16b8bfaa5573ccc1715255857e3ce27a5c32f1e4d3cce799867925560eb43418f509e6b14fc0328049280625149558f4f0aae3d6a799c6811eb53b9e0428f328e933a9479092fe816b01fc29f8541016a0f9c1f6828b1e9d07f61a28f4e813316b42db8099051a3d1c14440999c8a3ce473e807f018e3b9c3868749001214fc2a182151dde026474480f101d20b1c7528e6d03fa087408a8f188133039c04c80451e6a3a9404b80eb006a39b279acf390c4e16b40d28f039eae))) (q (q (ReplayFast.packedGroup 6 0x7f436b83628017016400080cd0192043c0838dfd0c0602847168e0d0e6a386c19e85570016380c0768e0501e2012c096837126a64f6a096c7351c3610fc22384451c52387c29180eb87524d7a025c107019a002c7018059019237f408780a11c1a180c71687351c36155c0258001067a010c062853f1bfe03ac2228e1f0752377470893bf05862fe2076c0010e6a386c19e80f7034e37fc714844701d7512440a400b819a041c08786031c5a03246fe80a11c1a1cd470d85570096010c74b800a8097000429e853f006e28042a38e088017002c01a82d7020e033408780c91bfa028470686031c5a1cd470d855700024ff470485470c4e16b42db86350a7a14fc70a8311181e06a405e86d701da2f5a005c0cd020e381408780c91bfa028470686031c5a1cd470d85570086000431385ad0b6e18d429e853f27fa38242a3800b14024a0c70a8311181e06a409686d70882333a005c107019a043c0648dfd0142383470481d10002180c7168dff01d605fc39a8e1b0aae0cf40258059006201f400586eb0f461cac0d4836f06e205bc26f8e28820f150c087853d267e032400086270c3e180c3938e571c6e151c2028e4702ae0d5c7258705008e3d1c15e8743020e1a6c71f84090d0a36041b581331b891d0e7258e47036e000471893211c5e4edc0d5470581921c9c1ab8e4b080a391c000810f0c06395c2a1853d267e38dc2a386270a7e187c71c85570e0a1a546f747058c0619fc72b44099c96395c313853d0a7e187c34d8e3f06db1a146f7435781921c9c2028e470002043c3018e570a8614f499f8e370a8e00cc062853f07520d5c71885151c72155c5018ddd277e38fc1618cce86af0ea40ab800101921c9c2028e47067a043c3018e570a8614f499f8e370a8e00cc02c80c50c4e14fc022815300f608bc71c85571afe0d5c3e786d30f42394c1b184e506e10d5e3a1941082af03243938405021e150c29e933f1c6e00cc2d685b50806055c3e780330e4e150c087853d267e032471b840502ae01141f38e470002180c72b854700b20314725840b06ae38e4117807b029a4d44717435780020cf42a3836f0f3a1e543a4835682af0f9c0648e470002043c3018e570a8e189c319853d1c62055c1d484091c9611ac2228dbb03722ab20abc0c91c62000419e810f0c06395c2a38059018a14f429f87051c964f54222836d1b8627443ce85570f2a38e41ab8f47045e10d49df807b02ae38ba382c0c91c6200042a3810f00ae031429e853f0a2a38e41b785570f42280c3a68ddd268e38fa28ac0471e8e37749df445d80aa016438244058002043c30180c90e4e395c2a1853d267e38dc2a380c5009206ec1ce828b07f6394c22e851708091176064810f0e4e00043018e570a8614f499f8e370a8e0e7414583fb1ca6117472585151c9600043a38749886a3c2c71747478a7a10346ce4405806606dc31386330a7a38c42348ddd277e38fc7a38e390586331c0d6840526911cd61fe828a8e5300041a48ed90aae3b32145c53f0a820a2a382c70502411c9e773810e8e3f1d2c08f47058e461e4c1b6410f8e0a4d9450340a3819a043c983818101451c662d685b70a7e150c118820f249a039479b47179c124f7c708470f95362a841b58a8c85af011416b4709838a5204149470581a203347074701808200fc77840ff81fe3d7a2b9c1471e3915a610b8f0511ad14ce6cf85711b39148631386350a7e150c16a821089cf3ddca038f6688fb3b947438f168887010c972444186460d8a100c5ad0b4a0804198860485ef01fc3b041fd87ce137475c41719c360fb47144107859e4eaa07fcf6b088a3a42077c0ef030e061470940ef9bfe062473240ed864a0d8a05ac96d1d71025e74a8017802e11042218e8a802f3d742238e8e800300041d193c280033d4c00b80010a423aea000c0011cda03b47528f2101ee391404b80170a3e52147ab8e17016a1c347958f0b01dd03b600b851f000239b47858f5701da025c74481070e4e1f44077cf571d123cd47a880170a2214f429f81fd08fa19e4341867f1e3215a47ad40ed8a52005a04bc00101fe39b2041c6270c660114024846a8103010c962401781da0004736853f0a82025c24d80171ea612ac75280811d76055407785050342067c1c58e451d123d3c04180f102de1ca4390941903ce3d42077c0ed0a02025a040c0011cda03bc17b8f51029203b404b8f5309563a9400b849b02e24f1c7a78445268601f404093f71c2d05c6469817085ef03b404b80011cda056428081e78752124200bcf5302e2000473686270c3e005ca0991d10d31005e076809709563a940b880011cda00d400b801d27ee385c0c081891d763c9c071832d1bd505c60b88ebb03ce0bdc634446384de1d8217bc0011cda146427341e782e23aec04b80ed05ee3d3c280848f1ea24b0c7a980011cda3c2c74484451536079c6c742f7812e03b41ce93c682e3118c04b8533093603b429f85410a0a06840cd819f0a020e2c7228ea51e723a247a7808301e215cc79382f702e21ca4390941928363d422b9c0ed1e72068472283630b5a16dc1978f0705121b7413781c1176d14ce2318363012e03b42d685b70c6a169429f85410a0a06840cd85010716391475283111e723d3c0418533064a0bdc793832f0c0a3c1c3ad82170ec114ce6078d0306d6) (ReplayFast.packedGroup 6 0x4cc234953d0c6e4bf20f4c0a500f6134478881e903fa07fc2038201134e136420a89fc8403101c26d84e5082a266a0ffc98b09b613944be840d12e507f62688f1112f2276c203899309ba10544e641e9814a01ec00984d103d207f40ff83c52a3a484a0ffc1e70072134478881ff13b6275c2dc86d913a507fe2688f111246079c01c84e5134616e436c89a083fb134478881fd03fe27bc4e384e5133107fe0ff84e109be269a0ffc2d313b507f62688f1103fa0b5c4ed41fd89a23c4416d89ef09a607f20f4c0a500f6134478881e903fe08d410082d705b7136c270840d13bd0b5e4e384d7081a2732100c23509a23c44052807b03d207fc10089c705a7138c4c9423589a2029403d81e900260e1c7c088fb0403134478880a500f607a40ff84e511e107fe0098387006600e426889db1426282c1a881ff13de3e044d3836b1fee22dc04f888a83ff137c26989a703fb10344fe41e980260f6c10594430182180c14141e78c9a17520b8c48325e505be02380450c6e18a416d4157808e010c2de85b1051902960238043008a134414182d1066206ca003c0cf04ba07a43a287410f221c1c4238007014905561cd833e825b05cc15c8828820f03641ce83fd282a0e1207bc08105a61b6c56740eda3e613f4099955d0182498a040ca17153d01665678037859629a2006c4cf24461322004c00b001a39e4004803700af0f8498c40379d220036004800d00b200dc07685270a5a14bc04b80810c06105498a80568103000430f86330c4e1a64235853d27a636446e28351082a34ea01bc00929220f849b28057001252441f080c5014e007400a8059001a00cc29e8543267e180c9df8f47010203bc9ab81bb006e055478f4081875205749724059801252441f09365001a0cc402bcf0f0196393a01ac6270b5a1b5c1b18001069239a436593e71ee1003600480c51e36002401a800d035501561fd828a806b00240629444801b00cc2a185410101002601a80cf025a003407781bb00123c2474080cf1e1a1114000833d018e38f40058eb10c4e16b431986350c3e015407b8e9f01e2068422e81071e25015606780c71c7a002c75880010692398c92d8a9b030a066474f40098016055c00482bd1e8e0cc473c8eaf058e3ada004c157006a031c005800901420cc471a400982ae180c00680ef0376002c02a805900ae00040b783311d7e3abca5c8ebd067a11141b8944b0f4200240ff416f82ae002c1988e7882af180c00680ef037600d4063800b0c4e14fc30f93bf0d363d1c0ab81e702de3a3c74c8e851cee05c20f3c6270c3e1a6c759853f1d7e3b2ca5c81718d0a33520b7d3bf1e8e189c301861f0d3603bc0dd853f27a6335465c9333088a025c0d08e4682af4efc7a3860301de06ec0b793fd0c4e187c34d853d0a7e05547478e991cee07f41b641558c4e187c34d815702a905be9df8f4708f9055e00083490a7a0b0c7788eff1d9a11143428dc481df189c31980ef08d5055678e82c31de900de000861f0c4e1a6c29e853f17de39840aa9333006e3dda0aac001086a4b0c72d8cb8806f151c667400d825a00d406780c7018a0ea40aa815d006e38f4021873502ae05bc929820100d600342908e41018505be31386330ace06842374157806e00d406780c71c7a1cd40aa815d075204b4313863307fe11bc248403782aa05741d48035018e0314301816f00921cd47188e5706624efc71f8f471c720b0c97280010a7a00dc0ab893e82df0cc40b78603277e3d1c73b817103ce395c72385571c7105c67a3853d006e05c4394890c82e33bfc79282c311c105be30183a90a7e05bc19881711226079a0fec0010692151c76693bb058639ea0f3c15d0752110a0b8d3bf000214f429f8e311cae38e471f82c3128a333c4a185471cb208d471b416f800214f429f80a10a2a395c01b8a0102af151c71b4155875200d406780c70016031400083490a7a14fc71a8eb100861cd430180a11d5e52e40aa8ddd006e4ad450041559d9639e4313853f0c3e3acc9df869705861a0466a412d801604b429785291d8504b63138633025a11ac23484f3051504b601a800b037610540aa812d1cf214b474841559d7e14b47b5412d8a22033c063800b00aa0164000853d0a7e04b471a8eb11d7a180c050833d088a52e41b88d391b861e6c1a887c908f504b631385ad0a4e14b436b8363021f3dec3658f4481db14bc0874035806a386c07693c1021f06ec077c39d27a903b671486270b5a3bac70a40359c06189c3198367006a37fc07480ed09a211bc077844709a2000419e83670016381c31385ad0c6618d430f845d02e237f40cc81078dae12ec0fe836281df002c703852d1c4503b60058e071c5203b40d08dfc81db38a401a8e0301da002c70380cb1c1e37fc02a819b065e38140778ce281db38a40058e070a4e10fc2228e1f009705740f340359c06002c7038155006a10fc22384451c52387c29281e6806b002c7038001067a380c02a8059018a012c6fe80cb1c1e180c71680351c52066c70280f102421c8c3c983710aae38347a38331277d00d63018e2d1bfa00d41b380010c4e16b42da86330a7a14fc26883ed08de100c6b389951ad2151c2b887171ad60b746f5404b8016381c000833d06ce380c31385ad0c6618d430f80f71c0a03c422e81a11c5211bc25d8e230a5a)) (q (ReplayFast.packedGroup 6 0x478a27ec64513c5074601f81d086bf13f41af460f8bc6183a33ec641257519be2e286fc8a730c8429c45878272161a317c5051f01154632385508c4b196437a41d183a21bb22fcc6a70e6117de3518b2e8bab1a94628423d801e0eb411e8e588b0f03a408645678636294a2a5c64900c2012402280650c3618842a5455980920114214947e8a934c2c2c392168a4b05fca0b45218ba60aec506853f0b5e260c20981db06864e8a28ac57f12f51436007922a89f7003c7db44f38a8e4d4224fc5cd02d2091ca65447d8cee04cc235447b8ab21a841f7445d801e18a434a9471047e48fa221c2d125de0b52170c21d05860496170943702491106137826d22dd102681b903304d640fa012c5d310090086010802502f9101606c934c86a70e541a943e3801e0f8a1ffc00f01ca0f8e9138ddd0d2d0f862e7858129190f6e00780450f950d5e1608ee082e319148cd94ae80db318ca7f8c3a80d74b7460740699f12062c804403384e64442009c245062a533437c894e802340e48c3827322b5003e03580690066248ca9c817105e2246447080130022083445e800f06ae4b749cb8913026a07ec036890d0b9e54b2036c06b00da15142b8858f218e232c160917286af186c019880712450b5e0c5817f1f65079e124893682e3228c019892280cf07ec2c9405d8cca13ea019c05d0066247201cc32504922132019c89103ce243447a8171006600e420388ec807323c435280670fb2553401c40678b8e14d412294ff007323b41ab88fe806701a4033806b00da216c0b881e705ae0c94486809f006600e447a83511fd90b5e0b881e707b623fc47a88e705ae0c7425f91db29150f6e2f181e70d4a24341da809f0b9a091429a870311ea1eaca9a439ba10e3f6c0c59116870f12bc0be437187b24b4a02ec05d11e90aee2f3867c80bb221401c85b9121a0aec44286b300ba174c47642db8c8a138c4f142bb80d601a4033806d11224a2442d4171917a004e00986b311ea0b6c01c82bb0b7201742e984cf02e20b5c435435b853e234215dc06900ce01ac036841510b605c601c82db0b7223d40098891121a4a244764013923a004c9c982da8027239c009891c814b04cc168401385760b6c034806d0ba236dc47092f3002614a42484013853e0b6c39c856f06de004c034806700d601b405292f305d205c42388339036e04cc16881f906b6156c489435b8ffa1bdc28d890485770aec48e91db05b50aee16d831305760e1c1ad8370870f0c4c00994270f121fc43c382a70cba23d435285350c8e2064212891d11ea23fc1ab8d33075e23b215dc0130646197415e88f505b6003c00888b30736192439c836f057615bc45885db070e1fb41d7889d080e0d5c44f859f11550e6e45981e7115d0e1e47a86470a6a0a9c00983230cba0b6c352883924221c4c366942724ca108c21284d102c6229ca1788aa87030c8c18b94a486ff173494d4371807216e4502436f8af61ce216dc013110a0b6a1b6c65d246d0d5e2ec803300720db216dc2db06ad0db61e084c107c90d5e48c88ed00261054a3a42db923a246416d88e106ae05b495888e686b7079c486435785b626ec497801305964ac44aa433fa682473a16dc8f505b6246447f81e7121a01ac034806700da029446187d90fe219041a885c506b615242b783db12250b6e16d84bf123251d400942db83ce0b5e0348067006600e4035806d112224347fc885a85a7138495b42a9807a189213dc5cf0aa508d68388fcd030a4392009c0132472248a100d3b3093d07fe839950b21cd07f6160904e8027004c49141e99f3e41b40c0905a802707a4034801300da4bd40fe89bb12aa24bc35482a7111a12644d990b921ba141c4d592dd09a214344d8847713720e1c4c7842706d60dfc8da41fd83fa07fc4468c6883ff07f444681c083fb4bd4034806d0a221264100823503fe09ec0b6892d03fa0aa44a141fd89b2108c23c81fc84f7108c23c92f512a6136496e896503fb4be436f81fc83ff07fc85c895883ff4bd40b681fe846b143486e4201a5ea251c0348067001e004c035806d21ba48cc96e866f247a283c1c3813513a611cc28689a106d645d486c82c7236907fe85c893483fb07f40b6895f03ce25aa0fec93f03ce25220f4c923261a248c97a82510bee01a4033806b00da4b748f5923d258d03b62e59270814b03b405288f500f503b6052807b00261344788942b285a07a409980ed03fa07fc24c8235070a499c10089a713fa13544f742018402277c26e899883ff13440998381039606bc0be83810026499c1c281ff1d0612fc96841ff8b7a064e14f935a81db029403d81e907021344a15942d0182482c0c980ed02f9064e0f484d10182482c0ff80a500f60e04a15942d04f60b4c6d3836703263a0c0be419389a23c44060920b026606cc49181b702c61fa42fc8381098e133c357955d08521744324829f0e720ba435e8289050627a43448313048607e415282db03260b5c04f88ec85af226416b88b08327064c39692110602239a16dc87f10ce0b5e3718ed306010b4e1e2817c83ff101c0ff427b893255740be41ff89a2029403d81ff03d108d61ed820b0d260b42100c4d709c6266a0ffc1fd0cee04cc00985ed0ba6105424c899f070a11bc1f186210c5e18dc31987850d26081c02e827b0d760f649d141fd8cee) (ReplayFast.packedGroup 6 0x197436683d50bc61b6c288819284ff2ebc7498bc684ab1b6c01284d71086082c6d54193898a174c3ab85af06de101c5d740258a22126c2648255245a476c012816309ae210c36e820b0326158c19f930f1a3209fc1e68ce484ff058c13f4563884a135c36e865d0f4612dc18687b6867f09548ed86dd19160cfc3f4427f8ba21af4311861b23b64c3c6078969082608147b4854d139e01ea0c9c25523b6009436e819284ab0954288849b04fd095601284d710861b7410585110ac6126c26384c904aa1adc2e986a50b220dc49ec8a4f02d22e4c68c8cf116264acc122853507721b3a12ac6ab04aa16466078169149909562e9836f1822064e0b48a4e804b144424d84c904aa126c26b8193063a00922b1c51109364a92012c6db004a1ae442186dd1822082c60783718cce15ec4c1832b1ed90dbe2f982bb0af62834209899f1306101c1b881db0ac50096421820b181e1b7428884c51a3e0094421820b181e1b743af86db1a3e144436d87c484ab064c36e875f0a22126c2c886db06de095439e8d1f098a1f165ca85af0826179c2e982bb0af628342f18985080e0dc412185628e7b09540c986dd0f89095636e859106de1cf43f486dd23b62dac38b91db04aa314a3f4c4d70dba476c5fd87a39086197436685e316d50dbe0c986dd0b221b6c212851109360dbc25b865d0f46519c19f84c519b600962bd80248f471b6c3d187c5a3b630423d1cd1f133e32321b7c19309ae1b742c886db25d61f5c3e1851109360dbc15e87a30f6e347c2628cf31d2614823dbc4d7245a476c6788d19079a101c67247a3867e1cf628892ec86df1b6c288836f067e13221b7c73d0cb6485c1b391d7191a0dbc645473d84d21cf468f8d051d2633ca39ec73d23b62e4a39ed1db1a0633c43f48c8a8b23064c2c885110936476c264459189ae210c1058c0f0b22178c38b86cd0cba1cf466a459189ae082c6078bdd04a21b6c9578df48417176c2c8419389ae1094421878b0a22126c3a98313032616642f185db0bc20c0c15386db0dba082c3ab91db18ed1d5e26284071b09082e288849b041613142038c3884171b748ed8b6b17f630dc8eb820b053e0ff41414193884a135c421878b0ea60c4c288849b0d9a184432c86510cba0c0c7218243048e1d5c26491db15c6064c58447578992476c5a6475384020bfc308938e8e7b04c46e4472d863a3cba2cad4ef299d05c61dc8171299e1654a4f40bf9ed2483c05f87948c134c5c3ca4205840a15fcaa5454d9ed21caa1e8c1c9038e01ea0cac5cd0eaa1ea404f921c80bb1a9c5a0404d809a0174189891b032a242c481884f0f461b6c490405d86260c7402e88e5005600bc01888eb10b2223c12382670eae097e3d583ce80bb192486d88fd11e6216402e88e4832b170c40b8a1080bb00ac01681690c121cb40ca40538bb60dac27287c4809b153448d89170ea60134488853700ba1a8c0158031141216042e7840d100a105445a89a511b626242e58245076255e43d283d0809b245c3a9804d1216103420a897100a6265c426898c80a710544b8805304be215c4c8425f90a21e4c0288951125626349d8831910dd014e2e48851122219643518537006211c4241898d1322191421192430f6e1ee40e587930e2620c44a882a70d6a24ac189922880a319ac17486990c461a740e588d11ed21dda026c7531216245c2c089170c961fe4488886b09ca0dac43387530a6e16e42e7880512ba0134028804f117501463518939112a23041dc85cb12ea1f64680404f864e097a026c511009a013c0298051039613c48e491370aea070c401873c90d7219c32c86a3293616042e78933114a20142e588c9064e07ec122862507d20ec41dc937712ee27149ce895690cf120c42bc6691d55211e33493908ea71d4c42b85c5108e1fcc3d5802b00620f3a42bc54d12351d4e20a88ea8de713ac298466f862637522a6c917289e23f42a68857005600b4485885911e648b4189831d260605a4472454da8e615342e285c711351536a27802b005e215c2a688a90cde22822a6c857289e00bc8ed8313063a219c37989af005e00c43a987990a9a18244724867805600bc43c866f10e5215ea3988ea8e5f0c74607472d8e5e10943dc843c8c13182c304802b005a05a40ca93cf0e59205e40b8846909b1914212843d0f761ea401580310b924c12423c02f0062190c2a64719827e0514828400f801e1c62416c00f24a5209e0078a1a8fef003c50a47e1801e49ca3e8c00f28a11f3600794208f97003c3fb47c9801e4b323d1c00f23a9153e007854e877f003c1df47a1801e3d021ddc00f07751e7600795308f37003c9cf4795801e539a15ac00f05691e4e00788268823003c2084791801e330a3bfc00f13011dde00792268ec7003c9cd474b801e3d8a258c00f09611d2600792e08e8f003c9964745801e3b5a14ec00f05391d0e0078eec8e83003c7794735801e3962398c00f10591cae00792e48e53003c9264727801e493a391c00f248d00a6007802880f7003c03d47178bc61a1237ec62b0d31097e0fd86fc84b7097c12d8f848e0f2c3c5948319144d1c169348327064a322a37ec5930def4a1c3bd46f584264974119869c885f10bc214838a8ddb003c1d492d88dd704f408f43818b960e02350c5c52a111a6e2888e4c8d13070467d46858cb6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15448ed831d04aa303c1758dcb0c922bac51e88a3182a1cf412f8c0109821e8c604425f875e0d4404f825f0fe51e8e32c849b084a12dc3d184c68e7b455425f8c011aa2302203bd1db063a228c60a80770aa2476c18e8255181e0bac39e47a3880e300a39ec6591b96302421284b71806101c20684c680ef174440286490ff2476c18e8255181e1d5c39e80768f07151c1cb88008ee718142f587c08eaf1744324875723fa372c25f878303ee01e4038807505da1d8c24886691ed901de2e886490aa21d5c8fe90db100a1fe4175867923b60954026831d00ee52f4195832f2476457c8a0911322e63f548b5822b019a051c2a3839712c2200203bc7570c92436c6e584bf0ba220143fc82eb0cf2476c12a804d0c0a17ac03b841f00e201bc06280d901c6084c08d875fa282444c8b9916b20fe40b41128547072e050401d880080ef01dc03c83a90236084c8b6916b086a41fa3abc64921b6372c25f85d123b60d7493f836486bb0d7419594950d3a009ca68435d8c0a0e8c2f5835d083e009c03881ee86b716341ad92f28e7b2d640fd8be88aa3476c18e8c0485d70954324855125e619ac17487f905d60d6c381c443008a1b121adc3ad05d20d6c071877f02ba0b44375c0470fa1154612a873d0eae0c94191855116ea24c438145518e7a1d5c19183250ba209543af87730dd615445ab87998b1617b414f932b0832010c3a946eb8b160c8c38f88970dd515465f585c70ade0ebc3f987ab079e28dc2f6829f265615440608a58879f0d4404f83ce8ee7162c2c08b7d12821bae33d85ed053e1baa3afc5d1100a2d5a3abd1db063a2fa445191db063a0954474870305911cf64518bff1146476c18e82550e7a162c16485ed053e4cac02180d90ea71f4428693708e7b228c8ed831d0ba22014164472f961a0c84573471f864a0c8c56b47038bda1ce414f858b0cf61bae224850d06711b3e174866b05a2110c023835b0fa2103c9f046c58cd60ba48ef86490ff24bcc12a82eb0cf60d6c4688443054604a41f1467b838e07243e841cfa75a426a0e6c52f039e073420d87628c2f107420d850d13ca1a720eec1dd0b7d18460fd867b0b251666322957486ff092419282fe80db17444108b01104201b43968c2906e2318c6258425076a0c749168c750d7a19245298c7f06fe1e9c3cc87b913ed01b618e922d104231d429a837118da16646148fc91896188c8e78b6f06122c0412185c7080e318c3538c3b00da54ba2ccc3710796165e18e84c726f5164615c81730615158e837818f1f41157684d908f057e41f2262c31d26c23d221fdc6a729650dc618e8f490c464e1a1afd2e9088e157219fc5ed08910cee1b382ba8607153446842fd8aee55ba164cd0906460c9c5ac427f8582070c46386ea83e30d7c8f840b3804a135c90f400589ae00149758c44800b05a43974003843637e438680b30006001438f4155864a4c4a012c6db06e20cfc012884309ae05540f8827f0592379c5d786cd0ef619742628b82859300941b881f109ae0aec1fd91be84ff179c2bd82bb0a220a7c4028207275e09d61ce83fd28f107c619f84d71086082c63c415584ea0dc419f802509ae210c10585e30d9a197432d8c79057615ec506827f059235b465d8407293607c48e0914f02aa371c2a391b085933a4c653813119e509fe50684d70d861a9413f83e70576144424d82e928d246fc22b850e84ff0ee4134822d195e0f84a958cd128d62c2a13ac371067e135c421820b0ebe1a9413a827f0bc60924366860d0cba196c66b8cbb130a3a4c2e09367194d09fe17e85e706e228342bd8275067e210c26b83bd07c209fc366865d1706334414f8caf040e0f3464c427f8bc2165c1b882fd141a07e42bd866704ea0cfc3b986a50d8a0c0c13f8b83084e0a9c164880905ba18ec34b43038d8a0dc450682030bc2166413a85e7077a0f842bd82bb067e009426b829f040e05541818ca719a20fec724430385760e7450681f90bce199c2b687730f160a9c164926b05ba0c4ca34833b02ba038c03d42fd84ea0cfc26b884304161e2c66b865d0d9a16641818aca84eb0dc419f802509ae210c105827507721dec2f082fd098a526c6f89373169d131615e82bb0af628344cf92a12706526c1748efd17b251a40f884571c910bf6421827507aa18342f083b906e21d7c3528249098a26142e0870284eb09d41b8833f09ae210c105875f1b0a179c2bd8a0d133e07e45d78de724ea0a3ca1982071b0634b41e68d5e84eb0dc4421875f0f16135c17e85e3049213143668a0d0c2207e456f827506260ba4147833285fb0dc419f84d705fa267c2038ba129362f641e68bbe85fb0dc419f84d71086082c5ef82e9053e0ccc18982fd1595131619f84d71086082c3c585e30d9a1844721816915950dc636e833f254d0c0e153816906050cfe2e880250d820c4c6e584d70dba0c745278c1105fb05a417e419382d24912012c193004a135c19f436f9fe609848a842fd90861e2c17e433f9086082c3c591db06260c7412a8c0f0b220bf617e86170ea509568ed85d106e1009636e8025188d064e36e8193004a1b6c6d74193804a126c12a833f0326199c28886db0bce15ec2b684c51b2632bc209820705d21cac24494688327135c421820b0a22126c32d877b0d9a178c36d8192867f135c421820b0936) (ReplayFast.packedGroup 6 0x13417682e928020cb419581f7100a4974a4885290ee6031406c875f02d6096412f824b0a8e45fc7f6818b0131092e7fa918704ba092a12fd1310a8e44a212cd0ab0a8e428a125cff5230e410c0c5947a82d700fc8a9910d20f2450c8a6902b072e08a40a0826d2399004e2e891db0bd6004c174940123b9004e2f585d102d61814150840f0816092c0b58f6d0cd2476c2f585d10c0a0cbc147840f04aa201432487f924761034002949108164c7c073807705d6097c12c82a1051e1cac42d889311c6004c45f425980ee09645218af100262d7a12fc54506a254842488fed231e45ac851912902a6062c86882c3147505ae205858d081e05ac125425980c21b145f7424b800a039c29a807723b60c4c57688ef048e01ec2448c191836228c323842318520db4100c6c517d5064e0b480b282d700141758255081e180c2c685eb2922102c19c815d0efe1f443678043008e4cac449885b11c622fc48a809f266d00162038dcb098251cc073854500ee0bac33c91db04aa013418e83130ba21acc355819326de00141749401065a0cac10087991146092c0b5850f04be0bbc2c5858d0bf60f6420c85bf0a1a50ac00c8258853345b428c911284bf0bbc0418419105905ae8dd912f22a246148b8814901a21464110803f0dca212442586ff28120e446ef4005832609540b5825523b60c4c175807701ce51cc6e584c10326001426892c90b1a092c33587028497092c12f8299167e1374592429989ae138c593425f98c62cac26a8b488497171c1258c6318da135461d424b8496135caa1424b848e1aa45b18c5d185e097c4db8bf283a30e3c7aa4005a8e6372c2608193000a192412591db063a16342c5825500ee074414c824b0b16163418988a30a1e067c0e48669088601ec42d8901117e238c493865d1e990a6619c82a306ba1caa133d42b285a05f2125c8a30a1e19a4244869883a3064c12a816b86b61e62002cdcb07ba0bac8ca91db05d619240b586690d324c7c0e8848901ce15140c9936f0b16163433c8005065e45448c2822305c61df43b3824b04ba3fcc2008015287d0016324816b0cd21a64175931f03a2099c002912e8497224c14c80c500f50016073854503264dbc6e584c105d6454403b82eb0cf2476c12a831304460b8c3bc87810e2a1cfc3f1852504960bfc3c592d7251a211435986e50dc2082c62e80051499099e98f82eb215107468ca8143215105ae0e8816b026e046c1339097028a465a133c143029642c20b5c2550326074497982010b160e241e582eb0cf205ac9f291b322e242a48db91952376087419e82e3086a0d4c3cb877c82d709540c981d125e608042c5838905d619e40b58f0b236645c489790a9236e46548dd821d071e146421a847e840316343cc821282d7074412a91db05d601dc07394731b9613040c992c925e615149b7858d02d507460c9858b28e6124403086c528e6372c0c9858b0922054c09b91db04aa4b24073854526de1634260807705d605ae33c87990626084c8a8816b03a2318a0b5d1950626088c86b9171058650e416182e1023e109c156816b0401064e6e584c128e6039c17591db063a228c0c9826707663db434e86690a1e3b7c081854503ee0b321d9c2ed05de0cb4209841900f60d76a16942b02fa1582166d1b32386151c8a842679146174440286490ff2372c260947300ee0bac8ed831304aa318c0e886691eda0b74176841904ce1a541778279875201ea133c8cd127614e44f341d1816a099c10581d11ae5099e41e91ed15ea097e123926b17e507462f086cd0ef6082c32e8cb6816b02d434d8dd883270f746e540e79b96039c2c0916107ba01dc12f82eb03a2476c6e580e7293617442c088a304ce09e40c9878b251a0c4c8b0834907c207843c4819502d20b341ae8d35263634921aec58107c210341ae42cda9f6131c2068c1684f32fcc123858122c20d241f081e11b96476c18982a705f61e240ca83dd1839097e073826715ea01dc13c824903a2039ca4d82eb23b60c4c0b482ff04be2ba213cc0e70ba216044028ad484cf16043ab83e084bf01dc07385810ba2201412f824915a9097e4518b010ba2039c2c0880515aa0bac3c3876f00ee0a9c32e8b330f1219e48ed8255009a0c4c57d85e30cba1fec3ae81fb0a72079c40592e904f21b8c115813d01960e4c7aa41d181ce160445185d1100a526c03b82eb23b60c4c12a853b03a2288c50f8a33145a19744a785e303f614e40f3878925ae4ba416e828f0eba1fec4228f6d286609e4371820b0cd217ac1f68447164507462e880e70b0220148ed80770a76526c175831303a20bec1538a3a83a3039c2c088a30ba22014a4d807705d619e48ed8255009a0c4c3c487870ff61dbc5298a3b146a293442e82a70cba07ec29c81e710161b8c16686ef05220e4c09e880081cf039c4518c7481cf310c525825518de09548ed83131b960bac03b8af90c92097c2a885d118b6243c86d80e70f12509c3628bf681cf2be461085cd013e243c2ed8537048e1aa433c87550ff619c44068267299a30cc1d983b7051e08842f5840b081e1814a48850d0fa215bc09b855b2822074439f80e702121de408c82e31f39154621281690166319212fc24722aa12fc12f8ddb29e2351a12fc6a90a6e176c62d849f184101de8ed831d00ee160460680770ade)) (q (ReplayFast.packedGroup 6 0x187c31a86330e811bce068876e8883168c3b543e3866a06ac0af82e90269037606e83e283ff1bcc0ff4409888210243fa9182827304f409c4817a16e062c80148099012446a3f8d345063d03f607e92fb02691f8e3f1881720c90b5e3f882d703023e6a40bc18b1f811eae3d5900e90133f7c0c5908a900716942da83e48df34e9c2c886f89003095c01447f584e64562361c6c310a512560c390e681eb03d468941398586000a01ec03d027101ce039806f092912b625684c88de738ac83081811f4907a60af82f083131bcc0f481891f5e414a3f8c2d720ad1fa67da818b20b11f8e0bf81811f511f7e4e08e071cba37fc0bf8e048f8b3eb40c590508883110420447b783163fea0c7c18f0f6e41ca0c7d4c9031e06347d247b78fbe3f3a3c3d10b02fe42da017c787005d1ed683b8fd3030a43aa3d5c18b1f210ae615c80288f4f432c8c582c722b91e8e0a092968ee7010401f803b205d001e0038f82827301043b9402f8272411c09e906a805700b4017802b1f2d1e6601e87988e130344384478782821e1a3ccc03f007640423cbc047045e01ea09cc143028204e485e44478086111a3c0c781203e031c7e24787828e04ec8254781819a03247c44497875a125a3b3c1410ecd1de612e8af88ee700ec809476f8196033c7c14767828a04e485f475f82760524827475d81f604d23abc26b04de401a39fc805053e4eba17fc4db09a62aea17dc2ff05f51cf613794c48e630c8c1928b788e5f088c113914480b3016453d471f84460b8a381c22f04190b7e09c82c106ae50dc16f46f9a53e00a2059c42501651bce0f4818f10351bbe04f93048313061c0c48f9483d3258c0f4400384da000a170c13d05c1001e80f901b204e407400390208dcb09bc16380028dc7135c55446e18cf60ce2367c6df15a11b1609a81aa8d8721a418b88868d67109c8e98d008a9f192c2a746178c2e106c20e87310a1a0a8419c469b82b6038c27d4661a5d649848b246478086209a0ebc1d703dd0f7e06f83a307bd176e06c804302be13ea248c15d092116860ef8028823f53e408f4563897e12d2180c16906024b7c4084547a0ba438c0c58fb88a4b44b4853817f2205017602e8524867f1b0c2a3833e8ab70a9c5ff433f867e2cfa2a8caab09c22ad22a3c54709ae136c59a4547968a134c59e454586420c9464d453b8a6e3362292c077162d11fe0c2818120dd05860e38160888f035c03d4401a00244240c290b4874311ac28483a0876f011402382d084030c9410043b3897e1bca1b7c047046601ea0fac1d903e90d760808639244205f21adc8390d990d4e0c8818f20e90bae854919f1fe60644175433f89c22cda19ec199066d0bfe17f84d709b6313217fcc5909c2313a17dcc6d18c6134c62b42eba33e0dbc51042cd89c2138c54741cf839e3f2c890819120dd073e0e7818d0ac50b261938a34855b1be43fa42619fd642840c5912684bf2aec53a832314bd096e130854715f1092e574832715a9082e1648be884030c8c5ba41f784b640a412e8f8a82d703049d740e7a85a50ac0be93a0816b19a4aa0869480ef2b641938b0280bb1c7c397404d809a345c666832117a901360268b8f064e3222026c32506462dea009c16926350016324825523b60bac03b800500264bcc05a804d11460c4c5768c2317d6307c614942723de23bc10584dd09b6305c60d81f7240d013603b8201016a004c97980e705d6372c8ed831304aa1924451816b0d3a1a6433482ad009a29345fc94270f125624622404d8ade0c4c125820b009a2fd426d8bf0809b176c2b782470b8a14d418994270f121fc402e83af009a15bc18994270f121fec40585db0a6a19c4125820b04be136c1978b61185a17b4060932a855b091c5ff8a53054e0bec3c49589189505ae451820101ce171405a801325e614d403b82eb23b60c4c2e8825505ba0cac0b582cd055a201430285eb05fe2ffc29c8b6e85ff091c17f8bed09ba496217fc2470d5214e4a138b5d2a521e22166c31317ea31b448494270bb607dc3c48671186105ae12386a9062624545fc8c7b03ee509c61a816b0f110ab62b791db06560cb417782dd1146080400992f301ce01dc175831304aa097c5ff89270a721f4419f8b6e84bf092c10585170a2644aa125c841107a1fc48f683af284e2fba100c0b500264bcc03b82eb23b60c4c12a889315f62ba457b866104020b7419581f70a72228c5778ad516020ec426e85ed0e724cac05787b48403004c9798ae904aa2bec33080b515ee039c17586490d3a1a642b786650cd22c0457985db09b61b3442087f1075e2bc20fbc40b081e143205ac01325e6039c03b82eb1b96476c1898255097e02d40fb8af115ea288457d8ae90c8e1094a728169054e1984a6941f78d52091c0fb87890fb20bec1538bef147653945f941f782d607dc2068c2a83ef56242068a40816b372c25f801325e60014073853500ee1aa412a8aed048e308c60c8beb183a02d432382a70cc21094494416b8b8e14d41d885d529e64af463d923916d102d600288ef23b601dc175831305f60a9c100404d8b423162009c00500264f8412a91db0ba2372c17580e7000a013419c86031b96001400980b5054614a43e040b584aa476c2e88dcb05d6039c002804d1eda19a4294921b0ee5026676f80b4809b1514a90931f0cf2) (ReplayFast.packedGroup 6 0x8943c148018c061a723f0d1cb0a3244ea3eac7d507a9116e22d8ad08f9316dc31a87e106211f165f38ea91a451eae88290a9030a3fca3c6c8d51e36213a3b7c0d907b247fc06147578f8a43023a5c7ab20491cbe36e8e328e233f5c840818b22291b868539103030a3fc201bc03715a51a7e33991e88c97192c83a8fd1030a43a2330c6610d1b1a34135826f1f0d1a364298f8c8cc319640c2866104d609bc80a4661a02e09b487646598eae41fc136900a8c97192c83181811f4d192e0c5817f1f7d116e22d8aa68acb175c9d245418ba616f412b83e50832029a082c105056e2004188445b94fa05b453544038bda4cac30243ff8bce15fc2b243cf8bd6100a0e8c001072e0e3c7b340c58afe4bda059c2e50671017e2da874b1e5100660028019000216d4319853d0a8615043348313079e017c4fd89b5287627d426885c306a225fc203899d09fa02cc4f0405f88b6121c00c84890cd20ffc00080310a7e150430f86090e56253434b8f1f105a3c3c77c8d3100be4f2c39780c5277200fc76183851dba388c0a38f5f04ba074222dc4cf0032121c244866907ff187c1ff85ad0b4a181420c935c879f00642da85430a8202cc451801906c6132436d80190c123c7c4a68ef90912121c33c843f079e0b8422d8e908c131a4ca5343cf8c6619a4a1d86091ef620b4207869e816714041e785010ab21f2200cc0b30032122424385010c1102ce00280b3003212242438313065e1cac3048561115a27ec4f089b509a2058c3304609865e52b439540b3800a006424484870166225c3954589884a3d62059c58900321224334848702620c4c19788070e560a7c2b094ad02c6134430486db137e27b44a588d9064e02ca304c9f1143a270c33088b88bdf05a42ca458980321224243832f05461cac15094ad285650b42b0850102f90b5630482d48883216c88b43cf8852133c2594341869216e202fc40f0fa100669cb805f0b12196400c405f8b1211042438669112a0d0400284cf00320c4c02f91af0bde1b6c524889910661ea46328893183d017e2c48441090e006424483130d261b6c02f83ce8b1311042438669112a0d0400284cf003216248d785ef189200143258c6a8bdf10a425c85ef0965192e002847111210bde13782f68883225400c84410c96196636d8c408c97174c20380050cd2121c6d089bf1abe13743258209235e201420c8bbf0a1a1a5c3118131254632bc264876f064e46fa325c005137e1a4c37044418ba6260c2038895003219a424484870626196422091af100a106434688650e221b6c32582ed05d2143492e86470812233a325c6970c9622644198af718ce30c45b28c590b96091438f47118db628ac549888f15691a3622091af0e222252220c6590032001424486690d1a110444683c10fe21e32446c407062610644464899a616284457c46598ba6260c2038895003200142c491af100a226444d865910ca04c444e486590ca17bc9cc489d98722ff45b68c61064e167a3b7c76f0621226e0028c78913322542c491af0e23001495184c88b9f001452845898d26001448f86e08883225400288990991064e2128192879f16042c6856f0fa227cc918897e803319a40028487190200641a08c4b14a62c0498588330f5231d41e78c28868316bc32585cf0682503c2c44019912a19a4243889b040e08248d7841908820f8432586970a1a00644304441800a19a424389272546143426486970672188c188819b2962065c388844091371a4c49386e091330f04951405f80be1b8244bc5010ab12256002831e91270d44a3b8c589123309c6308c7309ae46621a0c3e10c9616e49068340911f172c16d488d8b021f4436d89f5133a26d44f088ad0b8e0b6a445d365035522262f994e2910b192424c4393872e0e4c8d6487f8752513243cc4d5175521ce002886990d2133a437ca99152a29bc1658a58902b3ca48f881218792030a078c815024203c4829486b800a1322434d3810991219e5bc84d71709219621491f88f2b1e5416a471f8d4e547a2adc1430e3d0e1e2ad8c14850302541c3421984324d1a047c08f05011d7e0a0875e908f120c4234861846e07ba194c669065104461d483fe805b00b4088447b8bba11ea3cec6730f3917be35793450bde1dba42eca2f144a0b2c51145898c96162434b4711a7f24814215846e8d1306ac22d81b088bf186ca9f429398d21a243c740b7819602dc388829288b3116422f81b290b73f2c12e910c89ab135426e84d7175113565e784d51761216642c885b1532135c548485b89aa137455d485995822a4c2718ab490af0b0415f90c490a709b47ea485191122184165886485030a0492847058e0a2144690832119b921463828be48f6f1edc85646e38dc60b3454884e515511b8e5598abb09be2a622d1cd890b46138c2708d6a8b4735d42728db48aa3351469f84e11a6d12562d185ab05090bfe24a8ac105fe2aca24ac55105fe1b8a0c1c851092a41cc0c19060892b21440c6849490a3427c892817f21f9213e88490b502fe44ea426d2410621212ea44818e85730c7c15b82b89093164408b4827a01e3e440c290189037007c0534817a4824a523c3c78722791e0640b913c8de71bcc3c047e98fd206040bf8f9c8feb0cd411d81e883af075c2df476f83360ce23b5d48906710b5e16b89bc8e83))) (q (q (ReplayFast.packedGroup 6 0x2092045ca49011631b204cc18507a5022e279815702d602fc15b80c70132048c04588b681eb0ee49378d008117022c34680f4824709442f6829f050e0efa07ac08b060631ac5b28af701161c841fc40c782d602fc15b88b50116055c26580c7024604b4450829f263a3cc498a850f01ea4d5c200412382461fac63441238e420c0c346812317862f2c5e98b9d27520b4a091cc6b0bc6063441587d310721b341938c97197e3eac65a40c7a9220c1a05fc16b02ee055c06381230fee228414f8407017206643b780bf022a0ce2091c8b702ae022c0b58163018e048c19f809902e61c8445c86f5080e2d9412288b90a1e0bfc6df8db31aca32d46de85cb07720c9c0fd862485ff22e417f83f90d1a16e42c084c9274e3cec34e91cb237e45dc8e382ef065609ac86443f98bc60fe49e6882b10721bdc366412381160c0c45b40c7811605ac0b9816302ae132ca548307018e228414f81a703320ce48e888d4818f2d942f18af702462fd41818c690db2031c2a88dbe8247178c1938ff1024615467f88685013e34fa19fcb3f11662cda183c6cb0aa2546419f415782d605ec262816b011622d40ab89f918d216740bd872106060adc34685390a0a1344183858b1b7d0c1eaa3870b060d0d6e193835b1055055e0b5817b157a19ac45a808b056e1c84386812d2a9e0c340ab84cf0fe11c86328888d060631a2386cc6b2a8e1b6463483030d1a0634385c82b10721b345b286f7864e2fd2346c58107c2218434e466b89a214e204cc407013116763fb82510fb9162e6bd8bd31b42285c45c8de90606013c665415787920f1c0ab80288a7305ec9d0879a82d705ac279c0050957208c63444a58d52167215dc169094905ae6358c0b011622c44628c690b1612ac636829f057605ac62784f306462fd2279c4f317ea0a9c9128d570dee07e215dc2bb0af622e413a873e895722c44628c690b1601342558dc11b4653f466644ab811612aa279cd9f19920a9c91244ab89e619ac65a8bc31b7a253c29c878905ba1fec34e856f095519ae5fa93b1188113ce50682bb0af6199ca3488b9045a50f475582dd099e0c7ca6f91a52296468c27991aa8b17022c181c66b05d21a6434e83b70c46162c33d8302896319fc3409190895732d45e1880b1b7905ae060816b080507e614f8593104a07e42b784a9892a2012253c58b0ea50fee2f6829f28650fe63218c648117022c24743e38fd20fe213fc7b7226903f629f949928be51f4393879481d718f429b8f7c81930f5c7be40c78db21b244568dbf1a862d1c6eb85cd013e091421383b51c420fea05fc50f01321e32045c8a31492001406480c70096486c08180eb0116514c0ff408b818e0324075921b288202fc05680a70116101c258850e81d702fc02584c9095203f407587df2882141490d86b10d1a1f3c9d1827d035503f605f84c92882129c90d804b26ca1ac442681ab0f92188c31580fc8193001413f84c90096031c064427f800a09fa1abd3f31d6909fe90d80bf0a0a031c025931f063e4a4c0c480d5014e00741f140fd82a603f2064d31f063e060a063ca49017e069c0259441243612ac28783e71e420694002868d288e212c1959489005e38ec3a58757019250d4063870d0e161c8439981c320e60d5c88f40c99f4a3f3c7f180e9019209fa255cf212436510405f804b095605ec6e5868d063e212a346c3390c030ea4286435386a61dea05fd2c9017d16be26394bd03fd151e7638e75031638a223fc54708fe3f2c0bf8fa087f341ac7e3818521bd0986263934911a90336066826086a747bc1bf40f58132213c07a81ae860f22645088d9c85ff332c45e8d7a831b284463240cd86a63f440c68fa6817f033430180cd009652b4002868d017e0a7c2d78407119e054c0af8159035e06cc19a87792492180417f804d0f920c1c1fc42ff899e233417f91be817f1a34066804b295a0ba433580bf119f0a8437640bfa95a01d405f468d819a012ca5683a901ca0a7c8d0872a819b012c346815f05da191c06648cda62a4cea066c1b1019a06ca346c04b067102fe0a99573017d0b56a5682d486fb19640c5868c817f054c05f844306fa5452465d2a905e123268209195230a435c8b88139819604e2463c2270e791de631086290d2d1abe3bc917a8b6343e484d81851fc916a6188831e81531abc2d485b1078202a23cac3b70f2912e63af876720e112c625884b888f3110c1094473918e11e42398c52918f30f423b8c46918323045aa86df16a5230636e86db16a11de64b791490ef23f922c1c5850b0601ea1a1cf3b06865032345c68f0d1618e245fcc4908e6315245ec04f1bd122ee78581ae917314841749468916f231463448b5916a2922459cb0711662b8245acc6b06362bda458c8b1168e0c5468a48b3864e1c5a458c319181522be5ea88ad8db22f4a455c66b28c11d7623c84771535054606f815085b309bc135903082a3524492082d8819b0544174875c819303340648f9091532b4c2b38a32914f305418c8c80914b0ba434e48a184a2519244fc3a3073a0d1a44ec2e705ca01ea44dc31b15d5225e18b8a3c9127353c1658c98806f29ec01b8ace91233b0c28c8f6a911b196c32e8cb490cb430489a84452271216e62b8c75187630a48ec8c4a90a71b7462947e18832104c03d47838fc2144c28b9138844b) (ReplayFast.packedGroup 6 0x35240ab8d6d178e0ee4307816b0071055e32d8077031a4a34421877b02aa0c8c17f8b8280ef2ebc1838f4c8027022c04c8de300ee004c0ab8d0f1a0e33d46908d010c7a4a3441a93cd162d055e0ab83530db233c45c9889b02e2105467241958b2609cc1fa41719a021f641dc85c917b6181c4ba8b1282af1b6468540138632004c0ab816902e22f246b78dd1077218f40b98f7d082a34f20b9c6130c1a185425284a282e30c6461d8d01251a4dd45a9863d17b6105458f41578026026463140138632055c0b4817109c6004c36c9235251a0dfc9ba8ae282e30b4c18c865b09c21b647a68bac82af02640ab81710db236d20b8c1710db22f320b8c4e50cb60c641928155107a47b456f860b0de21b6493c8b4282af1b646ba4077811602640ab80771a1e341c67a8d010fb24a3441a817106362c5a0b8ca111a3a16e41f08415162e0d240f0819519d101de0ab809900ee33fc6758b8b05fe321432e8327096e109467b407782ae026432d82ff02e205cc2138d01096e1f6494687a9106a07ec1538b910c864f3403b42a78b72105456c8349170e172c37741fb864e2fa20b9cc87171a0c9c3bd883d0de22c449858cf882e3196c9598ced1712320c27083270d9a20f49458fab082a33820abc0990632055c0b98d6f1b7205a417f8cbd054e05c46ca417383f60c6417f817302d2137c0c69235251a4dd4586894f15cd05ce18c8173198907ee6bc8bb102d207ec3ff82ff195107ee0b483190f164b5c94688370b3235820abc2ff063202640fd836d071210540ab436d974e358c6a98c9f04920c94322842507ae0db20fdc3190cb607ec272838b076e06343ed928d26ea01721dbc73116f234445da438b8bc20c6412483251e9a0554420883d23da253ca8885f7082a32520fdc31903f60c943ed8ca11a2235521c4cbc116ee05a427182a70646497a17fc1cb06060ba4468848d09160edc39542718cb634a499c8b9884030d44ac487bb0cf90266968809881930d449b687bd0cf9026604c8c810132304c6f3841504e20bfc100889301920aec9788dce81930e24064831516160b2c5a840c989ca196c0aa883d23da210419295110ce203221c4cb8305962f8a17fcc5509e20fa417f8c3909ca0e248db836b18f10e261928b6c84034b2c6c3416b862a2cea064c94f16150266968841502d6026460a827106a609c406485c904020e24322838b06361b64589438b8db21ad438291e110550e2636c8cfc84e313c40e594ad0c2d05ae04c84f102d610541f48c0f05fe226c1388d0706a71b64681433f85ce1e42138c5370d4609c45cb8cf519d234841d885c90c7a4b6a138c0c90b924acc29b820109ca0dac36c91b7172633f432286b510661fec2fb82710b25080636c8cf081931b646724099a5a2026410080c917921b645e240c989e2105419f8d6f1a7a374431e80c91efa0c8429b8cbd07d2373219fc415064a0b4c19f80c90c8a18f46c8433f8db234ea169c6d91ad5080604c820117922ecc322816b16ee0e0456e4201813205ac20a81571b2a35bc65e8d3d0c8a0fe20abc24906320c940ab82010b920ec406483d70d8e4e22100cd2f192619141c08b1882af0c6464f8d531a4e0a9c3228156813302641008b6f09e2105418c86a305a61784272833f07d20bfc1a985c907621b645de8bdd0c8a108c29b836b0d6a46dc4198831101a0be4a6b43538db22e7a19fc3190db22ef49d88b8085a71b645d64201813213c40e5816b03f6080446f86168403105418c86a305a617241d8833f05fe080432293b10d6a2dfc4198831105653cca89883905f21dea100c4e5177608049b5433f8632179c333856d0a9e0cfc9d88ad725122df219fcb7515b60cfc5dc42d396e20b4c5cd41fb86322ec45d293b116e503ae1928352813307ec278841507120e2c1e98c29063217241d880eb0c8a3df435a85370c2a20cc418882b013237da075cdb101d636b21e9c31907d20f4c2e483b1085e19140648f7d0d6a1c1430a8833106220ac04cc7a90f7248441aa80992ac510be6d88cb10c7a0fe619080c887a70f4c69a43e983960fa403781292a910fa62f386750ada08143c8438b8bca10541248319064a1dec420883d0db247b43788adf2a22182c2fb927916390e2661d86d9186d0d7e03d872b0a2907ee18c8415071205ac1af838b03f619141e980c91efa0c8429d43d38a8a344464d41fb84921a8c6588dad1a6a198c190894f03f617241f4438b86320c943bd883d23da253c56f95110c163df45f5435f86320e2c18c835f27622fb21afc3250bc6196c1248d5b193a07ec935878925ae1fec422835f02a90e2618c85e702d6199c2b6854f07120f4c1fc8899105648444a78b0d19a64a2464d43f9996234d46d483210c8603221e9c319064a1dec41e91ed0de2253c56f9511113232443058f7c87130c641c4838b995248546b0438986320e249d88c8f194a4a245824389993a2c846ac833f8c860e02064c31901910c1e18a870685ff0e2c78a8389085e227a169c3231a210aee6558d90849f1914615418d89be0aea0b9cd9b242a2f3a0b5c1cb063e48a2063c8070c4e186c36a95390bd21ab4402829f0756112420183f7083e06842df83dd0672093c2b294228117022c06386650955055e2e4855e818f201c04540bf884e195426f836b1eca1acc3ec87fb0cfe)) (q (ReplayFast.packedGroup 6 0x132c3529325003a1b6c6308c2716da2bfc40783b50bc6173404f82450fb23884406401da9524c6400e416b82d6304a138c271000a101c62b818d050e144417d8c8118c62c0461485cd013e203c95b87d90c861ea463a834126090a1e6408567160109c60c68251800a141429c831f032a101c2058511078a14141388005157a133c92493e304a2063a138c04300920f3a128c6210392124422e424f9902312ca898c7a849701dc18e811e849305040e141fb89e218fa0dfd095223e062c7f1418d811601dc0c6811e82e305c423f418d89f2072c036831d0e5a1ba4044818c832b101ca48418d819a1b2c0e7407780ee02aa0b9c833049d02ae0459379023e022c0b9818d015606fc6c58dd309be06520dfc18d02e6126c6a4811f0156022c0cac49b082a133409681cb114210849b291d111aa069c0ff40ab831a32040c68c550116047c0b9818d0936352461c8b6d082a02ac189808903960c4c19a859123a2033428f818e8157196c21384b71a021f643d987fb032a0c9c0df80ab10762c2a055cd010fb2196c21384b7064e1ecc3fd8195037e11340558aff1a021f643d987550cb6109c25b8245013e1754a668e211c4e0a3c135826f0a3a386470583f51c3a0b3c2228e00837f32644c38d4d056206fa0c6c11f03f605cc045824b1876315c680928d106a0634580824918fd093e9858c4a849705cc0fd811f0116092c12782510db2063459c85cb05b63642128c31b15e5093e36c8d010fb24a343fd88350cde28440c6829f03f231dc1268c70831b09440e5818c849705cc0fd811f185a1b6461b824b15de0c6c50883fb1865092e270865b084e20ac3e9881102c620a4152824f0bf1092631e93cc83f705cc1248c570d4e2dbc61d8b01077234042e587d9251a20d40fd424982e6022c1248c2d09c62bcc18d85cb09fa30f2124c6a7084e196c36c82710772340425b87d9251a20d412582ff0491092e12585cb279a4c2c303897516bd06561b5819484e31b6461b84e10cb60bfc1278b5d15de2fb42f1835b2799092657e8b6b0b9607ee9e6860712e905ce08f808b02e6059c63041bf8cea08147b4879082e7047c045817302ce318a0b9c11f02e6022a0c6c29f0bda0a1c30b41738db2059c0e58c5f1202185a0b3c4f10a71007605580ad26ca0074226806f0d8905962f98288823f01dc00940c9864a2daa023c4f9097e0f142e883c28027022c9bc8047182a011c603808b0026011c00280c9180a300c20a954d0fae1f0c3dc84e1023e1934608867d0be20d241b582fd181d047e6088c012aaa3032064cc07180610542728c09097e13c425a93e3039652a446a409987720ed4670404781164de402340739aea05b465040478026022c0398099000a011c62b932f189630ec06494fb0fae1fbc63f8739084211d432a958e819327c46f08739084205b41d580eb1989011e0398099000a011c61685e10d52032408f816929f60ee43ec8c5315e610543208315048e306c0b98438823f072c6da89c905961ce414f8421023e32ca064c1cb135a032415d411f875602cc173841d00f5011e0398099000a196c0e581650846047c0b484e110221f643eb87b30fde1ce414f842125261054a48856f07560b749de823f062610743ed83db0646059c2f083b907de0fc405792e3050606cc12180470a3e0c0444e87570c162fec222868682cf305c41d8aee823f317c48082cb0e72108408f8bf282cb311c47c82cb0e7210845f7811f875603ae20e889c81930a7c21080b3067d0266039800509e212fc0e58ded084101ce039809916de2d7c0028b5d16c655343eb87b90f8610542718b6b16c22d6c33e85f12aaa0d241b58b6722c215dc5b4409980e6026462580c9098651cc79791e5265e0c4c61d85e504921aa4631816929f60ee43ec8173101a2c042e38c748193312c1248c3b0bca1aa463194fb251a0324189922d18524db463a40c998c605a43548c2929ba185424f8b00813301cc04c94731e5e0c4c1928249023e03242f78c5f01d6313208fc325185e1f6c61640c9a9560ab204cc0730bc60c9412486a9000a047c1898315245a07ec04c816502ce1944064859f189903260c680c918b5059e0028c5f031a314a0b2c0050bc60c940b28651185e05a41da94c109da2f4451487d882cb168c6ba83cd1b01026619294ab01322cb40b484b709c6183a08fc2a70ca20b4c13880eb023e05a4626411f864a09242ca8c4c81d7190432882cb064a108c07584e508ea1dec0b38165107e20f43dc87c32a6e0d5421e85f12a4a06fc155810b06d2047a138c5e3064a09241838271031a30ba183cd6329e2349a169c099055b0ab40b48c3e855b0c941bf80eb25ae363442283d481330c946aa80991aa50a9e00283250492168c15382ad05a605a462f42d3864a09242ca80eb1b690ab6a558f4d1b2d0a9e6ba8d5d29e234aa039c4f1097e072c00285311d8a01cc8d041fb864a2c6c0b487171835078629a8d98831b196c27084ec82e31b2c325416b862a2bfa04cc1690e2d004e0098077881a022a01cc247055a5332009c08b26f2022c968808b0132004c01c8d231a1a3524682842700ee1054673407790762c5201cc01301160264640808b1a9231840b4803900ee35b45e38dcf07720c9430786510fa901de6a4865b00ee0634946884302af05545b6403982d2) (ReplayFast.packedGroup 6 0x47c4794812103690ae6339857d0ada15fc1e840a99e52017c05442b1a6ca0a0a156c67708850aae09981aa854f19cc1c242918436089c8b142899cf2397c75982df1d6d04fe3af813e84cb09bc8e64125827a0492131d28127d6499c0f44251a112062c7ee41e583ca26a2127d1471fc508b69d385910459092e9d086f9252a0deca43422d80521d1490c422988ce01243a3420b8c36188423440539fd2014c87e4201a176406487a813921dd000e04487190eae1d2c0018710824b0b0409241ed86b200a40f6945483f304cc0d941f7a50207a20fac1330cee0b520b5d4ad026619dc0b5413f8ece12e409f904683033c6c40b417f82fe3e8c0c0905e82ff062c0bf8fba83cb07947cc818120a907960c5817f1f61078e10a8213003e01c4061416ba62e0762060c0c102d505ce63f92c31895026e5758af115fa05b4574404b8096026c2d8817309aa08b413781f682d3017418a820a815719dc3c281690c6e02aa0c6cf8f031a408a0eac22d03aa49ea0eec22928ad0426084912283b339543a3812f02f9075e244848700f506e629f8888831b062c80641738136012c33084d482d304cc994878482cb43ec7f381852139055e031806105e1041618f82b90209049e0fa81d90ac9047e391846a823b08e40f7410b8506036ca1f9241003e05941084109a13a062c7f34101a2d24674139903a81a714fca3e81011bca1e7414081dc818f046c08c931f024d02ae237809da5021f3204dd0ff214206147f54053830a427a027c4c929be3fa40c290fc809742147ec818521e100769b782390bae075a009c04b009e022c1258f2f003a004c2e886bd0c46352c9bd806d03961ba40e786cb0139013e025809b2a7214442e8804f003a001441092dd0a06201ca50861b0626557c06380531ad632e46818db5178a253c96f8cee80a7208461e8053180d026e027804b000a314c02786dd18ad014e0b68bf0809f012c00e804f01560014084805318be34043ec87d70fa61ecc3fd87c30fca11cc06992dd2a72026a069c00518be0ee421384d90a2231fc28785e10cb6112c08e851b07e206dca5f405380960424002804f015600746238053000a144461291d918e2034c63b931115f9042602780ab09b2012c23b86550212042c41092dd2a72047c359836b188a303c0b68bf8823f30fc604816d17e5042e027810900960014288848f0ba2195423b80ab09b21aac00e850f23963dc47b78f730dba01b460a8c632662312c997816d02d2340405f8bff220e1f5c63d86751032179c8dd82f529c61adc8d3410980a6140c025804f0156007428880050dba09c4614885b241217341d880d30f4a31ec084806d1829042612386a929d5034e2f385d10aee193496983a323f9014e0258005009e1444247801d07821304029876d21b6104c31091f928b60694a58834310ca146404440ab809602ac4108005003a30dc6158c0302da54e45f640ab8096013c00e800518761b7461b4089a15e44e40c58ffc80a74f8c08c843123f1013e025801d0116047c027824b03f63cbc9168053039601b427292b901121ba404ec51f0199014e61d8c2f182e30ac61980052aaa30da027c11f1042012e00e80ab0096013c62a88a30dbe314a027c04b003a02ac0278c3909b24b7463c865f06d6140c63088bf0d65013e025801d0156013c96e80531a021f643fd88a32a721b7c04dcc7717f607e40338b6a80a7228c28186df18bd013e00e80ab0096228c36f8c3680970074055804b18aa1b6c62b404b803a02ac0258c811872247c04d804f182600942e9809d18f20dac26d865b117e3124211921700a61f0c2b7883f100a055a04ec5d30cce15ec290898308261fe4311854c809f32042f084db123e1444012820118f20dac027818d18c1013e48f820118f205ec2ce82b716da09440278bfc813700740258c390156309c64085e109b6009457f92090f4a1eb440f938d067631e2025c01d01561b6c00e80ab02e6009405580d30372174c625804b26162c02025c8310f7220cc3aa8837182a229c4908925189619149488437021604241a485b918ea170c1a5834f00960a3c14f8b0116de091c1318265013a07940f1809b0dcd012e288898300960e1c12741b9924e13641008b0118f6197c1b58549189505ce00e80ab0db606e46148b0124121ea40b941b98156034e36d8c3a81630a7c712404b8606012c468409d83720a44058809d01a5094618185bb0206083a100c6670bce15ec20982070a420ac42a6418d877234049b487d8803b0acc0c6801d0402214c62b4201831a09c412882010dba136c153840718be14442cb8c2518220c5414442a78a2214142038195091e11cc612809f1ffd08060c6827104a201b460a91b90402318c144840718510a26123809f0b9a48ba100c251031a31fc2e885eb04e201b460a91b908ee249c35585110a0a101c0ca840f091e312c6148201013e31d48bc8fff0a2e3f340e3832f050f160c302427195fa1b745804251831a009601286db0dba31f2060c3191135009664086df18fd00762038271031a007400286db18a90076002818d04e2094428884cb003a0c7c06086db18c205ac01240c181820a7c949873f081e554c0e386ea804b1b6c26d865b050e0094a708fe9051e4c6419b428799ce3d345d04025901e027c9468ae5162a0c94012401d8a22)))) (q (q (q (ReplayFast.packedGroup 6 0x511c71d81bf0f021d5c1158681024901c62e886ab0d6e0a041f585bf042617ac03c8071083d04062ac81d681234f8c00d40538d061d92013c0210709006e009802705420a7c151801b00864d9440a8091065e072c0e381a1033a0f44116857d27ca0ab4029937b01631f842634091804e0a84009809109ee0eec0d74091804e006c151829f0026024435585d10162253406494252816179c77d40b18122131400280270036004c14f82a326ca4e5c00980a5052602c40f283e308fe0afc38286dd17fd02c67858119284a35da048c013004e006c19a936500860a8c14f831f0d620ad43e480b1099607fc785942504fa030c04893a28163010c3e486b1053e174c20385fd1df5006e01382a3053e0a8400980b1038e006c06487970afa48ec33b84788037009c05881cb065e0a8c14f801300360404916937b1e923dd426386230a96048479483c7025e16f41e485a08203009c00d94bd002602c405281c703960cbc151829f05424e5c0808d71056e212494a830b099616ac2de86230c6e43dc370810507a21be41d3837306ca0d1a082c04510ae0472080c013014a4f94029401b8026009c05881cb0036071c150832f1e92152c3f0401b8026009c05880a5038e072c197829f054204140808053056e4a5418594950c4621a42a0860308261f8400d9492823b24f44a54107804a22d2029c1cb00264e5c06085b1009a1cbc382887300a504060099381004e02c40e5832f05460a7c9cb88170182041c0cf840710d246a408082de820f009c058832f0546205c0608013014a072c14f8869231a04048ce885716ad04169f280b1804e0a8400980b109ee0eec0d640c9826604ac91d857d0f2d02c60138013016206c40d585011e1616ba058c0270542004c2b081ab02561f82013c0130672072c0e381c9063202c42e880270342067405e86bb098e02c42e880130672072c0e380270342067405e86bb008600140e4840701560324209835f06de20140f140c980260ce41a780b1272e072c26280050392009c0ce81c7034202ac149840727ca02bc9b2833306260c6443f846706ce041c39c85ed050a15bc121812301f231fc36586c9186e0fcc3d887af24ee4a2c8f68c11102633bc9358cc0804f0ce4013931901924f9411340c9804e004c19c81cb03920c64263402780260ce405885d10392071c082811d0192557c8f286230f0a049c013801f082650fc1b78361235e503208ec73908260dba064c3390162004c08e8105039204cc0e381cb000a02ac268840706660c4c2628319036e104c43f836f030a12ac00987850c6e4e5c0c98c11019231fa0c9c0130dba312c40e851b0fce4a2c61d8c6329f630520c2c4ab00261e1431b9397030a311c1388c11186e317c2f7824516d5061636e84b1189620748de411d80260ce405885d1023a1ce42f682b90805047619c81c90162004c0e584c5000a101c18c811c825b1a0485941238f563fbc28990a5030a440208ec013272e072c14983330626045c07c811d177a2f945c981931799047604d8c11188e30dc62f82450bdd041600980a5067202c400993970396131400282930506072418c8105022f03e4382410581f230446238c7f0326317a07cc6dd18962ffc0b68c14817b082c05bc3a9110902c619c81c9038e072c0098333016e010c0d0819d06a603e40588117063e04c415b811d105202f43158637020a08a423783730931047610a857d2aae107a08bc3330ba604b207cc0130672072c0e480b700860d4c0ce81a106660cec0e3939702464c5418f80f905a2100487b86e10d96215c66f8cdd0dbe333207cc2b705a2045c07c8311041204740128c69063606541278857086506568a7918304ba3fc20a8c2d10e0a43548c982e122dd048e009834f063e06740d081c70396048c08384130932119a05bc33300260ce40e480b7129a05440098339038e02dc058833b044d02c61998117016203e42d585a8825b0c7c09882b70246049a058c117032a04b40584227844e43da0a8c2d3063e1ac409882b702a2179c10a4201868622da0cac117004603e43c2812785fe083205bc33b00260ce49cb8283024e0f9c2848407036a102c78584090efe085c0ca86e12986209c20086cb0e7a02dc5d1809f1f79049e141833b00260ce40e581c906324e5c0938201036a3c2c200840905bd080619c833b024e067c9f2820121ed049e19c8333039607240e3834b27420c7c358884d0f924c640a881270bf609021a9c3330032129c34e434f8bce0ae4956434b8672067c1a5424184821f821a5c0130672072c19d833306820d0c141840916c90d0e00993970049049e31183df024d0d060e58669003251c4235869d009219ea19fd1a924fa0b7a19dc0130672072c434432784e6455a183c327060e2f8a193c6dd0dbe2f9a18dcb490db22d1a18cd3811e5247c479e91ae860f1b6c5f243038a2e144c11a4301882a133217fc51504290bde256846884af4d8c12b41f5826619dc09881f5088613a40f8802085eb1e9c16082bf21850b7e43c84d51796138c5ea42db976e0c9c65642d59fa60bdc898425788d2082c31b8748818f19a4063422d861618ac94a8257061a4e840da822d0185089e37094c3104e089c39e846300fe3ef2100c6e12986209c463820085a7490497142cfa09641ec16390908577194c66c41218a02) (ReplayFast.packedGroup 6 0x1c140588108802b004c27b801b002a007402793bd01e2006434981890662082494a40f18026006c00e93bd002a13dc0788005065a0272078c0130036007402793bd0cd200540c4815b033e0c2c17681c90c4618dc08f8694809f007400a801309ee140400d82dd000a0c7c02740b7816e3d2200ec01d002613dc065c01b011f057c751401d803600740ad8331065a023c4659295047e0822047c01d0026006c196808f05ca032c7a480d30c4211f2065c01309ee006c00e832d002a140416e804f8182013a047c0130a16005400e801b09ee0cb409281a10662056c178823105060a4c04781690e0a0594058c6dd02e5023e14185b121e6026c330831516b1007600a801309ee1404285801b024a06240ff801d0262055c18e832b08fe0adc26582d70ba60efc09381e504d6007e18388af18d1007600a81250312004c27b850100360cac2b0801d01660b9c05881fe803b0494009850b002a00e400f81a9027e006c009850b002a062400f81a906560b5c23f81ff063e1ae435b86ab0fbe13dc280843f098e0a4c1ec83dd0826146477b80f10e4a1d3406585fb0b7e0074047855303ca508c163826b0aaa4cd2065c02f100a029e33f8704803f11fc0c4801b0656004c0d582ab02564d541788283047e1c1433f802e802b004c00d80a701b650fc00a801f02c2121c286401f814e036c00d801309ee0cb440b8331287e007c0cf93650a020b740b082e9000a0bb4060810b041a1324a6f9169233a469481d90cf22fa051406541618036029c196931902c217640f586c082c3006c053943f01b6004c27b832d102e0cc498c801502b64d9428580c110d24674169813905ca1f8209cc1610099029e05385612922006c17782ed0fc1029e009801b027205dc05381311e860c7440b4177a6ca1a22053c12526ca004c285801b111604cc09593551e860bc40538217047e08ec03e828303d652ec3c3852508c61c1433f904482734d9400984f70a02142c00d817702623d0c40b81ab06564d542648139116d05de092831f03d6060a001c75700060b1c38841618e0a1b7436f87c48197032c37241519dd2236209cc28308120c1a092d3bd0035032610586bd0b560322090d0930cfe426208cc6570575009e0528026822f1b0435e944d041503260648177274e0c2431582288193119c0248256817b16341dd40ab85ea1e9c86682c322cd027e22a87230d39027643481fe81270084a5693170366119c0ec83fd073a0a9a048c197061501c6105809d08bd017e0bd92a4807b137426b8d74807305fc11a402f8fc61ed200dc013003600bc022812b032e0ce4395839d003600bc0cb833500264e5c01e876b06720a8414f82a3008a04ac395805f00720c74002857d0626068c785813300e21db414986ed051e180c20580910e0a3f0c36e85130a2e30ec0c683ed2265024607c8fef0122027c6124071803600bc0cb833500264e5c01e876b06720a8414f82a3008a04ac395805f00720c74355812f02fa025404987e1098e044c9d14039802603240cb81a31e1604cc18f817b073a00e400c845480bf0a841dd40398992235471d81bf0e221d2c36582bf04e6219c3c7402f807a004c017807105420a8c01c81c7065e3d2410587cd08bd00e6038829f007a06cc98b84e9080a1034017800500264e5c00d803d00e20a8414f84e9066a0c749f181f5052617ac0d980af06264c5ca569489051e1744355816308be101c35d84c7095e017c0f885bf0c06090c973927f022e259c2d986dd012202ac3ac80bd17262e0401c8b9e817b178c13b40aba3da1d4492294cd19c902465848b1315c6079c5a64071805e00142e8803d00260ce470c81c7017a1aec43f801b066600bc2e880131c3200f419c81c7017a1aec002831d039202ac04884c702ea10a49cb8293033211a431586270ce6100c03881171192144c869903d232245b409c9180820b18142f5841e80e344fc03840d380920e741e840918ba202f435d85f5080e0084052809110fe119a052c5d10d5619cc2f381b901a502462098384805f00f40098091005e01241cf80a505420a7c395873513fe0ff40d9402f8026029414f82a32406029400d948905460a7c0488f21007a004c21f810503320cd401784e9063e101c179817b098e098471d81bf0eae1b2c1608252820b00f4052801308be041401e81b3012202940e3849900ca233a082c66901fb180c34b40a58026024419c8e1906660ea40e3834109310246009803d1cfe006c9f1816108ce02440e59397040102460248339053e13a41bb872a807b006c00984f70a12066c19c82a3007a1f0400d81a503360ce414f801305420a8c2808335020a0c74048816104ce15f41568e55042a00f4002876b09ee4e5c21f84c7037e02243418150807b004c280801b03360cd4082831d004239542e886ab06720a8c14f82a1034e06949f181190242116401e820d041e179c07e403d8026006c0d3819b0242116422881a50ed60ce4150810527c6046401e8501066a0c7472a9495000a1aac14f84f7272e0294149869f024a0d7435b864d1c7606fc1d4858f0e0a1a043c0412586c6180c0e888d705121b743828e668243006c0d2801303360ce415082a3020a4f8c2808335063a058408ec41304cd0466024845702c21f82082c0910036066c19c876b034a004c27b843f0c06)) (q (ReplayFast.packedGroup 6 0x1c00d832d01b6000c0098157030200cc9cc9349015100ce00d800702b60bc4017833103960cb4009939701b602b400d823100060ac420380c126ca0cfa017c057000d00aeaae84c8800f006c003815f0006004c01582e50c8e07e2015c02b00664794044803900264e5c003800311aa006c71d86cb005e1204a56800502be3d0ca0087810ba20d7c2d940398006006c7858115035d00ce0038529005f001c009801b000600ac002802f063a00cc0998677035e4c5c1318f232ac900ce0158007003600140fb402f8036001c015815f016d00ae00980070056121c00d86910906006400180c70cd2057c017818f006652b406e40338026001c015848300320cda017c01b000e00ac00984870906132400185590a1a1064267402b8036001c0af8003002600bc01593bd007200cc2ed864701b208c401e81ff1d4e063c046831f081a46bc00a80c2807b4d9401cc01b000e004c001802f00564ef4240939702be07e47a194010e5200e4019878111aa1dd41418e3b0ad61b2c388840904fe155c5f04039800600ac0d88415295100ce0038529005500be0af823b03d204cc33b8131035e06cc98b80d70f9a499c791846e8057006c0478006802b125451c401184c61322003c0030036004c003853100220bbc00282ed0776119c27f804908221332008c003005e004c00a81a3011a119c202829f005e00540d18003000e004c19e801107660c740494011802a00bc19e80070006004429840218d9631fa008c4150022133200ac0030036004c00a80210476166c0d94021800e000c298803300260ecc00d80151e86055c0178115272e02240d98337025e04ac9aa831d0d6e05f417884fb1caa218403e8079042e00ac14186f30766144421f840d004e1dcc01c804d00be013c010867f014900e61cd8039014e00f2019c003006614e40018007060214c202fc37d0292070ca408296809f0b54813404d831a548c16c8463052e01fc3b48fa31f9a1cec124403d84a2446201ccfe1211a062c88e4033803600e40098003002a04ac178823b259d001e00d802f022a004c9cb80890006001c02181a30416119c019866905de001417680b508d21a5400e807b088e10a421588d51c7602ec05c8809283a0b7c1358710806700bc00d811500264e5c04480030066000c009802f000e006c08a8089007a017c0098003005e001c0d18467009a09d42fa8092809b006c0098003011200bc08a8007063e00f6046804d272e073c034804f007901a60d1820b1e9100f69498138800f006c017811500264e5c0448003000e1e0c46a8e3b0d9631b2003c03d005e017c01e8895000d00f601780130036000c0448115000e00149cb81cf031e033401e804f8a72132201ec6cb000a229c084851318d9001e0098003003600bc08a93970112001c019c78311aa38ec365878e800f006c0098003002a3d0c01c812b05e201e411f823b066e001c08285d10996004629c831e800f006c0018013272e005401c812b05e208ec19b8007063a0a4c01780130036000c00a812b05e208ec19b831d0bea4d541418237022a4e5c044840701f21c1463f809b1fde00f4220818b2151001e00d80130006005401c812b05e208fc11b8089272e00bc08a823b26aa0a0c1ee83cb006631a4457831b000e0df41cd801100d219fc1934039800606ca017c0130112000c00d804f0086027406c88bb007206bc09584fb005e19fc30b801b03120cac16b847f000605c40d78013272e4d540f2826b09522f9204ec0890026000c05880c7000a0272058c0890006006c00980b10c9600e41818c69035e19fc099812b269600ba058c0031175013609986770262557402640a5828a0772044d3652962013e00181b0809b3954114401d8cd20bda00ac131055655740b540038026007409886b1002a069c0d2819b0036045427b8501087e01340278679000a13240c78e3b0e960064182832b007604fc04486f3000620249d581d504de00ac052839907221e0413f84610d15029605285190e39029650c910f04420a52027c04d002600740988015034e066c00d811509ee1404285804f00da0c7494781cf098e3f2431191cf014a31a40e082da814b1b742498b6a809f13240c78e3b0e960cac40488a104de007a019c8c1060e001c1be851907360c9c81a4007800e11041378032809b52c400a401d8026007400a819b0036045427b8501000a0c7c19b886b1095007600984f701960072010c6590ec2401200ec01b003a0cac18f80130a0213dc2848015033600842e8804d01660b9c02784c723ca1aec310862308fa11b41ce874f1afa0e12027c4190239013600e831f0ba21aac00d832b0026140400a8e55034e0694077804d0bda100c141873f2b0619cc9f7842d08d5013600984f70a0200540cd81a5003a0c7c2e8801b034e52c41958e55022a049c001804d098d000e37980031c750136009850b09ee0a4c026804f0e09000e0018808809f004c28580f8809b00540d381a50026140472a801d063e174400d832b024e1e6428584f7052614240cd94b10de60454430802b027e38ec1cd82990d6e104c1ee821b014a009c13d809b284611044b3837d0726473200ec0130036142c28084f7002a066ca588337022a073c0c784c91caa06947a492930c361884311854b08d60074236854d06f252d200ec169009a) (ReplayFast.packedGroup 6 0x4e009832f00264ff400d800f000600740008031069214f4015832b089e0154020803b27a631a456192b5001614647bb82251db500ae00e805503a2004c01d93fd0036000c000803106560a8414f894d0ad200ac376813702a6002494b802e8057003c000853f27a602045648aa3278a10d4999401d8c06004e980801d005a006c942800f0c4e000c22781eb0026067c403805b01160d8c36e8a4e8027189c0158071001e14f401e804100aa004c4ee87010a864f240268003000200c418e8f0b277e217494b949c805b006c00780030c4e16b436880f706c500ae4038362803b4c04007801d075a4df400d9280803b16b42d286050036003c001808103d600740cd805c803b003c02a801313ba00f402f806300e2007428c81a700563cfa00ec071001e017c3ad8239042e277401e80010062004c38086fb005a1c5403c93c5296e3d54a2c94171d39006e288852d0a52147c034860301ca006c20d89070e564ff402093d3029a180c0078001006214fc00480ef277e06ec7a3803b012e235c6e495072665006e03486030a3e14a429685110a7a150c02f840d051651bc009803b006a0a8414f81f30ad2012ca42801d00f2006a025c05f0b5a189c36b800f0c6618d430f84bb009601e475f8ec71d9601d633f85a2806b01a4301840d051600ec29480130a3e10542968511297a4ff402f85ad0c4e1b5c1b1800f00020d2429e832b053e00d49e98569010a369403c92b480d3003c2d285ad00d2181420d937d00ea046a034c5290a5a003c00080310b5a169402f841b0c0a1054206841d26fa2774145821700261c0405680710dfe1cdc294852d00be1444034800f002102162a386cb12b501fe36c836280f30004018800b0c6101a60e28062801f01e4007852f00d101f618b80ec80f301e40418049008a003c0018877012e149c034c0790006189c2d6887b000a1b44034888680f3003c03c815d01c6189c30f8111105901e69c5800f01c61804007815b01c613ec76440698db60d8a02ec6270c5a06840cf874080673c3c77c826d1c9d00be0e8805d005e3acc0198eac80bb0174115821f1dc90176792821d1dfd005e001885e801f01a4313861f01fa01a411d801702be0b74147805d0006189c2d685b70c6a14fc30f80e50752003c088864705d20c2414688e910c621542ef888080d316942d6860500ba520c00b404f800214f402740198906006202ec6270c3e017407e833900bb182400bc017271500ee01d80a10e0100b675f8e5f1d36017447b802c80c701745214057a6b2156a00dc0010a7a015a00bd3bd0036005c44885a5000600041a485b500d20f94031406991a6000c06f887b0a19006e002801b002e189c30f869511a608fc00185ad099e511c20c840721c20f6c145946f06c6025c55586db1561006e034801b112101c60058eb1019e381a00dc005002e07ac00185b70c6a133c26483cb05de006c18780710d863b2420c84fa803716dc31a8311003501c60008eb51e5a39947508e13086a028a034c01700062922031c0010a7a2a0c54f40178c4e187c34c82ef0006189c29f861f0d2a234c2b7823f081a107420a879105160f6c440808310ee21c4436865f002e0dac1d8847a809f21f443a835110d9004e0098000809b013476782211da1010602785731d7d00ee020803b1c8d017e73893f480bb00041a4938480b7189c31983a080af3ab475a8e0704b63b2a027c14b02923aca026cecf1e01012e1ab93f31d36061c72f404398d20704299403d8b5a1694a02860480730194031937c80673abc73c8009000200c49eb805b0e9a52e410c402f805e3acc09e8e78805f04ec0a38e8480574fc400080311e1a392c148826480434ebc201401da7da381c75a81911cbd006e1e0831f0982543486d4013871e0e547ae400782421a0c09640038026000c00886690036001c0ad9397000a072c0e4833105da0074017802b004210a4aad819708d100ae17681c9065a19a40ad802b0d1e1c8c2339257008a065c3a18310805f121c0eb8729008610241418150805719a4a2e869508d2188c04840218036001c009800300220724176815b005600843918467008a19ea015c48701ce075a010c01b000e004c001801105da19a4a2e80d308c9007643484c9032e040400e40118036001c0ad800300260cb40e581c90022008494786bf005604cc0384021800e006c0e5801300060084099867705ca55940b783d10752034c23340218022001c00d81cb065a004c9cb802f02b6000c178823f277a4a049f48107234a46a48d5867f0041004600381c90396006c196815b0006004c0088033026619dc03895651f9210a426340338022001c00d81cb065a056c001801305e24a0401585390192131c0cb93611f9100ae003801b0662056c1788079047e07240e5802b0ba20412015c013272e001c0e582930036056c1789281277a08c40178079065a0cc400185f50bb2045c0cb819d0506048c203805d02d2012a008c0070396006c0098033002200aa019c00700360cc40e481cb065a004c9cb802f02b6000c0ab82f1047e08c411b928110d2133c2648197067a05e429c817500e2119c14181ed0182481409c86ae805f001c06d801b0006004c19681cb005e00e401986c10bb202b201cc1330cee04c4ab28429085a05bc043881b036a02143a24033805e))) (q (q (ReplayFast.packedGroup 6 0x66071814f006622941d4852f003100862dd82e90666180c117802080ab0a8c02a405d82a6016a010c8a505d20ea40258334802f005c0104039802e00e2009c0170025003e00b800e80b7005c3764059802e08f202ac0170fa1014e00b87ca80a3005c3d0404f802e1e42026c0170eed012e00b87348093005c3954029802e00a2022c01700f501062e2804080130dac23b800880871b7c01f4041884a0ed48fb403f8006293a010c021235e14a47714035875601bc1fb80348077040c439849880330064248403387560dba00dc4f70066073400d8033890613dc019401d81820072019c0451d1900b60018a43000a293c52290690e5a01b4525885f147e55543c98a46804f009ca9c800500664b740164033804e208403540278bd2001401392d50101009e4108a3d000a009c527402f8a062ada013d539004e00bc52d402782da009c2818a9c804f05b401382b31519009e00283e70ca615542f495391d82009a017c16d147500b65648a6502da2a82013c2f30eba00bc004836b0e1e05b4532401b8906006c298401d803a2942010c481090a1caa00fc2c914aa0c9451b401b8a52004a00ac07319d9004e0018015097e291c9bc8003002a130c25f8041002613dc0168015097e130c0018041007e00140218013004213dc20d841d084a10342e8801f005621bc27184b700360c8c19292bf146a298c2f680330c9a009a010c4f7084a1034536809914f229bc32884e30bc2553425b92bf0fb229dc3d9802d07de0fc452a8367015e0b24651829f0041004e01f800500861094206803b002628f4024804b150e29fc5408475017e12dc0048a85064a0d9c8eb8a348097004c01d88c3251a210c0aa8a35007300e4210404980261094015802f10de230c25b87d700360c8c3dc9555017e19f45318a6506923502021c40d14e22a8c02180490ca22a3454d8427096e02fc1928aa1146a475ca21837501d6108201fc40d14fa2a2c553803f08b62b44024864115322acc371865523ea11d45638f61001219341a4836b05fa2b3201fc40d1532095401f8acd156614dc2ee8d010c3a1f62024c4f7005900ae0158a6c808729c452d82cb1545010600a8041063a0cdc94e82a10f21010600a8003098601b4002804114ae0c742628337066a3d246ea816305420bc451a82c923ce1c5c5404041802a000c00283b5003e0c742628337066a3d246ea816305420bc451a91e70bc600ec250928d10861b341648a3a807f095427b83290836103405e8e508077103416640338bda06bc095829d050d009e2e886ab0066009c09784668073107420d889c802b147c36a8014805f2abc52e8a9b02da29ca00ac51f005e00e40018ab9097a103401d8ad30f26016420e841b002900ee5698a9715122a943c9805114f629a4191803b1562211c27f839d025610743b1403b94d219741d885e108461dec2728841107e1ea43d987c30d420fbc562836b0af22b2a01cc03b082a103420d841d0a3e0054001803d099a00fc36c8793007100fe286876328d220ba01ec00314a500ee28f800f0602144403b840d083610743c9801508b61b6401ccaa314f2299c322838110b9005644e8d1b1c325524094872a8003000400a4035800217fa019c0012b0500c60008638805f105424d84cc805b05aca74402b94ae0b2c543401f8ca21974533401d912e288200dca790646299a009c6510cb62aba008c6230df9003e0e686168017194408c400989be1aca000c00f00020194030800b09320022005c02d0013006c000c00b000200242d685a50c0a0ea415087348017004400980010012057400786270c6a14f429f802b29460eb424b942306de044c3e488070f0a3904008800f02723d12000c0110026002400083490016200c071801d037a00447b580011ce610d47bf8349001e16b429e8543040e4cfc33f91fb1b49007600083490022200c00786270c06277420381131c82201c06a8033003d002e004801d27ca00440058e231ed6000473984351efe003c33f8b30803b0044004801d27ca39ca00ec0110016388c00780011ed60e540a286030eb6277478782170472033c00e40138022004c7bf802d00223dac004800f0c4e16d43198527081a1b4c2598f7b28de01d2009c013005b14bc0044013801e002400886270b6a18cc293840d0d361b4c2598f7b28de004c2d1400ba6320026005806100ca00240078499003500760088ef9007e3c3c00080311eaa4734a3693150065002e0088ec300160074004800f091e50a4940843f04f20004008802d1efe0e5c018853f0a8604dc0ac815f02a639cc78f8e9101d208ac15482bd0586084477c402d801e525a00ec0110012003c29f853d003a2244021401d803a00447bf401d802200240079405112231a4009c0111ed61a0c78f40098022044c2d680090c4e148c36b83630022043a004c0110a620154288800109f213dc03b8013277a3c2c0048ec31ed63c7c07f805280270044000853f1ebe3dac73984350e1d0046009806100ca003c00884990026006e0018083001e00e402480450a7a14fc43b888310fa22042b884e68023004c007801b09860044027401b801e004c02480450c4e16b4319851f287614a404b86d713aa01fc4ec4013803616b400986270dae0d8c001801c8057003ca47401d868a003c52740138026169430f86bd0059) (ReplayFast.packedGroup 6 0x4a344218011001628f4002803f0ca20b2c0aa8a3b007228d2005c00b007e00040048a530db2004a005c00b001e2922009c01314a100460058a48801b0044005c00914a61b6c36e800b14a100060048a53001a1b640008a51008e00245298345001b00fc00685ce80030034528800b0012294c1a2800d14a2005451f800914a612fcaaf861b0c7619345218a4b002e0f1c00c801d147a0b2c0008a3a803b00340fd8a5080330d442e285350012294c3288a41076217843528a4509ca108c23a92f9149a106c1c1945f0ade0ebc3f687f310721efc94c87130f7a1deca9282f9058a03cc0e982af08761c6c2c34017801a294425f85d109e20f0a00ac00d14a2005c5249473007e130400a955e802f0034528800b00121b74529400d8012294c0068a430012294c36c803f000e28ec322800914a6059c51e83811441002600b8a452a7228ec33180190566290400e8a3524664374332866d0a0e00fc5268009148d007600c8017148a0acc52084d92a7228ec33192dd149a0dac03387fd0f8e485c52140198bd24b54524401789ea29240138a511146010a00ac017002a294200bc02714a61b7420a8a48802b188436c8a5309de1b7c5244011881a2922006c6db1491002e002803e800f002c1748333000e0cd2005c0191129001e19882a10022002c0039395029e0032003c0111146001400381cb000629ac53086db14d1004600381cb00220054a9c800314c229a436f8a66802300441b88012802b072c4f54011839612ac1978011007e1b74a50803c8023001c0e589eb2a724e5c0018a550022005c534401194aa29a418b8a22801b013402d869c800f4f940e5800d0336000c524800725ba4e5c964801d1489001e001800d0336065c15e832f0662001c00a93a702f6004c14f82c90e0622a405540078396000c524800d03360cbc0708007274e05ec150802903de0bac52384d714a50036001800d03962924008800725ba4e5c52288a3003b0acc00e85030dbe2adc14f8ac9152a184451a401d804e0acc5658a97053e140c51a86111571001e0e58a49057a001c002803f0dba116a003c1cb1492071c15e83310542007c33c8055003a1a7402e8006803f00dc36d86ce80230cbc1988011252a0c2c2d5862300161af4012400d83960cbc19880031492007c0068011061a0c2c164800b00da1b3c569400d86620cbc00a800d033e009c00e80aa803f000c15e802e801b0a7c0064015853e1b540064011a4da066c984400d946a0b240154007800e0cbc198918b028602ac86683bd01d2452402b810c80170044311862b00b21a5a003c003066200b40188007033e0034197855d03960384005829b146a0b241908a3d24da294a006d083057e425a005ca49057a053c022819f032e002c00a8539003e008430c86d30c520032010c45b000a1dc200fc2bd003e0c8c26e84db14de29141bb862e802b0af401084c90c92009c009845b064628f2005ca49033a067c0cb814f006604d4011859100a6291417d84d309b250c49648015001500ce52493972ab62164125805104be027c26b845a8063001c0cb814f033e42a400181cb1492144c85290a7075200ec02d402d857a001c0cb832f0662076c94a80030062426c848802d007e001400e4031800e0af40cb802f865e076c94a829f2476007c51a92dd00570c8453e4007857a0cc40158003005e001c01881fd212500c6015822f02ba016a003c33108e200c434e8007007d00c60e3804c805f076c11781cb066242448268e6b027a0ef483c8223005a0b8c01f877d0f3e00bc852869d1492144c85390a9006a0132017c04b00b20e941c690ab04b215d2016c6810d0642ac02c90a480570b3c015907f05864132015c2c1057e4122014d463102d008690084c880030004aae4017948a005c36f8080802f28bc2e58247002e00bc35186b50c0e0acc4038a950cda03d42ee8ac8802f091c2e588330566140c96e8a95156e1c7c56440138006004c396806d000a020436e8005149d004e00b85972572000c00081cb0025005e01685968017000c54e4001800213d4529400180421b6424284810092005c00584830262386453481e9146250041188237235e14a420a949100020b240ca40218906002c0b38ab70396005c5678a43090a1204024840d066e28bc54a8313111d005e00592b90016120c29580208017002c3398a43090a120424184f50092093420a8029146a00cc2bf8515040a0ffc06280170b4e17042e8845b003e00ac42e803708a621bc6f1864f0bc60914322803103c20a9403e8a76806712140274029890a002c02785e70afe080c956400b94861214240848308e2144427a804900661904014800b04d21054027821700c2214422d805f00560ed420685290a5e148c020886f0bc2138caa68f611ef246242c486d922761f641a680d1006e05043d187090ce247944b0406185ca14bc19c400b805200cc2428481009213d45218483081a14bc027800b0166017a005c0b3084a116c005801f096e21ba02fca7502da297a014c485002e00a42c2804e805300a400b84810906508c00b852f063e2d2a014c42909d6005c2408483081a12fc2b1955f23ca105c259861b0c464f449b783850b7a0254119846f03be03ec0144033890600fa010c131063a1fd419b4019915616ec174802100320ce4117805d1001)) (q (ReplayFast.packedGroup 1 0x3452084e3084a0ee424e928d108600440058a3d000a294436c803f000e006c51d8a4506461dea002c00914a60004523800d1482138c21283b9093a) (ReplayFast.packedGroup 0 0x3148600245298001148e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29747 : (runProg 6 (evenMask 217) (s29747,get4 s29747 0) p29747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z144 := (m.upC 3 0 [2, 7] (by decide))
  have Z148 := (m.upC 3 0 [1, 7] (by decide))
  have Z149 := (m.upC 3 0 [1, 11] (by decide))
  have Z150 := (m.upC 3 0 [1, 19] (by decide))
  have Z151 := (m.upC 3 0 [1, 35] (by decide))
  have Z152 := (m.upC 3 0 [7, 11] (by decide))
  have Z153 := (m.upC 3 0 [7, 19] (by decide))
  have Z154 := (m.upC 3 0 [7, 35] (by decide))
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
  have Z236 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z242 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z248 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z279 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z291 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z306 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z315 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z321 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z322 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z327 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z330 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z345 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z346 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z351 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z358 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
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
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z607 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z639 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z738 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z744 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z752 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z753 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z755 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z756 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z757 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1140 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1576 := (m.lowC 30 0 [31, 28, 26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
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
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2445 := (m.upC 46 1 [42, 38, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3064 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3910 := (m.poolC true [25] [1, 2] 0 1 (by decide))
  have Z3930 := (m.poolC true [38] [1, 2] 0 1 (by decide))
  have Z3980 := (m.poolC true [13, 21] [2] 0 1 (by decide))
  have Z3982 := (m.poolC true [13, 22] [1] 1 0 (by decide))
  have Z3984 := (m.poolC true [13, 22] [2] 0 1 (by decide))
  have Z3985 := (m.poolC true [13, 25] [1] 0 0 (by decide))
  have Z3986 := (m.poolC true [13, 25] [1] 1 0 (by decide))
  have Z3987 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z3988 := (m.poolC true [13, 25] [2] 0 1 (by decide))
  have Z3989 := (m.poolC true [13, 26] [1] 0 0 (by decide))
  have Z3992 := (m.poolC true [13, 26] [2] 0 1 (by decide))
  have Z3993 := (m.poolC true [13, 28] [1] 0 0 (by decide))
  have Z3994 := (m.poolC true [13, 28] [1] 1 0 (by decide))
  have Z3996 := (m.poolC true [13, 28] [2] 0 1 (by decide))
  have Z4002 := (m.poolC true [13, 37] [1] 1 0 (by decide))
  have Z4004 := (m.poolC true [13, 37] [2] 0 1 (by decide))
  have Z4005 := (m.poolC true [13, 38] [1] 0 0 (by decide))
  have Z4008 := (m.poolC true [13, 38] [2] 0 1 (by decide))
  have Z4009 := (m.poolC true [13, 41] [1] 0 0 (by decide))
  have Z4012 := (m.poolC true [13, 41] [2] 0 1 (by decide))
  have Z4016 := (m.poolC true [13, 42] [2] 0 1 (by decide))
  have Z4017 := (m.poolC true [13, 44] [1] 0 0 (by decide))
  have Z4024 := (m.poolC true [13, 47] [2] 0 1 (by decide))
  have Z4028 := (m.poolC true [13, 49] [2] 0 1 (by decide))
  have Z4030 := (m.poolC true [13, 50] [1] 1 0 (by decide))
  have Z4032 := (m.poolC true [13, 50] [2] 0 1 (by decide))
  have Z4040 := (m.poolC true [13, 59] [2] 0 1 (by decide))
  have Z4042 := (m.poolC true [13, 61] [1] 1 0 (by decide))
  have Z4044 := (m.poolC true [13, 61] [2] 0 1 (by decide))
  have Z4045 := (m.poolC true [13, 62] [1] 0 0 (by decide))
  have Z4046 := (m.poolC true [13, 62] [1] 1 0 (by decide))
  have Z4047 := (m.poolC true [13, 62] [2] 0 0 (by decide))
  have Z4125 := (m.poolC true [21, 25] [1] 0 0 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4129 := (m.poolC true [21, 26] [1] 0 0 (by decide))
  have Z4132 := (m.poolC true [21, 26] [2] 0 1 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4141 := (m.poolC true [21, 37] [1] 0 0 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4146 := (m.poolC true [21, 38] [1] 1 0 (by decide))
  have Z4149 := (m.poolC true [21, 41] [1] 0 0 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4153 := (m.poolC true [21, 42] [1] 0 0 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4157 := (m.poolC true [21, 44] [1] 0 0 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4164 := (m.poolC true [21, 47] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4189 := (m.poolC true [22, 25] [1] 0 0 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4192 := (m.poolC true [22, 25] [2] 0 1 (by decide))
  have Z4193 := (m.poolC true [22, 26] [1] 0 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4217 := (m.poolC true [22, 42] [1] 0 0 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4228 := (m.poolC true [22, 47] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4249 := (m.poolC true [22, 62] [1] 0 0 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [2] 0 1 (by decide))
  have Z4257 := (m.poolC true [25, 28] [1] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4265 := (m.poolC true [25, 37] [1] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 37] [2] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [1] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [2] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [1] 1 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [1] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4285 := (m.poolC true [25, 47] [1] 0 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [1] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 59] [1] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 59] [1] 1 0 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4325 := (m.poolC true [26, 38] [1] 0 0 (by decide))
  have Z4326 := (m.poolC true [26, 38] [1] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [2] 0 1 (by decide))
  have Z4333 := (m.poolC true [26, 42] [1] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4337 := (m.poolC true [26, 44] [1] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [2] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4358 := (m.poolC true [26, 59] [1] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4377 := (m.poolC true [28, 38] [1] 0 0 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4385 := (m.poolC true [28, 42] [1] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [2] 0 1 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 59] [2] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4469 := (m.poolC true [37, 38] [1] 0 0 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4477 := (m.poolC true [37, 42] [1] 0 0 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4486 := (m.poolC true [37, 47] [1] 1 0 (by decide))
  have Z4488 := (m.poolC true [37, 47] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4514 := (m.poolC true [38, 41] [1] 1 0 (by decide))
  have Z4517 := (m.poolC true [38, 42] [1] 0 0 (by decide))
  have Z4518 := (m.poolC true [38, 42] [1] 1 0 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4521 := (m.poolC true [38, 44] [1] 0 0 (by decide))
  have Z4522 := (m.poolC true [38, 44] [1] 1 0 (by decide))
  have Z4526 := (m.poolC true [38, 47] [1] 1 0 (by decide))
  have Z4528 := (m.poolC true [38, 47] [2] 0 1 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4542 := (m.poolC true [38, 59] [1] 1 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [1] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [1] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [2] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 59] [1] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [1] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4593 := (m.poolC true [42, 47] [1] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [1] 1 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 59] [1] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 59] [2] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [1] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4622 := (m.poolC true [44, 47] [1] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [2] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 59] [1] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [1] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [2] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [2] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [1] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [2] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [1] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [2] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 59] [1] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [1] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [1] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4751 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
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
  have Z4794 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [22, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [22, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [22, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [22, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [22, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 38, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 38, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 38, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [38, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [38, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [38, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [38, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [38, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [38, 49, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [38, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5923 := (m.poolC false [33] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5961 := (m.poolC false [5, 10] [48] 0 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5977 := (m.poolC false [5, 18] [48] 0 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5986 := (m.poolC false [5, 27] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6009 := (m.poolC false [5, 43] [48] 0 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6013 := (m.poolC false [5, 45] [48] 0 0 (by decide))
  have Z6014 := (m.poolC false [5, 45] [48] 1 0 (by decide))
  have Z6016 := (m.poolC false [5, 45] [60] 0 1 (by decide))
  have Z6017 := (m.poolC false [5, 46] [48] 0 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6020 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6034 := (m.poolC false [6, 10] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6052 := (m.poolC false [6, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6058 := (m.poolC false [6, 27] [48] 1 0 (by decide))
  have Z6066 := (m.poolC false [6, 30] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [6, 43] [48] 1 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [6, 45] [48] 1 0 (by decide))
  have Z6088 := (m.poolC false [6, 45] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6092 := (m.poolC false [6, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6096 := (m.poolC false [6, 51] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 27] [48] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [48] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 45] [60] 0 1 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 45] [48] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 45] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 27] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 45] [48] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6336 := (m.poolC false [15, 45] [60] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 27] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 45] [48] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 27] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 45] [48] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 27] [48] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 30] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 45] [60] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [27, 30] [48] 1 0 (by decide))
  have Z6502 := (m.poolC false [27, 33] [48] 1 0 (by decide))
  have Z6508 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [27, 43] [48] 1 0 (by decide))
  have Z6518 := (m.poolC false [27, 45] [48] 1 0 (by decide))
  have Z6520 := (m.poolC false [27, 45] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [27, 51] [48] 1 0 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6556 := (m.poolC false [29, 45] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [29, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 43] [48] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 45] [48] 0 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 45] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 45] [60] 0 1 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6673 := (m.poolC false [43, 45] [48] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [48] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [43, 46] [48] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 46] [60] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 51] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [5, 10, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [5, 30, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [6, 9, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [6, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [6, 18, 43] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [6, 30, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [6, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 45] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 45] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 27, 29] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 29, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 29, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 27, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 29, 30] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 45] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 27, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [27, 30, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [29, 30, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [29, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 45, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  intro h26 h46 h64 h78 h79 h86 h90 h95 h96 h104 h106 h120
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u15 := (R u79 Z705 79)
  have u32 := (R u96 Z1606 96)
  have u40 := (R u104 Z2030 104)
  have u53 := Z2719
  have u117 := Z2720
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s29747 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3799,(R Z6878 u46 46),(R u1 Z9 1)⟩,⟨Z942,Z4674,Z942,Z942⟩,⟨(R u104 Z2013 104),(R (R Z5328 u26 26) u90 90),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z5961,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩⟩,⟨⟨(R u1 Z180 1),(R Z4032 u78 78),(R Z7103 u46 46),(R u1 Z180 1)⟩,⟨Z1167,(R Z4840 u78 78),Z1167,Z1167⟩,⟨Z2273,(R (R Z5417 u26 26) u90 90),Z2273,Z2273⟩,⟨(R u64 Z3070 64),Z6186,(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4284 u26 26) u90 90),(R Z7365 u95 95),(R u65 Z430 65)⟩,⟨Z1472,(R (R (R Z5087 u26 26) u86 86) u90 90),Z1472,Z1472⟩,⟨(R u79 Z2440 79),Z5552,(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3355,Z6450,Z3355,Z3355⟩⟩,⟨⟨Z654,Z4490,(R Z7655 u95 95),Z654⟩,⟨Z1808,Z5219,Z1808,Z1808⟩,⟨(R u120 Z2703 120),Z5740,(R u120 Z2703 120),(R u120 Z2703 120)⟩,⟨Z3587,Z6704,Z3587,Z3587⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3854,Z6938,(R u65 Z30 65)⟩,⟨(R u4 Z982 4),(R (R (R (R Z4752 u26 26) u78 78) u86 86) u90 90),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨Z2083,(R (R Z5357 u26 26) u90 90),Z2083,Z2083⟩,⟨(R u121 Z2933 121),(R Z6013 u46 46),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z249,(R (R Z4149 u86 86) u106 106),Z7134,Z249⟩,⟨(R u120 (R u96 Z1226 96) 120),(R (R Z4863 u78 78) u106 106),(R u120 (R u96 Z1226 96) 120),(R u120 (R u96 Z1226 96) 120)⟩,⟨(R Z2319 u46 46),Z5456,(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨Z3105,Z6254,Z3105,Z3105⟩⟩,⟨⟨(R Z515 u15 15),(R (R Z4309 u26 26) u90 90),(R Z7444 u95 95),(R Z515 u15 15)⟩,⟨Z1564,(R (R Z5138 u86 86) u106 106),Z1564,Z1564⟩,⟨Z2484,Z5585,Z2484,Z2484⟩,⟨Z3425,(R Z6520 u46 46),Z3425,Z3425⟩⟩,⟨⟨(R u79 Z740 79),Z4542,(R Z7739 u95 95),(R u79 Z740 79)⟩,⟨(R u68 Z1854 68),Z5256,(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u53 Z2736 53),(R Z5772 u106 106),(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3649,(R Z6739 u95 95),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3884,(R Z7006 u95 95),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1018,(R (R (R Z4788 u26 26) u78 78) u90 90),Z1018,Z1018⟩,⟨Z2194,(R (R (R Z5375 u26 26) u90 90) u106 106),Z2194,Z2194⟩,⟨(R u57 Z2949 57),(R Z6066 u95 95),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u79 Z327 79),Z4193,(R Z7198 u46 46),(R u79 Z327 79)⟩,⟨Z1347,(R Z4888 u78 78),Z1347,Z1347⟩,⟨Z2382,Z5483,Z2382,Z2382⟩,⟨(R Z3208 u128 128),(R Z6333 u46 46),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨(R u4 Z557 4),Z4348,(R Z7492 u95 95),(R u4 Z557 4)⟩,⟨(R u65 Z1694 65),(R Z5166 u86 86),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5685,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3491,(R Z6584 u95 95),Z3491,Z3491⟩⟩,⟨⟨(R (R Z782 u15 15) u32 32),(R Z4586 u106 106),(R (R Z7792 u46 46) u95 95),(R (R Z782 u15 15) u32 32)⟩,⟨(R u117 Z1905 117),Z5277,(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2753,Z5801,Z2753,Z2753⟩,⟨Z3718,Z6777,Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u68 Z161 68),(R Z3989 u78 78),(R Z7064 u46 46),(R u68 Z161 68)⟩,⟨Z1093,(R Z4806 u78 78),Z1093,Z1093⟩,⟨Z2226,(R (R Z5395 u26 26) u90 90),Z2226,Z2226⟩,⟨(R u57 Z3014 57),Z6114,(R u57 Z3014 57),(R u57 Z3014 57)⟩⟩,⟨⟨(R u68 Z377 68),(R (R Z4254 u26 26) u90 90),Z7297,(R u68 Z377 68)⟩,⟨(R Z1419 u32 32),(R Z5066 u86 86),(R Z1419 u32 32),(R Z1419 u32 32)⟩,⟨Z2413,Z5521,Z2413,Z2413⟩,⟨(R u64 (R (R Z3286 u32 32) u56 56) 64),Z6394,(R u64 (R (R Z3286 u32 32) u56 56) 64),(R u64 (R (R Z3286 u32 32) u56 56) 64)⟩⟩,⟨⟨Z595,Z4399,Z7580,Z595⟩,⟨(R Z1762 u106 106),(R (R Z5199 u26 26) u90 90),(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨Z2649,(R Z5716 u106 106),Z2649,Z2649⟩,⟨Z3545,(R Z6640 u46 46),Z3545,Z3545⟩⟩,⟨⟨Z864,Z4624,Z864,Z864⟩,⟨(R u104 Z1965 104),Z5306,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨(R u53 Z2820 53),Z5836,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3754,Z6827,Z3754,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3805,Z6889,(R u1 Z15 1)⟩,⟨Z958,Z4689,Z958,Z958⟩,⟨(R u104 Z2061 104),(R (R Z5332 u26 26) u90 90),(R u104 Z2061 104),(R u104 Z2061 104)⟩,⟨(R u57 Z2917 57),Z5974,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z207 65),(R Z4045 u78 78),Z7113,(R u65 Z207 65)⟩,⟨(R Z1179 u95 95),(R Z4847 u78 78),(R Z1179 u95 95),(R Z1179 u95 95)⟩,⟨Z2278,Z5424,Z2278,Z2278⟩,⟨Z3086,Z6202,Z3086,Z3086⟩⟩,⟨⟨Z447,(R (R Z4288 u26 26) u90 90),(R Z7392 u46 46),Z447⟩,⟨(R Z1495 u95 95),(R Z5099 u86 86),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨(R u79 Z2445 79),Z5559,(R u79 Z2445 79),(R u79 Z2445 79)⟩,⟨Z3376,Z6466,Z3376,Z3376⟩⟩,⟨⟨Z660,Z4509,(R Z7682 u46 46),Z660⟩,⟨Z1816,Z5224,Z1816,Z1816⟩,⟨Z2707,Z5751,Z2707,Z2707⟩,⟨Z3594,Z6719,Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3868,Z6949,(R u65 Z34 65)⟩,⟨(R u4 Z989 4),(R (R Z4760 u78 78) u86 86),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨(R u121 Z2121 121),(R (R Z5362 u26 26) u90 90),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u121 Z2937 121),Z6018,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z277 u86 86),(R Z4157 u86 86),(R Z7142 u95 95),(R Z277 u86 86)⟩,⟨(R u57 Z1250 57),(R Z4868 u78 78),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2323,Z5463,Z2323,Z2323⟩,⟨(R u57 (R u53 Z3123 53) 57),(R Z6280 u46 46),(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩⟩,⟨⟨(R u79 Z525 79),Z4316,(R Z7453 u95 95),(R u79 Z525 79)⟩,⟨(R (R Z1576 u15 15) u32 32),(R Z5146 u86 86),(R (R Z1576 u15 15) u32 32),(R (R Z1576 u15 15) u32 32)⟩,⟨(R u104 Z2491 104),Z5655,(R u104 Z2491 104),(R u104 Z2491 104)⟩,⟨Z3445,Z6540,Z3445,Z3445⟩⟩,⟨⟨(R u79 Z749 79),Z4552,(R Z7763 u46 46),(R u79 Z749 79)⟩,⟨(R u104 (R u68 Z1862 68) 104),Z5260,(R u104 (R u68 Z1862 68) 104),(R u104 (R u68 Z1862 68) 104)⟩,⟨(R u117 Z2740 117),(R Z5778 u106 106),(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3675,Z6746,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3889,Z7040,(R u68 (R u65 Z118 65) 68)⟩,⟨(R u53 Z1038 53),(R (R (R Z4792 u26 26) u78 78) u90 90),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2210,(R (R (R Z5380 u26 26) u90 90) u106 106),Z2210,Z2210⟩,⟨(R u121 Z2973 121),Z6076,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u4 Z339 4),Z4217,Z7235,(R u4 Z339 4)⟩,⟨Z1363,(R Z4895 u78 78),Z1363,Z1363⟩,⟨(R (R Z2397 u78 78) u106 106),Z5489,(R (R Z2397 u78 78) u106 106),(R (R Z2397 u78 78) u106 106)⟩,⟨(R u64 Z3220 64),Z6340,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R u4 Z564 4),Z4362,(R Z7522 u95 95),(R u4 Z564 4)⟩,⟨Z1712,(R Z5177 u86 86),Z1712,Z1712⟩,⟨Z2581,Z5696,Z2581,Z2581⟩,⟨Z3501,(R Z6592 u95 95),Z3501,Z3501⟩⟩,⟨⟨(R u96 (R u79 Z792 79) 96),Z4592,Z7830,(R u96 (R u79 Z792 79) 96)⟩,⟨(R u117 Z1917 117),Z5284,(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z5808,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3725,Z6783,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u68 Z165 68),(R Z3996 u78 78),Z7070,(R u68 Z165 68)⟩,⟨Z1129,(R Z4811 u78 78),Z1129,Z1129⟩,⟨Z2238,(R (R Z5400 u26 26) u90 90),Z2238,Z2238⟩,⟨(R u121 Z3028 121),(R Z6134 u95 95),(R u121 Z3028 121),(R u121 Z3028 121)⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4260 u26 26) u90 90),Z7304,(R u1 Z389 1)⟩,⟨(R u96 Z1427 96),(R (R (R Z5073 u26 26) u86 86) u90 90),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R Z2424 u15 15),Z5531,(R Z2424 u15 15),(R Z2424 u15 15)⟩,⟨Z3319,Z6412,Z3319,Z3319⟩⟩,⟨⟨Z609,Z4412,(R Z7593 u46 46),Z609⟩,⟨Z1776,(R (R Z5203 u26 26) u90 90),Z1776,Z1776⟩,⟨Z2662,Z5720,Z2662,Z2662⟩,⟨Z3550,(R Z6673 u46 46),Z3550,Z3550⟩⟩,⟨⟨Z887,Z4638,Z887,Z887⟩,⟨Z1990,(R (R Z5313 u26 26) u90 90),Z1990,Z1990⟩,⟨(R u120 (R u117 Z2834 117) 120),Z5845,(R u120 (R u117 Z2834 117) 120),(R u120 (R u117 Z2834 117) 120)⟩,⟨Z3762,(R Z6844 u46 46),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3823,Z6904,(R u65 Z22 65)⟩,⟨Z967,Z4702,Z967,Z967⟩,⟨(R u104 Z2067 104),(R (R Z5337 u26 26) u90 90),(R u104 Z2067 104),(R u104 Z2067 104)⟩,⟨(R u57 Z2922 57),Z5986,(R u57 Z2922 57),(R u57 Z2922 57)⟩⟩,⟨⟨(R u65 Z214 65),(R (R (R Z4126 u26 26) u86 86) u90 90),(R Z7119 u95 95),(R u65 Z214 65)⟩,⟨Z1185,(R Z4851 u78 78),Z1185,Z1185⟩,⟨(R Z2290 u106 106),(R Z5444 u106 106),(R Z2290 u106 106),(R Z2290 u106 106)⟩,⟨Z3094,(R Z6218 u46 46),Z3094,Z3094⟩⟩,⟨⟨(R Z464 u26 26),(R (R Z4293 u26 26) u90 90),Z7411,(R Z464 u26 26)⟩,⟨(R Z1499 u95 95),(R Z5107 u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨Z2454,Z5566,Z2454,Z2454⟩,⟨Z3388,(R Z6480 u46 46),Z3388,Z3388⟩⟩,⟨⟨Z669,Z4517,(R Z7700 u95 95),Z669⟩,⟨(R u4 Z1827 4),Z5229,(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2722 53),(R Z5758 u106 106),(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3613,(R Z6727 u46 46),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),Z3876,Z6966,(R u4 (R u1 Z39 1) 4)⟩,⟨(R u68 Z1004 68),(R (R Z4766 u78 78) u86 86),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R u121 Z2128 121),(R (R Z5366 u26 26) u90 90),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2941 121),Z6034,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z291,(R Z4170 u86 86),Z7164,Z291⟩,⟨(R u121 Z1274 121),(R Z4874 u78 78),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2334,(R Z5472 u106 106),Z2334,Z2334⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6302,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩⟩,⟨⟨Z535,(R Z4332 u106 106),(R Z7459 u95 95),Z535⟩,⟨(R u96 Z1649 96),(R (R Z5154 u86 86) u106 106),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R Z2503 u128 128),(R Z5669 u106 106),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3456,(R Z6556 u46 46),Z3456,Z3456⟩⟩,⟨⟨(R (R u79 Z755 79) u95 95),(R Z4558 u106 106),(R (R Z7772 u46 46) u95 95),(R (R u79 Z755 79) u95 95)⟩,⟨(R u53 Z1874 53),Z5267,(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2744 117),(R Z5787 u106 106),(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3683,Z6766,Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u4 Z150 4),Z3930,(R Z7049 u46 46),(R u4 Z150 4)⟩,⟨(R u117 Z1064 117),(R (R (R Z4797 u26 26) u78 78) u90 90),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z2216,(R (R Z5384 u26 26) u90 90),Z2216,Z2216⟩,⟨(R u57 Z3000 57),(R Z6088 u46 46),(R u57 Z3000 57),(R u57 Z3000 57)⟩⟩,⟨⟨(R u4 Z351 4),Z4230,(R Z7257 u95 95),(R u4 Z351 4)⟩,⟨(R Z1388 u95 95),(R Z4902 u78 78),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2401,Z5497,Z2401,Z2401⟩,⟨(R (R Z3259 u95 95) u128 128),Z6358,(R (R Z3259 u95 95) u128 128),(R (R Z3259 u95 95) u128 128)⟩⟩,⟨⟨(R u68 Z580 68),Z4377,(R Z7536 u95 95),(R u68 Z580 68)⟩,⟨Z1729,(R Z5190 u86 86),Z1729,Z1729⟩,⟨Z2608,Z5707,Z2608,Z2608⟩,⟨Z3528,Z6610,Z3528,Z3528⟩⟩,⟨⟨(R u1 Z814 1),Z4600,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1947 u40 40),Z5292,(R Z1947 u40 40),(R Z1947 u40 40)⟩,⟨(R u120 (R u117 Z2781 117) 120),Z5815,(R u120 (R u117 Z2781 117) 120),(R u120 (R u117 Z2781 117) 120)⟩,⟨Z3732,Z6790,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u68 Z169 68),(R Z4008 u78 78),Z7077,(R u68 Z169 68)⟩,⟨Z1140,(R (R Z4816 u78 78) u106 106),Z1140,Z1140⟩,⟨Z2242,(R (R Z5405 u26 26) u90 90),Z2242,Z2242⟩,⟨(R u121 Z3038 121),Z6150,(R u121 Z3038 121),(R u121 Z3038 121)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4270 u26 26) u90 90),Z7333,(R u1 Z398 1)⟩,⟨(R Z1444 u90 90),(R (R (R (R Z5078 u26 26) u86 86) u90 90) u106 106),(R Z1444 u90 90),(R Z1444 u90 90)⟩,⟨(R u79 Z2431 79),Z5539,(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3331,Z6422,Z3331,Z3331⟩⟩,⟨⟨(R Z625 u15 15),Z4469,(R Z7602 u95 95),(R Z625 u15 15)⟩,⟨Z1789,Z5210,Z1789,Z1789⟩,⟨Z2668,Z5725,Z2668,Z2668⟩,⟨Z3577,Z6678,Z3577,Z3577⟩⟩,⟨⟨(R Z913 u86 86),Z4648,(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R Z2001 u40 40),(R (R Z5318 u26 26) u90 90),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u117 Z2844 117),Z5855,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3780,(R (R Z6852 u46 46) u95 95),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3837,(R Z6928 u46 46),(R u65 Z26 65)⟩,⟨(R u4 Z973 4),Z4726,(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u120 (R u104 Z2072 104) 120),(R (R (R Z5353 u26 26) u90 90) u106 106),(R u120 (R u104 Z2072 104) 120),(R u120 (R u104 Z2072 104) 120)⟩,⟨(R u57 Z2929 57),Z6000,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z228,(R Z4134 u86 86),Z7126,Z228⟩,⟨(R (R Z1208 u32 32) u56 56),(R Z4858 u78 78),(R (R Z1208 u32 32) u56 56),(R (R Z1208 u32 32) u56 56)⟩,⟨(R Z2294 u106 106),Z5452,(R Z2294 u106 106),(R Z2294 u106 106)⟩,⟨(R Z3101 u128 128),Z6226,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),(R (R Z4302 u26 26) u90 90),Z7429,(R (R (R Z491 u78 78) u90 90) u106 106)⟩,⟨Z1510,(R Z5129 u86 86),Z1510,Z1510⟩,⟨(R u64 Z2473 64),Z5574,(R u64 Z2473 64),(R u64 Z2473 64)⟩,⟨Z3417,Z6502,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z733 79),Z4522,Z7730,(R u79 Z733 79)⟩,⟨(R u4 Z1838 4),Z5247,(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u53 Z2729 53),(R Z5766 u106 106),(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3641,Z6735,Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3880,Z6980,(R u68 (R u65 Z65 65) 68)⟩,⟨(R u68 Z1012 68),(R Z4783 u78 78),(R u68 Z1012 68),(R u68 Z1012 68)⟩,⟨(R Z2159 u46 46),(R (R Z5371 u26 26) u90 90),(R Z2159 u46 46),(R Z2159 u46 46)⟩,⟨(R u121 Z2945 121),Z6050,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u79 Z315 79),(R Z4188 u86 86),Z7173,(R u79 Z315 79)⟩,⟨(R u121 Z1280 121),(R Z4881 u78 78),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2346,Z5478,Z2346,Z2346⟩,⟨Z3204,(R Z6316 u95 95),Z3204,Z3204⟩⟩,⟨⟨(R u4 Z548 4),Z4337,(R Z7479 u46 46),(R u4 Z548 4)⟩,⟨(R (R u96 (R Z1657 u95 95) 96) u128 128),(R Z5162 u86 86),(R (R u96 (R Z1657 u95 95) 96) u128 128),(R (R u96 (R Z1657 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2524 53) 57),Z5675,(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3472,(R Z6570 u95 95),Z3472,Z3472⟩⟩,⟨⟨Z773,(R Z4570 u106 106),(R (R Z7787 u46 46) u95 95),Z773⟩,⟨(R u53 Z1885 53),(R Z5271 u106 106),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2749 117),Z5795,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3710,(R Z6770 u95 95),Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u4 Z154 4),(R (R (R Z3985 u26 26) u78 78) u90 90),Z7057,(R u4 Z154 4)⟩,⟨(R Z1070 u86 86),(R Z4802 u78 78),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2221,(R (R Z5390 u26 26) u90 90),Z2221,Z2221⟩,⟨(R u57 Z3010 57),Z6096,(R u57 Z3010 57),(R u57 Z3010 57)⟩⟩,⟨⟨(R u104 (R u68 Z367 68) 104),Z4248,Z7273,(R u104 (R u68 Z367 68) 104)⟩,⟨(R Z1392 u95 95),(R Z5059 u86 86),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2406,Z5502,Z2406,Z2406⟩,⟨(R u64 Z3265 64),Z6374,(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩,⟨⟨(R u68 Z587 68),Z4386,(R Z7574 u46 46),(R u68 Z587 68)⟩,⟨Z1744,(R (R Z5194 u26 26) u90 90),Z1744,Z1744⟩,⟨Z2634,(R Z5711 u106 106),Z2634,Z2634⟩,⟨Z3538,Z6620,Z3538,Z3538⟩⟩,⟨⟨(R u65 Z845 65),Z4616,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u104 Z1952 104),Z5301,(R u104 Z1952 104),(R u104 Z1952 104)⟩,⟨(R u117 Z2787 117),Z5822,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3738,Z6819,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u68 Z173 68),(R Z4017 u78 78),(R Z7086 u95 95),(R u68 Z173 68)⟩,⟨Z1155,(R Z4823 u78 78),Z1155,Z1155⟩,⟨Z2254,(R (R Z5410 u26 26) u90 90),Z2254,Z2254⟩,⟨Z3052,Z6174,Z3052,Z3052⟩⟩,⟨⟨(R u65 Z421 65),(R (R (R Z4276 u26 26) u90 90) u106 106),(R Z7353 u95 95),(R u65 Z421 65)⟩,⟨Z1458,(R (R (R Z5082 u26 26) u86 86) u90 90),Z1458,Z1458⟩,⟨(R u79 Z2436 79),(R Z5543 u106 106),(R u79 Z2436 79),(R u79 Z2436 79)⟩,⟨Z3341,(R Z6434 u46 46),Z3341,Z3341⟩⟩,⟨⟨(R u79 Z640 79),Z4478,(R Z7639 u46 46),(R u79 Z640 79)⟩,⟨Z1799,Z5214,Z1799,Z1799⟩,⟨Z2694,Z5731,Z2694,Z2694⟩,⟨Z3582,(R Z6689 u46 46),Z3582,Z3582⟩⟩,⟨⟨Z917,Z4666,Z917,Z917⟩,⟨(R u104 Z2007 104),(R (R Z5322 u26 26) u90 90),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u117 Z2848 117),Z5868,(R u117 Z2848 117),(R u117 Z2848 117)⟩,⟨Z3787,(R Z6859 u46 46),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3800,(R Z6879 u46 46),(R u1 Z12 1)⟩,⟨Z950,Z4676,Z950,Z950⟩,⟨Z2029,(R (R Z5329 u26 26) u90 90),Z2029,Z2029⟩,⟨(R u120 (R u104 Z2904 104) 120),Z5962,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩⟩,⟨⟨(R u1 Z186 1),(R Z4040 u78 78),Z7104,(R u1 Z186 1)⟩,⟨(R Z1176 u95 95),(R Z4842 u78 78),(R Z1176 u95 95),(R Z1176 u95 95)⟩,⟨Z2274,Z5420,Z2274,Z2274⟩,⟨(R u64 Z3071 64),Z6188,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4285 u26 26) u90 90),(R (R Z7366 u46 46) u95 95),(R u65 Z431 65)⟩,⟨Z1473,(R Z5088 u86 86),Z1473,Z1473⟩,⟨Z2441,Z5556,Z2441,Z2441⟩,⟨Z3357,(R Z6458 u95 95),Z3357,Z3357⟩⟩,⟨⟨Z655,Z4494,(R (R Z7656 u46 46) u95 95),Z655⟩,⟨Z1813,Z5220,Z1813,Z1813⟩,⟨(R u120 Z2704 120),Z5741,(R u120 Z2704 120),(R u120 Z2704 120)⟩,⟨Z3589,Z6716,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3860,Z6941,(R u65 Z31 65)⟩,⟨(R u4 Z984 4),(R (R Z4753 u78 78) u86 86),(R u4 Z984 4),(R u4 Z984 4)⟩,⟨(R u57 Z2086 57),(R (R Z5358 u26 26) u90 90),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z2934 121),(R Z6014 u46 46),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z250,(R (R Z4150 u86 86) u106 106),(R Z7137 u95 95),Z250⟩,⟨(R u120 (R u96 Z1228 96) 120),(R (R Z4865 u78 78) u106 106),(R u120 (R u96 Z1228 96) 120),(R u120 (R u96 Z1228 96) 120)⟩,⟨(R Z2320 u46 46),Z5457,(R Z2320 u46 46),(R Z2320 u46 46)⟩,⟨(R u57 (R u53 Z3110 53) 57),(R Z6260 u95 95),(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩⟩,⟨⟨Z517,(R (R Z4310 u26 26) u90 90),Z7448,Z517⟩,⟨Z1566,(R Z5139 u86 86),Z1566,Z1566⟩,⟨(R u104 Z2485 104),Z5586,(R u104 Z2485 104),(R u104 Z2485 104)⟩,⟨Z3427,Z6524,Z3427,Z3427⟩⟩,⟨⟨(R u79 Z742 79),Z4546,(R Z7744 u46 46),(R u79 Z742 79)⟩,⟨(R u104 (R u68 Z1857 68) 104),Z5257,(R u104 (R u68 Z1857 68) 104),(R u104 (R u68 Z1857 68) 104)⟩,⟨(R u117 Z2737 117),(R Z5773 u106 106),(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3651,Z6743,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3885,(R Z7007 u95 95),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1023,(R (R (R (R Z4789 u26 26) u78 78) u90 90) u106 106),Z1023,Z1023⟩,⟨Z2196,(R (R (R Z5376 u26 26) u90 90) u106 106),Z2196,Z2196⟩,⟨(R u57 Z2951 57),(R Z6068 u95 95),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z330,Z4196,Z7217,Z330⟩,⟨Z1349,(R Z4891 u78 78),Z1349,Z1349⟩,⟨Z2388,Z5486,Z2388,Z2388⟩,⟨Z3211,(R Z6334 u46 46),Z3211,Z3211⟩⟩,⟨⟨(R u4 Z560 4),Z4350,(R Z7503 u95 95),(R u4 Z560 4)⟩,⟨(R u65 Z1698 65),(R Z5169 u86 86),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5691,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3495,(R (R Z6585 u46 46) u95 95),Z3495,Z3495⟩⟩,⟨⟨(R (R Z783 u15 15) u32 32),(R Z4588 u106 106),(R Z7794 u95 95),(R (R Z783 u15 15) u32 32)⟩,⟨(R u117 Z1907 117),Z5278,(R u117 Z1907 117),(R u117 Z1907 117)⟩,⟨(R u53 Z2758 53),Z5802,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3719,Z6780,Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u68 Z162 68),(R Z3992 u78 78),Z7065,(R u68 Z162 68)⟩,⟨Z1098,(R Z4807 u78 78),Z1098,Z1098⟩,⟨Z2233,(R (R Z5396 u26 26) u90 90),Z2233,Z2233⟩,⟨(R u57 Z3015 57),Z6122,(R u57 Z3015 57),(R u57 Z3015 57)⟩⟩,⟨⟨(R u104 (R u68 Z378 68) 104),(R (R Z4256 u26 26) u90 90),(R Z7298 u95 95),(R u104 (R u68 Z378 68) 104)⟩,⟨(R (R Z1420 u26 26) u32 32),(R Z5070 u86 86),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2415,Z5525,Z2415,Z2415⟩,⟨(R u64 (R (R Z3288 u32 32) u56 56) 64),Z6404,(R u64 (R (R Z3288 u32 32) u56 56) 64),(R u64 (R (R Z3288 u32 32) u56 56) 64)⟩⟩,⟨⟨Z599,Z4400,Z7583,Z599⟩,⟨(R Z1763 u106 106),(R (R Z5200 u26 26) u90 90),(R Z1763 u106 106),(R Z1763 u106 106)⟩,⟨Z2658,Z5717,Z2658,Z2658⟩,⟨Z3546,Z6642,Z3546,Z3546⟩⟩,⟨⟨Z871,Z4626,Z871,Z871⟩,⟨(R u104 Z1966 104),Z5310,(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨(R u53 Z2821 53),Z5837,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3756,(R Z6835 u46 46),Z3756,Z3756⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3806,(R Z6892 u95 95),(R u1 Z18 1)⟩,⟨Z961,Z4690,Z961,Z961⟩,⟨(R u120 (R u104 Z2062 104) 120),(R (R Z5333 u26 26) u90 90),(R u120 (R u104 Z2062 104) 120),(R u120 (R u104 Z2062 104) 120)⟩,⟨(R u57 Z2918 57),Z5977,(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u65 Z208 65),(R Z4046 u78 78),(R Z7114 u46 46),(R u65 Z208 65)⟩,⟨(R Z1180 u95 95),(R Z4848 u78 78),(R Z1180 u95 95),(R Z1180 u95 95)⟩,⟨Z2285,Z5428,Z2285,Z2285⟩,⟨Z3087,Z6206,Z3087,Z3087⟩⟩,⟨⟨Z453,(R (R Z4289 u26 26) u90 90),(R Z7393 u46 46),Z453⟩,⟨(R Z1496 u95 95),(R Z5100 u86 86),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u79 Z2446 79),Z5563,(R u79 Z2446 79),(R u79 Z2446 79)⟩,⟨Z3382,Z6468,Z3382,Z3382⟩⟩,⟨⟨Z663,Z4510,(R Z7688 u95 95),Z663⟩,⟨Z1817,Z5226,Z1817,Z1817⟩,⟨(R u120 Z2709 120),Z5752,(R u120 Z2709 120),(R u120 Z2709 120)⟩,⟨Z3595,Z6721,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),Z3873,(R Z6950 u95 95),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u4 Z990 4),(R (R Z4761 u78 78) u86 86),(R u4 Z990 4),(R u4 Z990 4)⟩,⟨(R u121 Z2123 121),(R (R (R Z5363 u26 26) u90 90) u106 106),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2938 121),Z6020,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R (R Z279 u78 78) u86 86),(R Z4158 u86 86),(R Z7143 u95 95),(R (R Z279 u78 78) u86 86)⟩,⟨(R u57 Z1253 57),(R Z4869 u78 78),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2325,(R Z5464 u106 106),Z2325,Z2325⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6284,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩⟩,⟨⟨(R u79 Z526 79),Z4325,(R Z7456 u95 95),(R u79 Z526 79)⟩,⟨(R u96 Z1643 96),(R Z5147 u86 86),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨Z2493,Z5660,Z2493,Z2493⟩,⟨Z3446,Z6544,Z3446,Z3446⟩⟩,⟨⟨(R (R u79 Z752 79) u95 95),(R Z4554 u106 106),(R Z7764 u46 46),(R (R u79 Z752 79) u95 95)⟩,⟨(R u104 (R u68 Z1863 68) 104),Z5261,(R u104 (R u68 Z1863 68) 104),(R u104 (R u68 Z1863 68) 104)⟩,⟨(R u117 Z2741 117),(R Z5781 u106 106),(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3677,Z6749,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u4 Z144 4),Z3890,Z7042,(R u4 Z144 4)⟩,⟨(R u53 Z1041 53),(R (R (R Z4793 u26 26) u78 78) u90 90),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2212,(R (R (R Z5381 u26 26) u90 90) u106 106),Z2212,Z2212⟩,⟨(R u121 Z2974 121),Z6082,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u4 Z340 4),Z4220,Z7238,(R u4 Z340 4)⟩,⟨Z1364,(R Z4896 u78 78),Z1364,Z1364⟩,⟨(R Z2398 u78 78),Z5492,(R Z2398 u78 78),(R Z2398 u78 78)⟩,⟨(R u64 Z3221 64),Z6342,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u4 Z566 4),Z4364,(R Z7527 u46 46),(R u4 Z566 4)⟩,⟨Z1720,(R Z5181 u86 86),Z1720,Z1720⟩,⟨Z2582,Z5697,Z2582,Z2582⟩,⟨Z3503,(R Z6594 u95 95),Z3503,Z3503⟩⟩,⟨⟨(R u96 (R u79 Z794 79) 96),Z4593,(R Z7843 u46 46),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1924,Z5285,Z1924,Z1924⟩,⟨(R u53 Z2762 53),Z5809,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3727,(R Z6784 u95 95),Z3727,Z3727⟩⟩⟩,⟨⟨⟨(R u68 Z166 68),(R Z4002 u78 78),Z7071,(R u68 Z166 68)⟩,⟨Z1134,(R Z4812 u78 78),Z1134,Z1134⟩,⟨Z2239,(R (R Z5401 u26 26) u90 90),Z2239,Z2239⟩,⟨(R u121 Z3029 121),(R Z6136 u95 95),(R u121 Z3029 121),(R u121 Z3029 121)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4265 u26 26) u90 90),Z7305,(R u1 Z392 1)⟩,⟨Z1429,(R (R (R Z5074 u26 26) u86 86) u90 90),Z1429,Z1429⟩,⟨Z2428,Z5533,Z2428,Z2428⟩,⟨Z3323,(R Z6414 u95 95),Z3323,Z3323⟩⟩,⟨⟨Z618,Z4414,(R Z7597 u95 95),Z618⟩,⟨Z1782,(R (R Z5205 u26 26) u90 90),Z1782,Z1782⟩,⟨Z2663,Z5722,Z2663,Z2663⟩,⟨Z3560,(R Z6674 u46 46),Z3560,Z3560⟩⟩,⟨⟨(R Z888 u26 26),Z4642,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z1992,(R (R Z5315 u26 26) u90 90),Z1992,Z1992⟩,⟨(R u120 (R u117 Z2835 117) 120),Z5846,(R u120 (R u117 Z2835 117) 120),(R u120 (R u117 Z2835 117) 120)⟩,⟨Z3763,Z6845,Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3830,Z6910,(R u65 Z23 65)⟩,⟨Z968,Z4706,Z968,Z968⟩,⟨(R u120 (R u104 Z2068 104) 120),(R (R Z5338 u26 26) u90 90),(R u120 (R u104 Z2068 104) 120),(R u120 (R u104 Z2068 104) 120)⟩,⟨(R u57 Z2926 57),Z5990,(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u65 Z218 65),(R (R (R Z4128 u26 26) u86 86) u90 90),Z7123,(R u65 Z218 65)⟩,⟨(R Z1203 u32 32),(R Z4852 u78 78),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨(R Z2291 u106 106),Z5445,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3098,(R Z6220 u46 46),Z3098,Z3098⟩⟩,⟨⟨(R Z466 u26 26),(R (R Z4294 u26 26) u90 90),(R Z7414 u95 95),(R Z466 u26 26)⟩,⟨Z1500,(R Z5112 u86 86),Z1500,Z1500⟩,⟨(R u64 Z2460 64),Z5567,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3399,Z6482,Z3399,Z3399⟩⟩,⟨⟨(R Z676 u46 46),Z4518,(R (R Z7701 u46 46) u95 95),(R Z676 u46 46)⟩,⟨(R u4 Z1828 4),Z5232,(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2724 53),(R Z5759 u106 106),(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3620,Z6732,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3877,(R Z6967 u46 46),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u68 Z1006 68),(R (R Z4767 u78 78) u86 86),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨Z2145,(R (R Z5367 u26 26) u90 90),Z2145,Z2145⟩,⟨(R u121 Z2942 121),Z6036,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z302 u15 15),(R Z4182 u86 86),Z7165,(R Z302 u15 15)⟩,⟨(R u121 Z1276 121),(R Z4875 u78 78),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2342,Z5473,Z2342,Z2342⟩,⟨Z3158,Z6306,Z3158,Z3158⟩⟩,⟨⟨(R u79 Z538 79),Z4333,Z7469,(R u79 Z538 79)⟩,⟨(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z5155 u86 86) u106 106),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R u96 (R Z1654 u95 95) 96) u128 128)⟩,⟨Z2507,(R Z5670 u106 106),Z2507,Z2507⟩,⟨Z3469,Z6560,Z3469,Z3469⟩⟩,⟨⟨(R (R u79 Z756 79) u95 95),(R Z4562 u106 106),(R Z7773 u95 95),(R (R u79 Z756 79) u95 95)⟩,⟨(R u53 Z1877 53),(R Z5268 u106 106),(R u53 Z1877 53),(R u53 Z1877 53)⟩,⟨(R u117 Z2745 117),Z5789,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3684,Z6767,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u4 Z151 4),(R (R Z3980 u78 78) u86 86),Z7053,(R u4 Z151 4)⟩,⟨(R u117 Z1065 117),(R (R (R Z4798 u26 26) u78 78) u90 90),(R u117 Z1065 117),(R u117 Z1065 117)⟩,⟨Z2217,(R (R Z5387 u26 26) u90 90),Z2217,Z2217⟩,⟨(R u57 Z3001 57),Z6090,(R u57 Z3001 57),(R u57 Z3001 57)⟩⟩,⟨⟨(R Z358 u40 40),Z4232,(R Z7260 u95 95),(R Z358 u40 40)⟩,⟨(R Z1389 u95 95),(R Z4903 u78 78),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2402,Z5498,Z2402,Z2402⟩,⟨(R (R Z3260 u95 95) u128 128),Z6364,(R (R Z3260 u95 95) u128 128),(R (R Z3260 u95 95) u128 128)⟩⟩,⟨⟨(R u68 Z581 68),Z4378,(R Z7537 u95 95),(R u68 Z581 68)⟩,⟨Z1734,(R Z5191 u86 86),Z1734,Z1734⟩,⟨Z2611,(R Z5708 u106 106),Z2611,Z2611⟩,⟨Z3530,(R Z6614 u46 46),Z3530,Z3530⟩⟩,⟨⟨(R u1 Z828 1),Z4610,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R (R Z1948 u40 40) u46 46),Z5296,(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u120 (R u117 Z2782 117) 120),Z5816,(R u120 (R u117 Z2782 117) 120),(R u120 (R u117 Z2782 117) 120)⟩,⟨Z3733,Z6791,Z3733,Z3733⟩⟩⟩,⟨⟨⟨(R u68 Z170 68),(R (R Z4009 u78 78) u106 106),(R Z7078 u46 46),(R u68 Z170 68)⟩,⟨Z1146,(R Z4817 u78 78),Z1146,Z1146⟩,⟨Z2243,(R (R Z5406 u26 26) u90 90),Z2243,Z2243⟩,⟨(R u121 Z3039 121),(R Z6154 u46 46),(R u121 Z3039 121),(R u121 Z3039 121)⟩⟩,⟨⟨(R u1 Z401 1),(R (R (R Z4273 u26 26) u90 90) u106 106),(R Z7334 u95 95),(R u1 Z401 1)⟩,⟨Z1447,(R (R (R Z5079 u26 26) u86 86) u90 90),Z1447,Z1447⟩,⟨Z2432,Z5540,Z2432,Z2432⟩,⟨Z3333,Z6424,Z3333,Z3333⟩⟩,⟨⟨(R u79 Z637 79),Z4470,(R Z7603 u95 95),(R u79 Z637 79)⟩,⟨Z1793,Z5211,Z1793,Z1793⟩,⟨Z2680,Z5727,Z2680,Z2680⟩,⟨Z3578,Z6679,Z3578,Z3578⟩⟩,⟨⟨(R Z914 u90 90),Z4650,(R Z914 u90 90),(R Z914 u90 90)⟩,⟨(R Z2002 u40 40),(R (R Z5319 u26 26) u90 90),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u117 Z2845 117),Z5862,(R u117 Z2845 117),(R u117 Z2845 117)⟩,⟨Z3782,(R Z6853 u95 95),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3839,Z6932,(R u65 Z27 65)⟩,⟨(R u4 Z976 4),Z4730,(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u120 (R u104 Z2073 104) 120),(R (R Z5354 u26 26) u90 90),(R u120 (R u104 Z2073 104) 120),(R u120 (R u104 Z2073 104) 120)⟩,⟨(R u121 Z2930 121),Z6002,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z236,(R Z4141 u86 86),(R Z7128 u95 95),Z236⟩,⟨(R u96 Z1213 96),(R (R Z4859 u78 78) u106 106),(R u96 Z1213 96),(R u96 Z1213 96)⟩,⟨Z2295,Z5453,Z2295,Z2295⟩,⟨Z3102,Z6234,Z3102,Z3102⟩⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),(R (R Z4305 u26 26) u90 90),(R Z7430 u46 46),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,⟨Z1520,(R Z5130 u86 86),Z1520,Z1520⟩,⟨(R (R Z2476 u40 40) u46 46),Z5575,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3418,Z6508,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z735 79),Z4526,(R Z7733 u95 95),(R u79 Z735 79)⟩,⟨(R u68 Z1848 68),(R Z5248 u106 106),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u53 Z2731 53),(R Z5767 u106 106),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3642,Z6736,Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3881,(R Z6997 u46 46),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u68 Z1013 68),(R (R (R Z4784 u26 26) u78 78) u90 90),(R u68 Z1013 68),(R u68 Z1013 68)⟩,⟨Z2160,(R (R Z5372 u26 26) u90 90),Z2160,Z2160⟩,⟨Z2946,Z6052,Z2946,Z2946⟩⟩,⟨⟨(R u79 Z316 79),(R (R Z4189 u26 26) u90 90),(R Z7184 u46 46),(R u79 Z316 79)⟩,⟨(R Z1282 u90 90),(R Z4882 u78 78),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2347,Z5479,Z2347,Z2347⟩,⟨(R Z3205 u128 128),Z6318,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨(R u4 Z551 4),Z4340,(R Z7483 u46 46),(R u4 Z551 4)⟩,⟨(R (R u96 Z1658 96) u128 128),(R Z5163 u86 86),(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u57 (R u53 Z2525 53) 57),Z5677,(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3473,(R Z6576 u95 95),Z3473,Z3473⟩⟩,⟨⟨(R (R Z779 u15 15) u32 32),(R Z4578 u106 106),(R Z7788 u95 95),(R (R Z779 u15 15) u32 32)⟩,⟨(R u53 Z1891 53),(R Z5272 u106 106),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨(R u117 Z2750 117),Z5796,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3712,Z6774,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u4 Z158 4),(R (R (R Z3986 u26 26) u78 78) u90 90),Z7058,(R u4 Z158 4)⟩,⟨Z1087,(R (R Z4803 u78 78) u106 106),Z1087,Z1087⟩,⟨Z2222,(R (R Z5391 u26 26) u90 90),Z2222,Z2222⟩,⟨(R u57 Z3011 57),Z6102,(R u57 Z3011 57),(R u57 Z3011 57)⟩⟩,⟨⟨(R u68 Z371 68),Z4249,Z7294,(R u68 Z371 68)⟩,⟨(R Z1393 u95 95),(R (R Z5063 u86 86) u106 106),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2407,Z5506,Z2407,Z2407⟩,⟨(R u64 Z3267 64),Z6382,(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩,⟨⟨(R u68 Z589 68),Z4388,Z7576,(R u68 Z589 68)⟩,⟨Z1750,(R (R Z5196 u26 26) u90 90),Z1750,Z1750⟩,⟨Z2635,(R Z5712 u106 106),Z2635,Z2635⟩,⟨Z3539,Z6622,Z3539,Z3539⟩⟩,⟨⟨(R u65 Z849 65),Z4618,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u104 Z1954 104),Z5302,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u53 Z2817 53),Z5823,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3739,(R Z6820 u95 95),Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u68 Z174 68),(R Z4024 u78 78),Z7096,(R u68 Z174 68)⟩,⟨Z1156,(R Z4824 u78 78),Z1156,Z1156⟩,⟨Z2264,(R (R Z5411 u26 26) u90 90),Z2264,Z2264⟩,⟨(R u64 Z3063 64),Z6178,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4278 u26 26) u90 90),Z7357,(R u65 Z424 65)⟩,⟨Z1469,(R (R (R Z5083 u26 26) u86 86) u90 90),Z1469,Z1469⟩,⟨(R u79 Z2437 79),(R Z5544 u106 106),(R u79 Z2437 79),(R u79 Z2437 79)⟩,⟨Z3351,(R Z6436 u46 46),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z641 79),Z4482,(R Z7643 u95 95),(R u79 Z641 79)⟩,⟨Z1802,Z5215,Z1802,Z1802⟩,⟨(R u120 Z2697 120),Z5736,(R u120 Z2697 120),(R u120 Z2697 120)⟩,⟨Z3583,(R Z6690 u46 46),Z3583,Z3583⟩⟩,⟨⟨Z935,Z4668,Z935,Z935⟩,⟨(R u104 Z2008 104),(R (R Z5324 u26 26) u90 90),(R u104 Z2008 104),(R u104 Z2008 104)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z5923,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,⟨Z3789,(R Z6865 u46 46),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3801,Z6886,(R u1 Z13 1)⟩,⟨Z952,Z4686,Z952,Z952⟩,⟨(R u104 Z2058 104),(R (R (R Z5330 u26 26) u90 90) u106 106),(R u104 Z2058 104),(R u104 Z2058 104)⟩,⟨(R (R u120 Z2907 120) u128 128),Z5966,(R (R u120 Z2907 120) u128 128),(R (R u120 Z2907 120) u128 128)⟩⟩,⟨⟨(R u65 Z202 65),(R Z4042 u78 78),Z7108,(R u65 Z202 65)⟩,⟨(R Z1177 u95 95),(R Z4844 u78 78),(R Z1177 u95 95),(R Z1177 u95 95)⟩,⟨Z2275,Z5422,Z2275,Z2275⟩,⟨Z3072,Z6190,Z3072,Z3072⟩⟩,⟨⟨Z436,(R (R Z4286 u26 26) u90 90),(R Z7367 u95 95),Z436⟩,⟨Z1479,(R Z5091 u86 86),Z1479,Z1479⟩,⟨(R u79 Z2442 79),Z5557,(R u79 Z2442 79),(R u79 Z2442 79)⟩,⟨Z3373,(R Z6460 u95 95),Z3373,Z3373⟩⟩,⟨⟨Z657,Z4506,(R Z7657 u95 95),Z657⟩,⟨Z1814,Z5221,Z1814,Z1814⟩,⟨(R u120 Z2705 120),Z5745,(R u120 Z2705 120),(R u120 Z2705 120)⟩,⟨Z3591,Z6717,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3861,(R Z6942 u46 46),(R u65 Z32 65)⟩,⟨(R u4 Z986 4),(R (R Z4754 u78 78) u86 86),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R u57 Z2089 57),(R (R Z5360 u26 26) u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u121 Z2935 121),(R Z6016 u46 46),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z251,(R Z4153 u86 86),(R Z7140 u95 95),Z251⟩,⟨Z1235,(R (R Z4866 u78 78) u106 106),Z1235,Z1235⟩,⟨Z2321,Z5458,Z2321,Z2321⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6262,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩⟩,⟨⟨(R Z518 u15 15),(R (R Z4311 u26 26) u90 90),(R Z7449 u46 46),(R Z518 u15 15)⟩,⟨Z1568,(R Z5140 u86 86),Z1568,Z1568⟩,⟨Z2487,(R Z5653 u106 106),Z2487,Z2487⟩,⟨Z3428,Z6526,Z3428,Z3428⟩⟩,⟨⟨(R u79 Z744 79),Z4549,(R Z7759 u46 46),(R u79 Z744 79)⟩,⟨(R u68 Z1859 68),(R Z5258 u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2738 117),(R Z5776 u106 106),(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3671,(R Z6744 u46 46),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3886,(R Z7027 u46 46),(R u68 (R u65 Z116 65) 68)⟩,⟨(R u53 Z1027 53),(R (R (R Z4790 u26 26) u78 78) u90 90),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2198,(R (R (R Z5377 u26 26) u90 90) u106 106),Z2198,Z2198⟩,⟨(R u57 Z2952 57),Z6070,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z334,Z4200,(R Z7223 u46 46),Z334⟩,⟨Z1353,(R Z4892 u78 78),Z1353,Z1353⟩,⟨(R Z2395 u106 106),Z5487,(R Z2395 u106 106),(R Z2395 u106 106)⟩,⟨(R u64 Z3216 64),(R Z6336 u46 46),(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R u4 Z561 4),Z4352,(R Z7508 u46 46),(R u4 Z561 4)⟩,⟨(R u65 Z1700 65),(R Z5171 u86 86),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2560,Z5692,Z2560,Z2560⟩,⟨Z3496,(R (R Z6586 u46 46) u95 95),Z3496,Z3496⟩⟩,⟨⟨(R Z784 u32 32),Z4589,(R Z7812 u46 46),(R Z784 u32 32)⟩,⟨(R u117 Z1911 117),Z5282,(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2759 53),Z5804,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3721,Z6781,Z3721,Z3721⟩⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z3993 u78 78),Z7066,(R u68 Z163 68)⟩,⟨Z1100,(R Z4808 u78 78),Z1100,Z1100⟩,⟨Z2236,(R (R Z5397 u26 26) u90 90),Z2236,Z2236⟩,⟨(R u121 Z3026 121),Z6130,(R u121 Z3026 121),(R u121 Z3026 121)⟩⟩,⟨⟨(R u104 (R u68 Z379 68) 104),(R (R Z4257 u26 26) u90 90),Z7302,(R u104 (R u68 Z379 68) 104)⟩,⟨(R u96 Z1425 96),(R Z5071 u86 86),(R u96 Z1425 96),(R u96 Z1425 96)⟩,⟨Z2418,Z5529,Z2418,Z2418⟩,⟨(R u64 (R (R Z3290 u32 32) u56 56) 64),Z6406,(R u64 (R (R Z3290 u32 32) u56 56) 64),(R u64 (R (R Z3290 u32 32) u56 56) 64)⟩⟩,⟨⟨Z605,Z4402,Z7586,Z605⟩,⟨(R Z1764 u106 106),(R (R Z5201 u26 26) u90 90),(R Z1764 u106 106),(R Z1764 u106 106)⟩,⟨Z2660,Z5718,Z2660,Z2660⟩,⟨Z3547,Z6644,Z3547,Z3547⟩⟩,⟨⟨Z877,Z4628,Z877,Z877⟩,⟨Z1975,Z5311,Z1975,Z1975⟩,⟨(R u53 Z2822 53),Z5841,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3758,(R Z6839 u95 95),Z3758,Z3758⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3808,Z6896,(R u65 Z20 65)⟩,⟨Z964,Z4692,Z964,Z964⟩,⟨(R u120 (R u104 Z2064 104) 120),(R (R Z5334 u26 26) u90 90),(R u120 (R u104 Z2064 104) 120),(R u120 (R u104 Z2064 104) 120)⟩,⟨(R u57 Z2920 57),Z5978,(R u57 Z2920 57),(R u57 Z2920 57)⟩⟩,⟨⟨(R u65 Z212 65),(R Z4047 u78 78),Z7116,(R u65 Z212 65)⟩,⟨(R Z1181 u95 95),(R (R Z4849 u78 78) u106 106),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2287,Z5429,Z2287,Z2287⟩,⟨Z3092,Z6208,Z3092,Z3092⟩⟩,⟨⟨(R Z461 u26 26),(R (R Z4290 u26 26) u90 90),(R Z7402 u95 95),(R Z461 u26 26)⟩,⟨(R Z1497 u95 95),(R Z5101 u86 86),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u79 Z2447 79),Z5564,(R u79 Z2447 79),(R u79 Z2447 79)⟩,⟨Z3385,Z6474,Z3385,Z3385⟩⟩,⟨⟨Z664,(R Z4513 u106 106),(R Z7693 u46 46),Z664⟩,⟨Z1818,Z5227,Z1818,Z1818⟩,⟨(R u120 Z2710 120),(R Z5753 u106 106),(R u120 Z2710 120),(R u120 Z2710 120)⟩,⟨Z3596,(R Z6722 u95 95),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),Z3874,(R Z6962 u95 95),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u68 Z999 68),(R (R Z4763 u78 78) u86 86),(R u68 Z999 68),(R u68 Z999 68)⟩,⟨(R u121 Z2125 121),(R (R Z5364 u26 26) u90 90),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2939 121),Z6022,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R (R Z280 u78 78) u86 86),(R Z4164 u86 86),(R Z7154 u46 46),(R (R Z280 u78 78) u86 86)⟩,⟨(R u57 Z1254 57),(R Z4870 u78 78),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2328,(R Z5466 u106 106),Z2328,Z2328⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6294,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩⟩,⟨⟨(R u79 Z531 79),Z4326,(R (R Z7457 u46 46) u95 95),(R u79 Z531 79)⟩,⟨(R u96 Z1644 96),(R (R Z5149 u86 86) u106 106),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u104 Z2495 104),Z5661,(R u104 Z2495 104),(R u104 Z2495 104)⟩,⟨Z3451,Z6550,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z753 79),(R Z4556 u106 106),(R Z7769 u95 95),(R u79 Z753 79)⟩,⟨(R u68 Z1864 68),Z5265,(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨(R u117 Z2742 117),(R Z5782 u106 106),(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3680,(R Z6760 u46 46),Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u4 Z148 4),Z3892,(R Z7044 u95 95),(R u4 Z148 4)⟩,⟨(R u53 Z1043 53),(R (R (R Z4794 u26 26) u78 78) u90 90),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2213,(R (R Z5382 u26 26) u90 90),Z2213,Z2213⟩,⟨(R u121 Z2977 121),Z6084,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u4 Z345 4),Z4224,(R Z7248 u95 95),(R u4 Z345 4)⟩,⟨Z1367,(R Z4897 u78 78),Z1367,Z1367⟩,⟨(R (R Z2399 u78 78) u106 106),Z5493,(R (R Z2399 u78 78) u106 106),(R (R Z2399 u78 78) u106 106)⟩,⟨Z3237,Z6350,Z3237,Z3237⟩⟩,⟨⟨(R u68 Z574 68),Z4368,(R Z7531 u95 95),(R u68 Z574 68)⟩,⟨Z1723,(R Z5184 u86 86),Z1723,Z1723⟩,⟨Z2585,Z5700,Z2585,Z2585⟩,⟨Z3505,(R Z6596 u95 95),Z3505,Z3505⟩⟩,⟨⟨(R u96 Z803 96),Z4594,Z7846,(R u96 Z803 96)⟩,⟨(R (R Z1945 u40 40) u46 46),Z5289,(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R u53 Z2763 53),Z5810,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3729,Z6788,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4004 u78 78),Z7072,(R u68 Z167 68)⟩,⟨Z1135,(R Z4814 u78 78),Z1135,Z1135⟩,⟨Z2240,(R (R Z5402 u26 26) u90 90),Z2240,Z2240⟩,⟨(R u121 Z3036 121),Z6138,(R u121 Z3036 121),(R u121 Z3036 121)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4266 u26 26) u90 90),(R Z7323 u95 95),(R u1 Z395 1)⟩,⟨(R u96 Z1438 96),(R (R (R Z5076 u26 26) u86 86) u90 90),(R u96 Z1438 96),(R u96 Z1438 96)⟩,⟨Z2429,Z5534,Z2429,Z2429⟩,⟨Z3325,(R Z6416 u95 95),Z3325,Z3325⟩⟩,⟨⟨Z619,Z4416,(R Z7600 u95 95),Z619⟩,⟨Z1787,(R (R Z5206 u26 26) u90 90),Z1787,Z1787⟩,⟨Z2665,Z5723,Z2665,Z2665⟩,⟨Z3574,(R Z6676 u46 46),Z3574,Z3574⟩⟩,⟨⟨Z894,Z4644,Z894,Z894⟩,⟨Z1995,(R (R Z5316 u26 26) u90 90),Z1995,Z1995⟩,⟨(R u120 (R u117 Z2836 117) 120),Z5852,(R u120 (R u117 Z2836 117) 120),(R u120 (R u117 Z2836 117) 120)⟩,⟨Z3775,(R Z6848 u95 95),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3833,Z6919,(R u65 Z24 65)⟩,⟨Z969,Z4708,Z969,Z969⟩,⟨(R u120 (R u104 Z2070 104) 120),(R (R Z5339 u26 26) u90 90),(R u120 (R u104 Z2070 104) 120),(R u120 (R u104 Z2070 104) 120)⟩,⟨(R u57 Z2927 57),(R Z5994 u95 95),(R u57 Z2927 57),(R u57 Z2927 57)⟩⟩,⟨⟨(R u65 Z219 65),(R Z4129 u86 86),(R Z7124 u46 46),(R u65 Z219 65)⟩,⟨(R Z1205 u56 56),(R Z4856 u78 78),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R Z2292 u106 106),Z5446,(R Z2292 u106 106),(R Z2292 u106 106)⟩,⟨(R Z3099 u128 128),Z6222,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R (R Z4296 u26 26) u90 90),(R Z7419 u46 46),(R (R Z487 u78 78) u90 90)⟩,⟨Z1508,(R Z5113 u86 86),Z1508,Z1508⟩,⟨Z2461,Z5570,Z2461,Z2461⟩,⟨Z3413,Z6484,Z3413,Z3413⟩⟩,⟨⟨(R Z677 u46 46),Z4520,(R Z7702 u95 95),(R Z677 u46 46)⟩,⟨(R u4 Z1833 4),Z5233,(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2725 53),(R Z5760 u106 106),(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3633,Z6733,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3878,Z6977,(R u68 (R u65 Z63 65) 68)⟩,⟨(R u68 Z1008 68),(R (R (R Z4768 u26 26) u78 78) u90 90),(R u68 Z1008 68),(R u68 Z1008 68)⟩,⟨Z2151,(R (R Z5368 u26 26) u90 90),Z2151,Z2151⟩,⟨(R u121 Z2943 121),Z6042,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z303 u15 15),(R Z4185 u86 86),(R Z7167 u46 46),(R Z303 u15 15)⟩,⟨(R u121 Z1277 121),(R Z4876 u78 78),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2344,Z5474,Z2344,Z2344⟩,⟨(R Z3183 u46 46),Z6310,(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z543,Z4334,(R Z7470 u46 46),Z543⟩,⟨(R (R u96 (R Z1655 u95 95) 96) u128 128),(R Z5157 u86 86),(R (R u96 (R Z1655 u95 95) 96) u128 128),(R (R u96 (R Z1655 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2512 53) 57),(R Z5671 u106 106),(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3470,Z6562,Z3470,Z3470⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z4564 u106 106),(R Z7777 u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨(R u53 Z1879 53),(R Z5269 u106 106),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2747 117),Z5793,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3686,Z6768,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z3982 u78 78),Z7055,(R u4 Z152 4)⟩,⟨(R u117 Z1067 117),(R Z4799 u78 78),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2219,(R (R Z5388 u26 26) u90 90),Z2219,Z2219⟩,⟨(R u57 Z3002 57),Z6092,(R u57 Z3002 57),(R u57 Z3002 57)⟩⟩,⟨⟨(R u68 Z361 68),Z4236,(R (R Z7261 u46 46) u95 95),(R u68 Z361 68)⟩,⟨(R Z1390 u95 95),(R (R (R Z5057 u26 26) u86 86) u90 90),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2403,Z5500,Z2403,Z2403⟩,⟨(R (R Z3261 u95 95) u128 128),Z6370,(R (R Z3261 u95 95) u128 128),(R (R Z3261 u95 95) u128 128)⟩⟩,⟨⟨(R u68 Z583 68),(R Z4382 u106 106),(R Z7561 u46 46),(R u68 Z583 68)⟩,⟨Z1735,(R Z5192 u86 86),Z1735,Z1735⟩,⟨Z2613,(R Z5709 u106 106),Z2613,Z2613⟩,⟨Z3531,(R Z6616 u46 46),Z3531,Z3531⟩⟩,⟨⟨(R u65 Z840 65),Z4612,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1949 u46 46),Z5297,(R Z1949 u46 46),(R Z1949 u46 46)⟩,⟨(R u117 Z2784 117),Z5818,(R u117 Z2784 117),(R u117 Z2784 117)⟩,⟨Z3735,(R Z6809 u95 95),Z3735,Z3735⟩⟩⟩,⟨⟨⟨(R u68 Z171 68),(R (R Z4012 u78 78) u106 106),Z7079,(R u68 Z171 68)⟩,⟨Z1151,(R Z4818 u78 78),Z1151,Z1151⟩,⟨Z2245,(R (R Z5407 u26 26) u90 90),Z2245,Z2245⟩,⟨(R u121 Z3040 121),Z6158,(R u121 Z3040 121),(R u121 Z3040 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R (R Z4274 u26 26) u90 90) u106 106),(R Z7339 u46 46),(R u65 Z415 65)⟩,⟨Z1448,(R (R (R Z5080 u26 26) u86 86) u90 90),Z1448,Z1448⟩,⟨Z2433,Z5541,Z2433,Z2433⟩,⟨Z3335,Z6430,Z3335,Z3335⟩⟩,⟨⟨(R u79 Z638 79),(R Z4474 u106 106),Z7613,(R u79 Z638 79)⟩,⟨Z1794,(R Z5212 u106 106),Z1794,Z1794⟩,⟨(R Z2692 u56 56),Z5729,(R Z2692 u56 56),(R Z2692 u56 56)⟩,⟨Z3579,Z6680,Z3579,Z3579⟩⟩,⟨⟨(R (R Z915 u86 86) u90 90),Z4652,(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,⟨Z2003,(R (R Z5320 u26 26) u90 90),Z2003,Z2003⟩,⟨(R u117 Z2846 117),Z5866,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3784,(R Z6854 u95 95),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3840,Z6933,(R u65 Z28 65)⟩,⟨(R u4 Z978 4),Z4732,(R u4 Z978 4),(R u4 Z978 4)⟩,⟨(R u120 (R u104 Z2076 104) 120),(R (R Z5355 u26 26) u90 90),(R u120 (R u104 Z2076 104) 120),(R u120 (R u104 Z2076 104) 120)⟩,⟨(R u121 Z2931 121),Z6009,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z242,(R Z4142 u86 86),Z7132,Z242⟩,⟨(R u96 Z1216 96),(R (R Z4860 u78 78) u106 106),(R u96 Z1216 96),(R u96 Z1216 96)⟩,⟨(R Z2316 u46 46),(R Z5454 u106 106),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R Z3103 u128 128),Z6238,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩,⟨⟨Z493,(R (R Z4306 u26 26) u90 90),Z7432,Z493⟩,⟨(R u96 Z1530 96),(R Z5135 u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨Z2481,Z5576,Z2481,Z2481⟩,⟨Z3422,Z6514,Z3422,Z3422⟩⟩,⟨⟨(R u79 Z736 79),Z4528,(R (R Z7737 u46 46) u95 95),(R u79 Z736 79)⟩,⟨(R u104 (R u68 Z1851 68) 104),Z5251,(R u104 (R u68 Z1851 68) 104),(R u104 (R u68 Z1851 68) 104)⟩,⟨(R u53 Z2732 53),(R Z5768 u106 106),(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3644,Z6737,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3882,(R Z7004 u95 95),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u68 Z1015 68),(R (R (R Z4785 u26 26) u78 78) u90 90),(R u68 Z1015 68),(R u68 Z1015 68)⟩,⟨(R Z2161 u46 46),(R (R (R Z5373 u26 26) u90 90) u106 106),(R Z2161 u46 46),(R Z2161 u46 46)⟩,⟨(R u57 Z2947 57),Z6054,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u79 Z321 79),(R (R Z4190 u26 26) u90 90),Z7191,(R u79 Z321 79)⟩,⟨Z1341,(R Z4883 u78 78),Z1341,Z1341⟩,⟨Z2376,Z5480,Z2376,Z2376⟩,⟨(R Z3206 u128 128),Z6322,(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u4 Z554 4),Z4344,(R Z7484 u46 46),(R u4 Z554 4)⟩,⟨(R u1 Z1663 1),(R Z5164 u86 86),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z5679,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3475,(R Z6581 u95 95),Z3475,Z3475⟩⟩,⟨⟨(R Z780 u15 15),(R Z4582 u106 106),(R Z7789 u95 95),(R Z780 u15 15)⟩,⟨(R u117 Z1900 117),(R Z5274 u106 106),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2751 117),Z5797,(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3713,(R Z6775 u46 46),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u68 Z159 68),(R (R (R Z3987 u26 26) u78 78) u90 90),(R Z7059 u95 95),(R u68 Z159 68)⟩,⟨Z1088,(R Z4804 u78 78),Z1088,Z1088⟩,⟨Z2224,(R (R Z5392 u26 26) u90 90),Z2224,Z2224⟩,⟨(R u57 Z3012 57),Z6106,(R u57 Z3012 57),(R u57 Z3012 57)⟩⟩,⟨⟨(R u68 Z372 68),Z4250,Z7295,(R u68 Z372 68)⟩,⟨Z1394,(R Z5064 u86 86),Z1394,Z1394⟩,⟨Z2409,Z5507,Z2409,Z2409⟩,⟨(R u64 Z3270 64),(R Z6386 u46 46),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩,⟨⟨(R u68 Z590 68),Z4396,Z7578,(R u68 Z590 68)⟩,⟨(R Z1760 u106 106),(R (R Z5197 u26 26) u90 90),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2639,(R Z5714 u106 106),Z2639,Z2639⟩,⟨Z3540,Z6634,Z3540,Z3540⟩⟩,⟨⟨(R u65 Z854 65),Z4620,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u104 Z1961 104),Z5304,(R u104 Z1961 104),(R u104 Z1961 104)⟩,⟨(R u53 Z2818 53),Z5826,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3741,Z6824,Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z175,(R Z4028 u78 78),Z7097,Z175⟩,⟨Z1158,(R Z4825 u78 78),Z1158,Z1158⟩,⟨Z2267,(R (R Z5415 u26 26) u90 90),Z2267,Z2267⟩,⟨(R u64 Z3064 64),Z6182,(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4281 u26 26) u90 90),(R Z7358 u46 46),(R u65 Z427 65)⟩,⟨Z1470,(R (R (R Z5085 u26 26) u86 86) u90 90),Z1470,Z1470⟩,⟨Z2438,(R Z5548 u106 106),Z2438,Z2438⟩,⟨Z3352,Z6440,Z3352,Z3352⟩⟩,⟨⟨(R Z650 u78 78),Z4486,(R Z7648 u46 46),(R Z650 u78 78)⟩,⟨Z1803,Z5216,Z1803,Z1803⟩,⟨(R u120 Z2698 120),Z5737,(R u120 Z2698 120),(R u120 Z2698 120)⟩,⟨Z3585,(R Z6692 u46 46),Z3585,Z3585⟩⟩,⟨⟨Z938,Z4670,Z938,Z938⟩,⟨(R u104 Z2010 104),(R (R Z5325 u26 26) u90 90),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z5954,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩,⟨Z3791,(R Z6874 u46 46),Z3791,Z3791⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z3803,Z6888,(R u1 Z14 1)⟩,⟨Z956,Z4688,Z956,Z956⟩,⟨(R u120 (R u104 Z2059 104) 120),(R (R Z5331 u26 26) u90 90),(R u120 (R u104 Z2059 104) 120),(R u120 (R u104 Z2059 104) 120)⟩,⟨(R u57 Z2916 57),Z5970,(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u65 Z206 65),(R Z4044 u78 78),(R Z7109 u95 95),(R u65 Z206 65)⟩,⟨Z1178,(R Z4846 u78 78),Z1178,Z1178⟩,⟨Z2276,Z5423,Z2276,Z2276⟩,⟨Z3076,(R Z6198 u95 95),Z3076,Z3076⟩⟩,⟨⟨Z440,(R (R Z4287 u26 26) u90 90),Z7389,Z440⟩,⟨Z1481,(R Z5095 u86 86),Z1481,Z1481⟩,⟨(R u79 Z2443 79),Z5558,(R u79 Z2443 79),(R u79 Z2443 79)⟩,⟨Z3375,Z6462,Z3375,Z3375⟩⟩,⟨⟨Z658,Z4508,(R Z7658 u95 95),Z658⟩,⟨Z1815,Z5223,Z1815,Z1815⟩,⟨Z2706,Z5750,Z2706,Z2706⟩,⟨Z3593,Z6718,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3866,Z6944,(R u65 Z33 65)⟩,⟨(R u4 Z987 4),(R (R Z4757 u78 78) u86 86),(R u4 Z987 4),(R u4 Z987 4)⟩,⟨(R u57 Z2095 57),(R (R Z5361 u26 26) u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2936 121),Z6017,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R (R Z275 u78 78) u86 86),(R Z4154 u86 86),(R (R Z7141 u46 46) u95 95),(R (R Z275 u78 78) u86 86)⟩,⟨(R u57 Z1248 57),(R (R Z4867 u78 78) u106 106),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2322,Z5462,Z2322,Z2322⟩,⟨(R u57 (R u53 Z3122 53) 57),(R Z6278 u46 46),(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩⟩,⟨⟨Z523,(R (R Z4312 u26 26) u90 90),Z7450,Z523⟩,⟨Z1571,(R Z5141 u86 86),Z1571,Z1571⟩,⟨(R u104 Z2489 104),Z5654,(R u104 Z2489 104),(R u104 Z2489 104)⟩,⟨Z3430,Z6538,Z3430,Z3430⟩⟩,⟨⟨(R u79 Z746 79),Z4550,Z7760,(R u79 Z746 79)⟩,⟨(R u68 Z1860 68),Z5259,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2739 117),(R Z5777 u106 106),(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3674,Z6745,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3887,Z7038,(R u68 (R u65 Z117 65) 68)⟩,⟨(R u53 Z1032 53),(R (R (R Z4791 u26 26) u78 78) u90 90),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2207,(R (R (R Z5379 u26 26) u90 90) u106 106),Z2207,Z2207⟩,⟨(R u57 Z2954 57),Z6074,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u4 Z335 4),Z4212,Z7225,(R u4 Z335 4)⟩,⟨Z1358,(R Z4893 u78 78),Z1358,Z1358⟩,⟨(R (R Z2396 u78 78) u106 106),Z5488,(R (R Z2396 u78 78) u106 106),(R (R Z2396 u78 78) u106 106)⟩,⟨(R u64 Z3219 64),Z6338,(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨(R u4 Z563 4),Z4358,(R Z7518 u46 46),(R u4 Z563 4)⟩,⟨Z1706,(R Z5176 u86 86),Z1706,Z1706⟩,⟨Z2576,Z5693,Z2576,Z2576⟩,⟨Z3500,(R (R Z6588 u46 46) u95 95),Z3500,Z3500⟩⟩,⟨⟨(R u96 (R u79 Z790 79) 96),Z4590,(R Z7827 u46 46),(R u96 (R u79 Z790 79) 96)⟩,⟨(R u117 Z1914 117),Z5283,(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z5805,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3722,Z6782,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z3994 u78 78),Z7069,(R u68 Z164 68)⟩,⟨Z1101,(R Z4810 u78 78),Z1101,Z1101⟩,⟨Z2237,(R (R Z5398 u26 26) u90 90),Z2237,Z2237⟩,⟨(R u121 Z3027 121),Z6132,(R u121 Z3027 121),(R u121 Z3027 121)⟩⟩,⟨⟨Z387,(R (R Z4258 u26 26) u90 90),(R Z7303 u46 46),Z387⟩,⟨(R u96 Z1426 96),(R Z5072 u86 86),(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R Z2423 u15 15),Z5530,(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3317,Z6410,Z3317,Z3317⟩⟩,⟨⟨Z607,Z4404,(R Z7588 u95 95),Z607⟩,⟨Z1765,(R (R Z5202 u26 26) u90 90),Z1765,Z1765⟩,⟨Z2661,Z5719,Z2661,Z2661⟩,⟨Z3548,Z6646,Z3548,Z3548⟩⟩,⟨⟨(R Z885 u26 26),Z4632,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1977,Z5312,Z1977,Z1977⟩,⟨(R u120 (R u117 Z2833 117) 120),Z5842,(R u120 (R u117 Z2833 117) 120),(R u120 (R u117 Z2833 117) 120)⟩,⟨Z3759,Z6843,Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3809,(R Z6897 u46 46),(R u65 Z21 65)⟩,⟨Z966,Z4698,Z966,Z966⟩,⟨(R u120 (R u104 Z2066 104) 120),(R (R Z5335 u26 26) u90 90),(R u120 (R u104 Z2066 104) 120),(R u120 (R u104 Z2066 104) 120)⟩,⟨(R u57 Z2921 57),Z5982,(R u57 Z2921 57),(R u57 Z2921 57)⟩⟩,⟨⟨(R u65 Z213 65),(R (R (R Z4125 u26 26) u86 86) u90 90),Z7118,(R u65 Z213 65)⟩,⟨Z1182,(R Z4850 u78 78),Z1182,Z1182⟩,⟨(R Z2289 u106 106),Z5443,(R Z2289 u106 106),(R Z2289 u106 106)⟩,⟨Z3093,Z6214,Z3093,Z3093⟩⟩,⟨⟨Z462,(R (R Z4292 u26 26) u90 90),(R Z7407 u46 46),Z462⟩,⟨Z1498,(R Z5104 u86 86),Z1498,Z1498⟩,⟨Z2448,Z5565,Z2448,Z2448⟩,⟨Z3386,(R Z6478 u46 46),Z3386,Z3386⟩⟩,⟨⟨Z666,(R Z4514 u106 106),(R Z7697 u95 95),Z666⟩,⟨(R u4 Z1822 4),Z5228,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨Z2716,(R Z5754 u106 106),Z2716,Z2716⟩,⟨Z3611,Z6726,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),Z3875,Z6964,(R u4 (R u1 Z38 1) 4)⟩,⟨(R u68 Z1002 68),(R (R Z4765 u78 78) u86 86),(R u68 Z1002 68),(R u68 Z1002 68)⟩,⟨(R u121 Z2126 121),(R (R Z5365 u26 26) u90 90),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2940 121),Z6030,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z281,(R Z4166 u86 86),(R Z7163 u46 46),Z281⟩,⟨(R Z1256 u26 26),(R Z4873 u78 78),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2330,(R Z5471 u106 106),Z2330,Z2330⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6298,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩⟩,⟨⟨(R u79 Z532 79),(R Z4330 u106 106),(R Z7458 u95 95),(R u79 Z532 79)⟩,⟨(R u96 Z1646 96),(R (R Z5150 u86 86) u106 106),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u104 Z2498 104),(R Z5663 u106 106),(R u104 Z2498 104),(R u104 Z2498 104)⟩,⟨Z3454,Z6552,Z3454,Z3454⟩⟩,⟨⟨(R (R u79 Z754 79) u95 95),(R Z4557 u106 106),(R Z7771 u95 95),(R (R u79 Z754 79) u95 95)⟩,⟨Z1871,Z5266,Z1871,Z1871⟩,⟨(R u117 Z2743 117),(R Z5786 u106 106),(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3682,Z6764,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R (R Z3910 u26 26) u90 90),Z7048,(R u4 Z149 4)⟩,⟨(R u117 Z1062 117),(R (R (R Z4796 u26 26) u78 78) u90 90),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨Z2215,(R (R Z5383 u26 26) u90 90),Z2215,Z2215⟩,⟨(R (R Z2998 u90 90) u106 106),(R Z6086 u46 46),(R (R Z2998 u90 90) u106 106),(R (R Z2998 u90 90) u106 106)⟩⟩,⟨⟨(R u4 Z346 4),Z4228,(R Z7253 u46 46),(R u4 Z346 4)⟩,⟨Z1375,(R Z4901 u78 78),Z1375,Z1375⟩,⟨(R (R Z2400 u78 78) u106 106),Z5494,(R (R Z2400 u78 78) u106 106),(R (R Z2400 u78 78) u106 106)⟩,⟨(R Z3258 u128 128),Z6354,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u68 Z577 68),Z4374,(R (R Z7535 u46 46) u95 95),(R u68 Z577 68)⟩,⟨Z1726,(R Z5185 u86 86),Z1726,Z1726⟩,⟨Z2607,Z5705,Z2607,Z2607⟩,⟨Z3527,Z6602,Z3527,Z3527⟩⟩,⟨⟨(R u96 Z804 96),Z4598,(R Z7849 u46 46),(R u96 Z804 96)⟩,⟨(R (R Z1946 u40 40) u46 46),Z5291,(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R u120 (R u117 Z2780 117) 120),Z5814,(R u120 (R u117 Z2780 117) 120),(R u120 (R u117 Z2780 117) 120)⟩,⟨Z3730,(R Z6789 u46 46),Z3730,Z3730⟩⟩⟩,⟨⟨⟨(R u68 Z168 68),(R Z4005 u78 78),(R Z7073 u95 95),(R u68 Z168 68)⟩,⟨Z1137,(R Z4815 u78 78),Z1137,Z1137⟩,⟨Z2241,(R (R Z5403 u26 26) u90 90),Z2241,Z2241⟩,⟨(R u121 Z3037 121),Z6142,(R u121 Z3037 121),(R u121 Z3037 121)⟩⟩,⟨⟨(R u1 Z396 1),(R (R Z4268 u26 26) u90 90),(R Z7328 u46 46),(R u1 Z396 1)⟩,⟨(R u96 Z1439 96),(R (R (R Z5077 u26 26) u86 86) u90 90),(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2430,Z5535,Z2430,Z2430⟩,⟨Z3327,Z6418,Z3327,Z3327⟩⟩,⟨⟨(R Z621 u15 15),Z4420,(R (R Z7601 u46 46) u95 95),(R Z621 u15 15)⟩,⟨Z1788,(R (R Z5207 u26 26) u90 90),Z1788,Z1788⟩,⟨Z2666,Z5724,Z2666,Z2666⟩,⟨Z3575,Z6677,Z3575,Z3575⟩⟩,⟨⟨(R (R Z911 u86 86) u90 90),Z4646,(R (R Z911 u86 86) u90 90),(R (R Z911 u86 86) u90 90)⟩,⟨(R Z1998 u40 40),(R (R (R Z5317 u26 26) u90 90) u106 106),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u117 Z2843 117),Z5854,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3778,(R Z6851 u95 95),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3835,(R Z6923 u95 95),(R u65 Z25 65)⟩,⟨Z970,Z4722,Z970,Z970⟩,⟨(R u104 Z2071 104),(R (R Z5352 u26 26) u90 90),(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u57 Z2928 57),Z5998,(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨Z225,(R Z4132 u86 86),Z7125,Z225⟩,⟨(R (R Z1207 u32 32) u56 56),(R Z4857 u78 78),(R (R Z1207 u32 32) u56 56),(R (R Z1207 u32 32) u56 56)⟩,⟨Z2293,Z5447,Z2293,Z2293⟩,⟨(R Z3100 u128 128),Z6224,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩,⟨⟨(R (R Z490 u90 90) u106 106),(R (R Z4301 u26 26) u90 90),(R Z7425 u95 95),(R (R Z490 u90 90) u106 106)⟩,⟨Z1509,(R Z5114 u86 86),Z1509,Z1509⟩,⟨(R u64 Z2464 64),Z5571,(R u64 Z2464 64),(R u64 Z2464 64)⟩,⟨Z3415,(R Z6498 u95 95),Z3415,Z3415⟩⟩,⟨⟨(R u79 Z732 79),Z4521,Z7724,(R u79 Z732 79)⟩,⟨(R u4 Z1834 4),Z5234,(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2726 53),(R Z5765 u106 106),(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3637,Z6734,Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),Z3879,(R Z6978 u46 46),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u68 Z1010 68),(R Z4769 u78 78),(R u68 Z1010 68),(R u68 Z1010 68)⟩,⟨(R Z2157 u46 46),(R (R Z5370 u26 26) u90 90),(R Z2157 u46 46),(R Z2157 u46 46)⟩,⟨(R u121 Z2944 121),Z6046,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z306 u15 15),(R Z4186 u86 86),(R Z7168 u46 46),(R Z306 u15 15)⟩,⟨(R u121 Z1279 121),(R Z4880 u78 78),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2345,Z5476,Z2345,Z2345⟩,⟨Z3203,(R Z6314 u95 95),Z3203,Z3203⟩⟩,⟨⟨Z546,Z4336,Z7471,Z546⟩,⟨(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z5158 u86 86),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R (R u96 (R Z1656 u95 95) 96) u128 128)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5673,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3471,Z6564,Z3471,Z3471⟩⟩,⟨⟨Z758,(R Z4566 u106 106),(R Z7779 u95 95),Z758⟩,⟨(R u53 Z1881 53),(R Z5270 u106 106),(R u53 Z1881 53),(R u53 Z1881 53)⟩,⟨(R u117 Z2748 117),Z5794,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3707,Z6769,Z3707,Z3707⟩⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z3984 u78 78),Z7056,(R u4 Z153 4)⟩,⟨(R u117 Z1069 117),(R Z4801 u78 78),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2220,(R (R Z5389 u26 26) u90 90),Z2220,Z2220⟩,⟨(R u57 Z3003 57),Z6094,(R u57 Z3003 57),(R u57 Z3003 57)⟩⟩,⟨⟨(R u68 Z366 68),Z4246,(R Z7262 u95 95),(R u68 Z366 68)⟩,⟨Z1391,(R Z5058 u86 86),Z1391,Z1391⟩,⟨Z2404,Z5501,Z2404,Z2404⟩,⟨(R Z3263 u95 95),Z6372,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩,⟨⟨(R u68 Z586 68),Z4385,Z7573,(R u68 Z586 68)⟩,⟨Z1736,(R (R Z5193 u26 26) u90 90),Z1736,Z1736⟩,⟨Z2623,(R Z5710 u106 106),Z2623,Z2623⟩,⟨Z3533,Z6618,Z3533,Z3533⟩⟩,⟨⟨(R u65 Z843 65),Z4614,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1950 u40 40) u46 46),Z5298,(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨(R u117 Z2785 117),Z5821,(R u117 Z2785 117),(R u117 Z2785 117)⟩,⟨Z3737,(R Z6814 u46 46),Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u68 Z172 68),(R Z4016 u78 78),Z7080,(R u68 Z172 68)⟩,⟨Z1153,(R Z4820 u78 78),Z1153,Z1153⟩,⟨Z2248,(R (R Z5409 u26 26) u90 90),Z2248,Z2248⟩,⟨(R u121 Z3041 121),Z6162,(R u121 Z3041 121),(R u121 Z3041 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4275 u26 26) u90 90) u106 106),(R Z7349 u46 46),(R u65 Z418 65)⟩,⟨Z1450,(R (R (R Z5081 u26 26) u86 86) u90 90),Z1450,Z1450⟩,⟨(R u79 Z2434 79),(R Z5542 u106 106),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3337,Z6432,Z3337,Z3337⟩⟩,⟨⟨(R u79 Z639 79),Z4477,(R Z7627 u46 46),(R u79 Z639 79)⟩,⟨Z1796,Z5213,Z1796,Z1796⟩,⟨(R u120 Z2693 120),Z5730,(R u120 Z2693 120),(R u120 Z2693 120)⟩,⟨Z3581,Z6682,Z3581,Z3581⟩⟩,⟨⟨(R (R Z916 u86 86) u90 90),Z4656,(R (R Z916 u86 86) u90 90),(R (R Z916 u86 86) u90 90)⟩,⟨(R u104 Z2005 104),(R (R Z5321 u26 26) u90 90),(R u104 Z2005 104),(R u104 Z2005 104)⟩,⟨(R u117 Z2847 117),Z5867,(R u117 Z2847 117),(R u117 Z2847 117)⟩,⟨Z3786,Z6856,Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3841,Z6934,(R u65 Z29 65)⟩,⟨(R u4 Z980 4),(R (R Z4751 u78 78) u86 86),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u104 Z2078 104),(R (R Z5356 u26 26) u90 90),(R u104 Z2078 104),(R u104 Z2078 104)⟩,⟨(R u121 Z2932 121),Z6010,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z248,(R Z4146 u86 86),(R Z7133 u46 46),Z248⟩,⟨(R u120 (R u96 Z1217 96) 120),(R (R Z4861 u78 78) u106 106),(R u120 (R u96 Z1217 96) 120),(R u120 (R u96 Z1217 96) 120)⟩,⟨(R Z2318 u46 46),Z5455,(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R Z3104 u128 128),Z6246,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩,⟨⟨(R Z514 u15 15),(R (R Z4308 u26 26) u90 90),(R Z7440 u46 46),(R Z514 u15 15)⟩,⟨(R (R (R Z1551 u78 78) u86 86) u90 90),(R Z5137 u86 86),(R (R (R Z1551 u78 78) u86 86) u90 90),(R (R (R Z1551 u78 78) u86 86) u90 90)⟩,⟨(R u104 Z2482 104),Z5584,(R u104 Z2482 104),(R u104 Z2482 104)⟩,⟨Z3424,(R Z6518 u46 46),Z3424,Z3424⟩⟩,⟨⟨(R u79 Z738 79),Z4530,(R Z7738 u95 95),(R u79 Z738 79)⟩,⟨(R u68 Z1853 68),Z5255,(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u53 Z2735 53),(R Z5769 u106 106),(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3647,Z6738,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3883,(R (R Z7005 u46 46) u95 95),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u68 Z1016 68),(R (R (R Z4787 u26 26) u78 78) u90 90),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z2189,(R (R (R Z5374 u26 26) u90 90) u106 106),Z2189,Z2189⟩,⟨(R u57 Z2948 57),Z6058,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u79 Z322 79),(R (R Z4192 u26 26) u90 90),Z7197,(R u79 Z322 79)⟩,⟨Z1346,(R Z4887 u78 78),Z1346,Z1346⟩,⟨Z2377,Z5481,Z2377,Z2377⟩,⟨(R Z3207 u128 128),Z6330,(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨(R u4 Z555 4),Z4346,Z7490,(R u4 Z555 4)⟩,⟨(R u65 Z1689 65),(R Z5165 u86 86),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z5680,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3489,(R Z6582 u95 95),Z3489,Z3489⟩⟩,⟨⟨(R (R Z781 u15 15) u32 32),(R Z4584 u106 106),(R (R Z7791 u46 46) u95 95),(R (R Z781 u15 15) u32 32)⟩,⟨(R u117 Z1903 117),(R Z5275 u106 106),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u117 Z2752 117),Z5800,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3716,Z6776,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u68 Z160 68),(R (R (R Z3988 u26 26) u78 78) u90 90),Z7063,(R u68 Z160 68)⟩,⟨Z1090,(R Z4805 u78 78),Z1090,Z1090⟩,⟨Z2225,(R (R Z5394 u26 26) u90 90),Z2225,Z2225⟩,⟨(R u57 Z3013 57),Z6110,(R u57 Z3013 57),(R u57 Z3013 57)⟩⟩,⟨⟨(R u104 (R u68 Z373 68) 104),Z4252,Z7296,(R u104 (R u68 Z373 68) 104)⟩,⟨(R (R Z1415 u26 26) u32 32),(R Z5065 u86 86),(R (R Z1415 u26 26) u32 32),(R (R Z1415 u26 26) u32 32)⟩,⟨Z2412,Z5508,Z2412,Z2412⟩,⟨(R u64 Z3276 64),Z6392,(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩,⟨⟨(R u68 Z592 68),Z4398,(R Z7579 u95 95),(R u68 Z592 68)⟩,⟨Z1761,(R (R (R Z5198 u26 26) u90 90) u106 106),Z1761,Z1761⟩,⟨Z2648,(R Z5715 u106 106),Z2648,Z2648⟩,⟨Z3542,(R Z6638 u46 46),Z3542,Z3542⟩⟩,⟨⟨Z859,Z4622,Z859,Z859⟩,⟨(R u104 Z1963 104),Z5305,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R u53 Z2819 53),Z5830,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3750,(R Z6825 u46 46),Z3750,Z3750⟩⟩⟩,⟨⟨⟨(R u1 Z176 1),(R Z4030 u78 78),(R Z7098 u95 95),(R u1 Z176 1)⟩,⟨Z1161,(R Z4838 u78 78),Z1161,Z1161⟩,⟨Z2268,(R (R Z5416 u26 26) u90 90),Z2268,Z2268⟩,⟨(R u64 Z3069 64),Z6184,(R u64 Z3069 64),(R u64 Z3069 64)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4282 u26 26) u90 90),Z7359,(R u65 Z428 65)⟩,⟨Z1471,(R (R (R Z5086 u26 26) u86 86) u90 90),Z1471,Z1471⟩,⟨Z2439,Z5551,Z2439,Z2439⟩,⟨Z3353,Z6442,Z3353,Z3353⟩⟩,⟨⟨Z653,Z4488,(R Z7652 u95 95),Z653⟩,⟨Z1805,Z5217,Z1805,Z1805⟩,⟨(R u120 Z2699 120),Z5738,(R u120 Z2699 120),(R u120 Z2699 120)⟩,⟨Z3586,(R Z6694 u46 46),Z3586,Z3586⟩⟩,⟨⟨Z941,Z4672,Z941,Z941⟩,⟨(R u104 Z2012 104),(R (R Z5326 u26 26) u90 90),(R u104 Z2012 104),(R u104 Z2012 104)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z5958,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,⟨Z3797,Z6875,Z3797,Z3797⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29747 ok29747)
