import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1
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
private def s26126 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1144008871808172039) (lf 548869) (lf 548869)) (node (lf 8707655931444491223180) (lf 918836589168787514) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 9076798001593970114710) (lf 9371909862027747311674) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 9335178535360133824700) (lf 1022438074443595838) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 10403029131) (lf 8926298166) (lf 10403029131) (lf 10403029131)) (node (lf 1548475) (lf 837764092583657516) (lf 1548475) (lf 1548475)) (node (lf 9371950412022486253726) (lf 1135026961187029076) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3227943) (lf 8117423154432903200782) (lf 3227943) (lf 3227943))) (node (node (lf 1237015) (lf 1080977169192976462) (lf 1237015) (lf 1237015)) (node (lf 14564270279) (lf 1080977167783411758) (lf 14564270279) (lf 14564270279)) (node (lf 1941707) (lf 1022425976594284558) (lf 1941707) (lf 1941707)) (node (lf 3277145) (lf 7010609516003201613862) (lf 3277145) (lf 3277145))) (node (node (lf 2885984291) (lf 139646433263621) (lf 2885984291) (lf 2885984291)) (node (lf 1712209) (lf 1144052852273938484) (lf 1712209) (lf 1712209)) (node (lf 811059) (lf 127558583386144) (lf 811059) (lf 811059)) (lf 102263507337223))) (node (node (node (lf 1335435) (lf 9060515886) (lf 1335435) (lf 1335435)) (node (lf 11216124826914660876304) (lf 1080976071359070284) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 104576584825608357357961290) (lf 7896134317226884448332) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3195139) (lf 1044959921408114758) (lf 3195139) (lf 3195139))) (node (node (lf 1171471) (lf 102263641767994) (lf 1171471) (lf 1171471)) (node (lf 1564861) (lf 8043699245025388494892) (lf 1564861) (lf 1564861)) (node (lf 1859779) (lf 8855473100950141190230) (lf 1859779) (lf 1859779)) (node (lf 3424567) (lf 7231979442191768993812) (lf 3424567) (lf 3424567))) (node (node (lf 50031738707979) (lf 9060515924) (lf 50031738707979) (lf 50031738707979)) (node (lf 13893198019) (lf 138546787418158) (lf 13893198019) (lf 13893198019)) (node (lf 7584194605) (lf 1022421578950361108) (lf 7584194605) (lf 7584194605)) (node (lf 3539301) (lf 8117423173124600873008) (lf 3539301) (lf 3539301))) (node (node (lf 1368103) (lf 1144046255204073479) (lf 1368103) (lf 1368103)) (node (lf 16174948553) (lf 1135020364117164086) (lf 16174948553) (lf 16174948553)) (node (lf 1728691) (lf 1022413883576811558) (lf 1728691) (lf 1728691)) (lf 112160790339660))) (node (node (node (lf 122887) (lf 113258623778868) (lf 122887) (lf 122887)) (node (lf 64324987297813) (lf 138549069316180) (lf 64324987297813) (lf 64324987297813)) (node (lf 14832853197) (lf 8486484170782192386124) (lf 14832853197) (lf 14832853197)) (node (lf 3260685) (lf 6493920523659648335884) (lf 3260685) (lf 3260685))) (node (node (lf 5435957261) (lf 927853682350473292) (lf 5435957261) (lf 5435957261)) (node (lf 97926090784102505085681668) (lf 1035922479141126188) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 108203214782563297027211302) (lf 1144052852273938532) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3260741) (lf 7674638252865355120666) (lf 3260741) (lf 3260741))) (node (node (lf 10403094669) (lf 117654455762949) (lf 10403094669) (lf 10403094669)) (node (lf 100344237589254090412032012) (lf 102261292744756) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 7584210991) (lf 1130500273559961622) (lf 7584210991) (lf 7584210991)) (node (lf 3482023) (lf 7674728344649111994430) (lf 3482023) (lf 3482023))) (node (node (lf 1400875) (lf 10603642926) (lf 1400875) (lf 1400875)) (node (lf 46734814781461) (lf 126450683117622) (lf 46734814781461) (lf 46734814781461)) (node (lf 13798732086115580952630) (lf 1130507971886301232) (lf 13798732086115580952630) (lf 13798732086115580952630)) (lf 131951999623280))) (node (node (node (lf 598033) (lf 138547525812276) (lf 598033) (lf 598033)) (node (lf 94905178124558541550665754) (lf 1080990365010231398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14967070935) (lf 9298122896727891165262) (lf 14967070935) (lf 14967070935)) (node (lf 3162395) (lf 8117243010447808053262) (lf 3162395) (lf 3162395))) (node (node (lf 10134659219) (lf 1135019264605519877) (lf 10134659219) (lf 10134659219)) (node (lf 8486430125394151096454) (lf 139646432886830) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131957033582792) (lf 1130511268005314572) (lf 131957033582792) (lf 131957033582792)) (node (lf 3178833) (lf 6494001601647080685604) (lf 3178833) (lf 3178833))) (node (node (lf 122606218076303) (lf 1080983766262743130) (lf 122606218076303) (lf 122606218076303)) (node (lf 43435743043599) (lf 6711574580) (lf 43435743043599) (lf 43435743043599)) (node (lf 7584161841) (lf 1022425977399590938) (lf 7584161841) (lf 7584161841)) (node (lf 3473789) (lf 8560280156475442823248) (lf 3473789) (lf 3473789))) (node (node (lf 33538124849165) (lf 10603888692) (lf 33538124849165) (lf 33538124849165)) (node (lf 48934106488855) (lf 9371864826031473524794) (lf 48934106488855) (lf 48934106488855)) (node (lf 1040507) (lf 1130507972691607612) (lf 1040507) (lf 1040507)) (lf 94566926155820)))) (node (node (node (node (lf 548875) (lf 9060139054) (lf 548875) (lf 548875)) (node (lf 34637904994343) (lf 981886983952089146) (lf 34637904994343) (lf 34637904994343)) (node (lf 1549287205854838808) (lf 9298140900131284402234) (lf 1549287205854838808) (lf 1549287205854838808)) (node (lf 140204310257855) (lf 1130512371275055172) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 7453250302387237781643) (lf 131950321729590) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 2072765) (lf 1135001672419295276) (lf 2072765) (lf 2072765)) (node (lf 14832836817) (lf 139646433263700) (lf 14832836817) (lf 14832836817)) (node (lf 3457325) (lf 8117459183229922230286) (lf 3457325) (lf 3457325))) (node (node (lf 86871553228934) (lf 1135020364855738446) (lf 86871553228934) (lf 86871553228934)) (node (lf 15638012101) (lf 119852807913518) (lf 15638012101) (lf 15638012101)) (node (lf 1958091) (lf 936826796073680910) (lf 1958091) (lf 1958091)) (node (lf 3440987) (lf 7305766428382346068006) (lf 3440987) (lf 3440987))) (node (node (lf 12013838499) (lf 1080990363332509798) (lf 12013838499) (lf 12013838499)) (node (lf 12396716465226540187664) (lf 1035930175722176566) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 2056437) (lf 1022413883442593828) (lf 2056437) (lf 2056437)) (lf 131950455947269))) (node (node (node (lf 1597603) (lf 126452897726510) (lf 1597603) (lf 1597603)) (node (lf 16174686353) (lf 963883580558852174) (lf 16174686353) (lf 16174686353)) (node (lf 104576584825607806998102042) (lf 963882476215369804) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3416479) (lf 1130531063778312272) (lf 3416479) (lf 3416479))) (node (node (lf 711647915559436422) (lf 102261292744709) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 12752224432) (lf 9298086849239174463532) (lf 12752224432) (lf 12752224432)) (node (lf 107598678076773038304280644) (lf 1035947767908565082) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (node (lf 3440955) (lf 8560226080294565445652) (lf 3440955) (lf 3440955))) (node (node (lf 10671579275) (lf 131948912214021) (lf 10671579275) (lf 10671579275)) (node (lf 14698504331) (lf 1144046255204073518) (lf 14698504331) (lf 14698504331)) (node (lf 8389501005) (lf 1130512368053829652) (lf 8389501005) (lf 8389501005)) (node (lf 3457383) (lf 8117504237917893689392) (lf 3457383) (lf 3457383))) (node (node (lf 88859811120685952419553286) (lf 1144052852273938439) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 5839167571) (lf 131948912214070) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 1130507971215212582) (lf 8389566549) (lf 8389566549)) (lf 10604290132))) (node (node (node (lf 1171591) (lf 119855693643828) (lf 1171591) (lf 1171591)) (node (lf 93091568025196665124454420) (lf 1035945572643422294) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14832853197) (lf 1135019264605716556) (lf 14832853197) (lf 14832853197)) (node (lf 3260687) (lf 936825693675978764) (lf 3260687) (lf 3260687))) (node (node (lf 9731956877) (lf 112159246417996) (lf 9731956877) (lf 9731956877)) (node (lf 918844288368394372) (lf 9371981911925203976236) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 9076843046387410583718) (lf 124807858315334) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227975) (lf 846766893925957664) (lf 3227975) (lf 3227975))) (node (node (lf 14832328845) (lf 1035945571099918422) (lf 14832328845) (lf 14832328845)) (node (lf 100344827939109294114897932) (lf 1144016568389681204) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8523735119) (lf 1022431474689376278) (lf 8523735119) (lf 8523735119)) (node (lf 3473779) (lf 8560226103384309628990) (lf 3473779) (lf 3473779))) (node (node (lf 3959808043) (lf 10603888686) (lf 3959808043) (lf 3959808043)) (node (lf 51132995510293) (lf 1144040757645852726) (lf 51132995510293) (lf 51132995510293)) (node (lf 17114783975) (lf 936845486160740400) (lf 17114783975) (lf 17114783975)) (lf 138549069406332))) (node (node (node (lf 1646727) (lf 139647037456436) (lf 1646727) (lf 1646727)) (node (lf 9224227824150620029082) (lf 1144052854421438588) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 14967038159) (lf 1144027563506303054) (lf 14967038159) (lf 14967038159)) (node (lf 3211553) (lf 999877188910317582) (lf 3211553) (lf 3211553))) (node (node (lf 10403111059) (lf 1144026464464650316) (lf 10403111059) (lf 10403111059)) (node (lf 4899528773) (lf 981886979388424238) (lf 4899528773) (lf 4899528773)) (node (lf 909411) (lf 1022439170599796748) (lf 909411) (lf 909411)) (node (lf 3342673) (lf 7305658340891777351716) (lf 3342673) (lf 3342673))) (node (node (lf 122608365592719) (lf 1135026961925505114) (lf 122608365592719) (lf 122608365592719)) (node (lf 100949364644899552838074382) (lf 1135024762163740724) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132506789224625) (lf 124805575901216) (lf 132506789224625) (lf 132506789224625)) (lf 3383707)) (node (node (lf 90673421238057828838834188) (lf 138549069316148) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 103367511432038939215151174) (lf 8855364999165921312826) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2089211) (lf 1130512370738184252) (lf 2089211) (lf 2089211)) (lf 981879285692973100)))) (node (node (node (node (lf 1204357) (lf 112159246352430) (lf 1204357) (lf 1204357)) (node (lf 34637770711055) (lf 1135009371282964538) (lf 34637770711055) (lf 34637770711055)) (node (lf 1794139) (lf 1144016568390025274) (lf 1794139) (lf 1794139)) (node (lf 1148555360443547838) (lf 1022439174357893188) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 81000834017446539126980612) (lf 138547525812278) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 69823216705591) (lf 7896044227642150830124) (lf 69823216705591) (lf 69823216705591)) (node (lf 14899970256) (lf 1144046255204073556) (lf 14899970256) (lf 14899970256)) (node (lf 3457327) (lf 6936714443421567451156) (lf 3457327) (lf 3457327))) (node (node (lf 1677910037) (lf 1144027564110495822) (lf 1677910037) (lf 1677910037)) (node (lf 5302231115) (lf 1135024762163740718) (lf 5302231115) (lf 5302231115)) (node (lf 2056395) (lf 1022399588717477908) (lf 2056395) (lf 2056395)) (node (lf 3162463) (lf 8117450189224807006246) (lf 3162463) (lf 3162463))) (node (node (lf 55528894341157) (lf 1135033558995271782) (lf 55528894341157) (lf 55528894341157)) (node (lf 132505178595529) (lf 927853678659469366) (lf 132505178595529) (lf 132505178595529)) (node (lf 2056439) (lf 1130507971080994852) (lf 2056439) (lf 2056439)) (lf 10604306478))) (node (node (node (lf 172037) (lf 138547391594542) (lf 172037) (lf 172037)) (node (lf 3959857203) (lf 1080977170870698062) (lf 3959857203) (lf 3959857203)) (node (lf 9224371956933029609626) (lf 1080976068271833164) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3211529) (lf 1044959922884509788) (lf 3211529) (lf 3211529))) (node (node (lf 927828394254614662) (lf 1035930177937129530) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 13624729795) (lf 1080958476085788716) (lf 13624729795) (lf 13624729795)) (node (lf 107598678076771388835266596) (lf 9371981937213971415130) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 3195197) (lf 7674638250666331865110) (lf 3195197) (lf 3195197))) (node (node (lf 14698111123) (lf 138547391594580) (lf 14698111123) (lf 14698111123)) (node (lf 42336231399437) (lf 119852807667764) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175177933) (lf 1022439171136667668) (lf 16175177933) (lf 16175177933)) (node (lf 3342697) (lf 7674701321951836094524) (lf 3342697) (lf 3342697))) (node (node (lf 15436406918) (lf 837764099294576684) (lf 15436406918) (lf 15436406918)) (node (lf 6107586579) (lf 1080981565829988406) (lf 6107586579) (lf 6107586579)) (node (lf 7852433461) (lf 1022431475763118118) (lf 7852433461) (lf 7852433461)) (lf 117658348478550))) (node (node (node (lf 139271) (lf 9060515892) (lf 139271) (lf 139271)) (node (lf 34638307581975) (lf 119857371447386) (lf 34638307581975) (lf 34638307581975)) (node (lf 2072797) (lf 9298239989218691383372) (lf 2072797) (lf 2072797)) (node (lf 3277077) (lf 7010510422517748121612) (lf 3277077) (lf 3277077))) (node (node (lf 14026940557) (lf 981896877879017548) (lf 14026940557) (lf 14026940557)) (node (lf 47834057990211) (lf 119852807651374) (lf 47834057990211) (lf 47834057990211)) (node (lf 57731273498697) (lf 1022401787203895308) (lf 57731273498697) (lf 57731273498697)) (node (lf 3375437) (lf 882809985133166624) (lf 3375437) (lf 3375437))) (node (node (lf 14832607381) (lf 1135024762768031830) (lf 14832607381) (lf 14832607381)) (node (lf 8707854109071898132620) (lf 1080976068271767604) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 17114734831) (lf 1044959918186889238) (lf 17114734831) (lf 17114734831)) (node (lf 3342711) (lf 8117459212916736180292) (lf 3342711) (lf 3342711))) (node (node (lf 12550774955) (lf 126454441230382) (lf 12550774955) (lf 12550774955)) (node (lf 102762974726248130400518164) (lf 7600977394952135344186) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 2023641) (lf 1022435874480783408) (lf 2023641) (lf 2023641)) (lf 94567060062252))) (node (node (node (lf 109960827551876) (lf 112159246352438) (lf 109960827551876) (lf 109960827551876)) (node (lf 1548349) (lf 94564711252012) (lf 1548349) (lf 1548349)) (node (lf 14966972575) (lf 981902372551442516) (lf 14966972575) (lf 14966972575)) (node (lf 3359011) (lf 7010510423617259749390) (lf 3359011) (lf 3359011))) (node (node (lf 14161240211) (lf 113258758045774) (lf 14161240211) (lf 14161240211)) (node (lf 5436416069) (lf 1144016568389681198) (lf 5436416069) (lf 5436416069)) (node (lf 811083) (lf 124804099473422) (lf 811083) (lf 811083)) (node (lf 3490133) (lf 7010609514903689986084) (lf 3490133) (lf 3490133))) (node (node (lf 999903581552459918) (lf 126452763508836) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 114912858267791) (lf 1144034160575987764) (lf 114912858267791) (lf 114912858267791)) (node (lf 1085498367650955440) (lf 124807320944672) (lf 1085498367650955440) (lf 1085498367650955440)) (lf 3506559)) (node (node (lf 97318390292621) (lf 113260301500470) (lf 97318390292621) (lf 97318390292621)) (node (lf 122610110881943) (lf 981886979388637242) (lf 122610110881943) (lf 122610110881943)) (node (lf 8389566557) (lf 1022439173821022268) (lf 8389566557) (lf 8389566557)) (lf 1035922479140667397)))) (node (node (node (node (lf 1204359) (lf 9060384814) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 963882481047224396) (lf 1450033) (lf 1450033)) (node (lf 51133398212635) (lf 9298239979323086733370) (lf 51133398212635) (lf 51133398212635)) (node (lf 211114689265776) (lf 1130522267014070342) (lf 211114689265776) (lf 211114689265776))) (node (node (lf 13758505101) (lf 918836587625283642) (lf 13758505101) (lf 13758505101)) (node (lf 17114325179) (lf 8855274919476792344620) (lf 17114325179) (lf 17114325179)) (node (lf 843875) (lf 9371927891819419615318) (lf 843875) (lf 843875)) (node (lf 3424565) (lf 7231970434992514236436) (lf 3424565) (lf 3424565))) (node (node (lf 5972893717) (lf 119855693643860) (lf 5972893717) (lf 5972893717)) (node (lf 6107521035) (lf 1080983764853276718) (lf 6107521035) (lf 6107521035)) (node (lf 1941613) (lf 1022408384810631188) (lf 1941613) (lf 1941613)) (node (lf 3391845) (lf 8117504232420335550502) (lf 3391845) (lf 3391845))) (node (node (lf 94569074278532) (lf 1135039055815114757) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027432137) (lf 1080976068271767606) (lf 14027432137) (lf 14027432137)) (node (lf 2056419) (lf 1022431475628900388) (lf 2056419) (lf 2056419)) (lf 10604306486))) (node (node (node (lf 1220741) (lf 8925921332) (lf 1220741) (lf 1220741)) (node (lf 102266595197074) (lf 119857371365460) (lf 102266595197074) (lf 102266595197074)) (node (lf 51133398294605) (lf 8486466156383682871372) (lf 51133398294605) (lf 51133398294605)) (node (lf 3326217) (lf 7305550241306580729868) (lf 3326217) (lf 3326217))) (node (node (lf 3288473615) (lf 1135009369605242938) (lf 3288473615) (lf 3288473615)) (node (lf 55531042021443) (lf 9298122878036193493036) (lf 55531042021443) (lf 55531042021443)) (node (lf 65427989127207) (lf 1135033558256894052) (lf 65427989127207) (lf 65427989127207)) (node (lf 3424579) (lf 8117459187627968741398) (lf 3424579) (lf 3424579))) (node (node (lf 120407194820755) (lf 139646433132551) (lf 120407194820755) (lf 120407194820755)) (node (lf 51132727140365) (lf 918836583665713204) (lf 51132727140365) (lf 51132727140365)) (node (lf 15906480301) (lf 1022407285433204758) (lf 15906480301) (lf 15906480301)) (node (lf 3457387) (lf 7674737350748855124028) (lf 3457387) (lf 3457387))) (node (node (lf 7046766631) (lf 1080958479173025836) (lf 7046766631) (lf 7046766631)) (node (lf 14698569923) (lf 1035947767908483126) (lf 14698569923) (lf 14698569923)) (node (lf 8523800631) (lf 1022439172344627238) (lf 8523800631) (lf 8523800631)) (lf 10604306532))) (node (node (node (lf 335877) (lf 131950321729588) (lf 335877) (lf 335877)) (node (lf 1531963) (lf 1144034162723766362) (lf 1531963) (lf 1531963)) (node (lf 69825364451415) (lf 1035941170838667342) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211543) (lf 7674701295563557027852) (lf 3211543) (lf 3211543))) (node (node (lf 1543675923) (lf 1035940073407561804) (lf 1543675923) (lf 1543675923)) (node (lf 98531217821732469624815622) (lf 119852807667758) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13282160193960214593576) (lf 1022413881831981068) (lf 13282160193960214593576) (lf 13282160193960214593576)) (node (lf 3408207) (lf 999913472794427424) (lf 3408207) (lf 3408207))) (node (node (lf 120958896783508) (lf 119855693725786) (lf 120958896783508) (lf 120958896783508)) (node (lf 52232238784583) (lf 1080977167783411764) (lf 52232238784583) (lf 52232238784583)) (node (lf 17114718415) (lf 1022413882771505178) (lf 17114718415) (lf 17114718415)) (node (lf 3375485) (lf 8191345268403510935620) (lf 3375485) (lf 3375485))) (node (node (lf 24741897609229) (lf 10603642932) (lf 24741897609229) (lf 24741897609229)) (node (lf 48934106587159) (lf 918836585276473402) (lf 48934106587159) (lf 48934106587159)) (node (lf 1908953) (lf 1022439173015715888) (lf 1908953) (lf 1908953)) (lf 837764097616855084))) (node (node (node (lf 2885787659) (lf 117656670355510) (lf 2885787659) (lf 2885787659)) (node (lf 68723570810925) (lf 981879282806980652) (lf 68723570810925) (lf 68723570810925)) (node (lf 122610245034143) (lf 1135024762163740756) (lf 122610245034143) (lf 122610245034143)) (node (lf 3260709) (lf 7674692289463813898254) (lf 3260709) (lf 3260709))) (node (node (lf 46732801155093) (lf 113258623959118) (lf 46732801155093) (lf 46732801155093)) (node (lf 7047094345) (lf 1080976068271767598) (lf 7047094345) (lf 7047094345)) (node (lf 109412288176133264657432618) (lf 1022420479036063758) (lf 109412288176133264657432618) (lf 109412288176133264657432618)) (node (lf 3473751) (lf 7969849213937586257956) (lf 3473751) (lf 3473751))) (node (node (lf 19327623192) (lf 131950455947364) (lf 19327623192) (lf 19327623192)) (node (lf 8781587041621250719886) (lf 139646433263668) (lf 8781587041621250719886) (lf 8781587041621250719886)) (node (lf 974947) (lf 124808529051680) (lf 974947) (lf 974947)) (lf 3277185)) (node (node (lf 103915728511117) (lf 10604019766) (lf 103915728511117) (lf 103915728511117)) (node (lf 8191327264458147414166) (lf 1144016568389894202) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 1139548161054703836) (lf 1022425979815510078) (lf 1139548161054703836) (lf 1139548161054703836)) (lf 1135001673023848492))))) (node (node (node (node (node (lf 155655) (lf 1144008872412823596) (lf 155655) (lf 155655)) (node (lf 8707709976289488486540) (lf 927843788423544890) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 1777753) (lf 981886980059775034) (lf 1777753) (lf 1777753)) (node (lf 2089087) (lf 1044959920871243838) (lf 2089087) (lf 2089087))) (node (node (lf 10403045515) (lf 9060515894) (lf 10403045515) (lf 10403045515)) (node (lf 12685107373) (lf 94563637575724) (lf 12685107373) (lf 12685107373)) (node (lf 14967087321) (lf 1144034160575987796) (lf 14967087321) (lf 14967087321)) (node (lf 3309863) (lf 7305793436785970806798) (lf 3309863) (lf 3309863))) (node (node (lf 10256632912558071889926) (lf 1080977169327194190) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 15638012103) (lf 1135020364117164078) (lf 15638012103) (lf 15638012103)) (node (lf 1941675) (lf 1130512367651176462) (lf 1941675) (lf 1941675)) (node (lf 3342681) (lf 7231970444888118886438) (lf 3342681) (lf 3342681))) (node (node (lf 3422855203) (lf 139646903238756) (lf 3422855203) (lf 3422855203)) (node (lf 62127843434573) (lf 918836583665713206) (lf 62127843434573) (lf 62127843434573)) (node (lf 679987) (lf 1022408385884373028) (lf 679987) (lf 679987)) (lf 9060384773))) (node (node (node (lf 1597579) (lf 126450682675205) (lf 1597579) (lf 1597579)) (node (lf 11879686289) (lf 1135019266887614540) (lf 11879686289) (lf 11879686289)) (node (lf 104576584825608357357961242) (lf 8855365009061525962828) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3227907) (lf 1022435876628267088) (lf 3227907) (lf 3227907))) (node (node (lf 9961448974183116652550) (lf 963872583764852794) (lf 9961448974183116652550) (lf 9961448974183116652550)) (node (lf 12819341489) (lf 918828888695078956) (lf 12819341489) (lf 12819341489)) (node (lf 1859747) (lf 9298239994716249522262) (lf 1859747) (lf 1859747)) (node (lf 3473719) (lf 7969849205141493235732) (lf 3473719) (lf 3473719))) (node (node (lf 1270046982567772170) (lf 126450682986501) (lf 1270046982567772170) (lf 1270046982567772170)) (node (lf 14698537163) (lf 139646433263662) (lf 14698537163) (lf 14698537163)) (node (lf 8389501029) (lf 1022424877485293588) (lf 8389501029) (lf 8389501029)) (node (lf 3359079) (lf 7674728336952530599984) (lf 3359079) (lf 3359079))) (node (node (lf 56628540153895) (lf 1144046255808168048) (lf 56628540153895) (lf 56628540153895)) (node (lf 16174948497) (lf 1144027563506122806) (lf 16174948497) (lf 16174948497)) (node (lf 9224480056518695862450) (lf 1022420480646676518) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 113260301500421))) (node (node (node (lf 188423) (lf 113258757996596) (lf 188423) (lf 188423)) (node (lf 11363716799950764785700) (lf 139648580960340) (lf 11363716799950764785700) (lf 11363716799950764785700)) (node (lf 16980353243) (lf 8855419052257054507084) (lf 16980353243) (lf 16980353243)) (node (lf 3326221) (lf 7674512144379207122956) (lf 3326221) (lf 3326221))) (node (node (lf 3288604689) (lf 927853682484691020) (lf 3288604689) (lf 3288604689)) (node (lf 97926681079912863791333380) (lf 1080958476085919788) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870068535266394310) (lf 9372026979807314968678) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3342661) (lf 8560081968405024210970) (lf 3342661) (lf 3342661))) (node (node (lf 12684845205) (lf 117656670470230) (lf 12684845205) (lf 12684845205)) (node (lf 100344827885064449117683724) (lf 1035930175722176564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8523735143) (lf 1130506870629826582) (lf 8523735143) (lf 8523735143)) (node (lf 3359091) (lf 7969876249829001691198) (lf 3359091) (lf 3359091))) (node (node (lf 3154485291) (lf 102265185058862) (lf 3154485291) (lf 3154485291)) (node (lf 51133264076869) (lf 131948912345142) (lf 51133264076869) (lf 51133264076869)) (node (lf 2089207) (lf 1022424879364341808) (lf 2089207) (lf 2089207)) (lf 131951999639664))) (node (node (node (lf 79791760605869320014184452) (lf 139646432870405) (lf 79791760605869320014184452) (lf 79791760605869320014184452)) (node (lf 94905178115550791936065562) (lf 1135033560538775654) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14967070927) (lf 8855419053356566134862) (lf 14967070927) (lf 14967070927)) (node (lf 3244315) (lf 792711602964267022) (lf 3244315) (lf 3244315))) (node (node (lf 10403094675) (lf 1135019265209892940) (lf 10403094675) (lf 10403094675)) (node (lf 8486466154191170060422) (lf 918836583665713198) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 893027) (lf 1022425976460066828) (lf 893027) (lf 893027)) (node (lf 3211601) (lf 6936723459416915230756) (lf 3211601) (lf 3211601))) (node (node (lf 122608365592731) (lf 1080983766396960858) (lf 122608365592731) (lf 122608365592731)) (node (lf 52232104501263) (lf 131948912214068) (lf 52232104501263) (lf 52232104501263)) (node (lf 7583965233) (lf 1022431474957811738) (lf 7583965233) (lf 7583965233)) (node (lf 3506557) (lf 8560289163674697580624) (lf 3506557) (lf 3506557))) (node (node (lf 90671650296583557193433100) (lf 119857371365428) (lf 90671650296583557193433100) (lf 90671650296583557193433100)) (node (lf 65427317907527) (lf 927843783457488954) (lf 65427317907527) (lf 65427317907527)) (node (lf 1007707) (lf 1022424880169648188) (lf 1007707) (lf 1007707)) (lf 94567060373548)))) (node (node (node (node (lf 548883) (lf 102263507337262) (lf 548883) (lf 548883)) (node (lf 26941189316623) (lf 102265185402938) (lf 26941189316623) (lf 26941189316623)) (node (lf 1549287205720621080) (lf 9371927876426256826426) (lf 1549287205720621080) (lf 1549287205720621080)) (node (lf 140203773386943) (lf 1022431477776384068) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 1155085) (lf 131950455947318) (lf 1155085) (lf 1155085)) (node (lf 16980091053) (lf 1144008871808253996) (lf 16980091053) (lf 16980091053)) (node (lf 122060556402896) (lf 1135033558256894036) (lf 122060556402896) (lf 122060556402896)) (node (lf 3522861) (lf 8560226076996030562318) (lf 3522861) (lf 3522861))) (node (node (lf 963857191810515078) (lf 1144027563506122757) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 14564335817) (lf 131948912214062) (lf 14564335817) (lf 14564335817)) (node (lf 1958059) (lf 1130522263255973902) (lf 1958059) (lf 1958059)) (node (lf 3473755) (lf 7674701309857208188966) (lf 3473755) (lf 3473755))) (node (node (lf 1351717) (lf 1080990363466727526) (lf 1351717) (lf 1351717)) (node (lf 14027448525) (lf 1080966172666970166) (lf 14027448525) (lf 14027448525)) (node (lf 2007267) (lf 1022420480512458788) (lf 2007267) (lf 2007267)) (lf 139647037456389))) (node (node (node (lf 7158066364012550996100) (lf 131950321729582) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 131953275011216) (lf 981897979068366926) (lf 131953275011216) (lf 131953275011216)) (node (lf 122610245066907) (lf 981896874993287244) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 1022439175700070488) (lf 3482023) (lf 3482023))) (node (node (lf 7600770206283894702214) (lf 102263507681338) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 4765294659) (lf 981879282807242796) (lf 4765294659) (lf 4765294659)) (node (lf 107598678076773038304280612) (lf 1135026961187111002) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (node (lf 3473723) (lf 990874387567869974) (lf 3473723) (lf 3473723))) (node (node (lf 12550660251) (lf 131950321729620) (lf 12550660251) (lf 12550660251)) (node (lf 1679437) (lf 1144052852273938478) (lf 1679437) (lf 1679437)) (node (lf 8389500973) (lf 1022431474555158548) (lf 8389500973) (lf 8389500973)) (node (lf 3211625) (lf 8191291214212866113584) (lf 3211625) (lf 3211625))) (node (node (lf 11208507526) (lf 1144052852877934716) (lf 11208507526) (lf 11208507526)) (node (lf 6107603027) (lf 138546787287094) (lf 6107603027) (lf 6107603027)) (node (lf 8389566517) (lf 1022424878693253158) (lf 8389566517) (lf 8389566517)) (lf 10604306516))) (node (node (node (lf 1237127) (lf 119855827861556) (lf 1237127) (lf 1237127)) (node (lf 34638307680295) (lf 1080981568917209174) (lf 34638307680295) (lf 34638307680295)) (node (lf 16980353243) (lf 1144026463994675276) (lf 16980353243) (lf 16980353243)) (node (lf 3326223) (lf 6125057699778824273932) (lf 3326223) (lf 3326223))) (node (node (lf 11879456911) (lf 963882479369502796) (lf 11879456911) (lf 11879456911)) (node (lf 109964384813188) (lf 9372026947921477763116) (lf 109964384813188) (lf 109964384813188)) (node (lf 9076870067985174806694) (lf 1022395190134030348) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3260743) (lf 855774093314916384) (lf 3260743) (lf 3260743))) (node (node (lf 14832607387) (lf 1080981567239487574) (lf 14832607387) (lf 14832607387)) (node (lf 8707854109071898132676) (lf 927853678659469364) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 8523735087) (lf 1022435872735952918) (lf 8523735087) (lf 8523735087)) (node (lf 3506547) (lf 8117540274411494113342) (lf 3506547) (lf 3506547))) (node (node (lf 3959775267) (lf 117658348077102) (lf 3959775267) (lf 3959775267)) (node (lf 102762974726248130400632900) (lf 1135039055815114806) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 17114783959) (lf 1022431476434206768) (lf 17114783959) (lf 17114783959)) (lf 139648581017726))) (node (node (node (lf 1187973) (lf 102263507337270) (lf 1187973) (lf 1187973)) (node (lf 9224227824150619963546) (lf 94561624244268) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17114587351) (lf 9298239990318203011150) (lf 17114587351) (lf 17114587351)) (node (lf 3244321) (lf 6125057700878335901710) (lf 3244321) (lf 3244321))) (node (node (lf 12013723795) (lf 1144026463994478599) (lf 12013723795) (lf 12013723795)) (node (lf 5436416071) (lf 1035930175722176558) (lf 5436416071) (lf 5436416071)) (node (lf 1007727) (lf 1044959917515800588) (lf 1007727) (lf 1007727)) (node (lf 3375445) (lf 7674593222366639472676) (lf 3375445) (lf 3375445))) (node (node (lf 855771350710796430) (lf 1144034161046044762) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 114912858300615) (lf 1144031961552699444) (lf 114912858300615) (lf 114912858300615)) (node (lf 1085498367919587536) (lf 124805710135328) (lf 1085498367919587536) (lf 1085498367919587536)) (lf 3408255)) (node (node (lf 90673421238059478307602444) (lf 139648580960308) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 103367511432038939215151126) (lf 9298086856935755857978) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 2056411) (lf 1022431477239513148) (lf 2056411) (lf 2056411)) (lf 981879285827190828)))) (node (node (node (node (lf 1335429) (lf 113258757996590) (lf 1335429) (lf 1335429)) (node (lf 91277957943850287122169894) (lf 1144016570537721914) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 52233044189267) (lf 8855473085556978401338) (lf 52233044189267) (lf 52233044189267)) (node (lf 1148555359906676926) (lf 1044959921273897028) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 9731940491) (lf 139646903238710) (lf 9731940491) (lf 9731940491)) (node (lf 69823216705583) (lf 8043618180232095678508) (lf 69823216705583) (lf 69823216705583)) (node (lf 14899937488) (lf 1144052852273938516) (lf 14899937488) (lf 14899937488)) (node (lf 3211569) (lf 7010510426915794632724) (lf 3211569) (lf 3211569))) (node (node (lf 2214797335) (lf 117653516222469) (lf 2214797335) (lf 2214797335)) (node (lf 6107537483) (lf 1144031961552699438) (lf 6107537483) (lf 6107537483)) (node (lf 2056363) (lf 1022401787740766228) (lf 2056363) (lf 2056363)) (node (lf 3318163) (lf 7674737338654227218470) (lf 3318163) (lf 3318163))) (node (node (lf 88253503491431971867082756) (lf 1144040757645852677) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 16174948559) (lf 112155823800374) (lf 16174948559) (lf 16174948559)) (node (lf 2023651) (lf 1022424878559035428) (lf 2023651) (lf 2023651)) (lf 10604290100))) (node (node (node (lf 303109) (lf 138547525812270) (lf 303109) (lf 303109)) (node (lf 3959873587) (lf 1135020366399242318) (lf 3959873587) (lf 3959873587)) (node (lf 9224362949183415074970) (lf 1135019264605585484) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3227913) (lf 1044959923018727518) (lf 3227913) (lf 3227913))) (node (node (lf 1187857) (lf 1080966174076698682) (lf 1187857) (lf 1187857)) (node (lf 14161600707) (lf 1135001672419541036) (lf 14161600707) (lf 14161600707)) (node (lf 1892455) (lf 9298239996915272777818) (lf 1892455) (lf 1892455)) (node (lf 3350935) (lf 8560081966206000955414) (lf 3350935) (lf 3350935))) (node (node (lf 12550627467) (lf 138547525812308) (lf 12550627467) (lf 12550627467)) (node (lf 51132458688525) (lf 131948911968308) (lf 51132458688525) (lf 51132458688525)) (node (lf 16175177901) (lf 1044959918052671508) (lf 16175177901) (lf 16175177901)) (node (lf 3359083) (lf 7674728343549600366652) (lf 3359083) (lf 3359083))) (node (node (lf 126455045701766) (lf 963864888861179948) (lf 126455045701766) (lf 126455045701766)) (node (lf 14698602707) (lf 1135024762163740726) (lf 14698602707) (lf 14698602707)) (node (lf 2072821) (lf 1022435873809694758) (lf 2072821) (lf 2072821)) (lf 119857371734106))) (node (node (node (lf 335879) (lf 126450682724357) (lf 335879) (lf 335879)) (node (lf 65425170161703) (lf 1035947771666677850) (lf 65425170161703) (lf 65425170161703)) (node (lf 16980353229) (lf 9372026965513663807564) (lf 16980353229) (lf 16980353229)) (node (lf 3293461) (lf 7674593209172499939340) (lf 3293461) (lf 3293461))) (node (node (lf 14027202705) (lf 981896878013235276) (lf 14027202705) (lf 14027202705)) (node (lf 56630687948871) (lf 131948911951918) (lf 56630687948871) (lf 56630687948871)) (node (lf 62129454227529) (lf 124803965255692) (lf 62129454227529) (lf 62129454227529)) (node (lf 3440973) (lf 1044939574134423584) (lf 3440973) (lf 3440973))) (node (node (lf 14832607373) (lf 1135024762902249558) (lf 14832607373) (lf 14832607373)) (node (lf 8707854107422429315212) (lf 1135019264605519924) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16175194319) (lf 124804904779802) (lf 16175194319) (lf 16175194319)) (node (lf 3449251) (lf 8191246189211708604484) (lf 3449251) (lf 3449251))) (node (node (lf 12550758563) (lf 131951999451182) (lf 12550758563) (lf 12550758563)) (node (lf 1761367) (lf 918836584202731578) (lf 1761367) (lf 1761367)) (node (lf 16443580633) (lf 1130522265537675312) (lf 16443580633) (lf 16443580633)) (lf 94566925893676))) (node (node (node (lf 1138699) (lf 113258757996598) (lf 1138699) (lf 1138699)) (node (lf 33539064504365) (lf 1144008871808188460) (lf 33539064504365) (lf 33539064504365)) (node (lf 17114587295) (lf 117654455763028) (lf 17114587295) (lf 17114587295)) (node (lf 3178789) (lf 8117315068041846112270) (lf 3178789) (lf 3178789))) (node (node (lf 7748434236364146507923) (lf 963883579015348302) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 5973286981) (lf 112155823800366) (lf 5973286981) (lf 5973286981)) (node (lf 811051) (lf 1022407284896333838) (lf 811051) (lf 811051)) (node (lf 3539285) (lf 7231970443788607258660) (lf 3539285) (lf 3539285))) (node (node (lf 999903581552427150) (lf 126452897726564) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 122609573945487) (lf 126450683117620) (lf 122609573945487) (lf 122609573945487)) (node (lf 1085497268139327664) (lf 124807723647008) (lf 1085497268139327664) (lf 1085497268139327664)) (lf 3539327)) (node (node (lf 103915728511141) (lf 10603888694) (lf 103915728511141) (lf 103915728511141)) (node (lf 119311441649815) (lf 1035930175722389562) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389500989) (lf 1044959920737026108) (lf 8389500989) (lf 8389500989)) (lf 1035922481221517356)))) (node (node (node (node (lf 1335431) (lf 117656804573230) (lf 1335431) (lf 1335431)) (node (lf 26941189365801) (lf 981896879556739148) (lf 26941189365801) (lf 26941189365801)) (node (lf 52232909905947) (lf 9372026955618059157562) (lf 52232909905947) (lf 52232909905947)) (node (lf 25770836092) (lf 1022438074980466758) (lf 25770836092) (lf 25770836092))) (node (node (lf 112711552868493) (lf 927843786745823290) (lf 112711552868493) (lf 112711552868493)) (node (lf 17114325151) (lf 9371783753541599313964) (lf 17114325151) (lf 17114325151)) (node (lf 811075) (lf 1035945568885309526) (lf 811075) (lf 811075)) (node (lf 3473717) (lf 7674692292762348781588) (lf 3473717) (lf 3473717))) (node (node (lf 5972959257) (lf 119855827861588) (lf 5972959257) (lf 5972959257)) (node (lf 13893214411) (lf 1135026961187029038) (lf 13893214411) (lf 13893214411)) (node (lf 7584194661) (lf 1022413882368851988) (lf 7584194661) (lf 7584194661)) (node (lf 3424613) (lf 8191291208715307974694) (lf 3424613) (lf 3424613))) (node (node (lf 11074289796) (lf 1135039056419192944) (lf 11074289796) (lf 11074289796)) (node (lf 16174948557) (lf 1135019264605519926) (lf 16174948557) (lf 16174948557)) (node (lf 2056403) (lf 1022435873675477028) (lf 2056403) (lf 2056403)) (lf 102265185689658))) (node (node (node (lf 1351813) (lf 102263507337268) (lf 1351813) (lf 1351813)) (node (lf 33538661834773) (lf 10604019796) (lf 33538661834773) (lf 33538661834773)) (node (lf 68725718605909) (lf 8855401037858544992332) (lf 68725718605909) (lf 68725718605909)) (node (lf 3178765) (lf 7674485122781442850828) (lf 3178765) (lf 3178765))) (node (node (lf 5435957263) (lf 1135009369739460666) (lf 5435957263) (lf 5435957263)) (node (lf 46734412161093) (lf 981879283478380588) (lf 46734412161093) (lf 46734412161093)) (node (lf 57731273252903) (lf 1144040757645852772) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457347) (lf 8117504223624242528278) (lf 3457347) (lf 3457347))) (node (node (lf 120407194820747) (lf 139647037456468) (lf 120407194820747) (lf 120407194820747)) (node (lf 51132458639373) (lf 102260219002932) (lf 51132458639373) (lf 51132458639373)) (node (lf 1957999) (lf 1022408384944848918) (lf 1957999) (lf 1957999)) (node (lf 3506539) (lf 8560181066288524214332) (lf 3506539) (lf 3506539))) (node (node (lf 3288670245) (lf 1135001674701570092) (lf 3288670245) (lf 3288670245)) (node (lf 14698569875) (lf 1080983764853276726) (lf 14698569875) (lf 14698569875)) (node (lf 7986798679) (lf 1044959919260631078) (lf 7986798679) (lf 7986798679)) (lf 126454441230341))) (node (node (node (lf 598021) (lf 131950455947316) (lf 598021) (lf 598021)) (node (lf 34638710399003) (lf 126454441230436) (lf 34638710399003) (lf 34638710399003)) (node (lf 69825364451407) (lf 1080977167783460942) (lf 69825364451407) (lf 69825364451407)) (node (lf 3227927) (lf 7969849200743446724620) (lf 3227927) (lf 3227927))) (node (node (lf 1812111379) (lf 1035940073541779532) (lf 1812111379) (lf 1812111379)) (node (lf 98531217821735768226848774) (lf 126450682740782) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 16175145191) (lf 1022420478901846028) (lf 16175145191) (lf 16175145191)) (node (lf 3440975) (lf 1044949469739221024) (lf 3440975) (lf 3440975))) (node (node (lf 120958896783500) (lf 119855827943514) (lf 120958896783500) (lf 120958896783500)) (node (lf 44535523106831) (lf 1135020364117164084) (lf 44535523106831) (lf 44535523106831)) (node (lf 1974385) (lf 1022420479841370138) (lf 1974385) (lf 1974385)) (node (lf 3391869) (lf 8560226107782356140102) (lf 3391869) (lf 3391869))) (node (node (lf 33538393350181) (lf 102265185058868) (lf 33538393350181) (lf 33538393350181)) (node (lf 52232775721031) (lf 8486421110491804434490) (lf 52232775721031) (lf 52232775721031)) (node (lf 135256306680024) (lf 1044959919931719728) (lf 135256306680024) (lf 135256306680024)) (lf 837764097751072812))) (node (node (node (lf 1812062219) (lf 117656804573238) (lf 1812062219) (lf 1812062219)) (node (lf 1423171021246464044) (lf 94564711301164) (lf 1423171021246464044) (lf 1423171021246464044)) (node (lf 140202699612319) (lf 1144031961552699476) (lf 140202699612319) (lf 140202699612319)) (node (lf 3309861) (lf 8117414147233648443406) (lf 3309861) (lf 3309861))) (node (node (lf 10182836929063844724740) (lf 113258758176846) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 7047159881) (lf 1135019264605519918) (lf 7047159881) (lf 7047159881)) (node (lf 1958125) (lf 1130507969604599822) (lf 1958125) (lf 1958125)) (node (lf 3490135) (lf 7674728330355460833316) (lf 3490135) (lf 3490135))) (node (node (lf 19327623184) (lf 138546787418117) (lf 19327623184) (lf 19327623184)) (node (lf 8781650092566125297806) (lf 1144040757645852724) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 974931) (lf 124809065988128) (lf 974931) (lf 974931)) (lf 3309953)) (node (node (lf 103915460010125) (lf 131951999451190) (lf 103915460010125) (lf 103915460010125)) (node (lf 9076798002144061571222) (lf 8486466146488078221370) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 1139548161054703804) (lf 1130512370872401982) (lf 1139548161054703804) (lf 1139548161054703804)) (lf 1135001673158066220))))) (node (node (node (node (node (lf 155659) (lf 8925904942) (lf 155659) (lf 155659)) (node (lf 8707709974640019669132) (lf 102265185271866) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 48934106603593) (lf 8486484160886587736122) (lf 48934106603593) (lf 48934106603593)) (node (lf 8523604031) (lf 1130531062570352702) (lf 8523604031) (lf 8523604031))) (node (node (lf 11476787339) (lf 126452763508790) (lf 11476787339) (lf 11476787339)) (node (lf 16980091067) (lf 94564711317548) (lf 16980091067) (lf 16980091067)) (node (lf 14967087313) (lf 126450683117652) (lf 14967087313) (lf 14967087313)) (node (lf 3375405) (lf 7674728318260832927758) (lf 3375405) (lf 3375405))) (node (node (lf 10256777027746147745798) (lf 1135020364117164037) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 14027399365) (lf 1144027563506122798) (lf 14027399365) (lf 14027399365)) (node (lf 1958115) (lf 936826794463068174) (lf 1958115) (lf 1958115)) (node (lf 3359067) (lf 8117414160427787976742) (lf 3359067) (lf 3359067))) (node (node (lf 2886000675) (lf 139647037456484) (lf 2886000675) (lf 2886000675)) (node (lf 62127843418129) (lf 963872580610506806) (lf 62127843418129) (lf 62127843418129)) (node (lf 111830139851395718072385586) (lf 747687706351681572) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 9060515845))) (node (node (node (lf 1335443) (lf 126452763508782) (lf 1335443) (lf 1335443)) (node (lf 16174686381) (lf 1144026466142371916) (lf 16174686381) (lf 16174686381)) (node (lf 104576584825608357357895706) (lf 9298086866831360507980) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3260675) (lf 1022439175163199568) (lf 3260675) (lf 3260675))) (node (node (lf 9961593089371192508422) (lf 963872583899070522) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 1564849) (lf 9371864818334892130348) (lf 1564849) (lf 1564849)) (node (lf 59930430971941) (lf 9372026971011221946454) (lf 59930430971941) (lf 59930430971941)) (node (lf 3359035) (lf 8117423157731438084116) (lf 3359035) (lf 3359035))) (node (node (lf 1270064574753816586) (lf 126452763508820) (lf 1270064574753816586) (lf 1270064574753816586)) (node (lf 13893197963) (lf 1144040757645852718) (lf 13893197963) (lf 13893197963)) (node (lf 7315693645) (lf 1130511268542185492) (lf 7315693645) (lf 7315693645)) (node (lf 3408231) (lf 8560172052492199690288) (lf 3408231) (lf 3408231))) (node (node (lf 56628540203047) (lf 1144052852273938437) (lf 56628540203047) (lf 56628540203047)) (node (lf 8855378520966094717072) (lf 117653516222518) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2007157) (lf 1130506871703568422) (lf 2007157) (lf 2007157)) (lf 113260301951054))) (node (node (node (lf 319495) (lf 8926167092) (lf 319495) (lf 319495)) (node (lf 11363716799950764785684) (lf 981902377114878038) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1810651) (lf 9298140910026889052236) (lf 1810651) (lf 1810651)) (node (lf 3162383) (lf 8117234002149041668108) (lf 3162383) (lf 3162383))) (node (node (lf 5436088337) (lf 112155823800325) (lf 5436088337) (lf 5436088337)) (node (lf 97926681115943860034904068) (lf 1135001672419672108) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (node (lf 9076870068535266394278) (lf 9372081023002843512934) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 8560226083593100328986) (lf 3162439) (lf 3162439))) (node (node (lf 14832328853) (lf 117656804687958) (lf 14832328853) (lf 14832328853)) (node (lf 100344827939109294114947084) (lf 1080966172666970164) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449927759) (lf 1022424877619511318) (lf 7449927759) (lf 7449927759)) (node (lf 3391859) (lf 8117450202418946539582) (lf 3391859) (lf 3391859))) (node (node (lf 3020251171) (lf 112160789856302) (lf 3020251171) (lf 3020251171)) (node (lf 51133264076821) (lf 138546787418166) (lf 51133264076821) (lf 51133264076821)) (node (lf 2023655) (lf 1022425978875985968) (lf 2023655) (lf 2023655)) (lf 138549069316101))) (node (node (node (lf 1106053) (lf 139646903238708) (lf 1106053) (lf 1106053)) (node (lf 94905178124557991190806554) (lf 1135039058096914544) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 17114587355) (lf 9298140911126400680014) (lf 17114587355) (lf 17114587355)) (node (lf 3277083) (lf 936826793187606542) (lf 3277083) (lf 3277083))) (node (node (lf 12013707411) (lf 1135019265344110668) (lf 12013707411) (lf 12013707411)) (node (lf 8486466157489772093574) (lf 927843783054671918) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 893003) (lf 1022431474018287628) (lf 893003) (lf 893003)) (node (lf 3244369) (lf 7010510435711887654948) (lf 3244369) (lf 3244369))) (node (node (lf 105014031999119) (lf 1135026961187028997) (lf 105014031999119) (lf 105014031999119)) (node (lf 100949364644900102929465414) (lf 139646433132596) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 132507192074417) (lf 1022439171539320858) (lf 132507192074417) (lf 132507192074417)) (lf 3539325)) (node (node (lf 90673421238059478307651620) (lf 10604019764) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 52232641372183) (lf 927843784531230778) (lf 52232641372183) (lf 52232641372183)) (node (lf 1007675) (lf 1130511271226540092) (lf 1007675) (lf 1007675)) (lf 963864887183458348)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102263641554990) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 34637904994319) (lf 1035930179480633402) (lf 34637904994319) (lf 34637904994319)) (node (lf 1777879) (lf 1035930175722520634) (lf 1777879) (lf 1777879)) (node (lf 1148555360443678942) (lf 1022435875822960708) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 9887652990688889487364) (lf 138546787041285) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1564735) (lf 7527109346167288709164) (lf 1564735) (lf 1564735)) (node (lf 122060556402896) (lf 1144040757645852756) (lf 122060556402896) (lf 122060556402896)) (node (lf 3408175) (lf 936830091722489876) (lf 3408175) (lf 3408175))) (node (node (lf 117657878806662) (lf 1144027563976278094) (lf 117657878806662) (lf 117657878806662)) (node (lf 15638077641) (lf 138546787287086) (lf 15638077641) (lf 15638077641)) (node (lf 1859787) (lf 1022439170734014478) (lf 1859787) (lf 1859787)) (node (lf 3490139) (lf 8117423167627042734118) (lf 3490139) (lf 3490139))) (node (node (lf 55528894275619) (lf 1135033558256893957) (lf 55528894275619) (lf 55528894275619)) (node (lf 132505178595533) (lf 1135009369000722486) (lf 132505178595533) (lf 132505178595533)) (node (lf 2007251) (lf 1130506871569350692) (lf 2007251) (lf 2007251)) (lf 94568604278828))) (node (node (node (lf 1089541) (lf 131950455947310) (lf 1089541) (lf 1089541)) (node (lf 1466419) (lf 113260301680718) (lf 1466419) (lf 1466419)) (node (lf 9224371956933029675210) (lf 112156897607756) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3514795) (lf 999920070199853148) (lf 3514795) (lf 3514795))) (node (node (lf 927820697673220230) (lf 102263641899066) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 97322144410151951708749891) (lf 94564711563308) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 107598382910851810972958756) (lf 1144034160576069722) (lf 107598382910851810972958756) (lf 107598382910851810972958756)) (node (lf 3506491) (lf 6936714444521079078934) (lf 3506491) (lf 3506491))) (node (node (lf 14698143899) (lf 131950455947348) (lf 14698143899) (lf 14698143899)) (node (lf 44535388921925) (lf 102258474139700) (lf 44535388921925) (lf 44535388921925)) (node (lf 7315497005) (lf 1022435872601735188) (lf 7315497005) (lf 7315497005)) (node (lf 3228009) (lf 8560280138883256778800) (lf 3228009) (lf 3228009))) (node (node (lf 126455045701766) (lf 94568603566124) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107619411) (lf 139646433132598) (lf 6107619411) (lf 6107619411)) (node (lf 7852564565) (lf 1022425978204897318) (lf 7852564565) (lf 7852564565)) (lf 117658348077061))) (node (node (node (lf 1368199) (lf 6711312389) (lf 1368199) (lf 1368199)) (node (lf 34638307680279) (lf 1135024764445753430) (lf 34638307680279) (lf 34638307680279)) (node (lf 16980353229) (lf 9298194953222417596492) (lf 16980353229) (lf 16980353229)) (node (lf 3178773) (lf 6936714439023520940044) (lf 3178773) (lf 3178773))) (node (node (lf 14026940559) (lf 963882479503720524) (lf 14026940559) (lf 14026940559)) (node (lf 112163609419908) (lf 9372080991117006307372) (lf 112163609419908) (lf 112163609419908)) (node (lf 1908841) (lf 1022398488668962828) (lf 1908841) (lf 1908841)) (node (lf 3293511) (lf 936845484885409824) (lf 3293511) (lf 3293511))) (node (node (lf 12684796045) (lf 1080981567373705302) (lf 12684796045) (lf 12684796045)) (node (lf 8117504253868195217548) (lf 112155823800372) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7449731119) (lf 1022438071759241238) (lf 7449731119) (lf 7449731119)) (node (lf 3539315) (lf 8560262132181328658494) (lf 3539315) (lf 3539315))) (node (node (lf 3959775243) (lf 119857371365422) (lf 3959775243) (lf 3959775243)) (node (lf 102762974708232082422267924) (lf 1144046255204073526) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16577781975) (lf 936845487771353136) (lf 16577781975) (lf 16577781975)) (lf 139648581034110))) (node (node (node (lf 1646725) (lf 102263641554998) (lf 1646725) (lf 1646725)) (node (lf 9224218816401005428890) (lf 837764092583591980) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 14967038111) (lf 9372026966613175435342) (lf 14967038111) (lf 14967038111)) (node (lf 3293473) (lf 6936714440123032567822) (lf 3293473) (lf 3293473))) (node (node (lf 14161207443) (lf 1144026464598868044) (lf 14161207443) (lf 14161207443)) (node (lf 5973286983) (lf 1080966172666970158) (lf 5973286983) (lf 5973286983)) (node (lf 909387) (lf 1022398488803180558) (lf 909387) (lf 909387)) (node (lf 3424597) (lf 8191102056431446442020) (lf 3424597) (lf 3424597))) (node (node (lf 999886538786652302) (lf 1144034161180262490) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 122609573945547) (lf 1080983764853276724) (lf 122609573945547) (lf 122609573945547)) (node (lf 1085498367919587504) (lf 124806381305888) (lf 1085498367919587504) (lf 1085498367919587504)) (lf 3441023)) (node (node (lf 97318390292645) (lf 102265185058870) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038389123694614) (lf 9371873833230728282170) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 2056379) (lf 1022435875286089788) (lf 2056379) (lf 2056379)) (lf 94566926286892)))) (node (node (node (node (lf 1597573) (lf 5637521413) (lf 1597573) (lf 1597573)) (node (lf 91277957943850287122169870) (lf 927853684028194892) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 52233044189211) (lf 9298194943326812946490) (lf 52233044189211) (lf 52233044189211)) (node (lf 9408965512754617893054) (lf 1022431477910601798) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 11610988683) (lf 139647037456438) (lf 11610988683) (lf 11610988683)) (node (lf 69823216672815) (lf 837764095402262572) (lf 69823216672815) (lf 69823216672815)) (node (lf 14765719760) (lf 8855419057754612645974) (lf 14765719760) (lf 14765719760)) (node (lf 3244337) (lf 7674638249566820237332) (lf 3244337) (lf 3244337))) (node (node (lf 5972893719) (lf 117656804573268) (lf 5972893719) (lf 5972893719)) (node (lf 6107553867) (lf 119853479051310) (lf 6107553867) (lf 6107553867)) (node (lf 1663147) (lf 124804502126612) (lf 1663147) (lf 1663147)) (node (lf 3514795) (lf 8117459196424061763622) (lf 3514795) (lf 3514795))) (node (node (lf 88255274378863047984037892) (lf 1144040758115811430) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14027448465) (lf 963882476215304246) (lf 14027448465) (lf 14027448465)) (node (lf 2023635) (lf 1130511269615927332) (lf 2023635) (lf 2023635)) (lf 10604306484))) (node (node (node (lf 565253) (lf 139646903238702) (lf 565253) (lf 565253)) (node (lf 12550824099) (lf 1144027565653999694) (lf 12550824099) (lf 12550824099)) (node (lf 9224371956382669815962) (lf 1144026463994544204) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3260681) (lf 1130531064717836382) (lf 3260681) (lf 3260681))) (node (node (lf 1140973581) (lf 1080966174210916410) (lf 1140973581) (lf 1140973581)) (node (lf 8338874188302428700867) (lf 1144008871808499756) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 65428391796839) (lf 9372026973210245202010) (lf 65428391796839) (lf 65428391796839)) (node (lf 3547567) (lf 7674692293861860409366) (lf 3547567) (lf 3547567))) (node (node (lf 14698111115) (lf 139646433132549) (lf 14698111115) (lf 14698111115)) (node (lf 51132727140421) (lf 138546787041332) (lf 51132727140421) (lf 51132727140421)) (node (lf 16980484301) (lf 1022401787874983958) (lf 16980484301) (lf 16980484301)) (node (lf 3391851) (lf 7969876248729490063420) (lf 3391851) (lf 3391851))) (node (node (lf 2751782949) (lf 94568604008492) (lf 2751782949) (lf 2751782949)) (node (lf 14430134467) (lf 1144031961552699446) (lf 14430134467) (lf 14430134467)) (node (lf 8523800679) (lf 1130522264866586662) (lf 8523800679) (lf 8523800679)) (lf 10604019717))) (node (node (node (lf 139269) (lf 126452763508788) (lf 139269) (lf 139269)) (node (lf 11437512784544503578662) (lf 1080983767940464730) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1826911) (lf 9372081008709192351820) (lf 1826911) (lf 1826911)) (node (lf 3326229) (lf 7674638245168773726220) (lf 3326229) (lf 3326229))) (node (node (lf 936845489248256140) (lf 112159112331340) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 98530627489893313900199942) (lf 138546787024942) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 62129454227497) (lf 1022407284762116108) (lf 62129454227497) (lf 62129454227497)) (node (lf 3457357) (lf 990900775847247904) (lf 3457357) (lf 3457357))) (node (node (lf 103364428988556) (lf 1144031962157006934) (lf 103364428988556) (lf 103364428988556)) (node (lf 8707854109071898083468) (lf 1144026463994478644) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 17114718439) (lf 1022407285701640218) (lf 17114718439) (lf 17114718439)) (node (lf 3187075) (lf 8191291225207982391364) (lf 3187075) (lf 3187075))) (node (node (lf 12550758539) (lf 138549069316142) (lf 12550758539) (lf 12550758539)) (node (lf 52232775721043) (lf 7896125300132025040954) (lf 52232775721043) (lf 52232775721043)) (node (lf 2007273) (lf 990888681689284656) (lf 2007273) (lf 2007273)) (lf 94567060111404))) (node (node (node (lf 1006739467) (lf 5637586949) (lf 1006739467) (lf 1006739467)) (node (lf 68723570860085) (lf 94563637559340) (lf 68723570860085) (lf 68723570860085)) (node (lf 122610245099679) (lf 1035945568885194836) (lf 122610245099679) (lf 122610245099679)) (node (lf 3195173) (lf 7674638246268285353998) (lf 3195173) (lf 3195173))) (node (node (lf 1220629) (lf 981897977524863054) (lf 1220629) (lf 1220629)) (node (lf 7047028805) (lf 963882476215304238) (lf 7047028805) (lf 7047028805)) (node (lf 1007659) (lf 1022408384407977998) (lf 1007659) (lf 1007659)) (node (lf 3359063) (lf 8117414159328276348964) (lf 3359063) (lf 3359063))) (node (node (lf 158331889188880) (lf 131948912345093) (lf 158331889188880) (lf 158331889188880)) (node (lf 8781650092566125297862) (lf 131948912345140) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 958563) (lf 124807857881120) (lf 958563) (lf 958563)) (lf 3211649)) (node (node (lf 97318390243469) (lf 117658348077110) (lf 97318390243469) (lf 97318390243469)) (node (lf 122609976533143) (lf 1080966172667183162) (lf 122609976533143) (lf 122609976533143)) (node (lf 8389369917) (lf 1130531062436134972) (lf 8389369917) (lf 8389369917)) (lf 1035922481355735084)))) (node (node (node (node (lf 1597575) (lf 119855827861550) (lf 1597575) (lf 1597575)) (node (lf 62125695688749) (lf 112160790052940) (lf 62125695688749) (lf 62125695688749)) (node (lf 52232909840411) (lf 9372080998813587701818) (lf 52232909840411) (lf 52232909840411)) (node (lf 25770836080) (lf 1130524466037358662) (lf 25770836080) (lf 25770836080))) (node (node (lf 13758734477) (lf 927843786880041018) (lf 13758734477) (lf 13758734477)) (node (lf 140200551866527) (lf 7600977387255553949740) (lf 140200551866527) (lf 140200551866527)) (node (lf 811043) (lf 1135024762163855446) (lf 811043) (lf 811043)) (node (lf 3522869) (lf 7969840197942238478356) (lf 3522869) (lf 3522869))) (node (node (lf 1269787) (lf 6711574533) (lf 1269787) (lf 1269787)) (node (lf 13758980291) (lf 1144034160575987758) (lf 13758980291) (lf 13758980291)) (node (lf 8389533805) (lf 1022420479438716948) (lf 8389533805) (lf 8389533805)) (node (lf 3457381) (lf 8191345251910836518950) (lf 3457381) (lf 3457381))) (node (node (lf 94569074278532) (lf 1135039056553410672) (lf 94569074278532) (lf 94569074278532)) (node (lf 14027432081) (lf 1144026463994478646) (lf 14027432081) (lf 14027432081)) (node (lf 1859795) (lf 1022439172210409508) (lf 1859795) (lf 1859795)) (lf 112160789856261))) (node (node (node (lf 1613957) (lf 102263641554996) (lf 1613957) (lf 1613957)) (node (lf 29140480991253) (lf 126454441230420) (lf 29140480991253) (lf 29140480991253)) (node (lf 68725718605901) (lf 9298122895628379537484) (lf 68725718605901) (lf 68725718605901)) (node (lf 3195149) (lf 8190993956846249820172) (lf 3195149) (lf 3195149))) (node (node (lf 2214731789) (lf 1144016568860000314) (lf 2214731789) (lf 2214731789)) (node (lf 55531042054213) (lf 9298140892434703007788) (lf 55531042054213) (lf 55531042054213)) (node (lf 108203214782563847118798918) (lf 1135039055815114852) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3490115) (lf 8560226081394077073430) (lf 3490115) (lf 3490115))) (node (node (lf 120409073901723) (lf 981902372551442437) (lf 120409073901723) (lf 120409073901723)) (node (lf 59928551661581) (lf 963872580610506804) (lf 59928551661581) (lf 59928551661581)) (node (lf 8523751535) (lf 1130494776001740822) (lf 8523751535) (lf 8523751535)) (node (lf 3539307) (lf 8191291220809935880252) (lf 3539307) (lf 3539307))) (node (node (lf 7046766629) (lf 1144008873956327468) (lf 7046766629) (lf 7046766629)) (node (lf 981902380672499858) (lf 1135026961187029046) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 7986798647) (lf 846773493613166640) (lf 7986798647) (lf 7986798647)) (lf 126454441484390))) (node (node (node (lf 204817) (lf 138546787024901) (lf 204817) (lf 204817)) (node (lf 32439015923739) (lf 138549069316196) (lf 32439015923739) (lf 32439015923739)) (node (lf 69825364418639) (lf 1135020364117213262) (lf 69825364418639) (lf 69825364418639)) (node (lf 3277079) (lf 8560226075896518934540) (lf 3277079) (lf 3277079))) (node (node (lf 1812127763) (lf 1080976069681348684) (lf 1812127763) (lf 1812127763)) (node (lf 127008023109831) (lf 131948911968302) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257865) (lf 1022421578413490188) (lf 15638257865) (lf 15638257865)) (node (lf 3457359) (lf 990910671452045344) (lf 3457359) (lf 3457359))) (node (node (lf 120958896734348) (lf 1035947767908483077) (lf 120958896734348) (lf 120958896734348)) (node (lf 61029271347279) (lf 1144027563506122804) (lf 61029271347279) (lf 61029271347279)) (node (lf 62129856913489) (lf 1022421579353014298) (lf 62129856913489) (lf 62129856913489)) (node (lf 3416479) (lf 8117540278809540624454) (lf 3416479) (lf 3416479))) (node (node (lf 26941055082509) (lf 112160789856308) (lf 26941055082509) (lf 26941055082509)) (node (lf 65427317923927) (lf 8855355991966666555450) (lf 65427317923927) (lf 65427317923927)) (node (lf 2056315) (lf 855787289937690684) (lf 2056315) (lf 2056315)) (lf 918828890909671468))) (node (node (node (lf 2885804043) (lf 119855827861558) (lf 2885804043) (lf 2885804043)) (node (lf 1423205656064114732) (lf 1080958476085526572) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 140202699579551) (lf 119853479051348) (lf 140202699579551) (lf 140202699579551)) (node (lf 3326245) (lf 8560136005003482988558) (lf 3326245) (lf 3326245))) (node (node (lf 10182981044251920580612) (lf 1035941170838618117) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 13490512069) (lf 1144026463994478638) (lf 13490512069) (lf 13490512069)) (node (lf 1941731) (lf 882783598934523918) (lf 1941731) (lf 1941731)) (node (lf 3211609) (lf 7010555472807673069606) (lf 3211609) (lf 3211609))) (node (node (lf 158331889188880) (lf 138547391594596) (lf 158331889188880) (lf 158331889188880)) (node (lf 8781650092566125265038) (lf 1135039055815114804) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 974899) (lf 124809334456352) (lf 974899) (lf 974899)) (lf 9060073477)) (node (node (lf 6936768500368374268044) (lf 138549069316150) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 9076770979996205891734) (lf 8855401027962940342330) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 1139548161054572732) (lf 1022431477373730878) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 1144008871808172037))))) (node (node (node (node (node (lf 286731) (lf 8925921326) (lf 286731) (lf 286731)) (node (lf 8707709976289488437388) (lf 963872585442574394) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 48934106603545) (lf 8855419042361449857082) (lf 48934106603545) (lf 48934106603545)) (node (lf 115457101795695841518534718) (lf 1022425980218163268) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 13624270987) (lf 126452897726518) (lf 13624270987) (lf 13624270987)) (node (lf 1548461) (lf 1035922479140749356) (lf 1548461) (lf 1548461)) (node (lf 14967054545) (lf 138546787418196) (lf 14967054545) (lf 14967054545)) (node (lf 3440941) (lf 8191237152325639897102) (lf 3440941) (lf 3440941))) (node (node (lf 118208171532435) (lf 1135020364721520718) (lf 118208171532435) (lf 118208171532435)) (node (lf 14564270277) (lf 117653516222510) (lf 14564270277) (lf 14564270277)) (node (lf 2056431) (lf 1022431474152505358) (lf 2056431) (lf 2056431)) (node (lf 3391835) (lf 7231979452087373643814) (lf 3391835) (lf 3391835))) (node (node (lf 87650737709102135901454371) (lf 1080990361923141637) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 12396576851988690042896) (lf 981886979388424246) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 2023669) (lf 792723701014855716) (lf 2023669) (lf 2023669)) (lf 126452897726469))) (node (node (node (lf 1597587) (lf 126450682675207) (lf 1597587) (lf 1597587)) (node (lf 132503030833297) (lf 113260301549646) (lf 132503030833297) (lf 132503030833297)) (node (lf 104576584816600607743361050) (lf 9371873843126332932172) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3326211) (lf 1044959922079203408) (lf 3326211) (lf 3326211))) (node (node (lf 113810124972175) (lf 981886982408585274) (lf 113810124972175) (lf 113810124972175)) (node (lf 1548465) (lf 927836087949836332) (lf 1548465) (lf 1548465)) (node (lf 57731139018789) (lf 9372081014206750490710) (lf 57731139018789) (lf 57731139018789)) (node (lf 3391803) (lf 7674728321559367811092) (lf 3391803) (lf 3391803))) (node (node (lf 10671579283) (lf 126452897726548) (lf 10671579283) (lf 10671579283)) (node (lf 14698504387) (lf 1135039055815114798) (lf 14698504387) (lf 14698504387)) (node (lf 7315693613) (lf 1022425976996937748) (lf 7315693613) (lf 7315693613)) (node (lf 3424615) (lf 7674737344151785357360) (lf 3424615) (lf 3424615))) (node (node (lf 88859811084653856798556166) (lf 1144052852743716988) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1728595) (lf 119852807913526) (lf 1728595) (lf 1728595)) (node (lf 8389566565) (lf 1022421580158320678) (lf 8389566565) (lf 8389566565)) (lf 113260301967438))) (node (node (node (lf 581639) (lf 117656804573236) (lf 581639) (lf 581639)) (node (lf 11363716796102272647188) (lf 117658348191830) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 139103053766861) (lf 9371927886321861476428) (lf 139103053766861) (lf 139103053766861)) (node (lf 3211535) (lf 792710503452639244) (lf 3211535) (lf 3211535))) (node (node (lf 5436219409) (lf 112159112200268) (lf 5436219409) (lf 5436219409)) (node (lf 918844288368394372) (lf 1144008871808630828) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 8781695141208057757862) (lf 9372081028500401651824) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211591) (lf 747687700647411744) (lf 3211591) (lf 3211591))) (node (node (lf 12684845197) (lf 1035945570965700694) (lf 12684845197) (lf 12684845197)) (node (lf 100344827939107644646129676) (lf 1135009369000722484) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 7449927727) (lf 1022425977131155478) (lf 7449927727) (lf 7449927727)) (node (lf 3424627) (lf 8117459209618201296958) (lf 3424627) (lf 3424627))) (node (node (lf 3959791659) (lf 113260301500462) (lf 3959791659) (lf 3959791659)) (node (lf 48933972254741) (lf 139646433263670) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023639) (lf 1130512369932877872) (lf 2023639) (lf 2023639)) (lf 138549069389948))) (node (node (node (lf 1187975) (lf 139646432870407) (lf 1187975) (lf 1187975)) (node (lf 9224227824150620029098) (lf 1144046257351671920) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14967070879) (lf 1135020364117344334) (lf 14967070879) (lf 14967070879)) (node (lf 3178785) (lf 990869989521358862) (lf 3178785) (lf 3178785))) (node (node (lf 14161191059) (lf 1144026463994478597) (lf 14161191059) (lf 14161191059)) (node (lf 1646665) (lf 963872580610506798) (lf 1646665) (lf 1646665)) (node (lf 892971) (lf 1022435872064864268) (lf 892971) (lf 892971)) (node (lf 3260753) (lf 7231871364596804927524) (lf 3260753) (lf 3260753))) (node (node (lf 122606218043535) (lf 1135026961791287386) (lf 122606218043535) (lf 122606218043535)) (node (lf 100949364644900102929465358) (lf 1080981565829988404) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507057856689) (lf 1044959918455324698) (lf 132507057856689) (lf 132507057856689)) (lf 3359103)) (node (node (lf 90673421184014633310388236) (lf 131951999451188) (lf 90673421184014633310388236) (lf 90673421184014633310388236)) (node (lf 65426780905495) (lf 8486430117691059191866) (lf 65426780905495) (lf 65426780905495)) (node (lf 2072827) (lf 1022425979681292348) (lf 2072827) (lf 2072827)) (lf 963864887317676076)))) (node (node (node (node (lf 1138821) (lf 112159112134702) (lf 1138821) (lf 1138821)) (node (lf 25841409253391) (lf 1080966175754420282) (lf 25841409253391) (lf 25841409253391)) (node (lf 1777865) (lf 1135009369001066554) (lf 1777865) (lf 1777865)) (node (lf 1148555360443678910) (lf 1022438074846249028) (lf 1148555360443678910) (lf 1148555360443678910))) (node (node (lf 9887797105876965343236) (lf 138547391594550) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638576148527) (lf 837764094328520748) (lf 34638576148527) (lf 34638576148527)) (node (lf 14899970264) (lf 1135039055815114836) (lf 14899970264) (lf 14899970264)) (node (lf 3440943) (lf 6125057704176870785044) (lf 3440943) (lf 3440943))) (node (node (lf 117658348609670) (lf 1144027563506122759) (lf 117658348609670) (lf 117658348609670)) (node (lf 1663051) (lf 139646433132590) (lf 1663051) (lf 1663051)) (node (lf 1859755) (lf 1044959917650018318) (lf 1859755) (lf 1859755)) (node (lf 3539291) (lf 7674728331454972461094) (lf 3539291) (lf 3539291))) (node (node (lf 55528894308389) (lf 1135033558861054054) (lf 55528894308389) (lf 55528894308389)) (node (lf 14027448521) (lf 1144016568389681206) (lf 14027448521) (lf 14027448521)) (node (lf 2007219) (lf 1022421580024102948) (lf 2007219) (lf 2007219)) (lf 10604290094))) (node (node (node (lf 106501) (lf 138546786975749) (lf 106501) (lf 106501)) (node (lf 3691421747) (lf 1035941174596911182) (lf 3691421747) (lf 3691421747)) (node (lf 9224371956933029675162) (lf 1035940071327039564) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3383707) (lf 1022439175968505948) (lf 3383707) (lf 3383707))) (node (node (lf 927828394321764486) (lf 1035930177802911802) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 13356277955) (lf 1035922479140995116) (lf 13356277955) (lf 13356277955)) (node (lf 107598678058756990325784612) (lf 9298194960918998990938) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (node (lf 3522875) (lf 7231871356900223533078) (lf 3522875) (lf 3522875))) (node (node (lf 12550627475) (lf 138546787287045) (lf 12550627475) (lf 12550627475)) (node (lf 51132458688581) (lf 117653515976756) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980517101) (lf 1022438071625023508) (lf 16980517101) (lf 16980517101)) (node (lf 3309929) (lf 8560289146082511536176) (lf 3309929) (lf 3309929))) (node (node (lf 126455045701766) (lf 94568603615276) (lf 126455045701766) (lf 126455045701766)) (node (lf 6107586627) (lf 1035945568885194806) (lf 6107586627) (lf 6107586627)) (node (lf 7852564533) (lf 1130512369261789222) (lf 7852564533) (lf 7852564533)) (lf 117658348462166))) (node (node (node (lf 1630343) (lf 8926298164) (lf 1630343) (lf 1630343)) (node (lf 30239992635415) (lf 1144031963700510806) (lf 30239992635415) (lf 30239992635415)) (node (lf 1810637) (lf 9371981929517390020684) (lf 1810637) (lf 1810637)) (node (lf 3195157) (lf 6936723446222775697420) (lf 3195157) (lf 3195157))) (node (node (lf 11879456909) (lf 981896874993221637) (lf 11879456909) (lf 11879456909)) (node (lf 1630279) (lf 102258474123310) (lf 1630279) (lf 1630279)) (node (lf 62129454243941) (lf 1022399588180606988) (lf 62129454243941) (lf 62129454243941)) (node (lf 3342663) (lf 1044931877552914464) (lf 3342663) (lf 3342663))) (node (node (lf 14832279693) (lf 1135024762163740677) (lf 14832279693) (lf 14832279693)) (node (lf 8707800064226900869260) (lf 963882476215304244) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16175194343) (lf 1022439171270885398) (lf 16175194343) (lf 16175194343)) (node (lf 3252619) (lf 7674737355146901635140) (lf 3252619) (lf 3252619))) (node (node (lf 11611234467) (lf 10604019758) (lf 11611234467) (lf 11611234467)) (node (lf 102762974726246480931749908) (lf 1144052852273938486) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577798361) (lf 1130517867491098672) (lf 16577798361) (lf 16577798361)) (lf 94566925844524))) (node (node (node (lf 1646737) (lf 112159112134710) (lf 1646737) (lf 1646737)) (node (lf 9224227823600260169882) (lf 981879282806931500) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 17114587343) (lf 9372081009808703979598) (lf 17114587343) (lf 17114587343)) (node (lf 3326241) (lf 7674584203072756809742) (lf 3326241) (lf 3326241))) (node (node (lf 12013756563) (lf 113255335444485) (lf 12013756563) (lf 12013756563)) (node (lf 7047028807) (lf 1135009369000722478) (lf 7047028807) (lf 7047028807)) (node (lf 909355) (lf 1130485979371716622) (lf 909355) (lf 909355)) (node (lf 3473749) (lf 7674638258362913259556) (lf 3473749) (lf 3473749))) (node (node (lf 999903581552459926) (lf 126450683117573) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 122609573945543) (lf 1135026961187029044) (lf 122609573945543) (lf 122609573945543)) (node (lf 1085498367919390896) (lf 124807186710560) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 3473791)) (node (node (lf 103915728511147) (lf 112160789856310) (lf 103915728511147) (lf 103915728511147)) (node (lf 122610110881991) (lf 963872580610719802) (lf 122610110881991) (lf 122610110881991)) (node (lf 2072701) (lf 1130522266342981692) (lf 2072701) (lf 2072701)) (lf 94567060504620)))) (node (node (node (node (lf 1138823) (lf 8926167086) (lf 1138823) (lf 1138823)) (node (lf 91277957943849737030778894) (lf 112160789921868) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 51133398278219) (lf 9371981919621785370682) (lf 51133398278219) (lf 51133398278219)) (node (lf 8523849841) (lf 1022435875957178438) (lf 8523849841) (lf 8523849841))) (node (node (lf 11611021453) (lf 918836587491065914) (lf 11611021453) (lf 11611021453)) (node (lf 12819325087) (lf 8486340038001930223660) (lf 12819325087) (lf 12819325087)) (node (lf 827491) (lf 9298140915524447191126) (lf 827491) (lf 827491)) (node (lf 3375413) (lf 8560081965106489327636) (lf 3375413) (lf 3375413))) (node (node (lf 2214797333) (lf 119852807913477) (lf 2214797333) (lf 2214797333)) (node (lf 6107521091) (lf 1035947767908483118) (lf 6107521091) (lf 6107521091)) (node (lf 9224444023323630321834) (lf 1022407285298987028) (lf 9224444023323630321834) (lf 9224444023323630321834)) (node (lf 3375461) (lf 8191246172719034187814) (lf 3375461) (lf 3375461))) (node (node (lf 88255274414891845003001860) (lf 1144040758250029158) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 132505178595473) (lf 981896874993221686) (lf 132505178595473) (lf 132505178595473)) (node (lf 2023603) (lf 1022425978070679588) (lf 2023603) (lf 2023603)) (lf 10604290102))) (node (node (node (lf 1155205) (lf 139647037456430) (lf 1155205) (lf 1155205)) (node (lf 12550824083) (lf 117658348077140) (lf 12550824083) (lf 12550824083)) (node (lf 1810525) (lf 8043744298613848326220) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 7010402336126691033100) (lf 3293449) (lf 3293449))) (node (node (lf 2214731791) (lf 1135009369000722437) (lf 2214731791) (lf 2214731791)) (node (lf 1613893) (lf 963864884968865836) (lf 1613893) (lf 1613893)) (node (lf 65427989127239) (lf 9372081016405773746266) (lf 65427989127239) (lf 65427989127239)) (node (lf 3359043) (lf 8117423158830949711894) (lf 3359043) (lf 3359043))) (node (node (lf 14698373275) (lf 139646903238740) (lf 14698373275) (lf 14698373275)) (node (lf 44535388872717) (lf 139646432886836) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980484269) (lf 124804636344342) (lf 16980484269) (lf 16980484269)) (node (lf 3441003) (lf 8117450201319434911804) (lf 3441003) (lf 3441003))) (node (node (lf 3288670247) (lf 1035922482899238956) (lf 3288670247) (lf 3288670247)) (node (lf 14430134419) (lf 119853479051318) (lf 14430134419) (lf 14430134419)) (node (lf 8523800663) (lf 1130524463889874982) (lf 8523800663) (lf 8523800663)) (lf 10604290148))) (node (node (node (lf 204805) (lf 126452897726516) (lf 204805) (lf 204805)) (node (lf 93696104730988573316399126) (lf 1135026963469008986) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 52232909938767) (lf 981897974504915022) (lf 52232909938767) (lf 52232909938767)) (node (lf 3162391) (lf 8560081960708442816524) (lf 3162391) (lf 3162391))) (node (node (lf 1204243) (lf 1035940071326973957) (lf 1204243) (lf 1204243)) (node (lf 98531217785703672605851654) (lf 139646432870446) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13282160193960348811304) (lf 1022408384273760268) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3490125) (lf 999907975236206624) (lf 3490125) (lf 3490125))) (node (node (lf 120956615032972) (lf 119853479051269) (lf 120956615032972) (lf 120956615032972)) (node (lf 1695823) (lf 113255335444532) (lf 1695823) (lf 1695823)) (node (lf 16040911055) (lf 1022408385213284378) (lf 16040911055) (lf 16040911055)) (node (lf 3219847) (lf 8560226106682844512324) (lf 3219847) (lf 3219847))) (node (node (lf 1417261) (lf 139648580960302) (lf 1417261) (lf 1417261)) (node (lf 48934106587207) (lf 8043699252721969889338) (lf 48934106587207) (lf 48934106587207)) (node (lf 2007257) (lf 1022438073504071728) (lf 2007257) (lf 2007257)) (lf 94566925910060))) (node (node (node (lf 1812045835) (lf 8926167094) (lf 1812045835) (lf 1812045835)) (node (lf 68723570860077) (lf 963864884029063212) (lf 68723570860077) (lf 68723570860077)) (node (lf 140202699612367) (lf 1080981565829988436) (lf 140202699612367) (lf 140202699612367)) (node (lf 3227941) (lf 8117360104038119899150) (lf 3227941) (lf 3227941))) (node (node (lf 46732801122323) (lf 113256409186309) (lf 46732801122323) (lf 46732801122323)) (node (lf 5973352521) (lf 981896874993221678) (lf 5973352521) (lf 5973352521)) (node (lf 614443) (lf 1022413881966198798) (lf 614443) (lf 614443)) (node (lf 3424599) (lf 7674701308757696561188) (lf 3424599) (lf 3424599))) (node (node (lf 158331889188880) (lf 131950321729636) (lf 158331889188880) (lf 158331889188880)) (node (lf 8191291231262545068174) (lf 138546787418164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1007735) (lf 114355853721632) (lf 1007735) (lf 1007735)) (lf 3244417)) (node (node (lf 130304007577765) (lf 119857371365430) (lf 130304007577765) (lf 130304007577765)) (node (lf 9076798002144061571270) (lf 1135009369000935482) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 114852565098911132447113276) (lf 1022424880303865918) (lf 114852565098911132447113276) (lf 114852565098911132447113276)) (lf 1080958477495304236)))) (node (node (node (node (lf 1204363) (lf 8926298158) (lf 1204363) (lf 1204363)) (node (lf 11216124826914795094032) (lf 1035940075085283404) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 50033349713947) (lf 927853679062138956) (lf 50033349713947) (lf 50033349713947)) (node (lf 3162371) (lf 1022439174492110918) (lf 3162371) (lf 3162371))) (node (node (lf 7527046280383705464964) (lf 102263507550266) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 139650796044446) (lf 7896125292435443646508) (lf 139650796044446) (lf 139650796044446)) (node (lf 1892579) (lf 1144031961552814166) (lf 1892579) (lf 1892579)) (node (lf 3408183) (lf 8117414150532183326740) (lf 3408183) (lf 3408183))) (node (node (lf 50031738707987) (lf 8926298196) (lf 50031738707987) (lf 50031738707987)) (node (lf 14698520779) (lf 126450683117614) (lf 14698520779) (lf 14698520779)) (node (lf 7584194637) (lf 1130506870495608852) (lf 7584194637) (lf 7584194637)) (node (lf 3506533) (lf 8117414165925346115632) (lf 3506533) (lf 3506533))) (node (node (lf 11544076420) (lf 1144046255673950320) (lf 11544076420) (lf 11544076420)) (node (lf 132505178579089) (lf 113255335444534) (lf 132505178579089) (lf 132505178579089)) (node (lf 1859763) (lf 1044959919126413348) (lf 1859763) (lf 1859763)) (lf 112160790323276))) (node (node (node (lf 1105927) (lf 112159112134708) (lf 1105927) (lf 1105927)) (node (lf 33538661720085) (lf 131951999451220) (lf 33538661720085) (lf 33538661720085)) (node (lf 68725718556749) (lf 9371909871923351961676) (lf 68725718556749) (lf 68725718556749)) (node (lf 3244301) (lf 666609712812425228) (lf 3244301) (lf 3244301))) (node (node (lf 3288473613) (lf 1144016568994218042) (lf 3288473613) (lf 3288473613)) (node (lf 55531042086981) (lf 9371927868729675431980) (lf 55531042086981) (lf 55531042086981)) (node (lf 108203214782563847118798886) (lf 1144046255204073572) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3195205) (lf 8191345243114743496726) (lf 3195205) (lf 3195205))) (node (node (lf 8043618172539877081226) (lf 981902375571374166) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 100344827939109294114947140) (lf 981886979388424244) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7584211023) (lf 1022413882503069718) (lf 7584211023) (lf 7584211023)) (node (lf 3285391) (lf 8117540273311982485564) (lf 3285391) (lf 3285391))) (node (node (lf 7046832169) (lf 10603626542) (lf 7046832169) (lf 7046832169)) (node (lf 51132995625029) (lf 1144034160575987766) (lf 51132995625029) (lf 51132995625029)) (node (lf 7986667575) (lf 1022420481317765168) (lf 7986667575) (lf 7986667575)) (lf 126454441500774))) (node (node (node (lf 335889) (lf 138547391594548) (lf 335889) (lf 335889)) (node (lf 94905178124558541550665770) (lf 139648580960356) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1576329145188270158) (lf 8855401038958056620110) (lf 1576329145188270158) (lf 1576329145188270158)) (node (lf 3326231) (lf 7674512145478718750734) (lf 3326231) (lf 3326231))) (node (node (lf 3422740499) (lf 1080976069815566412) (lf 3422740499) (lf 3422740499)) (node (lf 7896134315035445444742) (lf 138546787041326) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175145161) (lf 1022424876948422668) (lf 16175145161) (lf 16175145161)) (node (lf 3490127) (lf 999920069864292384) (lf 3490127) (lf 3490127))) (node (node (lf 105014032031887) (lf 1035947770123173978) (lf 105014032031887) (lf 105014032031887)) (node (lf 52232238784527) (lf 119852807913524) (lf 52232238784527) (lf 52232238784527)) (node (lf 7584161873) (lf 1022424877887946778) (lf 7584161873) (lf 7584161873)) (node (lf 3441021) (lf 8191345269503022563398) (lf 3441021) (lf 3441021))) (node (node (lf 33538393350157) (lf 113260301500468) (lf 33538393350157) (lf 33538393350157)) (node (lf 52232775720983) (lf 9298077849736501100602) (lf 52232775720983) (lf 52232775720983)) (node (lf 1024123) (lf 1022421581634715708) (lf 1024123) (lf 1024123)) (lf 918828891043889196))) (node (node (node (lf 9597722763) (lf 6711328773) (lf 9597722763) (lf 9597722763)) (node (lf 12685107373) (lf 1144008871808237612) (lf 12685107373) (lf 12685107373)) (node (lf 140202699514015) (lf 1080983764853276756) (lf 140202699514015) (lf 140202699514015)) (node (lf 3211559) (lf 7231979438893234110478) (lf 3211559) (lf 3211559))) (node (node (lf 10000416900) (lf 1035941173053407310) (lf 10000416900) (lf 10000416900)) (node (lf 14027399367) (lf 113255335444526) (lf 14027399367) (lf 14027399367)) (node (lf 2056429) (lf 1022424877082640398) (lf 2056429) (lf 2056429)) (node (lf 3227993) (lf 8117360117232259432486) (lf 3227993) (lf 3227993))) (node (node (lf 2617548835) (lf 138547525812324) (lf 2617548835) (lf 2617548835)) (node (lf 8781650092016033906830) (lf 1144046255204073524) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 811091) (lf 124809468690464) (lf 811091) (lf 811091)) (lf 9060139013)) (node (node (lf 8707709976289488486564) (lf 139648580960310) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 9076798002144061472918) (lf 9298122885732774887482) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 1139548160517701820) (lf 1022435875420307518) (lf 1139548160517701820) (lf 1139548160517701820)) (lf 1144008872278605868))))))
set_option maxRecDepth 524288 in
private def p26126 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xa545774da985220a3c5954d918bd217b42c4cb8d0b122f3a6c6c2c90a0e37d42b784db10a22d042898d8d1b2201c47ce801b132222440cd883303fe06941508da89b23141c8074d8d833e401c2f688bb0ff6218413981911b1a0a846c850198b6a16f45e75017846208cc59a46a18ea61a8280ac5af20271d4c3a385848dff1d3c37f46458eaa1912802c74f0cd5400e8029003192d401622c845d18c937d61648b411be93ef67e386069f4311542494df589b637d42f682a5200206c445d89911066224468fc2931a3d38d67fa86aa9c3b018c319874f0cd605da6fac5e91be938161478bce9bf716ec1f48fbd097937d64d590009bcb1d5c31e4cfb852216261498ade859321445a085eb0bd2164428385890ada15ac2ed80d319f637940388969059226aa6dbc2730ff50b2600e839b090e0e4c24488e5059224246db89329bcb16242c885db0bd617a401e8967134e0e6c24383930912238c48389311b6f0afc22d84391eb133ee2f68cfb00760a9c11282a51bca37046db883b0fb206446c84de5807600f46fa8d8d094e37926dbc5ed1b6e3704405829510d5370613b82750fa536de2f485ed0ffe09dc45e4cfb81a616242c885db0bd2166428385ed00e23e7400d804f098a0a9c11282a50332369467d8dc11b6e225445f828f106d36de2fa86051bf612246db4dfb809e37ec25d84891c3937ee2438e349b8338146d484bb1bf53696458899710ae221c3fa819104ea0a447784d1f834a36a20ccc225033133ee6fa8da5097637a2428c85116831644283858909be15ac441c30b0bb5214667d8883202e17a42f688511b8208a480282a520160a4c6f0485184522142441ccfb0a26141c2f6856f0ada136c2ec90191106214406882031a3e404c5a04d1f84ea4052428c85100e222ac13a884e90a322b413a885091070e8c0d78da51a3e25cc44181a51041347e6f780711f4200f468f8de5078e247a80cc97d12fe401a80bc97d12fe400280ac85116ee213c13b8071200229ec04b8202a02709e454a500f874615ba4acc95b12b201c2802c821103e40026e0c8ad1156400267dd005201e137c26d85eb0bba141c2f682a1054e15bc80983a3035e33ec4ac88ab12e2220440f8291039206946e050138bd240526e0c5b50a860e6c1c988d511f214a4189821699f701c48098049104237046d4820b19f540561d1900aa02717a480585ed00e222b41498820a02318cc3a786e4a01f141c806c2a70ad919de3a78676a017260c4c28070a00b401452e5009819a01c2802c97f12fa0e842f48cc10bda303c80285dd0a0e15ac26684db0bb232e42da85430932124c22a846d08e2181c64e8c670ede3fd47f543a18742401e1d18070a00b0a4c590500388b63182800c22900e13fc62f58431085e14247f84f8582563e127ffc6af0d6a1c3a7fec5e90b92155430746f78ea61bda7fdc0d300e13fe635a86ae9fef1a8c7fac7410e513ee627c8fb90d553ede2f282911f6d3fce7c587589fe3165430a4fbf89323efa7f7c0cb01553fb6286859d08653fae16984bc9fd314bc2fd4fe7871a0de27f2c31b06953f2e18480709ecf17b47b3826d1ed208d411b8fca8cc31d5433046358c6a018a7b3c5ed0a2a074c0ea8f669fc714c42b54fe1844a0aa27efc73909f13f762a8860c9f9317b42d08235046e3f2421a475b8bda111409b8431085e14542d0826e8c5318a43ad4fdb8a72027410147058ed21c127bfc2850bda11321ffc5ed027a3dfa1fcc3ff0b2a0fe2192c325064200aa7ecc2dd06fe0dd406680a89faf12642604f9f86363e7a7eac5cb0c193f4e24f84a303591cce3828733084215fc27c462f8c5e1ccc27c4fd189f2084c39a875d0d193f3e2fb870d89f21d643b487328c5b18b43864fcd8eba1c1a7e5c3291f930c9c0154f899f121c1a7e3cfc30ed93f1625084a300553dfe1d9847508691b563a086d4889b11347bf4f9f8a723e7a353c3ab0872108210bc49909f21cd4314868d0e4a1dac10b84c106c6181a315c4990d4e1aac314862b0d1a1c9439c821709820d8427c468f8d1e3f0e3a987269f83070c10e82129ee33dc427c4fbf85a613027dec7290e821be27ddc4f90e163ee63a087389f6f08cc12f4fb5839208cc1324fb387520fa27d8c421068a1c143b486d09e5f158c2af8f2e9f5f1c143b487589f5b1d043484fab81c203fa31ac73f0c693ea602681aa9f4f045c06d80fb02f23e963278fa38eae19a2073c3b3085d039607380e50b453e8601c80709f3f17b40e885169f3b01340384f9b8eae1a4a7ccc04f060601c276dc5610ac63b6a33ac7570ce906be02681af002601c20d8c04d03611b163aa86c49f2f0e640384f958c5e1d642fb4f938bce114414485b30bf93e4618680709f1f16a42f085b707523e367c685f70eb218bc352874304be13cc2c24f8d89c6139c2c2825f0e8e1d4c3544f87852e3e1a09dc6d709f218b439d4139827204ec0154f8b8ed21a927c4c6290ed53d967b284349f0f17b47c2c1d104fe09aa7bac4970b5e149c7ba4f838bce14dc14585b30bf53e062f5831f08653dfe29a85fe9efb0c1c2ed4f7b8ed63de63ae86a69eef08c412f4f75832212c27b9c4f90ed63dc63ae87349edf178c1d5843b08413db615782fd05951d9e3b487669ed718b43b84f69886616841364f6788663d961dc83bb0055) (q (ReplayFast.packedGroup 6 0x19400981ab006e00ec778881f12e20a540d28ee51e0239440ee82a71df93bc62958191045e16ac2dc8ef1052a1c7612184970bbe1a6c34e87410d6a1c743b2874d096217dc2c283bf102d3bb601d883510ca260c4ca81911f7139ae3e787ff0fe60a540d282811e011e5e01d80371f36220441c8893100e1f5c29181910a96070c13c8fbd03ca1e5c4038065002606ac035800f00763bc4104820d1cd6181405684711dd93ef613c81910b4e148c24b85df0d0e1a2c3a986b50e361d9439e84b10bee13e421b832f1c3221ba778c03b05023bc27cec03b006e3e6c14b8f9d1f7a1e3413c87929f7b0a5c7de87b6a037247c29585ab0bbe17dc21b843f1c3223527dec01300ca00ec01b8f9b0356177414b878d1f7a1e4a808c5df0bee10dc21f8e19107d3ef60c88fbca00b1a5c1214fcf8b4e148c24b85df0e2e1a5c3ac84b104920f242fb4fbd852e00ec3c787bd1f7306941408ee29f471f842d385230bbe17dc21b843f1c321f727cec2970f2d177624f85dc9f3708940e882009f1f170c39a4f77892e1c5c34284ab03ca3ba626682190ad938d634d86898e821a2270cc037007a0e6c1aa4e09862a3dba6f7c48302ad37a62a9839306f937860e48f768bbb136c2e285dc9ba7154c1c9856e9b8f136c2a7856c9b6b0eb422c84228dbb1d0436e4daf8a46125c2d585df006e00f445e8daf106a0724118825f061e1a943b487170eb212a42fb8437065e0d4c4744daf917a20d40e4823104be151c7dc4d958472168a6c2c5e503920a3c12f4d41844a35023a2c243035f1c743a0869a835b06bc26d8065002620c40d68d9510be06bc26d898f0a8e133401e897d092e00e401d85af111e16f40d2822f1b0a3b9c74784bf0e4a1d743a28585078224c26d2c71b0ea61a1a6cac85f12fa06443fc8d43844a350a6c6c4bf1c6a097a6a1c03b006e350614382069a7b142c2b74d29839208c47dc825e90a33eb435542c988d2124a0d7c03b007a06bc4288d93126206bc282856b059225f2692c1b51b75342e7d1806290a321444be4ce1873615aa428c85f03221fe411287268e6b15443074727806e00ec2b6850b04010b261cd82bf11c506be44782c90b0e019400981af131e06ac2ee41af8b0e02840d789a71fba12ce23987c6835f217c4be806b00da12cc0d7800f00ca005401d88310e4e15b42b5822507261fe448382e1015a0852393c83100d601b425981af006e003c03280150076142c2a9890705c202b410a87f9044a080210ac1c30a4e064410a468d83223b8a2eec54f09890b2605082c9134e170c7ee85510bb6121c2b542c98592241c260c553072615aa164c2c908ba25441b0c5c7081a176a164c5490bc225f424b888f0b720d842e2898f10620a547de82c886c3223c2dc85490bc2125c2ed840d12a224c442f83a90b5a08bc2c287470ea61db4303829510610b26164888f034a1302164c5c50b8e263c1698950842b16d42a485e1052a06947358ee906c2085a0ccc7270ea61b6a050c199006e00ec16488510a2602842b482010736136c24b85eb0bd217742f6868d0a4a08544b389a71172263c3fc8313038e150c27c87390e821c2c1c989071262116c35342158a4a133424b85eb0bd217742f685a7042a1cd2399c7410e391a3624b88e911b2225c47187dd11a2150c0e385230b4e09dc1c988c10e6a116c18a843b1f2a1cca050c199006e00f416484db099a214424b85eb0bd2177428885070bda15bc1a780a10a46169c112868d0e6b227c3f088c7126e249448c8277038e150c189843d1f9d1a362d385eb0bd217742f6821511d2236444b87dd11a2203c2da827708760eac1498f8d046621ba10ac5a70a4600e401b803b007a125c2ee82bf087e12a46708d251b2a1c6c3a9875f0bee078411f87d28143086424b8967134e22e44c788e30b6a150c112852506261fe441881c7052613e439b87390e6a1d4c3a0875d0e4e1dbc3468d0b0c0e0854167845b01420de44834d1f88e2124a052c0410149342e2a184bc8cdf19bc1c44b418e9e18cc031466f8dd205dc359866e90af0e248088062907b1c6c3a9875e833321441648d8d10ae0664283856f168240023edc46d081a124a32bc7550cad166e7fa870a8333141c2b782a70331093e2a285bd1fd61c9412785918eba1d142c2419989b617642cd804b009e16441fe801b0bd217b411282a50332369468587db0faa37bc6f483e11a851f6e2f485ed117e1f6c436883d101a0a5413c8de090af21446c682c916820e8c42b47d584ea09dc3ea4d0b809a17a42f68955114a21ec68f881a9a0705dc802865a90af17642b485a709b60e6c1c982cd10ad33be061817c910f00d41e3840b01fa1bf4327c7570c9d215e2f585e90b3616442f680711f323e74025801907fa03fc67788b1132e257c4938949110e20a442b8233051e10ec13a8f8e99df166c025859107fa17a4677895510f616d47cd4cef809233bc6e98d0b1b6a386410582d3102533be0248cef1b8e340c7048d291b5e0f1c105881899df012402583e105a635046778d3d0416204a7cdc5eb0bd217742f6891512aa229440d893f108e10ec1d58293046609d47c6463d86220d0a110c63d1f360882807ca7f04ea2a6a205c2f30815401e031808d1f4737943184da981b204126c8cfa30c7936366c685e90bda36446d48c1d1beb) (ReplayFast.packedGroup 6 0x188c00646218c420032725c2bf0a4a16b41a3808b040a062c2584e198ee6181a383c76b0eba1c1c214425f8bca097a132c5e504c909862f2826084c7179413145f78bbe17da303c5e10c0d10962f184248853178c21444218bc61082211c5e30845109e2f184268957125c25544af892e12ba256c497095912c624b84b086d7013c1b542278a66089a6d7c5e91f1d1cd62f487348bcf01247f742bd8a620af2050c5e7014136362f68f849a87179c7f44d418bd23f7248cc5e91fa923e601c8faa889b179c22640e78bd6039a0d9c04d03650b8e02782e285c3013c17042df809e0b7a172c04f05c918462f486108c1f17a430746138bd2184a306c5e90c1918562f48614886317ac218442f8bd610ba137c5ed04dd10d62f58434885b17ac21644338bd610ca2fec5e70bf90ad625082b4815b012405640b1809202c2265c49f0995042e025810a821b012c086410f8096043a057c049015d02a602480a881570124055409f806e027a07fc03901fd042602581088993127c26444c7893e131a262c49f0989130e24f84c2833f00ec0cf419b8076066a0cec03b03390b1e01e82c6859700f416542cd807a0b32133c5ed04cd09a62f6826884d717b4135426d8bda09b2300c5e70c0117fe2f385fe8bf7179c2fd45f98bce17e2393c5df0e4d1a962ef86a4872300ec1c848d98bd63fb2460c04d1fa5221e01e8f6c901717a4405461f8c3e0032420c5e90b86202e237860c8f2f0d5c1c440878152021404385168f030b8c25082b30b451d1e08c88868e7305740ac8081013d1b7e2f0854906ce181c7b586de86d70dac15882e08e53162c2c985da8e4f178c2f28c088e3b28cc22e8a4c8d5f149c0c881e48d4b178c2f08cb68d23013c1fc46338a8e16d430342a38946143c0cd8200844f089c151441782d2124a1dfc495072f103c03843918036066a15ec553071a15ba151c553072e15ba10dc55309be0e442b5421785260a3c44942158fae1f3c14787d8835b12642a385bd1f7906ae3f987d70f9e1f6424c85470b7a06940e48d8c80cb02840d687971f4608547c78065100a20ec43281c903561d643b486a51f6e20e20d5c84f0b4e148c808884480cb028410a8f8f035a1e5c7d185df042e019440f88ab13060a4c77e4065835a02843cb8fa3042a085c29585ab1f1e01940098191043608bc0d582a3106a16e438e42a3857a070c2ee81910a5616ac2ef803b1dca06944ca88af1f6e1a9470c8f94843702840d687971f46085410b880701423e3c10d8191035a16ac7d185df10d608c47808de0842f085c6a187ec842f16ac7c787970bbe00dc03280130076125c29182a3045e06ac2ee82170f9e202c41a8825044a1c9c10082910a8613340e0850b04be15bc35286ab0ed21d0438b87590e720e6c25485f709f20cbc40742178f2e085c15ec28f052a22f210bc065002606ac2ee822f0a46125c2d587970bbe00dc01d8daf1ca216e42a582250e4e080426681c10a1614542b783930736085c6f086a50d561aa435787690e821d4c35a87170eb21ce43a38773095217dc27c85850c0e10dc1d38417077e115421689188547201c7c787971cd6086e4358293112508560d680a10f2e3e8c2ef806500260a3474981ab0bba0854402884f1076215424b8523039208cc12f81a50b7a151c355862b0e82086c420421580ca004c05081ad0f2e3e8c74981ab0bba0a342ef8d410a56085440f88ab12e2070c6f08499034a16f42a386ab0c561d0447c821b8d221ca42a982131dd212fa10ac1ad01421e5c7d18e931a8208bc14685df03220854778880a842b02840d687971f463a4c6a08191092e004c007852b0b5601940d585dd051a177c0358037002a00ec01e806d0386086c6f086a50ed21c5c34287591eee12c40f485f70a1215442a98437067602b4170835311b2230410a88e8843706442ee81ad1f4600e401b802d007600f43c088af034a3b8c7478ee71c960a8c7638ee1022e02f410d817d0cd61d3c319889f057a018a6a0c065002606ac2ee828d0f2e177c6a0881f11561fb44b88de1044a12640d285bd0a8e1aac3938741099a1ca425f4d41806e00ec7dc8d410f9d3ee62918497045e16ac03280130356177414687970bbe00dc01d8fb91b5e39442dc854b044a1c9c10084cd0382142c2b7839b0726085c6f086a50d561aa43b487410ea61c5c3ac87390e8e12a42fb84f90b0a0cbc1df88c6842f152c2dc88af112e226c0d28311042d3ef60d284be9f730a6c6a1878c9f4700dc01d82711f3a370441d82790fb13e7611282069d271e5c7498839051a177c2d5886b1102201c1188de103223c06352876920093bf66f086a50ed21d6480d4ef1838e097c35287691f9e205a70cc1c30322125c2d5852b0bbe10dc70c8eed0462378435287690e2e1a147e784b103d20cec4634eed912e10fc44f4e93806e00ec7498d410fa53a4e1468e6b8f2e00dc01d8d411ca3177c3e787d90fda378435287690eb23e8a6d7c9830ffe08943938dc7099a36bc4ca479780ca004c0d585dd007600dc7cd8f9d1f1e1e5c7358e9304f220144328855052a069477281e11ca13a4e01c803b0f9e1ffc3e987f3052a0694772823f1d2539ae0328013035600dc01d803d1cd63bb42dc8ef1100a213c42a854b03860a5424b81a51e0e3b9472884a703ba12fc34782129de3))) (q (q (ReplayFast.packedGroup 6 0x38c0408fc4826304d4098802a83a708d40e98266a1873ea426543ff82120ffc08650c18a72081285fc5c3215542f606982a8869f033c069834e9f930c7c22084308e9b16847e441d58a2a074c0ea874ca177047485cc3ad085112a615f84a8a16f103485ac3a1092542ce08483f8a16300940cd50af8a9e136c2b5503d9ed210f481e4573a00215c62b984fb0ae133862988ce08e9712643a54d438b66350a856c55f06c942ae14c860ea15308bc2df86baa14f119482350a58532411a7e4c43506523f22851c3b307ed428623080e6a13f0c8c1ba509d88c23c0212ec4f304ba164284dc71b0d794266399870a895312a419f90978dae1c7a7bec2cd06123df284ac4650c19424e3b790918dba0d927f2c1c704bd174e1c58fe48b9f019403840ed8ba6173c2d140eb821a03b407585a2a11f13ec284834e86ab410c270434d86aa14041a6508d846a074c13641a78976069a845c65702050df6367865e86ef0ddc1be50898aaa1852160c2c10d86190a843c30305c9421627d850906a1420e7fa86bca0ef032483b40ef81de168a840c189033541fe07d8005011941f633b863f011919ee06d80fc87eb0dbc1fa82de8cc7105433146538cf6194a83cc07520f141ee6f28646a0cb03ec8328104a0f3029483c86468cc7037409281050cb6198a83ccde5011d02ae03f80c901553f2e01e8fcaa0ef01fc04f5021889e408283ac3b307f541ce1d683a9190141c605c80b71d9941be03d80a49cc7031405d8e62a0db18c438984d8a0d705fc0c941f583ea0672834cd33047e367a833c3a90d7541963278658a0c7152c30342458d320912830c22f207140fe2d4903ea0bf0a64140826904d6165c285860ea09f1494827505d86260d1a80ec4032039416e2ab85cd05ba130a82cc1910b5e12aa82bc57d0c0d415613a8742a05709fc815505389ce17da569caed04ea2b4a828c1910485108e1d58422a09f0afc258504d8c5217da192c3250a2d412e14a89d2a05f18443098597205d41262788420a07716ac295903aa08f170c308504580fe00aa821c5c509954106062817ca07f14a42fb5035846640d281ec5291f5d32862de85bf19413fde2de81a5035a3fdc12a503b84f217da81cc4990b7a404a6d4c54d1b51308e18a8313184540de13a89e6a06b08bc5a25033875a0eac63b426184660982818c5870b1e183c817c50b04cd3f561418fd4a05b0ea41e5502b83a2099a814c31f089210ca780c31f1e01409e1c5902588821242811c5c90aaa1832810c539013a0d4280fc5b12025407626685da9ecf04dc7b3501b826e0a047b35011857e40161e5833f1fdf1b543774fed88a2122a7f5c3010606176a043c08706f13fa63b58fcd1ed13f7e31687369d8f0afc7634fdd810602a27ecc39509253f560e8826c9fa70fa437b8708884b3ebc21240b1810602c2728c5251ca13b1e21c8ec70d4d3f063b58fcd0d4d3ebe7d785f69f7b113c24a4fb988a217f27dbc5350bf13ed604180aa9f6314042fc4fab851217fa7d1c38b06360dd27cec5c30c191136144844c9f370a242fe4f9589523e3e1e58f8d8de21c7a7c2c535088e17e2057c0cd015d3bf618a8efd1edd3dde36e870a9edb14d42fd4f6b8a6a114c2fc4f69875a10f47b2c31308413c06220842c901715644054efd8e161b741b34ef188a217e2774c3ab1dcb0c542104ee1844601c2763c3cb1d271bb43844e8f81d204221dbc3f907ee0edc0844e6b88c20ecc2164e51857e12a26fdc5230bed37862e18db58ab21832420c55910811b6e36d86f707d136a60e1871a86ef14241bb477b9ee21c923b4c4830c191a9e18986a68ebb16bc80241ab842a06aa127c499049d1d5e23987928c57153431547558aae3f623a9c5e31f611d462ef8f8c810f0124043474f893237ea3a6c5eb1ec91d2e2dd8fea8e9317b47b446338bc218ca3a1c5e51bc11d060218da88e7f14cc7ce473d8a663e6a398c5e11b691cb62a08fc08e470a3c7da46a78bc61a9a254c497095103ee01880fa897b126425e4195806606520cbc033032d064e0198192858700d416142c1806a0b02048c02f01210236017808c811f00bc047410580860412081c0430205028e02080a2834f01140d342c5806a0b120d4c045035103f601880fc85af011c16b42d9808e0b6216ac04705a90b6e02382da897f126425f47198eba1c6235dc7690d7518de3b48636830f1da40c347158ed21c8a37ac7690de9189639f86248d831cfc36046798e7e19e2320c73f0c81192639f86488dcf1cfc37346cb8e7e1b2a311c74f0c451b263a7872c8d031d3c340465b8e9e196a35ac74f0d911a7635a869c8d171ad434546398e2a18e237dc7150df51bc638a86f08daf1c5436b471b8e823f7a156c741055919c63a986708d331d4c34c46ed8ea61bb2359c7530e35170635985c08d871acc361472f8d661cc2381c6b30e051ba635986e88d9f1acc36747138e261cba341c7130d0519ee389867a8e771c4c3bd46218eae188235fc7570d7d1ac63ab86b08c3f1d5430f47118eaa1c422e0c7510b8116163a685848e6f1d2c2c246bd8e92161235dc7430b0913e639e84f88d731cec27c46b78e6e13e2156c6bb055919c635c82ac8c731af415646378d6e0ab20c3c671030d018e31c80628c6318dc03146278c62018a006c62700191896312800c8c47) (ReplayFast.packedGroup 6 0x470e15f9130a1b7436c6ff51c1958e133c56451bf8b8a130a8d7c2bf235d46f6188871aa377153438d51b98b7e1d428dbc04d009e132a8cec3ab23390d161898344a36b069439651b3888a04dc8504d9180ee02f46c8471181b603ea17ec0db022e0bf2370c031006a0f3a22fc45f0e221b82347c4990d1d36561918463086100a601380291b2946c61c191309f1b3e3425851af879e417407a808b02a946b615f85ad092e0c4c21c851f0e661b5438d8e510aba0cfa84bd09720b91cde1e586f10e6d46ae0968467085d417621c905c9f93119c7e451a985960d328d3c467025a3f228d2cfff23011a3e2dd9012897f084c34784be9fe304b47f85163889e458a387c3ab0a8207242f2851f2302462c2bc85810e1d468e2aa85c90989468607180fe8e1f1794384870f20263fe42798264a30310e48c0519f812a056a8cec315084d462e21c831323151456280851504093fc623284451fe145b68b6813ea33700ec01b81fca33311947e4439987320b2a8cbc51f0a3631228cac38b23270c6c1a85191804e04fa8bec43922f9460e24c9182a31f0c441a3518d819e027a8c5cfbb23014626296871a8e9b113c04e815c83ab07543a6826c9d470f24751518794c627f40d289d4a30b12642de9183834a1afa8bec5ad057e45f48c0c3ab2301392e39986d51c9546061898426a2ff1aec38b517da13212c28bdc4fb0a120d2a183c307059545e62e284c4a2ef05740678738a2eb133c66240878a16143c28a8086a2e70eac2135171809601240b9516f88ae32928b6c023077945ae2f183ab0b211bee09e846703aa1d3413743ed8b7e1264169910b0e6e094437d83eca2d308948b3c5330add45960e48233034a1a8e12a82131f5a1a8a8b1c09d02b5458629185a709553e5e23383b9888a0c9c0988329885e10c41dd832900550c9e1dc832708590e761ce8f96a2bf154c231837aa2bb14cc0e881fea2b7070c35751598b86183a8abc30305bd40861c5831b20413d9e2228f66a13b0ecc84e515583364302212c313087a109287ec51b099e43f48a051538d5e1d963458764a283133c0d64fe5846209cc7f2510b8932442a001c1170005037e1d880de8b9f137c2e742cd860e0b327d2c1171f49000602380008f03013c3c0475386261d4a816c2ed2281340e2d4902c89eb0374681425d89ea0972763c5ad1d8d0a8e27e82a29f4f00c47d3510784664552882c55522a541e605d9104a0d702ec88342d785ea0b5a0f5c11503d5409e0da906a9fb302d483c41a78372069a31bc4711fb1127623190268937126c31b4187893a061a156c49b055918e624d86388ce3126c338514b86e6452a3a5c5450e950fd617f83f4a0e302ec8384e63818e398a3a0c1110e811c8e2f28722810b032c04250e9819243a2389c3070e2542262e4908886d70bfc1b540a189fe02828aac1c70522097a8a9c5c92185454614585fea29f170c6a04fff9ffe098a395cf890c0d1afe2c8869f04a9136617a855f066a136416286bf0e55453617f836f05c9452e0b380aea293010c08a8b40a28f06e4253817f03293ed6066837302c23ed28a2c40d07f1450e1e1840aa2830f6c2044fa587923e9289fc01d059544f627d850b03fd44ee06680aca273154c18d85310a2d44de2948313087a0cfa89ac5cb0e6944ce099812f1f8940b621f902ca2630c4419f512f8942127c2ce859307ee44b617f82e0a257293c51a845714b115de2bc857709f144a62d985fca24f155c86140ef81e203ba892c01900220c2c0385123860201c2882c07b220944862e885d701c936466c8808ea23f18d43808408840f01dc88d41fd83fa140c103511d86fa0b62889c30305c50bf607d864f22250abe15782fd058d446e0608337011d446603b808ea223045c8884d038226340c08251178a020dfa88ac0b50149444e334817ca22303647d247cd81c2059408547cb8f9a1f2c038510f80220064038510d801e005c038438785d60d641c3507f9bca41fa885c5910e4a3f5a884c395072d19ee08b867a800700c40be86690cd6193c5a0800301f9441e1af80a486130c2416540a38422028a882c35b01490b5e15584bb05ad07ae1f0810483c7078c27381ea87e30fc40855103804a03fa0cbc1b502fe065a000c6cb0c6a000416a51018186387206fc0dd01be3f7c2134085810a02b27d2c1771f4a03f287fc0d31f2143f625587198e321c9287dc0831f8943e602580e91f8a04a40844d07816e341a877cd15023235ea875d0eb1c260bc47134d25a1de34946cf506b847e41aa696c11b022e34b287bc0c900fe02a287ac03b006e0812879c0bd21e301dc04650ef837a06e46c150ed806a00cc6c950eb85f20bd47054ce5817a0314672507f8c9e41fa874c07f0159439e8738ddb036e36ea873c1bf037236821f7c30107dd439632e8104a1c715a427050e181b61d1a86fc55b09c143761e38d30a1b734841e38df6882b10546a650d9811a36466c88176a1af3e2c34b50d5894e35ca869c113020943462c9859d093e12841fe83fb06de0b82867c4a303353e5629282bf1f2943366b983c71af51c4e25082ca8c631c4c31843ef893e12841f782e2826b00e409a50cb893e01a427050c99c4e158c6ed50c789be15aa441c5930b160c344414feb8b26162c7f550c58b5e129c12142359c3e38ac1f08d4e826b)) (q (ReplayFast.packedGroup 6 0x125c93d4449863e1122942c31f0a620e6c2245283888a39aa51bca3908b228da940c2cf24ff154c1ba41e583d202fc0f2466f82360314337527d8e66394293dc5271b5149e61528570a2bf0c8c8af522f862248ba93bc29313a949d629e854b16153c160a4834a9cf73c7c73d820b1e0949ce1c9849283b313dc0ec527183863dc2937c2bf027546ee0e491baa4d3382421d8fae9f7b0e6c7de51f58b72181a8d7c3ab057e10e41e750b58a6644f42b7509788e20dda224c4490695415e2f0854906221c6c355876f20ae097a318c31308720eac29282bf0bc2125c5a186a71d8e1c2c38487330daa1c6c3768e51068e0cfc2a183cf037a0be406081190c61425615f9097209d401622284909fb7047460b4f59899e1d2a6dac0d30749305e8c0870b0e661b546024c15887e394441e85f698270eac8d74c05857e39442af913697f70e2c22784908acf0a6c5fd45178ace145a1e8c031006a0f42398c1a5178d1cae22c872b0e610a7614e8bfb88e618425f9c9d5043a26ea5f3c53f0a822c125edc5511713170c84a41d983b20d1a318c63109ad2d0e3539099209d2a5e1ba8a0d86020b8a29bc287044a3f6a217c22523e907de50681f724722fcc2178c0503ee14d45ed83130a6e2a5c60685191b6a2fec1d684390b5a0afc2288b430322413c5c4871708aa49a25c4c491091e0e042019004885f10bc0fb4aeb88fe37820fbcc1503ee305c458c473115f0a6c823421b88e6453a0fbcdb517f622bc45885b717e60ea40fb8c050876185c6098f5917b614c4575821b17ce2e248f2421b843640046e94f599b6a2fec0fb8c0508b22fcc2db8aeb0a963f045c4c295171107de5f985a91b6a2fec1d488af1162119c30b8c1303ee2f6c21f8f59216a22bc45884030912103c2b984cd1f2a30327acc46703ee2f6c5f98db517f60c9c247922d081e2f9c163845d1eb20afc606526d88ce3c02935c29523c949a638286a69b6b3e4c6da846d115e22c485b5267845e16c42c84db5a3c6305c609861718290ed62e5840d1b6a0ed2932ce51057e425a931c39b09291dee3bd81aca4c318943328122a4bf40ec13c8191241f483c3af525d875a115c7724d0b9a1643ca92dc457207949262989248a4b30c4c38d42c385ea0b0a8afc39322bd46ae22291aaa44f16dc913504f8b5a413a134c29704d141d623090749ca316b472851978a3a465a82cc52720b11d16293905903221d1292bc2bf1a0547fe11991ff1b09481e232844324ae17e490385870a12425292bc46509f6140484a8595085924662358918a4ab11cc6a05253887e3f22928c43b087e310a927cd8513ad4936284842c885f11440968467085d492e236848ea2a314dc8a844e3875610ec0bd85f709c6139480987091edd44c62e4913099c30e6c1a8834d210a0c741848ce0a4930e6c2b7524784e62b32922c55122d1490e7f78346a48311447f14c9987560ea464c523f851e274a09dc311027548f61478ad6a4773fe413151e38b960a6c8f1523988a23eaa91bc381092535de1c18d769b0b08cc6c252359f16098a919c12d02d9419606c906487f3072412f43b58926172c1fc82ff076948c62a98378864b154c19251bd8a5246f2917c4970a4a17942a581c90e3548b61c9922b88e212427e0cfc10c0d4796218845b23c948a614f8fe0a44b0e4c7d847739ff21dcc356862d075a116430384ed08513ec62229224871b154c1c644318a92116c303442f885e10c42c68fb0a44f152422e8606a44b118c24852198a9648920fbc441243107b60f681f70a2d48962a48b02a4470a7c1545221873615c290fc499210606b290ecff50359486e22792198736124239bc497057e1cda073c44501cd041e093810702dd485e0e48ff2a42b148c7f95207a40e17e2909c01901fd4846299856c9fe7097c7f985f6a41f1a64121520d826e417a8c5c52d2315482e025804902d50916122875ea413078482e52078b1a10b28ffc1a50d521a8412a50498eda181a7f1c28923fd05ee3af875920261c14824417982f201740bd43ed8a8a0fb21c6c38d1fc5414e7bc862920a6097a902c5e5038e46261889188a407146c10e90591b4b369435744478a5e111c2ff50d78462071c0c8826321ae0922900d0130e1210828ffc52f0bfd47f67c58716a3f71534188862ea3f306447e751bb862a46ea7f0c2871fc147de2858202a3eb14cc1014269850209a28f9c51b0e3547c68e7875ea3df05640ae8081027d47b609b8fd481cf04b40734475864611d223cc52f0bf111d623c843081cf11d407351278932151438644f39ef213cc7b842dd85ba17348934fd18932151c0d28fd0a3d704748c051e988b63ba28f3cfcd2091477e2f28f7923bd47967c48ee487f705cc0b7808301590ed61fd83f9076a0b828f1c47d0c2147862c585faa3bf13cc2c851938a620e348c951318aaa130a09dc13b226109a60958268a3bb0a746c64ec787563b1a8edc2d322154766033802aa3af12642a283150e3547560b888f920ee05528e9c0c3037e38728e8c43f0876311a1ccc35107320d4a8dcc50d0b453f2611985a9237104f609e8fc8a39f16a42ef83a90d1d13ce279858104bd46e61d491b8a39b187c31d5075881a171c83a51cb87ba404a161c4a70585472601b803902ad108e21d8422a38f0be470e51c5881a04328b9c43b22e5) (ReplayFast.packedGroup 6 0x39862368f3e9bbf35d46b584bb1b01365e17a82fb1c19362e1708e069b13381c2538d969993068c3944c15912a265c0d288369793127c87d4b7ba19a34523bbd0d51b010c0e2d68c14849f3c646e841a3893e093c270830d094606cc86781a306060a843bb8d991b12360c6c7856304122ca23bbc303050e176424f824f09c20c3418181a3219623647e590cf21da0b9c25181b30b9e12540a581510eee06ec2b18e231b6235e402291b28eef37446e183d79a3643846ac43038346433c24f824f09c20c34865850f09fa162c2fd81ff06060f5c6df8deb1b16158c2e7ccbf1cc22dfa1ebcfb7201e36646c48563198d0c0e036850f0b3e46fa0d1c24f219623647e590cf21da127c2708feb061a0b9c2ec84a30366143c2cf84fd0b160a9415382670bf60c0c0d18db31b6236b46c18da71ad6368c023811b018a092c1ec83d716560a3c60e43d9a47a2d221ebc2751822063c70e424b979e2cdc13a8b8e8347162c27e85fb0b3e143c133849f008a068c5e38bc9179e2cdc5c7851b0b4e08c413a8d8b1bce06d41eb41a38b1613f42fd849f07b232ec6608b79034614742d5824a87b3162c27e85fb07b216bc2d38b8087b3146c2c584fd0bf60f640d1824a87b3167c2878267093e33145bd81f704ea377c1478b24849701142c584fd0bf60694595824b1c2a385c94e8d74849706942cf850f04ce092c578827515ad092e0228ddf04960f5a181c58b09fa17ec24f8cc3134232fc5e68b7f206a331c60d85af04ea148c6d18de703460f5a127c5d9093e128c0d984cd09fa162c2ad830321c6093c1149271254d093e2c985050a1a167424f804b0092013c3c58895130a265c1bc83fd122225541698cc91c2a36b46808e171a8e0bdc0d180bb07b2452412787770b4e1862181c4df0bb2127c25181b30a0a13f42b78dd30606173c24f804b112a265c41b90d1034a25546d98d3b07c236b22e7c50509fa15bc1d1858b1de2173a871c49f061a438a953c5fb0b9d4a9634581e8a54741648fe8fe49c6b21a471a88bea54313f42c585fb02a617e294fc4a303390ce666f83391c154a76062811b1c3949c628284fd054e15ba806c50509fa40327dbd00f1f6e2e02807d00f240f09e413b8b48a407053c24a51e199b6378c19b8dea982b148c60a51d999a635b40ee8d68a383128c250806b23b146fe899826ca367046c88051759b12129c6e143f3893e12841f982e2a22f360c2538daaa1ab43546b450fba2ea3302804c21d16553f9e27e91e09f6f33040c88acc9f0b127c7c241318946128409843f182ce0fc27c2cb79099e2dea347c4fd0b163bc21ebcdeb1bda177c24a8d6f086e031408d85f7223e1d7c1eb868e848708c413a82429e33346c1e38dc291b3127c03784e08607127c2508302826304c446c4ebb893e47020f9c4a303e60672730c191159538d611885af038e06443578de99c6a090a685cd7319be357c05e81171a1522b607490fa914308bc12a44798386480a0bac11702e9110e185900886db029c0b94245848a17da1aac4df00e10ca61b6832900ce013c02480690806103422685b31bd222844528899113a11e47308355114e3b1c456435588860d52730c45d08ae22fc90388a688f30e9424484789bd316cc1bb84890bf213ec88b436d881a3c644538de9086e0db26f4c049009e0ca46f48ebb113a3c6445388a508ae22ec0268f8505a607dc81185dd1cc222fa7c2c329009e113c7af4f199bd2469c3cd4ebb87160dda6f4c8bb1bd222d41948617117e411c14d879a9bd32264194804f009a007402480691bd222748a788bf081a177445082c7114a07dc22e82d3115a0afc7a94eb98aa6013c024831b1fcd0ca619488a708ce1e6a730c6171169131e26781f686ab2284027804d003a01a42d98f850bf2226416388ad09f614bc15f88b506aa0e0c2638f4f05a607da194c32909060db22e4c5550b9246da1b6c8a1087610e445d88990b663eda194c36d065222721b6c483090e1154026840306da1e6c239846d08ce22fc45288a70b6e0eb477291e50e121bdc1f48e6106b63c64108880c9cc301340248e7304a221b21b6c04f0092012c75c8ebb06b63982194c4710f350c9e2a9850106da15aa09cc32702720ca2891c4db237d3fc629592709ca73ea47294475888a11d26cac903120200aa3adc75b2366448a3adc75b1fe2448c09b8a67253611146ca529b94961174518529988820e2c1a6475ba246115414b875aa24711147f88c1b22462fa422e8a0f01ce2ff2891cd95025a283a7f8cff10536283c14c8ff19fe211543ad4ff19fe2283a79fc0e102113cde02791228b37166c9454e9f9e6e3a7c1e38f3e8427151c10947738b6e1dca94bc2911f914a562358610a5270c5492e8f7706d14a462278352a4fb49f43b7528f85fe0b8a946c2310b563fca945c5bb1f7d46e67c58d848bd717ac8dc8434a51316d430351ff8b7a47fa8f9cfe51ef6489a80fc3ab203d160624b91f28aef0a347f045758aee10c21a4c57f0aea15e42c0875086830d242728340868b14a421e8344a50f1d843999058a20f09dc88348518a4a169c21e85f68563132c26282b122ad084e1478d85034a21441094fbf8a8a3efa6c6c2971b1942b6040802a9e6b151416984990d6e3dc47e186d9215a1d2a74ece9d07923cd2861c54f21850c0e18182e0a4f7)))) (q (q (ReplayFast.packedGroup 6 0x1b963728781148210f451c4781887210fc52b46e59446286c21d8a168d2b1a3c24a459987a60f842cc468f800e348c0a28151029e357c6f18d7319be0bb48798de50cff19a40bc465b8096013c1fe465980924112323c0e11f890fc607083f08b9f01246d045999c0e0fd624f84a1251d0bbe6f290f085db075c0f0929f1b25057e25184a1006e42b2051c077017e0232003c0310b32028c0038dc31ae6045c061868f19de199c335865702be384c5e488c121f236ac32381b71c39087e1ab82d482bf001c6e181bf1ae6030c08b85990062196c5a08f190c8d001e05180070c9e128c0af8cdf006e02040fa81471b26378c11f8d73022e03ec06b80d91f8a012c6a2415f843e057c00390cf1b2635cc08b907f03c2196210fc0bd1ae5057e8678d93047e1962051cd731abe028c66f80071bca045c87983f50f02087c6f140a39abe166405190cf1b260bb40af81bb037a370c8718e1285db028c24f84a105ce018417685d91c263c6417786471c0e1974170864906ae0dc48378cfe85db034401b8e0d1b2e0bb47098f991c0d166602288c11b550fd606d80070c9e03ec11f90cf1b25057e6af80db000e193c6b9811701f6433c6c9823f1bc6057c10fc2a71b85057e0188d73022e4402051c0f5006216742cf84a30942382c05188c11b56011433f85991b8606dc6b9811707ea37dc10f820b19fe01240af8695006e032403f802b0b9e02a234ac15f118236ac2cc8dc3036e0114051803119be1e04685415f8b32370c4608dab0062011433f81b71ae6045c70580a307ea37dc10f820b19fe158c5a086e502be1e5c058421f9c16158c0518b410d2a087a1fac1b7008a2d0434a820907e91e0625181d703ba06746c945999ae6166467f878119be01d400388c11b5619fc02280a31bca00c408b8ebb1b2606d470e4781854e128c0fa8d93118236ac00386750c9e378c11f902703ae36ec04087809b77143427e918d069605243c0cd5f1ae6036c7784599800e193c02490cf1b2635cc08b8599006e01fc7e280d703f2378c349c23f01f507e628684fd03f2054c1a590768b3323046d580070cea433c6c98cdf0b3219661538de28b3307848134007918219640188dab008a001c6a281111e7e191c31385990cff3edc7054599800e351406c85990cb20c2c17f86931c1916660038d450cb203642c9859f0b32127c2c5867f1c1a43443c0869383d6381a33fc0071a8a19643a08f6b090e3842323cd45093e128417380a3019a176470982ef1c0e0b8c1e98740819b0b9c2c9859f0b32127c2c58e0d05da434471840a38cfe382a003c0071bee028c1528dc28147028c0618d72814736ac0db80cd008a1a4c01880a31f0a189a051c49f05ce3c640518e12819b001c6fb8dab008a00c43238dc3036e082c67f81650212007c05480b3019a35cc70581170c4e19fe17b90eb0bb23832323c007054a37da003cdab0a1e167c14680071b76082467f8dc30c8e068c14a8293054e099c30289ed02ce3842323c5930a0a183a003cdab0d263f2c6e181b7000e382c1fac0c70ac6087a003cdab1f96370c0db8505051a1a4c2c9849f0c1e068c3028e112296001c67f8e1301720c34051d0df043d001e33f864709420fd48a58e0719fe069c05c800701453f2e14685930a0a3f2c30781a29f970a346d5867f0cd2143c2cf849f0942181470882a71ae6099c08b8f3f201a438c1fa8fcb1c2540368208e0a9f97381c25d81a9052207da7dbc0c51ae53e1608b8d729e7f017c79f4f6b87a6127c25083df07ca38345068e069e7f19a40be8d729e330b9c6cb82ef07e6381a778c11701f53aee94f81d7011938d603a849f094241ac88a8e0b06ae0d8c8968e069c631e047034ddb82523f126dfc605034536ee24f84a3042236ea051c49f0946028c6ddc1b31b5533de05b80c319ed2f260368bc89b4734fc0708d1a9b4300e425184a10106038c0154cc38a3a148c65f4bc989fa127c03284e0964b08cc398c1c71fe5173e0b280f2898f403c60e92471701076e69d8d510976351a0d1c8c10346143c2cf84fd0b161cc42fd84c71b7637cc0ed82a504ce380c867824b04a235441ec88f920d1076e0d184c71bb61cc46f988c11b7613f4287849f219e367c0ff81db15922a2c0d28a72898f1cc446081a30a0a143c27e849f098e2c945e4856d19862f340d290cf1b0607fc2e74bc9964a131c398850f0b3e127c10c82a504ce2f246618bcd183633262de8547051e45925e4ccc90b3e1cc428782a504ce08642c584fd0bf6068c282856b044a08a4032830b2002402c4d58803240e38d2592c4c7164a2ca42c584fd0e6217ec66481a30a0a15ac1148065061620dc0384b25898e13f40d185050ada2ca2263c55b164a3e14251819b0b1613f439885fb1792143c2cf849f1b420a941338dbf21ea088c6d18275098e30426d1c7311992230424f8da3182a0e5a6dfc59f0a1e099c2c584fd0bf62f242ad822b201e42f42af8dea9b43143c27e81ff1d763bc413c8dbe8e63332446081a3093e128c80682a70e2638c4592819b1e3215848ba8da10e6232ea78cc49f1e3138c6664871311820a8415381a3201a16742c58dbb1bb6380c709820916522c8c58790c9057e2bf424384891ed63c047188b2b08762c7278cccc3197e2f340d291169de3087475d4b25893e2c9459484cf1645) (q (ReplayFast.packedGroup 6 0x1fc66d826d03ee096c66e87cd2296110c1fb40cd894e335203fc05f017a0fcc05b8ccb1182335c67290e319d6057c67184bb000e127c0f98cd5094e01fc0b28a5a80ff164c282850f0b3e127c03f4051817a017c66883f3016e332c4608cd719ca438c675815f19c612ec05980070b261414287859f093e05540f98cd5094e014420a807f99ba09bc0fb8a5b02ce18541c38bc080a3017c05e83f3016e332c4608cd719aa05fc0038ce521c633ac2538ccd01b6057c67184bb055601440308035093e01cc006862514b61b3c332816705ae0b64092845719d1017e1f980c50166001c15b84a3006e07d4066837503f23664024807f118237ac6d88195026a358c02f84331a5608fc7d34135894607d46cc8007056e143427e81351a56409c0eb8f05013d017e06280cd1a92197c02f410580fe00dc7cc816880bf0314066800709460fcc0fa8d9900be129c7138375009200dc03f8fc501ae23046d8805d0166127c250810502060f4c128911302d237f20cac0c5019a001c25183f303ea36641ba88c11b62012401b807f1f8a035c15b81f900ba19cc33c8651058a35240ca82a51bf90b166f5803706e5017e06284a307e607d40668d9906ea23046d88049006e01fc7e280d7000e0adc0fc8deb00ba143c2cf82c51bfa099c02f86730cf219440ca8d4906e710cc3498d2a832b0174128908a80bf05fc02f80b30b16065c0ca81d704f209cc04f8f6d181d0b1615283f2819b03341f981a7a1c61ca2066c0b7019a069c680800707e6438c68784a303ea33cc25380370166127c18582c486e3012c03842c5918233d425d897300e1069e059804f05fe00dc03840cd819a057e1b881da819b13f41f981a7028e162c0a48601000e012409a859d0a1a3ed421680cd023a00dc03f8fc501ae230487184a303ea02dc02e8593093e10041b983570b32057c1628d111a62345c68c8d27094e12ec1f28c9a82bf057c6a642c580ba018400383c901fa193432886c50d82179c63e8c87087a0b122f3c007056e362416b91168b3335446cf85991a6637cc71083e5047e41921b9c3f3009200dc03f8fc5024e179a0d3c07f0166069c05641db893e128489641a78bf2012401b807f1f8a035c1f990e3094607d405985930a0a0d5c1b983710c8a069c6a884150c2a36fc70141a789460fcc0fa807f0bf20d5c1b983710166076c46080070b261414287859f093e355c6aa8d351ac20b5c0bf841509761b3430a826f1aba07dc34181a30526069a0edc4a307e607d4871807f009200dc7e280d70bf20d5c1b983710c8a167c2c585930b3a17ac46080b303b6191c20ac1650151076e003859d0b3e127c0798d3903b6053c25384151951191e25183f303ea438c03f8049006e3f1406b85f906ae0dcc1b886450b3e162c2c9859d0bd61414287861504de068c32386051bf1191e024803700fe3f1406b83f31182128c0fa80510c8e18146d34647800e0aac24f84bb05ae07dc36386471b1e0a4c1488ada8c8f001c01a849f02fe129c3108121195119162cf858b0b2616742f588c100a2001c01a850f093e36e46ce8d651a9e387c719817f0556129c25d82d714b632a436381650c4209bc0908c0c8bf301fc02480371f8a02cc056837306e2040406b80b30cbe434c892814282bf040402e8061000e0d5c1b9837102be386c08282ab0cba1b2c16a43f381860fcc67b80c51b9602cc2fc8049006e01fc7e280d70c8a37641b980ac8c8b05e4333865721a60f4c1f283f51b8917e6024803700fe3f146d18d3f019a35642fc867b0c9e19fa2fcc049006e01fc7e28da301ea001c15b83c9049e12246eb45999ace343c7da8e32808f230402344f5837e06ec8678d9e8867012c32343f3818602f466c411b8236044c6a54047808e01146d64375818a341a0b4c5050a1a43a4054816906e90f7e2af90c8870f0a440d14339824e376a184cc67154e09dc5f24007800e1c4c39484a106110bb61d483ce85d717d46b742358c8a41e20afce2f1c360f946a6407580ea38941ad8e1e828708d40a183db07be351a0a1ce1707ca352a066c04b01d2057a03ac35f06c63852003cd7305d638440668d5f070e33fc0038d23016e050c0a08de319be0bb403a8e3520f60232175c0071a4603346af8141067103361c38cff019a0fcc24383ef1ae6382c70380b705d641e41ad864b0dd20e242af85d91c250fce1c38cff019a127c2508e111ae60fcc185843306ae0d8c6c54433816e41bc322859887e71a3c248433999be0e1c67f80cd0d1e383c24383ef1c160ce470383f186b63f621c3c68f1c1e001c69180491b42357c34a83871a8a35cc08983f119be0ce46c843f18d2a0fc47088049000e348c6d084fd0d1e162c2fc850d069616742198e0f0dca11c487443f18d2a382c7db83871a8a3dac02480071a4636846af84f51ae50e1e34a8e0b0092001c69180cd0d1e383c01c80e107e23f14708807300fe337c19c80c1011e190c37483871c0e0c041f94695800e348c06685930a0a121c3068e11034618146fb86951a8a10343e64695819a35cc02480071a4636846af84871c2203747b590d30cbf195c2ccc66702f103367068d7302361a543cb8d5f1792351406680dd0b32041432f870308112f2600388f91a451e5e7068d730236001c69185cf0286050467f8de319be02dc176807521b1) (ReplayFast.packedGroup 6 0x156c1be897d07e6238c42f85af06ea00e401b82eb02aa24c44b3811d0e1d0fce035822b006e00ec01e8539050e1454948437d82f60df4471817b007200dc008800f007a113c1f9885f239205741a687f905020e2c45c8907052647cc4a8840d213a123c236813e86fb05ec29e85e1007200dc01d885f12620fcc3fc81c3043a0fdc175815512ce04748c58dbd06fa361a1fbc21d038605ec42f8271050222e41498fe50d561a24357897c87e70a1c8cd43878b663ee21bec039006e078411f8e4086eb05ec14a888e86e716cc2fd417b8c2e05ea199c039006e04ac0aa4331806e00ec0e8827f218109be13f81fc82f705ec137892a865f09e42948497065d09be137852902f617bc2f08817108a152c032891f0a66125c3f081c304f20cbe0c883331eea0cbc81d87610d120cc438d432f865e0cec95284f8866709e429487170e421acc317868b0ebe07a4199903a86630cc40f4436f8a9e448a137c17b0bde24ac0328531118d05ee137817b0bde0194299836f11021f5c12d883886df17bc032853110dd0b66149905484df22240bdc2d902f6111413787c085d700e401b844502b90b660bd82eb052a0dcc1b7823305af07242d485ef00ca146429885331b820fe47f98f8b087e0b5c16c91f911a90dbe0098fa9007a177494288ab03ee225c77682bf06dd0dce01b803b0e7a05ec0098fa90bde004403285010a620ffc1b987ed058a23544279075087e08bc4a191f120750dce2f780650a6205ec2dc85a90bc2125c1b982d7107e09e483a822f0322232c8338fce86e705ec175854b0b72178415f843f00263ea42ee85a9007a41d41b9822f03e61f940ca83a9034a442c39b83e11d5d0dce15f843f00263ea401e885506df06942228f1085d717bc01e8065250a207c299880f057e1f3c21f81f310090b662f780650a6220fa16bc5310a661f720bdc5ef00d601b40bd8961109201944ac85310a66234412d87e882f7004c7d485ef007a05ec1178233100a216441d82950bba019442788550a62069441f82bf0f260a5c783417b875616e42d485ef0bc205ec40288590a96019442785190a6214cc24b883f0fa60c4c0e1909a82f710ec1d585b90b52178401c803702f640ec16b882b0fee0a548f289771202148c0b285f70e1209c481088dd23d6055216bc43b20760eac0098fa90b7216a42f785e100ca14cc3e78195052a460a0bdc0131f5216e42f0875f02f640e40b2845b08b20b14009890112960b744c442c58bba25c2161c22f02c90aae21d85a90a523ebc353426f825a472212dc2bf087e07ca10fc53100c907e61488277164907d61198ff283e740ec41e8f74834f16b4318419785020aa20cac7f70bba1fca0bfc451007200dc144815c82d3116481e4167a18a3dd20b2c4972029057e29484248283133495141358b663e6a092c19104f2047409b88bd0462071c91a8fce820b0b4c7d940fd8a561cc207dc5ad1f29037682c82731b4902ee01b803d253102ce15f8f7481571ec422e87a6812302fc0ee91470cfa19dc361863f05860024048407f8b7a487a03dc525095101860308f5506b63d4a030c36306be3d3a02ec05100ba34da02fc5930a0a18340d18007056e436c30290dd1c55017603f80510166001c15b850d0a1e167c27e84a30b16017c0a0814f029a354c6be86011ade09b403081f500ba35e41a580bb066a33c41758bdf1892096c3bb81051ae10176028807f00be128c03081f50282354c0a68d6f09fa162c0a786011afa001c15b90e30eee02ac678807b00ba17d424f84a3197206cc6ef405d80a201741fa81db06de0f4c3318d7e8157128c0fa8007056e438c3bb859f0282143c0a6826d1ade13f42c5814f0c02127c460815f1bbe07dc5b982751971018603f805f00a205340a78d6d017233c486784fd000e0adc28781ff20ee174c874405f80fe00dc028805d00c2001c02f8147029234546be80d9079203f432686c501ba35b405c80c719e235e4024815f1f6a0ce46ba8d7f01560aac1f2821e81bb01446b78d1500fe001c15b84a303ea03746b4812519e1017e02f807f00a2017400382b70b3a167c25180f3019a345467880d9017602e46bc8d6d061607d487188c11ad21ddc6b5813502a635bc11f80fb0ca6065a09ac0b300fe00dc0288d15000e35f41e4892100e1017e06e805100ba001c6bd8d1519e20f1c06c80bb01fa35e4326805f07ea195c0f58d74824b08fc05d8b611af2438c3bb40dd80fe00dc059859d0b3e012406680f306723f72066c0370946128432c405f8b26167402f83fc80ff01fc05f80b50182014400382b70a1a13f424f80dd024a03341fa8489090e34dc6b68d751afa35fc87188c107ca0cec6ef8353187104966bc85930b3a121c678815f0801037603f80bf00a203740d38d6c81bb01fc066c0c100a235e203fc05119a5017e17f90d080a3018400380bd016e0fcc02f8ce51996438c4608ceb19ae057c67182ab09760144667807f19a2037406682d906fa434a066c15f19c60f941f08ce9090e339a03fc00702be338c15585cf1f6a333467483e5223a1d02028c0bd00be0fcc67290e319d602dc66588c119ae057c67184bb00fe0124456805080ff001c24f803b019a25c2028c05f017a0fcc05b8ccb1182335c67290e319d6057c67184bb0092164c2ce850f0b3e127c66880510072))) (q (q (ReplayFast.packedGroup 6 0x258209dc45500d600b4030822b0a9a01b405d832b074a00ec01e813b02f6085c0e1826f1b9a3bbc6e491890ec23c8c0f0803b00d601b401680bb06560e9477780a900723a54120812502fe0cf419d85f7096509be092802d0076083410e81dd0f820a6c77b4217824a11cc3c6417b806e004c72a820b1ca504ee035802d00c208ac2a6831100da02ec19583a5001e02b4054817f007200dc01d803d1d0a38ec7378e5f027639d41b3833d03ba08fc12086d9209a1fe2030c54d062201ac036802d01760cac1d2800f015a02a40bf8039006e00ec01e817b00c234247428e3b1cde397c682813b067a08fc1208e79042e11541b386d90c523dc42fb81c904fe22e210bc125032b0a84823406182f601ac036802d01760cac1d28125002a00f40ca821720460b84030826f11620492137c7b7057e1ea210bc06b00da00b405d832b074a049400a826f08d6019416f87af0f6e085c3de426f88e6049210bc4e105a6133c7ad419582f601ac036802d01760cac1d28125015205fc4cd87c10b56065422a847d08f6252c4b0903d04ea47744594195805a049405d8013002a01b48118fa911120b844c481a51e260d8c78d417b824a02ec0168013002a01b41c1817b06be0d6c3e0847320463ea444482e11312069478b417b832a00b40bf8383133614a405485ab0bbe1534007806b017602b401e817b116608c413a81c920aa3fcc355833519fa46f20cac383005a05fc4cd854d024a0a340ca8ffd042e262422a846b08ca252c4b082d3087a4a4a10bc06b00da00b405d832b074a049400780ad006e005401e908905c20dd419b8e3d06b238e20cac28d024a02ec0168013002a01b41af835b04221f04239908903660b8478b417b824a003c03580bb015a0a6401b803d1cfe0cdc71b413b806e00f4742833b1c7504960bd817f134e24dc092843f027623a2092c17b005a267c05d890d024a1d8449b86d502fe269c28e813b11d20e0c8e18982827705ec0bf89a7005a267c09287610d1202ec4868835015201ac01b803d00da402c09d896b063e11041a984fb0a7206543ff8215843a456a09dc49702f6267c0bf89a70a3a177c41a8315237649ec45e83310ffd04960bd80a902fe269c016899f0a3a20d42a080bb121a003c03580ad002601b449b8125117a08543ff833104fe23a41d28fa907fe0e0c4c1817b11d205fc4d385df106a00f424b833302763a141078f0e842b05fc0bd89a720760a041ff412582f605fc4d3851d0b5601ac03682750bee10dc21d83ff12d60a1c8e487ff024a402a05dc0a902fe05ec42089a7042e1ffc10a903b126e10fc21d88e9017625aa10ac17b108202a4016899f106a085c3ff821d042a22f40e4817f134e09d43b086890d5e260a10bc17b1082085445e80a9005a267c0bd883502fe269c28e827504de1d647c5821720a909be0bf817b134e16ac01c80370bee10dc10fc28702b908560bd802d1082267c10f817b106a086410e82150ffd087e0bf817b1082269c41a80a900d600dc01e806d043e23a41c58331069a1ffc21b8279038640ec8a9900a843f0a040bd802d1082267c0bf89a700d600e401b806d126e402c17581551fb625aa10ac037007609ba0d5c55908de184a054c17b10ca170c2b387928023170c405806d002a01941708567002211ac20690b280cb004c00a806d043e4412016c17f00ca14cc0d5802d04e20a0405487f90f9e1f5c10a87e10fb208bc16b40a980263ea42ee817f00ca14cc29882c51262227c40b8925123e231c2ef83f701510b160098fa90bba05fc0328531007a00ec1628daf051a1004418888f12fa263c4718191034a0afc773440182fe019429985310a3210041fb928d087e08c416b880e880322ac12d8896858b05fc0bd8835134e224c45e822f042e0b5a0d5c17b035500b60bd802d035721943ab914e805b05fc03284fb006e00ec39f817b005a06544d387f9217e09cc45c419582f6370413c87d9217e1ffa016c17f00ca14c401b803b0e7e004c7d485dd005a223c40387d7110221bc44280b58bbe070c054c547065d00b60098fa90bba00dc01d873f02fe00b441887f912fa263c0d2868c805b08bc0098fa90bba05fc03284fb007a00dc01d873f0ab605ec2ef802d0ffe1f3c0ca87ed217e06940d58ee3094e3c0a016c0131f5205fc03284fb02f601ac01b803b00da00b480582c5103e42fc0d288ab1c9e3b8c0ee8212805b004c7d485dd02f600ec0c88ee3005a20d40d28994805b00ec0098fa903223b8c02280371c9a00f477980391d2216ac117806b005a004400785c324aa02a40848e6d1d5a02d408887451d920bd40dc8e1c87ff05fc0bd89a708760bac4b542138392084a1fcc5af20a10fde0e481c70f9d0df60d2928a86eb01847428e8706b23a0a199c17b11d20afc49b421fa04611ac16f417b82fe05ec498837502fe05ec10f88e30622241c1898967066648944cd437582f605fc199899b06fa087c47188310a96178401b803b07ee14941fc87f90e7e1cf41ba8271117234a442f43f982f605fc10f88e307ee0afc292837d1062152c2f081c30d6e1acc7ba885e87ef05ec0bf897c87e7154c1c98463213d0df624b897c843f05ec0bf8333043e266a145c28b1a850cce0bd83331f2620c2199c55b00d63e4c1be822b050e05ec1f988b902f60ccc3e343f382f6) (ReplayFast.packedGroup 6 0x45043bf44ad845e091a223c39d092907c629186050e2e113c38a809b102a07c4494914110e907c63c1821701320e5c7de41ef8a46181438f86f10b4e07bc4628135088a233a0f7c5230c0a1c7c37885a7006a00c43ce88c5026a233c233848f08060f341d391aa826b10ec0f6409b813626340f7895d089604d20f7c09b131a07bc4918439089a235a0f7c92310a625bc2d7809b131a07c446b84530a6a07bc0fb8231006600c41d586e10de61a7412482710bfd07c6429802f006a0c4c0f883470da61acc4b7831b806600d42d784b083e314944b741ef813626340f881d1050a00bc01881ef11ae02742298e45220645520f8c0350fe2214c49183ab0b621b8437787331eea25ba0f7c02f006625bc16f892283db0eac37041e7875a16dc8f2409b8136261c30b89930b86159c3dd409b83ce23f40f7809b0bea07b415e88d703e225bc2f5844722d21fc215ec02f006a463a0f6c1ef0c61026e0f781ed057a00bc019809b0fe207a40e18822857b18a4343409b886e079c47e87870a6625bc302871f0dae07c48b48509057a235c1a8809b077d0af621f892283e300bc01a8381073618f446b41ef8a4625ba0f6c5f90ec21ccc30a41e7805e00d40f688d70a52079c4ae843d0c89079e49181ed11ae14a40f38033006a16a430085f70ec21ccc258896e83db07b43f8852b03ce14dc4c3802f006600d41c682bd099a08640f186870d6612b44b741ed8636079c29b89870aa600d4003802f00660af4050913903da07c40f78e4c8bf310544b741e78a6e261c2a98035000e17e44ae892303ce1fc432388d71f3e07dc13a88528c8f16a421d83ab0dc21bbc36a802f006a14a482e41e7924616a42fc895d08760eac37086ef0d121b5429b8987006a001c01780330a5609dc82e81f711ae17b415e9139043207040f3464586260d1c318c6d30c531acc30ac96f0c0b00cc01a85a70961180621b8537130e10fc46b919322be469c87b45f98c0217e43f846018a6e261c29982250a6e374c4c345f984e21e1c13b851503ed14de30b88411325111e2858033006a125c29185a709621c5c390868b088e14dc3f844478aa2153c4c985e10aa623f4411853b005e00cc0e181e90c5e47ec138831511ae2574223898d0bd709e442943398b760b4c2a28457062a0eb436d8364801f003c19c4433801e10ca221c00f0885179e00791328263003c0984355801e0d522e7c00f1e6d04e600781388ae7003c2b94325801e0c920eac00f03a90ee600783b88b33003c37d4539801e45da1cec00f073914660078f968a2b003c7b34513801e442227cc00f2035138e00790fe8977003c85b42a3801e0a8a259c00f0e7112a60078ee0877f003c1df4397801e0e5a1d0c00f074111f6007900088f7003c7e24441801e3e62015c00f005510962a58366883b069420044158b4e37ea200d28b1f8e489a1ffc4970b5e08bc2c843fd801e0c2c7fd43f785ee19ba1efc5df09c50ed62f1901e83f314ac0fc432f8bbe0cba009c23100250ece13a928c86eb177c7f843718a4a470a0ecc4e703b10d9e2db872a86bf11ac1da433d8bc646ea199c5ab24bd0cc62d49268810f144c04340618706018206ec1c701b9090e2d58242863f0e041ef42b18a120ac2175c5ad235d0b86292926485bf149484a42d7851e47fa105c27304150b56292917c853b170c14e42c58b964a52137c53d17cd0996112827f22b909062d68736842f14c467040878a06021a06fc5e301bd08362ef91bc841716bc86b41118bc646b206cc51f2361019619b80648013044406c83e5001243920eec1370e91066627d850106f105fe027804b0766171c1fe417b809e012476c8e6906b63b5a09dc6a721323942092c00719ba0cdc6fe40a383be028a05dc00f1f2102961d585b90a7a0a448b5858521361dac7fc8607083a0992004c6490d96029400482d4815342c407f4071897a01b60cc836480d711745224065817a4462030c3110a7e0d9201ec20d04163c3201dce771ce60824740403784e632240c88bad04621d748dc8b0e805b003c0384015801e0dc2008c5a908763ebc8b9400f8022003c09285c30ace1e7a008c011005a0492009c5ab0025004601b812505360a64146801501760194008878f015208bc0bf803b03ee24944c789470bca41541d485bf0d5205944b8403b82fe1f1c0d285bd0a8202a411780bb0bbe16ac01c889b113e228c1d491da807309d482a82130d56158490e4037824a0a6414680bb015205fc447880710d608c482a86a900ca004443b8885239e21e2016c037007a411c8ac84fb0a12423c2428352802b00b409285c30ace1f02009c275242d003e00780bb024a170c2b387a4801f01ac036802d01760cac1d2800f10560e0c009881f057e205a009c02d024a02a401c803b007a01b477d8ea7047e3ccc15080131ffa1382009c125007a02a401d8efb00723a9c11f8f33054202ec7ab8ffd0026005401e806d03660b844128f0f09763d3a007c12500c2003c2e185670f19003e09d806b005a0184115806d01760cac1d28125001e02b400a803d0386408c1708375042e07740bd826f1e560d8c79341dd806e00ec71d8e6f03ba39d210bc52d062202a4016817f07060cd44cd89890bbe16ac13c91270bed04ee030813b024a02a4016817f0706266c3fb85ab04f211ac232894b24b6)) (q (ReplayFast.packedGroup 6 0x314341466f818619ba05cc66f018e02e2341c2f11c3906760ce813e8b331664765439580920e5233fd10d013d17e62fc8ae08cfb157c759467b9cae157c72a40bd8cf602f40628e548cf7391c0608ecc8cef0e2c915467380920324016466fa0e2398c73a46639d9a157c767465f9d2e157c74a465d8c6e181a32cc51d0a421fea27fc4ff0a220d4205cc0b91cc9194e00f810c81d303a4086464f8ac63972325c5631d510b06148829315b1002e4f78295138900261b18008800b1d1c1e3800500160b02245c1c9091519261d68fd324b91916067822a87ff0ffc3b542c9881a0b221c7c5c5071d110e024844286f3143428283788ad3034c2b4830d07490676010819c89770e9c25d447998a62bf45528b5508f2312a31ec23104662cda31bc5b90b6a16dc5d74633851e0a4c5ce44bb89762a6a1cac0cb005908e611c8e43018a38fa11cc0c1017a3a320cec01f0471029611980a4831306240ce4135872a04d2318c50109f60124027837e895716b42d88b7882cf09cc0b343f98b5a12aa0d7c3f9035e3dd2314c1e1094e098230ac3d9165901be037822a8c1b18342b185611d891836760855f1d8518162b08f2a806f2d9455a803717f118064ec8295137d12ee536829515010e9e1d384ba8bf30a444eb45eb85260a3c4ff42558b7209520b3c23125463f9435586a90e661a640b345999da6129c76840ad815a05b229bc4a705ea41b229acb83045e2ce2276cb3f045e2e1a25ecb8f045e2d2225dca8b051e29ca1d3c293052229aa130c261152a12ec14b89b484c33e4c25d828d097a2b1c5628aad0c2e2b0c54283a704c113a61da8708897712f456384bb1586185c7c98ac489772a1425e8ac709760a5453844bb950a12ec54a87ef14f60e8411784e9150a49045628aad0b5212f456385b90fde0a0428a82a9157608a41ef83971f4113a65428a7b045e490456284bb152a2ab42d484bd158e16e42f087ef04e2074c28a8a711f522aec2ee83ab23062b0225dca8524822b141d38aad04c34904562826108aa1fbc90d8aa324a612ec55b43a784ea29ea130c5a9046612f456385b907be2aec130876b079a29c2130c5a9046612f456385b91ef2414c8ef8261086e10fc1d3811d1f022a8a25ec4e9097a411a214c313085113a623989b4897b0a6c4da44afa1221c2a256c4cf20b1122e2a0862e888f0afc7c7904e883b0a1c0aa43fd851e004a1f9c23102c90f661ec8291052a2b3a192c26d211a167c11b832487b70e047f6433789da13a490042c1a2360cdc16043d18276407476343cd8526418a1c7c5b309b6371c85791b707fa176a1c6c543251108ee24b823f047645fc258436b88760c54008919d09ce3ffa1a1c4fb0c190d06297856a860b178c92c42bd853236ba126c0d10749089e18283a483e30e8424a41ef805e00d421c83130a3e490c0f640318a66089c1aa84c080033e4c000803112f503962a182d308ba1d3a02bc4710c6e04d42494031800200c402b409b81ca03fa02bc98111621ed2018c0010136015c0184135871e00b2018c8f7123a12642da8543026a21fc2ef85a90062185c4ba87b5027b0e4c68f4031806a00c4201840d12820ea41e686eb0ece1bd435d8607049a0faa09ac87f0f0a16d42ef8499006a00c409a8403081a24744a085a9075211641e689570f6a1bac02a86bb046622a209ac45509260e4c30b897480af000404d805708ba116c4a087b501ce255a02bc87f0a8616d402b8957027a1db448e85a9026904f63c2860705221ed402a88a8826b00cc0188699095a213202bc0571239016e2ef83ab1fbe382202cc2950839015e2d481351d26382202ac2970b31000609e809b03de07c429286050e3e1b5c1ed86f10e2e1c542d3802f006a0d0c1a38341057a0c3c276800112264a0c48b400180aa015c02d8059006a00c41e883cf081215ec38086e700020e2426784bc868710dc21f8913122e10342e38e6b08c2428c1b5848a83e31494302871f0de21b5c38b87150b4e026c017803503e20e3418882bd1eb21d2c1a18437099a0e0424a840f0f0615cc494438d8b4e1494302871f0de207c41c6887487b700bc01a8313087a0d1a1c6c5a70a4a181438f86f103e220542d385250c0a1c7c37881f101360e342dd87170e2a1d9c0198547034a43f47eb82cf07b624d4494829507e6181c22c891683e300d401881f087b7151c2dd803512160a5430383db1a0623ba1c6c5250c0a1c7c36b87170e2a210445887a3057a4a2c21f8815034a21d20f8c43f05d907be7c9888d03de16b449741ef8a4a00d401984b10e421a740198031095a217209ec09b1f2607bc470882f027a07c44d285b508aa1f142368471129e24141c68fbf034a22321c6cfc30eda111a0f8c4730f8904f609e89a511621f1209ec82f006604f44a7840d10ba16bc44690fd13320e6c249413d905e04f44b28459088e1dbc7fa81f1111a06940d69141080213344cc838d1209111e31981f1852a223209ed09d129e07c44d287c5027a119c45b849d088e0a4c9138904888f1db4376876f0e6600cc01a80311e0224bc2c683a70b2a16b41e6901d095d07c60198465229e24bc4cc888d0b5a43f20f7c0350062148c2d386050e3e1bc40f781f1026a111c201840d079a0e9c1d4893d24da1eb2223c5230c0a113c38b871524c6111c04d877d0f12) (ReplayFast.packedGroup 6 0x1823d2d08104d91e8e17b840887ab0f548e541058b7604123c6c5210f190b2e2a782ca89d313a4774479f975a0ff4587477d84621df23cec1a10b451cf6605873d177d1e5e6638cc31836331c5bf8b2907fa2f323c9cb1d196206945df47878f0e116c22c8c5e8f0f318c22e8c9487cb12642a3830484af069414a8543093208bc2db87870b22442c34f83e504ad1e3e2df82c28f1b070c79a478983860c542f187890af615fc7b984308f130c542f18ee523ca1c2c2bc8da88f0f152c14a822f207241223c2c1c304191e0e2958da88f030694784475d852a1d723bfc53d0eb91df60e3923a85db0afc17683708ecf125c937475d8b6e11647e0475799f61b2a3a4c5a903f11d0e14987428e8b0e5c2ed459b834a166a1f6c3a9045e16c41f6474385222b723a0c46720491cf66c28b1c87e70ea41f94739892e19ea39bc3ad00fd1a2e0e185368b47155c8bc4537862a3eec92e415f8b56057a288c76d0ed6479c1da407185a601c2283c3a9210514062df823320250fd614985a30e8505ce1a4820c82e3045c29b40e982e203a40b9437f8a0a0fd41bf442b8a0214242b5437b8a0e14441bd4327864e48c2110c2252421077e52b8a0904ea278a078c0f10855028e0ef8221014519be345866e8e573d2477b8f311cb218a47a0468b8d1609cc13c8a10885f074421746098e563a7a276c60909d910a61d684288e63088c154472b9d3a0f0c1e28e9884073a8c7a141cf844a14cc39f8203039e066a390c69514cd0ac62e282b08e272a6413c8b448e0f396c7a18f4d0c523be22fcc5f913851bee2d485a70b562d82370cc5d0dc22c3237ac27704f22cea297c52b0a5d1b8663c8bab00b2322a2b1c6e10ac6276a379c09701a91b8613a8277135d1b6e93b8a108db33aac76a83e11db90fce2f283f28d9f03fc25942ed9fde0bb229bc1bd0a6d1b3618a870708610e3e26f838e863b137c18e46cb9656381460e45cd8b9a430a319cafd0c662f82363c29702dd1b162a891668d87001c17a82e91c411a76024804f06ed1a56507829313a50e7e28085090add0dae118836a863b14c41aa839f01320c7233dc4150a460cf43b0460d940a278450b89c90a52004a304c23304622cc2302cbd71526300c12d8b3e8bfb0aac50a8a1d0a460cc22d1cf7b0799161e11992148a5f148c13044bd8a9214b40e38fe520ae3fe42bc8e18871f44fc1aa4379980e0a445dd435198320a445e5431d86a20c748d440ef8cf603ba1a1c21d153500e6147803885fb178c8eb42e58c7a12f2165c52f071d01ae22d806a82eb0de40ba42458a4a304a038c54500e108462d58244805300a416541758a1a14141bd413f9e5e18147b140b18942127c2868505152d02062fe85ff0b0e0d0a004c0811f3a14142e180090bd21b32004c0091162043a004c08100120a9482340098ab600240408de10162034418583a5089a408c823828d027e0a64108802c80130204058800902921242004c0811bc202c487480b92046411c146813f1f260a642ec86630c96183417e8009138e28bc5198a03007227c2004c0811bc202c487480b92046180c09f904705ca0a6424881530bb2192c33181750cda1cec30682fd051a3e4c108844f072e186c16680970012158e13c868a832b065476f43639e4a158c7ab421186521e643e487910f7e00e43ca40b18102411c15280b0801300242af8694833b0c4c008413f810222ba058c081208e04fc6f08299053602c40ce848901aa103c222868c833b020482382a102b9065676a83631ccd04fe040819502a9002679c800905d23cca040c21123420202077c6c31d61020610885e90b8611942398487081e03bc040819d027e00642ec85d70c11067610880ef0ab606740a3874d0c8a0a64154419d88e603bc108840f0906119408e814722520a6436287a10f721f243d98c170f5503be108869d090605742eb82a108e611942e185e922b21414077842b033a168a34ec48305020572341c0071c3a1a0c1748e14885710ac8b6460981de19f418f42118422121c24186c70d9618242f4869d0d9b175c04d46cb8d8e084424184870ab64564842814d013a191415446c7890605646f782110132121c150840f22b245ec89f802c8cdf27a44d7827713b50f7e2d483de8cbf0c5479a40b98cde02e2108c21108ca11cc243848302b2056c2ec8f930cbe033c90983968d8b0aa433ec0cf005919ee2b1867c8c9f19ec2b0864e8d87158475e465f8dca00f2325c65f0ac2192a01ec6c3007908467c982a70906121c237846508e6084437285d90079084636386c50ac6176410846c58f021b1450d46c7944e0e0c50b46c58f0210ec51146c38ac60842360ce750ac23a2a108c55f1e5900f679485611ec100ee01e803b04223c8218fd0c9063e15846e546639db6198a34ec71307dd1a5673e835b1e750fbe27e850d06950d4e27e850d06a508461088efe81c3038408640099cf23cf479c8eb500123a6a01ec03d00750de61f78378840b13f428782048d270a6c0b7430189f647da172c30105c91a3e24b849919751a36887910d027d0ace15980288d1726c413a89ba8643045c70e409186760242061c021064102f634580c301791a2e05e80c7017e3922011c02323211a1e3bb91d904c10c86012813e8053128401442e386f60ddc19082e2818b03148e34683806a))))) (q (q (q (ReplayFast.packedGroup 6 0x19686780050bb2000c00382b7008a0fbc46090e7001e13f42ff85050a1a167424f84a1081a0e2c2438a0d085a3e7402386c30bea068c04980f2808b113c001c0030b1602f486784fd0a0a15b4002800f0bf6001c01a850d0b3a127c250840d141a1b0c0238091008a121c460842d1f3a439c2fa81a300a2387408980e12426144c6a78d5101ae34fa022c005001e000c05e840d0122162c24f84a1141a011c86784fd0a0a15b42fd8007006a0114248831f017e04c4460823921ce17d434181131a9a352419a8064812313f4282856d0b2614342ce8145090612243b480b1086a011418f81a30f0e053c6f88dd91aca33a427a80a28007024400280bd09fa14142b680030616003c286840d090e0574126844306fd024600284890007003c048850509fa15bc05e831f02ba02fc002849f09421034506804700064a7c04b83be8007127c2508a0d0a0a13f42b7831f017e04c400382b721d601142c585fb094606cc87385f5018e019419a8d2b0792000a048c0bd063e164c28284fd0ade00140038035093e128c250840d09061da450680bf077202c40d180470f0e03cc7128e331afe045c0dd80c480bb017400380351c3a017e08b81131a21003e15380b9093e1284002840d141a001c01a82b70a1e13f400780bd0d86011c0a688c1219e23e402f820121ce1a1c70e81131a9a333c6a88d3f1a72024469d406598624944628400f800a02e424f84a1081a283400382b70a0a14342ce800f090e10b47ce81a3017a433c36180471182439c06380cd071603cc1e480650127001c01a809281e713f4282856d1a3634cc69880d78ac21e1a066c0b9093e1284002840d141a02f43618047001e230487380c709fa121c286859d085a3eac150844301d21b92063c007006a35f4697809380a20c82007c505001e0a848ac400f8172141427e856f000e0adc1f780bd063e02fc04981470bce003c15087b5024a2882049c0b9000a141427e856f000e0adc1f780bd063e02fc09890cf092201147d5840f093e12842068a0d0b3e055c063826911820a8401690e70ce6024c8e080d7019a03cc6bc8d151b021ddc1e484d881e7001c0bc8fa50cce344c6938d2b046a33b2066c7971c01031e2ce859f090205d4066810f01e502fe003892d11be0afc4bc40bd8bb2001205cc1510296001424480050bb2141427e856b219e164c286859d093e128420684830ed2283405884350346011c05c878708a2185c80140b9800e00d46bf8e251c6634c46ce80510abe05c204ac2050b12001a032c7771bbe321202fc0511ada02fc669404580a235e40638d6c800b00148d0805e800b1b840028007056e164c27e849f0b16176c44190e309c2374c1d181db002a011c022805d219e230415181b7012a093c032405f800a017c2c9849f0b16176c44184e124260e8202fc0050b2613f424f858b017205540ab84850bb6220c87184e11ba60e8c0ed912f002a050c02f40b9800a0344867859d0b26143c2cf84fd093e162c2ed888321c6138400a8dd301e6076c06680472542011405c848502a605b413683d703fe19ba05cc0b91182046a022c2e9000d010e00382b723c237ac66d8cf907e2379a002c0050086051424a4043817a09f47f380050a1e167c13690cf040a0bc424f84a311f203fc02e811501ae06cc02182e7040e02540be80450cce0a9432b82f3072a3fac1b9810303d606d41288d8e83d736b40f58db286e734e40da8d3a85e705ac3374207800e00d43138e1d1bca35e46a9820719a50b9e00382b71ade478466d8d911ab509f690180048473398407040b980ba045436d40959ad206d46b54065800e00d40be8e1d0cd61bfc2058d9b036a36ca022c007006a05f470e8669036e379466c8dcb00ca3562002c09505e60bc411c86e1219e0bc4003803511820b9c0228e1d036a366c6cc8d17000a335204ac729092a052424a843709fa02f41b985050a1e167c13680b9019e0f5c1529159089e0254220867e812b18a4370800703ae3f8404a90cb0f2e11ec06b827d1af61d1c68a427d834601440be86170cd21d5c358827c8883431c03743d7800e37b468e90e11ab502e6867850509fa15bc46c8441008e125405e82f10a1e07fc460811b054602e4227907685471b8400380350c6a38743808d7b0546102a08dc007036e0f5c6e841158236045236dc007006a387431a8d7b1afa1c048a142f385e2001c6bd8d790db63452178c00705e20bcc71146e19a5a43ba11cc00700a208e46bd8d790db7001466942e7800e335c6d98db1000a346205ec2a701790a8e00382b716f502f62c58593093e176c28284fd0ade13847f5804705ce125421b8493000e00d415b90cf029605442288153054602f414082a1118245640d1862909761b6c3cb91d908da11c430b8d2d1c3a1b840db824e8db7068c34a86170db518a60038dff1a4243846ae45f5800e0adc24f8d7d1ade377c3bb85f5197116266b48d6f19a618a46c045658b121d5c6fa405f854200b402f891480eb01d40358d0c822b35ec08a8d36808701140218d3a8377230487341b7837606dc6c145178aca145a3dac9fb247e283a0fec19b03f90ba617482f31c2d1ebe4e98a6105ae283a3d4cbdd18a60a4c57c47978f2e1ea414a87970e862bb21a1c34315e11eb62818d3c8f532e2c3a18bcc89bb137401640619eee) (q (ReplayFast.packedGroup 6 0x1d6013844508a2113c21b81090a3a017c02b80750376185c0da41bb8c2e017c02b807504de14740dd838303a6092c5708739178d074e35281d303920ff43b38b7883a72b5c13a903f0ec21b541b88b2283772c145d183fd16b901d60d986170b520eac28e8bed00ea2d2460882bf06e21b4c36a86b30dda1d8425881b7879e08fc81f41b58c662bf40098b548367185c5f04109804e10dc28e805f0c2e01965fc8bad161e0ff45b2405f82560a0413482971f0e0aa411b8645005703fc0aa4027888a11440158a570056009c2228a54804f00ac02f84451472147421b8027148a27dc1d485a90bbe210451589e3139a0ff4504828105323ff48178a5308aa0fb4081402b80be00ac2288a65089e114421b8109004e293451188411466019422b8ee90e161b541b88a5c82131144520402b80be113c21b8841004e00ac61189fb2066042451087b50a5204cc2d48a311496283c4f3845704ea40f2099cb0b16c6004c5fa41098bc610dc14c905f1ffa04742138a3f13ce298438485a920c1009e42085c308d6408c249835f02120edc013912c8057147402f844f086e04cc01581a3940227bc4ee83fd138900ae42085c3089e00aa0beca9f20762d3a099c05f1082113c22884370266124c7ce904707020a64152814b03461b4c36a86b30ec240fc138866f227a062c827817c834716a41a2913701160afc0d1866f148e496c51641a3850e0c02099c841089e10dc22a813302961a9c155870b0e661b54602817d941609d44f2414b940a27cc306828f139104ce2e1802b85020a6482f90bf2062074c7fe82a9025e04cc28585090bb604c401590870b423df415a405f88a2111402f814b14ad05d65de8b6f0f1e32aa0a5c05f088a295430b805f01c1040e117918481c3111452c405f888a113c228843700be052c0708a2301c2299452083ab0a7a27f450885b9052247947e08a3302a6028a070c0e1075616a4081861713f61a542dc8233206e1d420a5c44f144a11440a58a6882a317141e8414b80be10dc2948a1313fe27ac1fe89d681fb0e0c1b88cc080bf11142278451086e052c0a8805f01fa05d422d817d02a628c20bec1750c2e054c08d4175875605d44fd89e70b7208bc2d8817c82eb14f430b89fd13aa16e40b8c2951f8103f60b8817508b203f405141758b620eac0ba89fb0b7208bc0bec04320963f020bac53d0c2e27f4526875d13a905c630089e70efe185c5b44151829611440708a408297113c512843708a2113c0a88a430502052c0a98a6713d6171c1e9817108aa124c53483b705fe36d412681fd211a047460b8a5e82e316c40f7851f06261a9c38587090daa1bb452f82bf168604ec76382eb067e03640c784d302320e14487911e829710dc228844f088a054452185c705021a940a589eb02e2124c1db813505fe36d44eb8a6914ce0c4c13789bd043a070c81d82790ec236f438d4171886e1154353862d0ec626f481d8a6882a704d41644151889e289422884450d4a290c21b815109260e044f58153026a44aa0a9c3ab0d4e1c240a989fb194a1e3c65f41538d4e1c2c36a83130a3e0cfc15f8a5e82a3114422286a514860eac22a8a670d4e1c2c38487330daa27ac0a98151179e30145e341538d4e1c2c36a8733194e301464f41518f1e297a0a7d061028a070c5454083853603a4041913b0ca61a4a0a6c3ad23c9052e28f852d1595051e22a9236828b12642a386b88107020c89d414380d628aa098c2a5054e099a092c49903921dea08dc45b1465000e001851681d7000c075409b8006026a08bc003224103b600180ec822b116c2948788821f14ac2948aa48207185c50740fd8c2e292a079c9f1045e277a071c1a504a9038630b8a3e81af185c52a40cf8a6242ba066c45f0711031e281850b0ad503162968788817f40f450440bd84ea0c0a05cc54b0cb902c61ba876a808b14cc0e880448147293422c8a56812b099413f81d10f49024e1c6865d0a962c5a048c5290bbe1a3c6588cad16e22afc58e8793032207cc20a854703863bac196870c811328244e689f71992294a03acbed07062f82032ca330706288a02fca210c2e288a02ec32706ed016e13f842e80a316b412240478b5e08ea022c5ed0649010e2758336802b16a402d400f88ae1922003c5ad088d001613b80fc800700142078015000e000c00780ff2426038c33e815a802b0014244850f001e167c0028007028a09b486784fd0b1617ec001850d093e1284206840f141a0e540a782050112010c21982a505e5001e00784fd0b1600142fd80030bb2001c15b850d219e0114028834f07de173c18588c1008e1b0c00a4051808a000c0078539008a000c867800f09fa162c00285fb0bb2081406785cf008e1b0c028830b1182005600a8d2500ba17d2028c0050006003c8678205019e173c02284fd0b1617ec2ec88c11a4a17d402885cf008e001c01a840f0d06005402f4045800a12240228003219e003c27e80050bb214142b588c11a4a191404a805100060a9400285d9000e0adc8758035093e1284206840f090628341ca80470d0603a40498113021e3442022c0050912164c2828003054a183c0d1800f219e08140678149000a000c2e7850d0b3a10342078483072e0e5400a80b1086a05b403a87a6800700140018007056e01141f7830b00ca0d4c06892130059) (ReplayFast.packedGroup 6 0x47cc2968057192d002e14085ed027a04ac14b813304d209ac154846d0b1e165c04280eb02d5000601380010056002a048c09117c2309c57e8c4b069219ea048c529207e1d8436a9137057e30445918c6906920cf2015c2251fc20e842b884170de60d52005c437089e11140138001027a002c015809103a6024c27685a9012202e2049cc2b174e2fc45558c5716120a5488381c704ee15240b986aa8057009c0498001001610dc228844f004e031c07085a9027a1214236802b021247a431687630ee214bc0be85f70206489a084ca9d17a207e45c8402b88aa0eac2ad864705561a9c138862d0ee2040c0cf802b09b60dbc2ee857124f20abc7d482290042027c383872b0212479491385b9165e09d45c2410986120fdc2cc4103897609dc13c861481c3009c0498027027a113c21b845508da040c0708bd315e630b439c8c1e81c31bec29480e1207a17dc5f78c73160e48bc3b041038dea2a3c13a8a7481c32f8c57f8b9f07fa2d5a063c13d021e0194049810f08aa131c084400b804e000414b828104d20e842cb80c68003009c222844f086e0004005922901c1038e5508261017a29e2070ca59012213b451c85a90173181405c82c10026001453c400b8002009c00580938742124a005c445089e114421b8485001500ae31b852905563f042a581a680170a7c7f0800b09b617742b88fa9054e008401280c3231a00aa005c4550d4a024c0a583ab0b52038405a800b0205038622a8469016a002c4e2854b0cba1dac7e68f6f09ca068a05ac5630555024e807810f00ca0eac2d482ab0c66038c57e40918a5614a45504001804e1114227843705020e8424980b5000206c404984810b8e07cc063819f051a49e42668a390172286c22a80910a9603843b7838d0c0e16e45dc40e18e663fd40a7409196e2024413c8abe8173051457b4093804e0a0422783a1016a124c0008455088a154c234813122d20a3405c80e101261dbc3998ff524f213340a78b9715ee06b4620414f828a39445db81ad1951051658a8a6f04b62b4205ccc8318562c2463e8aab0a96070c1978b5e816b136c2e28571054a031a000c28104b2009c22284510d4a156c227843708aa121405a83ab0b52000424085c703e6031c14680b9138a038c081ca1f0b6a0e348f2876d172241845a540e3973a313c0818b54817316a418985290d4e0aac385862d0ee202e4071854b071a3f042bc85b90e36070c54340b98d4e18b43b881db071a2742000c0b50b520eac242845500020a0412c8027088a1144352855b089e154c234813122d20a3405c89c5144a18dc2a5865d0eda1dac7e68f6f084613c408e9013045a09b415287ac817316a429486a7055618b43b881a70172038e353870b0daa18b43848313075618743ba86b1028a2b240718cba828b05140a781c304f5069e353862d0ee2076c32e838d09de209c0d38b1e83b71a9c38586d5164629cc071c2bf24122d0a05ac48508aa0a04013844508a21a94227843703b612042e381f3018e0a3405a8a16818f0aa411483550e8a163c0638266816b14a44e480b50a96038c62c8789155d038e2a5831309320e343b6876b0d423f341ba8f6501c62a0a05acc8d19122d9405a8ab483e7016c0a4809483b711542348131051a076c6148af3172630bc61683ad0b4e040c5a64131855208a41aa84c10a0604c40f7c58f0b2e176a0edc9c91486152c32e876d0ed61a847e68f691eca2e9463a80e38b06038a013c027010601d20bac1c903e903f60e484571e69020e239829b23c6124c0d5808280eb009c222845100ea076c07e8cb3088a114465b8c090d4a1144222844f188a147c29e8c81086e05d458d80578fb60e040e4805718ca1d9c655417588a211146408c9707522ef4148805718ca489c0ba876c81fb114407e8075086e331c0ed8351191e0eac5e585b923ca31ac02b802683d7116c13984bc81fb03f40ed8075088a1144013844f086e15940f581ef075607cc5cd85b923ca1f6c09a8c2483e710dc228844f004e01d40ed80fd0aca11140f581ef0a7a1a9428f8153875607cc56f8b8d0392054c5d091e923ca1c2c2bc830483e70c4c1d585b923ca07cc02b8beb16b6072480b85b12136125c63341f380ae2c0a0f7cc3317562c345fb851f0b72015c62e91e5086215fc19e876e83d7159429e81eb075607bc5cd8bdf187a16e411984590c0e14445a941ef83d61594352851f0efe2ecc5ff8b1116d207242d880a5092e32720f5cc3317562c3463c8bf70b720eb422c8f651f120f3207ec1db00ea009c2288c1d089e315428f8c93088a1a9421b8b2b0a8207240f580fd194d07ae3ed838102a631bc3b38cc081fb324c62a80fd00ae31ba0edc05f004d03f692e870b0daa03f203ac1db00ea1114013805f089e310c2948437180e2eec58c83fd16d9076e03a802700be147430b81d3888a10dc6058bbf163a0ff45b8416984ea05a2099c12b0d8e0a0414b8f8723a904261558331184d01d6013844f086e01d408485a90756017c09981d30f522f745cc85b904661d4413a8b5083a70eac02f852900ae074c3a181db15ba004c59941db8b520eac2dc82330ea2479413a8b5883a72e2c5768be90b7249aa0ddc5a9075616e4119875104ea2dd2099cc1b18a62f34594852907fa2dfa084c05f089e10dc6488ba918622fd429482910265))) (q (q (ReplayFast.packedGroup 6 0x93e027836f11fe0e343b6876b0dda3f3412789090016028446188f31ed223d422288f1092a100c92b88fa849f3f8c12788f080ff1a7492084710f9209b4024804f00ba1334918832304fa3ae403f80a104da0124027805d099a154c918832306de0a341518285019d0a8e024804f24620c3c75c855311b612642a1838d22d21dac40883750fbd0a162948285129245a41c6881b0fce1dbc0e183e4850b3da42db862d0ee2181c1c6854b105109f6237869c84f711c43e5426d809e012422a837704a311548a78911014223cc0558459040223d2127c4530896230c35388f4848b257c21e88da848304b4905423b809e013402488bf106e225460a8911051e08de7388f0906b63c2a11ac96d114e0a4c40e4217850207742408207852e04ac905420585a62642100c049009648ca0fcc7d51b6e21820fac15b234205720f9cbf314c9027e068809e83e30eac189901083d7009c24641db84ea27720cec5290339074e215927e825f0a0c09780ff0e9904be11b812f1fa9069e241800082ff10fc81f417d8d4e1c243768b43047e0baa050c40d0142171c1b0858d0cb600ac0f841738a521bec2fb414399260e3464540ed881a123a050c0a1081a03b4015849481db0e84050c4cd081a002c0a1817f08aa11b405040cf92b6257c48d927d071903162de817281431e843d587b302761ee203fc8ed127625b409d898480170e6c00587db014211341cd80cf02fa133426f81a7036a002c7de84030a6202742278099234e0c74916910f071e486c00e83bd06961154076830f045a1a940d180c500fe23ec43988ff11ea23c447985ad0e6d01fe297854d00fe2524493897312be1fd421d84970d1501fe0e9893f128a21ec48a85ad075601fa0e9c4990a9a1d2c16987250e9e0dd41d487e2818b20844148813103620642d680c48017113c93181a702fa0e6c298800b089202641c7400b834e002c04c8396801706d4226817d081a0e6c06780a1003a006475c87c9077a002c076822d0f4e1efc3d587b30f6212642dd8014837701643c841b58b861cd42a882a52491069e227821682fb0e6c215844f0a620d2c24a817d003a0c1a0d1c953106626ac484899100b222420bed2210736113c24a840f08f9000e2c785db000613820b9c547034a12fa0b8c40d08d6123a037c06f1b69054e7c989fc829f0004247414b881a00220a2c5df0f05050e0258690827b107c2c04131a48230c2087c285070d04260588f931879040e0818a18816328640818c3f021211542338471186e308418a8549021e2f54140812b052e3e1c5a78b9515ea2a7c13c85b9052a181c6ee80b0821f040c61f810908e230842a48467186e11545ca85b90522181c3b58fcd1c1230a2084c8cd021202d42478491081e0e8c0164109820630fc30b8c3a820711cc8a78c3b01c7002404140e188e6411a063c12d08e9031624c85bb0a0e1d2a042c08514cd021e1c5850b0a06113c8ca85d30132221c7d18471010d02160428a4a816b00ac05a805f00c902d60158027081a111404980090806177c21b80b5018a113c52c8a25149e290c1d585bf13d608bc1208a5e818b02d4049802b004e103400489fe816b185c049c0650056017c222802b004e120c03290a5081a27ec2278a3f14ce292c0428a55144202e44e9408588b22952032c085116210dc0158027089e1114049851d0c2e019421b802b004e113c2228093016a103430b80c5180216fc5f08c990806177c17282411821031620680930c2e326428e80c516260ff45b540c58466100c2ef85bf018a0a3c3198241164503162df851d1f9206d413a82330806177c1208b78816b185c5ce8bbf175a16a45c7851d0bde2b840e4824b0bee1d840888bc6812710342018093016a306c2068ca5192203141478b28818b3f2413a8b7e816b024c2dc80b518fe2fd463b8c3120660a4422c8f650c5a1dc493a8606816b02d481980c517ba2ff422c80b915d903162d485b90bbe08cc148875104ea2d4412081ba816b301c64a929704ea2db2049cbcd17522ec45cc8bbb08b23b1c5e14085888a00ac013840d0906100c21b80851082408c00489fb194229545258a31001e2982042c02b004e103c2068437010a024c30b89bd148627fc5098a4f04ee01ac7e440938056299c01589fb004e103c0428437147e283c3a489b8810b0a1c254922280d717e42f58a1280af154c171400f85a6003a005d12b0016050a015c001081e12242ec8572801744ac03584591451000600580270002453c2428445089e11448a784550b8649546d79279099a290452b8a2302762972005c027000211142278451086e453c24286fb1b5e0a348a784550b86495415e9279248a13340a5852f001602d40d1400b89da181400280e280031144000805714d2114400080571702009c228800100ae113c005802b183a1b2c56681671981015e000845100ae29042288bab089e30cc2228c81004e10dc005813d17ee317401582910a92116c58680c51565015e000845100ae27f4228844f004e000402b80850126288c4ea80b98b72152c0b8409388aa49cc08d408580ae0004222845114ad015e013813d089e002c000844508a21a9421b802b0aca015c5c68ba1166a2ef45cd81eb1511015e90c85b900ae0eac8f28c2515523f0429681532005015e90c8c4518ca2c6c6048abd16de) (ReplayFast.packedGroup 6 0x1848a2895480c326ac033806902f624ec03089a30b5200540338049009601a403e838b11da1f2c0b6805f22e2047445f828d0e1e20da03ec43b00c2268c28e85a90bbe1e2c00a838100ce013c026803f0092012c0348911074a14fc18a84571c12113c77e870b032a3c7475f8f5f1c5a1c6c08980b702ee0f9c168807d030a19a406f862080c300540bc806112d905e6033806902f105ee4b6817984021f2a092c46d0f9501861d68381009e0e4c1cd836f122223b44cb8457062a10f41698545095e108202ec2750ea1006e29281f0802f257c16988f4802b005402e804f0032005c00d801d009201844d185e101622674092828d0f86081c84b88b51b2a222c11985b90fb624b44a685a9244e0ea43b58591092e25e2092c06100ba02c44ce892d10b61f0c0278019002e006c00e8049040e425c9058241116a365408e896304ea0daa030c015009e01240bc80b10332081c84b87db034610dc2278445024a45c422a8061135624ec48888bf12da21a428e827506610496352804f0092066484b828d04de049441b89ab12aa244445f896d11da072428e8d770a6d049630b8125200605ec48441a3816206643ed804f0092425c1038491034611542338271050e19640dd81b583f226aa0bcc01502f219b439d80b103321f6c0278049212e081c0da8271050e19640f39171048211540dd861b03f324ec488833112d9079e0cc87db009e012484b828d0376186c49d8955117e22547e49253087623b43a0896c8377185c4a98909117620cc2db845d03f106d605881990fb6013c0249097040e019c00b804b034610dc2278445036a0a3413781bb015a124c08e832903ce185c4a9836712d1079e14688370c3624ec476896d0b521c3a0ddc28d086e018441b861b117e072428e83b310d106d60cc91712416115408e80610c3621a4476896d117e09d40af40618c2e049403082911175068e0588199009e012484b8207009a006424a8491081a03fc0ac81630bb2174426481a30c2e08ea0ccc06700d2033c3e5412588aa185c29e87c911ca254c49984670b6e3f044b440cf8c2e1f22058c06700320a24228844d22a21b3a00ac05d002901867c98890802b09f400c80170036007403f80151b2a002404187a6802b0054030829b0f85018603f80b10012020c2e487bf05a6124c24a845508ca10dc22787b324ba01843d040b1929a038c3d8407f809e012c2359144802b03843c8827d002a17243cc87a7036a06943df401580fe0a342e1860f053a156482384550b921efc3d3879509321e642de822f1f2648343e487b3002a1eaa03fc28d00fe03843c8407f80fe0a3c3cc828d01c101fe146904708e61e6a02ec07f016201746d781250d3a066410380cf0f220a543cc4199833222fc406829510d90666092869d019e0a4c1488808824b2444409811585261e9c103889c80bb01fc6d780b100ba244434e80cf80ce01a413d405d822a02c409285530d3a1154027836f05460124918832300ba13340678469050904560588114824b2444128824e822b0454920890910661a742a98eb922d223943fd852d038604944d5847f0f910496024804f24620c8c4b485e30332154c2b78219061e0a541b78fd1132104569208890816301fc0588115248222449208833036a013c00d8125034a17344c841b5809e01340248236824b49040928357009e0dbc0d141259066013c02685c9226a26444a9889105a61e0208ad24110662244147826c820b0a4c13640dd917e21a440180dd130902c603f80a11b5e0d5c033804f00d20dbc05887cb040e08ea058cdaf01620414027836f06ae019c025854908ba04540a08241024a0fea0a0c7bf03761e62092c52f009e0dbc0ee85df06ae1204103920b097608d408e831521721c2c38d8145038e2032058c1050f62255440d8207114a0a4c058407f836a17240a0807f051a453c22a800b0142086c5ed81dd248a0a9414c852f0ae213343c8879b03ce257c092887c83cf0cf43d087b10e163da20e0c79b03821ec20eec497093225ca0e0c7a10392153410686ab0e1641547b4884a824b07242a285df0b7a0694092862b0622361413b87de836b050403f828d055e04560588105a2d2142c0da40b18142002c027836f038204140ee8499022a10dc248849508aa100c05841158a92079c08487e7022a24fa0f3c549244e1dbc3b58fcd24ba234c3c287ea83bb09144a481e712bd0416027836f001602840e09005088a1154233849508061efc058c54909320e343b7876d0dee07740e1820d0162041446441dd8fce04143f141c18a922044414881b0fa2126422e92270ede1dac7fa820d240a3f343a581c1101a3da42668281103a10ac22281dc855f050403f8837009e0dbc4cb85450932002c05088ed12aa0c4415785710f5a13343a5872506ea200c0dac53303690abe29483110bbe0a3410c82251006070c7e8889483f321840fc83f484db22ec0ffc2070f9106d61128287072207fa0a0c141009e0dbc03f828d248226444d5854500160284472895306220b4c22e8401244e1dbc36e8369001623944d585e1009e0dbc4c884991066083c38d852512fd05060a08f9312fd05062a8828d1f260af4152916910c222ec2b881410ff501fe03f81b51f2624220dac07f051a09b41278911036a230c47d88f117b623d4155817d1085)) (q (ReplayFast.packedGroup 6 0x14945b28439057e0c4c43188670d4e04ec7638b430e161c240de82fb0daa1bb419f905d05d6030408c862700c619d439781810222215c17e84d6830306040ec8192832b10e4247849108060e0400d41858756071c118820b04c61aac35687330c5a3dd41e48426815b284410d8c1880e301c47c98aee80e306145788195159e16ac4e1818503462bc457385b7016a0664572800b15c601c4574925b075a10f413c91e50aee29b2038c467235601c40969005091e0eec01083a3238a02b20d1c0b51386103492541999386061457880b5245a065630b8aec830b170c2b389c282f316b47c683ca82070bbc37e40e382f230d4071810323c6285a071c0e3142d05ee05a849481c704c40bc8c3507a6038a0bcc1310c2e3e4c6194131826230cc61880b5014230a40bc8c2f142e086c9168c351726307c02c8af282f330c41658c3309b602d40bbc0670ae21254114803e829f019c2b840659f26053c0328ba6829f043c0a78d8d1471053e640814f15562d7c0058c2b1612070c15e8c830a960cbc63e414f80be28e2041c14b010501966408b5f17e209d40a78c830b72185c63f80a118e2019458483f5146e11749168c56829f22c451c414d88d6172c00c414184e60fd2001c00303d504e600181a6826b000c0a7406580060192049c0030125009e001802680eb000c03a402b800600aa000c003000102d600180b4808b000c02241258006137208ac0030e890416001867c81fb000c09a405580060152018c003006102ee00180ba81bf000c1aa40dd800604e2067c0030ae502c600181d48103000c1dc407f80060e72038c0030a3101a6001851480cf000c1d040618006144a027c00309f1013600184e28097000c254404980060efa01fc003072d00b60018754803b000c01640198532184200bc3e11d6d00561698f088007007400c8015002e0e4c00186170f85007600c8015002e0e4c00184710402007430b8962803b005c2389171051a0124025816d023a081c00a838b00e2000c3b9801d102222643918870803b005c2389171051a0124025816d023a006400a839300e2000c30b843d084a20b200cc015002e0e2c00180710b6e02c400e8049009620cc472854b020a181c3b58fcd003211c4100816d12d20474214401981621f2200bc0b10006005c419921903fe02c400c899d00d2005403383a500e224240018105244e1dbc45d81c90f9202c448480030bc2469c4b483150b0225fa00cc071016224240018105244e1dbc36e801d002a0e041cd88e5062200641b2401780c20054026839b000601c42db801d002e204c3d388c30a96045423386071fd223d200bc061002a01341cd800300e216dc00b87a11022081c233889911a60a4c1d6803f23c9005e030804d000601c42db801d009e0dbc03f8017244e0f3414a8141040e21b200bc31100061524038801d002a0e043b7876b0dba3f341b28f6905a6005c23387be80ff000c03885b70f2220241038467101a2074148843d0299018600a804d073601c400e80030702013c1b78061051a01fc409881110521524913831105a6424a03fc04f06de00541cd800300e216dc00e854b0c0e1dbc3b586dd1f9a01fc04088db00b221c2040c071003a00541c083111ed20d94169801704021efa03fc071003a1e9c46182011ed223d2030c04f06de45c4038800302821e9a026c081105a033c00a890300d2019c1d2844f00e201fc0018603009a222c02c82951316489c03082b10ed6216c2858f79042e0b6445a40cf80d2005403383a50102240c22780710702123c20180cf13160ce44b182010f85033e027804d015717142ec84c88103185c001407180fe1ec4058807f12a6206c03f8207114a0074001829310f616e41e6876b1ef24154423401d80fe000c00a845500e2116400e83930c62253491c861712a501c622a8003002a020422e807111ea0e4c31889632472185c4b4407188aa01fc0018015040201c41c986310f8648e4067408188aa01fc49f82010f6101fe027804b228a11b400186030162066405087c280fb027c0ab40718006115410080aa8033013c050836f0032254a030c04f009a410a00ec45908b623ca00cc2051211000e00c801d002a000c1cd8bdb1b5e453c15e845511620a342e481dd00fe21043e487a703821e42001c5c90b8622c442085e9002a019c03483a5089e018403890bf05324294140850b0a12121c154800304cd01c603380690d1a1194247814b0f85018603480151082019c1d285c900fe22c400e919920be1c9c3e487a70f7e1ecc3c887c30f621e6c28e831501f900fe21e843b11910076920801500ce01a400e844d07490076228846f0512020200cc0b1002a00644d5806108aa01f41cd838b1346147400e895508c206d443480ff04e209e43a68802803b005403e839b134626ac1c5891100c2121449d806700d20f4c00e8997007e10ec4b684670f9500fe16985bb002a121c24284550f160e04033804f009a00fc024804b00d21b647ae8e891e2a101420380b71c3a1f2c0dc846700e20c544b6401d809e013400e85c5056220dc26484cb099a13ec2858399042e0274401821d01b901f600a8061090a26ac49d8067003a01a416388ed087e01f43e5847111da019c027806912220e941b78997130a0b4c15f8f5080fb01840338069024a2552030c04f0096) (ReplayFast.packedGroup 6 0xeac35d841123a209d42fb875f0e0a13347b783d5187e023c31784b5189e416c613853f005d023e0e48afc80a7023c0e48afd012a023c27b84e700c608c401681d70b5e024402980728123125c2f183ab057e10e416a904f05be2d0c35d81790e3e0f7436b86f1067e046406081030f45023e04783ab01c6149403185af00e610f413a8090811f018c11885af092e178c04a808f0d75025601680630e2e1d6404a904f00e602f621e827502e5025661a80951f06315204ac23104ea3f3a047c063005a16bc208808f186a3e0c62a82750a464744048c5f70ebe1a64121408f8006125c2f183130a4a18bc0478073057e10e482782df1686001c38f82fb07ba1b5c19f80c10aba0d74066407380e6324a047c063046216bc029c43d04ea483c0b9402d8006018c2d784970bc6014c01b83ab005a23ac4738aa517c2149c0c8823104e6071c04a80db0d5e07940f481bf0166024404780f90c7e092410586810d361a5c08f87331f161aec2588fe50572188c0c38253041202f206dc273046206442d78de88167071c13982310322149c2d78b410c7e02cc6f481e8817b12e40d440b38122023a04ac3ab05f60bd426884d302f2313c629843b05963152048c27300ee0c640c2402d80a600dc1d580630626149415f8439005a064412d80b31686001c38f845508061b5c19f83db098e307411881ae805b014c01b8439057e1494189800300c616bc3fe88010122131c0168acc8123014c0318003006e16bc2d9845124822b2c2678195159211540a8405380a60a047c980630b5e024455a8acd012a05f422a81331379025621c85250bee06743b0875f023a1b5437680508123014c1408f9300c602546498279012102560c8843901660b5438f811d0dae1bc4028409180c606440298281087a02d403dc19f1de9014e0318c35154a06447c9828118aa10ec13c8a2504d204cc0c481391de900be0508c52805b17dc0ce87610ebe1ccc36a86ed209e0d1c89b8119031e01dc17c80c1200d000e0018c35005e146c03185af005a1c5c3ac9059154a3e0c62a843b0bee09d402d8be0805b000c031802f00f62f840298315184e0c3c3828c350756156c2d784970bc62e7411790a90d7630fc2de8c4f01223e0c1418c5505ba0084846811d0256108c22a802c81232a9423c82791f26315203dc05306320c5c27b8f8b186a0eac47388eb0a3616bc24b85e304621aec7c98c55087609d42fb82630ec2047c3999161031a003403d807d8b7e2e7203dc07b0b7a2e7203dc5c107fa2bf2029cc350a36125c2f1805317c2122c57e4053821e315421d8053154a016e6c68a248007016c21c80630b5e0c4c03d8381005e156c1d580fb080604ec22a800280b700bc0318073192610f40298ab50a36290c6c6879f17f100be031802f1922038c03e8c93087a014c55a809104ea2fe4132805b0316022c5d691610e2e1c7c38a86d7068a2c3c1c081ad22d2153c6464091887a014c55a85250b5e17dc3b087590e663e2c8b0818b04ca2fe45878d85175901f60178073821e3e0c01b402f805e314c039806318aa10ec0298aa500fa2f84299843b044a099404a8dd30316047461391612132467203ec06318aa10ec0298aa50a66148c2d7825904ea17dc3b0873307f2062c11282871fc242d46e9828d07020242039d24118a5014e943903a805f018c728871f0de20bac07b82e10e2e1c148c08077057e10e41d585af02321acc3af813b01f60c4c03d838105ee100c22a80c1005e149424b85e300a602f481d8fed135201cc42b866500f902f6728871f0de20bac07b82e10e2e1c148c0807708720eac2d7811901f60c4c03d82f7018200bc878863f0c762d0433089a110020a2c4d480bd0245014e0318e510e3e1bc417580f705c21c5c382918100ee0afc21c83ab027603ec18985af00f60bdc060802f0a4a125c2f1805300e6199406d90f10c7e190c374838906ba0d64091862f0c72072c31140db8bc6125c1d58313057e1494170813b00c616bc21c807b1ca21c5c38f80fb05ee1bc4382918100ee0bac07b805300e61de4359875f2076186203ec70523020c4c2f1811080e7030401786e70c820e24046835d06b218bc31c81c50c49018e24b85e316aa2d9418984390a4a12ac1d5806308aa01cc1708e5101f601ec06087170e3e100c17b83810e0a1bc48c082eb023201dc06d87110c9a194433086e70c82023403e838902230d7409181c70c5d01f62ad800280e72d54031845516ca0eac255852508720afc189886310ce125c2f181110dde1c2c17583cb0232460407a80db08060bec08e87110c9a194432a86790e06060419f86d30d66413c0de81990ab6102481683d50ce2060c30f819300e601d400181d700f906665aa8b6508720afc25583ab02221bbc1e5840300c611545bf819924e62d720cccb6502221c2c8c086ef05d612ac08c87110caa1c0c15f83ab08720f2c17d925d081106061c08b6516aa0afc25583ab0872044437783cb08063e840314111899a2d942928439057e0c4c39986d5209e0cfc82e81bd01820be4088807903b241f40c0411196ca0afc29286d520ba0c4c21c833f01820e04399904f00c612ac4318867092e0c14088853b06ba2dfc1c4885706821b8c5c08de502321bac37687050ebe45cc2fb81e121e104661d58439057e0bac08c83ca80c7)))) (q (q (ReplayFast.packedGroup 6 0x2c03e85c31a8201ec03c84cd029d01f62a8821b057a01247c982710cde1b1490881cf01a202ea03dc4650dc901e603c89c91476281452081c90b4e161a03cc07914ba288c05689d51ca247f46c240798b5201e450e89cf141614a40ba40798b520c0c29189c502ea280203bc5650d9501d62f2850080e702dc88840638bc6029202dc5ad05d9014e2f0825680a30eac28840498452019c01f8001009101166608005196d00de0028a5e806727f44ec827513d900b6509827514d1007e00f80fe8037009c24740118ab6089a006c00d19110016002800b00050016019802d1f2600440029009198d0016016801b04f2001400880370686306a01bc045003600b40c88003089e0a0403d4011808a006c01681910a4e001400684ab006e09e481d87610ebe1a2434c86af03c613dc0e1808b002201c408e8ae1045e092407a828102a900de7c98005006d01167c98005001a10ec01bcc1d00be29a2016c00515362b2c0018f7f159a001400d85ef001a10ec016805f137900b65788a9b098e00b2019c003013a0a1c227802f8e9a46840ad402da0761d9410a401b93d6001402f8b48800b0034001802d00362dfc2268a7f0a3609641d584ab092e178c2638b81087617dc3af80050c7a404a002c4ab087609642be800507b22cda00dc02d001a08c400d8acb005e331c21d8332805f1134001401b805a000c22680030a36096400684ab098e006c566843b074e004c539401b889e146c118832b092e178c0e3802f0e0a3e2c7f28263051a047400d8a69006e329c019841909162caa01bc46d020e05bc8e2848e8067497433b8c6e803710ec00d402f838e064428d82310e2e1a1434b8fcf063641640f282491352134c26a80f9016500b6001800d005a0a1c00191630e9a049c07f402d9f0612ac24b89eb14ce29a428d843b04ea17dc3b089d7067a408451a401b84620cca006c073001a00dc0018b0f050e02745fc8b650a462eb41fe843703e900360018a430016017a001c003001a2fe40168d8d1485000e016803300c616bc017843907560afc00180510796100c00d83131f06074414180450d4e011e22a8134808b0afc38580530daa392c06c8533198d006e0228063075600bc21c85af057e000c016803300a20f3c07b81ed1f061494189800d099a125c2f1804700b631bc00d8bcf0aae416c11785c50986329c16790a90f1e16fc38b86d10e121af4827905d23020ab40c6807724c1016e0168033005e018c1d5843900a6460408e8fd50b2e163c2d782bf0006014480e83ca808f018c2d7802f08720eac15f8003005a00cc02883cb08063e0c2668cc500a6460408e81ef1fa901161d5802f0872018c2d782bf000600b40198051079e0a0c0e88f830a4a0c4c24b85e3099e0114023805b0e66392c8278533047a331c1da875f10a1016e2d784970ec21af40b9822f179d011600184cf005a00cc1418f83005e10e41d58063203216f40298ba3179a460408e804480a30a0c0e88f8308720afc29283130756075c26685af092e178c37786eb0e661b547258705209e417419f84fb0a6646040c78077018204740468fd5211a18fc11685970d921aec7d484c500a2133c2de8bcc80a314941898439057e0cfc17c8cc5180a135a019c02d1f0600bc15f8525001a307414380330dde1ccc36a904f20ba062c0458c050e7e306a019c02f00c60eac21c802d1f06003460e80532302047414382bf0b5e0f3c02886d30daa1acc3b08033209d014621c805080a70afc2d7870b0e1218b439986ed0ec606dc8274033847e05ca017c00d17c2016c016400d805a000c03185af0822014c252800d0eb200bc61a8f8318aa474413a85f6805f00343ac86eb0da2000c02984a700c6063c2528033046200b40eb85af062602f403983ab08724174175811907960cfc060823f05f6006c3138de521e2023403c91a480373e0c4d4400d8006014c2538063031a1294019802d03ae1c140068313003624e40178073087a09d405e815f1eca1d8408f8121075e01f2017c01b1272018c001802d00a600347c584a7031a1294019823103ae16bc24b85e3005e01d435d83af0762106c2098073062608c413a80bd04c61d840e6807d8daa188c19f83470c7e0304046407592720c4c382857b00e610f405e84270ec2047c09086d5067e0d1c17c80c100fa43c2017c01b1272018c001802d00a600341898705094e063425280330462075c2d784970bc60eb403986bb087a02f41f184270ec2126c08f81210daa188c19f83470c7e0304878401b80c6000c0168053001a0c4c38284a7031a1294019823103ae16bc24b85e3075610e435391810d76047c090802f00ea0f8c1ee849b00360f2c37786ed0daa1d7c82e80bd018243c44d491cc80eb00bc0318003005a014c00687052302048408f82310b5e125c2f183ab0d761a9c21c8313094e0634252803303ae01d400d83cb05f21bbc37686d50ebe417405e80c121e226a403ec63f0d6a188c24d8359096e0b6a03ac0630006014c25284a7005a003438286a70b5e00bc22a84390626100c03e833f0daa1d8405e8ca7014201d40ca407d8806051a017cf83005900367c182310b5e125c2f18c3507561aec47584a7031a1294019841118aa474413a85f70ebe1bb41e783cb01f203dc17d802f062e0c64006870300fa1022017c2310bc6) (q (ReplayFast.packedGroup 6 0xaa413887ae803336bc00a89fb002a00647fe81ab020e02d401d8219020e177c3da8a0f13a629545308a310392084c18a85f31fa100662e18735001d00562ad800f214e078c2ad9047004e115416280091ffa06ac24a8381229a006410c80d304560a1c03f81b103ea022c0f68089006607440d181c502a606140d683ed002900ce0f280331392281451e89e1007227ca019c5fd075600cc3a981db00b100662ad9047004e429c00c80710152066c01280c323de07ec0ab4071a2b20a1c89e406d939627444e680cf138d00ee23286110c261654926401981c206ac1628ffd001e00640fb89b70346294c5178a4904ee148422b8331147900660d582c51ffa003c036801903a226cc5038277043a084c4fa401983560b147fe800f208e1154013803b0032071201dc2c5001206ac07f904708aa3ff4036849503de06c403f807900760b5c2f880bf036501b60f18071139626b44e889cd138e115c0e385210cbd00660dc81d10346050c0df85e3062a1e32007c5c3001e1554855400f829a00642e1880b001e0024036812f05060a64081817b044640c42b4811480db053400481450031003e0a680190b86202c14e920d1496274c5308a551462003c201806d028b0a64140810302f642f4115406d8b86202c14e8a31241a29540a68a4b08ae274c00c812f14423da42cd89fa801f0c5416985bb09320eb422b800f07d210f437c8a21028a04bc4dc4019853a041c2e1880b053a071490681b9062a06fc2a6814d053200640e880091ffa115409c8153092a068c1c0806c802b068c08080150389028614c902a80632e0c0ff8be102be185c02c8bdd00920e4c018857080b308040fb81ff17c22f440af861717ba0284084805900e108060ff8be102be080430b8bdc8403153c0af85df09b6028411080e30df62f6459c853502122a341d48497215209e48fc41ff940211cc0d9914f17b906ce0af81b30106280200ec0d1061600720fcc0a10119037623380dc81ef3e4c07b40a59f260292053cf93014d07ce7c9871c815b3e4c05640459f260112019cf93006507c67c981f281473e4c05141df9f26077a0f7cf930cdd01de7c9807683db3e4c37241eb9f26131a0f4cf930495079e7c9921883cb3e4c8cb41e39f261c9a0f0cf93202d07767c9900283b33e4c5c641d79f262ef20eacf931765074e7c98ad483a33e4c52641cf9f262c420e6cf9317d5072e7c98c60838b3e4c51941c19f262d6a0dfcf9313a906f67c98bfe83773e4c5a341b99f26295a0dbcf93181106d67c98c96835f3e4c5be41ad9f2629020d4cf931619069e7c98a1083473e4c531419f9f262c0a0cecf93194506667c98bca832b3e4c65e41939f2631aa0c7cf93164d06367c98cc683173e4c60c41899f2631920c3cf93196506167c989e883073e4c5b441819f262dba0bfcf93184905f67c98c5082f33e4c57d41779f26288a0bacf93188905ce7c98b9a82df3e4c5a9415f9f262f7a0aacf93189905467c98ab8828f3e4c55441439f2626ea09dcf93195504de7c98a5c82533e4c59041279f263122091cf9316ed04867c98c0e823f3e4c5d5411b9f26321a08ccf93191d045e7c98bf682233e4c62e410f821e04447a283c51d4104461e383c31d49043e1018f4a805b3e4c01689ea820f3e4c53241038532065a080cf93230d03fe057849481af035c52c40fb9f2629a203ac3a90b5a01d2066c25913f6279c13a87ae80f303347c989fd13da276403c89fb0a3a0f4c004813508aa170c405827513ee27c419889f2819b01e44fd83d3019903e611891de81cf152407340f794ae046c534400f8b76003a073c1c7062a17847f284f31ff21dac2ba40e59eb21c6425640278906009a06fc0db019b119406640dba0ea039c2228e8f21410366094919e819f0c541698457095e42e2060c0cf01822f0c09c8056819f03045e18135000e015a066c009026903060608bc7116227e2060c6171f262f12046c40d0119013602685da817b100c03340bb996a001465f40b7887610f407140b1826e02c2042c75b010902ce21e843f00c902b605a844f144629345348a5714821dfc53240a7814629a2052d003014e028a04ac0270929000e0018c4a80cf019c000405782ee019c018c5d90001001e92080b50906453c201800b000e11140188cb7192631547638cc0806302840058403081e10dc2418489016a001c2228031014a453c20190730b6e015c03280e31eca1c2431686f70ee20fac1f48101059e0dbc6458143001e0a3462e836d01be074a02bd073080601242b884cd09b6015c04a80e5184a319c7638c6480af133426d8057012a0e542a1874f073e4a02052cc97021231e47638c9c8063001c05a84030016288c5208a571d8e2972003c0a5016a10dc201800b014211148018031015a325c64e810918f22ae41d5800703222da2056c437080611648398065188a32ac55e800703222dba052c0b50906453c2448437081e100c00580a11926315465383a9198203ec26680ce812b32bc65c8ec71899000600084948123045c07f406d85a601b41be408f881a04d2046c46d003501f6244802680f7132c8ab84c480f301f400585c31a8211546d7828d04360af47c9807b00f227f44e089ef13da27cc2ef8349039214a40bf82ab0eb227dc8fd847713e101e6024855b1f260af410d8daf051a) (ReplayFast.packedGroup 6 0x493a015c00f0016185c01b400f8056003a037c55b00dd010e2ad80428037156c00d405780ae003a046c55b0129001e003800e80bf156c02f407d8ab601f2043c55b049902162ad864480bb0e4c00740558ae2003a024cb23000a2c72021c0d7037100e622d86cc801f00e402e800f18b500e601c804908e20a5c095828104d6021c099403980aa021402e8043082200e4046809318da028462f8b590b6e09d41fa8b00812701240428043001e00e42388bfb192231dc5b181310b5605a2046c00f17e90216024805d001e2bac62d407181fa000202ec05d0092010c042845b062a003c01c8ab100be2fd45858293011a31dc81985b7244e47943b580b71f9a01c2042c00f11623242038c2870086003c8b190bb18ed017602e800f16150176021800f00aa31dc51f8457116232442db800f1162324402f8b6302822fd202ac00f03f228fa021c04900aa00e4049804280ab003c0324049801e28fa013c3a92151003e01c800f086e10ec21f802714aa28840278a0f213a00e424e80491712155406640498072279c13a8a4b14ce01242db83f513a5009e02f8039087610dc0219251116232d460380390b522eec1bc85b9011a32545b683a904ea03e43b592270cee318a007c00f00be22c401c80b50086009c05d404381ba119c063812d00420094802801b227647140b64027811a00e40138b6d1776301c64a8275252d009e01c85a90756009c2db845900862ccc5c5823104ea0f7a021c4590b6e0eac01c85a9206a010c1ef827100aa2b4c14a80b9084a181c08e805122c62d42013c03917622ff45b382330b720a4402e400f804e0a040348a550756003c5338259007216a44fd89e70b7208bc03880850086014482591f480e3009c4fd800f14ce16e4140806914aa0eac038803b20964792013c0390b52283c4f38275046227ec04b8a4b01b6009c52a8a670e420eac2dc8750812f00e494b8fc9012e299a051c5b707e502863c3916f18d90156389827504ee29f201cc107011a066401c810700aa0a740c640558072041c0ce8055030e11641d685e10b7e063c2a582950c0e1db413481af045a029a02ac03900aa041a01cc03902fa02840c5818d020e067408c80a90146064c06381870172063a054c45908ba061c0638192807302840c6810700720672053c165032900e62df818b234e061c22c80a7032a1db40c580390231029e1e6818e81470a44913876d00720652050c8b1020d025e14680148113079c3034079816a029a03ac5b703a901c620684690035019e0a88a9104ea29da029c1bd02a209cc0c14049a536299a015c02b00ad002e0c28067001601c4024829f04fe03ec0df854b081a014c22a80b1014d014e0a9822f00ce10340e881ad075201c407d85b700920a342f086070eda059409b400b80160124038829e8017050c033840d03a206b403880fb0b6e0124146840302a606fc2a5828100d206e40518fc10c0e05dc3b7876d00163eb437b8107236a1cb47d981a303420b3c055404980ce06142ec80530092053a029c1bf00ea054c03880fb00ce06b42d8807903a20ea402981a30b8a103c05085ed032e012c1408069015a175c04d864502b901e6206806680eb06fc0c280670bb2069c0a9807101f6103401f81d1035a0ea42d88053034601d4138873103dd01d611982910b72477c1fa869f03e61e7412a40678142054c0c2822f00e203ec03c81a30b6a019c08380750eda1a84080825480f301c407d8153035a01e40d38291011202a203cc15300e203ec0d6807903a20ea404b80a880f302f40a1807900e203ec82d803b0a92028405f80db01ed02fe0c285c500f2176c09b819102a608bc03880fb0b7206b42d280a90c0e1dbc3b687330d323dd41e08246817b171403c85db035a163c815828d01520eac8f681b88153171403c85db026e125c0c28153045e01c407d85b90b4a178416186bf0eda068403a85dd020d01e60c2807101f6178426d8107026e125c0a985b9045e028403a876d02ca06b41da83a900f102860a9807101f6025e14a81be81130ea41d5807983a2036c0dc40758a7a011c303407180f2074404481a30aaa42fc0a981a7026e01c43548039035901c6038807500f2061404481a30aaa07c409b85af092e42fc0d385e502a608bc0e885bf1ffa0a342e181bf0bd21c8c08e8097234606840d683a90d7d025e2ea8125012e026c20e408980e2041c03a81850ac206fc0a9822f002a0a347fb407580e2009c038810703a201d40a18185011200ec09b80e5034615547fe90bf051a059c0d34089830a01d40a1855922b242fc14681a702ce04da03ac0750b1a163c05081ad026e069c03c81d10112210401d4089837e07242f28071020e146c24b854102a600e435486b70e460c54188811d037240a40bb407980e2009a03ac071020e170c03a814b0bb501d62668071020e170c0df85410bd2005402c880b0296009c14681a703a2054c0f081c9018a16fc35181350346068430584cb056601ea038cbdb0372453c00581ad026e11540bb80bd1d8d00ee0e2803b146a185c51880b500ad00ee4f8803b123228a42df81c5217e3e745c48a0308aa28ac4ef80f304ea0f7c513403b802a15443058a31029600ea02cc299002900ee8a7801a8073125c03a4027881a11ac00d4019854a00560708ffd002a36bc00c800f13f6))) (q (q (ReplayFast.packedGroup 5 0xc006400580060012030c00300d50176001834280b7000c39e4059800601da02bc00305c9015600181ea80a7000c0f4404f80062eb2026c0031801011e0018b12808b000c5b5404380062e3a020c003181500fe0018b70807b000c58e403b80062d2201ac003157d00ce0018c108063000c5914029800632b2010c00316f100760018b648037000c5fc401980062c3a004c05300ce09e413b8b3c800f002400380570013175c2e88019091200242ec8445016a120c01f8015003604fc00e8079014a07740a4816d06f603aa00dc2a50196006a00ec0d5014a04fa00cc019003a006414081f5013200fa00ec5d70ba200fc207807f092202640fa84ff069a0a9c04880d502ae0584078802880330064221801d03ea121c150801b81d2002a00cc0310bae174400085d9007a124401f8019059a008200cc5d90cc60cec19a864f01921b0400d803301d6026c0778073003100ce71485611b9d006e19a86c1008200d433182bb0792192c11c809b01de38a400d8dce80630a9c019402186c615842af8f228037044c8e94015801600540168044800722c4005400180160004458802d188e000c000c0010c2e003a000c1730076003c29e801b23ea1db4350800102f1006e22a8021011e05d422c8108800305cc0b7800f0a7a00ec2dc85e1006200940ba85d91142000400d838101fa11540bf91f5024e0c543b78581041e1b7a018c043006207240b780e30b620794093849700c600940ba404382de00ec2dc86030bc20a040348175114206840d281550b46038c02f80f701120eac1ff8126807700ac1488030806f30045da828f162500ae005802b0bda09a4095858f0b2e1b1c0fc80ea805704e414680570502065c019808d00e200ac03f806e8067103c08281f4805b119c010402b854a40ac2c7859700990096010846700150086010844501d90086012802b01020084802913b2466002a012c02d088a0374012810c805b0204012810a8057118c7d8805d003601847d84023821202cc21c81b4803f036c63d40198c96015200ac083001700ac00a8019001e002c03e82a103ea01fc068809f003e12ca00cc001001e052c015400b801e00ac00c805901be0a1c01680c303fa003c0158841007614fc016811d070201f40b8801501be170c02c8023029604d4305828701863ea403d806d00fe011c05780190016022c0f68e7b0066077a016c00f00560a1c03f814b108201f40b8804701be00ec1c080590016056c0ac808b010e03d418682ff03da44c401980651436291402d8a508057002c2ef800f0c2e27fc015804301b6293c2df8a43075211144f5804f142600b452f82c30d52) (ReplayFast.packedGroup 4 0x62004c00b03f2002401686170302008c02c86170012075c1488065036a0624913876d014604ea011c617004600ae02f800a8047002401281b68013002c0338063082207e402f861703ba00242db8023005607340dd806b09d208bc0ec402b804600242db861700ce0eac01591e923ca1c2414981d3014604a2015c023001216dc208806303f2185c0ee8067038208c402883cd033d008e00485b70c2e019c02f83ab00c6178421c8001005e008c2788315083207340e081470b6208c4139877d0b09008e0338439000200bc00485b70822018c0fc861703ba017c01181cd0382051c0a0819e8047019c30b80230b6216b4091402380ce00242db8617075600ac01c84310ed63de43b780670872000401780090b6e185c02f83ab0a7a1784011825d03c2097c2c080370245008e3b581bb00d6499c0ec40098c2e019c02f81f900c610440e581bd030601a4011802f0012054429080e70526073a034c06703f2185c03181cb075600ac03491e480d7125c09040678c2e019c0d440698b7201d2033c06700be045a033c063022200ac08f85b908621dbc18a853d0bc207242c0811a80c707e402cc471000e04d2015c02b00b100de3b6876f0a7a17841398261027a0592017c09d050e10dc0174003800600da00fc003003d01260018048801b)) (q (ReplayFast.packedGroup 3 0x40048035007a070c10e800b00be015401f805b0d561a24357802880070084060803307fa00c2000c00b0002001c28e800903f2017c022804d008e000c0094001805e000421f80070012007c0594007800e00bc000843d087e0094032400787a60a1c28e8009016a00ac00c80070752123c0468455070201fc000800b005a0044146816302b6022c3a9803f0082004c01e4011850e0f4c003808d01fa0024015848f0016036489d802d00fe00041c0845507520aa485e804b00220bfc0248017003623e48d0816a80370a1c004821f0c12022c0298753051e010200bcf4b021e3d1c47c80168033007400d804f07fa) (ReplayFast.packedGroup 2 0x3c0008009002900060048007001a001c28e80090876001400082590005000600580b5000e10ec2d480010a3a177c004827105020a9c15085f7008600ec02e8f211baa1d64030802703f20132005c0b5000e10ec000851d001200ac02a8057007601741088f1f01ea02140ae4007804a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26126 : (runProg 6 (evenMask 217) (s26126,get4 s26126 0) p26126).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit112466.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 19] (by decide))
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
  have Z163 := (m.upC 3 1 [2, 35] (by decide))
  have Z164 := (m.upC 3 1 [1, 7] (by decide))
  have Z167 := (m.upC 3 1 [1, 35] (by decide))
  have Z170 := (m.upC 3 1 [7, 35] (by decide))
  have Z174 := (m.lowC 3 1 [2, 1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.sepC 4 (by decide))
  have Z176 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z180 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z181 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z186 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z187 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z202 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z212 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z213 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z214 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z225 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z228 := (m.sepC 5 (by decide))
  have Z249 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z250 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z251 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z256 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z262 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z268 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z269 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z270 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z277 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z281 := (m.sepC 6 (by decide))
  have Z302 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z303 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z316 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z372 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z373 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z379 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z384 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z619 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z627 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z633 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z634 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z640 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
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
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2005 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z2008 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2195 := (m.upC 42 0 [43, 46, 58] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2442 := (m.upC 46 1 [44, 38, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2583 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2618 := (m.upC 50 0 [51, 54, 58] (by decide))
  have Z2621 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2622 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2719 := (m.pinC 52 0 (by decide))
  have Z2720 := (m.pinC 52 1 (by decide))
  have Z2722 := (m.upC 52 0 [53, 48] (by decide))
  have Z2724 := (m.upC 52 0 [53, 36] (by decide))
  have Z2725 := (m.upC 52 0 [53, 20] (by decide))
  have Z2726 := (m.upC 52 0 [54, 48] (by decide))
  have Z2727 := (m.upC 52 0 [54, 60] (by decide))
  have Z2728 := (m.upC 52 0 [54, 36] (by decide))
  have Z2729 := (m.upC 52 0 [54, 20] (by decide))
  have Z2731 := (m.upC 52 0 [48, 36] (by decide))
  have Z2732 := (m.upC 52 0 [48, 20] (by decide))
  have Z2734 := (m.upC 52 0 [60, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3024 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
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
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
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
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3906 := (m.poolC true [22] [1, 2] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [1, 2] 0 1 (by decide))
  have Z3919 := (m.poolC true [28] [1, 2] 1 0 (by decide))
  have Z3934 := (m.poolC true [41] [1, 2] 0 1 (by decide))
  have Z3950 := (m.poolC true [49] [1, 2] 0 1 (by decide))
  have Z3954 := (m.poolC true [50] [1, 2] 0 1 (by decide))
  have Z3958 := (m.poolC true [55] [1, 2] 0 1 (by decide))
  have Z3970 := (m.poolC true [62] [1, 2] 0 1 (by decide))
  have Z4050 := (m.poolC true [14, 21] [1] 1 0 (by decide))
  have Z4054 := (m.poolC true [14, 22] [1] 1 0 (by decide))
  have Z4056 := (m.poolC true [14, 22] [2] 0 1 (by decide))
  have Z4058 := (m.poolC true [14, 25] [1] 1 0 (by decide))
  have Z4060 := (m.poolC true [14, 25] [2] 0 1 (by decide))
  have Z4062 := (m.poolC true [14, 26] [1] 1 0 (by decide))
  have Z4064 := (m.poolC true [14, 26] [2] 0 1 (by decide))
  have Z4068 := (m.poolC true [14, 28] [2] 0 1 (by decide))
  have Z4073 := (m.poolC true [14, 37] [1] 0 0 (by decide))
  have Z4074 := (m.poolC true [14, 37] [1] 1 0 (by decide))
  have Z4076 := (m.poolC true [14, 37] [2] 0 1 (by decide))
  have Z4077 := (m.poolC true [14, 38] [1] 0 0 (by decide))
  have Z4078 := (m.poolC true [14, 38] [1] 1 0 (by decide))
  have Z4080 := (m.poolC true [14, 38] [2] 0 1 (by decide))
  have Z4082 := (m.poolC true [14, 41] [1] 1 0 (by decide))
  have Z4084 := (m.poolC true [14, 41] [2] 0 1 (by decide))
  have Z4085 := (m.poolC true [14, 42] [1] 0 0 (by decide))
  have Z4086 := (m.poolC true [14, 42] [1] 1 0 (by decide))
  have Z4088 := (m.poolC true [14, 42] [2] 0 1 (by decide))
  have Z4092 := (m.poolC true [14, 44] [2] 0 1 (by decide))
  have Z4097 := (m.poolC true [14, 49] [1] 0 0 (by decide))
  have Z4098 := (m.poolC true [14, 49] [1] 1 0 (by decide))
  have Z4100 := (m.poolC true [14, 49] [2] 0 1 (by decide))
  have Z4101 := (m.poolC true [14, 50] [1] 0 0 (by decide))
  have Z4102 := (m.poolC true [14, 50] [1] 1 0 (by decide))
  have Z4104 := (m.poolC true [14, 50] [2] 0 1 (by decide))
  have Z4106 := (m.poolC true [14, 55] [1] 1 0 (by decide))
  have Z4108 := (m.poolC true [14, 55] [2] 0 1 (by decide))
  have Z4113 := (m.poolC true [14, 61] [1] 0 0 (by decide))
  have Z4114 := (m.poolC true [14, 61] [1] 1 0 (by decide))
  have Z4116 := (m.poolC true [14, 61] [2] 0 1 (by decide))
  have Z4118 := (m.poolC true [14, 62] [1] 1 0 (by decide))
  have Z4120 := (m.poolC true [14, 62] [2] 0 1 (by decide))
  have Z4122 := (m.poolC true [21, 22] [1] 1 0 (by decide))
  have Z4124 := (m.poolC true [21, 22] [2] 0 1 (by decide))
  have Z4126 := (m.poolC true [21, 25] [1] 1 0 (by decide))
  have Z4128 := (m.poolC true [21, 25] [2] 0 1 (by decide))
  have Z4130 := (m.poolC true [21, 26] [1] 1 0 (by decide))
  have Z4134 := (m.poolC true [21, 28] [1] 1 0 (by decide))
  have Z4136 := (m.poolC true [21, 28] [2] 0 1 (by decide))
  have Z4142 := (m.poolC true [21, 37] [1] 1 0 (by decide))
  have Z4144 := (m.poolC true [21, 37] [2] 0 1 (by decide))
  have Z4150 := (m.poolC true [21, 41] [1] 1 0 (by decide))
  have Z4152 := (m.poolC true [21, 41] [2] 0 1 (by decide))
  have Z4154 := (m.poolC true [21, 42] [1] 1 0 (by decide))
  have Z4156 := (m.poolC true [21, 42] [2] 0 1 (by decide))
  have Z4158 := (m.poolC true [21, 44] [1] 1 0 (by decide))
  have Z4160 := (m.poolC true [21, 44] [2] 0 1 (by decide))
  have Z4166 := (m.poolC true [21, 49] [1] 1 0 (by decide))
  have Z4168 := (m.poolC true [21, 49] [2] 0 1 (by decide))
  have Z4169 := (m.poolC true [21, 50] [1] 0 0 (by decide))
  have Z4170 := (m.poolC true [21, 50] [1] 1 0 (by decide))
  have Z4172 := (m.poolC true [21, 50] [2] 0 1 (by decide))
  have Z4174 := (m.poolC true [21, 55] [1] 1 0 (by decide))
  have Z4182 := (m.poolC true [21, 61] [1] 1 0 (by decide))
  have Z4184 := (m.poolC true [21, 61] [2] 0 1 (by decide))
  have Z4185 := (m.poolC true [21, 62] [1] 0 0 (by decide))
  have Z4186 := (m.poolC true [21, 62] [1] 1 0 (by decide))
  have Z4187 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4188 := (m.poolC true [21, 62] [2] 0 1 (by decide))
  have Z4190 := (m.poolC true [22, 25] [1] 1 0 (by decide))
  have Z4194 := (m.poolC true [22, 26] [1] 1 0 (by decide))
  have Z4196 := (m.poolC true [22, 26] [2] 0 1 (by decide))
  have Z4198 := (m.poolC true [22, 28] [1] 1 0 (by decide))
  have Z4200 := (m.poolC true [22, 28] [2] 0 1 (by decide))
  have Z4206 := (m.poolC true [22, 37] [1] 1 0 (by decide))
  have Z4208 := (m.poolC true [22, 37] [2] 0 1 (by decide))
  have Z4212 := (m.poolC true [22, 38] [2] 0 1 (by decide))
  have Z4213 := (m.poolC true [22, 41] [1] 0 0 (by decide))
  have Z4214 := (m.poolC true [22, 41] [1] 1 0 (by decide))
  have Z4216 := (m.poolC true [22, 41] [2] 0 1 (by decide))
  have Z4220 := (m.poolC true [22, 42] [2] 0 1 (by decide))
  have Z4224 := (m.poolC true [22, 44] [2] 0 1 (by decide))
  have Z4230 := (m.poolC true [22, 49] [1] 1 0 (by decide))
  have Z4232 := (m.poolC true [22, 49] [2] 0 1 (by decide))
  have Z4233 := (m.poolC true [22, 50] [1] 0 0 (by decide))
  have Z4234 := (m.poolC true [22, 50] [1] 1 0 (by decide))
  have Z4235 := (m.poolC true [22, 50] [2] 0 0 (by decide))
  have Z4236 := (m.poolC true [22, 50] [2] 0 1 (by decide))
  have Z4238 := (m.poolC true [22, 55] [1] 1 0 (by decide))
  have Z4240 := (m.poolC true [22, 55] [2] 0 1 (by decide))
  have Z4245 := (m.poolC true [22, 61] [1] 0 0 (by decide))
  have Z4246 := (m.poolC true [22, 61] [1] 1 0 (by decide))
  have Z4248 := (m.poolC true [22, 61] [2] 0 1 (by decide))
  have Z4250 := (m.poolC true [22, 62] [1] 1 0 (by decide))
  have Z4252 := (m.poolC true [22, 62] [2] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [1] 1 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [1] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [2] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 37] [1] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 38] [1] 1 0 (by decide))
  have Z4272 := (m.poolC true [25, 38] [2] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [1] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [2] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [1] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [2] 0 1 (by decide))
  have Z4289 := (m.poolC true [25, 49] [1] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [1] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [2] 0 1 (by decide))
  have Z4293 := (m.poolC true [25, 50] [1] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [1] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [2] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 55] [1] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 55] [2] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 61] [1] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 61] [1] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 61] [2] 0 1 (by decide))
  have Z4309 := (m.poolC true [25, 62] [1] 0 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [1] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [2] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [1] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [2] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 37] [1] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 37] [2] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 38] [2] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [1] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [1] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [1] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [2] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [2] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [1] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [1] 1 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [2] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [1] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [2] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 55] [1] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 55] [2] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 61] [1] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 61] [1] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 61] [2] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [1] 1 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [2] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 37] [1] 1 0 (by decide))
  have Z4376 := (m.poolC true [28, 37] [2] 0 1 (by decide))
  have Z4378 := (m.poolC true [28, 38] [1] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 38] [2] 0 1 (by decide))
  have Z4382 := (m.poolC true [28, 41] [1] 1 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [2] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [1] 1 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [2] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [2] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [1] 0 0 (by decide))
  have Z4398 := (m.poolC true [28, 49] [1] 1 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [2] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [1] 1 0 (by decide))
  have Z4404 := (m.poolC true [28, 50] [2] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 55] [1] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 55] [2] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 61] [1] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 61] [1] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 61] [2] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [1] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [2] 0 1 (by decide))
  have Z4470 := (m.poolC true [37, 38] [1] 1 0 (by decide))
  have Z4472 := (m.poolC true [37, 38] [2] 0 1 (by decide))
  have Z4473 := (m.poolC true [37, 41] [1] 0 0 (by decide))
  have Z4474 := (m.poolC true [37, 41] [1] 1 0 (by decide))
  have Z4476 := (m.poolC true [37, 41] [2] 0 1 (by decide))
  have Z4478 := (m.poolC true [37, 42] [1] 1 0 (by decide))
  have Z4480 := (m.poolC true [37, 42] [2] 0 1 (by decide))
  have Z4481 := (m.poolC true [37, 44] [1] 0 0 (by decide))
  have Z4482 := (m.poolC true [37, 44] [1] 1 0 (by decide))
  have Z4484 := (m.poolC true [37, 44] [2] 0 1 (by decide))
  have Z4490 := (m.poolC true [37, 49] [1] 1 0 (by decide))
  have Z4493 := (m.poolC true [37, 50] [1] 0 0 (by decide))
  have Z4494 := (m.poolC true [37, 50] [1] 1 0 (by decide))
  have Z4496 := (m.poolC true [37, 50] [2] 0 1 (by decide))
  have Z4498 := (m.poolC true [37, 55] [1] 1 0 (by decide))
  have Z4500 := (m.poolC true [37, 55] [2] 0 1 (by decide))
  have Z4505 := (m.poolC true [37, 61] [1] 0 0 (by decide))
  have Z4506 := (m.poolC true [37, 61] [1] 1 0 (by decide))
  have Z4508 := (m.poolC true [37, 61] [2] 0 1 (by decide))
  have Z4509 := (m.poolC true [37, 62] [1] 0 0 (by decide))
  have Z4510 := (m.poolC true [37, 62] [1] 1 0 (by decide))
  have Z4511 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4512 := (m.poolC true [37, 62] [2] 0 1 (by decide))
  have Z4513 := (m.poolC true [38, 41] [1] 0 0 (by decide))
  have Z4516 := (m.poolC true [38, 41] [2] 0 1 (by decide))
  have Z4520 := (m.poolC true [38, 42] [2] 0 1 (by decide))
  have Z4524 := (m.poolC true [38, 44] [2] 0 1 (by decide))
  have Z4529 := (m.poolC true [38, 49] [1] 0 0 (by decide))
  have Z4530 := (m.poolC true [38, 49] [1] 1 0 (by decide))
  have Z4532 := (m.poolC true [38, 49] [2] 0 1 (by decide))
  have Z4533 := (m.poolC true [38, 50] [1] 0 0 (by decide))
  have Z4536 := (m.poolC true [38, 50] [2] 0 1 (by decide))
  have Z4538 := (m.poolC true [38, 55] [1] 1 0 (by decide))
  have Z4540 := (m.poolC true [38, 55] [2] 0 1 (by decide))
  have Z4545 := (m.poolC true [38, 61] [1] 0 0 (by decide))
  have Z4546 := (m.poolC true [38, 61] [1] 1 0 (by decide))
  have Z4548 := (m.poolC true [38, 61] [2] 0 1 (by decide))
  have Z4549 := (m.poolC true [38, 62] [1] 0 0 (by decide))
  have Z4550 := (m.poolC true [38, 62] [1] 1 0 (by decide))
  have Z4551 := (m.poolC true [38, 62] [2] 0 0 (by decide))
  have Z4552 := (m.poolC true [38, 62] [2] 0 1 (by decide))
  have Z4553 := (m.poolC true [41, 42] [1] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [2] 0 1 (by decide))
  have Z4557 := (m.poolC true [41, 44] [1] 0 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [1] 1 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [2] 0 1 (by decide))
  have Z4565 := (m.poolC true [41, 49] [1] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [1] 1 0 (by decide))
  have Z4568 := (m.poolC true [41, 49] [2] 0 1 (by decide))
  have Z4569 := (m.poolC true [41, 50] [1] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [1] 1 0 (by decide))
  have Z4572 := (m.poolC true [41, 50] [2] 0 1 (by decide))
  have Z4573 := (m.poolC true [41, 55] [1] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 55] [1] 1 0 (by decide))
  have Z4576 := (m.poolC true [41, 55] [2] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 61] [1] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 61] [1] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 61] [2] 0 1 (by decide))
  have Z4585 := (m.poolC true [41, 62] [1] 0 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [1] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [2] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [2] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [1] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [2] 0 1 (by decide))
  have Z4597 := (m.poolC true [42, 49] [1] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [1] 1 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [2] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [1] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [2] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 55] [1] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 55] [2] 0 1 (by decide))
  have Z4613 := (m.poolC true [42, 61] [1] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 61] [1] 1 0 (by decide))
  have Z4616 := (m.poolC true [42, 61] [2] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [2] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [1] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [1] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [2] 0 1 (by decide))
  have Z4629 := (m.poolC true [44, 50] [1] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [2] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 55] [1] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 55] [2] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 61] [1] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 61] [1] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 61] [2] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [1] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [2] 0 1 (by decide))
  have Z4673 := (m.poolC true [49, 50] [1] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [1] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [2] 0 1 (by decide))
  have Z4677 := (m.poolC true [49, 55] [1] 0 0 (by decide))
  have Z4678 := (m.poolC true [49, 55] [1] 1 0 (by decide))
  have Z4680 := (m.poolC true [49, 55] [2] 0 1 (by decide))
  have Z4685 := (m.poolC true [49, 61] [1] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 61] [1] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 61] [2] 0 1 (by decide))
  have Z4689 := (m.poolC true [49, 62] [1] 0 0 (by decide))
  have Z4690 := (m.poolC true [49, 62] [1] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [2] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [1] 0 0 (by decide))
  have Z4694 := (m.poolC true [50, 55] [1] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [2] 0 1 (by decide))
  have Z4701 := (m.poolC true [50, 61] [1] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 61] [1] 1 0 (by decide))
  have Z4704 := (m.poolC true [50, 61] [2] 0 1 (by decide))
  have Z4705 := (m.poolC true [50, 62] [1] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [1] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [2] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [1] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [1] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [2] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [1] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [2] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [1] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [1] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [2] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [2] 0 1 (by decide))
  have Z4904 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [14, 21, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [14, 22, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [14, 22, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [14, 26, 49] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [14, 37, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [14, 37, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [14, 37, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [14, 38, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [14, 38, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [14, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [14, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [14, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [14, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [14, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [14, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [14, 49, 50] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [14, 50, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [21, 38, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [22, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [22, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [22, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [22, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 38, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 38, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [37, 49, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [37, 50, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [38, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [38, 49, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [38, 49, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5927 := (m.poolC false [34] [48, 60] 1 0 (by decide))
  have Z5954 := (m.poolC false [5, 6] [48] 1 0 (by decide))
  have Z5958 := (m.poolC false [5, 9] [48] 1 0 (by decide))
  have Z5962 := (m.poolC false [5, 10] [48] 1 0 (by decide))
  have Z5966 := (m.poolC false [5, 12] [48] 1 0 (by decide))
  have Z5970 := (m.poolC false [5, 15] [48] 1 0 (by decide))
  have Z5974 := (m.poolC false [5, 17] [48] 1 0 (by decide))
  have Z5978 := (m.poolC false [5, 18] [48] 1 0 (by decide))
  have Z5982 := (m.poolC false [5, 23] [48] 1 0 (by decide))
  have Z5990 := (m.poolC false [5, 29] [48] 1 0 (by decide))
  have Z5994 := (m.poolC false [5, 30] [48] 1 0 (by decide))
  have Z5998 := (m.poolC false [5, 33] [48] 1 0 (by decide))
  have Z6000 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [5, 34] [48] 1 0 (by decide))
  have Z6006 := (m.poolC false [5, 39] [48] 1 0 (by decide))
  have Z6010 := (m.poolC false [5, 43] [48] 1 0 (by decide))
  have Z6018 := (m.poolC false [5, 46] [48] 1 0 (by decide))
  have Z6022 := (m.poolC false [5, 51] [48] 1 0 (by decide))
  have Z6030 := (m.poolC false [6, 9] [48] 1 0 (by decide))
  have Z6036 := (m.poolC false [6, 10] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [6, 15] [48] 1 0 (by decide))
  have Z6046 := (m.poolC false [6, 17] [48] 1 0 (by decide))
  have Z6050 := (m.poolC false [6, 18] [48] 1 0 (by decide))
  have Z6054 := (m.poolC false [6, 23] [48] 1 0 (by decide))
  have Z6062 := (m.poolC false [6, 29] [48] 1 0 (by decide))
  have Z6068 := (m.poolC false [6, 30] [60] 0 1 (by decide))
  have Z6069 := (m.poolC false [6, 33] [48] 0 0 (by decide))
  have Z6070 := (m.poolC false [6, 33] [48] 1 0 (by decide))
  have Z6074 := (m.poolC false [6, 34] [48] 1 0 (by decide))
  have Z6076 := (m.poolC false [6, 34] [60] 0 1 (by decide))
  have Z6077 := (m.poolC false [6, 39] [48] 0 0 (by decide))
  have Z6078 := (m.poolC false [6, 39] [48] 1 0 (by decide))
  have Z6079 := (m.poolC false [6, 39] [60] 0 0 (by decide))
  have Z6084 := (m.poolC false [6, 43] [60] 0 1 (by decide))
  have Z6090 := (m.poolC false [6, 46] [48] 1 0 (by decide))
  have Z6094 := (m.poolC false [6, 51] [48] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [48] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [48] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [48] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [48] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [48] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 23] [48] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 29] [48] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 29] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [48] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [48] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [48] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 39] [48] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [48] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [48] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [48] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [48] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [48] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [48] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [48] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [48] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6186 := (m.poolC false [10, 23] [48] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 29] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [48] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [48] 1 0 (by decide))
  have Z6210 := (m.poolC false [10, 39] [48] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 43] [48] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 45] [48] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [48] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [48] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [48] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [48] 1 0 (by decide))
  have Z6242 := (m.poolC false [12, 18] [48] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [48] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 29] [48] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [48] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [48] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [48] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 39] [48] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 46] [48] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [48] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [48] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [48] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [48] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 29] [48] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [48] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [48] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [48] 1 0 (by decide))
  have Z6325 := (m.poolC false [15, 39] [48] 0 0 (by decide))
  have Z6326 := (m.poolC false [15, 39] [48] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 43] [48] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 45] [48] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [48] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [48] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [48] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [60] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [48] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [48] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 29] [48] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 29] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [48] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [48] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 34] [48] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 39] [48] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 43] [48] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [48] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [48] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 23] [48] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 29] [48] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 29] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [48] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [48] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [48] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 39] [48] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 43] [48] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 45] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [48] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [48] 1 0 (by decide))
  have Z6453 := (m.poolC false [23, 29] [48] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 29] [48] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 33] [48] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 34] [48] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [48] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [48] 1 0 (by decide))
  have Z6471 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 43] [48] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 45] [48] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 45] [48] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 46] [48] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 51] [48] 1 0 (by decide))
  have Z6533 := (m.poolC false [29, 30] [48] 0 0 (by decide))
  have Z6534 := (m.poolC false [29, 30] [48] 1 0 (by decide))
  have Z6536 := (m.poolC false [29, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [29, 33] [48] 1 0 (by decide))
  have Z6540 := (m.poolC false [29, 33] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [29, 34] [48] 1 0 (by decide))
  have Z6544 := (m.poolC false [29, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [29, 39] [48] 1 0 (by decide))
  have Z6550 := (m.poolC false [29, 43] [48] 1 0 (by decide))
  have Z6552 := (m.poolC false [29, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [29, 46] [48] 1 0 (by decide))
  have Z6562 := (m.poolC false [29, 51] [48] 1 0 (by decide))
  have Z6564 := (m.poolC false [29, 51] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [48] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [48] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6578 := (m.poolC false [30, 39] [48] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 43] [48] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 45] [48] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [48] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [48] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6606 := (m.poolC false [33, 39] [48] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 43] [48] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 45] [48] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [48] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [48] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 39] [48] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 43] [48] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 45] [48] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 45] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [48] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [48] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 43] [48] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 46] [48] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 51] [48] 1 0 (by decide))
  have Z6668 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 46] [48] 1 0 (by decide))
  have Z6689 := (m.poolC false [45, 46] [48] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 46] [48] 1 0 (by decide))
  have Z6694 := (m.poolC false [45, 51] [48] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [48] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6722 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [6, 10, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [6, 18, 45] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [6, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [6, 30, 45] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 45] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 45] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 45] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 39, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 45, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 45] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 45, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 30, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 45] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  intro h15 h32 h64 h78 h80 h87 h92 h96 h106 h112 h114 h124
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u4 := Z141
  have u68 := Z142
  have u14 := (R u78 Z652 78)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u96 (R u92 Z1427 92) 96) 124)
  have u90 := (R u124 (R u96 (R u92 Z1433 92) 96) 124)
  have u84 := (R u124 (R u96 (R u92 Z1438 92) 96) 124)
  have u76 := (R u124 (R u96 (R u92 Z1439 92) 96) 124)
  have u48 := (R u112 Z2454 112)
  have u53 := Z2719
  have u117 := Z2720
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R u124 Z3052 124)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s26126 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4187,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1125,(R Z4967 u15 15),Z1125,Z1125⟩,⟨Z2241,Z5558,Z2241,Z2241⟩,⟨Z3209,Z6586,Z3209,Z3209⟩⟩,⟨⟨(R u65 Z206 65),(R (R Z4346 u91 91) u114 114),(R u65 Z206 65),(R u65 Z206 65)⟩,⟨(R u96 (R u78 Z1529 78) 96),(R Z5088 u91 91),(R u96 (R u78 Z1529 78) 96),(R u96 (R u78 Z1529 78) 96)⟩,⟨Z2453,(R Z5766 u106 106),Z2453,Z2453⟩,⟨Z3501,Z7005,Z3501,Z3501⟩⟩,⟨⟨Z493,Z4538,Z493,Z493⟩,⟨(R u68 Z1853 68),(R Z5264 u87 87),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u117 Z2740 117),Z6074,(R u117 Z2740 117),(R u117 Z2740 117)⟩,⟨Z3729,Z7588,Z3729,Z3729⟩⟩,⟨⟨(R u1 Z817 1),(R Z4689 u114 114),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z2030,(R Z5417 u90 90),Z2030,Z2030⟩,⟨(R u57 Z2927 57),(R Z6342 u80 80),(R u57 Z2927 57),(R u57 Z2927 57)⟩,Z3919⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4232 u87 87) u114 114),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z1208 u32 32),(R Z4998 u15 15),(R Z1208 u32 32),(R Z1208 u32 32)⟩,⟨Z2316,Z5654,Z2316,Z2316⟩,⟨Z3319,Z6646,Z3319,Z3319⟩⟩,⟨⟨Z281,(R Z4384 u106 106),Z281,Z281⟩,⟨(R u96 (R u92 Z1633 92) 96),Z5130,(R u96 (R u92 Z1633 92) 96),(R u96 (R u92 Z1633 92) 96)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z5807,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3575,Z7137,Z3575,Z3575⟩⟩,⟨⟨Z619,(R (R Z4568 u106 106) u114 114),Z619,Z619⟩,⟨(R u117 Z1909 117),(R (R Z5301 u87 87) u114 114),(R u117 Z1909 117),(R u117 Z1909 117)⟩,⟨(R u53 Z2757 53),Z6134,(R u53 Z2757 53),(R u53 Z2757 53)⟩,⟨Z3783,Z7656,Z3783,Z3783⟩⟩,⟨⟨Z917,Z4719,Z917,Z917⟩,⟨(R u112 Z2073 112),(R Z5462 u91 91),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨(R u121 Z2944 121),Z6402,(R u121 Z2944 121),(R u121 Z2944 121)⟩,(R Z4076 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),(R Z4270 u90 90),(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨Z1308,(R (R Z5019 u15 15) u106 106),Z1308,Z1308⟩,⟨(R u112 Z2376 112),Z5682,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3376,Z6736,Z3376,Z3376⟩⟩,⟨⟨(R u4 Z347 4),Z4470,(R u4 Z347 4),(R u4 Z347 4)⟩,⟨Z1734,(R Z5178 u114 114),Z1734,Z1734⟩,⟨Z2639,(R Z5862 u114 114),Z2639,Z2639⟩,⟨Z3637,Z7337,Z3637,Z3637⟩⟩,⟨⟨(R u78 Z683 78),(R Z4597 u114 114),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1946,(R (R Z5334 u90 90) u114 114),Z1946,Z1946⟩,⟨(R u53 Z2810 53),Z6188,(R u53 Z2810 53),(R u53 Z2810 53)⟩,⟨Z3830,Z7770,Z3830,Z3830⟩⟩,⟨⟨Z1023,(R (R (R Z4922 u15 15) u87 87) u91 91),Z1023,Z1023⟩,⟨Z2145,(R (R Z5494 u91 91) u114 114),Z2145,Z2145⟩,⟨(R Z3024 u60 60),Z6460,(R Z3024 u60 60),(R Z3024 u60 60)⟩,(R Z4106 u15 15)⟩⟩,⟨⟨⟨(R u4 Z154 4),(R Z4308 u90 90),(R u4 Z154 4),(R u4 Z154 4)⟩,⟨Z1470,(R Z5047 u15 15),Z1470,Z1470⟩,⟨(R u112 Z2428 112),Z5723,(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3441,Z6913,Z3441,Z3441⟩⟩,⟨⟨(R u65 Z415 65),Z4505,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1814,(R (R Z5221 u87 87) u91 91),Z1814,Z1814⟩,⟨(R (R Z2715 u84 84) u114 114),Z6000,(R (R Z2715 u84 84) u114 114),(R (R Z2715 u84 84) u114 114)⟩,⟨Z3689,Z7489,Z3689,Z3689⟩⟩,⟨⟨Z746,Z4634,Z746,Z746⟩,⟨Z1990,(R (R (R Z5376 u90 90) u106 106) u114 114),Z1990,Z1990⟩,⟨(R u64 Z2877 64),Z6266,(R u64 Z2877 64),(R u64 Z2877 64)⟩,⟨Z3877,Z7838,Z3877,Z3877⟩⟩,⟨⟨Z1093,(R (R (R Z4942 u15 15) u90 90) u106 106),Z1093,Z1093⟩,⟨Z2198,Z5531,Z2198,Z2198⟩,⟨(R u57 (R u53 Z3116 53) 57),Z6536,(R u57 (R u53 Z3116 53) 57),(R u57 (R u53 Z3116 53) 57)⟩,(R Z4150 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z4196 u87 87) u91 91),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1134,(R Z4971 u15 15),Z1134,Z1134⟩,⟨(R (R Z2267 u48 48) u60 60),Z5564,(R (R Z2267 u48 48) u60 60),(R (R Z2267 u48 48) u60 60)⟩,⟨Z3256,Z6604,Z3256,Z3256⟩⟩,⟨⟨Z225,(R Z4354 u91 91),Z225,Z225⟩,⟨(R u96 (R u78 Z1542 78) 96),(R Z5100 u91 91),(R u96 (R u78 Z1542 78) 96),(R u96 (R u78 Z1542 78) 96)⟩,⟨(R u112 Z2491 112),(R (R Z5778 u106 106) u114 114),(R u112 Z2491 112),(R u112 Z2491 112)⟩,⟨Z3531,Z7018,Z3531,Z3531⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),Z4548,(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u68 Z1860 68),(R (R Z5269 u87 87) u106 106),(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨(R u117 Z2744 117),Z6079,(R u117 Z2744 117),(R u117 Z2744 117)⟩,⟨Z3737,Z7598,Z3737,Z3737⟩⟩,⟨⟨(R u65 Z845 65),Z4694,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z2055 u48 48),(R Z5426 u91 91),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R u121 Z2931 121),Z6354,(R u121 Z2931 121),(R u121 Z2931 121)⟩,Z3958⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4236 u87 87),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u96 Z1228 96),(R Z5003 u15 15),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨Z2321,(R Z5663 u106 106),Z2321,Z2321⟩,⟨Z3331,Z6668,Z3331,Z3331⟩⟩,⟨⟨(R Z328 u87 87),(R Z4397 u114 114),(R Z328 u87 87),(R Z328 u87 87)⟩,⟨(R (R u96 (R Z1656 u80 80) 96) u128 128),Z5146,(R (R u96 (R Z1656 u80 80) 96) u128 128),(R (R u96 (R Z1656 u80 80) 96) u128 128)⟩,⟨Z2581,(R Z5823 u114 114),Z2581,Z2581⟩,⟨Z3593,Z7161,Z3593,Z3593⟩⟩,⟨⟨(R u78 Z627 78),(R Z4573 u106 106),(R u78 Z627 78),(R u78 Z627 78)⟩,⟨(R u117 Z1917 117),(R Z5309 u87 87),(R u117 Z1917 117),(R u117 Z1917 117)⟩,⟨(R u53 Z2761 53),Z6144,(R u53 Z2761 53),(R u53 Z2761 53)⟩,⟨Z3789,Z7674,Z3789,Z3789⟩⟩,⟨⟨Z942,Z4731,Z942,Z942⟩,⟨(R u57 Z2086 57),(R (R Z5469 u91 91) u106 106),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2952 57),Z6416,(R u57 Z2952 57),(R u57 Z2952 57)⟩,(R (R Z4082 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),(R Z4282 u90 90),(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨Z1313,(R Z5024 u15 15),Z1313,Z1313⟩,⟨(R u78 Z2383 78),(R Z5696 u114 114),(R u78 Z2383 78),(R u78 Z2383 78)⟩,⟨Z3386,(R Z6787 u80 80),Z3386,Z3386⟩⟩,⟨⟨(R u68 Z361 68),(R Z4476 u106 106),(R u68 Z361 68),(R u68 Z361 68)⟩,⟨(R Z1761 u114 114),Z5186,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨Z2663,Z5927,Z2663,Z2663⟩,⟨Z3645,(R Z7401 u80 80),Z3645,Z3645⟩⟩,⟨⟨(R u78 Z687 78),Z4604,(R u78 Z687 78),(R u78 Z687 78)⟩,⟨Z1950,(R Z5339 u90 90),Z1950,Z1950⟩,⟨(R u53 Z2820 53),Z6210,(R u53 Z2820 53),(R u53 Z2820 53)⟩,⟨Z3839,Z7785,Z3839,Z3839⟩⟩,⟨⟨(R u53 Z1038 53),(R (R (R Z4927 u15 15) u87 87) u106 106),(R u53 Z1038 53),(R u53 Z1038 53)⟩,⟨Z2154,(R Z5502 u91 91),Z2154,Z2154⟩,⟨(R u121 Z3036 121),Z6469,(R u121 Z3036 121),(R u121 Z3036 121)⟩,(R Z4116 u15 15)⟩⟩,⟨⟨⟨(R u68 Z163 68),(R Z4312 u90 90),(R u68 Z163 68),(R u68 Z163 68)⟩,⟨Z1496,(R Z5056 u15 15),Z1496,Z1496⟩,⟨(R u112 Z2432 112),(R Z5742 u114 114),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3470,(R Z6943 u80 80),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z424 65),Z4510,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u4 Z1822 4),(R Z5227 u87 87),(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R u53 Z2726 53),Z6018,(R u53 Z2726 53),(R u53 Z2726 53)⟩,⟨Z3696,Z7494,Z3696,Z3696⟩⟩,⟨⟨Z751,Z4644,Z751,Z751⟩,⟨Z2003,(R Z5388 u90 90),Z2003,Z2003⟩,⟨Z2904,(R Z6294 u80 80),Z2904,Z2904⟩,Z3881⟩,⟨⟨Z1101,(R (R Z4950 u15 15) u90 90),Z1101,Z1101⟩,⟨Z2210,Z5538,Z2210,Z2210⟩,⟨(R u121 (R u117 Z3142 117) 121),Z6544,(R u121 (R u117 Z3142 117) 121),(R u121 (R u117 Z3142 117) 121)⟩,Z4158⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4208 u87 87),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1146,(R Z4977 u15 15),Z1146,Z1146⟩,⟨Z2295,(R Z5576 u114 114),Z2295,Z2295⟩,⟨(R Z3260 u128 128),Z6618,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨Z251,(R Z4364 u91 91),Z251,Z251⟩,⟨Z1566,Z5106,Z1566,Z1566⟩,⟨(R (R u112 (R Z2504 u80 80) 112) u128 128),(R Z5785 u106 106),(R (R u112 (R Z2504 u80 80) 112) u128 128),(R (R u112 (R Z2504 u80 80) 112) u128 128)⟩,⟨Z3540,Z7085,Z3540,Z3540⟩⟩,⟨⟨(R u4 Z548 4),Z4552,(R u4 Z548 4),(R u4 Z548 4)⟩,⟨(R u53 Z1874 53),(R Z5283 u87 87),(R u53 Z1874 53),(R u53 Z1874 53)⟩,⟨(R u117 Z2749 117),Z6102,(R u117 Z2749 117),(R u117 Z2749 117)⟩,⟨Z3750,Z7608,Z3750,Z3750⟩⟩,⟨⟨Z882,Z4704,Z882,Z882⟩,⟨Z2062,(R Z5443 u91 91),Z2062,Z2062⟩,⟨(R u121 Z2935 121),Z6368,(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4056 u15 15) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z37 1) 4),(R Z4246 u87 87),(R u4 (R u1 Z37 1) 4),(R u4 (R u1 Z37 1) 4)⟩,⟨(R u57 Z1242 57),(R Z5008 u15 15),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2345,(R Z5668 u106 106),Z2345,Z2345⟩,⟨Z3352,Z6694,Z3352,Z3352⟩⟩,⟨⟨(R Z333 u87 87),Z4404,(R Z333 u87 87),(R Z333 u87 87)⟩,⟨(R u65 Z1698 65),(R Z5153 u106 106),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2585,Z5831,Z2585,Z2585⟩,⟨Z3599,Z7232,Z3599,Z3599⟩⟩,⟨⟨(R u78 Z632 78),(R Z4582 u106 106),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1931,(R (R Z5319 u90 90) u91 91),Z1931,Z1931⟩,⟨(R u117 Z2782 117),Z6158,(R u117 Z2782 117),(R u117 Z2782 117)⟩,⟨Z3800,Z7735,Z3800,Z3800⟩⟩,⟨⟨(R (R (R Z968 u84 84) u87 87) u91 91),(R Z4907 u15 15),(R (R (R Z968 u84 84) u87 87) u91 91),(R (R (R Z968 u84 84) u87 87) u91 91)⟩,⟨(R u57 Z2102 57),(R Z5477 u91 91),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u57 Z2956 57),Z6426,(R u57 Z2956 57),(R u57 Z2956 57)⟩,(R Z4088 u15 15)⟩⟩,⟨⟨⟨(R u4 Z144 4),(R (R Z4292 u90 90) u114 114),(R u4 Z144 4),(R u4 Z144 4)⟩,⟨Z1358,(R (R Z5030 u15 15) u114 114),Z1358,Z1358⟩,⟨(R u112 (R u78 Z2390 78) 112),Z5703,(R u112 (R u78 Z2390 78) 112),(R u112 (R u78 Z2390 78) 112)⟩,⟨Z3417,Z6809,Z3417,Z3417⟩⟩,⟨⟨(R u68 Z373 68),Z4482,(R u68 Z373 68),(R u68 Z373 68)⟩,⟨Z1776,(R (R Z5200 u87 87) u90 90),Z1776,Z1776⟩,⟨Z2669,Z5966,Z2669,Z2669⟩,⟨Z3671,(R Z7453 u80 80),Z3671,Z3671⟩⟩,⟨⟨(R u78 Z697 78),Z4614,(R u78 Z697 78),(R u78 Z697 78)⟩,⟨Z1974,(R Z5359 u90 90),Z1974,Z1974⟩,⟨(R u117 Z2834 117),Z6226,(R u117 Z2834 117),(R u117 Z2834 117)⟩,⟨Z3857,Z7799,Z3857,Z3857⟩⟩,⟨⟨(R u117 Z1058 117),(R (R Z4932 u15 15) u87 87),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z2162,Z5521,Z2162,Z2162⟩,⟨(R u124 (R u92 Z3088 92) 124),Z6474,(R u124 (R u92 Z3088 92) 124),(R u124 (R u92 Z3088 92) 124)⟩,(R Z4124 u87 87)⟩⟩,⟨⟨⟨(R (R (R u68 Z174 68) u76 76) u84 84),(R Z4324 u91 91),(R (R (R u68 Z174 68) u76 76) u84 84),(R (R (R u68 Z174 68) u76 76) u84 84)⟩,⟨Z1500,(R (R Z5067 u87 87) u114 114),Z1500,Z1500⟩,⟨(R u112 Z2436 112),(R Z5753 u106 106),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3477,Z6962,Z3477,Z3477⟩⟩,⟨⟨(R u65 Z431 65),(R Z4516 u106 106),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u4 Z1831 4),(R Z5234 u87 87),(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u53 Z2731 53),(R Z6042 u80 80),(R u53 Z2731 53),(R u53 Z2731 53)⟩,⟨Z3713,Z7522,Z3713,Z3713⟩⟩,⟨⟨(R Z755 u80 80),(R Z4674 u114 114),(R Z755 u80 80),(R Z755 u80 80)⟩,⟨Z2010,(R Z5396 u90 90),Z2010,Z2010⟩,⟨(R Z2910 u128 128),(R Z6314 u80 80),(R Z2910 u128 128),(R Z2910 u128 128)⟩,Z3885⟩,⟨⟨Z1105,(R (R Z4955 u15 15) u91 91),Z1105,Z1105⟩,⟨Z2222,(R Z5543 u106 106),Z2222,Z2222⟩,⟨(R u64 Z3170 64),Z6558,(R u64 Z3170 64),(R u64 Z3170 64)⟩,Z4169⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z4216 u87 87) u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1182,(R Z4993 u15 15),Z1182,Z1182⟩,⟨Z2304,Z5582,Z2304,Z2304⟩,⟨(R u64 (R (R Z3285 u48 48) u60 60) 64),Z6636,(R u64 (R (R Z3285 u48 48) u60 60) 64),(R u64 (R (R Z3285 u48 48) u60 60) 64)⟩⟩,⟨⟨(R u78 Z269 78),Z4376,(R u78 Z269 78),(R u78 Z269 78)⟩,⟨(R u96 Z1583 96),Z5111,(R u96 Z1583 96),(R u96 Z1583 96)⟩,⟨(R u57 (R u53 Z2518 53) 57),Z5795,(R u57 (R u53 Z2518 53) 57),(R u57 (R u53 Z2518 53) 57)⟩,⟨Z3566,Z7129,Z3566,Z3566⟩⟩,⟨⟨(R u4 Z561 4),(R Z4558 u106 106),(R u4 Z561 4),(R u4 Z561 4)⟩,⟨(R u53 Z1891 53),(R Z5288 u87 87),(R u53 Z1891 53),(R u53 Z1891 53)⟩,⟨Z2753,Z6118,Z2753,Z2753⟩,⟨Z3776,Z7619,Z3776,Z3776⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z4713,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u112 Z2067 112),(R Z5450 u91 91),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u121 Z2939 121),Z6378,(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4064 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R (R Z4254 u90 90) u91 91),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R (R Z1282 u90 90) u91 91),(R (R Z5013 u15 15) u106 106),(R (R Z1282 u90 90) u91 91),(R (R Z1282 u90 90) u91 91)⟩,⟨Z2353,Z5675,Z2353,Z2353⟩,⟨Z3359,Z6724,Z3359,Z3359⟩⟩,⟨⟨(R u4 Z340 4),Z4414,(R u4 Z340 4),(R u4 Z340 4)⟩,⟨Z1720,Z5163,Z1720,Z1720⟩,⟨Z2622,(R Z5855 u114 114),Z2622,Z2622⟩,⟨Z3625,Z7274,Z3625,Z3625⟩⟩,⟨⟨Z638,(R Z4587 u106 106),Z638,Z638⟩,⟨Z1939,(R Z5328 u90 90),Z1939,Z1939⟩,⟨(R u117 Z2789 117),Z6178,(R u117 Z2789 117),(R u117 Z2789 117)⟩,⟨Z3806,Z7748,Z3806,Z3806⟩⟩,⟨⟨(R u4 Z980 4),(R Z4917 u15 15),(R u4 Z980 4),(R u4 Z980 4)⟩,⟨(R u121 Z2126 121),(R Z5483 u91 91),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z3012 57),Z6438,(R u57 Z3012 57),(R u57 Z3012 57)⟩,(R (R Z4100 u15 15) u114 114)⟩⟩,⟨⟨⟨(R u4 Z150 4),(R Z4298 u90 90),(R u4 Z150 4),(R u4 Z150 4)⟩,⟨Z1447,(R Z5035 u15 15),Z1447,Z1447⟩,⟨Z2413,(R Z5712 u106 106),Z2413,Z2413⟩,⟨Z3424,Z6850,Z3424,Z3424⟩⟩,⟨⟨(R u1 Z389 1),Z4494,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1789,(R (R Z5214 u87 87) u91 91),Z1789,Z1789⟩,⟨(R Z2692 u60 60),Z5982,(R Z2692 u60 60),(R Z2692 u60 60)⟩,⟨Z3682,(R Z7476 u80 80),Z3682,Z3682⟩⟩,⟨⟨(R (R u78 Z701 78) u80 80),(R Z4626 u114 114),(R (R u78 Z701 78) u80 80),(R (R u78 Z701 78) u80 80)⟩,⟨Z1982,(R Z5369 u90 90),Z1982,Z1982⟩,⟨(R u117 Z2846 117),Z6246,(R u117 Z2846 117),(R u117 Z2846 117)⟩,⟨Z3873,Z7812,Z3873,Z3873⟩⟩,⟨⟨Z1082,(R (R (R Z4937 u15 15) u90 90) u91 91),Z1082,Z1082⟩,⟨Z2193,(R Z5526 u114 114),Z2193,Z2193⟩,⟨(R u124 (R u92 Z3098 92) 124),Z6482,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩,Z4134⟩⟩,⟨⟨⟨(R u1 Z181 1),(R Z4334 u91 91),(R u1 Z181 1),(R u1 Z181 1)⟩,⟨Z1518,(R Z5080 u90 90),Z1518,Z1518⟩,⟨Z2442,(R Z5759 u106 106),Z2442,Z2442⟩,⟨Z3493,Z6995,Z3493,Z3493⟩⟩,⟨⟨Z456,(R Z4530 u114 114),Z456,Z456⟩,⟨(R u4 Z1837 4),(R Z5254 u87 87),(R u4 Z1837 4),(R u4 Z1837 4)⟩,⟨(R u53 Z2736 53),Z6062,(R u53 Z2736 53),(R u53 Z2736 53)⟩,⟨Z3721,Z7534,Z3721,Z3721⟩⟩,⟨⟨(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R Z4680 u114 114),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z781 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z2026,(R (R Z5407 u90 90) u114 114),Z2026,Z2026⟩,⟨(R u57 Z2920 57),(R Z6326 u80 80),(R u57 Z2920 57),(R u57 Z2920 57)⟩,Z3890⟩,⟨⟨Z1116,(R (R (R Z4960 u15 15) u91 91) u114 114),Z1116,Z1116⟩,⟨Z2237,(R Z5550 u106 106),Z2237,Z2237⟩,⟨(R Z3205 u128 128),Z6574,(R Z3205 u128 128),(R Z3205 u128 128)⟩,Z4182⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4188,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1126,(R Z4968 u15 15),Z1126,Z1126⟩,⟨Z2242,(R Z5560 u114 114),Z2242,Z2242⟩,⟨Z3211,Z6594,Z3211,Z3211⟩⟩,⟨⟨(R u65 Z212 65),(R (R Z4348 u91 91) u114 114),(R u65 Z212 65),(R u65 Z212 65)⟩,⟨(R u78 Z1534 78),(R (R Z5092 u91 91) u106 106),(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R u112 Z2481 112),(R Z5767 u106 106),(R u112 Z2481 112),(R u112 Z2481 112)⟩,⟨Z3505,Z7009,Z3505,Z3505⟩⟩,⟨⟨(R Z514 u15 15),Z4540,(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u68 Z1854 68),(R Z5266 u87 87),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨(R u117 Z2741 117),Z6076,(R u117 Z2741 117),(R u117 Z2741 117)⟩,⟨Z3732,Z7589,Z3732,Z3732⟩⟩,⟨⟨(R u1 Z819 1),(R Z4690 u114 114),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z2033,(R Z5419 u91 91),Z2033,Z2033⟩,⟨(R u57 Z2928 57),Z6350,(R u57 Z2928 57),(R u57 Z2928 57)⟩,(R Z3934 u106 106)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4233 u87 87),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1222 96),(R Z5000 u15 15),(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2318,Z5659,Z2318,Z2318⟩,⟨Z3321,Z6654,Z3321,Z3321⟩⟩,⟨⟨(R Z302 u15 15),Z4386,(R Z302 u15 15),(R Z302 u15 15)⟩,⟨(R u96 Z1634 96),(R Z5132 u114 114),(R u96 Z1634 96),(R u96 Z1634 96)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z5812,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3577,Z7140,Z3577,Z3577⟩⟩,⟨⟨(R (R Z620 u14 14) u15 15),(R Z4569 u106 106),(R (R Z620 u14 14) u15 15),(R (R Z620 u14 14) u15 15)⟩,⟨(R u117 Z1911 117),(R (R Z5302 u87 87) u114 114),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u53 Z2758 53),Z6138,(R u53 Z2758 53),(R u53 Z2758 53)⟩,⟨Z3784,Z7661,Z3784,Z3784⟩⟩,⟨⟨Z926,Z4720,Z926,Z926⟩,⟨(R u112 Z2076 112),(R Z5463 u91 91),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u121 Z2945 121),Z6410,(R u121 Z2945 121),(R u121 Z2945 121)⟩,(R Z4077 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),(R Z4272 u90 90),(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R Z1310 u28 28),(R (R Z5020 u15 15) u106 106),(R Z1310 u28 28),(R Z1310 u28 28)⟩,⟨(R u112 Z2377 112),Z5683,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3380,Z6742,Z3380,Z3380⟩⟩,⟨⟨(R u4 Z351 4),Z4472,(R u4 Z351 4),(R u4 Z351 4)⟩,⟨Z1735,(R Z5179 u114 114),Z1735,Z1735⟩,⟨Z2660,Z5865,Z2660,Z2660⟩,⟨Z3641,Z7341,Z3641,Z3641⟩⟩,⟨⟨(R u78 Z684 78),(R Z4598 u114 114),(R u78 Z684 78),(R u78 Z684 78)⟩,⟨Z1947,(R Z5335 u90 90),Z1947,Z1947⟩,⟨(R u53 Z2817 53),Z6196,(R u53 Z2817 53),(R u53 Z2817 53)⟩,⟨Z3833,Z7771,Z3833,Z3833⟩⟩,⟨⟨(R u53 Z1027 53),(R (R Z4923 u15 15) u87 87),(R u53 Z1027 53),(R u53 Z1027 53)⟩,⟨Z2147,(R (R Z5495 u91 91) u114 114),Z2147,Z2147⟩,⟨(R u124 (R u121 Z3026 121) 124),Z6462,(R u124 (R u121 Z3026 121) 124),(R u124 (R u121 Z3026 121) 124)⟩,(R Z4108 u15 15)⟩⟩,⟨⟨⟨(R u4 Z158 4),(R Z4309 u90 90),(R u4 Z158 4),(R u4 Z158 4)⟩,⟨Z1472,(R Z5049 u15 15),Z1472,Z1472⟩,⟨(R u112 Z2429 112),Z5728,(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3445,(R Z6934 u80 80),Z3445,Z3445⟩⟩,⟨⟨(R u65 Z418 65),Z4506,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1815,(R Z5223 u87 87),Z1815,Z1815⟩,⟨(R u53 Z2722 53),Z6002,(R u53 Z2722 53),(R u53 Z2722 53)⟩,⟨Z3690,Z7491,Z3690,Z3690⟩⟩,⟨⟨Z747,Z4636,Z747,Z747⟩,⟨Z1995,(R (R Z5378 u90 90) u106 106),Z1995,Z1995⟩,⟨(R u64 Z2879 64),Z6270,(R u64 Z2879 64),(R u64 Z2879 64)⟩,⟨Z3878,Z7840,Z3878,Z3878⟩⟩,⟨⟨Z1097,(R (R Z4944 u15 15) u90 90),Z1097,Z1097⟩,⟨Z2206,(R Z5532 u106 106),Z2206,Z2206⟩,⟨(R u57 (R u53 Z3122 53) 57),Z6538,(R u57 (R u53 Z3122 53) 57),(R u57 (R u53 Z3122 53) 57)⟩,(R Z4152 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4198 u87 87),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1135,(R (R Z4973 u15 15) u114 114),Z1135,Z1135⟩,⟨(R (R Z2268 u48 48) u60 60),Z5565,(R (R Z2268 u48 48) u60 60),(R (R Z2268 u48 48) u60 60)⟩,⟨Z3257,Z6606,Z3257,Z3257⟩⟩,⟨⟨Z228,(R Z4356 u91 91),Z228,Z228⟩,⟨(R u78 Z1546 78),(R Z5101 u91 91),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R u112 Z2501 112) u128 128),(R Z5781 u106 106),(R (R u112 Z2501 112) u128 128),(R (R u112 Z2501 112) u128 128)⟩,⟨Z3534,Z7025,Z3534,Z3534⟩⟩,⟨⟨(R Z541 u76 76),Z4549,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u68 Z1862 68),(R (R Z5273 u87 87) u106 106),(R u68 Z1862 68),(R u68 Z1862 68)⟩,⟨(R u117 Z2745 117),Z6084,(R u117 Z2745 117),(R u117 Z2745 117)⟩,⟨Z3738,Z7599,Z3738,Z3738⟩⟩,⟨⟨Z864,Z4696,Z864,Z864⟩,⟨(R u112 Z2058 112),(R Z5427 u91 91),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u121 Z2932 121),Z6362,(R u121 Z2932 121),(R u121 Z2932 121)⟩,Z3970⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4238 u87 87),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1231 u84 84) u87 87),(R Z5004 u15 15),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2334,(R Z5664 u106 106),Z2334,Z2334⟩,⟨Z3335,Z6678,Z3335,Z3335⟩⟩,⟨⟨Z329,(R Z4398 u114 114),Z329,Z329⟩,⟨(R u1 Z1663 1),(R Z5149 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2582,(R Z5826 u114 114),Z2582,Z2582⟩,⟨Z3594,(R Z7198 u80 80),Z3594,Z3594⟩⟩,⟨⟨(R u78 Z628 78),(R Z4574 u106 106),(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1924,(R Z5312 u87 87),Z1924,Z1924⟩,⟨(R u53 Z2762 53),Z6146,(R u53 Z2762 53),(R u53 Z2762 53)⟩,⟨Z3794,Z7675,Z3794,Z3794⟩⟩,⟨⟨(R (R (R Z964 u84 84) u87 87) u91 91),Z4732,(R (R (R Z964 u84 84) u87 87) u91 91),(R (R (R Z964 u84 84) u87 87) u91 91)⟩,⟨(R u57 Z2089 57),(R (R Z5471 u91 91) u106 106),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2953 57),Z6418,(R u57 Z2953 57),(R u57 Z2953 57)⟩,(R (R Z4084 u15 15) u106 106)⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),(R Z4284 u90 90),(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨Z1352,(R Z5025 u15 15),Z1352,Z1352⟩,⟨(R u78 Z2384 78),(R Z5697 u114 114),(R u78 Z2384 78),(R u78 Z2384 78)⟩,⟨Z3390,Z6793,Z3390,Z3390⟩⟩,⟨⟨(R u68 Z366 68),Z4478,(R u68 Z366 68),(R u68 Z366 68)⟩,⟨(R (R Z1762 u106 106) u114 114),Z5189,(R (R Z1762 u106 106) u114 114),(R (R Z1762 u106 106) u114 114)⟩,⟨Z2665,Z5954,Z2665,Z2665⟩,⟨Z3647,(R Z7402 u80 80),Z3647,Z3647⟩⟩,⟨⟨(R u78 Z688 78),Z4606,(R u78 Z688 78),(R u78 Z688 78)⟩,⟨Z1971,(R Z5352 u90 90),Z1971,Z1971⟩,⟨(R u53 Z2821 53),Z6214,(R u53 Z2821 53),(R u53 Z2821 53)⟩,⟨Z3840,Z7787,Z3840,Z3840⟩⟩,⟨⟨(R u53 Z1041 53),(R (R Z4928 u15 15) u87 87),(R u53 Z1041 53),(R u53 Z1041 53)⟩,⟨Z2157,(R Z5504 u91 91),Z2157,Z2157⟩,⟨(R u121 Z3037 121),Z6470,(R u121 Z3037 121),(R u121 Z3037 121)⟩,(R Z4118 u15 15)⟩⟩,⟨⟨⟨(R u68 Z164 68),(R Z4314 u91 91),(R u68 Z164 68),(R u68 Z164 68)⟩,⟨Z1497,(R (R Z5058 u87 87) u91 91),Z1497,Z1497⟩,⟨(R u112 Z2433 112),Z5748,(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3471,Z6946,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z427 65),Z4511,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u4 Z1825 4),(R Z5230 u87 87),(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u53 Z2727 53),Z6022,(R u53 Z2727 53),(R u53 Z2727 53)⟩,⟨Z3707,Z7495,Z3707,Z3707⟩⟩,⟨⟨(R Z752 u80 80),Z4646,(R Z752 u80 80),(R Z752 u80 80)⟩,⟨Z2004,(R Z5389 u90 90),Z2004,Z2004⟩,⟨(R Z2906 u128 128),(R Z6298 u80 80),(R Z2906 u128 128),(R Z2906 u128 128)⟩,Z3882⟩,⟨⟨Z1102,(R (R Z4951 u15 15) u90 90),Z1102,Z1102⟩,⟨Z2212,Z5540,Z2212,Z2212⟩,⟨(R u121 (R u117 Z3148 117) 121),Z6546,(R u121 (R u117 Z3148 117) 121),(R u121 (R u117 Z3148 117) 121)⟩,Z4160⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4212 u87 87),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1151,(R Z4978 u15 15),Z1151,Z1151⟩,⟨Z2296,Z5577,Z2296,Z2296⟩,⟨(R Z3261 u128 128),Z6622,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨(R u78 Z256 78),(R Z4366 u91 91),(R u78 Z256 78),(R u78 Z256 78)⟩,⟨Z1568,Z5107,Z1568,Z1568⟩,⟨(R (R u112 (R Z2505 u80 80) 112) u128 128),(R Z5788 u106 106),(R (R u112 (R Z2505 u80 80) 112) u128 128),(R (R u112 (R Z2505 u80 80) 112) u128 128)⟩,⟨Z3546,Z7098,Z3546,Z3546⟩⟩,⟨⟨(R u4 Z551 4),(R Z4553 u106 106),(R u4 Z551 4),(R u4 Z551 4)⟩,⟨(R u53 Z1879 53),(R Z5284 u87 87),(R u53 Z1879 53),(R u53 Z1879 53)⟩,⟨(R u117 Z2750 117),Z6106,(R u117 Z2750 117),(R u117 Z2750 117)⟩,⟨Z3756,Z7612,Z3756,Z3756⟩⟩,⟨⟨Z885,Z4705,Z885,Z885⟩,⟨(R u112 Z2064 112),(R (R Z5444 u91 91) u106 106),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u121 Z2936 121),Z6370,(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4058 u15 15) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z38 1) 4),(R Z4248 u87 87),(R u4 (R u1 Z38 1) 4),(R u4 (R u1 Z38 1) 4)⟩,⟨(R u57 Z1248 57),(R Z5010 u15 15),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2346,(R Z5670 u106 106),Z2346,Z2346⟩,⟨Z3353,Z6702,Z3353,Z3353⟩⟩,⟨⟨Z334,Z4406,Z334,Z334⟩,⟨(R u65 Z1700 65),(R Z5155 u106 106),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2613,Z5833,Z2613,Z2613⟩,⟨Z3613,Z7236,Z3613,Z3613⟩⟩,⟨⟨(R u78 Z633 78),(R Z4584 u106 106),(R u78 Z633 78),(R u78 Z633 78)⟩,⟨Z1933,(R (R Z5323 u90 90) u91 91),Z1933,Z1933⟩,⟨(R u117 Z2783 117),Z6162,(R u117 Z2783 117),(R u117 Z2783 117)⟩,⟨Z3801,Z7742,Z3801,Z3801⟩⟩,⟨⟨(R (R Z969 u87 87) u91 91),(R Z4912 u15 15),(R (R Z969 u87 87) u91 91),(R (R Z969 u87 87) u91 91)⟩,⟨(R u121 Z2121 121),(R Z5479 u91 91),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u124 (R u121 Z2973 121) 124),Z6430,(R u124 (R u121 Z2973 121) 124),(R u124 (R u121 Z2973 121) 124)⟩,(R Z4092 u15 15)⟩⟩,⟨⟨⟨(R u4 Z146 4),(R Z4293 u90 90),(R u4 Z146 4),(R u4 Z146 4)⟩,⟨Z1359,(R Z5031 u15 15),Z1359,Z1359⟩,⟨(R u78 Z2394 78),Z5704,(R u78 Z2394 78),(R u78 Z2394 78)⟩,⟨Z3418,Z6812,Z3418,Z3418⟩⟩,⟨⟨(R u68 Z379 68),Z4484,(R u68 Z379 68),(R u68 Z379 68)⟩,⟨Z1782,(R (R Z5204 u87 87) u90 90),Z1782,Z1782⟩,⟨Z2678,(R Z5970 u80 80),Z2678,Z2678⟩,⟨Z3674,(R Z7459 u80 80),Z3674,Z3674⟩⟩,⟨⟨(R u78 Z698 78),Z4616,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1975,(R Z5361 u90 90),Z1975,Z1975⟩,⟨(R u117 Z2835 117),(R Z6234 u80 80),(R u117 Z2835 117),(R u117 Z2835 117)⟩,⟨Z3861,Z7800,Z3861,Z3861⟩⟩,⟨⟨(R u117 Z1067 117),(R (R Z4933 u15 15) u87 87),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨Z2189,(R Z5522 u106 106),Z2189,Z2189⟩,⟨(R u124 Z3092 124),Z6476,(R u124 Z3092 124),(R u124 Z3092 124)⟩,(R Z4126 u90 90)⟩⟩,⟨⟨⟨Z175,(R Z4328 u91 91),Z175,Z175⟩,⟨Z1505,(R Z5072 u87 87),Z1505,Z1505⟩,⟨(R u112 Z2437 112),(R (R Z5755 u106 106) u114 114),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3488,Z6967,Z3488,Z3488⟩⟩,⟨⟨Z436,Z4520,Z436,Z436⟩,⟨(R u4 Z1833 4),(R (R Z5248 u87 87) u106 106),(R u4 Z1833 4),(R u4 Z1833 4)⟩,⟨(R u53 Z2732 53),Z6046,(R u53 Z2732 53),(R u53 Z2732 53)⟩,⟨Z3715,Z7523,Z3715,Z3715⟩⟩,⟨⟨(R Z756 u80 80),(R Z4676 u114 114),(R Z756 u80 80),(R Z756 u80 80)⟩,⟨Z2012,(R (R Z5403 u90 90) u114 114),Z2012,Z2012⟩,⟨(R Z2911 u128 128),(R Z6318 u80 80),(R Z2911 u128 128),(R Z2911 u128 128)⟩,Z3886⟩,⟨⟨Z1113,(R (R (R Z4956 u15 15) u91 91) u106 106),Z1113,Z1113⟩,⟨Z2224,(R Z5546 u106 106),Z2224,Z2224⟩,⟨(R u64 Z3173 64),Z6562,(R u64 Z3173 64),(R u64 Z3173 64)⟩,Z4170⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4220 u87 87),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1183,(R Z4994 u15 15),Z1183,Z1183⟩,⟨Z2308,Z5583,Z2308,Z2308⟩,⟨(R u64 (R (R (R Z3287 u32 32) u48 48) u60 60) 64),Z6638,(R u64 (R (R (R Z3287 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3287 u32 32) u48 48) u60 60) 64)⟩⟩,⟨⟨Z270,Z4378,Z270,Z270⟩,⟨(R u96 Z1589 96),Z5114,(R u96 Z1589 96),(R u96 Z1589 96)⟩,⟨(R u57 (R u53 Z2524 53) 57),(R Z5802 u114 114),(R u57 (R u53 Z2524 53) 57),(R u57 (R u53 Z2524 53) 57)⟩,⟨Z3568,Z7131,Z3568,Z3568⟩⟩,⟨⟨(R u4 Z564 4),(R Z4560 u106 106),(R u4 Z564 4),(R u4 Z564 4)⟩,⟨(R u117 Z1900 117),(R Z5290 u87 87),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u53 Z2754 53),Z6122,(R u53 Z2754 53),(R u53 Z2754 53)⟩,⟨Z3778,Z7620,Z3778,Z3778⟩⟩,⟨⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z4714,(R (R (R Z914 u84 84) u90 90) u114 114),(R (R (R Z914 u84 84) u90 90) u114 114)⟩,⟨(R u112 Z2070 112),(R Z5452 u91 91),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u121 Z2940 121),Z6382,(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R Z4068 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4258 u90 90),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨Z1294,(R (R (R Z5015 u15 15) u106 106) u114 114),Z1294,Z1294⟩,⟨Z2354,Z5676,Z2354,Z2354⟩,⟨Z3372,Z6725,Z3372,Z3372⟩⟩,⟨⟨(R u4 Z341 4),Z4416,(R u4 Z341 4),(R u4 Z341 4)⟩,⟨Z1723,(R Z5166 u114 114),Z1723,Z1723⟩,⟨Z2623,(R Z5856 u114 114),Z2623,Z2623⟩,⟨Z3627,Z7279,Z3627,Z3627⟩⟩,⟨⟨Z640,(R Z4588 u106 106),Z640,Z640⟩,⟨Z1942,(R (R Z5330 u90 90) u106 106),Z1942,Z1942⟩,⟨Z2806,Z6182,Z2806,Z2806⟩,⟨Z3808,Z7752,Z3808,Z3808⟩⟩,⟨⟨(R u4 Z982 4),(R Z4919 u15 15),(R u4 Z982 4),(R u4 Z982 4)⟩,⟨(R u121 Z2128 121),(R Z5484 u91 91),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z3013 57),Z6442,(R u57 Z3013 57),(R u57 Z3013 57)⟩,(R Z4101 u15 15)⟩⟩,⟨⟨⟨(R u4 Z151 4),(R Z4300 u90 90),(R u4 Z151 4),(R u4 Z151 4)⟩,⟨Z1450,(R (R Z5042 u15 15) u114 114),Z1450,Z1450⟩,⟨Z2415,(R Z5713 u106 106),Z2415,Z2415⟩,⟨Z3425,Z6851,Z3425,Z3425⟩⟩,⟨⟨(R u1 Z392 1),Z4496,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1790,(R (R Z5217 u87 87) u91 91),Z1790,Z1790⟩,⟨(R u124 Z2697 124),Z5990,(R u124 Z2697 124),(R u124 Z2697 124)⟩,⟨Z3683,(R Z7477 u80 80),Z3683,Z3683⟩⟩,⟨⟨(R (R u78 Z702 78) u80 80),(R Z4628 u114 114),(R (R u78 Z702 78) u80 80),(R (R u78 Z702 78) u80 80)⟩,⟨Z1984,(R Z5371 u90 90),Z1984,Z1984⟩,⟨Z2859,Z6254,Z2859,Z2859⟩,⟨Z3874,Z7821,Z3874,Z3874⟩⟩,⟨⟨Z1087,(R (R Z4938 u15 15) u90 90),Z1087,Z1087⟩,⟨Z2194,Z5527,Z2194,Z2194⟩,⟨(R (R u124 Z3099 124) u128 128),Z6486,(R (R u124 Z3099 124) u128 128),(R (R u124 Z3099 124) u128 128)⟩,Z4136⟩⟩,⟨⟨⟨(R u1 Z186 1),(R Z4336 u91 91),(R u1 Z186 1),(R u1 Z186 1)⟩,⟨(R (R Z1521 u14 14) u32 32),(R (R Z5082 u90 90) u114 114),(R (R Z1521 u14 14) u32 32),(R (R Z1521 u14 14) u32 32)⟩,⟨Z2443,(R Z5760 u106 106),Z2443,Z2443⟩,⟨Z3495,Z6997,Z3495,Z3495⟩⟩,⟨⟨(R Z461 u14 14),(R Z4532 u114 114),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨(R u4 Z1838 4),(R Z5256 u87 87),(R u4 Z1838 4),(R u4 Z1838 4)⟩,⟨(R u117 Z2737 117),Z6068,(R u117 Z2737 117),(R u117 Z2737 117)⟩,⟨Z3722,Z7540,Z3722,Z3722⟩⟩,⟨⟨(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R Z4685 u114 114),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48),(R (R (R (R Z782 u14 14) u15 15) u32 32) u48 48)⟩,⟨Z2027,(R Z5411 u90 90),Z2027,Z2027⟩,⟨(R u57 Z2921 57),(R Z6330 u80 80),(R u57 Z2921 57),(R u57 Z2921 57)⟩,Z3891⟩,⟨⟨Z1119,(R (R Z4962 u15 15) u91 91),Z1119,Z1119⟩,⟨Z2238,Z5554,Z2238,Z2238⟩,⟨(R Z3206 u128 128),Z6576,(R Z3206 u128 128),(R Z3206 u128 128)⟩,Z4184⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z4190 u87 87) u90 90),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1127,(R (R Z4969 u15 15) u106 106),Z1127,Z1127⟩,⟨Z2244,Z5561,Z2244,Z2244⟩,⟨(R u64 Z3221 64),Z6596,(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨(R u65 Z213 65),(R Z4350 u91 91),(R u65 Z213 65),(R u65 Z213 65)⟩,⟨(R u78 Z1536 78),(R (R Z5096 u91 91) u114 114),(R u78 Z1536 78),(R u78 Z1536 78)⟩,⟨(R u112 Z2482 112),(R (R Z5774 u106 106) u114 114),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3527,Z7010,Z3527,Z3527⟩⟩,⟨⟨(R Z515 u15 15),Z4545,(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u68 Z1857 68),(R Z5267 u87 87),(R u68 Z1857 68),(R u68 Z1857 68)⟩,⟨(R u117 Z2742 117),Z6077,(R u117 Z2742 117),(R u117 Z2742 117)⟩,⟨Z3733,Z7593,Z3733,Z3733⟩⟩,⟨⟨(R u1 Z823 1),(R Z4692 u114 114),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z2046,(R Z5422 u91 91),Z2046,Z2046⟩,⟨(R u57 Z2929 57),Z6351,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R Z3950 u114 114)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4234 u87 87),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u96 Z1223 96),(R Z5001 u15 15),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2319,Z5661,Z2319,Z2319⟩,⟨Z3323,Z6662,Z3323,Z3323⟩⟩,⟨⟨(R Z303 u15 15),Z4388,(R Z303 u15 15),(R Z303 u15 15)⟩,⟨(R u96 (R u92 Z1637 92) 96),Z5137,(R u96 (R u92 Z1637 92) 96),(R u96 (R u92 Z1637 92) 96)⟩,⟨Z2573,Z5813,Z2573,Z2573⟩,⟨Z3589,Z7141,Z3589,Z3589⟩⟩,⟨⟨(R (R Z621 u14 14) u15 15),(R Z4570 u106 106),(R (R Z621 u14 14) u15 15),(R (R Z621 u14 14) u15 15)⟩,⟨(R u117 Z1913 117),(R Z5306 u87 87),(R u117 Z1913 117),(R u117 Z1913 117)⟩,⟨(R u53 Z2759 53),Z6140,(R u53 Z2759 53),(R u53 Z2759 53)⟩,⟨Z3786,Z7665,Z3786,Z3786⟩⟩,⟨⟨Z935,Z4729,Z935,Z935⟩,⟨Z2079,(R (R Z5464 u91 91) u106 106),Z2079,Z2079⟩,⟨Z2946,Z6412,Z2946,Z2946⟩,(R Z4078 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),(R (R Z4274 u90 90) u106 106),(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R Z1311 u28 28),(R Z5021 u15 15),(R Z1311 u28 28),(R Z1311 u28 28)⟩,⟨(R u112 (R u78 Z2378 78) 112),Z5685,(R u112 (R u78 Z2378 78) 112),(R u112 (R u78 Z2378 78) 112)⟩,⟨Z3382,Z6744,Z3382,Z3382⟩⟩,⟨⟨(R u4 Z352 4),(R Z4473 u106 106),(R u4 Z352 4),(R u4 Z352 4)⟩,⟨Z1738,(R Z5181 u114 114),Z1738,Z1738⟩,⟨Z2661,Z5868,Z2661,Z2661⟩,⟨Z3642,Z7386,Z3642,Z3642⟩⟩,⟨⟨(R u78 Z685 78),(R Z4600 u114 114),(R u78 Z685 78),(R u78 Z685 78)⟩,⟨Z1948,(R Z5336 u90 90),Z1948,Z1948⟩,⟨(R u53 Z2818 53),Z6202,(R u53 Z2818 53),(R u53 Z2818 53)⟩,⟨Z3835,Z7772,Z3835,Z3835⟩⟩,⟨⟨(R u53 Z1030 53),(R (R Z4925 u15 15) u87 87),(R u53 Z1030 53),(R u53 Z1030 53)⟩,⟨Z2149,(R (R Z5497 u91 91) u114 114),Z2149,Z2149⟩,⟨(R u124 (R u121 Z3027 121) 124),Z6466,(R u124 (R u121 Z3027 121) 124),(R u124 (R u121 Z3027 121) 124)⟩,(R Z4113 u15 15)⟩⟩,⟨⟨⟨(R u68 Z159 68),(R Z4310 u90 90),(R u68 Z159 68),(R u68 Z159 68)⟩,⟨Z1473,(R Z5052 u15 15),Z1473,Z1473⟩,⟨(R u112 Z2430 112),Z5730,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3446,(R Z6940 u80 80),Z3446,Z3446⟩⟩,⟨⟨(R u65 Z421 65),Z4508,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1816,(R Z5224 u87 87),Z1816,Z1816⟩,⟨(R u53 Z2724 53),Z6006,(R u53 Z2724 53),(R u53 Z2724 53)⟩,⟨Z3691,Z7492,Z3691,Z3691⟩⟩,⟨⟨Z748,Z4641,Z748,Z748⟩,⟨Z1998,(R (R Z5381 u90 90) u106 106),Z1998,Z1998⟩,⟨Z2892,Z6282,Z2892,Z2892⟩,Z3879⟩,⟨⟨Z1098,(R (R (R Z4946 u15 15) u90 90) u114 114),Z1098,Z1098⟩,⟨Z2207,(R Z5536 u114 114),Z2207,Z2207⟩,⟨(R u57 (R u53 Z3123 53) 57),Z6540,(R u57 (R u53 Z3123 53) 57),(R u57 (R u53 Z3123 53) 57)⟩,Z4154⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4200 u87 87),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1137,(R Z4974 u15 15),Z1137,Z1137⟩,⟨(R u124 (R u112 Z2274 112) 124),(R Z5572 u114 114),(R u124 (R u112 Z2274 112) 124),(R u124 (R u112 Z2274 112) 124)⟩,⟨(R Z3258 u128 128),Z6610,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R Z249 u14 14),(R Z4361 u91 91),(R Z249 u14 14),(R Z249 u14 14)⟩,⟨Z1553,Z5103,Z1553,Z1553⟩,⟨(R u112 (R Z2502 u80 80) 112),(R Z5782 u106 106),(R u112 (R Z2502 u80 80) 112),(R u112 (R Z2502 u80 80) 112)⟩,⟨Z3538,(R Z7076 u80 80),Z3538,Z3538⟩⟩,⟨⟨(R (R Z543 u76 76) u91 91),Z4550,(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u68 Z1863 68),(R (R Z5275 u87 87) u106 106),(R u68 Z1863 68),(R u68 Z1863 68)⟩,⟨(R u117 Z2747 117),Z6090,(R u117 Z2747 117),(R u117 Z2747 117)⟩,⟨Z3739,Z7601,Z3739,Z3739⟩⟩,⟨⟨Z873,Z4701,Z873,Z873⟩,⟨Z2059,(R Z5429 u91 91),Z2059,Z2059⟩,⟨(R u121 Z2933 121),Z6364,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R Z4050 u15 15)⟩⟩,⟨⟨⟨Z35,(R Z4240 u87 87),Z35,Z35⟩,⟨Z1235,(R (R Z5006 u15 15) u114 114),Z1235,Z1235⟩,⟨Z2342,(R (R Z5666 u106 106) u114 114),Z2342,Z2342⟩,⟨Z3337,Z6689,Z3337,Z3337⟩⟩,⟨⟨(R Z330 u87 87),(R Z4400 u114 114),(R Z330 u87 87),(R Z330 u87 87)⟩,⟨Z1680,(R (R Z5151 u106 106) u114 114),Z1680,Z1680⟩,⟨Z2583,(R Z5827 u114 114),Z2583,Z2583⟩,⟨Z3595,Z7205,Z3595,Z3595⟩⟩,⟨⟨(R u78 Z629 78),(R Z4576 u106 106),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨Z1925,(R (R Z5313 u90 90) u91 91),Z1925,Z1925⟩,⟨(R u53 Z2763 53),Z6150,(R u53 Z2763 53),(R u53 Z2763 53)⟩,⟨Z3795,Z7683,Z3795,Z3795⟩⟩,⟨⟨(R (R Z966 u84 84) u87 87),(R (R Z4904 u15 15) u87 87),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨(R u57 Z2095 57),(R (R Z5472 u91 91) u106 106),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2954 57),Z6422,(R u57 Z2954 57),(R u57 Z2954 57)⟩,(R Z4085 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),(R (R Z4289 u90 90) u114 114),(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1353,(R Z5027 u15 15),Z1353,Z1353⟩,⟨(R u112 Z2388 112),Z5700,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3412,Z6796,Z3412,Z3412⟩⟩,⟨⟨(R u68 Z367 68),Z4480,(R u68 Z367 68),(R u68 Z367 68)⟩,⟨(R (R Z1764 u106 106) u114 114),Z5192,(R (R Z1764 u106 106) u114 114),(R (R Z1764 u106 106) u114 114)⟩,⟨Z2666,Z5958,Z2666,Z2666⟩,⟨Z3649,(R Z7428 u80 80),Z3649,Z3649⟩⟩,⟨⟨(R u78 Z695 78),Z4608,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1972,(R (R Z5353 u90 90) u106 106),Z1972,Z1972⟩,⟨(R u53 Z2822 53),Z6218,(R u53 Z2822 53),(R u53 Z2822 53)⟩,⟨Z3841,Z7789,Z3841,Z3841⟩⟩,⟨⟨(R u53 Z1043 53),(R (R Z4929 u15 15) u87 87),(R u53 Z1043 53),(R u53 Z1043 53)⟩,⟨Z2160,(R Z5505 u91 91),Z2160,Z2160⟩,⟨(R u121 Z3039 121),Z6471,(R u121 Z3039 121),(R u121 Z3039 121)⟩,(R Z4120 u15 15)⟩⟩,⟨⟨⟨(R u68 Z167 68),(R Z4316 u91 91),(R u68 Z167 68),(R u68 Z167 68)⟩,⟨Z1498,(R Z5059 u87 87),Z1498,Z1498⟩,⟨(R u112 Z2434 112),Z5749,(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3473,Z6949,Z3473,Z3473⟩⟩,⟨⟨(R u65 Z428 65),Z4512,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u4 Z1827 4),(R Z5231 u87 87),(R u4 Z1827 4),(R u4 Z1827 4)⟩,⟨(R u53 Z2728 53),Z6030,(R u53 Z2728 53),(R u53 Z2728 53)⟩,⟨Z3710,Z7498,Z3710,Z3710⟩⟩,⟨⟨(R Z753 u80 80),Z4648,(R Z753 u80 80),(R Z753 u80 80)⟩,⟨Z2005,(R Z5393 u90 90),Z2005,Z2005⟩,⟨(R Z2907 u128 128),(R Z6302 u80 80),(R Z2907 u128 128),(R Z2907 u128 128)⟩,Z3883⟩,⟨⟨Z1103,(R (R Z4952 u15 15) u91 91),Z1103,Z1103⟩,⟨Z2215,Z5541,Z2215,Z2215⟩,⟨(R u121 (R u117 Z3149 117) 121),Z6550,(R u121 (R u117 Z3149 117) 121),(R u121 (R u117 Z3149 117) 121)⟩,(R Z4166 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4213 u87 87) u106 106),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1153,(R Z4991 u15 15),Z1153,Z1153⟩,⟨Z2299,Z5579,Z2299,Z2299⟩,⟨Z3263,Z6630,Z3263,Z3263⟩⟩,⟨⟨(R u78 Z262 78),(R Z4368 u91 91),(R u78 Z262 78),(R u78 Z262 78)⟩,⟨Z1571,(R Z5109 u114 114),Z1571,Z1571⟩,⟨(R (R u112 (R Z2506 u80 80) 112) u128 128),Z5792,(R (R u112 (R Z2506 u80 80) 112) u128 128),(R (R u112 (R Z2506 u80 80) 112) u128 128)⟩,⟨Z3547,Z7112,Z3547,Z3547⟩⟩,⟨⟨(R u4 Z555 4),(R Z4556 u106 106),(R u4 Z555 4),(R u4 Z555 4)⟩,⟨(R u53 Z1885 53),(R (R Z5286 u87 87) u114 114),(R u53 Z1885 53),(R u53 Z1885 53)⟩,⟨(R u117 Z2751 117),(R Z6110 u80 80),(R u117 Z2751 117),(R u117 Z2751 117)⟩,⟨Z3763,Z7614,Z3763,Z3763⟩⟩,⟨⟨Z887,Z4706,Z887,Z887⟩,⟨(R u112 Z2065 112),(R Z5445 u91 91),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R u121 Z2937 121),Z6372,(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4060 u15 15) u90 90)⟩⟩,⟨⟨⟨(R u4 (R u1 Z39 1) 4),(R Z4250 u87 87),(R u4 (R u1 Z39 1) 4),(R u4 (R u1 Z39 1) 4)⟩,⟨(R u121 Z1279 121),(R Z5011 u15 15),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2347,(R Z5671 u106 106),Z2347,Z2347⟩,⟨Z3355,Z6704,Z3355,Z3355⟩⟩,⟨⟨(R u4 Z335 4),Z4408,(R u4 Z335 4),(R u4 Z335 4)⟩,⟨Z1706,(R Z5156 u106 106),Z1706,Z1706⟩,⟨Z2618,Z5834,Z2618,Z2618⟩,⟨Z3620,Z7251,Z3620,Z3620⟩⟩,⟨⟨(R u78 Z634 78),(R Z4585 u106 106),(R u78 Z634 78),(R u78 Z634 78)⟩,⟨Z1935,(R (R Z5325 u90 90) u91 91),Z1935,Z1935⟩,⟨(R u117 Z2787 117),Z6170,(R u117 Z2787 117),(R u117 Z2787 117)⟩,⟨Z3803,Z7743,Z3803,Z3803⟩⟩,⟨⟨(R u4 Z973 4),(R (R Z4915 u15 15) u114 114),(R u4 Z973 4),(R u4 Z973 4)⟩,⟨(R u121 Z2123 121),(R Z5480 u91 91),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z3010 57),Z6432,(R u57 Z3010 57),(R u57 Z3010 57)⟩,(R (R Z4097 u15 15) u114 114)⟩⟩,⟨⟨⟨(R u4 Z148 4),(R Z4294 u90 90),(R u4 Z148 4),(R u4 Z148 4)⟩,⟨(R Z1363 u28 28),(R Z5032 u15 15),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2401,Z5707,Z2401,Z2401⟩,⟨Z3420,Z6823,Z3420,Z3420⟩⟩,⟨⟨(R Z384 u80 80),(R Z4490 u114 114),(R Z384 u80 80),(R Z384 u80 80)⟩,⟨Z1787,(R (R Z5206 u87 87) u90 90),Z1787,Z1787⟩,⟨Z2679,Z5974,Z2679,Z2679⟩,⟨Z3675,(R Z7470 u80 80),Z3675,Z3675⟩⟩,⟨⟨(R (R u78 Z699 78) u80 80),Z4620,(R (R u78 Z699 78) u80 80),(R (R u78 Z699 78) u80 80)⟩,⟨Z1976,(R Z5362 u90 90),Z1976,Z1976⟩,⟨(R u117 Z2843 117),Z6238,(R u117 Z2843 117),(R u117 Z2843 117)⟩,⟨Z3866,Z7805,Z3866,Z3866⟩⟩,⟨⟨(R u117 Z1069 117),(R (R Z4935 u15 15) u87 87),(R u117 Z1069 117),(R u117 Z1069 117)⟩,⟨Z2190,Z5523,Z2190,Z2190⟩,⟨(R u124 (R u92 Z3093 92) 124),Z6477,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩,(R Z4128 u90 90)⟩⟩,⟨⟨⟨(R u1 Z176 1),(R (R Z4329 u91 91) u106 106),(R u1 Z176 1),(R u1 Z176 1)⟩,⟨Z1507,(R (R Z5078 u90 90) u106 106),Z1507,Z1507⟩,⟨Z2440,(R Z5756 u106 106),Z2440,Z2440⟩,⟨Z3489,Z6976,Z3489,Z3489⟩⟩,⟨⟨Z440,Z4524,Z440,Z440⟩,⟨(R u4 Z1834 4),(R Z5249 u87 87),(R u4 Z1834 4),(R u4 Z1834 4)⟩,⟨(R u53 Z2734 53),Z6050,(R u53 Z2734 53),(R u53 Z2734 53)⟩,⟨Z3716,Z7527,Z3716,Z3716⟩⟩,⟨⟨(R (R (R Z779 u14 14) u15 15) u32 32),(R Z4677 u114 114),(R (R (R Z779 u14 14) u15 15) u32 32),(R (R (R Z779 u14 14) u15 15) u32 32)⟩,⟨Z2024,(R (R Z5404 u90 90) u114 114),Z2024,Z2024⟩,⟨(R u57 Z2916 57),(R Z6322 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩,Z3888⟩,⟨⟨Z1114,(R (R Z4957 u15 15) u91 91),Z1114,Z1114⟩,⟨Z2233,(R Z5547 u106 106),Z2233,Z2233⟩,⟨(R u64 Z3174 64),Z6564,(R u64 Z3174 64),(R u64 Z3174 64)⟩,Z4172⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4224 u87 87),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1186,(R (R Z4996 u15 15) u114 114),Z1186,Z1186⟩,⟨Z2310,Z5586,Z2310,Z2310⟩,⟨(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),Z6640,(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64),(R u64 (R (R (R Z3289 u32 32) u48 48) u60 60) 64)⟩⟩,⟨⟨(R u78 Z274 78),Z4380,(R u78 Z274 78),(R u78 Z274 78)⟩,⟨Z1595,Z5127,Z1595,Z1595⟩,⟨(R u57 (R u53 Z2525 53) 57),(R Z5805 u114 114),(R u57 (R u53 Z2525 53) 57),(R u57 (R u53 Z2525 53) 57)⟩,⟨Z3570,Z7132,Z3570,Z3570⟩⟩,⟨⟨Z599,(R (R Z4565 u106 106) u114 114),Z599,Z599⟩,⟨(R u117 Z1903 117),(R Z5291 u87 87),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R u53 Z2755 53),Z6130,(R u53 Z2755 53),(R u53 Z2755 53)⟩,⟨Z3780,Z7627,Z3780,Z3780⟩⟩,⟨⟨(R (R Z915 u90 90) u114 114),Z4716,(R (R Z915 u90 90) u114 114),(R (R Z915 u90 90) u114 114)⟩,⟨(R u112 Z2071 112),(R Z5453 u91 91),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u121 Z2942 121),Z6390,(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R Z4073 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4260 u90 90),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1296,(R (R Z5016 u15 15) u106 106),Z1296,Z1296⟩,⟨Z2356,Z5678,Z2356,Z2356⟩,⟨Z3373,Z6728,Z3373,Z3373⟩⟩,⟨⟨(R u4 Z345 4),Z4418,(R u4 Z345 4),(R u4 Z345 4)⟩,⟨Z1726,Z5170,Z1726,Z1726⟩,⟨Z2634,(R Z5858 u114 114),Z2634,Z2634⟩,⟨Z3629,Z7281,Z3629,Z3629⟩⟩,⟨⟨Z641,Z4589,Z641,Z641⟩,⟨Z1943,(R Z5331 u90 90),Z1943,Z1943⟩,⟨(R u53 Z2808 53),Z6184,(R u53 Z2808 53),(R u53 Z2808 53)⟩,⟨Z3809,Z7756,Z3809,Z3809⟩⟩,⟨⟨(R u4 Z986 4),(R Z4920 u15 15),(R u4 Z986 4),(R u4 Z986 4)⟩,⟨(R Z2131 u106 106),(R Z5486 u91 91),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u57 Z3014 57),Z6453,(R u57 Z3014 57),(R u57 Z3014 57)⟩,(R Z4102 u15 15)⟩⟩,⟨⟨⟨(R u4 Z152 4),(R Z4305 u90 90),(R u4 Z152 4),(R u4 Z152 4)⟩,⟨Z1464,(R (R Z5045 u15 15) u114 114),Z1464,Z1464⟩,⟨Z2418,(R Z5715 u106 106),Z2418,Z2418⟩,⟨Z3427,Z6872,Z3427,Z3427⟩⟩,⟨⟨(R u1 Z398 1),Z4498,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1808,(R (R Z5218 u87 87) u91 91),Z1808,Z1808⟩,⟨(R u124 Z2700 124),Z5994,(R u124 Z2700 124),(R u124 Z2700 124)⟩,⟨Z3684,(R Z7479 u80 80),Z3684,Z3684⟩⟩,⟨⟨(R (R u78 Z704 78) u80 80),Z4629,(R (R u78 Z704 78) u80 80),(R (R u78 Z704 78) u80 80)⟩,⟨Z1985,(R Z5372 u90 90),Z1985,Z1985⟩,⟨Z2865,Z6258,Z2865,Z2865⟩,⟨Z3875,Z7823,Z3875,Z3875⟩⟩,⟨⟨Z1088,(R (R Z4940 u15 15) u90 90),Z1088,Z1088⟩,⟨Z2195,Z5528,Z2195,Z2195⟩,⟨Z3105,Z6533,Z3105,Z3105⟩,Z4142⟩⟩,⟨⟨⟨(R u1 Z187 1),(R Z4340 u91 91),(R u1 Z187 1),(R u1 Z187 1)⟩,⟨(R (R Z1524 u14 14) u32 32),(R Z5084 u90 90),(R (R Z1524 u14 14) u32 32),(R (R Z1524 u14 14) u32 32)⟩,⟨Z2446,(R (R Z5762 u106 106) u114 114),Z2446,Z2446⟩,⟨Z3496,Z6999,Z3496,Z3496⟩⟩,⟨⟨(R Z462 u14 14),Z4533,(R Z462 u14 14),(R Z462 u14 14)⟩,⟨(R u68 Z1848 68),(R Z5257 u87 87),(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u117 Z2738 117),Z6069,(R u117 Z2738 117),(R u117 Z2738 117)⟩,⟨Z3726,Z7569,Z3726,Z3726⟩⟩,⟨⟨(R (R (R Z784 u14 14) u32 32) u48 48),(R Z4686 u114 114),(R (R (R Z784 u14 14) u32 32) u48 48),(R (R (R Z784 u14 14) u32 32) u48 48)⟩,⟨Z2028,(R Z5413 u90 90),Z2028,Z2028⟩,⟨(R u57 Z2922 57),(R Z6334 u80 80),(R u57 Z2922 57),(R u57 Z2922 57)⟩,(R Z3906 u87 87)⟩,⟨⟨Z1123,(R (R Z4964 u15 15) u91 91),Z1123,Z1123⟩,⟨Z2239,Z5555,Z2239,Z2239⟩,⟨(R Z3207 u128 128),Z6578,(R Z3207 u128 128),(R Z3207 u128 128)⟩,Z4185⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R (R Z4194 u87 87) u91 91),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1128,(R Z4970 u15 15),Z1128,Z1128⟩,⟨Z2246,Z5562,Z2246,Z2246⟩,⟨Z3237,Z6602,Z3237,Z3237⟩⟩,⟨⟨(R u65 Z214 65),(R Z4352 u91 91),(R u65 Z214 65),(R u65 Z214 65)⟩,⟨(R u96 (R u78 Z1540 78) 96),(R Z5097 u91 91),(R u96 (R u78 Z1540 78) 96),(R u96 (R u78 Z1540 78) 96)⟩,⟨(R u112 Z2485 112),(R (R Z5777 u106 106) u114 114),(R u112 Z2485 112),(R u112 Z2485 112)⟩,⟨Z3530,Z7013,Z3530,Z3530⟩⟩,⟨⟨Z532,Z4546,Z532,Z532⟩,⟨(R u68 Z1859 68),(R (R Z5268 u87 87) u106 106),(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨(R u117 Z2743 117),Z6078,(R u117 Z2743 117),(R u117 Z2743 117)⟩,⟨Z3735,Z7597,Z3735,Z3735⟩⟩,⟨⟨Z833,Z4693,Z833,Z833⟩,⟨(R Z2052 u48 48),(R Z5423 u91 91),(R Z2052 u48 48),(R Z2052 u48 48)⟩,⟨(R u121 Z2930 121),Z6353,(R u121 Z2930 121),(R u121 Z2930 121)⟩,Z3954⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4235 u87 87),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1224,(R (R Z5002 u15 15) u106 106),Z1224,Z1224⟩,⟨Z2320,Z5662,Z2320,Z2320⟩,⟨Z3327,Z6666,Z3327,Z3327⟩⟩,⟨⟨Z316,Z4392,Z316,Z316⟩,⟨(R u96 (R u92 Z1643 92) 96),(R Z5142 u114 114),(R u96 (R u92 Z1643 92) 96),(R u96 (R u92 Z1643 92) 96)⟩,⟨Z2576,Z5816,Z2576,Z2576⟩,⟨Z3591,Z7146,Z3591,Z3591⟩⟩,⟨⟨(R u78 Z626 78),(R Z4572 u106 106),(R u78 Z626 78),(R u78 Z626 78)⟩,⟨(R u117 Z1914 117),(R Z5308 u87 87),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u53 Z2760 53),Z6142,(R u53 Z2760 53),(R u53 Z2760 53)⟩,⟨Z3787,Z7667,Z3787,Z3787⟩⟩,⟨⟨Z940,Z4730,Z940,Z940⟩,⟨Z2083,(R (R Z5465 u91 91) u106 106),Z2083,Z2083⟩,⟨(R u57 Z2951 57),Z6414,(R u57 Z2951 57),(R u57 Z2951 57)⟩,(R Z4080 u15 15)⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),(R Z4280 u90 90),(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨(R Z1312 u28 28),(R (R Z5023 u15 15) u114 114),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2382,Z5686,Z2382,Z2382⟩,⟨Z3384,(R Z6781 u80 80),Z3384,Z3384⟩⟩,⟨⟨(R u4 Z353 4),(R Z4474 u106 106),(R u4 Z353 4),(R u4 Z353 4)⟩,⟨(R Z1760 u106 106),(R Z5182 u114 114),(R Z1760 u106 106),(R Z1760 u106 106)⟩,⟨Z2662,Z5871,Z2662,Z2662⟩,⟨Z3644,(R Z7398 u80 80),Z3644,Z3644⟩⟩,⟨⟨(R u78 Z686 78),Z4602,(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1949,(R Z5338 u90 90),Z1949,Z1949⟩,⟨(R u53 Z2819 53),Z6206,(R u53 Z2819 53),(R u53 Z2819 53)⟩,⟨Z3837,Z7778,Z3837,Z3837⟩⟩,⟨⟨(R u53 Z1032 53),(R (R Z4926 u15 15) u87 87),(R u53 Z1032 53),(R u53 Z1032 53)⟩,⟨Z2151,(R (R Z5498 u91 91) u114 114),Z2151,Z2151⟩,⟨(R u124 (R u121 Z3028 121) 124),Z6468,(R u124 (R u121 Z3028 121) 124),(R u124 (R u121 Z3028 121) 124)⟩,(R Z4114 u15 15)⟩⟩,⟨⟨⟨(R u68 Z160 68),(R Z4311 u90 90),(R u68 Z160 68),(R u68 Z160 68)⟩,⟨Z1495,(R Z5053 u15 15),Z1495,Z1495⟩,⟨(R u112 Z2431 112),(R Z5741 u114 114),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3469,(R Z6942 u80 80),Z3469,Z3469⟩⟩,⟨⟨(R u65 Z422 65),Z4509,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1818,(R Z5226 u87 87),Z1818,Z1818⟩,⟨(R u53 Z2725 53),Z6010,(R u53 Z2725 53),(R u53 Z2725 53)⟩,⟨Z3692,Z7493,Z3692,Z3692⟩⟩,⟨⟨Z749,Z4642,Z749,Z749⟩,⟨Z2001,(R Z5386 u90 90),Z2001,Z2001⟩,⟨Z2898,Z6286,Z2898,Z2898⟩,Z3880⟩,⟨⟨Z1099,(R (R Z4948 u15 15) u90 90),Z1099,Z1099⟩,⟨Z2209,Z5537,Z2209,Z2209⟩,⟨(R u121 (R u117 Z3136 117) 121),Z6542,(R u121 (R u117 Z3136 117) 121),(R u121 (R u117 Z3136 117) 121)⟩,Z4156⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4206 u87 87),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1141,(R Z4975 u15 15),Z1141,Z1141⟩,⟨(R u124 (R u112 Z2285 112) 124),(R Z5575 u114 114),(R u124 (R u112 Z2285 112) 124),(R u124 (R u112 Z2285 112) 124)⟩,⟨(R Z3259 u128 128),Z6614,(R Z3259 u128 128),(R Z3259 u128 128)⟩⟩,⟨⟨(R Z250 u14 14),(R Z4362 u91 91),(R Z250 u14 14),(R Z250 u14 14)⟩,⟨Z1564,(R Z5105 u106 106),Z1564,Z1564⟩,⟨(R (R u112 (R Z2503 u80 80) 112) u128 128),(R Z5784 u106 106),(R (R u112 (R Z2503 u80 80) 112) u128 128),(R (R u112 (R Z2503 u80 80) 112) u128 128)⟩,⟨Z3539,Z7082,Z3539,Z3539⟩⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z4551,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨Z1871,(R (R Z5276 u87 87) u106 106),Z1871,Z1871⟩,⟨(R u117 Z2748 117),Z6094,(R u117 Z2748 117),(R u117 Z2748 117)⟩,⟨Z3741,Z7606,Z3741,Z3741⟩⟩,⟨⟨Z879,Z4702,Z879,Z879⟩,⟨(R u112 Z2061 112),(R Z5430 u91 91),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u121 Z2934 121),Z6366,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4054 u15 15) u87 87)⟩⟩,⟨⟨⟨(R u4 (R u1 Z36 1) 4),(R Z4245 u87 87),(R u4 (R u1 Z36 1) 4),(R u4 (R u1 Z36 1) 4)⟩,⟨(R u57 Z1239 57),(R Z5007 u15 15),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2344,(R Z5667 u106 106),Z2344,Z2344⟩,⟨Z3341,Z6690,Z3341,Z3341⟩⟩,⟨⟨(R Z332 u87 87),Z4402,(R Z332 u87 87),(R Z332 u87 87)⟩,⟨(R u65 Z1689 65),(R Z5152 u106 106),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2584,Z5830,Z2584,Z2584⟩,⟨Z3596,Z7219,Z3596,Z3596⟩⟩,⟨⟨(R u78 Z631 78),(R Z4581 u106 106),(R u78 Z631 78),(R u78 Z631 78)⟩,⟨Z1929,(R (R Z5318 u90 90) u91 91),Z1929,Z1929⟩,⟨(R u117 Z2781 117),Z6154,(R u117 Z2781 117),(R u117 Z2781 117)⟩,⟨Z3799,Z7685,Z3799,Z3799⟩⟩,⟨⟨(R (R Z967 u84 84) u91 91),(R (R Z4905 u15 15) u90 90),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u57 Z2100 57),(R Z5476 u91 91),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2955 57),Z6424,(R u57 Z2955 57),(R u57 Z2955 57)⟩,(R Z4086 u15 15)⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),(R (R Z4290 u90 90) u114 114),(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1355,(R Z5028 u15 15),Z1355,Z1355⟩,⟨(R u112 (R u78 Z2389 78) 112),Z5701,(R u112 (R u78 Z2389 78) 112),(R u112 (R u78 Z2389 78) 112)⟩,⟨Z3413,Z6808,Z3413,Z3413⟩⟩,⟨⟨(R u68 Z372 68),Z4481,(R u68 Z372 68),(R u68 Z372 68)⟩,⟨Z1765,(R (R Z5194 u87 87) u90 90),Z1765,Z1765⟩,⟨Z2667,Z5962,Z2667,Z2667⟩,⟨Z3651,(R Z7432 u80 80),Z3651,Z3651⟩⟩,⟨⟨(R u78 Z696 78),Z4613,(R u78 Z696 78),(R u78 Z696 78)⟩,⟨Z1973,(R Z5354 u90 90),Z1973,Z1973⟩,⟨(R u117 Z2833 117),Z6222,(R u117 Z2833 117),(R u117 Z2833 117)⟩,⟨Z3854,Z7797,Z3854,Z3854⟩⟩,⟨⟨(R u117 Z1056 117),(R (R (R Z4931 u15 15) u87 87) u114 114),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z2161,(R Z5508 u91 91),Z2161,Z2161⟩,⟨(R u124 Z3086 124),Z6472,(R u124 Z3086 124),(R u124 Z3086 124)⟩,(R Z4122 u87 87)⟩⟩,⟨⟨⟨(R u68 Z170 68),(R Z4322 u91 91),(R u68 Z170 68),(R u68 Z170 68)⟩,⟨Z1499,(R Z5065 u87 87),Z1499,Z1499⟩,⟨(R u112 Z2435 112),Z5752,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3475,Z6953,Z3475,Z3475⟩⟩,⟨⟨(R u65 Z430 65),(R Z4513 u106 106),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u4 Z1828 4),(R Z5233 u87 87),(R u4 Z1828 4),(R u4 Z1828 4)⟩,⟨(R u53 Z2729 53),Z6036,(R u53 Z2729 53),(R u53 Z2729 53)⟩,⟨Z3712,Z7506,Z3712,Z3712⟩⟩,⟨⟨(R Z754 u80 80),(R Z4673 u114 114),(R Z754 u80 80),(R Z754 u80 80)⟩,⟨Z2008,(R Z5395 u90 90),Z2008,Z2008⟩,⟨(R Z2909 u128 128),(R Z6310 u80 80),(R Z2909 u128 128),(R Z2909 u128 128)⟩,Z3884⟩,⟨⟨Z1104,(R (R Z4954 u15 15) u91 91),Z1104,Z1104⟩,⟨Z2220,(R Z5542 u106 106),Z2220,Z2220⟩,⟨Z3158,Z6552,Z3158,Z3158⟩,(R Z4168 u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4214 u87 87) u106 106),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1155,(R (R Z4992 u15 15) u106 106),Z1155,Z1155⟩,⟨Z2300,Z5580,Z2300,Z2300⟩,⟨(R u64 Z3266 64),Z6634,(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩,⟨⟨(R u78 Z268 78),Z4374,(R u78 Z268 78),(R u78 Z268 78)⟩,⟨(R u96 Z1582 96),Z5110,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R u57 (R u53 Z2512 53) 57),Z5794,(R u57 (R u53 Z2512 53) 57),(R u57 (R u53 Z2512 53) 57)⟩,⟨Z3563,Z7116,Z3563,Z3563⟩⟩,⟨⟨(R u4 Z557 4),(R Z4557 u106 106),(R u4 Z557 4),(R u4 Z557 4)⟩,⟨(R u53 Z1888 53),(R Z5287 u87 87),(R u53 Z1888 53),(R u53 Z1888 53)⟩,⟨(R u117 Z2752 117),Z6114,(R u117 Z2752 117),(R u117 Z2752 117)⟩,⟨Z3775,Z7615,Z3775,Z3775⟩⟩,⟨⟨Z888,Z4708,Z888,Z888⟩,⟨Z2066,(R Z5446 u91 91),Z2066,Z2066⟩,⟨(R u121 Z2938 121),Z6374,(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4062 u15 15) u91 91)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),(R Z4252 u87 87),(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u121 Z1280 121),(R (R Z5012 u15 15) u106 106),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2348,Z5672,Z2348,Z2348⟩,⟨Z3357,Z6722,Z3357,Z3357⟩⟩,⟨⟨(R u4 Z339 4),Z4413,(R u4 Z339 4),(R u4 Z339 4)⟩,⟨Z1712,(R Z5159 u114 114),Z1712,Z1712⟩,⟨Z2621,Z5837,Z2621,Z2621⟩,⟨Z3621,Z7261,Z3621,Z3621⟩⟩,⟨⟨(R u78 Z635 78),(R Z4586 u106 106),(R u78 Z635 78),(R u78 Z635 78)⟩,⟨Z1937,(R (R Z5326 u90 90) u91 91),Z1937,Z1937⟩,⟨(R u117 Z2788 117),(R Z6174 u80 80),(R u117 Z2788 117),(R u117 Z2788 117)⟩,⟨Z3805,Z7744,Z3805,Z3805⟩⟩,⟨⟨(R u4 Z976 4),(R Z4916 u15 15),(R u4 Z976 4),(R u4 Z976 4)⟩,⟨(R u121 Z2125 121),(R (R Z5482 u91 91) u114 114),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z3011 57),Z6436,(R u57 Z3011 57),(R u57 Z3011 57)⟩,(R (R Z4098 u15 15) u114 114)⟩⟩,⟨⟨⟨(R u4 Z149 4),(R Z4296 u90 90),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨Z1367,(R Z5034 u15 15),Z1367,Z1367⟩,⟨Z2412,(R Z5709 u106 106),Z2412,Z2412⟩,⟨Z3422,Z6827,Z3422,Z3422⟩⟩,⟨⟨Z387,Z4493,Z387,Z387⟩,⟨Z1788,(R (R Z5207 u87 87) u90 90),Z1788,Z1788⟩,⟨(R Z2691 u60 60),Z5978,(R Z2691 u60 60),(R Z2691 u60 60)⟩,⟨Z3677,(R Z7471 u80 80),Z3677,Z3677⟩⟩,⟨⟨(R (R u78 Z700 78) u80 80),(R Z4625 u114 114),(R (R u78 Z700 78) u80 80),(R (R u78 Z700 78) u80 80)⟩,⟨Z1977,(R (R Z5363 u90 90) u106 106),Z1977,Z1977⟩,⟨(R u117 Z2844 117),Z6242,(R u117 Z2844 117),(R u117 Z2844 117)⟩,⟨Z3868,Z7806,Z3868,Z3868⟩⟩,⟨⟨Z1076,(R (R Z4936 u15 15) u87 87),Z1076,Z1076⟩,⟨Z2191,Z5524,Z2191,Z2191⟩,⟨(R u124 (R u92 Z3094 92) 124),Z6478,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩,(R Z4130 u91 91)⟩⟩,⟨⟨⟨(R u1 Z180 1),(R (R Z4330 u91 91) u106 106),(R u1 Z180 1),(R u1 Z180 1)⟩,⟨Z1509,(R Z5079 u90 90),Z1509,Z1509⟩,⟨Z2441,(R Z5757 u106 106),Z2441,Z2441⟩,⟨Z3491,Z6978,Z3491,Z3491⟩⟩,⟨⟨Z450,(R Z4529 u114 114),Z450,Z450⟩,⟨(R u4 Z1836 4),(R Z5250 u87 87),(R u4 Z1836 4),(R u4 Z1836 4)⟩,⟨(R u53 Z2735 53),Z6054,(R u53 Z2735 53),(R u53 Z2735 53)⟩,⟨Z3719,Z7533,Z3719,Z3719⟩⟩,⟨⟨(R (R (R Z780 u14 14) u15 15) u48 48),(R Z4678 u114 114),(R (R (R Z780 u14 14) u15 15) u48 48),(R (R (R Z780 u14 14) u15 15) u48 48)⟩,⟨Z2025,(R (R Z5406 u90 90) u114 114),Z2025,Z2025⟩,⟨(R u57 Z2919 57),(R Z6325 u80 80),(R u57 Z2919 57),(R u57 Z2919 57)⟩,Z3889⟩,⟨⟨Z1115,(R (R Z4958 u15 15) u91 91),Z1115,Z1115⟩,⟨Z2236,(R Z5549 u106 106),Z2236,Z2236⟩,⟨Z3183,Z6570,Z3183,Z3183⟩,Z4174⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4230 u87 87) u114 114),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1207 u32 32),(R Z4997 u15 15),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2313,(R Z5653 u106 106),Z2313,Z2313⟩,⟨Z3317,Z6642,Z3317,Z3317⟩⟩,⟨⟨Z277,(R Z4382 u106 106),Z277,Z277⟩,⟨(R (R Z1605 u87 87) u91 91),Z5129,(R (R Z1605 u87 87) u91 91),(R (R Z1605 u87 87) u91 91)⟩,⟨(R u121 (R u117 Z2544 117) 121),(R Z5806 u114 114),(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3574,Z7133,Z3574,Z3574⟩⟩,⟨⟨Z618,(R (R Z4566 u106 106) u114 114),Z618,Z618⟩,⟨(R u117 Z1905 117),(R (R Z5298 u87 87) u114 114),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨(R u53 Z2756 53),Z6132,(R u53 Z2756 53),(R u53 Z2756 53)⟩,⟨Z3782,Z7648,Z3782,Z3782⟩⟩,⟨⟨(R (R (R Z916 u84 84) u90 90) u114 114),Z4718,(R (R (R Z916 u84 84) u90 90) u114 114),(R (R (R Z916 u84 84) u90 90) u114 114)⟩,⟨Z2072,(R (R Z5454 u91 91) u106 106),Z2072,Z2072⟩,⟨(R u121 Z2943 121),Z6394,(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R Z4074 u15 15)⟩⟩,⟨⟨⟨Z88,(R Z4266 u90 90),Z88,Z88⟩,⟨Z1305,(R (R Z5017 u15 15) u106 106),Z1305,Z1305⟩,⟨Z2365,Z5679,Z2365,Z2365⟩,⟨Z3375,(R Z6733 u80 80),Z3375,Z3375⟩⟩,⟨⟨(R u4 Z346 4),Z4420,(R u4 Z346 4),(R u4 Z346 4)⟩,⟨Z1729,Z5171,Z1729,Z1729⟩,⟨Z2635,(R Z5859 u114 114),Z2635,Z2635⟩,⟨Z3633,Z7287,Z3633,Z3633⟩⟩,⟨⟨Z651,Z4592,Z651,Z651⟩,⟨Z1945,(R Z5332 u90 90),Z1945,Z1945⟩,⟨(R u53 Z2809 53),Z6186,(R u53 Z2809 53),(R u53 Z2809 53)⟩,⟨Z3823,Z7759,Z3823,Z3823⟩⟩,⟨⟨(R u4 Z989 4),(R (R (R Z4921 u15 15) u87 87) u90 90),(R u4 Z989 4),(R u4 Z989 4)⟩,⟨Z2141,(R Z5487 u91 91),Z2141,Z2141⟩,⟨(R u57 Z3015 57),Z6454,(R u57 Z3015 57),(R u57 Z3015 57)⟩,(R Z4104 u15 15)⟩⟩,⟨⟨⟨(R u4 Z153 4),(R Z4306 u90 90),(R u4 Z153 4),(R u4 Z153 4)⟩,⟨Z1469,(R (R Z5046 u15 15) u114 114),Z1469,Z1469⟩,⟨(R (R Z2426 u15 15) u48 48),Z5721,(R (R Z2426 u15 15) u48 48),(R (R Z2426 u15 15) u48 48)⟩,⟨Z3430,Z6895,Z3430,Z3430⟩⟩,⟨⟨(R u1 Z401 1),Z4500,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1813,(R (R Z5220 u87 87) u91 91),Z1813,Z1813⟩,⟨(R u124 Z2709 124),Z5998,(R u124 Z2709 124),(R u124 Z2709 124)⟩,⟨Z3686,(R Z7483 u80 80),Z3686,Z3686⟩⟩,⟨⟨Z745,Z4632,Z745,Z745⟩,⟨Z1986,(R (R Z5374 u90 90) u106 106),Z1986,Z1986⟩,⟨(R u64 Z2876 64),Z6262,(R u64 Z2876 64),(R u64 Z2876 64)⟩,⟨Z3876,Z7827,Z3876,Z3876⟩⟩,⟨⟨Z1090,(R (R Z4941 u15 15) u90 90),Z1090,Z1090⟩,⟨Z2196,Z5530,Z2196,Z2196⟩,⟨(R u57 (R u53 Z3110 53) 57),Z6534,(R u57 (R u53 Z3110 53) 57),(R u57 (R u53 Z3110 53) 57)⟩,Z4144⟩⟩,⟨⟨⟨(R u65 Z202 65),(R (R Z4345 u91 91) u114 114),(R u65 Z202 65),(R u65 Z202 65)⟩,⟨(R u96 Z1528 96),(R Z5087 u90 90),(R u96 Z1528 96),(R u96 Z1528 96)⟩,⟨Z2447,(R Z5764 u106 106),Z2447,Z2447⟩,⟨Z3500,Z7001,Z3500,Z3500⟩⟩,⟨⟨(R (R (R Z490 u76 76) u90 90) u106 106),Z4536,(R (R (R Z490 u76 76) u90 90) u106 106),(R (R (R Z490 u76 76) u90 90) u106 106)⟩,⟨(R u68 Z1851 68),(R (R Z5258 u87 87) u106 106),(R u68 Z1851 68),(R u68 Z1851 68)⟩,⟨(R u117 Z2739 117),Z6070,(R u117 Z2739 117),(R u117 Z2739 117)⟩,⟨Z3727,Z7574,Z3727,Z3727⟩⟩,⟨⟨(R u1 Z814 1),(R Z4688 u114 114),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z2029,(R Z5414 u90 90),Z2029,Z2029⟩,⟨(R u57 Z2926 57),(R Z6338 u80 80),(R u57 Z2926 57),(R u57 Z2926 57)⟩,(R Z3914 u91 91)⟩,⟨⟨Z1124,(R (R Z4965 u15 15) u91 91),Z1124,Z1124⟩,⟨Z2240,Z5557,Z2240,Z2240⟩,⟨(R Z3208 u128 128),Z6582,(R Z3208 u128 128),(R Z3208 u128 128)⟩,Z4186⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26126 ok26126)
