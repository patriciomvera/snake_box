import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit012347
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
def fstPort (b : Bool) : Nat := if b then 0 else 42
def sndPort (b : Bool) : Nat := if b then 48 else 44
def common (b : Bool) : List Nat := if b then [16,32] else [40,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [10,34,43,58]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [12,36,45,60]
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
    (degree : ∀ p ∈ [0,42,44,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012347
namespace Q7.Orbit012347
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

end Q7.Orbit012347
namespace Cert012347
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
end Cert012347
namespace Cert012347
open Q7.Orbit012347
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,42,44,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,31,35,37,38,41,47,55,59,61,62]
  else [3,5,6,9,15,17,18,20,23,24,27,29,30,33,39,51,53,54,57,63]
def which (s t x : Nat) := if x = 16 ∨ x = 40 then s else t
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
end Cert012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 42 44 48 = [0,1,2,3,4,7] := by decide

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
end Q7.Orbit012347
namespace Q7.Orbit012347
open Cert012347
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,42,44,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012347
open Q7.Orbit012347 Cert012347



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
private def s10255 : Store4 := (node (node (node (node (node (lf 1597573) (lf 134706416615636) (lf 112155286831162) (lf 1597573)) (node (lf 1351139265060642858) (lf 3440975) (lf 113258020143182) (lf 1351139265060642858)) (node (lf 12249124504285802504266) (lf 13087260736) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1007691) (lf 8053424168) (lf 1007691) (lf 1007691))) (node (node (lf 11476787339) (lf 14020102025499227619420) (lf 954873077803057216) (lf 11476787339)) (node (lf 1515685) (lf 3408249) (lf 8456732792) (lf 1515685)) (node (lf 6510223439) (lf 1008893184392396830) (lf 6510223439) (lf 6510223439)) (node (lf 1843297) (lf 113254932676652) (lf 1843297) (lf 1843297))) (node (node (lf 1237139) (lf 70927023743041) (lf 1008922871206674496) (lf 1237139)) (node (lf 34638576148511) (lf 107212987236382) (lf 8707718983484380266544) (lf 34638576148511)) (node (lf 1728659) (lf 1080950779504230430) (lf 1728659) (lf 1728659)) (node (lf 66527500509225) (lf 123153356161068) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 1302559) (lf 3473695) (lf 918844283602698312) (lf 1302559)) (node (lf 125908377247941) (lf 1008913530592428078) (lf 125908377247941) (lf 125908377247941)) (node (lf 1777753) (lf 8855446048566051340318) (lf 1777753) (lf 1777753)) (node (lf 132507191861423) (lf 1008906378532044854) (lf 132507191861423) (lf 132507191861423)))) (node (node (node (lf 7158066364012550996100) (lf 135805928259766) (lf 131948912050234) (lf 7158066364012550996100)) (node (lf 35737416622125) (lf 3473749) (lf 1008922872817385556) (lf 35737416622125)) (node (lf 100948774286038799349235726) (lf 1008919579315667022) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 137453853360330) (lf 123151745286184) (lf 137453853360330) (lf 137453853360330))) (node (node (lf 13691338884) (lf 115457138711704186634616894) (lf 109959484866624) (lf 13691338884)) (node (lf 66524279136297) (lf 3375485) (lf 1153018270220419092) (lf 66524279136297)) (node (lf 62128917192777) (lf 819741997492781086) (lf 62128917192777) (lf 62128917192777)) (node (lf 1925349) (lf 8053588012) (lf 1925349) (lf 1925349))) (node (node (lf 10671546515) (lf 70926889590849) (lf 116556688949312) (lf 10671546515)) (node (lf 69823216672815) (lf 918841536971112478) (lf 9445588750832151019576) (lf 69823216672815)) (node (lf 134154915848402) (lf 900806795214782494) (lf 134154915848402) (lf 134154915848402)) (node (lf 1941613) (lf 8456699948) (lf 1941613) (lf 1941613))) (node (node (lf 532511) (lf 3375425) (lf 7822347340931912024140) (lf 532511)) (node (lf 5302198343) (lf 123158389325882) (lf 5302198343) (lf 5302198343)) (node (lf 6510288969) (lf 1080950780041494558) (lf 6510288969) (lf 6510288969)) (node (lf 111225898279995991730552880) (lf 1008906378532094006) (lf 111225898279995991730552880) (lf 111225898279995991730552880)))) (node (node (node (lf 9597689991) (lf 113643749955258445145505848) (lf 112158642372666) (lf 9597689991)) (node (lf 4362477613) (lf 3490139) (lf 116556689277012) (lf 4362477613)) (node (lf 1712209) (lf 123158389522528) (lf 1712209) (lf 1712209)) (node (lf 8389369941) (lf 112158642372648) (lf 8389369941) (lf 8389369941))) (node (node (lf 96217938911367) (lf 70927023841401) (lf 1008918473160097856) (lf 96217938911367)) (node (lf 1564735) (lf 3506557) (lf 9002803831672416895012) (lf 1564735)) (node (lf 123709085573321) (lf 86865714036766) (lf 123709085573321) (lf 123709085573321)) (node (lf 1990851) (lf 954873077803057196) (lf 1990851) (lf 1990851))) (node (node (lf 12416376969) (lf 70926621089857) (lf 123153758814272) (lf 12416376969)) (node (lf 12819284126) (lf 1080971123556745246) (lf 12819284126) (lf 12819284126)) (node (lf 581655) (lf 918821193858514974) (lf 581655) (lf 581655)) (node (lf 131957302051020) (lf 95665833639982) (lf 131957302051020) (lf 131957302051020))) (node (node (lf 1400995) (lf 3375433) (lf 954875279644983372) (lf 1400995)) (node (lf 99135164195684672269221896) (lf 112163272884288) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 14564368585) (lf 95660598984744) (lf 14564368585) (lf 14564368585)) (node (lf 9445818464107210014928) (lf 7822338321638029361206) (lf 9445818464107210014928) (lf 9445818464107210014928)))) (node (node (node (lf 13490004101) (lf 8523833403) (lf 123153758814266) (lf 13490004101)) (node (lf 16107577518) (lf 3514795) (lf 123153624793184) (lf 16107577518)) (node (lf 53331750412361) (lf 86865713889310) (lf 53331750412361) (lf 53331750412361)) (node (lf 1040479) (lf 4295442476) (lf 1040479) (lf 1040479))) (node (node (lf 3288457225) (lf 70927023808625) (lf 954876376337989696) (lf 3288457225)) (node (lf 69823350956091) (lf 3441023) (lf 9002803834970951778346) (lf 69823350956091)) (node (lf 132506252353737) (lf 900806791725056030) (lf 132506252353737) (lf 132506252353737)) (node (lf 16443547845) (lf 109959619084332) (lf 16443547845) (lf 16443547845))) (node (node (lf 118759605059720) (lf 2105568) (lf 8322482240) (lf 118759605059720)) (node (lf 1663171) (lf 107212987940894) (lf 1663171) (lf 1663171)) (node (lf 1777815) (lf 8265096195010743402526) (lf 1777815) (lf 1777815)) (node (lf 69826572574767) (lf 1008901982096457774) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 26941055131685) (lf 3391821) (lf 112158642733132) (lf 26941055131685)) (node (lf 5302231115) (lf 123158389325888) (lf 5302231115) (lf 5302231115)) (node (lf 1777865) (lf 109955994976296) (lf 1777865) (lf 1777865)) (node (lf 2007157) (lf 1008906380142968886) (lf 2007157) (lf 2007157))))) (node (node (node (node (lf 1597575) (lf 8523817079) (lf 113254932676666) (lf 1597575)) (node (lf 105015240155279) (lf 3457359) (lf 113258154360910) (lf 105015240155279)) (node (lf 130306155323589) (lf 1008916280780783688) (lf 130306155323589) (lf 130306155323589)) (node (lf 614427) (lf 8321859624) (lf 614427) (lf 614427))) (node (node (lf 13624500363) (lf 14020102025499227553884) (lf 1008916274136809536) (lf 13624500363)) (node (lf 2007225) (lf 3424633) (lf 1062946276331118640) (lf 2007225)) (node (lf 7583965263) (lf 86869472018462) (lf 7583965263) (lf 7583965263)) (node (lf 106390194929471084095537232) (lf 116553870213164) (lf 106390194929471084095537232) (lf 106390194929471084095537232))) (node (node (lf 1302679) (lf 70927023611969) (lf 1080980466318344256) (lf 1302679)) (node (lf 69823216705591) (lf 107212987383838) (lf 9445615768031868780592) (lf 69823216705591)) (node (lf 64327135043605) (lf 86869472182302) (lf 64327135043605) (lf 64327135043605)) (node (lf 1080992019110461640) (lf 123153624596524) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 86441664369572064459407374) (lf 3490079) (lf 109959485259848) (lf 86441664369572064459407374)) (node (lf 7822338331541218279556) (lf 107214598045750) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 6510288981) (lf 1008893186003435550) (lf 6510288981) (lf 6510288981)) (node (lf 1080995317913796814) (lf 100064014319670) (lf 1080995317913796814) (lf 1080995317913796814)))) (node (node (node (lf 1122437) (lf 113643749955258445950943320) (lf 8053588026) (lf 1122437)) (node (lf 62125695688749) (lf 3424599) (lf 1008922873220038740) (lf 62125695688749)) (node (lf 100949364644900102929465358) (lf 1008922875703066708) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 6510321749) (lf 131948912050216) (lf 6510321749) (lf 6510321749))) (node (node (lf 1171471) (lf 115457138711704186097745982) (lf 109959619084352) (lf 1171471)) (node (lf 66524816023593) (lf 3391869) (lf 7010528450110397169700) (lf 66524816023593)) (node (lf 6510223433) (lf 819741997895434270) (lf 6510223433) (lf 6510223433)) (node (lf 1876163) (lf 8322023468) (lf 1876163) (lf 1876163))) (node (node (lf 12282159251) (lf 70926889525345) (lf 1080987063388209216) (lf 12282159251)) (node (lf 69823216672799) (lf 927848736225869854) (lf 8707746012778725933118) (lf 69823216672799)) (node (lf 134154714497220) (lf 7822338308443889827870) (lf 134154714497220) (lf 134154714497220)) (node (lf 68727060930637) (lf 95661807058990) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 794655) (lf 3440961) (lf 8265096220299510841420) (lf 794655)) (node (lf 13893181639) (lf 13087211578) (lf 13893181639) (lf 13893181639)) (node (lf 8120967257) (lf 1080950780444147742) (lf 8120967257) (lf 8120967257)) (node (lf 111225898279994892218925104) (lf 1080963973643763766) (lf 111225898279994892218925104) (lf 111225898279994892218925104)))) (node (node (node (lf 1122313) (lf 113643749955257345633878072) (lf 1008922871206674490) (lf 1122313)) (node (lf 62126769446957) (lf 3375457) (lf 1080987063925211232) (lf 62126769446957)) (node (lf 44535523156041) (lf 123158389571680) (lf 44535523156041) (lf 44535523156041)) (node (lf 8389369933) (lf 123153624596520) (lf 8389369933) (lf 8389369933))) (node (node (lf 113811198828687) (lf 70927023841393) (lf 112158239719488) (lf 113811198828687)) (node (lf 35738356244535) (lf 3359103) (lf 8707718976887310499876) (lf 35738356244535)) (node (lf 132506252353743) (lf 1008893184392511518) (lf 132506252353743) (lf 132506252353743)) (node (lf 1597603) (lf 1080973869248479276) (lf 1597603) (lf 1597603))) (node (node (lf 12349259912) (lf 70926620958785) (lf 131949449314368) (lf 12349259912)) (node (lf 11806492703664705568816) (lf 107212987891742) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 103367511432038938879508502) (lf 7822347315643144585246) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 131957302001868) (lf 7822338317239982850094) (lf 131957302001868) (lf 131957302001868))) (node (node (lf 32438747504683) (lf 3408201) (lf 1008918474770874444) (lf 32438747504683)) (node (lf 99135754527527676485877768) (lf 113262784528448) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1777877) (lf 100059182366760) (lf 1777877) (lf 1777877)) (node (lf 9445818464107210014896) (lf 8265069186607118663734) (lf 9445818464107210014896) (lf 9445818464107210014896)))) (node (node (node (lf 109960357789828) (lf 16846307562) (lf 131949851967546) (lf 109960357789828)) (node (lf 1966257) (lf 3375473) (lf 123153759010912) (lf 1966257)) (node (lf 62127843434569) (lf 86865713922078) (lf 62127843434569) (lf 62127843434569)) (node (lf 778271) (lf 109955995090988) (lf 778271) (lf 778271))) (node (node (lf 115460667523219) (lf 70927023808609) (lf 113257751363648) (lf 115460667523219)) (node (lf 35738356211743) (lf 3473791) (lf 9445525692740786323498) (lf 35738356211743)) (node (lf 696403) (lf 918821190502973470) (lf 696403) (lf 696403)) (node (lf 1908841) (lf 112158508154924) (lf 1908841) (lf 1908841))) (node (node (lf 118759605059720) (lf 17248944352) (lf 8456699968) (lf 118759605059720)) (node (lf 46734412161093) (lf 10939269164) (lf 46734412161093) (lf 46734412161093)) (node (lf 1728663) (lf 8855392005370522796062) (lf 1728663) (lf 1728663)) (node (lf 69826438094895) (lf 1008901982364893230) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 59926672416811) (lf 3490125) (lf 112158642765900) (lf 59926672416811)) (node (lf 1679437) (lf 131954482479168) (lf 1679437) (lf 1679437)) (node (lf 761931) (lf 112155286667304) (lf 761931) (lf 761931)) (node (lf 68727597867093) (lf 1008906380411404342) (lf 68727597867093) (lf 68727597867093))))) (node (node (node (node (lf 1597579) (lf 8121147447) (lf 116553870213178) (lf 1597579)) (node (lf 105015105904783) (lf 3375445) (lf 113258154393678) (lf 105015105904783)) (node (lf 14027432133) (lf 109964249989192) (lf 14027432133) (lf 14027432133)) (node (lf 1007643) (lf 8456077352) (lf 1007643) (lf 1007643))) (node (node (lf 1679499) (lf 14020102025498824900700) (lf 1080973869248479296) (lf 1679499)) (node (lf 1515577) (lf 3449251) (lf 1153037514895786032) (lf 1515577)) (node (lf 5436448841) (lf 86869740453918) (lf 5436448841) (lf 5436448841)) (node (lf 123709958062288) (lf 123151745286188) (lf 123709958062288) (lf 123709958062288))) (node (node (lf 1237127) (lf 70926889590897) (lf 116556286296128) (lf 1237127)) (node (lf 69823216705583) (lf 107212987432990) (lf 9003074054247129382960) (lf 69823216705583)) (node (lf 102762974726248130400632900) (lf 86869740617758) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16846250155) (lf 123153758814252) (lf 16846250155) (lf 16846250155))) (node (node (lf 122056462221454) (lf 3391789) (lf 109959619477576) (lf 122056462221454)) (node (lf 8412634141899923931268) (lf 1008913531129298998) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 5973385289) (lf 1008893186271871006) (lf 5973385289) (lf 5973385289)) (node (lf 1974385) (lf 918834384642506806) (lf 1974385) (lf 1974385)))) (node (node (node (lf 13221568645) (lf 113643749955258445950943288) (lf 8322023482) (lf 13221568645)) (node (lf 4362477615) (lf 3359067) (lf 116556555026516) (lf 4362477615)) (node (lf 100949364644900102929432590) (lf 1080987068958376032) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 8389402717) (lf 8456241192) (lf 8389402717) (lf 8389402717))) (node (node (lf 5301854223) (lf 115457138711701987074490430) (lf 927853678659469376) (lf 5301854223)) (node (lf 1515703) (lf 3416479) (lf 9002776810074652622884) (lf 1515703)) (node (lf 7584096337) (lf 8264961087021922041886) (lf 7584096337) (lf 7584096337)) (node (lf 1892547) (lf 8456241196) (lf 1892547) (lf 1892547))) (node (node (lf 10671546503) (lf 70926889394241) (lf 123153356161088) (lf 10671546503)) (node (lf 105015642808479) (lf 954870333990141982) (lf 9445804950002544263272) (lf 105015642808479)) (node (lf 974937) (lf 918821193455861790) (lf 974937) (lf 974937)) (node (lf 68727060930605) (lf 1008901980485582894) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 6510092319) (lf 3522881) (lf 954875279242330188) (lf 6510092319)) (node (lf 1646665) (lf 13087260730) (lf 1646665) (lf 1646665)) (node (lf 8120901705) (lf 86869741076510) (lf 8120901705) (lf 8120901705)) (node (lf 141303419347153) (lf 100063611715638) (lf 141303419347153) (lf 141303419347153)))) (node (node (node (lf 4899282953) (lf 8523849851) (lf 123153356161082) (lf 4899282953)) (node (lf 7583703081) (lf 3440993) (lf 1080987064193646688) (lf 7583703081)) (node (lf 62127843434573) (lf 13087260792) (lf 62127843434573) (lf 62127843434573)) (node (lf 794719) (lf 1008901980485435436) (lf 794719) (lf 794719))) (node (node (lf 927828394254614662) (lf 70927023841377) (lf 112158508154944) (lf 927828394254614662)) (node (lf 35738356244527) (lf 3383707) (lf 9003074047650059616292) (lf 35738356244527)) (node (lf 123709085556937) (lf 1080950779504181278) (lf 123709085556937) (lf 123709085556937)) (node (lf 8929278100447367282850) (lf 109959216431148) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 14496743560) (lf 70926084087873) (lf 131949717749824) (lf 14496743560)) (node (lf 1614019) (lf 89620801880094) (lf 1614019) (lf 1614019)) (node (lf 1777875) (lf 927828392710619166) (lf 1777875) (lf 1777875)) (node (lf 1957999) (lf 8265096203806836424750) (lf 1957999) (lf 1957999))) (node (node (lf 95668988559498) (lf 3424585) (lf 1008918475173527628) (lf 95668988559498)) (node (lf 128106595147913) (lf 116561319460928) (lf 128106595147913) (lf 128106595147913)) (node (lf 15101272265) (lf 3892674600) (lf 15101272265) (lf 15101272265)) (node (lf 9445818464107209818288) (lf 8265096208204882935862) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 1171595) (lf 114852675792889672658419804) (lf 918844280247222336) (lf 1171595)) (node (lf 12282388627) (lf 3457393) (lf 123153759043680) (lf 12282388627)) (node (lf 5436465225) (lf 900806791724892190) (lf 5436465225) (lf 5436465225)) (node (lf 1843423) (lf 109955995140140) (lf 1843423) (lf 1843423))) (node (node (lf 1237015) (lf 70927023808577) (lf 113258019799104) (lf 1237015)) (node (lf 69823350956087) (lf 3506559) (lf 8707718980185845383210) (lf 69823350956087)) (node (lf 1745107) (lf 954849988058808350) (lf 1745107) (lf 1745107)) (node (lf 66528037642313) (lf 1008922871206674476) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 14497022088) (lf 17248944352) (lf 8456732736) (lf 14497022088)) (node (lf 117111747322053) (lf 13086752812) (lf 117111747322053) (lf 117111747322053)) (node (lf 2023575) (lf 954849990743326750) (lf 2023575) (lf 2023575)) (node (lf 132507192090799) (lf 1008901982499110958) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 59926403964965) (lf 3359055) (lf 8265096221399022469198) (lf 59926403964965)) (node (lf 59928551710789) (lf 13087211584) (lf 59928551710789) (lf 59928551710789)) (node (lf 1007709) (lf 113254932512808) (lf 1007709) (lf 1007709)) (node (lf 16443662549) (lf 1008906380545622070) (lf 16443662549) (lf 16443662549))))) (node (node (node (node (lf 1597587) (lf 8523800631) (lf 123151745286202) (lf 1597587)) (node (lf 131404458745999) (lf 3391829) (lf 8855446078252865290324) (lf 131404458745999)) (node (lf 100949364644900102929465414) (lf 112163273277516) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 104576584825608356753915930) (lf 116553870213160) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 1679493) (lf 115457138711704186634747998) (lf 109959216431168) (lf 1679493)) (node (lf 66524816023607) (lf 3506553) (lf 9445831922122285285390) (lf 66524816023607)) (node (lf 6510223437) (lf 86869874671646) (lf 6510223437) (lf 6510223437)) (node (lf 140752589668568) (lf 131948912050220) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 1499287) (lf 70926889590881) (lf 116556554731584) (lf 1499287)) (node (lf 69823216705567) (lf 900827138461597726) (lf 9445831940813982957616) (lf 69823216705567)) (node (lf 118761551708356) (lf 86869874835486) (lf 118761551708356) (lf 118761551708356)) (node (lf 15772246187) (lf 8322482220) (lf 15772246187) (lf 15772246187))) (node (node (lf 122058542669974) (lf 3391803) (lf 109959619510344) (lf 122058542669974)) (node (lf 8412670170696942895236) (lf 109964249595962) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 8120901717) (lf 1008893186406088734) (lf 8120901717) (lf 8120901717)) (node (lf 111225898279995991998988336) (lf 954863182198341686) (lf 111225898279995991998988336) (lf 111225898279995991998988336)))) (node (node (node (lf 1613957) (lf 113643749955258445950812216) (lf 8456241210) (lf 1613957)) (node (lf 62126769446959) (lf 3391835) (lf 116556689244244) (lf 62126769446959)) (node (lf 8781650092566125265038) (lf 123156242038880) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 6241820749) (lf 954875276826345512) (lf 6241820749) (lf 6241820749))) (node (node (lf 96217938911371) (lf 2105473) (lf 954875276826345536) (lf 96217938911371)) (node (lf 11585104751532957843482) (lf 3441021) (lf 7010555471708161441828) (lf 11585104751532957843482)) (node (lf 123709085573325) (lf 819742002056183838) (lf 123709085573325) (lf 123709085573325)) (node (lf 1925315) (lf 918844280247222316) (lf 1925315) (lf 1925315))) (node (node (lf 12282224791) (lf 70926621089889) (lf 123153624596544) (lf 12282224791)) (node (lf 12819284142) (lf 1008913529518686238) (lf 12819284142) (lf 12819284142)) (node (lf 974919) (lf 918821193724297246) (lf 974919) (lf 974919)) (node (lf 68726792233005) (lf 1080959575597252654) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 794689) (lf 3547567) (lf 954875279510765644) (lf 794689)) (node (lf 99135754527527676485877828) (lf 109964249595968) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15101272277) (lf 86869875294238) (lf 15101272277) (lf 15101272277)) (node (lf 141303419117745) (lf 100064014368822) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 13490004103) (lf 8389615675) (lf 123153624596538) (lf 13490004103)) (node (lf 1450158) (lf 3490145) (lf 1080987064327864416) (lf 1450158)) (node (lf 5436465229) (lf 86864371712030) (lf 5436465229) (lf 5436465229)) (node (lf 778319) (lf 100059853537324) (lf 778319) (lf 778319))) (node (node (lf 927837190347636870) (lf 70927023841345) (lf 112158642372672) (lf 927837190347636870)) (node (lf 35738356244511) (lf 3408255) (lf 7010555475006696325162) (lf 35738356244511)) (node (lf 132506252353741) (lf 86869874786334) (lf 132506252353741) (lf 132506252353741)) (node (lf 15638241477) (lf 109959484866604) (lf 15638241477) (lf 15638241477))) (node (node (lf 14497022102) (lf 2105584) (lf 131949851967552) (lf 14497022102)) (node (lf 1630403) (lf 107212987924510) (lf 1630403) (lf 1630403)) (node (lf 2023641) (lf 927828392979054622) (lf 2023641) (lf 2023641)) (node (lf 69826572574799) (lf 8855446057362144362542) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 128654337392778) (lf 3457353) (lf 112158508515404) (lf 128654337392778)) (node (lf 114912455598217) (lf 123156241842240) (lf 114912455598217) (lf 114912455598217)) (node (lf 1843417) (lf 4295327784) (lf 1843417) (lf 1843417)) (node (lf 9445818464106941382832) (lf 8855446061760190873654) (lf 9445818464106941382832) (lf 9445818464106941382832)))) (node (node (node (lf 1400971) (lf 14020102025499227619436) (lf 927851479636181056) (lf 1400971)) (node (lf 1515699) (lf 3482023) (lf 131949852033136) (lf 1515699)) (node (lf 62128917192783) (lf 954849988058644510) (lf 62128917192783) (lf 62128917192783)) (node (lf 1826975) (lf 112155286831148) (lf 1826975) (lf 1826975))) (node (node (lf 3691241495) (lf 70927023743073) (lf 113258154016832) (lf 3691241495)) (node (lf 69823350956063) (lf 3539327) (lf 9003074050948594499626) (lf 69823350956063)) (node (lf 1728707) (lf 1008893184392560670) (lf 1728707) (lf 1728707)) (node (lf 66528037642281) (lf 1080987063388209196) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 3959676955) (lf 3440927) (lf 7822338331533634011208) (lf 3959676955)) (node (lf 117111478853765) (lf 123158389325868) (lf 117111478853765) (lf 117111478853765)) (node (lf 9076798002143725928598) (lf 954849990877544478) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 132507192058031) (lf 100059853570102) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 59926672416805) (lf 3408207) (lf 1008919574282502222) (lf 59926672416805)) (node (lf 12249052440094493458500) (lf 13087244352) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 680011) (lf 123151745122344) (lf 680011) (lf 680011)) (node (lf 16443547861) (lf 109955995140154) (lf 16443547861) (lf 16443547861))))))
set_option maxRecDepth 524288 in
private def p10255 : Prog := (q (q (ReplayFast.packedGroup 6 0x2f410840c9840e0322159c23d056508960c58224843f085410f42b3843202e4156410783ae041c11542ad840608a20b7c0df0561051e06a816f028d062610d818882e305c418642a582e6051a14ac29504a6090c18a429585fa08ec18041b5836a0a54152823f062a06d2152c1b506220a561278239062508960b18194843f08dc26a41df843e05f411241dd83be07740da429180d60d1a0f4c1e9068d0a0606383de84c301ac1a2425f817e02f405c83288423032c061833083d3030420741d984a6092424e419781d204640844187840608e4113417f84620ab201ec219007905c618881bd060505a625684b500f612c20a9c2030521050e130828304be066c01680e902a605fc08441078302041a011c171004504be03f84aa809b03e40854049809a0122093c187056103ce0e7822280ef01dc0ca40e5839e036c26540df852e0652046c203040a0ff203bc2b30525015e0fd820e80a308640628228808b03640c4403d818a076200ec4c3028612a200ac01504de00f400e801502ee01060a384db03720104014c02901c901060bb84db028e01dc07b80a300a500f600a801d02ee01dc0828146803b007418d8043007a00540bb806500aa002c2734031805a0df200ec3ab074600f41cf818f027600540bb8371003a052c1cb803102ca0e7409883a1075a03e40204031802a05dc0a5818f008a0e840988133073a0e9c06d8031029e0ea40fd81bd028a05a4105404581f2063c09d801506e200741cb83ad0083066c10a82b506e500c600a8371072e066c09d8030807b0e8c09d801502ee04d40a5839d022204dc0978165074e0e840cb80e907520eb40de820303ae00f414082b909c500f6145827502a60844079803d014a0232018c3ad007e0dcc10381530571007602f8398802b00540b9801d0062014c02b828d008a006a018c3a5003a00540b98029024e0144020801a8053003c0a3401d802a05cc1d2801d09d6015a00ec01502e6008c0a380df074a049c0288029003a00c2093c01502e613b41d2408d8026016a00ac01506fe0e92020c01100630194274402f805e00c4004401783820e1200ac017073a0e9409583ab002e0e741d283a30316058c0ca8295051609d402083a9002a0232020c1fb0751005600a81c106f500e6086803903d100ee10382a48033010c032401787560e94277808d02f20e8c0c58163002e0e7c09383a9048e07ec0ca82950516137418b8396802f0b6c16e8019002e05e40128009008200ec04f805689df05e4276c05509d7010c274c06b0635139e00e8028848b091410a820309cd07660ec822a89cf075c11344e3820e02760c082268097012c04e44e1804a00221bec0e90211003600680e2856b061c15e404980920022156c203054b0854114409d813a00ea151c1b901c90a66024803a8523086411440ef8416053c077428f81f2041a064c1d90192039a146c00d028d068e0c6837c8213065c0844145827605120cac195034508a60cc822880c7066c031422b833208aa113c199044d04360cb810c820f065c083410b832e042a0c3c299030d054e152815285170a9415141a5855a069213cc2ad04f109961568264845b0ad411641878522061a116c28d030d0696147818682a70a2c0a94129832a04a20a0c04300cd039e0cc822c80eb0354073403b828200ea038c07100e9052e0ce81a4827b04f40a54147827a051a071c0d501c5039606a80e480cb067c032413582ea04d20d3c19d02ea069a26fc19d02ea04e40d24067833e019a1bfc37f075104d60ce813484f702540f4427385620a6413d40eb81d203ac078827304f104d609a81a486fb05ac123837c89bb02a4102820e86fb0df41104377815a0dda135c26b01a5134e0e380d284eb0a9413a42b3856a0664159822884ef08640cc80c3040e08a2133c27704cd0e160548205042109c613e827080bb067c019805c870706740d3438181d203ca1bfc23b07590a7e0ce84e084fb0ad413e4023827a008a14ec29f05390df610782ab86fa0aaa0a4c13d02910df615682a086f7137c1054377808e0dd60b9805686e305dc18bc047015a015a046c377011a0c5a0b4c10f0541023626e837f033e05a4027806701620e140cc838104060ddc11e8375043208a415982b504d203341b88177011a034c052805686f3080c0e24373842a134a137c19d045e13820a4c173029109b6137826c82d30ddc18b816906e60ddc0cf84dd06fe138c0bb8043034a0194015838304ae0444099813702720e141be837b06f2066410a80e901f2135408484e585760a0e14f828289c713741bf819f09c305dc0d3416987020ddc11e8384825305a409481a282bb057402b44df829e03ca18bc069062d071e0e382b289bb01bc1bb44db827a052214bc299052d136610b822089af0ad415944d58332081c05e822889a7066410380cb0451134610380bd03890a9e15682aa84e70ab413941c58332085411b81c504520a1e1558277855a0ada131c04300ad074e14c826283a30a5c14c82a6838f0ad413441c5846e037610a822080ef06740e8402381ba051a00fc071003e008c03b81c50311008e0e3802300ed07460b781a4835307440d481d284d70a8c152826a82b30a7c13b410f855a0a1a075c0f901fd0176075810e80a701740ac8052899f133c037806906c5133e1a1806b0899) (q (ReplayFast.packedGroup 6 0x86c02281a10002001c002800301aa0c1c020800881ab06c40d7821b008a01a416482d902620b3201bc037016b01bc026403781aa0c440268037026a09a201bc311000a000c06c82e1006e02d409f80a705ca011c0348065059d036606c8311062602e403382e5014e04fe16d82de826b135c159831281b301a416740d5809a035414a831081ab094c11e8312809b01340cf8063827e0362026c2fd058a018c03582f902d20132031c2c504de0532026c0ed05f6048c17e80d50602086411c81d7030e0af414b804d05f208940a7404d85f603b417e83010472075c10c8187057209d415d8283053a00e417782bd03a6048c0bd8151009a017c063802d00c5013607682fd060208e40eb8219030e0ae413a82bb05060a7401c82ef058a013c09a82e3009a0bc20bdc28f026a0bc201cc12302da06f40748038809b030c11c804c82d3068402082f102bb04dc08a414f854a0bd20a6c06b05f1047e05c821903ae08aa027c0050006013c033803700c903b617980ed00d20b2a076c0ed061204260bb810580860572076c06f05e50386070813d093502de05b841a81c3076422e824708a1031608280c4807300e41c040db81d2036c07c80e104e2042204ec11f03ae0272075c18f01d5032e00a80cb00de0f0a065c0f502ee026c1dd814d01da0f1c0d080cb0082050c19240e789ae09f40eb812301cd053609c8015076a0ee40bb81a1019605341d9809b075e0edc020831d008608341d88131073505360f280f4807f00b401f40cb84de032a0a1c04300ca002c02a40eb81b603aa065c01501960f2412983c4819708f412183c080b311ec12480cb08e201a41a8806f00b211d2065c06906a205cc0a7826280b305dc131805900de11d202cc47b0822029423c81fb00b20a9c150814d0722070409c8460807f00fc10380cb02850476074811d0219057e07c822c813b02741124119847605ac08c815f032e09f41418293057606540be82ac82bf05ac101818102f601da0aec065033e000c00280d700ce00da024c273044500be024802f00c9056e1f580f500de0fda07ac257053d016e0af80f500b505660c881fb06f105160df827a8287050c03140e380d20b4a06ec1930459031601480e2809b01340158018815f080c06e815280e308fc101807080a30314057826700a102be10b80ae822b05dc0a5409d813a0a4a03ac1b700e9042e0858115028a093c11c845081ff09e407f414f81460522085c10b029e090412a849a829f124c121849e828b045422b823b0895045611e825104a6125a085c1450899013608a804c80e305ac0de812903a2082a010c02100e103fe06d80fe808b067c022409d84fa135c086810b029e027209ec13d049a056205dc18d049603f200dc0bb003500e60918038828704740a140eb822603aa081c1f7020607ca0acc45904861282083c2150445039e073814f020d051622d823f08a504f622d823508b1011609f8044821f04ac096842481fb085c0e6822281f706fc1c240bb817e02ea078c04108690386074811301e1037615c828b0415015e0b38056802f05b400b40cd83f61362060c1ff01c204f204dc1370295025609b825680b3064426c404180b202540bb80fb0081025606e806900b2101402f837107ce030401f820502ee052c14f819b012a10840b6825702220184099843902ba050c0314095880a111c10b819302ee052c08880fb09be033422183870872072c0df809501f206a404d84a302d207aa06ec06900b20dc40a2829f02ee052c12b81c50266037409280fd07fe043c20140fd8336017c10c8229056e03f40d280f90879037622e81fb01b9051602c813982ee06e2092c0cb0501037609c8133085610fc06d803104120372077c3eb01520e2a02cc06900b103760b3818f0289016607783e9089e064c2288373056e0a9c02c844103f6037202cc44f01de0fa42288373056e0a9c02c81790326136c0fc80dc81df084c02cc44f032603ec211816d00b20fa4014844101b607ec0a2828509ae0dcc228405988460494227819301f6011c05683890382016422080db03f603ba02cc17302b60a3402c40ef82da03ba069c2b3038e034a079c19301e5043e0c7811701f2036c01882d504fd03be0a28289021e056415080ee8063049407c803085af085410b840e841f0814053820e84bf064c12f408f85ae023c049839485af0f5c04483be844307ec110420985060a220c4c189080e02fc20c4189816e031c22840d7835a06c410480d681b306c40d780d90311070e0d581ad038503f60cd805f042e03f216ac27901fd0ad6062807684bf085c0794153818e054a116c1cf020108760358340842705e418b40fd854e043c0c9816703f605140d280fd043902be03980ae841b056c1468054817702ec05b83e28037097c00d8336838b081410183ee82d308b414d415d805a0cf206bc0d7027e057a0adc2a502e60a8c26d415582aa056c02a407f82d2057403f8079097d0576262807d0971055e0ab815c803702dc15a400b8022002c00d4029854a05cc01441b98706052c09c8256834b04ec0c781a4829b08340a68212809b080c0eb80e709ca0132004c2d505ae0022014c4db037200a2098c0b90261034e04980d28263080c0c781fb038903360ba81310295019e02780cd00cd0b6e04880d2856b02cc05c832e8423) (ReplayFast.packedGroup 6 0x42c00980430032035c0158007006601bc00d400780de111c1e88459025a062c003401b888e027421e40138026007400d831706ee05e401a80b7043a01b41b4815906b500d60c6806700de102422983cf021e001a00dc01d0026063418b837702f2006c037840b01c201c41ff401b862e058411a806f0036005200ec01d00de115a00ec06f002a103c22d824b0039004e0378012803b05ac00d4013803a004c01d401d802600140858035002a0a4400682b7054e02ec00184528027004c002810b031a0054207840b05ae0f7c20481cd040e05ac08382a90562135c14b8045003a089c094819508060f2c0ea83ff02220172009c00502160054009815b07de02ec0a082a90162135c0064013802a012422b845301de081c021801301ae110a024c0bb05520abc26b828b04ee116c1c6816b01f500fe1de807307a900ee0358330806f0014190402d84ba026425d400382d60634016806b00060cac19e82af02920a2c0fc84dd063100b60fd806b06620cac10b82050152068a00fc18d0006007c19c40038662000c26c402983f207ec0a48440800707e40a48002803f0ac409580de8037063403080ba800b001414f401383f6064402b82ab09b100160148004801b05fc01d83ec800b045407a81ed026604e400f804f001a0444002822f0342031c1b88015014201fc068803505ae03640cc804902ca0394216833b080200fc1f2400584ae00140bb809b006e007c0148115001a07b40998139002608bc0638371005a034403d801b00aa0f24072846480ab059c0fd806900aa0244193402d8942119c24880d30909001612b80c7022a001400f8013045e137c09b8133005201e41b6846308ee1204016848c805304540bb801f02920a9414680f7012a0a8a002c11502ee031c00f801306e2095c09c801b013604cc01480dd00d205fc0ac82b7063e0d4c00b827900090376034835d06920d3c1ab80d382ce03aa063c25709be05dc0a140b389ae00ea050c0e308b101f60e6807c80ff031c22d403f80be00fa01ac03503d20fba01ac03500fd007e00f825680ff08441954065832203f202ac01b018a0cba018c0b901a5007e032801f006201541a1403180ca007c22c81150272044409b8133084e10cc21d80f9006209fc13c80dd0029007e03280b3045e045409b813303da015409c8029002a068407180d900a605540fd80a30142007c03f40e381e20d1206cc405002e10e4064c25f04e60012024c3ff083a108420f8193039e097c09d80f90092049a032c06501b2045409c8111026e04cc2328479090603e4034836f003200a401580c9091d036606c8065045e045409b813300aa01e610a806900f1036603281150272044409b813308c611dc24080f900d20db400c802900561234064c0c901b209fa032c05509be02cc08a8177062e04dc0f6805302aa034400d80290142007c03280cb00d20c7c0ac8326803f067400f40d582fe0a1c05a40c7868e010421b40b583220882059c1ef022900b601680b4810b021420c80b307f902fe20a80d507b102de06380bf016e115a063c34106d602e419a40bf817e031c20440a9863202a419540e1880a102c0fd840c81b7034426440c5814e09ac107400f801e031201cc191007103660c780fe80b705e402d4039849200e206bc14901460dd2064c0f90191035603983c0819b02e419940c982260df205ec41907ba01cc1e240b582ca044c06d407986460d5403c834c810b02f405c83e080fb048c0eb80e7010901ee034835e803b08fc0644017885e005c037846a802f10bc236846f08e200741f8821f05720a2c14f822f04ae137c22f8017071d007603d801d07a501ee03480670695007603d8237042a01bc2358115053e006412b802b08da04e4099820308be11a40ed801c80f701a41a54079800a09cc079405582ee0152000c1e100020772032c07900f50086010806480f712bc260807d096d01e603d84b300f212f203dc07b025d021614d81e680c304b40b7405580860152024c183030a01240804059810a0082006c0f70019013602c804d027a113201bc037086d0166070804d047608c4227404d81c2090c11e8237093100de02c8478800b064c0024035817e049200ec22709ca0472004c01d098d001608b815e80070d1419e81fb068500060008061006e03b40d880050356000c004804d05fe0be40a3820105ea0c040fd8231008200d4178802d094e013e0ae8256809b01a4000400980d6000602680090002042417440098002013401b80ed0086050403280b100560024173811905d90026004804d80020b0a022c1d7040e089a01bc00105d5001e101816b043208ec15a4001809a001c05a806900020b3c004c04f02f20022000c04d000e00dc000806901da05d40d3814b045e044402282d105b202e40eb80e7053605141604045800e05d40824009833e002201cc0cd0556015a01bc04d006e01bc1884037809a04240714007809a000400381c300de05c40d881b3035606bc0d6830d036a03b418981e304b6075c26640098086035a003c10900020134003806905a1001e02680ed000e0c1418a82d301d2046c120811f03ae0aec141802d0219001e02680ed04a2001c16382d90566075c15c82bb04ea0a0c14e8038800f01a40264001809a00dc0d781b1053e08bc0a3821b008a057407181b1035e))) (q (ReplayFast.packedGroup 5 0x28c13180da8017001c00180050002002c033801c801700040028003000e01a41b38141019e00040028003000e011c1e283dd011202f4004c021009a096404b84ba800f0004001800508a1000600180050012000400380690641001e0028003009a002400084cf001605640bf82bf04da01a41ac802b05b50006004800504b20134001800705ee113400a803d067e080c014800d0082017c0a980250862014415b82a50292030401183cd054e07f421181df000205b40e480af0376003c0f8400b83120332004c005009a0854001819f008600640a080d701620094004815902fe0ef418582b7057e0a9c13680f3002e009c16d80a5014e014c1fa8011009600b2004c003000a013402180d7028202c401280350032067c12c800707820c3c18884890322024400583f9019e13440418087006607e4252801f0012009c009810302ae016c03a4025842a001422680d50881007e23f80c908e5004e013809f05320094017400d831202e419f400380de0034001803a801b01bc006840f000700140268003003e004c10b80190282010c06780d7006601bc0c6844908b610fc0b180b5024205ba00fc00b0025000e00f800d00de00140268003099d003600f800504b2013400380190282010c05880cf01ae020c043806f031a003415b82bd054e0a5c08381c903ea04440ca822502d6111200fc005009a0c5c0b08179001601bc035801e801702b418b817900a6002c00c402d80c61382009c06b00de0d1a003c005000e004c20b8005000e004c22780cb0216125424e8499006202ac1c94013800a001c0098497021611441e28093093601a41b381410086035c058848b03f6059c06283fd092e11441e28093021600640a0806700b202f4016401d80d20d9a009c007000a004c00e836100d2112a00ec007006e004c002810b003a01a401ec005080d00de0038013000a042c00e8069000a113400a802902a6073414381de803b001419f801d017200dc1b1815900620d64015c0a706ee0cb200ec0050665004e00380050086004c225814101ae124c0588159090d004e0218007000a08cc00c814101ae02c401a801d00ce00cc015801308fa0ef4049807c803b001c02180d7028202c401a801900b2007201ac005080e104c0ac8414803b08cc0038005003a023c01680bf02b200fa015c191046608540028035056e0a9c0154035846609dc1fc824507e500ae07e8221078100760028015079a0734039808b007a0adc13280808027004c1f482a9018602ca009c01500ca1102003c007002601bc13040078026001c00dc06f08b9001e009800700de1152003c013000e01bc2064007800a) (q (ReplayFast.packedGroup 2 0xacc05384d2800f113c20b80cb07b60224039806906ca010c00440038006000400d400380de00041308001081a086400280430032050422c804d0162035c101816b088e062c03b8121025610f4214803302f20c5c0674001800a000c00080070832002c1fe80850936013412c808d014e00e4245814902e6) (ReplayFast.packedGroup 0 0x40028003093a113c20b80b90196001c048806906ca019c24c804d07f6))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok10255 : (runProg 5 (evenMask 217) (s10255,get4 s10255 0) p10255).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z2 := (m.pinC 0 1 (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1551 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h76 h78 h84 h90 h94 h124 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u74 := (R u90 (R u78 (R u76 Z497 76) 78) 90)
  have u77 := (R u94 (R u78 (R u70 Z705 70) 78) 94)
  have u80 := (R u94 (R u78 (R u70 Z711 70) 78) 94)
  have u110 := (R u94 (R u78 (R u70 Z717 70) 78) 94)
  have u30 := (R u94 Z1519 94)
  have u93 := (R u94 (R u90 (R u78 Z1551 78) 90) 94)
  have u96 := (R u94 (R u90 (R u78 Z1557 78) 90) 94)
  have u86 := (R u94 (R u90 (R u78 Z1562 78) 90) 94)
  have u126 := (R u94 (R u90 (R u78 Z1564 78) 90) 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u113 := Z2489
  have good : Claims4 f s10255 := ⟨⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2993 u124 124) u126 126),(R (R Z5709 u93 93) u96 96),(R u65 Z23 65)⟩,⟨(R (R Z1119 u6 6) u30 30),Z3683,(R (R Z5850 u124 124) u126 126),(R (R Z1119 u6 6) u30 30)⟩,⟨(R Z1967 u6 6),(R (R Z4588 u96 96) u127 127),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨(R u45 Z2309 45),(R (R (R Z5324 u84 84) u86 86) u124 124),(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3181 u30 30),(R Z5755 u96 96),(R u65 Z232 65)⟩,⟨(R u94 (R u90 Z1344 90) 94),Z3859,(R (R (R Z5872 u124 124) u126 126) u127 127),(R u94 (R u90 Z1344 90) 94)⟩,⟨(R u8 Z2058 8),(R Z5217 u86 86),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2435,(R (R Z5466 u86 86) u96 96),Z2435,Z2435⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),Z3273,(R Z5774 u96 96),(R u107 (R u76 Z542 76) 107)⟩,⟨Z1584,(R Z4192 u84 84),Z7663,Z1584⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5273 u96 96),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2648,(R (R Z5500 u86 86) u124 124),Z2648,Z2648⟩⟩,⟨⟨Z724,Z3464,(R Z5795 u127 127),Z724⟩,⟨Z1774,Z4404,Z1774,Z1774⟩,⟨Z2242,Z5303,Z2242,Z2242⟩,⟨Z2823,(R Z5658 u93 93),Z2823,Z2823⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z3047 u124 124) u127 127),(R (R Z5713 u93 93) u96 96),(R u65 Z34 65)⟩,⟨Z1203,Z3712,(R Z5854 u124 124),Z1203⟩,⟨Z2018,Z4656,Z2018,Z2018⟩,⟨(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R Z5377 u84 84) u96 96),(R (R u109 (R Z2328 u77 77) 109) u110 110),(R (R u109 (R Z2328 u77 77) 109) u110 110)⟩⟩,⟨⟨(R (R (R u70 Z296 70) u72 72) u86 86),Z3234,(R (R Z5759 u96 96) u126 126),(R (R (R u70 Z296 70) u72 72) u86 86)⟩,⟨Z1422,Z3873,(R Z7237 u74 74),Z1422⟩,⟨Z2066,(R Z5247 u93 93),Z2066,Z2066⟩,⟨(R u113 Z2507 113),(R (R (R Z5470 u86 86) u96 96) u124 124),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3277,(R (R Z5778 u96 96) u127 127),(R u107 Z551 107)⟩,⟨Z1590,Z4224,Z7747,Z1590⟩,⟨(R (R Z2204 u74 74) u110 110),(R Z5283 u126 126),(R (R Z2204 u74 74) u110 110),(R (R Z2204 u74 74) u110 110)⟩,⟨Z2734,(R (R (R Z5507 u86 86) u124 124) u127 127),Z2734,Z2734⟩⟩,⟨⟨(R u16 (R u8 Z785 8) 16),Z3614,Z5817,(R u16 (R u8 Z785 8) 16)⟩,⟨(R u43 Z1789 43),(R Z4536 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u43 Z2247 43),(R Z5307 u124 124),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2865,(R Z5667 u96 96),Z2865,Z2865⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3077,(R (R Z5731 u93 93) u127 127),(R u65 Z115 65)⟩,⟨(R u8 Z1215 8),Z3739,(R (R Z5862 u126 126) u127 127),(R u8 Z1215 8)⟩,⟨Z2049,(R Z4700 u124 124),Z2049,Z2049⟩,⟨(R u45 Z2335 45),(R (R Z5396 u84 84) u127 127),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨Z343,Z3265,(R Z5763 u96 96),Z343⟩,⟨Z1572,Z3878,Z7432,Z1572⟩,⟨Z2080,(R (R Z5258 u93 93) u96 96),Z2080,Z2080⟩,⟨(R u113 Z2518 113),(R Z5475 u86 86),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u76 Z599 76),Z3282,(R (R Z5782 u96 96) u127 127),(R u76 Z599 76)⟩,⟨(R (R (R Z1621 u93 93) u96 96) u127 127),Z4240,(R (R (R Z1621 u93 93) u96 96) u127 127),(R (R (R Z1621 u93 93) u96 96) u127 127)⟩,⟨(R u43 Z2223 43),(R Z5291 u127 127),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2784 u86 86) u126 126),(R (R Z5549 u96 96) u126 126),(R (R Z2784 u86 86) u126 126),(R (R Z2784 u86 86) u126 126)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3652,(R Z5827 u127 127),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1859,(R Z4560 u96 96),Z1859,Z1859⟩,⟨(R u107 Z2270 107),(R (R Z5313 u84 84) u86 86),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2887,Z5681,Z2887,Z2887⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R u45 Z3121 45),(R (R Z5746 u93 93) u127 127),(R u76 Z182 76)⟩,⟨(R (R (R Z1251 u72 72) u86 86) u96 96),Z3763,(R (R Z5866 u124 124) u126 126),(R (R (R Z1251 u72 72) u86 86) u96 96)⟩,⟨Z2054,(R (R Z5198 u84 84) u96 96),Z2054,Z2054⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z5454 u86 86) u93 93) u96 96),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u8 Z359 8),Z3269,(R Z5768 u96 96),(R u8 Z359 8)⟩,⟨Z1576,Z3883,Z7576,Z1576⟩,⟨Z2092,(R Z5268 u96 96),Z2092,Z2092⟩,⟨(R u113 Z2556 113),(R (R Z5480 u86 86) u127 127),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u76 (R Z615 u74 74) 76),(R (R (R (R Z3313 u96 96) u124 124) u126 126) u127 127),(R (R (R Z5786 u96 96) u124 124) u126 126),(R u76 (R Z615 u74 74) 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4252 u127 127),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u107 Z2230 107),Z5298,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2796,(R Z5578 u124 124),Z2796,Z2796⟩⟩,⟨⟨Z1096,Z3672,(R (R Z5836 u124 124) u127 127),Z1096⟩,⟨(R u45 Z1892 45),(R Z4572 u96 96),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R Z5318 u84 84) u86 86),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨Z2946,(R Z5699 u124 124),Z2946,Z2946⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u43 Z3005 43),(R (R Z5710 u93 93) u96 96),(R u65 Z27 65)⟩,⟨Z1182,Z3684,(R (R Z5851 u124 124) u127 127),Z1182⟩,⟨Z1981,Z4604,Z1981,Z1981⟩,⟨(R u45 Z2310 45),(R (R (R Z5325 u84 84) u86 86) u126 126),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3182 u30 30),(R Z5756 u96 96),(R u65 Z239 65)⟩,⟨(R u94 (R u90 Z1346 90) 94),Z3860,Z6477,(R u94 (R u90 Z1346 90) 94)⟩,⟨(R u8 Z2059 8),(R (R Z5219 u86 86) u124 124),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2456,(R (R Z5467 u86 86) u96 96),Z2456,Z2456⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),Z3274,(R Z5775 u96 96),(R u107 (R u76 Z545 76) 107)⟩,⟨Z1585,(R Z4212 u93 93),Z7672,Z1585⟩,⟨Z2175,(R (R Z5274 u96 96) u124 124),Z2175,Z2175⟩,⟨(R Z2675 u124 124),(R (R Z5501 u86 86) u126 126),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z750,Z3465,(R (R Z5814 u124 124) u126 126),Z750⟩,⟨Z1779,(R Z4476 u96 96),Z1779,Z1779⟩,⟨(R u43 Z2243 43),(R Z5304 u124 124),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z2834 u127 127),(R (R Z5662 u93 93) u127 127),(R Z2834 u127 127),(R Z2834 u127 127)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3073,(R (R (R Z5714 u93 93) u96 96) u124 124),(R u70 (R u65 Z62 65) 70)⟩,⟨Z1205,Z3719,(R Z5856 u127 127),Z1205⟩,⟨Z2020,Z4674,Z2020,Z2020⟩,⟨(R u45 Z2330 45),(R (R Z5378 u84 84) u96 96),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z300,Z3235,(R (R Z5760 u96 96) u127 127),Z300⟩,⟨Z1431,Z3874,Z7415,Z1431⟩,⟨(R u8 Z2067 8),(R Z5248 u96 96),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u113 Z2509 113),(R (R (R Z5471 u86 86) u96 96) u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3278,(R Z5779 u96 96),(R u107 Z554 107)⟩,⟨Z1591,Z4228,Z7799,Z1591⟩,⟨(R (R Z2206 u74 74) u110 110),Z5286,(R (R Z2206 u74 74) u110 110),(R (R Z2206 u74 74) u110 110)⟩,⟨Z2748,(R (R Z5532 u93 93) u96 96),Z2748,Z2748⟩⟩,⟨⟨(R u16 (R u8 Z786 8) 16),Z3616,Z5823,(R u16 (R u8 Z786 8) 16)⟩,⟨(R u107 Z1815 107),(R (R Z4544 u93 93) u124 124),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u43 Z2248 43),(R Z5309 u127 127),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2866,(R Z5668 u96 96),Z2866,Z2866⟩⟩⟩,⟨⟨⟨Z141,Z3078,(R Z5738 u93 93),Z141⟩,⟨Z1216,Z3758,(R Z5863 u124 124),Z1216⟩,⟨Z2050,(R Z4708 u127 127),Z2050,Z2050⟩,⟨(R u45 Z2337 45),(R (R Z5410 u84 84) u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z346,Z3266,(R (R Z5765 u96 96) u124 124),Z346⟩,⟨Z1573,Z3880,Z7464,Z1573⟩,⟨Z2083,(R Z5263 u93 93),Z2083,Z2083⟩,⟨(R u113 Z2520 113),(R Z5477 u86 86),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u80 80),Z3283,(R (R Z5783 u96 96) u124 124),(R (R u76 (R Z612 u74 74) 76) u80 80)⟩,⟨(R Z1647 u30 30),(R Z4244 u124 124),(R Z1647 u30 30),(R Z1647 u30 30)⟩,⟨(R u43 Z2225 43),Z5292,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R (R Z2786 u86 86) u126 126),Z5560,(R (R Z2786 u86 86) u126 126),(R (R Z2786 u86 86) u126 126)⟩⟩,⟨⟨Z1044,Z3653,(R Z5829 u124 124),Z1044⟩,⟨Z1862,(R Z4564 u96 96),Z1862,Z1862⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R Z5315 u84 84) u86 86),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨Z2888,Z5688,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R (R Z3153 u93 93) u126 126) u127 127),(R (R Z5749 u93 93) u127 127),(R (R Z190 u72 72) u84 84)⟩,⟨(R (R (R (R Z1253 u72 72) u84 84) u86 86) u96 96),Z3826,(R (R Z5867 u124 124) u127 127),(R (R (R (R Z1253 u72 72) u84 84) u86 86) u96 96)⟩,⟨Z2055,(R (R Z5212 u86 86) u96 96),Z2055,Z2055⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5455 u86 86) u93 93),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R (R Z455 u74 74) u77 77),Z3270,(R (R Z5771 u96 96) u124 124),(R (R Z455 u74 74) u77 77)⟩,⟨Z1578,Z3884,Z7577,Z1578⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5269 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2628,(R (R Z5486 u86 86) u126 126),Z2628,Z2628⟩⟩,⟨⟨(R (R u76 Z616 76) u80 80),(R (R (R Z3315 u96 96) u124 124) u127 127),(R (R (R Z5787 u96 96) u124 124) u127 127),(R (R u76 Z616 76) u80 80)⟩,⟨Z1742,(R (R Z4330 u86 86) u96 96),Z1742,Z1742⟩,⟨(R u107 Z2234 107),Z5299,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2807,(R Z5579 u126 126),Z2807,Z2807⟩⟩,⟨⟨Z1099,Z3677,(R (R Z5837 u126 126) u127 127),Z1099⟩,⟨Z1943,(R Z4576 u96 96),Z1943,Z1943⟩,⟨(R u45 Z2299 45),(R (R Z5319 u84 84) u86 86),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z2958,(R Z5700 u126 126),Z2958,Z2958⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u43 Z3009 43),(R (R Z5711 u93 93) u96 96),(R u65 Z30 65)⟩,⟨Z1188,Z3707,(R (R Z5852 u126 126) u127 127),Z1188⟩,⟨(R u70 Z1982 70),(R Z4612 u124 124),(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R u45 Z2311 45),(R (R (R Z5326 u84 84) u86 86) u127 127),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨(R u78 (R u70 Z282 70) 78),(R Z3184 u30 30),(R Z5757 u96 96),(R u78 (R u70 Z282 70) 78)⟩,⟨Z1413,Z3861,Z6490,Z1413⟩,⟨(R u8 Z2062 8),(R (R Z5220 u86 86) u126 126),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R (R Z2483 u80 80) u110 110),(R (R Z5468 u86 86) u96 96),(R (R Z2483 u80 80) u110 110),(R (R Z2483 u80 80) u110 110)⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),Z3275,(R (R Z5776 u96 96) u124 124),(R u107 (R u76 Z547 76) 107)⟩,⟨Z1587,(R Z4216 u96 96),Z7683,Z1587⟩,⟨Z2176,(R (R Z5275 u96 96) u126 126),Z2176,Z2176⟩,⟨(R u113 Z2725 113),(R (R Z5502 u86 86) u127 127),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z3528,(R (R Z5815 u124 124) u127 127),(R (R Z772 u77 77) u80 80)⟩,⟨Z1780,Z4496,Z1780,Z1780⟩,⟨(R u43 Z2244 43),(R Z5305 u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2840,(R Z5664 u96 96),Z2840,Z2840⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3074,(R (R (R Z5715 u93 93) u96 96) u126 126),(R u65 Z65 65)⟩,⟨(R u8 Z1209 8),Z3733,(R (R Z5860 u124 124) u126 126),(R u8 Z1209 8)⟩,⟨Z2021,Z4696,Z2021,Z2021⟩,⟨(R u45 Z2332 45),(R (R (R Z5381 u84 84) u96 96) u127 127),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3236,(R Z5761 u96 96),(R u8 Z309 8)⟩,⟨(R u90 (R u76 Z1442 76) 90),Z3875,Z7421,(R u90 (R u76 Z1442 76) 90)⟩,⟨(R u8 Z2069 8),Z5253,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R u113 Z2513 113),(R (R (R Z5472 u86 86) u96 96) u127 127),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3280,(R (R Z5780 u96 96) u124 124),(R u107 Z556 107)⟩,⟨Z1615,Z4232,Z7847,Z1615⟩,⟨(R u43 Z2213 43),(R Z5289 u124 124),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2749,(R Z5546 u96 96),Z2749,Z2749⟩⟩,⟨⟨(R u16 Z787 16),Z3619,(R Z5825 u124 124),(R u16 Z787 16)⟩,⟨Z1837,(R (R Z4552 u93 93) u127 127),Z1837,Z1837⟩,⟨(R u43 Z2250 43),(R (R Z5310 u124 124) u126 126),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2880,(R (R Z5669 u96 96) u124 124),Z2880,Z2880⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),(R u45 Z3108 45),(R (R Z5744 u93 93) u124 124),(R u8 Z160 8)⟩,⟨(R u8 Z1220 8),Z3760,(R Z5864 u126 126),(R u8 Z1220 8)⟩,⟨Z2052,(R (R Z4728 u124 124) u127 127),Z2052,Z2052⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5426 u86 86),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z348 u72 72),Z3267,(R (R Z5766 u96 96) u126 126),(R Z348 u72 72)⟩,⟨Z1574,Z3881,Z7484,Z1574⟩,⟨Z2086,(R Z5264 u93 93),Z2086,Z2086⟩,⟨(R u113 Z2521 113),(R (R Z5478 u86 86) u124 124),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u80 80),Z3284,(R (R Z5784 u96 96) u126 126),(R (R u76 (R Z613 u74 74) 76) u80 80)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4246 u126 126),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u107 Z2226 107),(R Z5295 u124 124),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2787,Z5572,Z2787,Z2787⟩⟩,⟨⟨(R (R Z1089 u86 86) u93 93),Z3654,(R Z5831 u127 127),(R (R Z1089 u86 86) u93 93)⟩,⟨Z1873,(R Z4568 u96 96),Z1873,Z1873⟩,⟨(R u107 Z2273 107),(R (R (R Z5316 u84 84) u86 86) u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z2890,Z5693,Z2890,Z2890⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z221 65) 70),Z3179,(R Z5753 u96 96),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1283 90),Z3829,(R (R Z5868 u126 126) u127 127),(R u90 Z1283 90)⟩,⟨(R u8 Z2056 8),(R Z5213 u86 86),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z5464 u86 86) u96 96),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z512,Z3271,(R (R Z5772 u96 96) u126 126),Z512⟩,⟨Z1579,Z3885,Z7608,Z1579⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5271 u96 96),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2645,(R Z5494 u86 86),Z2645,Z2645⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u80 80),(R (R (R Z3316 u96 96) u124 124) u126 126),(R (R (R Z5788 u96 96) u126 126) u127 127),(R (R u76 (R Z617 u74 74) 76) u80 80)⟩,⟨Z1768,(R (R Z4332 u86 86) u96 96),Z1768,Z1768⟩,⟨(R u107 Z2240 107),(R Z5301 u126 126),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2817,(R Z5580 u127 127),Z2817,Z2817⟩⟩,⟨⟨Z1102,Z3680,Z5838,Z1102⟩,⟨Z1949,(R (R Z4580 u96 96) u124 124),Z1949,Z1949⟩,⟨(R u45 Z2300 45),(R (R Z5320 u84 84) u86 86),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u90 Z2982 90),(R Z5701 u127 127),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u43 Z3018 43),(R (R Z5712 u93 93) u96 96),(R u65 Z32 65)⟩,⟨Z1194,Z3708,Z5853,Z1194⟩,⟨Z2017,(R Z4644 u126 126),Z2017,Z2017⟩,⟨(R u45 Z2312 45),(R (R Z5376 u84 84) u96 96),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨(R u78 (R u70 Z291 70) 78),Z3232,(R (R Z5758 u96 96) u124 124),(R u78 (R u70 Z291 70) 78)⟩,⟨Z1420,Z3863,Z7172,Z1420⟩,⟨(R u8 Z2064 8),(R (R Z5221 u86 86) u127 127),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R (R Z2484 u80 80) u110 110),(R (R Z5469 u86 86) u96 96),(R (R Z2484 u80 80) u110 110),(R (R Z2484 u80 80) u110 110)⟩⟩,⟨⟨(R u107 (R u76 Z548 76) 107),Z3276,(R (R Z5777 u96 96) u126 126),(R u107 (R u76 Z548 76) 107)⟩,⟨Z1588,Z4220,Z7687,Z1588⟩,⟨(R (R Z2203 u74 74) u110 110),(R (R Z5276 u96 96) u127 127),(R (R Z2203 u74 74) u110 110),(R (R Z2203 u74 74) u110 110)⟩,⟨(R u113 Z2726 113),(R (R (R Z5506 u86 86) u124 124) u126 126),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z3591,(R (R Z5816 u126 126) u127 127),(R (R Z773 u77 77) u80 80)⟩,⟨Z1781,(R Z4520 u93 93),Z1781,Z1781⟩,⟨(R u43 Z2245 43),(R Z5306 u127 127),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2864,(R Z5666 u96 96),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3075,(R (R (R Z5716 u93 93) u96 96) u127 127),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1210,Z3735,(R (R Z5861 u124 124) u127 127),Z1210⟩,⟨Z2047,(R Z4698 u124 124),Z2047,Z2047⟩,⟨(R u45 Z2334 45),(R Z5391 u84 84),(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z340,Z3264,(R Z5762 u96 96),Z340⟩,⟨(R Z1490 u30 30),Z3876,Z7426,(R Z1490 u30 30)⟩,⟨Z2077,(R Z5257 u127 127),Z2077,Z2077⟩,⟨(R u113 Z2516 113),(R Z5473 u86 86),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3281,(R (R Z5781 u96 96) u126 126),(R u107 Z557 107)⟩,⟨(R (R (R Z1620 u93 93) u96 96) u127 127),Z4236,(R (R (R Z1620 u93 93) u96 96) u127 127),(R (R (R Z1620 u93 93) u96 96) u127 127)⟩,⟨(R u43 Z2222 43),(R Z5290 u126 126),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2754,(R Z5547 u96 96),Z2754,Z2754⟩⟩,⟨⟨(R u16 (R u8 Z797 8) 16),Z3620,(R Z5826 u126 126),(R u16 (R u8 Z797 8) 16)⟩,⟨Z1858,(R Z4556 u96 96),Z1858,Z1858⟩,⟨(R u107 Z2269 107),(R (R Z5311 u124 124) u127 127),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z2886,(R (R Z5671 u96 96) u127 127),Z2886,Z2886⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),(R u45 Z3115 45),(R (R Z5745 u93 93) u126 126),(R u76 Z176 76)⟩,⟨(R (R (R (R Z1248 u72 72) u84 84) u86 86) u96 96),Z3762,(R Z5865 u127 127),(R (R (R (R Z1248 u72 72) u84 84) u86 86) u96 96)⟩,⟨(R u8 Z2053 8),(R (R Z5193 u84 84) u86 86),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5444 u86 86) u96 96),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z349 u72 72),Z3268,(R (R Z5767 u96 96) u127 127),(R Z349 u72 72)⟩,⟨Z1575,Z3882,Z7570,Z1575⟩,⟨Z2089,(R (R Z5267 u93 93) u127 127),Z2089,Z2089⟩,⟨(R u113 Z2551 113),(R (R Z5479 u86 86) u126 126),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u80 80),(R (R (R (R Z3312 u96 96) u124 124) u126 126) u127 127),(R (R Z5785 u96 96) u127 127),(R (R u76 (R Z614 u74 74) 76) u80 80)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4248 u126 126),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u107 Z2229 107),(R Z5296 u126 126),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2795,Z5577,Z2795,Z2795⟩⟩,⟨⟨(R (R Z1093 u86 86) u93 93),Z3656,(R (R Z5835 u124 124) u126 126),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1876,(R Z4570 u96 96),Z1876,Z1876⟩,⟨(R u107 (R u76 Z2275 76) 107),(R (R (R Z5317 u84 84) u86 86) u96 96),(R u107 (R u76 Z2275 76) 107),(R u107 (R u76 Z2275 76) 107)⟩,⟨Z2891,Z5698,Z2891,Z2891⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z226 65) 70),(R Z3180 u30 30),(R Z5754 u96 96),(R u70 (R u65 Z226 65) 70)⟩,⟨(R u94 (R u90 Z1334 90) 94),Z3830,(R (R Z5870 u124 124) u127 127),(R u94 (R u90 Z1334 90) 94)⟩,⟨Z2057,(R Z5216 u86 86),Z2057,Z2057⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5465 u86 86) u96 96),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R u43 Z531 43),Z3272,(R (R Z5773 u96 96) u127 127),(R u43 Z531 43)⟩,⟨Z1582,Z3886,Z7628,Z1582⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5272 u96 96),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2646,(R Z5499 u86 86),Z2646,Z2646⟩⟩,⟨⟨(R u45 Z634 45),Z3463,Z5790,(R u45 Z634 45)⟩,⟨Z1772,(R Z4352 u86 86),Z1772,Z1772⟩,⟨(R u107 Z2241 107),(R Z5302 u127 127),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2820,(R (R Z5653 u93 93) u96 96),Z2820,Z2820⟩⟩,⟨⟨Z1108,Z3682,(R Z5844 u124 124),Z1108⟩,⟨(R Z1965 u6 6),(R (R Z4584 u96 96) u126 126),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨(R u45 Z2306 45),(R (R Z5322 u84 84) u86 86),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u90 Z2992 90),(R (R Z5708 u93 93) u96 96),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p10255 ok10255)
