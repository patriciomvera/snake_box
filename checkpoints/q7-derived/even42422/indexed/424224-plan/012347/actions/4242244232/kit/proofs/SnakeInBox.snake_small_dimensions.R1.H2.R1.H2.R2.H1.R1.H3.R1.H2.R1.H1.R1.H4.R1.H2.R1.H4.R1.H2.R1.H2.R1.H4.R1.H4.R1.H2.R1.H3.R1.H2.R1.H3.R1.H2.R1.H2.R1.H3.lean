import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s28387 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 205077) (lf 16248977021032) (lf 3589)) (node (lf 84643) (lf 34134097020) (lf 84643) (lf 84643)) (node (lf 8106588688450694) (lf 15416279744556) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 117411) (lf 29977296946) (lf 117411) (lf 117411))) (node (node (lf 9293624183622660) (lf 206149) (lf 8317003675764778) (lf 9293624183622660)) (node (lf 8199099917) (lf 14587887921168) (lf 8199099917) (lf 8199099917)) (node (lf 8318658068976836) (lf 24997033012) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 16524007557320) (lf 6625950216243208) (lf 16524007557320) (lf 16524007557320))) (node (node (lf 14177456166022) (lf 203659) (lf 14177456166022) (lf 14177456166022)) (node (lf 90769) (lf 15418152481816) (lf 90769) (lf 90769)) (node (lf 8459670569720008) (lf 17484844941366) (lf 8459670569720008) (lf 8459670569720008)) (node (lf 15195755057) (lf 8597237677450252) (lf 15195755057) (lf 15195755057))) (node (node (lf 9857674860046344) (lf 28505319476) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16793233965) (lf 12803060560926) (lf 16793233965) (lf 16793233965)) (node (lf 47643) (lf 15420575760460) (lf 47643) (lf 47643)) (node (lf 32831035) (lf 8597101312237588) (lf 32831035) (lf 32831035)))) (node (node (node (lf 75403) (lf 199973) (lf 6697147352768548) (lf 75403)) (node (lf 13838863879) (lf 10877037198352) (lf 13838863879) (lf 13838863879)) (node (lf 31325523653) (lf 32533550) (lf 31325523653) (lf 31325523653)) (node (lf 27576869) (lf 15352403632164) (lf 27576869) (lf 27576869))) (node (node (lf 44898955) (lf 218447) (lf 8319478382252080) (lf 44898955)) (node (lf 23264578189) (lf 21220572184) (lf 23264578189) (lf 23264578189)) (node (lf 32132931215) (lf 27680349236) (lf 32132931215) (lf 32132931215)) (node (lf 121453) (lf 6697968228399112) (lf 121453) (lf 121453))) (node (node (lf 19499129481) (lf 215423) (lf 19499129481) (lf 19499129481)) (node (lf 32527697042) (lf 15421642156056) (lf 32527697042) (lf 32527697042)) (node (lf 6128138514200037396) (lf 14043770296378) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 32408720081) (lf 12116139991054) (lf 32408720081) (lf 32408720081))) (node (node (lf 42284685) (lf 30115938358) (lf 42284685) (lf 42284685)) (node (lf 17062194735) (lf 15414400696350) (lf 17062194735) (lf 17062194735)) (node (lf 114331) (lf 17482429034574) (lf 114331) (lf 114331)) (node (lf 130687) (lf 16239850215460) (lf 130687) (lf 130687)))) (node (node (node (lf 18106885) (lf 201009) (lf 8601226628356132) (lf 18106885)) (node (lf 61170341) (lf 14587878467600) (lf 61170341) (lf 61170341)) (node (lf 104011) (lf 27680349230) (lf 104011) (lf 104011)) (node (lf 60132005) (lf 16791473530418) (lf 60132005) (lf 60132005))) (node (node (lf 45423243) (lf 212315) (lf 8386962519522364) (lf 45423243)) (node (lf 8468586027) (lf 23117977624) (lf 8468586027) (lf 8468586027)) (node (lf 15192072783) (lf 34124394548) (lf 15192072783) (lf 15192072783)) (node (lf 31869737645) (lf 6624438924614668) (lf 31869737645) (lf 31869737645))) (node (node (lf 7330465535302792) (lf 31491608) (lf 7330465535302792) (lf 7330465535302792)) (node (lf 10844766129637396) (lf 7893140329486366) (lf 10844766129637396) (lf 10844766129637396)) (node (lf 36375) (lf 8953348182564922) (lf 36375) (lf 36375)) (node (lf 65924851) (lf 6626775655276558) (lf 65924851) (lf 65924851))) (node (node (lf 15143559836812) (lf 26894725192) (lf 15143559836812) (lf 15143559836812)) (node (lf 99907) (lf 23116930092) (lf 99907) (lf 99907)) (node (lf 59095757) (lf 17484844953696) (lf 59095757) (lf 59095757)) (node (lf 32825953) (lf 16240655521834) (lf 32825953) (lf 32825953)))) (node (node (node (lf 18619911) (lf 219447) (lf 7330466860392490) (lf 18619911)) (node (lf 5372023466279846922) (lf 7191375148781584) (lf 5372023466279846922) (lf 5372023466279846922)) (node (lf 5984022775292528652) (lf 34124396590) (lf 5984022775292528652) (lf 5984022775292528652)) (node (lf 8671741968485542) (lf 6202225919532040) (lf 8671741968485542) (lf 8671741968485542))) (node (node (lf 6316367371) (lf 201065) (lf 8598481338927166) (lf 6316367371)) (node (lf 14914706983) (lf 31483928) (lf 14914706983) (lf 14914706983)) (node (lf 28105874065) (lf 27411912758) (lf 28105874065) (lf 28105874065)) (node (lf 34288819943) (lf 8314800625960972) (lf 34288819943) (lf 34288819943))) (node (node (lf 9716666117399556) (lf 15416291016748) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 25416263339) (lf 21237884958) (lf 25416263339) (lf 25416263339)) (node (lf 23374409) (lf 15420037840968) (lf 23374409) (lf 23374409)) (node (lf 64342228) (lf 12116141563924) (lf 64342228) (lf 64342228))) (node (node (lf 7824008820894862) (lf 28505339988) (lf 7824008820894862) (lf 7824008820894862)) (node (lf 30791801541) (lf 12804940657708) (lf 30791801541) (lf 30791801541)) (node (lf 15491736383696) (lf 14525079255052) (lf 15491736383696) (lf 15491736383696)) (node (lf 208137) (lf 13081975487548) (lf 208137) (lf 208137))))) (node (node (node (node (lf 9735) (lf 213273) (lf 6203878945082404) (lf 9735)) (node (lf 84517) (lf 12801165242384) (lf 84517) (lf 84517)) (node (lf 9816541705) (lf 16515792429100) (lf 9816541705) (lf 9816541705)) (node (lf 118435) (lf 26348660292) (lf 118435) (lf 118435))) (node (node (lf 38081157) (lf 209223) (lf 6697286402335792) (lf 38081157)) (node (lf 6588484109) (lf 15412521648144) (lf 6588484109) (lf 6588484109)) (node (lf 8318657665534092) (lf 16519547359284) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 28628523) (lf 6204150064894984) (lf 28628523) (lf 28628523))) (node (node (lf 10876100109) (lf 215971) (lf 10876100109) (lf 10876100109)) (node (lf 7933291059) (lf 17479744648216) (lf 7933291059) (lf 7933291059)) (node (lf 8459670569717904) (lf 32567350) (lf 8459670569717904) (lf 8459670569717904)) (node (lf 15195230801) (lf 8175712404011020) (lf 15195230801) (lf 15195230801))) (node (node (lf 8140307) (lf 30115938356) (lf 8140307) (lf 8140307)) (node (lf 49641133) (lf 14040011151390) (lf 49641133) (lf 49641133)) (node (lf 42523) (lf 17482160599116) (lf 42523) (lf 42523)) (node (lf 66975467) (lf 7331288541329428) (lf 66975467) (lf 66975467)))) (node (node (node (lf 99987) (lf 208165) (lf 8597103459721252) (lf 99987)) (node (lf 30913938566) (lf 7893138450438160) (lf 30913938566) (lf 30913938566)) (node (lf 28104297097) (lf 14181197181998) (lf 28104297097) (lf 28104297097)) (node (lf 30722629) (lf 14525086070822) (lf 30722629) (lf 30722629))) (node (node (lf 53288587) (lf 212309) (lf 8601228238968880) (lf 53288587)) (node (lf 31855040141) (lf 14177439071256) (lf 31855040141) (lf 31855040141)) (node (lf 7825252091006094) (lf 16521157978164) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 14656248365) (lf 8316449356544008) (lf 14656248365) (lf 14656248365))) (node (node (lf 21647138441) (lf 51179555) (lf 21647138441) (lf 21647138441)) (node (lf 8201201173) (lf 16522768597016) (lf 8201201173) (lf 8201201173)) (node (lf 32941386437) (lf 14181209250874) (lf 32941386437) (lf 32941386437)) (node (lf 16593399697584) (lf 14315163262990) (lf 16593399697584) (lf 16593399697584))) (node (node (lf 42281613) (lf 51181622) (lf 42281613) (lf 42281613)) (node (lf 66944699) (lf 16513913380894) (lf 66944699) (lf 66944699)) (node (lf 128715) (lf 15421649502292) (lf 128715) (lf 128715)) (node (lf 17557085600958) (lf 12116950016038) (lf 17557085600958) (lf 17557085600958)))) (node (node (node (lf 51712645) (lf 197939) (lf 8597103728156710) (lf 51712645)) (node (lf 90761) (lf 19359885328) (lf 90761) (lf 90761)) (node (lf 54368971) (lf 28485658670) (lf 54368971) (lf 54368971)) (node (lf 31248999) (lf 15971287879740) (lf 31248999) (lf 31248999))) (node (node (lf 27552717445) (lf 211297) (lf 8317006091683900) (lf 27552717445)) (node (lf 6589009423) (lf 30089960472) (lf 6589009423) (lf 6589009423)) (node (lf 15187876425) (lf 14181197182006) (lf 15187876425) (lf 15187876425)) (node (lf 16524545464492) (lf 11703822603276) (lf 16524545464492) (lf 16524545464492))) (node (node (lf 4938833749578622995) (lf 34142485528) (lf 4938833749578622995) (lf 4938833749578622995)) (node (lf 10915272581729302) (lf 12803044301854) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 111303) (lf 7262026287585352) (lf 111303) (lf 111303)) (node (lf 16807945781) (lf 6697969033705486) (lf 16807945781) (lf 16807945781))) (node (node (lf 10069194215795726) (lf 27431596108) (lf 10069194215795726) (lf 10069194215795726)) (node (lf 102083) (lf 15416273430572) (lf 102083) (lf 102083)) (node (lf 113357) (lf 17486992439408) (lf 113357) (lf 113357)) (node (lf 199939) (lf 12942925920304) (lf 199939) (lf 199939)))) (node (node (node (lf 52236935) (lf 215355) (lf 6626916852327466) (lf 52236935)) (node (lf 16105367230114) (lf 13763254194192) (lf 16105367230114) (lf 16105367230114)) (node (lf 28105348749) (lf 28476206132) (lf 28105348749) (lf 28105348749)) (node (lf 16270021193) (lf 6624850704607240) (lf 16270021193) (lf 16270021193))) (node (node (lf 21378702987) (lf 199021) (lf 21378702987) (lf 21378702987)) (node (lf 90673) (lf 27400367128) (lf 90673) (lf 90673)) (node (lf 30253883025) (lf 16520352668726) (lf 30253883025) (lf 30253883025)) (node (lf 17487022118118) (lf 6274519346467852) (lf 17487022118118) (lf 17487022118118))) (node (node (lf 77335) (lf 23128242220) (lf 77335) (lf 77335)) (node (lf 25684694683) (lf 13765120650270) (lf 25684694683) (lf 25684694683)) (node (lf 31769177) (lf 16519550525512) (lf 31769177) (lf 31769177)) (node (lf 31780407) (lf 16239310198804) (lf 31780407) (lf 31780407))) (node (node (lf 59064991) (lf 30097326115) (lf 59064991) (lf 59064991)) (node (lf 8036632260609156) (lf 8458016311513132) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 15491735330976) (lf 14525079779342) (lf 15491735330976) (lf 15491735330976)) (node (lf 199949) (lf 16243071440956) (lf 199949) (lf 199949))))) (node (node (node (node (lf 71301) (lf 220441) (lf 6626366291203108) (lf 71301)) (node (lf 10280715586651140) (lf 19359870992) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 14114132549) (lf 28476205102) (lf 14114132549) (lf 14114132549)) (node (lf 124611) (lf 32807665780) (lf 124611) (lf 124611))) (node (node (lf 71179) (lf 216393) (lf 6909079831214128) (lf 71179)) (node (lf 14642600461) (lf 16512034332688) (lf 14642600461) (lf 14642600461)) (node (lf 6020685853485732934) (lf 14595931543604) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 65919723) (lf 8315212405953544) (lf 65919723) (lf 65919723))) (node (node (lf 6581131785) (lf 201607) (lf 6581131785) (lf 6581131785)) (node (lf 15449482771) (lf 17481623703576) (lf 15449482771) (lf 15449482771)) (node (lf 42515) (lf 7895068232945722) (lf 42515) (lf 42515)) (node (lf 29676113) (lf 8598062311177228) (lf 29676113) (lf 29676113))) (node (node (lf 79507) (lf 51179572) (lf 79507) (lf 79507)) (node (lf 97855) (lf 14177451154462) (lf 97855) (lf 97855)) (node (lf 6237280849675981850) (lf 14596210468942) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 17488499299514) (lf 11704364717092) (lf 17488499299514) (lf 17488499299514)))) (node (node (node (lf 5509637) (lf 207143) (lf 8597240898675748) (lf 5509637)) (node (lf 61165221) (lf 19341532176) (lf 61165221) (lf 61165221)) (node (lf 29180138121) (lf 15420031537198) (lf 29180138121) (lf 29180138121)) (node (lf 64344805) (lf 15349989276714) (lf 64344805) (lf 64344805))) (node (node (lf 10339228171) (lf 221525) (lf 8386823738390578) (lf 10339228171)) (node (lf 31855037069) (lf 21237873688) (lf 31855037069) (lf 31855037069)) (node (lf 107089) (lf 16522768597044) (lf 107089) (lf 107089)) (node (lf 6561189211801688108) (lf 8598061774306312) (lf 6561189211801688108) (lf 6561189211801688108))) (node (node (lf 23794621065) (lf 26210267152) (lf 23794621065) (lf 23794621065)) (node (lf 15717393941) (lf 32243769368) (lf 15717393941) (lf 15717393941)) (node (lf 7755433910044820) (lf 14593526114362) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16593130201264) (lf 16789064443918) (lf 16593130201264) (lf 16593130201264))) (node (node (lf 58016397) (lf 16518895689786) (lf 58016397) (lf 58016397)) (node (lf 97981) (lf 17475986585630) (lf 97981) (lf 97981)) (node (lf 113245) (lf 8953351672225876) (lf 113245) (lf 113245)) (node (lf 33356409) (lf 16789874468902) (lf 33356409) (lf 33356409)))) (node (node (node (lf 43330181) (lf 211253) (lf 8175715893671974) (lf 43330181)) (node (lf 15966584522888) (lf 19358837776) (lf 15966584522888) (lf 15966584522888)) (node (lf 54367883) (lf 30096277550) (lf 54367883) (lf 54367883)) (node (lf 27037223) (lf 16385215355964) (lf 27037223) (lf 27037223))) (node (node (lf 45423237) (lf 220075) (lf 8317830725410876) (lf 45423237)) (node (lf 14911036943) (lf 14182424) (lf 14911036943) (lf 14911036943)) (node (lf 15187876369) (lf 24995984438) (lf 15187876369) (lf 15187876369)) (node (lf 17075330639) (lf 16239308101644) (lf 17075330639) (lf 17075330639))) (node (node (lf 47003283) (lf 14594742986782) (lf 47003283) (lf 47003283)) (node (lf 8471209515) (lf 21220583454) (lf 8471209515) (lf 8471209515)) (node (lf 114375) (lf 14045649344584) (lf 114375) (lf 114375)) (node (lf 16807930421) (lf 8316450161850382) (lf 16807930421) (lf 16807930421))) (node (node (lf 5155429569463331854) (lf 27691642958) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 13578312261) (lf 13766999698476) (lf 13578312261) (lf 13578312261)) (node (lf 48671) (lf 14525078206472) (lf 48671) (lf 48671)) (node (lf 207763) (lf 15966582919216) (lf 207763) (lf 207763)))) (node (node (node (lf 52252295) (lf 203069) (lf 6697972791801898) (lf 52252295)) (node (lf 88621) (lf 8458287431325712) (lf 88621) (lf 88621)) (node (lf 31864494789) (lf 32533556) (lf 31864494789) (lf 31864494789)) (node (lf 12674635349150792) (lf 12116138418184) (lf 12674635349150792) (lf 12674635349150792))) (node (node (lf 27824824975) (lf 197999) (lf 27824824975) (lf 27824824975)) (node (lf 15179471377) (lf 32241642520) (lf 15179471377) (lf 15179471377)) (node (lf 28105347729) (lf 15421642156086) (lf 28105347729) (lf 28105347729)) (node (lf 17486886587598) (lf 8596687921632268) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 14429703) (lf 30115938350) (lf 14429703) (lf 14429703)) (node (lf 8809175004832938) (lf 15414394383390) (lf 8809175004832938) (lf 8809175004832938)) (node (lf 31765017) (lf 17481623730248) (lf 31765017) (lf 31765017)) (node (lf 66973427) (lf 6274108103346196) (lf 66973427) (lf 66973427))) (node (node (lf 82577) (lf 17484863044704) (lf 82577) (lf 82577)) (node (lf 27041351) (lf 7895478670761004) (lf 27041351) (lf 27041351)) (node (lf 54887) (lf 28363014180) (lf 54887) (lf 54887)) (node (lf 211217) (lf 14319194513470) (lf 211217) (lf 211217))))) (node (node (node (node (lf 71303) (lf 217375) (lf 8315216164049956) (lf 71303)) (node (lf 15691169481860) (lf 10877018848272) (lf 15691169481860) (lf 15691169481860)) (node (lf 5912387943877872708) (lf 32532526) (lf 5912387943877872708) (lf 5912387943877872708)) (node (lf 117349) (lf 15348377084964) (lf 117349) (lf 117349))) (node (node (lf 19668491) (lf 210255) (lf 8386823469955120) (lf 19668491)) (node (lf 14645746189) (lf 17474107537424) (lf 14645746189) (lf 14645746189)) (node (lf 6020685853350202382) (lf 27412961332) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 62772939) (lf 8597099701624840) (lf 62772939) (lf 62772939))) (node (node (lf 9575649051678728) (lf 219517) (lf 9575649051678728) (lf 9575649051678728)) (node (lf 5516420955041973266) (lf 16520352668696) (lf 5516420955041973266) (lf 5516420955041973266)) (node (lf 108179) (lf 8950599403475002) (lf 108179) (lf 108179)) (node (lf 32409246417) (lf 8319473550413836) (lf 32409246417) (lf 32409246417))) (node (node (lf 41760395) (lf 51181620) (lf 41760395) (lf 41760395)) (node (lf 8471207455) (lf 14589766969374) (lf 8471207455) (lf 8471207455)) (node (lf 128733) (lf 16520354783310) (lf 128733) (lf 128733)) (node (lf 32823869) (lf 13078754262052) (lf 32823869) (lf 32823869)))) (node (node (node (lf 9705989) (lf 203051) (lf 8175715625236516) (lf 9705989)) (node (lf 119463) (lf 16512031153168) (lf 119463) (lf 119463)) (node (lf 8177095005538440) (lf 16520084232238) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 62245573) (lf 15349722413104) (lf 62245573) (lf 62245573))) (node (node (lf 9434640309031940) (lf 217431) (lf 8598479728314418) (lf 9434640309031940)) (node (lf 8316454742348940) (lf 13766999693336) (lf 8316454742348940) (lf 8316454742348940)) (node (lf 10892384785) (lf 32243769396) (lf 10892384785) (lf 10892384785)) (node (lf 32408721069) (lf 8317823746088968) (lf 32408721069) (lf 32408721069))) (node (node (lf 28093784713) (lf 26221245464) (lf 28093784713) (lf 28093784713)) (node (lf 15717386773) (lf 34124394520) (lf 15717386773) (lf 15717386773)) (node (lf 45639) (lf 15418159841338) (lf 45639) (lf 45639)) (node (lf 6669628066400871474) (lf 8314938333350926) (lf 6669628066400871474) (lf 6669628066400871474))) (node (node (lf 58030733) (lf 26221279290) (lf 58030733) (lf 58030733)) (node (lf 96945) (lf 14179318127660) (lf 96945) (lf 96945)) (node (lf 24422989) (lf 16522770702432) (lf 24422989) (lf 24422989)) (node (lf 33354337) (lf 13079559568426) (lf 33354337) (lf 33354337)))) (node (node (node (lf 3936775) (lf 220469) (lf 8390120662685734) (lf 3936775)) (node (lf 14376786475) (lf 7894100523119632) (lf 14376786475) (lf 14376786475)) (node (lf 14651005509) (lf 32244817966) (lf 14651005509) (lf 14651005509)) (node (lf 62770887) (lf 6624300948789256) (lf 62770887) (lf 62770887))) (node (node (lf 73231) (lf 202083) (lf 8389848737566780) (lf 73231)) (node (lf 8468059663) (lf 27669325848) (lf 8468059663) (lf 8468059663)) (node (lf 6056784125626454032) (lf 26876088374) (lf 6056784125626454032) (lf 6056784125626454032)) (node (lf 6597710796861000750) (lf 6274107029604364) (lf 6597710796861000750) (lf 6597710796861000750))) (node (node (lf 11422411283) (lf 21918971934) (lf 11422411283) (lf 11422411283)) (node (lf 5660817894048289818) (lf 14177439082526) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126615) (lf 14595404113992) (lf 126615) (lf 126615)) (node (lf 64349412) (lf 8390117441460238) (lf 64349412) (lf 64349412))) (node (node (lf 25677344399) (lf 15421668114516) (lf 25677344399) (lf 25677344399)) (node (lf 28642218693) (lf 23117982764) (lf 28642218693) (lf 28642218693)) (node (lf 114335) (lf 14521858017292) (lf 114335) (lf 114335)) (node (lf 222127) (lf 12943194355762) (lf 222127) (lf 222127)))) (node (node (node (lf 9802355207) (lf 198981) (lf 8316453919946794) (lf 9802355207)) (node (lf 14642600491) (lf 14175571057680) (lf 14642600491) (lf 14642600491)) (node (lf 31864494733) (lf 14593515615284) (lf 31864494733) (lf 31864494733)) (node (lf 32407669449) (lf 13490527963144) (lf 32407669449) (lf 32407669449))) (node (node (lf 7258857692533894) (lf 212339) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 20905766180880) (lf 13768878748696) (lf 20905766180880) (lf 20905766180880)) (node (lf 32405562057) (lf 17483234322486) (lf 32405562057) (lf 32405562057)) (node (lf 15195757137) (lf 8174887770284044) (lf 15195757137) (lf 15195757137))) (node (node (lf 3361483273) (lf 42793006) (lf 3361483273) (lf 3361483273)) (node (lf 96829) (lf 7049677465744414) (lf 96829) (lf 96829)) (node (lf 48733) (lf 14595940984908) (lf 48733) (lf 48733)) (node (lf 31779417) (lf 6204151675507732) (lf 31779417) (lf 31779417))) (node (node (lf 18979) (lf 42793080) (lf 18979) (lf 18979)) (node (lf 60658375) (lf 14591646017580) (lf 60658375) (lf 60658375)) (node (lf 118501) (lf 23664305712) (lf 118501) (lf 118501)) (node (lf 210195) (lf 16244145182788) (lf 210195) (lf 210195)))))) (node (node (node (node (node (lf 5637) (lf 206101) (lf 16386415975528) (lf 5637)) (node (lf 85667) (lf 34142485628) (lf 85667) (lf 85667)) (node (lf 102985) (lf 15416280793132) (lf 102985) (lf 102985)) (node (lf 120551) (lf 29979918396) (lf 120551) (lf 120551))) (node (node (lf 9293625257364484) (lf 209221) (lf 8319477576945706) (lf 9293625257364484)) (node (lf 14645746219) (lf 14587888969744) (lf 14645746219) (lf 14645746219)) (node (lf 7754883078391948) (lf 14045636759604) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 120427) (lf 7329637663262728) (lf 120427) (lf 120427))) (node (node (lf 74257) (lf 211321) (lf 74257) (lf 74257)) (node (lf 123569) (lf 16517668303896) (lf 123569) (lf 123569)) (node (lf 7895689420968080) (lf 32243769398) (lf 7895689420968080) (lf 7895689420968080)) (node (lf 29679185) (lf 6697968765270028) (lf 29679185) (lf 29679185))) (node (node (lf 19253271211016) (lf 30089963555) (lf 19253271211016) (lf 19253271211016)) (node (lf 21723557161004) (lf 12803061609502) (lf 21723557161004) (lf 21723557161004)) (node (lf 63071) (lf 8952251086848076) (lf 63071) (lf 63071)) (node (lf 33355379) (lf 6626913899537428) (lf 33355379) (lf 33355379)))) (node (node (node (lf 83595) (lf 202021) (lf 7330466055086116) (lf 83595)) (node (lf 10351222040579618) (lf 11839089432592) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 28104298121) (lf 34124360750) (lf 28104298121) (lf 28104298121)) (node (lf 30726757) (lf 16246159497252) (lf 30726757) (lf 30726757))) (node (node (lf 53287563) (lf 221519) (lf 8389847126954032) (lf 53287563)) (node (lf 31855040165) (lf 12803044293656) (lf 31855040165) (lf 31855040165)) (node (lf 32132404879) (lf 27681397812) (lf 32132404879) (lf 32132404879)) (node (lf 16806894157) (lf 6909074462504968) (lf 16806894157) (lf 16806894157))) (node (node (lf 21647138445) (lf 217471) (lf 21647138445) (lf 21647138445)) (node (lf 16655124874386) (lf 28485658648) (lf 16655124874386) (lf 16655124874386)) (node (lf 6128983214411523092) (lf 7473268081597498) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 32408720049) (lf 12940773718030) (lf 32408720049) (lf 32408720049))) (node (node (lf 49627803) (lf 42790966) (lf 49627803) (lf 49627803)) (node (lf 17062194719) (lf 15414401744926) (lf 17062194719) (lf 17062194719)) (node (lf 108235) (lf 17482429036622) (lf 108235) (lf 108235)) (node (lf 6885977045520137278) (lf 16377289169956) (lf 6885977045520137278) (lf 6885977045520137278)))) (node (node (node (lf 37032581) (lf 203057) (lf 6626366559638566) (lf 37032581)) (node (lf 84617) (lf 15412515334160) (lf 84617) (lf 84617)) (node (lf 20748875) (lf 27681397806) (lf 20748875) (lf 20748875)) (node (lf 8601235784829092) (lf 16791473536562) (lf 8601235784829092) (lf 8601235784829092))) (node (node (lf 53811851) (lf 218459) (lf 8598068753628220) (lf 53811851)) (node (lf 6589011471) (lf 17477865592856) (lf 6589011471) (lf 6589011471)) (node (lf 13040393745) (lf 34124396596) (lf 13040393745) (lf 13040393745)) (node (lf 16524545476812) (lf 5991532539160588) (lf 16524545476812) (lf 16524545476812))) (node (node (lf 7330465535301768) (lf 51179544) (lf 7330465535301768) (lf 7330465535301768)) (node (lf 8470160935) (lf 11840987879454) (lf 8470160935) (lf 8470160935)) (node (lf 6165082517612825622) (lf 24997064762) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 64874163) (lf 8597100506931214) (lf 64874163) (lf 64874163))) (node (node (lf 15143558260876) (lf 26894727240) (lf 15143558260876) (lf 15143558260876)) (node (lf 35395) (lf 23117978668) (lf 35395) (lf 35395)) (node (lf 115421) (lf 17484844955744) (lf 115421) (lf 115421)) (node (lf 31777377) (lf 16378094476330) (lf 31777377) (lf 31777377)))) (node (node (node (lf 18632199) (lf 220471) (lf 8174891796815914) (lf 18632199)) (node (lf 5372024291182003210) (lf 7261743893483536) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5984586550283113484) (lf 26862447668) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 119401) (lf 6624438387743752) (lf 119401) (lf 119401))) (node (node (lf 10611334667) (lf 202089) (lf 8601230118017086) (lf 10611334667)) (node (lf 14910508559) (lf 32532504) (lf 14910508559) (lf 14910508559)) (node (lf 32401366729) (lf 27412961334) (lf 32401366729) (lf 32401366729)) (node (lf 32409243343) (lf 8596275604768780) (lf 32409243343) (lf 32409243343))) (node (node (lf 55913107) (lf 15419380383788) (lf 55913107) (lf 55913107)) (node (lf 33738290867) (lf 21238933534) (lf 33738290867) (lf 33738290867)) (node (lf 31765077) (lf 15420038889544) (lf 31765077) (lf 31765077)) (node (lf 126583) (lf 12253580518420) (lf 126583) (lf 126583))) (node (node (lf 7824008685366414) (lf 16522790363232) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8036632798268098) (lf 7261747651579948) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 7931769028452512) (lf 15349712975884) (lf 7931769028452512) (lf 7931769028452512)) (node (lf 212235) (lf 13494292351036) (lf 212235) (lf 212235))))) (node (node (node (node (lf 34311) (lf 214297) (lf 6626091413294116) (lf 34311)) (node (lf 10277415978025988) (lf 14587878453264) (lf 10277415978025988) (lf 10277415978025988)) (node (lf 14114132551) (lf 23118016556) (lf 14114132551) (lf 14114132551)) (node (lf 124651) (lf 26348666436) (lf 124651) (lf 124651))) (node (node (lf 52761221) (lf 211273) (lf 8315767530480688) (lf 52761221)) (node (lf 14642600485) (lf 15412522696720) (lf 14642600485) (lf 14642600485)) (node (lf 8318658068973708) (lf 26875039796) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 29152811) (lf 6626362533106696) (lf 29152811) (lf 29152811))) (node (node (lf 6581132809) (lf 219513) (lf 6581132809) (lf 6581132809)) (node (lf 15449483827) (lf 14045636759576) (lf 15449483827) (lf 15449483827)) (node (lf 8459670569193616) (lf 34124394550) (lf 8459670569193616) (lf 8459670569193616)) (node (lf 15195230769) (lf 8316449893414924) (lf 15195230769) (lf 15195230769))) (node (node (lf 8140299) (lf 31483939) (lf 8140299) (lf 8140299)) (node (lf 96955) (lf 14040012199966) (lf 96955) (lf 96955)) (node (lf 63051) (lf 17482160601164) (lf 63051) (lf 63051)) (node (lf 66975419) (lf 8597925945964564) (lf 66975419) (lf 66975419)))) (node (node (node (lf 6836920372497540) (lf 197927) (lf 6626916047021092) (lf 6836920372497540)) (node (lf 46485157) (lf 11839108831248) (lf 46485157) (lf 46485157)) (node (lf 31329718981) (lf 15418152481838) (lf 31329718981) (lf 31329718981)) (node (lf 30722597) (lf 15349719791654) (lf 30722597) (lf 30722597))) (node (node (lf 44906123) (lf 214357) (lf 8601365677923376) (lf 44906123)) (node (lf 31856089741) (lf 14589757504536) (lf 31856089741) (lf 31856089741)) (node (lf 8389164252632206) (lf 28485658676) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 16805829165) (lf 8386818101245960) (lf 16805829165) (lf 16805829165))) (node (node (lf 28089589385) (lf 13421542128656) (lf 28089589385) (lf 28089589385)) (node (lf 15719492147) (lf 30096277528) (lf 15719492147) (lf 15719492147)) (node (lf 32941386389) (lf 7895892866672698) (lf 32941386389) (lf 32941386389)) (node (lf 8495820645179568) (lf 15964430716942) (lf 8495820645179568) (lf 8495820645179568))) (node (node (lf 49627797) (lf 13770116599866) (lf 49627797) (lf 49627797)) (node (lf 66944671) (lf 8953344424468510) (lf 66944671) (lf 66944671)) (node (lf 104091) (lf 8952252160589908) (lf 104091) (lf 104091)) (node (lf 17557083503806) (lf 12941583743014) (lf 17557083503806) (lf 17557083503806)))) (node (node (node (lf 39131781) (lf 199987) (lf 6697972254930982) (lf 39131781)) (node (lf 119473) (lf 17474107500560) (lf 119473) (lf 119473)) (node (lf 61709003) (lf 28486707246) (lf 61709003) (lf 61709003)) (node (lf 27577927) (lf 16246165788732) (lf 27577927) (lf 27577927))) (node (node (lf 45425293) (lf 213345) (lf 8387374836385852) (lf 45425293)) (node (lf 14911036967) (lf 31480856) (lf 14911036967) (lf 14911036967)) (node (lf 10891858449) (lf 14593515615286) (lf 10891858449) (lf 10891858449)) (node (lf 16317982808236) (lf 12116139466764) (lf 16317982808236) (lf 16317982808236))) (node (node (lf 39660179) (lf 13425303909406) (lf 39660179) (lf 39660179)) (node (lf 95803) (lf 15414394379294) (lf 95803) (lf 95803)) (node (lf 126681) (lf 7895344989902920) (lf 126681) (lf 126681)) (node (lf 16808995413) (lf 6909075267811342) (lf 16808995413) (lf 16808995413))) (node (node (lf 10069198377858070) (lf 27431598156) (lf 10069198377858070) (lf 10069198377858070)) (node (lf 104131) (lf 16515789252652) (lf 104131) (lf 104131)) (node (lf 49759) (lf 34124396664) (lf 49759) (lf 49759)) (node (lf 201607) (lf 13080364874800) (lf 201607) (lf 201607)))) (node (node (node (lf 39657095) (lf 219451) (lf 6697285597029418) (lf 39657095)) (node (lf 16103487915146) (lf 13763255242768) (lf 16103487915146) (lf 16103487915146)) (node (lf 31863445189) (lf 30089964596) (lf 31863445189) (lf 31863445189)) (node (lf 12674635349150820) (lf 7328538151626760) (lf 12674635349150820) (lf 12674635349150820))) (node (node (lf 27821153931) (lf 200045) (lf 27821153931) (lf 27821153931)) (node (lf 6589012497) (lf 27669326872) (lf 6589012497) (lf 6589012497)) (node (lf 32401366673) (lf 27680349238) (lf 32401366673) (lf 32401366673)) (node (lf 16524813913294) (lf 6626363069977612) (lf 16524813913294) (lf 16524813913294))) (node (node (lf 8139287) (lf 26217609260) (lf 8139287) (lf 8139287)) (node (lf 33738815147) (lf 14039999605790) (lf 33738815147) (lf 33738815147)) (node (lf 25473561) (lf 8953350061613128) (lf 25473561) (lf 25473561)) (node (lf 31254071) (lf 16789066016788) (lf 31254071) (lf 31254071))) (node (node (lf 42286737) (lf 30107564128) (lf 42286737) (lf 42286737)) (node (lf 8036632797480068) (lf 13767012290604) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 52837) (lf 15349981936654) (lf 52837) (lf 52837)) (node (lf 203021) (lf 16380510395452) (lf 203021) (lf 203021))))) (node (node (node (node (lf 75397) (lf 210207) (lf 6696735035905060) (lf 75397)) (node (lf 45435525) (lf 17474107486224) (lf 45435525) (lf 45435525)) (node (lf 10890807817) (lf 30089963566) (lf 10890807817) (lf 10890807817)) (node (lf 124579) (lf 15347303339044) (lf 124579) (lf 124579))) (node (node (lf 3938827) (lf 211277) (lf 7331292299425840) (lf 3938827)) (node (lf 8199096845) (lf 8953342545420304) (lf 8199096845) (lf 8199096845)) (node (lf 6020121941324106766) (lf 15420568410164) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 62248651) (lf 6626774849970184) (lf 62248651) (lf 62248651))) (node (node (lf 10876099081) (lf 211325) (lf 10876099081) (lf 10876099081)) (node (lf 5514450355327091730) (lf 16520084232216) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 109267) (lf 8458018190561338) (lf 109267) (lf 109267)) (node (lf 29676081) (lf 8176262159829004) (lf 29676081) (lf 29676081))) (node (node (lf 79499) (lf 32532515) (lf 79499) (lf 79499)) (node (lf 8471211567) (lf 8951007962242078) (lf 8471211567) (lf 8471211567)) (node (lf 114397) (lf 8459670142369870) (lf 114397) (lf 114397)) (node (lf 32831037) (lf 12116681580580) (lf 32831037) (lf 32831037)))) (node (node (node (lf 9703941) (lf 208167) (lf 6697971986495524) (lf 9703941)) (node (lf 90791) (lf 12801165253648) (lf 90791) (lf 90791)) (node (lf 31327621769) (lf 26875039790) (lf 31327621769) (lf 31327621769)) (node (lf 61196997) (lf 15352405205034) (lf 61196997) (lf 61196997))) (node (node (lf 10346570253) (lf 210263) (lf 8597929972496434) (lf 10346570253)) (node (lf 31859235469) (lf 21238922264) (lf 31859235469) (lf 31859235469)) (node (lf 10892384841) (lf 30096277556) (lf 10892384841) (lf 10892384841)) (node (lf 6561611424266754092) (lf 7331836686534664) (lf 6561611424266754092) (lf 6561611424266754092))) (node (node (lf 28089588361) (lf 21915301904) (lf 28089588361) (lf 28089588361)) (node (lf 8201194005) (lf 32244817944) (lf 8201194005) (lf 8201194005)) (node (lf 8600134121530516) (lf 8951424037201978) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 124531) (lf 6625951021549582) (lf 124531) (lf 124531))) (node (node (lf 49621645) (lf 25007288378) (lf 49621645) (lf 49621645)) (node (lf 97969) (lf 23099104300) (lf 97969) (lf 97969)) (node (lf 25475669) (lf 28486725716) (lf 25475669) (lf 25475669)) (node (lf 33356401) (lf 12117486886954) (lf 33356401) (lf 33356401)))) (node (node (node (lf 51718789) (lf 212277) (lf 8316453383075878) (lf 51718789)) (node (lf 87595) (lf 19359886352) (lf 87595) (lf 87595)) (node (lf 8247326714725514) (lf 30097326126) (lf 8247326714725514) (lf 8247326714725514)) (node (lf 62771943) (lf 16797532219452) (lf 62771943) (lf 62771943))) (node (node (lf 53811845) (lf 221537) (lf 8388199470112828) (lf 53811845)) (node (lf 8468059687) (lf 24979728408) (lf 8468059687) (lf 8468059687)) (node (lf 13040390673) (lf 24997033014) (lf 13040390673) (lf 13040390673)) (node (lf 15195741743) (lf 5851894561392652) (lf 15195741743) (lf 15195741743))) (node (node (lf 7400970914441363) (lf 15419376713758) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 5658706694147429402) (lf 12803044304926) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 126687) (lf 8458432386473032) (lf 126687) (lf 126687)) (node (lf 6705586425683814452) (lf 8386818906552334) (lf 6705586425683814452) (lf 6705586425683814452))) (node (node (lf 21650814607) (lf 27700031566) (lf 21650814607) (lf 21650814607)) (node (lf 5840188786643076100) (lf 14591636565036) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 115423) (lf 14527762571272) (lf 115423) (lf 115423)) (node (lf 208131) (lf 16241460828208) (lf 208131) (lf 208131)))) (node (node (node (lf 6977933276680327) (lf 205117) (lf 6909079025907754) (lf 6977933276680327)) (node (lf 6588487205) (lf 7473262444452880) (lf 6588487205) (lf 6588487205)) (node (lf 28105345677) (lf 34124360756) (lf 28105345677) (lf 28105345677)) (node (lf 12674635349149768) (lf 12253577372680) (lf 12674635349149768) (lf 12674635349149768))) (node (node (lf 27824823947) (lf 205711) (lf 27824823947) (lf 27824823947)) (node (lf 20905766181932) (lf 31484952) (lf 20905766181932) (lf 20905766181932)) (node (lf 32405562061) (lf 16521157978166) (lf 32405562061) (lf 32405562061)) (node (lf 123505) (lf 6274931663331340) (lf 123505) (lf 123505))) (node (node (lf 41758355) (lf 32263430190) (lf 41758355) (lf 41758355)) (node (lf 8809175004832922) (lf 16513910205470) (lf 8809175004832922) (lf 8809175004832922)) (node (lf 59093717) (lf 7895482965728332) (lf 59093717) (lf 59093717)) (node (lf 66973415) (lf 6625951826855956) (lf 66973415) (lf 66973415))) (node (node (lf 59064977) (lf 32263434352) (lf 59064977) (lf 59064977)) (node (lf 27037191) (lf 14179329154092) (lf 27037191) (lf 27037191)) (node (lf 58987) (lf 29973626916) (lf 58987) (lf 58987)) (node (lf 215313) (lf 15968461967422) (lf 215313) (lf 215313))))) (node (node (node (node (lf 75399) (lf 218399) (lf 8596691142857764) (lf 75399)) (node (lf 85543) (lf 6555170228419600) (lf 85543) (lf 85543)) (node (lf 5911824443228325896) (lf 34124359726) (lf 5911824443228325896) (lf 5911824443228325896)) (node (lf 28627557) (lf 14525085546532) (lf 28627557) (lf 28627557))) (node (node (lf 4794436536768141323) (lf 213327) (lf 8597929704060976) (lf 4794436536768141323)) (node (lf 23801976461) (lf 11840967949336) (lf 23801976461) (lf 23801976461)) (node (lf 32132931275) (lf 14596199980084) (lf 32132931275) (lf 32132931275)) (node (lf 62772907) (lf 6626912288924680) (lf 62772907) (lf 62772907))) (node (node (lf 9575653213215756) (lf 221565) (lf 9575653213215756) (lf 9575653213215756)) (node (lf 5516420955310408722) (lf 27680349208) (lf 5516420955310408722) (lf 5516420955310408722)) (node (lf 109141) (lf 7473130642643002) (lf 109141) (lf 109141)) (node (lf 32409246385) (lf 8601223407130636) (lf 32409246385) (lf 32409246385))) (node (node (lf 49102491) (lf 34134096948) (lf 49102491) (lf 49102491)) (node (lf 17062196783) (lf 14589768017950) (lf 17062196783) (lf 17062196783)) (node (lf 113307) (lf 16520355831886) (lf 113307) (lf 113307)) (node (lf 32815677) (lf 13491071125540) (lf 32815677) (lf 32815677)))) (node (node (node (lf 18094597) (lf 208171) (lf 8316453114640420) (lf 18094597)) (node (lf 61165193) (lf 19358833680) (lf 61165193) (lf 61165193)) (node (lf 8177644761352328) (lf 27411912750) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 62245541) (lf 16246162642992) (lf 62245541) (lf 62245541))) (node (node (lf 9434640309819908) (lf 218455) (lf 7331431348993084) (lf 9434640309819908)) (node (lf 8316454338906252) (lf 14591636559896) (lf 8316454338906252) (lf 8316454338906252)) (node (lf 13040393801) (lf 32244817972) (lf 13040393801) (lf 13040393801)) (node (lf 32408718029) (lf 8388192490790920) (lf 32408718029) (lf 32408718029))) (node (node (lf 6203464102779016) (lf 30107549720) (lf 6203464102779016) (lf 6203464102779016)) (node (lf 10844766129644580) (lf 34124396568) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 45591) (lf 8952248670928954) (lf 45591) (lf 45591)) (node (lf 64875251) (lf 8596413312158734) (lf 64875251) (lf 64875251))) (node (node (lf 12940776908940) (lf 14045667956808) (lf 12940776908940) (lf 12940776908940)) (node (lf 96929) (lf 14591636560940) (lf 96929) (lf 96929)) (node (lf 32815701) (lf 16522771751008) (lf 32815701) (lf 32815701)) (node (lf 33350241) (lf 13491876431914) (lf 33350241) (lf 33350241)))) (node (node (node (lf 10228231) (lf 210231) (lf 6274935689863210) (lf 10228231)) (node (lf 7931188747) (lf 12801181512720) (lf 7931188747) (lf 7931188747)) (node (lf 10891856397) (lf 17486992433198) (lf 10891856397) (lf 10891856397)) (node (lf 62770855) (lf 7327988395808776) (lf 62770855) (lf 62770855))) (node (node (lf 6316368399) (lf 207203) (lf 8390123615475772) (lf 6316368399)) (node (lf 14914706987) (lf 28476205080) (lf 14914706987) (lf 14914706987)) (node (lf 28105874121) (lf 17481623703606) (lf 28105874121) (lf 28105874121)) (node (lf 6597218146260130862) (lf 6625950753114124) (lf 6597218146260130862) (lf 6597218146260130862))) (node (node (lf 11415071237) (lf 26213939230) (lf 11415071237) (lf 11415071237)) (node (lf 5660817893911712794) (lf 14589757515806) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 8670640303869078) (lf 14595405162568) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 64349396) (lf 8601223675566094) (lf 64349396) (lf 64349396))) (node (node (lf 7821947101064334) (lf 28496949332) (lf 7821947101064334) (lf 7821947101064334)) (node (lf 30789702341) (lf 17477865597996) (lf 30789702341) (lf 30789702341)) (node (lf 115297) (lf 15346491738124) (lf 115297) (lf 115297)) (node (lf 198921) (lf 13080633310258) (lf 198921) (lf 198921)))) (node (node (node (lf 9804452359) (lf 200005) (lf 8386822664648746) (lf 9804452359)) (node (lf 8199099941) (lf 14175572106256) (lf 8199099941) (lf 8199099941)) (node (lf 31867640517) (lf 15418152481844) (lf 31867640517) (lf 31867640517)) (node (lf 63296229) (lf 14315161690120) (lf 63296229) (lf 63296229))) (node (node (lf 14175577117830) (lf 205173) (lf 14175577117830) (lf 14175577117830)) (node (lf 90797) (lf 14043757704216) (lf 90797) (lf 90797)) (node (lf 30253879953) (lf 16522768597046) (lf 30253879953) (lf 30253879953)) (node (lf 15195757105) (lf 8315625259687948) (lf 15195757105) (lf 15195757105))) (node (node (lf 19244814706696) (lf 51181614) (lf 19244814706696) (lf 19244814706696)) (node (lf 8202775085) (lf 7471889933956126) (lf 8202775085) (lf 8202775085)) (node (lf 47699) (lf 14595942033484) (lf 47699) (lf 47699)) (node (lf 13237654830239832) (lf 8315214016566292) (lf 13237654830239832) (lf 13237654830239832))) (node (node (lf 20003) (lf 51181688) (lf 20003) (lf 20003)) (node (lf 52792967) (lf 14591647066156) (lf 52792967) (lf 52792967)) (node (lf 120549) (lf 28366159920) (lf 120549) (lf 120549)) (node (lf 212243) (lf 16793901000772) (lf 212243) (lf 212243)))))) (node (node (node (node (node (lf 34309) (lf 208149) (lf 16799269709932) (lf 34309)) (node (lf 87715) (lf 19340996624) (lf 87715) (lf 87715)) (node (lf 10890808901) (lf 8952246791880748) (lf 10890808901) (lf 10890808901)) (node (lf 124647) (lf 25543353918) (lf 124647) (lf 124647))) (node (node (lf 38081159) (lf 197959) (lf 8601227433662506) (lf 38081159)) (node (lf 14641550861) (lf 8951418400057360) (lf 14641550861) (lf 14641550861)) (node (lf 8317833031813260) (lf 14595394670644) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 29153899) (lf 6626087655197704) (lf 29153899) (lf 29153899))) (node (node (lf 2285640201) (lf 213369) (lf 2285640201) (lf 2285640201)) (node (lf 63267473) (lf 24995984408) (lf 63267473) (lf 63267473)) (node (lf 8458639374389392) (lf 32244817974) (lf 8458639374389392) (lf 8458639374389392)) (node (lf 29679153) (lf 6909074999375884) (lf 29679153) (lf 29679153))) (node (node (lf 19253271209992) (lf 30107549748) (lf 19253271209992) (lf 19253271209992)) (node (lf 11126790997698604) (lf 7472852006637598) (lf 11126790997698604) (lf 11126790997698604)) (node (lf 48667) (lf 16520087396428) (lf 48667) (lf 48667)) (node (lf 33355323) (lf 8597238751192084) (lf 33355323) (lf 33355323)))) (node (node (node (lf 99979) (lf 204069) (lf 8174890991509540) (lf 99979)) (node (lf 10351220965000198) (lf 7189451003418640) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 29180138181) (lf 13768878748718) (lf 29180138181) (lf 29180138181)) (node (lf 28625477) (lf 16247770109988) (lf 28625477) (lf 28625477))) (node (node (lf 40705675) (lf 203089) (lf 8600953361059888) (lf 40705675)) (node (lf 25412589197) (lf 13765120637976) (lf 25412589197) (lf 25412589197)) (node (lf 32132402831) (lf 17482429013044) (lf 32132402831) (lf 32132402831)) (node (lf 16806894125) (lf 7331286930716680) (lf 16806894125) (lf 16806894125))) (node (node (lf 23794622093) (lf 219519) (lf 23794622093) (lf 23794622093)) (node (lf 16655124874386) (lf 28486707224) (lf 16655124874386) (lf 16655124874386)) (node (lf 6128982939130169364) (lf 7895480549809210) (lf 6128982939130169364) (lf 6128982939130169364)) (node (lf 32408707761) (lf 13078212672526) (lf 32408707761) (lf 32408707761))) (node (node (lf 40708749) (lf 51179574) (lf 40708749) (lf 40708749)) (node (lf 17062190623) (lf 8952244912832542) (lf 17062190623) (lf 17062190623)) (node (lf 128723) (lf 8459670947676244) (lf 128723) (lf 128723)) (node (lf 34291441343) (lf 16789606033444) (lf 34291441343) (lf 34291441343)))) (node (node (node (lf 39129733) (lf 204081) (lf 8596691411293222) (lf 39129733)) (node (lf 119461) (lf 16512031156240) (lf 119461) (lf 119461)) (node (lf 28088907) (lf 17482429013038) (lf 28088907) (lf 28088907)) (node (lf 118375) (lf 16797529598002) (lf 118375) (lf 118375))) (node (node (lf 38083205) (lf 221531) (lf 7331843665856572) (lf 38083205)) (node (lf 14911036971) (lf 13655064) (lf 14911036971) (lf 14911036971)) (node (lf 15187877393) (lf 13768878748726) (lf 15187877393) (lf 15187877393)) (node (lf 16524545476780) (lf 6202638773266444) (lf 16524545476780) (lf 16524545476780))) (node (node (lf 75283) (lf 51181592) (lf 75283) (lf 75283)) (node (lf 10911423350197270) (lf 11840988928030) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 111315) (lf 17479744679994) (lf 111315) (lf 111315)) (node (lf 65922739) (lf 6626913094231054) (lf 65922739) (lf 65922739))) (node (node (lf 15143559833740) (lf 14183643782220) (lf 15143559833740) (lf 15143559833740)) (node (lf 36419) (lf 17477865593900) (lf 36419) (lf 36419)) (node (lf 58043085) (lf 32244822128) (lf 58043085) (lf 58043085)) (node (lf 197891) (lf 16790411339818) (lf 197891) (lf 197891)))) (node (node (node (lf 37556871) (lf 210235) (lf 8315629286219818) (lf 37556871)) (node (lf 25144153739) (lf 7895062595801104) (lf 25144153739) (lf 25144153739)) (node (lf 5984586550283110412) (lf 27400367156) (lf 5984586550283110412) (lf 5984586550283110412)) (node (lf 16267923017) (lf 6694807132445704) (lf 16267923017) (lf 16267923017))) (node (node (lf 10615537167) (lf 207209) (lf 8319481066606660) (lf 10615537167)) (node (lf 14914706959) (lf 34124359704) (lf 14914706959) (lf 14914706959)) (node (lf 28105872017) (lf 17482160576566) (lf 28105872017) (lf 28105872017)) (node (lf 34288819919) (lf 6626088192068620) (lf 34288819919) (lf 34288819919))) (node (node (lf 55913093) (lf 23128240172) (lf 55913093) (lf 55913093)) (node (lf 25416259227) (lf 17475986548766) (lf 25416259227) (lf 25416259227)) (node (lf 23374361) (lf 8952250549977160) (lf 23374361) (lf 23374361)) (node (lf 31780467) (lf 12940775290900) (lf 31780467) (lf 31780467))) (node (node (lf 42286737) (lf 30107562080) (lf 42286737) (lf 42286737)) (node (lf 7473132551373956) (lf 7472853885685804) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 15491736383648) (lf 29972569102) (lf 15491736383648) (lf 15491736383648)) (node (lf 216331) (lf 14318926078012) (lf 216331) (lf 216331))))) (node (node (node (node (lf 4650039322884967428) (lf 217369) (lf 6204153822991396) (lf 4650039322884967428)) (node (lf 10280715588487714) (lf 15412515319824) (lf 10280715588487714) (lf 10280715588487714)) (node (lf 10890808841) (lf 17477865631788) (lf 10890808841) (lf 10890808841)) (node (lf 120515) (lf 31730778220) (lf 120515) (lf 120515))) (node (node (lf 52765321) (lf 213321) (lf 8597242509288496) (lf 52765321)) (node (lf 8200149517) (lf 8952243033784336) (lf 8200149517) (lf 8200149517)) (node (lf 106063) (lf 26876088372) (lf 106063) (lf 106063)) (node (lf 28087851) (lf 6696731277808648) (lf 28087851) (lf 28087851))) (node (node (lf 10876100105) (lf 221561) (lf 10876100105) (lf 10876100105)) (node (lf 15450532403) (lf 16519547359256) (lf 15450532403) (lf 15450532403)) (node (lf 43603) (lf 34124396598) (lf 43603) (lf 43603)) (node (lf 29678161) (lf 8386818638116876) (lf 29678161) (lf 29678161))) (node (node (lf 15482395) (lf 42790964) (lf 15482395) (lf 15482395)) (node (lf 49641133) (lf 8950870523287582) (lf 49641133) (lf 49641133)) (node (lf 38427) (lf 8458845508642894) (lf 38427) (lf 38427)) (node (lf 65922747) (lf 8598063384919060) (lf 65922747) (lf 65922747)))) (node (node (node (lf 68101) (lf 200999) (lf 6697284791723044) (lf 68101)) (node (lf 85669) (lf 11839109879824) (lf 85669) (lf 85669)) (node (lf 31325522569) (lf 24995984430) (lf 31325522569) (lf 31325522569)) (node (lf 26511909) (lf 15348110221354) (lf 26511909) (lf 26511909))) (node (node (lf 53302923) (lf 217429) (lf 6697973865543730) (lf 53302923)) (node (lf 25412586125) (lf 15414394371096) (lf 25412586125) (lf 25412586125)) (node (lf 8389164252630158) (lf 28486707252) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 6561611630829422668) (lf 8597924335351816) (lf 6561611630829422668) (lf 6561611630829422668))) (node (node (lf 28097979023) (lf 13425300239376) (lf 28097979023) (lf 28097979023)) (node (lf 7126927893) (lf 30097326104) (lf 7126927893) (lf 7126927893)) (node (lf 32939281045) (lf 8458842824288314) (lf 32939281045) (lf 32939281045)) (node (lf 16593399685296) (lf 16239308625934) (lf 16593399685296) (lf 16593399685296))) (node (node (lf 58016405) (lf 15418170064954) (lf 58016405) (lf 58016405)) (node (lf 34275686047) (lf 21238968350) (lf 34275686047) (lf 34275686047)) (node (lf 128667) (lf 16521160089684) (lf 128667) (lf 128667)) (node (lf 17556546632894) (lf 13079022697510) (lf 17556546632894) (lf 17556546632894)))) (node (node (node (lf 43326085) (lf 202035) (lf 6909078489036838) (lf 43326085)) (node (lf 61170313) (lf 14587878468624) (lf 61170313) (lf 61170313)) (node (lf 53843595) (lf 17483234322478) (lf 53843595) (lf 53843595)) (node (lf 27577895) (lf 16247776401468) (lf 27577895) (lf 27577895))) (node (node (lf 53813901) (lf 215393) (lf 8598481070491708) (lf 53813901)) (node (lf 8468585999) (lf 32529432) (lf 8468585999) (lf 8468585999)) (node (lf 15192072781) (lf 15418152481846) (lf 15192072781) (lf 15192072781)) (node (lf 16524543891628) (lf 12940773193740) (lf 16524543891628) (lf 16524543891628))) (node (node (lf 47000211) (lf 13770109259806) (lf 47000211) (lf 47000211)) (node (lf 8471737899) (lf 21237881886) (lf 8471737899) (lf 8471737899)) (node (lf 111255) (lf 8458294947518536) (lf 111255) (lf 111255)) (node (lf 16808995381) (lf 7331287736023054) (lf 16808995381) (lf 16808995381))) (node (node (lf 10069198377858062) (lf 14596229081166) (lf 10069198377858062) (lf 10069198377858062)) (node (lf 100933) (lf 23116933164) (lf 100933) (lf 100933)) (node (lf 48719) (lf 21510530568) (lf 48719) (lf 48719)) (node (lf 203659) (lf 13492681738288) (lf 203659) (lf 203659)))) (node (node (node (lf 43851399) (lf 220475) (lf 8315766725174314) (lf 43851399)) (node (lf 8245948021818506) (lf 7262018771392528) (lf 8245948021818506) (lf 8245948021818506)) (node (lf 27567950477) (lf 32241642548) (lf 27567950477) (lf 27567950477)) (node (lf 12674084653025352) (lf 11291504691208) (lf 12674084653025352) (lf 12674084653025352))) (node (node (lf 21378702983) (lf 203117) (lf 21378702983) (lf 21378702983)) (node (lf 15179472429) (lf 28476206104) (lf 15179472429) (lf 15179472429)) (node (lf 30253882057) (lf 27681397814) (lf 30253882057) (lf 30253882057)) (node (lf 17487022118094) (lf 6696731814679564) (lf 17487022118094) (lf 17487022118094))) (node (node (lf 14430743) (lf 27691621422) (lf 14430743) (lf 14430743)) (node (lf 33737762475) (lf 14177439083550) (lf 33737762475) (lf 33737762475)) (node (lf 31765065) (lf 26876112968) (lf 31765065) (lf 31765065)) (node (lf 33353271) (lf 5992633124538388) (lf 33353271) (lf 33353271))) (node (node (lf 30241275537) (lf 30097326147) (lf 30241275537) (lf 30241275537)) (node (lf 101959) (lf 13767013339180) (lf 101959) (lf 101959)) (node (lf 54885) (lf 16385203297294) (lf 54885) (lf 54885)) (node (lf 208141) (lf 16792827258940) (lf 208141) (lf 208141))))) (node (node (node (node (lf 83589) (lf 213279) (lf 7330053738222628) (lf 83589)) (node (lf 60119717) (lf 10877016751120) (lf 60119717) (lf 60119717)) (node (lf 14112033289) (lf 32241641518) (lf 14112033289) (lf 14112033289)) (node (lf 100003) (lf 14523474927652) (lf 100003) (lf 100003))) (node (node (lf 11278859) (lf 212301) (lf 8175717235849264) (lf 11278859)) (node (lf 14645746213) (lf 19359920144) (lf 14645746213) (lf 14645746213)) (node (lf 6020685853485732878) (lf 16520084232244) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 62248619) (lf 6697143594672136) (lf 62248619) (lf 62248619))) (node (node (lf 10884489741) (lf 213919) (lf 10884489741) (lf 10884489741)) (node (lf 5516420955310679586) (lf 27412961304) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 108227) (lf 13768891338810) (lf 108227) (lf 108227)) (node (lf 29663793) (lf 8316999649232908) (lf 29663793) (lf 29663793))) (node (node (lf 95899) (lf 42793012) (lf 95899) (lf 95899)) (node (lf 8471211551) (lf 7895889108576286) (lf 8471211551) (lf 8471211551)) (node (lf 113363) (lf 15420843147342) (lf 113363) (lf 113363)) (node (lf 32828013) (lf 12254120535076) (lf 32828013) (lf 32828013)))) (node (node (node (lf 18092549) (lf 197931) (lf 6909078220601380) (lf 18092549)) (node (lf 61170343) (lf 14587878464528) (lf 61170343) (lf 61170343)) (node (lf 8177645701663940) (lf 26876088366) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 61196965) (lf 16385210637354) (lf 61196965) (lf 61196965))) (node (node (lf 4830535838627795972) (lf 213335) (lf 8316592432643122) (lf 4830535838627795972)) (node (lf 6626779844921484) (lf 23097530392) (lf 6626779844921484) (lf 6626779844921484)) (node (lf 13040393805) (lf 30097326132) (lf 13040393805) (lf 13040393805)) (node (lf 6561611630827837484) (lf 8598474091169800) (lf 6561611630827837484) (lf 6561611630827837484))) (node (node (lf 28093784717) (lf 26210269200) (lf 28093784717) (lf 28093784717)) (node (lf 15719492133) (lf 17486992433176) (lf 15719492133) (lf 15719492133)) (node (lf 8600133718083732) (lf 8459667458015290) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 31255155) (lf 8596275873204238) (lf 31255155) (lf 31255155))) (node (node (lf 58010253) (lf 26221277242) (lf 58010253) (lf 58010253)) (node (lf 97953) (lf 13766999694380) (lf 97953) (lf 97953)) (node (lf 25475661) (lf 17483234340948) (lf 25475661) (lf 25475661)) (node (lf 33356385) (lf 12254925841450) (lf 33356385) (lf 33356385)))) (node (node (node (lf 51726981) (lf 214325) (lf 8386822127777830) (lf 51726981)) (node (lf 7931189803) (lf 17474107501584) (lf 7931189803) (lf 7931189803)) (node (lf 105037) (lf 17484844941358) (lf 105037) (lf 105037)) (node (lf 61197991) (lf 16385215880254) (lf 61197991) (lf 61197991))) (node (node (lf 53828237) (lf 197987) (lf 8599305704218684) (lf 53828237)) (node (lf 6319525391) (lf 26862446616) (lf 6319525391) (lf 6319525391)) (node (lf 15187874321) (lf 14595394670646) (lf 15187874321) (lf 15187874321)) (node (lf 17074789935) (lf 5992632050796556) (lf 17074789935) (lf 17074789935))) (node (node (lf 76309) (lf 16518888349726) (lf 76309) (lf 76309)) (node (lf 5660817894048293930) (lf 13765120649246) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 126663) (lf 14183087250504) (lf 126663) (lf 126663)) (node (lf 6705727163172169780) (lf 8597925140658190) (lf 6705727163172169780) (lf 6705727163172169780))) (node (node (lf 25677872783) (lf 27700033614) (lf 25677872783) (lf 25677872783)) (node (lf 5840189336398889988) (lf 15416273431596) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 114383) (lf 15352396292104) (lf 114383) (lf 114383)) (node (lf 209815) (lf 16378899782704) (lf 209815) (lf 209815)))) (node (node (node (lf 70153) (lf 209815) (lf 7331291494119466) (lf 70153)) (node (lf 8200149547) (lf 7895474912664592) (lf 8200149547) (lf 8200149547)) (node (lf 31867642573) (lf 13768878748724) (lf 31867642573) (lf 31867642573)) (node (lf 63296231) (lf 12940772145160) (lf 63296231) (lf 63296231))) (node (node (lf 27824823943) (lf 209263) (lf 27824823943) (lf 27824823943)) (node (lf 10703752285149200) (lf 32533528) (lf 10703752285149200) (lf 10703752285149200)) (node (lf 30253882001) (lf 28485658678) (lf 30253882001) (lf 30253882001)) (node (lf 15195757161) (lf 6626775386841100) (lf 15195757161) (lf 15195757161))) (node (node (lf 41758343) (lf 42790958) (lf 41758343) (lf 41758343)) (node (lf 8809175004828826) (lf 21237885982) (lf 8809175004828826) (lf 8809175004828826)) (node (lf 56994505) (lf 8458432923343948) (lf 56994505) (lf 56994505)) (node (lf 34156176614) (lf 8314801699702804) (lf 34156176614) (lf 34156176614))) (node (node (lf 115361) (lf 32255047792) (lf 115361) (lf 115361)) (node (lf 5876288089845695494) (lf 14179330202668) (lf 5876288089845695494) (lf 5876288089845695494)) (node (lf 54851) (lf 28364587050) (lf 54851) (lf 54851)) (node (lf 216337) (lf 16380778830910) (lf 216337) (lf 216337))))) (node (node (node (node (lf 83591) (lf 220447) (lf 6274934884556836) (lf 83591)) (node (lf 7394315783) (lf 7469963909544976) (lf 7394315783) (lf 7394315783)) (node (lf 5912387943877872648) (lf 28476206126) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 30724709) (lf 15349719267364) (lf 30724709) (lf 30724709))) (node (node (lf 37558923) (lf 215375) (lf 8598067143015472) (lf 37558923)) (node (lf 31856089771) (lf 21218475032) (lf 31856089771) (lf 31856089771)) (node (lf 28105873039) (lf 15420836846644) (lf 28105873039) (lf 28105873039)) (node (lf 65918635) (lf 7330599735944200) (lf 65918635) (lf 65918635))) (node (node (lf 9575653213215752) (lf 210303) (lf 9575653213215752) (lf 9575653213215752)) (node (lf 25011504274) (lf 27681397784) (lf 25011504274) (lf 25011504274)) (node (lf 15725791765) (lf 7895343110854714) (lf 15725791765) (lf 15725791765)) (node (lf 32409244369) (lf 6624851509913614) (lf 32409244369) (lf 32409244369))) (node (node (lf 49100435) (lf 34142485556) (lf 49100435) (lf 49100435)) (node (lf 17062196767) (lf 8951420279105566) (lf 17062196767) (lf 17062196767)) (node (lf 114379) (lf 8953350866919502) (lf 114379) (lf 114379)) (node (lf 16807942717) (lf 14315704852516) (lf 16807942717) (lf 16807942717)))) (node (node (node (lf 9710085) (lf 216367) (lf 8386821859342372) (lf 9710085)) (node (lf 90789) (lf 19359882256) (lf 90789) (lf 90789)) (node (lf 8177645701663880) (lf 27412961326) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 64342725) (lf 16247773255728) (lf 64342725) (lf 64342725))) (node (node (lf 38083211) (lf 221527) (lf 8175856285416508) (lf 38083211)) (node (lf 8316454742345868) (lf 15416273426456) (lf 8316454742345868) (lf 8316454742345868)) (node (lf 15187877449) (lf 17486992433204) (lf 15187877449) (lf 15187877449)) (node (lf 32408717997) (lf 8599298724896776) (lf 32408717997) (lf 32408717997))) (node (node (lf 7330463521249416) (lf 30115938328) (lf 7330463521249416) (lf 7330463521249416)) (node (lf 10844766129644564) (lf 11840968480798) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 42567) (lf 16517670428730) (lf 42567) (lf 42567)) (node (lf 65923827) (lf 6626363338413070) (lf 65923827) (lf 65923827))) (node (node (lf 15139800164492) (lf 14183106911304) (lf 15139800164492) (lf 15139800164492)) (node (lf 90785) (lf 15416273427500) (lf 90785) (lf 90785)) (node (lf 32815693) (lf 8953353282838624) (lf 32815693) (lf 32815693)) (node (lf 32830065) (lf 14316510158890) (lf 32830065) (lf 32830065)))) (node (node (node (lf 18616839) (lf 213303) (lf 6626779413372970) (lf 18616839)) (node (lf 5370334616419582986) (lf 12801182561296) (lf 5370334616419582986) (lf 5370334616419582986)) (node (lf 14649952781) (lf 32567342) (lf 14649952781) (lf 14649952781)) (node (lf 64868007) (lf 11014210853896) (lf 64868007) (lf 64868007))) (node (node (lf 10611335695) (lf 209251) (lf 8601229849581628) (lf 10611335695)) (node (lf 14910510607) (lf 30089963544) (lf 14910510607) (lf 14910510607)) (node (lf 30253883085) (lf 15420568410166) (lf 30253883085) (lf 30253883085)) (node (lf 34288819947) (lf 6696319497816076) (lf 34288819947) (lf 34288819947))) (node (node (lf 11422413333) (lf 17480961031198) (lf 11422413333) (lf 11422413333)) (node (lf 25685227179) (lf 15414394382366) (lf 25685227179) (lf 25685227179)) (node (lf 111193) (lf 8951425916250184) (lf 111193) (lf 111193)) (node (lf 32946899156) (lf 11291507836948) (lf 32946899156) (lf 32946899156))) (node (node (lf 7824008820896918) (lf 28505337940) (lf 7824008820896918) (lf 7824008820896918)) (node (lf 30791799493) (lf 7894104281216044) (lf 30791799493) (lf 30791799493)) (node (lf 12391577405141072) (lf 14523468636172) (lf 12391577405141072) (lf 12391577405141072)) (node (lf 201993) (lf 16241729263666) (lf 201993) (lf 201993)))) (node (node (node (lf 3359904261) (lf 202053) (lf 8597928898754602) (lf 3359904261)) (node (lf 6051088909) (lf 7895887229528080) (lf 6051088909) (lf 6051088909)) (node (lf 31863442061) (lf 16517668303924) (lf 31863442061) (lf 31863442061)) (node (lf 61197001) (lf 16239307053064) (lf 61197001) (lf 61197001))) (node (node (lf 14177456430730) (lf 207221) (lf 14177456430730) (lf 14177456430730)) (node (lf 46488209) (lf 14181197181976) (lf 46488209) (lf 46488209)) (node (lf 32401363601) (lf 30096277558) (lf 32401363601) (lf 32401363601)) (node (lf 29679209) (lf 8597100238495756) (lf 29679209) (lf 29679209))) (node (node (lf 9857674860046344) (lf 34134096942) (lf 9857674860046344) (lf 9857674860046344)) (node (lf 16793237045) (lf 7894102402167838) (lf 16793237045) (lf 16793237045)) (node (lf 47691) (lf 8459669873934412) (lf 47691) (lf 47691)) (node (lf 128635) (lf 6626776460582932) (lf 128635) (lf 128635))) (node (node (lf 22051) (lf 34134097016) (lf 22051) (lf 22051)) (node (lf 60661447) (lf 8951422158153772) (lf 60661447) (lf 60661447)) (node (lf 124645) (lf 23664311856) (lf 124645) (lf 124645)) (node (lf 198933) (lf 16245755795536) (lf 198933) (lf 198933)))))) (node (node (node (node (node (lf 5639) (lf 211225) (lf 5992772710976548) (lf 5639)) (node (lf 91811) (lf 19341520912) (lf 91811) (lf 91811)) (node (lf 14112034373) (lf 16515791380524) (lf 14112034373) (lf 14112034373)) (node (lf 118467) (lf 25543360062) (lf 118467) (lf 118467))) (node (node (lf 52761223) (lf 206151) (lf 6626917657633840) (lf 52761223)) (node (lf 8200149541) (lf 8459661820870672) (lf 8200149541) (lf 8200149541)) (node (lf 8318658068976780) (lf 15420031537204) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 28628555) (lf 7329775102217224) (lf 28628555) (lf 28628555))) (node (node (lf 6581132813) (lf 214393) (lf 6581132813) (lf 6581132813)) (node (lf 91699) (lf 24997032984) (lf 91699) (lf 91699)) (node (lf 8459670569719952) (lf 17486992433206) (lf 8459670569719952) (lf 8459670569719952)) (node (lf 29678185) (lf 7331287467587596) (lf 29678185) (lf 29678185))) (node (node (lf 79387) (lf 30089971252) (lf 79387) (lf 79387)) (node (lf 21732013667372) (lf 13765134290974) (lf 21732013667372) (lf 21732013667372)) (node (lf 42571) (lf 27412983884) (lf 42571) (lf 42571)) (node (lf 66975475) (lf 6909076073117716) (lf 66975475) (lf 66975475)))) (node (node (node (lf 83603) (lf 207141) (lf 8315628480913444) (lf 83603)) (node (lf 10351222038742022) (lf 7470925982226448) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 31327621829) (lf 14043757704238) (lf 31327621829) (lf 31327621829)) (node (lf 28625445) (lf 16797525927972) (lf 28625445) (lf 28625445))) (node (node (lf 44899979) (lf 211285) (lf 8390122004863024) (lf 44899979)) (node (lf 31859235499) (lf 14039999593496) (lf 31859235499) (lf 31859235499)) (node (lf 8389164252632262) (lf 15421642156084) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 15195216429) (lf 8175711867140104) (lf 15195216429) (lf 15195216429))) (node (node (lf 28089589389) (lf 221567) (lf 28089589389) (lf 28089589389)) (node (lf 8201201189) (lf 17483234322456) (lf 8201201189) (lf 8201201189)) (node (lf 32940337813) (lf 14181208202298) (lf 32940337813) (lf 32940337813)) (node (lf 32407659185) (lf 13490529536014) (lf 32407659185) (lf 32407659185))) (node (node (lf 49624717) (lf 42793014) (lf 49624717) (lf 49624717)) (node (lf 50165407) (lf 16513912332318) (lf 50165407) (lf 50165407)) (node (lf 108187) (lf 15421648453716) (lf 108187) (lf 108187)) (node (lf 17557085609182) (lf 11704633152550) (lf 17557085609182) (lf 17557085609182)))) (node (node (node (lf 43324037) (lf 208177) (lf 6626778876502054) (lf 43324037)) (node (lf 61164169) (lf 19358836752) (lf 61164169) (lf 61164169)) (node (lf 20223499) (lf 15421642156078) (lf 20223499) (lf 20223499)) (node (lf 29151847) (lf 15352409923644) (lf 29151847) (lf 29151847))) (node (node (lf 23257750149) (lf 207763) (lf 8176268602279996) (lf 23257750149)) (node (lf 8468586023) (lf 14179352) (lf 8468586023) (lf 8468586023)) (node (lf 13040392777) (lf 14043757704246) (lf 13040392777) (lf 13040392777)) (node (lf 8460567284127916) (lf 11291505739788) (lf 8460567284127916) (lf 8460567284127916))) (node (node (lf 13380115) (lf 34134096920) (lf 13380115) (lf 13380115)) (node (lf 10915272581735446) (lf 21220056094) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 114393) (lf 17479744682042) (lf 114393) (lf 114393)) (node (lf 8813030826419378) (lf 8597237945885710) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 81439) (lf 15420594372684) (lf 81439) (lf 81439)) (node (lf 101059) (lf 14041878652972) (lf 101059) (lf 101059)) (node (lf 113365) (lf 17486992437360) (lf 113365) (lf 113365)) (node (lf 199555) (lf 12255731147824) (lf 199555) (lf 199555)))) (node (node (node (lf 43848327) (lf 212283) (lf 8597104265027626) (lf 43848327)) (node (lf 12804953031818) (lf 8458012553416720) (lf 12804953031818) (lf 12804953031818)) (node (lf 31864494795) (lf 27669326900) (lf 31864494795) (lf 31864494795)) (node (lf 16267921993) (lf 7328125834763272) (lf 16267921993) (lf 16267921993))) (node (node (lf 4866635141830415366) (lf 209257) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 5444222897855681550) (lf 24979729432) (lf 5444222897855681550) (lf 5444222897855681550)) (node (lf 32405562063) (lf 14596199980086) (lf 32405562063) (lf 32405562063)) (node (lf 8953355324476622) (lf 6204150601765900) (lf 8953355324476622) (lf 8953355324476622))) (node (node (lf 28493292676) (lf 26217607212) (lf 28493292676) (lf 28493292676)) (node (lf 25684698795) (lf 12803044305950) (lf 25684698795) (lf 25684698795)) (node (lf 25473609) (lf 16519549476936) (lf 25473609) (lf 25473609)) (node (lf 33354359) (lf 13078214245396) (lf 33354359) (lf 33354359))) (node (node (lf 82591) (lf 30115950688) (lf 82591) (lf 82591)) (node (lf 8036082504795268) (lf 7895066353897516) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 15491736379552) (lf 15347297571854) (lf 15491736379552) (lf 15491736379552)) (node (lf 198925) (lf 15968193531964) (lf 198925) (lf 198925))))) (node (node (node (node (lf 69253) (lf 218393) (lf 6274522567693348) (lf 69253)) (node (lf 10280714512909316) (lf 19358822416) (lf 10280714512909316) (lf 10280714512909316)) (node (lf 14112034313) (lf 17477865633836) (lf 14112034313) (lf 14112034313)) (node (lf 120483) (lf 31733923948) (lf 120483) (lf 120483))) (node (node (lf 13763258682500) (lf 214345) (lf 6697973597108272) (lf 13763258682500)) (node (lf 14645748269) (lf 16512033284112) (lf 14645748269) (lf 14645748269)) (node (lf 14919441935) (lf 17481623703604) (lf 14919441935) (lf 14919441935)) (node (lf 62773995) (lf 7330049980126216) (lf 62773995) (lf 62773995))) (node (node (lf 10884489743) (lf 199555) (lf 10884489743) (lf 10884489743)) (node (lf 15450533427) (lf 26876088344) (lf 15450533427) (lf 15450533427)) (node (lf 58963) (lf 7472855764734010) (lf 58963) (lf 58963)) (node (lf 29678129) (lf 8597924872222732) (lf 29678129) (lf 29678129))) (node (node (lf 81563) (lf 31491636) (lf 81563) (lf 81563)) (node (lf 96941) (lf 14177450105886) (lf 96941) (lf 96941)) (node (lf 63003) (lf 14596209420366) (lf 63003) (lf 63003)) (node (lf 65918651) (lf 11429486808100) (lf 65918651) (lf 65918651)))) (node (node (node (lf 3412485) (lf 202023) (lf 8315765919867940) (lf 3412485)) (node (lf 43862665) (lf 19341007888) (lf 43862665) (lf 43862665)) (node (lf 31329723081) (lf 24997033006) (lf 31329723081) (lf 31329723081)) (node (lf 62247653) (lf 15349720840234) (lf 62247653) (lf 62247653))) (node (node (lf 72205) (lf 218453) (lf 8316454993688626) (lf 72205)) (node (lf 31859235493) (lf 16513910193176) (lf 31859235493) (lf 31859235493)) (node (lf 8389164117101710) (lf 17483234322484) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 6561611630829422636) (lf 7331424369671176) (lf 6561611630829422636) (lf 6561611630829422636))) (node (node (lf 21647137417) (lf 15419373043728) (lf 21647137417) (lf 21647137417)) (node (lf 15717393957) (lf 17484844941336) (lf 15717393957) (lf 15717393957)) (node (lf 8600134121530564) (lf 14593525065786) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16593398636720) (lf 16376747580430) (lf 16593398636720) (lf 16593398636720))) (node (node (lf 49627789) (lf 15419384053818) (lf 49627789) (lf 49627789)) (node (lf 34141467806) (lf 17475986583582) (lf 34141467806) (lf 34141467806)) (node (lf 8811378329097370) (lf 16521161138260) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 8989227831901374) (lf 16377557605414) (lf 8989227831901374) (lf 8989227831901374)))) (node (node (node (lf 51714693) (lf 207155) (lf 7331290957248550) (lf 51714693)) (node (lf 119433) (lf 15412515335184) (lf 119433) (lf 119433)) (node (lf 61710027) (lf 16522768597038) (lf 61710027) (lf 61710027)) (node (lf 29150759) (lf 16383604743228) (lf 29150759) (lf 29150759))) (node (node (lf 27560059533) (lf 218465) (lf 8177093236006972) (lf 27560059533)) (node (lf 14914708015) (lf 34124356632) (lf 14914708015) (lf 14914708015)) (node (lf 13040392721) (lf 16517668303926) (lf 13040392721) (lf 13040392721)) (node (lf 122479) (lf 13078212148236) (lf 122479) (lf 122479))) (node (node (lf 47001235) (lf 14044987168798) (lf 47001235) (lf 47001235)) (node (lf 8202774059) (lf 21238930462) (lf 8202774059) (lf 8202774059)) (node (lf 126675) (lf 14045648296008) (lf 126675) (lf 126675)) (node (lf 16271059509) (lf 8175712672446478) (lf 16271059509) (lf 16271059509))) (node (node (lf 10069198377856014) (lf 15420862808142) (lf 10069198377856014) (lf 10069198377856014)) (node (lf 11428729413) (lf 23117981740) (lf 11428729413) (lf 11428729413)) (node (lf 65119) (lf 21510536712) (lf 65119) (lf 65119)) (node (lf 206083) (lf 14317315465264) (lf 206083) (lf 206083)))) (node (node (node (lf 52240007) (lf 198973) (lf 8597241703982122) (lf 52240007)) (node (lf 16105366963338) (lf 7895337473710096) (lf 16105366963338) (lf 16105366963338)) (node (lf 31863445133) (lf 31484980) (lf 31863445133) (lf 31863445133)) (node (lf 12674634408839240) (lf 11703821554696) (lf 12674634408839240) (lf 12674634408839240))) (node (node (lf 27821153927) (lf 209261) (lf 27821153927) (lf 27821153927)) (node (lf 15179472401) (lf 30089964568) (lf 15179472401) (lf 15179472401)) (node (lf 32401365705) (lf 17482429013046) (lf 32401365705) (lf 32401365705)) (node (lf 17487022116046) (lf 8315212942824460) (lf 17487022116046) (lf 17487022116046))) (node (node (lf 14433815) (lf 30107549742) (lf 14433815) (lf 14433815)) (node (lf 6697975103968410) (lf 14589757516830) (lf 6697975103968410) (lf 6697975103968410)) (node (lf 23368217) (lf 17481623728200) (lf 23368217) (lf 23368217)) (node (lf 31247927) (lf 6203739358644244) (lf 31247927) (lf 31247927))) (node (node (lf 59064991) (lf 30115952736) (lf 59064991) (lf 59064991)) (node (lf 20746823) (lf 14041891248172) (lf 20746823) (lf 20746823)) (node (lf 58981) (lf 16787447004692) (lf 58981) (lf 58981)) (node (lf 197903) (lf 13494560786494) (lf 197903) (lf 197903))))) (node (node (node (node (lf 99973) (lf 215327) (lf 8174478674646052) (lf 99973)) (node (lf 60115589) (lf 10877018323984) (lf 60115589) (lf 60115589)) (node (lf 14114132489) (lf 31483950) (lf 14114132489) (lf 14114132489)) (node (lf 8530729332999330) (lf 15348108648484) (lf 8530729332999330) (lf 8530729332999330))) (node (node (lf 11279883) (lf 216397) (lf 8316454725253168) (lf 11279883)) (node (lf 14641547789) (lf 17474107535376) (lf 14641547789) (lf 14641547789)) (node (lf 6020685853485730830) (lf 27411912756) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 65920747) (lf 7330462296989704) (lf 65920747) (lf 65920747))) (node (node (lf 10884489737) (lf 215421) (lf 10884489737) (lf 10884489737)) (node (lf 5516420680164066322) (lf 17482160576536) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 124627) (lf 13768892387386) (lf 124627) (lf 124627)) (node (lf 32409246441) (lf 8598474628040716) (lf 32409246441) (lf 32409246441))) (node (node (lf 41760403) (lf 32540212) (lf 41760403) (lf 41760403)) (node (lf 17062196791) (lf 8458839066191902) (lf 17062196791) (lf 17062196791)) (node (lf 113355) (lf 15420844195918) (lf 113355) (lf 113355)) (node (lf 32827965) (lf 12941315307556) (lf 32827965) (lf 32827965)))) (node (node (node (lf 5511685) (lf 199979) (lf 7331290688813092) (lf 5511685)) (node (lf 85641) (lf 15412515331088) (lf 85641) (lf 85641)) (node (lf 7614145052117128) (lf 17481623703598) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 64346853) (lf 14525088692272) (lf 64346853) (lf 64346853))) (node (node (lf 9434640309819914) (lf 214359) (lf 8598067411450930) (lf 9434640309819914)) (node (lf 8316454742348964) (lf 23099627544) (lf 8316454742348964) (lf 8316454742348964)) (node (lf 15187877453) (lf 17484844941364) (lf 15187877453) (lf 15187877453)) (node (lf 32408721101) (lf 8177086256685064) (lf 32408721101) (lf 32408721101))) (node (node (lf 28097979021) (lf 26213891096) (lf 28097979021) (lf 28097979021)) (node (lf 15719492117) (lf 32567320) (lf 15719492117) (lf 15719492117)) (node (lf 48729) (lf 15418158792762) (lf 48729) (lf 48729)) (node (lf 30729779) (lf 6626088460504078) (lf 30729779) (lf 30729779))) (node (node (lf 58030741) (lf 25007290426) (lf 58030741) (lf 58030741)) (node (lf 50160289) (lf 14041878649900) (lf 50160289) (lf 50160289)) (node (lf 32817757) (lf 17483234342996) (lf 32817757) (lf 32817757)) (node (lf 33354353) (lf 12942120613930) (lf 33354353) (lf 33354353)))) (node (node (node (lf 69127) (lf 219445) (lf 8597928361883686) (lf 69127)) (node (lf 6320051723) (lf 7471888054907920) (lf 6320051723) (lf 6320051723)) (node (lf 14649955909) (lf 32243769390) (lf 14649955909) (lf 14649955909)) (node (lf 64872167) (lf 11013942417416) (lf 64872167) (lf 64872167))) (node (node (lf 7189451020506244) (lf 200035) (lf 8319479992864828) (lf 7189451020506244)) (node (lf 14910510631) (lf 27400366104) (lf 14910510631) (lf 14910510631)) (node (lf 15192072721) (lf 26875039798) (lf 15192072721) (lf 15192072721)) (node (lf 6597710796861000782) (lf 6203738284902412) (lf 6597710796861000782) (lf 6597710796861000782))) (node (node (lf 11415071251) (lf 26213937182) (lf 11415071251) (lf 11415071251)) (node (lf 5660817894048293914) (lf 14039999604766) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 102039) (lf 14183088299080) (lf 102039) (lf 102039)) (node (lf 32946899156) (lf 8598062579612686) (lf 32946899156) (lf 32946899156))) (node (node (lf 25677346447) (lf 15421659725908) (lf 25677346447) (lf 25677346447)) (node (lf 5840189336935760900) (lf 23116934188) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 130783) (lf 16785836391944) (lf 130783) (lf 130783)) (node (lf 220075) (lf 16791216646192) (lf 220075) (lf 220075)))) (node (node (node (lf 3359904263) (lf 222127) (lf 8175716430542890) (lf 3359904263)) (node (lf 6588487181) (lf 8458424870280208) (lf 6588487181) (lf 6588487181)) (node (lf 29717011085) (lf 14181197182004) (lf 29717011085) (lf 29717011085)) (node (lf 61198025) (lf 13078211099656) (lf 61198025) (lf 61198025))) (node (node (lf 10877042234502) (lf 218023) (lf 10877042234502) (lf 10877042234502)) (node (lf 20905766181904) (lf 34124360728) (lf 20905766181904) (lf 20905766181904)) (node (lf 32401365649) (lf 28486707254) (lf 32401365649) (lf 32401365649)) (node (lf 29679213) (lf 6697144131543052) (lf 29679213) (lf 29679213))) (node (node (lf 21246059654) (lf 51179566) (lf 21246059654) (lf 21246059654)) (node (lf 8809037429298330) (lf 21238934558) (lf 8809037429298330) (lf 8809037429298330)) (node (lf 59093705) (lf 8458845240207436) (lf 59093705) (lf 59093705)) (node (lf 31779433) (lf 8596276678510612) (lf 31779433) (lf 31779433))) (node (node (lf 59064977) (lf 32263436400) (lf 59064977) (lf 59064977)) (node (lf 54366919) (lf 7895890987624492) (lf 54366919) (lf 54366919)) (node (lf 6381115388755739682) (lf 29975199786) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 220433) (lf 16793095694398) (lf 220433) (lf 220433))))) (node (node (node (node (lf 99975) (lf 198949) (lf 6626778608066596) (lf 99975)) (node (lf 13838868007) (lf 7892176377756688) (lf 13838868007) (lf 13838868007)) (node (lf 5912387943877871624) (lf 31484974) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 27576901) (lf 14527769911332) (lf 27576901) (lf 27576901))) (node (node (lf 40704651) (lf 216399) (lf 8598479459878960) (lf 40704651)) (node (lf 25412589221) (lf 21220047896) (lf 25412589221) (lf 25412589221)) (node (lf 28105870991) (lf 16520352668724) (lf 28105870991) (lf 28105870991)) (node (lf 61707947) (lf 8597237140579336) (lf 61707947) (lf 61707947))) (node (node (lf 9575653213214728) (lf 211867) (lf 9575653213214728) (lf 9575653213214728)) (node (lf 32529540770) (lf 17482429013016) (lf 32529540770) (lf 32529540770)) (node (lf 6128983214411523140) (lf 14043769247802) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 32409232049) (lf 11291506264078) (lf 32409232049) (lf 32409232049))) (node (node (lf 49100427) (lf 30107549750) (lf 49100427) (lf 49100427)) (node (lf 8470158879) (lf 8459663699918878) (lf 8470158879) (lf 8470158879)) (node (lf 128735) (lf 27681419342) (lf 128735) (lf 128735)) (node (lf 6849877879488034876) (lf 15964972306468) (lf 6849877879488034876) (lf 6849877879488034876)))) (node (node (node (lf 18098693) (lf 198961) (lf 8597928093448228) (lf 18098693)) (node (lf 46484105) (lf 12801165256720) (lf 46484105) (lf 46484105)) (node (lf 8177645701662856) (lf 17482160576558) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 64342693) (lf 15349722937394) (lf 64342693) (lf 64342693))) (node (node (lf 27552717451) (lf 210267) (lf 8316593774820412) (lf 27552717451)) (node (lf 6589011495) (lf 23116929048) (lf 6589011495) (lf 6589011495)) (node (lf 10892382737) (lf 32567348) (lf 10892382737) (lf 10892382737)) (node (lf 32408705709) (lf 11014211902476) (lf 32408705709) (lf 32408705709))) (node (node (lf 7330465535302796) (lf 31475224) (lf 7330465535302796) (lf 7330465535302796)) (node (lf 10844765189326868) (lf 11840970577950) (lf 10844765189326868) (lf 10844765189326868)) (node (lf 42519) (lf 16517671477306) (lf 42519) (lf 42519)) (node (lf 64349875) (lf 8596688190067726) (lf 64349875) (lf 64349875))) (node (node (lf 15143559836820) (lf 15420057501768) (lf 15143559836820) (lf 15143559836820)) (node (lf 25550741664) (lf 16515789249580) (lf 25550741664) (lf 25550741664)) (node (lf 59095765) (lf 30097338464) (lf 59095765) (lf 59095765)) (node (lf 32830049) (lf 15965777612842) (lf 32830049) (lf 32830049)))) (node (node (node (lf 10231303) (lf 214327) (lf 6697148158074922) (lf 10231303)) (node (lf 5372024291182269986) (lf 8949631693648912) (lf 5372024291182269986) (lf 5372024291182269986)) (node (lf 5984586550283113540) (lf 34124394542) (lf 5984586550283113540) (lf 5984586550283113540)) (node (lf 60657319) (lf 5991119685426184) (lf 60657319) (lf 60657319))) (node (node (lf 10615529999) (lf 199017) (lf 8601367288536124) (lf 10615529999)) (node (lf 8468057615) (lf 32241641496) (lf 8468057615) (lf 8468057615)) (node (lf 32401366733) (lf 16520084232246) (lf 32401366733) (lf 32401366733)) (node (lf 32409245391) (lf 8174063136557068) (lf 32409245391) (lf 32409245391))) (node (node (lf 11422411269) (lf 14041901471788) (lf 11422411269) (lf 11422411269)) (node (lf 33738816187) (lf 16513910204446) (lf 33738816187) (lf 33738816187)) (node (lf 25473621) (lf 8459669337063496) (lf 25473621) (lf 25473621)) (node (lf 32946899156) (lf 11703824700436) (lf 32946899156) (lf 32946899156))) (node (node (lf 7824008820896910) (lf 28496951380) (lf 7824008820896910) (lf 7824008820896910)) (node (lf 28641168005) (lf 12804939609132) (lf 28641168005) (lf 28641168005)) (node (lf 30255981217) (lf 15348102357004) (lf 30255981217) (lf 30255981217)) (node (lf 206089) (lf 16791485081650) (lf 206089) (lf 206089)))) (node (node (node (lf 9804456457) (lf 204101) (lf 8598066337709098) (lf 9804456457)) (node (lf 14641550885) (lf 8458837187143696) (lf 14641550885) (lf 14641550885)) (node (lf 31867640461) (lf 24995984436) (lf 31867640461) (lf 31867640461)) (node (lf 63296201) (lf 16789062871048) (lf 63296201) (lf 63296201))) (node (node (lf 14177456430726) (lf 209269) (lf 14177456430726) (lf 14177456430726)) (node (lf 63267501) (lf 14593515615256) (lf 63267501) (lf 63267501)) (node (lf 32405562001) (lf 30097326134) (lf 32405562001) (lf 32405562001)) (node (lf 15195755089) (lf 6697281570497548) (lf 15195755089) (lf 15195755089))) (node (node (lf 19253271211028) (lf 34142485550) (lf 19253271211028) (lf 19253271211028)) (node (lf 16793237037) (lf 8457052359783454) (lf 16793237037) (lf 16793237037)) (node (lf 63069) (lf 15420574711884) (lf 63069) (lf 63069)) (node (lf 33356411) (lf 8315626333429780) (lf 33356411) (lf 33356411))) (node (node (lf 26147) (lf 34142485624) (lf 26147) (lf 26147)) (node (lf 54365831) (lf 8459665578967084) (lf 54365831) (lf 54365831)) (node (lf 117443) (lf 29976772656) (lf 117443) (lf 117443)) (node (lf 202005) (lf 16383194750032) (lf 202005) (lf 202005)))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2fb8d0618d817222a8d8518dcde6179442f899848a75b845a7438c9a8b084ca74e847a74b84024af8022009805a02680aa10b80a272d9d66735878630f86521989d4a75e8636747a29e8a6a246185907222a88ba3e69d7246c8bee3418d9518dc28e7598c3e1e18c9a2428d2a1368d961ae88aa757868611190564168f8e3e590f242587ae18d8a363998eb9242dd6672d9d7224288ba5e352bf899848a75b845a7438c9a8b084ca74e840210c8c3231d8c8231f9d727599d7a1e18e6e19586627529cd68b29d1e0d98d99417cf9a4174d9b10084323209d6631d9d7211e9d2e72d890a22e92be36662cb8aa8d1241d91bb2fb8faa46e626711e9d2e10084e28b2a26674762cb138848a75b845a7438c9a8b084ca74e847a74b84028b1a2ca75da2ce10c8bf630c8c763208c7e1369d727599d7a1478d0a1e18e6e7528bee1ae91ae7578f961a1905a11162cf8b284e2122847a74b809a10b9cb61489d7234a8e5e36262cb8b184e2100a2398b1c4e211e9d2e1008022050843272d8c761489d718b0c4ca74e847a200845a88c4cb33588a4f22a88ba5549d65200c47a74b84028b09d5e116848a74385961649d767338d3605384de13586ba10a854275286521959cd675e8546035dba66ea876a1d4874e0a18e6237481ee3028cae0358eba2938a5a2ad88721e480de2528cb220062c311e9d2e16386471169d0d132c4021919cd602884ca10c8bfa874624b8929d1d8aacd1212f44cb11e9d2e13884ca747845a122a23275ba2aa8a862bf361a2a73488d262d762a3138847a8a89d2d74add1e138847a8a99d2d132c646735829a100863a1519d72138829a028847a74b84021b384ca7579d2a308805602b845a1229d0e75b858e3268e16112a2bb179a2af415921e41f5d2b100a1d1191dd2a747864614f842a752866e8ac4647100a2ae2fd8bfa31f9d7a19b9d4a1b0864601084d98abc40210c8022009a2ae1918c1613662af1b09d4a19ba2b675e50071b0900574ac47a74b84028ab9d2a899c4ee13c9cb675c809a8995d2b8ab848a75b84a611e845a88c9d0e74b84028ae8bfa31d8c8210b9d2a1909d7275988aa0108d1238588ba12f9cb641a81ae3e3820641f85e98aecc9a1008432009805a02680aa1909cb67598c1689188aa22e8d9675c62b71008c7e39f843200986418abc4a611e9d2e138842a116848a743a23275b8c9a8ab9d723448c3638584be41a8f8e46f91d2335a1f23a6a2b375e8e7e3ac62af138847a74b856272da29a8aad06a3e3907e38985e58a9c45a1229d0e88c9d6e32684464168f9641ba2a38a684be72d8d121589d718a7c4a611e9d2e100845a1229d0e88c9d6e32684464168f9641ba29a72d809a10c8c7675c8d1213c84bd8a6c12a13b84b98a5d05a8a4d22241b628f3fe82c18a2c28e1896287100802210c62830ca86e589fc12a140870612ea26a437627b100843189ddcb6026843189cc78e02a8c821f3626f3058d89401cd2a1364fa33e8900589ad21e41a626731d8431245c032135490b2458b2e24262632baa25f2e38a65896d20243e625739f8645894d1da890d202411578f5e3865a741847a74b845a890624f34f815a136624b1b09d494afc14e4af84322fd84d5891c12a8918f8e415906a11184ba184869618e9d39891cfce05c624374392be174976e88ca23f16485967339d76053a23b34d84d574acc3231d9d723448e1612f8d6241a921e474544b18e863e0098bfa10c4d9b72d85d2733827a0839449364cd922fd8d996a9c3fa02f85aa1125a9b3018d856a4d23e40954c70e781ff2a1902e484916d07ec1fa00c81fd530dd06752866673549ab53189aa530899225994ed531da9253094ce25b94c56a4da926a689726a95a93268898a6a449ab26a899625f9ae9746d48e57080fe64554c353694e225e94c1732ceee7325d1302d8c9a1125ccb3838f2a6e25cc30568b5d72fdcc272f9d1a1619cc972fc59a1609cbd730dd2a73085b274462370538d2a1374bbf2e98bbe3d38b52253512347b912188cdd0e74b857e747622f2e98aee27d8bc588ad6aa5b08cd25af6227076a209888cba626e8892254620b0c783b5215cbaa882484321588422ad621f34d8dd5886cd3a1354eeb2ad8b5e3a08c2e3c48ee9885cf1e3c68c2d21fc332015487321f8a9221c55531e38a5a31e87d554ec1b654e4d2f34c8d2e2d7553b54e81be5544ce70c883260154ce348a91512f5cce62f58ce1230c88623062137cd847a7e65143763847a7654faf3eb9141883cbaa1fb889226d8951882c7ee25662073c58f55880c89224061ff7499d0a1639d41377cd361374ddb3778c0637661fb0c1a1f7409923e40346e313384d60ca8d3a34f8b5d1b2c6ca05584d91b7c6e22d686dd87ccd1235761ef3238d1636d61eb0cd83b9879c6121a34dff0b682ba0c04af337f8df286b4a6f2868a6e2bc8a45878c31e0ee61df0b7839504fc13e0518b5d876cc1e2fda1d70288431874c29a19061cf0fc841d) (ReplayFast.packedGroup 6 0x2528ab634088422ba9d6628e98212f9cc4e8734bdf2ba8ab51a6c3f21054637310a1cd157c0a6554455b18e863e00d8c0a11440131168011111cfaa47f433b48091c501bc33e0ce8055005c0da114401301b8fa2005847a88c97661119d4a3e8806e7479d0e11ea2321229d6e326855e3e28f8e474801274b842a156856275c8e1630d8d5e3cea2b1156c55a111c4462f7455f01b847a88c8fa2005976601b9d1e3449d721578562156dcb6752806e11ea23274783fa005855a757869a89f455b1da9cf5004cbde10a806e11ea23274783fa743848a75b8c9a74e855a41b8f96416844a00490723e6909a0058446752869e18c8e6639b8eb275e455b01b847a88c863601b9d1e0fea2a22f9869e04a9d4a1569cb53e2c3fa415906a112800e1304e573d08db1366d2223f44cb331aa2792f9c06e74783fa3e8a2a2130869e3449d4a1579d71111c48a75b806e11ea2320059d2e1579d7238584452f7c06e11ea23218d470b3e2801918dcfa2005976518ac0da1358c06114453f3cb870905cc59e17940d734a8d8901bc40201b869605c8d36137853e150845a743814e035453f05c8d3601b86963e8840213680220508d9910ccf9200641731229d6e11e9d2e75d8e0201b86963e8801610081725e58e5631d8d2a10c8022136406f1169d0e01b862a05cc54605c406f01b9d3a1169d0e14f86351aecc76362463718a8542035453f34d848a75b845a743801611e9d2e100814e1358dde15186ce75c9d5e385858e111ce6260a406f1169d0e18a854605c8d36150806e035417311e9d2e1229d6e75c8e161169d0e0059d76395859660a40d772d801611e9d2e733827a0838592517406f1169d0e122862a1519d7214f9d4a3e8801611e8e623cc806e1c28ffe48090e101bc47a74b848a75b845a743817218a854675c8e1614f9d4a150842a111868675783f6005806e0359d7a3ce997501bdcb6735828e01b86320b08e6639b8a363af9d7918acfa2005847a74b840288f9765189cd2a135444705c848a75b845a7438c9a0fd8fa2005847a74b840218aa28a1898bde2f98e6e735801275e80a21138c7e10c905615185423e39d7272d91d23858cb105cc48a75b845a7438c9a0fd847a74b90963e5905a05c9d5e163868611141731169d0e4248f8e3e8801618d81721ae9d4a437870518dc48a75b90923e38fa2005847a74b97661519d7238586353e8c47a74b84021388fa22fd8c7675c852213c9cb674781421354fa3138847a74b84023e89d4a146a275512ce023354fa3138847a74b84023e89d72148a2754afcd3a2d751fb48091d9477e2ae17b51b38a98d953e8cfa272d835e73d50ff28d8a3a75990231e38fcf23e87d53ecc7863148a3a1eb4fa3138847a74b840213b9d1e34aa2c613548f7100a1d5235c8f62358b5d3aed21e4244d6b3ec90212faceaa0b08fa247e4a4f3aa88aa28d8a3a1f59d65242c78e1f548031e187ae3aa90fe47991f5186cd5e17991d6132d222420417311e9d2e10085961649d76733814e377401713281720058696100861a31f843200980a28959cd674e8652752880274786a21d89d5d200c40205c80161a58c7e10c80268959d3a0289cd60269cb602a802211e9d2e1368d2a75c8522242461b75e861a2009d39186c48a75b8c3a1169d0e32684ca05c801611e840218686121989cd6028843231d8c8275c9d661e18a4e747a23234484462fb905a48891ad293e1da0288172005869610084da050a2c6366480313281720058696191c40251244cb05c80161a5847a74b840213884ca747864674e845a1229d0e88c9d6e3268802752855a1579cb675c812a3448c3638584c241a863e3e38e7e46f91d275e8cd63a6a1f1200c69618f863a39f829a75e866e73546471329d1e138817200586121a79d4a156855e72d9d7204a8d12747847a116848a743a23275b8c9a111a29613044cb10984e205c801611e9d2e151853e1509d727529cb61be84ca74e865220086561849cd675e845a1228a4e7439d6e326844630d8e164198d6a185cfaa47744cb05c80161a58402132829a735866e75e8e7e18f44cb05c80161a5840218e442f487905505cc3f619140178b084ca74e847a74b845a1229d0e75b8c9a899842e10a842605c853e15185427529d72194865630d8e167359d7a1858eba00587862fa844a75990565548f8e22a91d235846171858fcd3aec47a74b848a75b9d72385845a7438c9a3ae8fcf8ae84453aec47a74b848a75b9d723858c361169d0e326868675786363e3905646a8bee3418d0a75d80d611280be73340d7122847a100814e03584dd18dd07e179417310ba2661229d6e1169d0e326a2c21329d3a7479d2a8a8861641b8f96416844a005817275c8c368b241731169d0e1229d6e326a2c210b9d1e8a8906e3e5905a1128016003800241c8f9a46c906a3e38fce1329d3a74a8616109842a899847a74b855e1589d4a72d86521959cd675e8636759955222a817118dd07e3f38c3e)) (q (ReplayFast.packedGroup 6 0x6683798b1c3922c689258b0c0360b34fff2b58b960c198223ff62b32e3818a0b283798a8cb8e0df83820b282c68a7c17a015629b433902947ec2da41149db2e98b822768bc543ed1fa43e505741588318a5c1d207680558a2cba20b5839589fd0160c1511f484911d89dc15e23162670648055290ca1a29062631f78839427d09e3e7c01a4638f9d877c2d60bf57672e88746877515f2e8873e87751331fb97653fbd1a24574a7743b8fed189d23e44c430b10286250bdc30a29d82f5297ca262974fcf2898fcd41ed1ee41e625f2248b5d895c2d6411624b2cc8b361b9624725081f988fc19a0a1623b289a26188cc68e889c6ae87cd0ba433d22a43361eb02181ad42dd23e42d61e70ba813a01561d740387de459d23e4598a8575ecee23b98c2d75dc3ce2eb91021d58ab23d45d73289a25d75bcba627c8aee2f0513f47b913d759c0fe0c15d5f3b4a1e574bc9fe2f35d2b1d59d1f2ec8f162a98f51743cd927e95d0728b8b5d73dca820be5cd703f82f972dcbb272d5ccf2b389a62ee4aa72a98ab272dc74e87a4a4f2898a4d40ed0ee40e5bab40b868e42fd21242f5ba70bf9823466901748490155e3ca86403923e4595767372894d554cbae1d583ba2d68f51530c2da1ca94c143fcb960c68bba464923e0b5873243f51032eb875687850274409025530cad62e5831a454839548ecf123c38c2d3a3ca2e3c38e8d47fcb962638bb947dc5ba84c51e72eb8f161d68f5d299ca262994a5f1ec8a5d471cc5e362519f2898a5d455d1a2467463b0a68639454e1f60bf511b36e8dc230b50072af8a1a0b582ba0e59006291510348f919143fd0260e550e70baa225411caca2869045431d0ee431509b48f9239425c1d20628055424c31a3c08ba20b786121ca86ae433922a40a839541bcba641b5073184867941bcb862f2506b20f9057454922a446504b4849155411ca460bf9037454922a404501f2eb87523d45007454922a40a500346890353ffcad62ee441f020841d3f4caea2e38a613f3cb8a1ec8a613eac14288e4fa304090564878fb53e6ccbe32e8ab53e5cd363744f9330e8eee33548d72358e7e0148c2d3e3d1a24074f8b3db85e5152c40a050854a1364f3b34a814215484d9132c4ca410401732a80153aacc6e3654e670558b5d14fc40e14f491732d8d362458451359cd2a1344be310386392efca922a58bbd2f6d1e64394a4f2df8a65236c2ce2e38381156c14e135428b1568289235c40e39f8641210d18e44047f73178d851f5c42e40f47072fe8c1636546c323788fe2d7455b1de9cf512fc8da2d7429f37a829d105c7f601542a31e18a3a1ea428b74b828a1568696103801274182a2105845211c8cb675b9d763108e0212f9d1e1b086ce7529d5e143859e1c144bf103801274183f2139858a34584be41c9202411841e01ea1d27354417103803619042a31a5840e3028c1639f845275e803203684727339d6e0a89d1e13586c21b384e27529d5e1668e261c142a30049d0631583f216184e604b84ba41c920241182a2106841e7528672105455b0a2840e156463f103863d1f4c40e3018c16114803619247070a8856741084ca179453f00c80421148c0a192428b74b840e743828a164a232165858e7339d76757814e34d86ce137428b74b801274183f20a2921e40f82a27528706159853e10745670049d063159d7a39f85651c1c40e0049d061388512139851672d9d1e75c8142401456730c8eb114fc07a105c072735836672d42a3103801274183f21bc850e0a89d7a39f841675c8c4e1598419105c40e39f801274183f214f8416159e1d2530453f31b8012741805a020807a01c9d667359cb61e38a5a3f342a30fc8c5619a84190a7cd0a357428b7439d2e1038012741828a18e864239f9d7a3e280127418c561a583f20a79d1e1b09d4a19a841a4119202438853d0a7d06a41584be12e8be200384490a2d06a74b840e0049d060fc804200980520a282a20a7829a735807a2f6870618f8bfa3058e663a28e8639f9d7a31586721089046412920247991da40091f63e3856613688d6752854e75c87d23ca8ea91f4c0127418c566e99baa28d8a3a75987d21f5884222a9d6e3858d61235c012741867231588d675c8f3a2938d65235c012741867201e9ba66ea82c228d8a3a75988d61f545670049d0601e83f219c8c56108904a479900241a9d2e74784c204a9cb65d9856615b90fe0b045670049d0601e83f219c8c56108904648091da1599d723878f2a87c4f8f0049d0613884e61369d1d1c1c01274187063e2c50e139a2491c1c6960049d06735807a0fc84be74786c275294c21c184152f6c012741829a735807a41a90567439d2e0fc8bda2f8844a00380be7338f8a1a58f8e74786c275294c214384221c1d04648090e21c14f8f0fc84e612e4f8b004829a735829e010840e18f8bfa3028e8639f9d7a3e39d723e284a13e3cd0634484de7474f8b0049d0619c8d066e99baa1379d1e3459d7638b8dd6) (ReplayFast.packedGroup 6 0x5168962261860633f8e5e3728f7e5f9545b90891926a48f7e51664271c5832a1d48f168818f521ba86e636e8ee2135a40301086415f4d8123df980d1d2c74a90057c726989865f48dca5f164232d98bb9907cdca253641b2d9918d905c3ea8f664130ae9791903da928e0640b2ac83c5901c73e900c1b60e763ff48e8f4d8fec7320e6545b8f997ae5ef831a1caa289515d45a3df9455457da9245757670b582ba0bf90464038b026a497658fdcc7633ec09a89e4cef33b8cfa30b517b45e88421e963f333e87b621a63ef3c586e52c6c1ba2c689298fac31a0e4423308c8392057830e0e163e70f396858f8c1ba0e463df2e48b5d8ddc31a8dd54570f8945555de3de55d8ad65fb63df2b28abe55e63db8f68f863de9805514c3e251463db6008f8260563d744190518f4c3e251363cf31c87cd0ccced23bd41e70cc81e60ed63cb06ea2fd8bcca3e8bc88c98f1cb72230a2f228f63c344292158efcc0a3ac52371ab90da48d63bb39e8eb13d7cf163d763b78db83858ecc7ee25363af3728f4d8eac31a22190e98e9c09e1f263a306e8399475c7de475639f07780558e6c0da11463431f7a341880c9be880639746f8cd58e4d0262ee638f32089098e2c99e2ee63872908ce24658bb98e0c72a0c6a2e12c6cb1a0e4637f1fb8a0d46bcae646b637b2aa895d46dc7b246d506b1e78b7241a8a416e9dba62ee63771cea2898dcc2da0c0636f02787cd8dac2d606e82fa8c6d0168c6636704e81ad8d8cab20ee62ab27ca2a940dc2ba40da35973dd11e20d483f20f883a28e9cf5343cd0e3e7635f2bb8bc98d6cb760ae8ea2291635789fa3198d4c092047634f03a88758d2c0ca04763470b5a34306e91a18cfc75a8cecf163d463373d48f4e1c88d9e0e7892a8ccd13e40c413f04f81ad36fc89e36f894d8cbc8c244b8a858cad18a47063273fd8ce228f6323022811d8c7c1868c1631b40b913a46863171c2903d8c4dd7a3d3630f02181ae00c811d8c2cd2e25188a58c1c89a24163030b683058bfc7de24962fb027890a31c8e618bdc79e29088be8bcd12e45662ef10d84a18b9d0e6093817a062a2e5415cb721e7905629062eb06283898b9e20a8b1c2e601562ab2bb8bd1733cc7a1f34ec31f7892d3adcec22fe8eb548fcb862f3522b87384ca17c52232c68925487c2e60a95213459914d483ccb61144f9f3e79179480cff245e51f331987cd40dd0360be51ef2df8ae62f051eb1c28ff9478c0aa320a279475c88624851cf368892146dc7ee21a51af2df8bc946ac08a0248a61449c96e35188be248862644951a32e6a2c5401cb66401480331488011b8c40a1b850ff2b590fd235c40e2354dff2b28dfd44cc9c644c518f2e59ccd107cc5a107462b10286290a7cc360a74d671028d65245c40a24550ef0fea2a90e6cba20e6462f0ff862d18cc3fe18c444b0fd8449130c3fa13044bb0fe84b9131c3fa13147a71e187a51eac7861ea47af1e187ad292ca1a292441b0fc8419249cb9a2494a472868a4528fca1a28f43a32e883a10e4cba20e4439f2e8839d3d1cb9e3d149332e6893124bcb9a24b49232e6892124acb9a24a44230fc8421436d0ee43650b343b90b145cd1a245c510b46891093eed2023ee5177488917510cd22210c50f748890f5410d222410518b48891d504dd1ee04d512f47b912d3fad1ee3fa510f484910d45bd21248350ab48490a939cd22a39c516b48a91693f1d22a3f14fa748a8fa544ad22a44a50a748a90a543ad23e45b429348f8291432d23e4324fcb43a8fc9461d0ea47a518343a91cd441d0ea4414ff34638ff13efd18e3ef4bef4878bed1fad21e1fa470b487870945fd21e4784fdf4878fdd39cd1f239c4bef46a8bed45ed1b62fb517746b8bed2c8d18a2c851734618b2145bd17e2c8516b4608b212a1d1722a1511345e8a85443d16e2a1510b45d8a853fdd16a2a147eb44287e93fcd10e1fa4fcb44487e90a4cff20a44fc73fd829104dcfca04d4fa73f18135006cfa6006444f0fd844d8b8c2de0e5cba20e562df2b58bbb2e58bb9297caea2e28a5d440c3ce440463b10386393f4ca263f44fb301f8fb1005c406005455b10285593eac40a3ea50e72ec90e5882cbb28826237102a235886c40a88662072eba205377c40a37747c71e387c51b2c40a1b242a728c82a5114c40611444cf10284cd2f3cba62f34bcb2e98bc92f1cba62f14bc32e98bc129aca2629a4a632898a61229c79622947cb1e387c91f3c78e1f349532ea89512f4cba62f444df10284dd134c40a13444db10284d9135c40a13549572ea8955253cbaa253495b2ea8959257cbaa2574f5f2eb8f5d3d3cbae3d34f572eb8f5574ec28a74e464b1038649190c40e19061d3103a1d10f0cbb20f061e32eca1e10edcbb20ed43bb2ec83b90efcbb20ef4f532eb8f513d6cbae3d649db2bb89d93a3cee23a34f3b1028f39893c40a89362db2e19d2f2e983e674b62d706683810f1cbb20f162d32d990458b3c7de1e788358b2cb92))) (q (q (ReplayFast.packedGroup 6 0x1da874e1c887160ca82aa0e0809604b96ea6f299863db8f720b380360aa8eb6571996a65d9d2e75b9492047991a41a97b703f9cfd5bad95e2f695c263799825b0982e2b28efe90d4bdb3d88e9667095c904bc32a1c5876a0e080960b3829a28c804200d87521d387220aa812e3ad8bd943bc7023a68ac62dd8a46458904a42c922e1a085163cf50e36d39d2e6d64bdb0ca83822f6819607b90e23a69fda7ef8f32193a00a1589f49438cf8a3bf8f6a438964655895965078ea206d9e612f6dc020ca86e21bb8efa2f68f8a3da90e2591957e3a887027f650e343799ea5cc98926d3a4362ae8bc9437cb763a8a3d2411908b0b596e93e2db6a59c8f1f6858ef32dda3d12f6ce9a3d89fda3cd87025ed95868f497f904bc7161da87521d9874e1c882aa6f29c063be86d63ad84ba04b9f8a7f69fae13a97f66079786560968a5ec870f2b1a43504bc2aa1c8874e1d4876a1d99bca7018efa12e8eb61b58f1e3c6832a1c583821a5812e7f644bb3bca4523a799ee6db973690d989504bc0960b38036010819607b84e23ad829a014804e0aa870e2f6908a04b9f8e3ad84ba3e28ef29148e9e67b9b6e90d97353e2de8e161a0dd04bd0de89a84e2195864e04b845a158842a30b8c8a3e29eb679f9e8679d857e43b4f8b2f6908a438905e3e2a0ce6a9a0913e2c4ba164858682244bb3e298c104be0368149e6a04b858612e5c070ca87160e080960b3829a28c80421bb8eb670185427139c8a1959ca71939f49722ceb67ef9c7f19a9f29713ceb67f69c237089fb170cc9ce2f35c231979f2d701c4d61b8a1da7019ca670e865e71f5c077019c8a19a9c31701c6561939c4d700dc227018656700645b15483096f2c32a1c583820aa9bca065a4576d99a1259b975a62e952a2b282da454a4056f2c32a1c5838202582ce0a68a3201080360aaa4561bb86e22ea9b3e080975a62e81ca6f264573be9b666849b9659b975a62e8aca90dceda0b682fe4039a9242d909a0e786921718f458b3c5f615e61733ad96463a8a4356d8c3ba0e082e6699c0960b359df66b8a46672cfee42b49e759295c659d960e57a8f723db8612596966685c83ea2f39d6e279961e1e7962966dcae23de8f623df9b6267c9a666d59d6e74b99ae6ae950a42b80fe3e3a37152fc0fe52f54ab6839a0275b9d2e0fa8bce66d94aa25889e627380fe672a2ce67746b70b68a1a2b88f723dba4562918a4a2c08b721ad9a7269f9a420fa8e732798bcd1adc7862e78ed2184872e675a16e42e90c242d90be1d890a64338e724429206490a16619f86b63bd8f461bd83f23168d16325841e46e9051915cb9e3b482da2868ae2453916233890b64598d6a4828dfe3bd881e6759a7269f9d6e68b59d71cb9d5d670cae22dd8f7a3d88f7e291997a639996e4589d6e0b69d2e35a991e7359495528caca8d6915a458912242c8d6a5288dfe66b9a8a3d98f6a69e9a6e75b9d2e68a80fe52d59af1be9071528caca6858f663da9a0667e9d6e0fa9d2e2f399ae528896227989ce03f99c28b399d590dd5c290d966d910da5e67a9b666da86120b68f663da872e3b6868e6d69b4e4309d6e74b8f8e6ac95022b7a441911e44a914906a9118e9e3a699ed914e44e6578e96571644f3a78e9a5926447912906a9118e9e3a69b6e1cb9a61912e44a6578e9666194923dc8f6e65a9d2e65d644b3a78e9a6db95063dc8f6e6d49d2e6d764470b68ef241a8e9e3a69b6e6988f723db9d5e6d49b5e4309d6e3e39ab6910c0fe8dc506b3bb8ef26578e966618f723db996a65d83ea75b8bce41a991990fcbca1d88a9a0ee6327570997e63799822b282da2dd8b9e3b68f663da99726599d6e645a3260fa8bcd8c9ca1a27989ce64b99421e787de8c9643b6378e96638643758286fa59c95e61cb861290ce16e1d8a165584d6123d896098a4e292420506b25889e603f906a64c595f655995e3d8995975fdd7e72e8222790642b1fb89c621e64170caa3ed904c7be0b28fd18f9d02690863d30b68ea24115d3b27b8279606c022047462b0538629602c5de08e57df34d84d51aecd2a1ae54530fa94515f4e33224b57cb05084d55e8c2fe1a390b640355771e58b5d515d4565e8545351495765e8d8066028f6260055775149457515981e3dc9815515cf7e3da9819514e416514957a5608f7e55f54530f394525a0968a3dfa3e5514d5762e882d65f794565fb945260197aa5f398022868b763b480fe3a5830640390123e39166338921628f945b2038ef5515d7de0b5957651597f68f497ca2db97c5515c2d60f88b665f494565e8945a5f697c726980fe3ff545b51689a63df97d55e8c2d62eb87160ca87523c5a2063d486ea1b98dba3728a9e18384d600c8022056811e2d78b9228197c69089d3a46480fe6a497a290197695f7c2d655d97de5fb98066008b763a5a412411642746080195f7d7de5fd8f7e5fc57df2eb83e25f49456909a42a5f097b28e09a92464a42226789865f797ea90bc89244c642b) (ReplayFast.packedGroup 6 0x85b9e02818872614b977937fda3a35597b91cbd7aa35599b9022c4ba3ad9e8e04b82aa1cb808a66895e667a98de2b28b763a886fa8d6916241290b248b86822c187560f39d762cc9b621c78dfe5eb408b1cb812e0aa808a63f9a5e3bc960937fc77275d8efa3c48f3e13684fe145a0cd022c72e12ea0de7a382aa37f8612570995652a82da2b287560c783ce44083be2a68ab20b982ce02280965849b621dc82fe2f28f5a4059966466a4223e0896265c828637281f5584cb323d454bf1c984aa809a0be1449dd937fc72e3c08eb604b863a0aa8dfe71394aa1be94be59197320c6872a53086ae6d390d24058b860fa96462f28aba0bf54bf1be8b763a899ae85990ae1d88fee85b8a461ca8aca55854ab71395c265596c22dd831a1ca94c26598b860fa8bce8d794aa40b839552ad9165708aca405904a0c08a42746879e27a992d37fc4ba7a3812e18e87560c783ce44083be0b982ce02580a25288dfe5e6982e1338a6d528c5f61c7856a88d857937fc72e0aa94a255f8dfe5fc54a31cb84ba1d59e8e04b863a0aa84ce29b98925658dff2b28ea2918472f12e9e8e04b863a0aa9a86684966e65f86121cb9b7e530975a1d583ce75d8b323c49b621c7981613698ba29bc72612aa0d51cbd66e6d98aca12e82aa2e183ea2f28bce8d78a962a69ada554a45674b9b8a25889ea2749b0e6cf86b71f78a6d12ec12e0aa84ba1ad9a866e59b66684966e65f86121cb8aca3b682da5e84bdb33f89fa21c46b718e82aa1ad8dfe52a8bda6378ea25288f6a2e199f952ad9569108f6a2e19b4d37fe1725704bdb2dd86b60aa8aca2f68ea23d98f6a3ca99726598b860fa8bce8aa8e7270c8962645992e72999412f6c6b60aa8b762b28a4645890b23da89e62e194a28c949e765999ae69b46b73ad863a0aa99826a29b6a59c9a161be86123a8a1660db94a112ec12e0aa84ba2ed8b860faa4462f28aba1ad8f623de8bda2dd89e629195ee456912252a4bdb3d8995e66d964d279cf7a3d883ea2e18bca2bb8aba2dd8bda291916242c8d6a66b9a325849a8237fa2da52f46b712e83ea2e18bca2bb8aba04b82aa9118eb618e8ece6a386b66db967668699866b882da1849c8679a46b712e8b860fa8bca2bb812e0aaa4463ada0de3db89e61ad9a0a66ca2da529a3225ed46b704b8eb612e8b860aaa4463db89e60fa8bca2ae8aee6a38f0a3b3863a1ad995e6f2c6127ef49e70fa8b862f28aee18e89e659980a639c87c91adcb9e0b686b679a99196a3cece6699a8e5839a2e69882da2e79e693b3ced23b39a1912eceb604b863a0aa9a7612e8f623dfa46668044bb69d9c2241a84ba67f965a6e19b520b68f0a6758e9e42e86b63388b6229144bb3dc9bca12e5a7769d9a8e3dc9a7169dcf623df9a75919dc223d88f7e65b9b565978e9a918d9ae672a359917e0ce3bba0c58b0e2c2918a45e82e8526773646313985121439dd5917c4f613e9de98b0e2c280f9dae140a0198b0e2c276a851a80864531398516143a0f18bdc4f613fa12d8b0c4ee13a9db5778c4e61449de1837c01e8b0608b0289fb331fa2797add82a63e84aa5e55b630c79b617a3c02201082cd7a1cb668955e776788e9e6355c232b49c2179aca1a204914e4588ce24598d6a48283022078ef5739c1aa15e5ca7221a2f5415c7de4155c8b0b591528a2545b029890929bcb722219056383a2f5204ca1a29b8a4a20483024038d6a459921a5164813204882a45992063bd5c7f03fa369713c2de0b69561708cac62b8964141cc6f641c5c0703f861273959c36798f6e67c4bd73bb8bd5401d9c24015c030b68e9e8b459c3708865671f581f31d856289e56a30b582da63987565a857fb0b6a2d147ed1fa3e18f7265e51fb6588f6e65b515f0b69d5d401dfda7299fbd3e2db961d197592c1d5e667a90de6844aff1e78a411c3c1b67ab435b3b38ed2680429b06e9d7d04bc71604b915e1de83e20d4835a0f383ea0a68f169058f523a1a1d112ed06a1c38f725fe429b0aa829a0b3801e00881ee12e8b062c78afe6078f8a915906a1c38f726db96765d88e9e401470f6d4965a47e99fd0a6c7160ca82aa00d80420a681ee1b98efa12ec4ba670a4566f28f725d99b52629965a67f870e5d15bcb6db8b666e159c32db8b766d38f626d544bb12e981f6709bca6078f6a628874267e59c3915906a5fe97673dc98a61d099fd12eceb63e2a45641a84ba7aba13a788820e5bad5323dc95153e2d6ea5d98f8a3da9b4e595a3d267e57673d88f7e6709b55457c12e1c5832a1df85f6457838202582ce010829a1b9a21a1b7515f0ca8b3289286ea874829a30582ce00884d504bc2aa1c8874e1d4812e2d88b8645797666f2cf623df9b5665b99c3680a3d259757675d9981f3e299815d9cf6a6599b4e4379655457d7666d99a126e5966e5d698ba0b68aca90d82fe2c7915e403576741a97665fedb6e686967647ece9e47e57673dc9b5259699fe5d18ac63a7976541ad96a3dc998504bc752)) (q (ReplayFast.packedGroup 6 0x5779e762dda25519fc67e568a43a7a1467f3a78f7e7a195e9070d9ee3df99e104bc08a70880a63ad812e18e82aa1ad81c219f8f7e69894c2592467f6539b526958dfe3a686fa50b41c30708b763a58a463df914e6a4867e8e098f519fce962dd8a4645890b23df99ae8f49601070ca1a0b78ba23b490ea65a93d259693da69c8e9e184831a1ca9d5e42e90c24298ce23f18f8e400910a629907219f8a4a8dc83a2070841e01a80ba8c550eb43a990253095c543acb660b78e9e291914e42da2d25838ec31ca9d5d1addc221ad88135cd8f7e5ca46b71ad96c65d19c0255946b72dd8e962918f7e45896fa50d96b90a6c0a60228eb604b863a0aa8b862f3a35e2f289622ae829a1ad8e9a2049d2e27a89d23b090ea50c8b762918f7a45896fe50dd0b266b54333de972d43ace9a5048f7a2e89a5a6c69aee3c0861266b831a2218b7a72090ea42854130b78ba23b48e9a2dd8a463de916242c99ae5819e6a6894ec350494326629996667998e3b0999150ccba20c694323de99e550ccf023a68a1a2dd8a4645390ea3de99be22199d1504d6da5b496de5b98ec25b548130a6808a1ad8e9a2e18bca2aea35e0298eb6837812e18e82aa8c8881250496ce55094325b496de3c086fa03f9d5a1dc871e74c941743b967d504ce9a3b49bca5bc95465bd94360b69e6a03f9bad204e0de2e1a35e8c8829a02286b63a68eb604b863a0aa881250494161be861250bc72a90c54173a68ef268797b652b54130b58e9a8d7906e502d9aa5ed9499454c2d63a6906f2dd9045204cba20a6808a1ad8e9a2e18bca2ae812e0aa881257695ce2868b763c0831a291914e43a8f7a5789c3239c95d622195d1204c29a02286b63a68b862f28aba04b82aa20494165048b7667748138378b868d7a3220a6808a1ad8e9a0298eb67a3812e18e9cfe7ef8f7a18496061819c327eb81f20859e611adc29a2e18bca2aea35e029808a3ada0de04b863a0aa86b68c8881241b960e57aa44e6f2506f41b99ee66c94a63a797b541bd06e6989ab6701950541bced20b58ba23a79e6a6f29a2d204d6ee5c1970e55994425cd861203f8e9e74f46b70a68b862f28aba2f389628d780a6022812e0aa860274b89ea274906e1ad88125c5970e5d497363b097211add64a587962a59986b658e506f67b9a0a66c99c66768ec33349055204c2d62e882aa3b4881268b9a623a79e69204ced20b582aa0c686121ca868e42e90c24298ce23e390020c083a203a81b209d81962049b220729895204ced23a7907220497d90a6cb862f28aba029812e0aa829a5b1990263895c6321c31a1ca84bb0b791528b8429b12e8b862f28aba8d780a60228f4204b82aa0a68ec274b8c8674b94093b0cbca2ae8bce258a35e3b09c3239c906e5ad95b6642993652087de71f506f2dd8e96291916235a906e54f96aa50b96a2735506f2dd8e96291914e2868ba289595a656c95ae3c0a3a93b0d40a321cb763a58a46338920a0dba22a89595aa33495bd0dbcef63de8ed2636429b0db84ba2e18bca2a58a922f380a60228eb67a3812e3d68f522d68dde0a69c3288889d2321877e0e085f602581ad321c71e5028e963de982a7ad96be52281b679f429b2e18bca2ae8bce258a35e022a0de0aa829a124a3221df9d2e27a871e321429b0db829a18082760d9877d0a6c12e7a384ba2e18bca2a58f5a3778d9e0db8aba2f389628d780a602282aa0a6877e181906e3b0940b3de99513b0cb763a58a46895914e1898ec141bcf7a5af429b0aa87720d9829a2dd8e96291914e1898ec289596aa50b968e03f9cbd3b0d5aa50295b2562953a3b0429b09d96b664d829a520436f2e18bce029a0de7a3836d321cc863de995264f991264a8b763559ca5321cf7a5e5436f08089d207b40a712e83ce4408a9a41b84ba52a812e7a387560f3831e0ef91020b982ce028809652884ce0db808a48c80a63df9791029c12e12e808a0f3831e1d583be4408ab20b982ce02580a2528836e7a384ce52a923270880a600b802a18e8eb63a382aa8b086f275d8f5a3be8f7e6538b763a58a463de904a658922e4468f3e33d8d42321523364098e248c979d52ac3ce1d5877275d8b326d852331d594be60c436f04b84ba1d5831e0f383be44082e60b380a202594a22a6808a3ad9e8e18e82aa0db9d762cc8f126d88bca13686f21dc9c2248c94aa1cb8e9e2d999fe69c8612780a062144a11952ad7f62d9980548cd2325ec97f65f086123a78a46672867948cc72e3a78a4645890b21a09de277e84fa833472f69899ee625861229b436f04b84ba0f391020b982ce0288eb618e872e0db90053f5e2423f5472f04b84ba1d5831e0f383be44082e60b380a202594a20298a9a0228eb67a3863a0aa9b621bc9d762f28efa3c49c22136872e48c8b6e2dd9a5667897ee37f8a6e62352333a68f3e48c922e3fb90aa291867a3df8dff6958612678472f75d8b524408a9a0f38bca3a687560c783be528863a35089123df872e37f8612) (ReplayFast.packedGroup 6 0x695c656b8e723de95bd10ce35e646990639c81333de9911006c72a0c682de2e88b862b18a1a3b4867e79a82b60aba40e481914e3bd8cca3338cd23468b763c08a3e1e1880e3fd910e44290ce45a902e43083a21a3869202f81320ff861e006843232191b9346d93239c9975321d05a3418d1a11286b216486f20df8326137a0fe1d9a0cd0dbe35e2f38ac62868ed25b1953e5aa96ae3a582da39c89ba88a96b20db8b9a1f7a3c119dc08a029867a1ab829a2b18ed21ad8b8619f8e9e1848c860ae82da3ad9bde19d9e6a42890ae42d8fee757a35a1caa35e5c34d0f2f89ec5321ce9e0a68ac61ad8b863ad8bca2a58d0e2dc8c861e78a3e453904a42d90ca48b8ef23e3d5663b0c2de3b04ef3184867e1be8f023d88f8e3cf871e3559536561831a1ca8689343cb862f28a962f386123a78ac62868ed21ad867e3438ef21be8f8e3de8f623f1954e58b82de0c6872a1a2a1f27574fc72f28a962f38e7226e955e58c966a2e882de0c6872a1f7868a43691113bcced2559962a2e882de1ca89ba757963a43087de4424d0f8d7961e5858e723de9619321c6123a78b8619f8b728d7961e32186fa3558f8e1c79571321c612587954a1be8f020c6872a48d8f3d0a6cac62868ed21ad8b8619f8eb6321829a5a9947e64095a62e882de3dea35e63e98ea70c80fe63ba1d68c0429b3b48e9e0a68ef25518ba20b78e9e2b18a1a3dea35e58195f270c8e7257e8d0e1f792113bcc2ba3bc429b0a6960d321c6b62e1867e88b9d2e3218bcd343cb768d68a3e57c879e57d4c8725889ea2748c866408f7a63e4c872b18c866909a2e5839a7e6948cd20ae9055321cac63de96065bf82ba50446af029867a0228b8619f86ae74b8c862e19d2e3ad8d0e6548f7a6564d0f2e19d2e1ad867e1848d0e0df838a0c881960668be23f18e9a1be8f8d3f1cd925fd9b5e6bd86f6353a15d343cb8674b8ba61d8871e2f38bca27a89d22a28d0e18f8be23058e8a01083222298b5d343cd921848d0e5cd97f66d79af61ca8d4e85a4d0f1848e9a50c872a85b46af19e80a602286b62e1867e1ab96b65bd955650e86128d78bca5c28a9603f8d0e5ce8eb65cd8e9a1be8f8e1d8871e3d48b5a3c3837a18f943274f8e728c34f8f0dfa1660c88be1343c08a1ad86ae555943a2e1867e029867a8d7970a03f82da2b896f65ad99d64308f8e8c048cb184872a1bea1591abc0a60b7867a3b4808a2e1867e8d788ca68786ae6424b0740090c1232cb862f28aba029808a19f8b0652098f223295b52c1cb862f28aba2f3896202982de19e808a19f8b0657f94ae03fa3024039a92189a3426919c32321da5a3de9a612c1c0a60b7867a3b486af184831a1ca868e43090028b8468b1bc87621ab8efa3d4467b029808a1ad8b8619f867a69796465cca35e2f29ab22ae868a54088cb8e080fe40b90168c0468b19e808a2e186b6029995619f9a5e1a29b6a2f28a968d79ab22f389625cc872a1849c4e2ed9d2e27a89d24389af26c787de23287621c78f526d98d923c38d4618fa169232c67e697831a0df8b5a3d3989236781ca232468b5cc872a0c686125919c4e3b6868e43090028a2467b2e18bce02280a619e95c22b28b8619f98fe1ada35e2c19d2e274868a6504b075b095c27139d1a87ea3811a2c08a029867a65c8b868d7991619f98fe25886b65b0872a0c69c4e1f7868a23281ca60b48cb5f483a11a2cda660b467b1ad8b8619f8eb60ac82ba2b2867a3a89a86321975919ecb8619f86b60a682b119ddf0a19e8be21bc82bf0c8837d0acca1a713928249f960a558966e184831a1ca8ba22dd8ea23c086fa1ab90d243590ca42a90be400917248999ae19d868a1a383a23cf82be0ac8ed63b7813202f8c4e34340a702999ea57998de0ae808a1ad8b05029c08a1ad80a65768ae25b78b8619f99960c698d22f3a35e2f299aa2a588ca0df838a2d68fc61c8876660e907274b819609389d267997a667386f617681ca7a0507357682d6526839603fa1f93f1c77e3d4860667048cb2e18bca2a587621c78eb667b8f6267c88ca2d68f51232cb866348e9a8d795da0de8f7a679a2da39ca30e50246b72e1831e90f837d029c08a2e1867e029a35e63188ca1d88bca638a43a2a586b60de8b5a3d48f6263948cb2e1a35e0e298c690e86b70578ac62e198e21ad98ca39c8f7a63646b72dd8bce258879e28fa3c645698ce44b9c322328d46636467f0ca87160df412f2dc879e8bc40a73a7808a3ad80a604b829a57a412f3a7812e573829b0ae9ed504bce9e3c086fa04b829a19f86063de95e119fc6fa19f956e1c79fd919fc6fa2e184e219f837e0e2a1360c983222f8a166196a07e026981e89ea1ba2fd84f2136a0f919fc76219fa13a1cc958d19fcf7a578a2da50385d6563429b3a79f161dc871e7c090ee55b412f0ae9151029ce9e5bb96ce5508f021be82ba7c587721c794167c0408b02283ea0a6408b029808a04b867e5bb8f7e5b8467f022812e07082aa19f99fe)))) (q (q (q (ReplayFast.packedGroup 6 0x541964a2d88b6a0e18b5e6bd88d2224a3f26c8811e6ad898603f82891e6c2da3e19b5e3729b22625898690190268b742b308f82b267a9b6632887761da8a426d983ce5cc83ba69783e254096460b68f16905860e624a4061cf8799328c2b20229b6667a823e3288f3e69786124048756290501369799ea4158be27ed87266244f3f0c79b664ed93ba1c5867e72d874e0b483762cc8b920ba86e60ef86ea1909af20538bfa305805606897f236587023559fd1328c2b20229b663ad99ea08f97320ee9a5e1c58ca21cf9891328c9e61d48a433da9b69279dece7f0866e7fb479b40b90be1a38ec63b6901e6da43bb1be90910ccc7221df42b308f82b21c58eb60ee95e659b8ea21e6876a0f383e23da96723c5a4163d48ee21908036010941e5588332565479b022823e0ac83ba1e6966e3a88eb60ca871619f83762cc9fda3da86661c096727d2957e1d485421ba479b59b8ea23ad9ed65798eb61da83ce7c695621cf95950eec08a0ac8eb608f8b662af82ba0ee9a120b6a2d227982fe4049016338919a2908bba258879a0f8a4551e6c79a1c5867e7b28b9219a9b0e7ae879e122848621c9ad9279d3f24fd832a1c583ce72d874e0b4867e0dd82ea0ef8b9204e9b0e0158ca206295291a0c18a8a743bb0ae8ea227982ba43742b308f8b662af808a0ee8ea23ad82b20aea35a458904a42c922e1a097fa66849e70f39ed51a0c6fa3c099ae7c586823cf87721c79f0214597ad0accea257982b22798756343cf6a59c49e70f3960a5798612346872656543bb08f808a59b9a120ae82da27983ce0c79a86184906e1d883ba0b98d0d41bc3ce6a1831e0ae837e0dd8b926c38ca254a819660586f67b24ca32d98abe32849e70ae975a5309a8508fc01a022823e67e96562799b4e0ae90de6df49e76d38aca0ae93ca4f383ce0c78eb66df8ea28d6916242c89e61c59cb61d382d20dd9f160ba83be1c0813a60081a20154fc71d591020ff83be0b990960de4dff8f587a50cbc32e487461f0c686fa3c0861d346e1e285b82e62f8470f1ca82de3b0831a43090020e842d30b99cb508fc01a022823e59095de3a782d2556899258087163ad965a1c3876a0f88f625978f169058f523b8864200d8042506955a564833307b83311c3c01a022965a3ad87160ca83767b59fda19987027d2957a116847a1509f627eb959215f9f890b4d27a49d82d23f196020f38eb641b96590b4c31e0f387161d39cb60dd8eb60ef82ea0b99ed67f6813a01586660269f4908fc01a022823e3468dfe3a782ba3ad9ed61da870e0b4888937fd3ae4ec972a0ca87160f3874e72d83763ad9b520ef82ea0b98e9a04e80567f681a21c097ed346cd1a5ca83ce37f9a563ad9b523a6906f1be9fbe7f68be21d890570b9a1e1346ce9e34642d30b482da5b883ce8784d1b0ae8eb67b587767c5870e22286fa0b699991c3c3ce5d1423f0069c220b5823e1c38e9e0ae82fe403888a42d9a723b099fd1c3d9e22649a5508fc01a022823e3ad8d1a3c587161d4a4166d48e9a678a2063d48ee219080360108f7a6d286061c38a4b0f8877d1c3d4fa372988e07d83331cf870d08fc2d63a7888a67f82ba0b58e9e4118b0270882fe4039a924048ce2292839235a921a4068fea2dc8b622228a1a2e88ed20cc9e6a459823e5458fef0f8867d08fcc960308c3e1e181ba1fa90f246f87a6336807603e8e22389823d3f1d5de18496013e3d5ea184960d3bcccda0408e733ef91c9346db563d89b51333c9422834ca32679ba5321c88624a49f73dc9b6d006c3ea00649933b08b068e0488b0ae906d20fc9ce372894e203cb523d546b70b690891abc2ea8b1467b26488861f791cd04ccb8204c46773e3960d187c6121caa2263b044330ff8bca2a58a9a55443ff2cd8b321d5a3620dbc7563d4429b2e08e7107fcaee27d8bd104cc9ea2f340a703a886d006c08a1ad80a619e86ae0a686760068eb62dc88aa2e1a35e2f28a9604c87621c781fe0de8b5a3d4836e1e783fe3a596c65e7872a912816676743ff2b18a1a3b48a3e4538ce24828ef60ff96c63d896c90ffcba20b7872a459a1c220787ca0249d610dbd91a3d8991d07fc08a1ad80a619e86ae0a686760068eb604c87621dc8b868d788aa057a3a607f96aa646872a3a59fed07fcac61e781fe3a596c61ca9fdd07fc79e2f3896204ba13e8f1a1c2387872a5af9c325ac41332e18bce258a35e22a8ac60df838a0c3815e8e981325b1836e5aa41330578b862f389628d78ed22e882de07f9d2e27483fe04c99190ffcb722b18a1a1e783fe3a599461f7a32d0ffc79e04ba19a8f18f32651436f1e78e968668f3204b41ff1ca82de2e88b722b18a1a3b4a38240a902e338911e40590be443868e1a480c632883fe18781fe1e78a3e3a58eee571949203f883d07fc78a2dc8a1a6468e963c09ff645a87a2221888a480401b0a68eb62b18a1a3b486b62e18bce8d7836e2e882de0068e9664c991a26e99468e087de07f401b2e18432) (ReplayFast.packedGroup 6 0xb68ed22b8990e0c087de1d8910e2909c0941ccb9a258992627b89e2658990e3698cd21f7892e44e916e447910e3bd88322878f7a200506f1d5877d0c0cb8e0b2a2e9074c7220b693124c281b207681e207483b20eb993a0158daa3d19242491901642f913e1a3860e0a982aa0c080ea0a18962412892e22187de64989e26434fff4c4930a2e38fc60e090e6042830e5ae82760a18ba206c81de0e8993a609902e40c913e4128b0e221910e64987de3ff990d412c96224a892636987de65889fa64350470c783813ccd0563cc502736a89d664e501f0a0849e397501331784a13f1cce68a84f338a5887d2ddcf6265a487f41583c20ef82ea21f4a431d0872665b9d1e63d47a375e8f590e2cb8e87890560c78a9a0ba83be0de8a6204e809e0154377044810a01541c3026981d022c3762cd8389006c01a1e881c2290994e63582da659996a3a5808a5ae8f6265b8ed27088eb62dd877a1dd876a0f894863f198f68e0872a40ba13a861916e4058f321bf8ef60c1a1c65e48cc6088823e78884266074fc752196ba3a5a2063de9962372993a07e982606e8f3f1cf9ead2ddc01a07087a2653996665a8e963ad98d602296ba29082da2dd8f3e7f68ba23d8996e3b48a1a7088f7a65886061df87523cc8f2663da00a8e0831a1bf902a40b979245a916e405910e35f8ef60c1881e6498cc664388863e399393cfc7621c59fee1ca98f5022c1c200687a2022996665a8f6265b91020ba8ab20f387560c783be4c4930a3de83fe3cf8f5a658837a37287c704e81f51e8c1c21f1997e1e88f6a66047a307087c61e8948e0f88fc607087c61e8948e4c6932265598de2908ad60228f3e5b0a4224649a928e098fe1d487161e64fff278a23d3f1c1c21f187a2523997e1f88fb73e099711f8c962180931a4c887e26458976263994264b89f73728892397894e33a8cf62aaa3fd1f8c962180931a4c8811a0a28cfe3e38e6239799423478c72370896a75e923a64b8f5223e876a0a147a32eb87c607087a226b89a6267898665c991664ba42e65047a307087c665f8f8229081c21f1995663782da2b5a42246690160bf82ae465912a46486266a482062d98ffe74680fa03b80ea4c693223ad99721818cfe3e399421e88d9e370982e90181be5b0892a4409d76221868a48e87b664b47a365c93164c78e5e39489de350992e22188be2318a3a1e88162088a1561c2a14a323a3951f1ca420708f7e65698e22d982da1f194921f897c664647e33df81c22908f72661995a3e1997663882da1f194921818ed22d98a1a4c9932e2b58b962018cfe3468ffe90880ea03b80fa46491964669a92189916644a916e40587da0bf82ae3e399461f88fb627799322218fc63948d4222f88c628e87a205889f63bd4fc7367892a06f98313edc87a2a69832440a4065b14f8f2718dca3974d1b25889863978dca65147c70708f7e4ca93323dc998602283e21f18f3e5b147c70708a423df8f8665d98e23b482da18183e234687c68e0832a6404d1b6568b662868ad62e5902e6a4901644391920c1a2de03a881a258991a0a18cfe0668d191f1c3e202281c22908f7e3dc99866568b663e199766388ad63ada2ca64c8f8e1e6871664090ea1ca9fee3bb8a3a7f99fde33d8cfe1f14f8f2eb87621d4837e64098322cb90fe263896a64691326514f3f0c790e63f14d1b0a289fa8be4ca31c5877d2f6cf164074a474609051290c1c200695c256e8f7e57149f79098cd9279c3d61d3877d234ccfe397472f0cd83bd1a2ca9a2ab887519dc7ea3ed81010acc7fe077895108fc2da40590be0c1869203aa2ed070c01a0ac9c220708e9e08f86760ae808a3ad868a2d99ed641183e23df82da529468b2d98a4633891964588d6a7b582f6908877a08b9f0119dc8d208f82b219d83ce3df95ea58389925594677234872e08f81c20ac8e9e3ad8f863dc8f7e599967657a960e3e386061df89e6346a16e19d956618f90ba0c68e864338689279c72656648d31cb81c200682b2708823e022832a1c5879a23489e61df867e0dd85f62cc8b9289286ea05084d606b8c160098641279c3ce90891926a48f7e57a942255982de9019599234c72e1c5879a0ac823e234899e3df9421234c72e1c5879a0ac823e2348f7e50889ae26189a6599963a5878f722ea889244c9675234cf7e58a479b1808a491cbc1c20ac823e022872e1e68752204cf723df96751e6cf723df95ea58396762648756559472f1da8e9e0ae8eb67b5428b0468bd9070c01a0ac823e0708289152c6521a341c315287521d581c220489923df9a61152cf723df9b6d0a2c2b208f8f7e67b828a0ac823e02289f61e6871e1c597f669889925cd831e4159d760ff8be23c4837a152872d1e6c08a08f82b20a289f667b8eb6279879a5cd873e625479b0c783fe0df428b0ac823e02287763df83ce0f889f63df99ee5cd8992698832a541964a4ef93c22eb8f16905a2063d486ea34d8a962a78aaa3b89d7a1908036009879a)) (q (ReplayFast.packedGroup 6 0x1c89a9242d909a90186925ae859604540fb06f8aea1c88fce074992622180fa49290c21a48596063914640ea4065ae81171d5874e65b81de3d140fb06f90023eba40624a96ba36a875665b40ef030872202e948656e98d60b699663b480ee1a490c2400a40604596b903bc0c21d9876a1d89f9200680c66438aea02e95ba63582da6598ed22b880ee481900e0c180ea03e8cc627240fb52180fa7ea81165ae81b679081fa1fb894221e41171d58b7665b40fb7e88d9e37e85ae07699627d9a42a39481fa1d3a23503bc0c21d987621da9f92031990e1c880ba52195ba63582da6598ed26a490b6426a4061a396ba1d5874e65b91fa63d81de33f869e3d19f6636781da88d8e51031c0c21d9876a1c880ba52195ba63582da6598ed22b880fe8c0900e4069a9242d909a3faa4061a496ba1d5874e65b81de2e78f4616585c66fc9ce208e916612788167e840c302e948656e98d60b699663b48ae203080ee7029c0e031990e03fa30273b900e124846e12791667e59f5a7f987de1658592205993a7fa9e4a2509fe1031c0ee03080ba52195ba63582da6598ed22b893124c2801a031905603e8b8e878831e0e2a4120ba82aa01582fe04e814e40383827dc90b61dc869215f9f9503ec87e79283c21ef81161a29cee12582167e540c72019c0e70294860b6930e28d96ba06da406792902e07e901642f910e24682fe0c186921a380c60a380fa10f87ea8a340ef03080ba52195ba63582da6598ed22b8930e4c1801a28d87760f396ba06da40640a902e40590be0bf83061a382aa0a380fe03e80ee183990e0b08aea3f38ffa649870a05883162238fa612984b61b798f50a9d0c6451423f2288055063c92e24a87de221818d074c97225f818f649990e04dcaea3f340c3635873e5ae83ce635873e29096b902ed8d64c4930a063813602e873e5ae83d63cc40bb04d80ba063860256e98d60b699663b48ae24c393124c2801a28d83e23cc9f967029c0e5ae81d21a49f5a430845a11c846e400910a7cc9fe673b839e03080663108422325881e0728fca41441d316585927fa9e4a0e7824e095894240c9d9e73b993a44f805e41c88864124137063860256e98d60b699663b48ae200687221d8876a04d96ba074996e1d498f68e0831a40a902e43390be1a481de0a9823e65a42a77e4857e1ac423f1bf97920658ffd077d8f63c09969074d6ba1c898d63d0875e0748efe65a41d32b882d290d41371da872202e818e18095ba63599663b48ae24c4930a1d5874e65b98f63c28136074a2e609d41db10d8d9e1659091074d96e3b48ae2121849e08f924247e90263d1413709381d102ec18e18095ba635996600683e20a9872202e96ba1d5874e65b98f63c2813607683ad04dd96e3b48ae20a08486127823e49091fa3d18d9e40740bb0a987620f880ba063860265995ba4c4930a00681360a0810a3f141371c898d60b68ed22b8930e4c181b20e7902a40b903240e901642f924e0bf83061a4868e01880ea10e859615f828e0a1815e0eb81de19d86961d4996e3d18b1e2c58f0604d909e18c467764e815e4c3930628d98f60c682c20668ffa649870a2218fa50ebc7624c4930a3f142a70f8818e63593124c28f325ae873e02e95ba63582da6598ed22b882a60bf900e6a490b60e785921a442a756e98d66598ae23b4860202e83e20a9801a0b4c2aa2e38fed0a9c2da63da38240b901642f83061a480ea165857e0a082867fa9f7204e8ddd064caea21e40bb18095ba65998d602e83e20a1880a7e740bb06398d64c4930a02e87221cf87265ae98f60f582d272da1e621f40bb063860208195ba63582da6598ed22b8930e00681921d8876a6fe9bf27e7880a0a09ce204e881a6438aea0a987da02e887a21b84721228cfe1ec9f527c99962649843e019896e19d42a706c82da4c4930a443911240b8d6a431839e0bf868e5ae82aa18381da0ec83ae0a98055206df926fc9bfa20b881a4429216272cef63cb9969202dbf26fe82da3b48ae203a849e046a3027e8990e403881645941930f89f95063c3e2044805a008860256e98d60b699663b48ae20068a364228192026818e02799265e489ca0a081b230185da658828a6439096259993a078880a5ae9c1673c9c121cf881a531480b0b68ed22b88826202a3026e79b9a5e350977ce85161399ffa9169f79301dce27e79f267e6882631687aa8f58421272c18e5e48192649809e0268112008801e09389ca30189fa6588d4e1769d0d301d7926438a0242584a21148cb64288c0613590ae42a9ce220a9f9942bdcba20a9e4d42ac5861689f85428de567e885a2801509711c8e4238e90924259e3e1459e59425c5a21649f5d424de427d485c67ea49cb5e4992665989ca275990e6588cd235385da7e99fa23178d8e3018d01422c02200782760a1908a08089d66588f7a65a508b09d81b20a1805a0b68ed22b88a36078993a41c8886412913a40582fe0aa908a2ba89fa1ef8a620ff91f9422cb9a) (ReplayFast.packedGroup 6 0x228852a2c346d31b48b5d48bcc9615b473b1cea3a1489e1227a58586839521f487896a2639379487d38a25d9375486c9d6484521778b8eee78952131e5879290752074818f8230b8b1e4fd49cb2e38a610e5c9ca0e5520b0ca8b5d481cc2e4f38b1f3e18f7a4f746ab2df8a611a9c6aa2c786a5480c14e5f7513b480913a717850e709513b13a9139480dc7270b84f671651ff007803206b512f44b91fe143852a71e51ff70b851e71250230278c724084af72ea8ba62bd51fb007802208051eb4bc92f630b51cf16e9ca946ec1be5c851b76dc9b8a45ccf6a6e35163050a4593e9c0be3e943f70fd9d11454c40a1368c1a015513b1399c3944bdc9a71c851670e510b4429be5444c142133510b6ff84e66fb50ef43b9bbe6f1850e6ed50ef43b9c2e1469c3943bc5121499c7143ac31a8a250e33ef904d04ac4ee04a50df69d9a85436d4063dc93dd435d6ea54a50cb3dc98b9431cd0a35845cb4319bce1729c69431c5b616c9bd942cc0b6427444f02d844d406cbaa2ec813a40650af34584c1406c2424064e0338090ab3238cd9428c0be171909f3278449426cbaa2ec969261481ba519509704e81f1424cf726dd508b34d8cb637850732ea8bae34d8ca6378506b0538ddd412cabe90850471129027336901f4609065406c0ca07c50032ea8bb205380da0804fff019a1cd3ede252358412b04a8fb53f3c0728734fcb214a2713edcd1616285ea8a484c13ebc0be3268fa716485ea8ab84493ccc1960224f071f789762494e87369898224a4dc73478d85363cdc61fe894d35acb8a22489be35d87c2240412f2b0812d346ddea80f852e84b4c9713484de0508579216c092319885a1f34c0734a8c761518d8d292c60a2924b97814852677e4b772dda0ee81c84e684a4b772dd84ea143a02d2dde04a13da0c52c5cb1681c9e12144a1292c5cb1677c850e76f4b17149851a8124b133728a0639848a32c488a277584fe76d48a314288a12c4de1681d84fa83c4b0f2c38502149a0312c3ddde13d9dc12bdc8f22834a4300e803e75e49f729d91a5272cabe8f9492376484f676348a314ba021223d79a18497bd21fe03682084f2814486f34d84d11fac61269e47e36599a6e18499f91a7c69e1f8a116139a05d1f8c4f213fa0391a7e0da82d8516807469b1a69db21399de51a6c4fa13ba03912dddd282d8512807443f32da3990a2c86a127886d02ec3ce411405b0a281d202e805a5b08f7e5b1405b07480ba10f805a4c88f7e4cc443f07480ba4c68f7e4ca405b0f381d202e87e221f805a12d869a181843d1a6d48e60b869a5e685d67e587261d098fe74799811a6c71e1df405b07480ba12d820618083d61a78022016982e22398fe1fa872613884267e5997e7cc869a8908f8242185f1223c3d674783ad1fad79a60b98fe13387261fa487f1f881d202e87560eb481f24a881b2be8bb91f8c1d202e8f7e1f8875641a47e307480ba3df8f8665d81d202e8f7e1f89069202c3ce1df47eb12a9f711f8c01a1f8880a31b8c721fa480b20288173d58f5a3b992391f8c6061f8880a3948f5633a9239202cdba3709d7a48e836d1f8c6060068cf63948dca1f88c7e32087eb2e391022a6919d1f8c1d202e8f7e00687e20dba33a2d683ce1e691020e283be1df82ea07d871e0d9814e48c47e32ac910112dc4b663747bf33fa4291e6c31e8ac90e63cc87623f1469f4c8931a3cc46772c3910d129d1ca33643172818e622508e510c4c0a229a42d302880aa298428b07480ba0b48f7e0a243072e3919d0a2c2d219d8ed207480ba2b48b9600695c63dc99863e1997618183060c4991a2ba8cfe3e399460c587b22778fce0a2886a21c82aa52487da03a8d1a8da431764c84a625a8bb90c4c31264c84a647f43134ca93320b78b960c4a2de2c08af62be831665187de443902e44ea3828a28922640868b1c88d9e881431726f89f50c4d32a4cc896225d89f665143074c982de3b48a36464919a6a4901607683060c4873e60c4313018a28a0e78b120c5831202c910e0b0878a47a46770b481d202e84b73df98e1129cb6e2da993110ecb8e19f43af6608f6a65f42d307480ba57083ae0b4843a8a29a92464997e2db8f6a3e0a2de66087e265c443b10e98dd10fcfb665f443b1cf982d0ebc2d207480ba5708ad6637801a2c7831a63f87162e3879a3fb87221d482aa60ba43666042d307480ba570838e1ad98de006948e10e83ae0b48aea2b5902e6a4901646482fe8b782aa2da8fce64b43af0e383ad10ec96226789ae269898664b9972645994233f8aea46d41d30fa81d10ebd48e5b095c26459d1a2b783064039a920b4e40660b41df40c913e40b8ba206e87de4438b0e24941db2b882fd074d1ae006418f0ca8381058cc6e3ac411718f8e8a3a18f5103ecee203bc64290540c73ac8c7a29840c32cc8b361ba40bb60995ba63582da6598ed22b8801a02e948603080c66438aea03b85de6588cfe045900e0bf83060aa80ea03ea42a64e4117))) (q (ReplayFast.packedGroup 3 0xa4ca220a4478b1e28ff14ddcb928c7532f2b2a35944ccbae44c441f0fc841d4c6cabe2d9a385439cb864c646ab2b986a910cc3de10c495b0f290e508fc95a25587fe08f53273b98ee248e911a3d54bdf2898bdd4c8ca262e3931f2d78153054a3094c6c3e688b51272218b7a449531703f9809492c78e3088bfe2e392494c3cb928b553034c393023a593314c3ce9e3a693c14c2cc1a2ff923636293071e387962e4819a27b890548dcb9248d52831c5832a1d4a3ed49fcae62df919d49dc79e3559e29492ceb246752473c88b5d48dc78e1e5819a2445233374895d104c412) (ReplayFast.packedGroup 0 0x54cb2e054537b139a2f53fcc2de9014a232b8a301))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(4,14315832778760),(5,61165199),(6,212),(22,52),(27,6838640511356036),(34,25274951820),(41,7614145052117001),(46,29577264780),(48,15212555105962),(49,8636830859766420),(53,16524543875243),(59,8988670546769554),(62,8989014144153234),(69,34275423411),(74,3948284123815949),(75,2093475991198667276),(76,30252810385),(77,28642218644),(79,1182643179880025184868996),(84,4313266632893740175),(88,64349421),(92,10703760611107372),(99,15143566917772),(100,8177439543233672),(112,62212749),(116,225),(118,19257700396052),(119,1356409126571194286091281),(121,14246448278667),(126,27690344591),(127,30251761809),(140,354709547538778239005266025480),(143,2198916836179791387780),(162,14871377054916),(164,14534585141962771),(166,32405559968),(167,12815647582245420),(168,5840788570236004868),(169,171831),(172,14321487258247),(175,15143559833747),(180,15147331832453),(189,37587527688),(192,14662523495045),(193,32805857988),(194,31854777994),(196,8600133714397829),(197,583818867409113894340337807),(203,23932512403),(204,25279152191),(206,203625),(214,17484843642464),(219,34291182751),(221,6836920374334601),(226,3843905729190772372),(228,19657937923086),(229,1750392832935080982),(230,19662099985422),(231,19662099983374),(232,10066995192540174),(235,34122809908),(237,11016497343630),(238,8597867883039),(239,13078217176206),(240,13078217174158),(241,13078081645710),(253,20217631100425),(255,34283536543),(260,8316453928327717),(261,3627909143811658884),(262,20079522633765),(263,39209687077),(264,20079522630148),(267,199463),(268,66962079),(270,28637479060),(271,62738063),(273,208757),(274,20217228447238),(275,20217230544393),(276,60378758),(297,14222197024933960),(301,1644936749329871821354),(302,1587452283642720788),(303,2309849960703314965645),(304,10492233332577802),(305,10492234943714826),(306,156453),(307,25009673866),(308,31455795371),(309,31452124810),(310,16105367230090),(311,31455794826),(335,25011506827),(338,2861373216079452843029),(342,31452124815),(343,32936921749),(345,20149851937836),(370,8389227854724655),(389,208749),(390,1145719587597311040556),(391,4406369501080095),(393,211791),(394,23130361487),(395,10774259140945426),(396,10774259677816338),(397,20080191621636),(398,48850581),(399,63534259),(400,63530642),(401,25011509413),(402,32529540754),(413,7588219999860067350),(414,11760322838567497),(415,29577003156),(416,6836920374336134),(418,34274598463),(422,3212766672973224491),(423,4257672983957496877),(425,11052161512006698),(426,30254925972),(427,6836922120737924),(429,21237871127),(430,16524529194661),(432,4511953607518925965),(434,16105769883291),(436,2309849960702910756523),(439,13081982624938),(440,7826077119501962),(449,32677140652),(450,7009925527627107332),(451,4261370867760654),(459,13081841319566),(462,5156591825732776977),(466,10071464107322385),(482,14256690570497542),(486,7507624618704529),(488,4602061611485199522),(489,11406618723912196),(490,11406619797654020),(491,11406619798702596),(495,16590439289480),(497,14175577119366),(498,14595962014340),(499,15695473642116),(500,31590016679),(501,151333),(504,15418158792755),(506,4330008196868237875),(509,16524545479372),(512,1145809833996674426884),(514,25550741663),(515,34288015038),(516,34123072024),(517,8988400770710690),(518,24202298040395),(519,3252647643033599254030),(527,8988606529899710),(528,207685),(533,16383207117454),(534,31326309001),(539,32126884011),(540,15970888681608),(543,2254760379194643864100),(546,4406029392818710),(547,6556129079092780),(552,4258024414549932077),(553,16108059989642),(560,5984022775561750540),(562,1755833665338289711647),(564,16593392341680),(565,16867739158707),(566,3392347022153029764),(573,30646815381),(578,15696548432516),(581,32123213479),(584,3068228997557279244),(585,11757088458443790),(586,11759150178276366),(587,11759150178274318),(588,11759150042745870),(595,16383207118022),(596,14321487285390),(597,16383207117966),(598,41755271),(599,16383071587470),(612,8322989976095),(618,8458432946446417),(626,29046966420),(630,30252831392),(633,12944406560401),(637,181009),(648,19257708261896),(655,11970670340647492),(656,17556679805063),(657,185125),(658,32396376209),(659,16797808044692),(663,32805067465),(664,15147331848340),(665,16797136956052),(666,16797136160916),(667,1755653235342194531885),(669,221969),(673,7642263195390348310),(681,33200881823),(700,4259573757019726396),(701,8460565802721421),(703,6128138514198729236),(705,159519),(707,4257390680305859117),(708,617692466971325515046150288),(709,4185967232828887085),(710,3085762254072306215953),(711,30115951217),(712,7786519121491432474),(733,4185967233640484909),(741,2253679091003568709677),(750,24202299093072),(751,8988400374095521),(752,30256771280),(753,15491466895520),(754,30256771232),(755,30256767136),(756,30255718560),(757,24754744513096),(758,66972859),(759,8670639898856598),(760,48850578),(761,20080728492548),(762,586654635569794725979140),(763,7011619336587609122),(769,16524537583269),(801,11759150178277902),(805,4259644135578883748),(808,25550479520),(812,31317904004),(819,4331880128472752271),(824,213845),(825,13353362459780),(827,8530729728574626),(830,30646815373),(835,17471555813912),(838,2180108711355797757997),(843,8425243860378778),(857,31858448555),(858,16592185695949),(867,16592452820682),(868,32274487468),(870,201485),(879,16592989691590),(881,16524814698700),(886,34154340046),(887,32126883466),(895,10315903189158404),(896,12674015933009969),(917,6602249580860460078),(921,4511425704497862283),(924,185097),(929,6020791612624887310),(931,34289608370),(938,16868142848172),(941,125652),(942,199475),(944,10915478337514015),(947,34123870839),(954,146062607159184021505996707411094),(956,529875341137305143610372),(961,11758256689549838),(967,2345010717877578510868),(972,12942523312273),(974,31858448013),(975,2253930516869057101326),(977,13449173917031486),(979,34291182830),(980,34291182782),(981,34291178686),(982,34290130110),(983,17556546616507),(994,8947704862375479),(995,8988607469425328),(996,24754744513126),(997,17487022116011),(998,8142874722520726),(999,276136600307031751799606276),(1000,10384339718376452),(1001,2021204812185214991),(1002,32123213453),(1003,2021310365301481487),(1004,22280833894933),(1005,5282166917628467244),(1006,203529),(1007,207625),(1009,1968079662976927599748),(1010,14389802781321),(1011,20079520533005),(1012,28641167508),(1013,150285),(1015,199439),(1018,217873),(1019,29576997009),(1020,19661164658193),(1021,7498148007314492438),(1023,20079520533001),(1024,29975465615),(1025,8597929985130549),(1028,8354456611145864),(1029,215833),(1030,29968112265),(1031,185127),(1032,31865277069),(1033,10387100467251272),(1037,2254901886704692232),(1038,221983),(1040,201509),(1041,1034912775658806988294),(1042,47270111824),(1045,25543392915),(1047,203559),(1050,32126883471),(1051,17548745719967),(1052,32139230891),(1054,217903),(1058,17486879217319),(1060,8459659542327920),(1061,7258857692535430),(1062,7858916141063183),(1063,20218436406790),(1064,39489129999),(1065,213813),(1066,12674085459118152),(1067,10492576929961482),(1068,20218436406793),(1069,211767),(1071,215863),(1073,6561189349643294764),(1074,17078207022),(1075,213819),(1077,17484849674256),(1078,17484863043705),(1079,17484860684346),(1080,150281),(1081,59085457),(1082,19662107328025),(1083,7859057902819373),(1085,201541),(1086,187205),(1087,1750639123141246489),(1088,66928278),(1089,208709),(1090,7858232463802413),(1091,7588219999861902358),(1092,25009673869),(1094,4602202831495201954),(1095,215881),(1096,217929),(1097,2255783217497148484),(1098,213837),(1099,8318861535430701),(1100,17555867407561),(1102,7859057904404525),(1103,217935),(1104,11013919361036),(1108,3356741605425482884),(1109,220001),(1111,5588725115503012377),(1112,62215821),(1113,7444104811786046486),(1114,7516303143849202714),(1115,215929),(1116,8953339993710689),(1117,7083676930625537058),(1118,276136600307386213720409092),(1119,199535),(1120,208745),(1121,208751),(1122,201581),(1123,24202299085329),(1127,16797136956100),(1128,3085761198471216114702),(1130,15147331818117),(1131,59091616),(1132,2190054281671871649946),(1133,17487018127472),(1134,3716533751274545679),(1137,16524545479340),(1139,4295286025266943503),(1141,11759150178277961),(1143,20287290891280),(1144,51730597),(1145,17556546614943),(1146,8530729332963374),(1147,59091664),(1148,16039071025796),(1149,2198555448270330287631),(1150,27690344069),(1151,14041896524423),(1152,32123213455),(1153,4367733418503521393),(1154,8811378329097403),(1155,62738054),(1156,17555867672259),(1157,4403689498477889548),(1158,17555867403921),(1159,7262026318266961),(1160,11757088457373198),(1161,1811173830294194124847),(1162,2021134443440513028),(1163,4259644135578884772),(1164,2347068201979773291662),(1165,31729223313),(1166,8989294401258658),(1167,59089056),(1169,1201717365877137086182554),(1170,56732355),(1181,1116288797296149154519564),(1183,32808217284),(1184,66942642),(1199,4241209726855632538),(1216,28505338485),(1217,32400311953),(1218,27565840529),(1219,14112767685777),(1221,2510795640828674187790),(1222,6677218756628),(1223,2310156276534588028047),(1224,4512023976665494671),(1225,4602378751870336162),(1227,23381421615641),(1245,27971127435),(1246,8316454708729381),(1298,6489413230045743153),(1300,28499329580),(1301,34150111276),(1302,15696548432533),(1328,3416945931858452),(1373,8811378329093786),(1497,15410241008191),(1521,3419216088935441),(1522,31452124813),(1524,10105484690099214),(1527,32123213450),(1542,13763259208326),(1544,181017),(1643,5552840766824147476),(1689,28493292685),(1693,17484860682810),(1700,211743),(1702,16524544690380),(1705,20217227660815),(1770,10106032023692310),(1804,16591650660000),(1811,21237886487),(1826,3100489518952980),(1837,25140739734),(1840,4511425704489727115),(1842,32242981481),(1843,16863704746628),(1849,8317624584854180),(1853,7587163504610150408),(1857,8812821709165722),(1866,34274623647),(1870,4348694951190141064),(1879,5588725115503012374),(1881,9857681303284753),(1883,32405567689),(1884,32805857940),(1885,66974879),(1886,8989020060222626),(1887,3176173414194881038),(1912,4401504215877573157),(1955,55650955),(2028,32928516740),(2082,32928516757),(2163,20079520532996),(2164,63530645),(2166,31586339477),(2167,19253272785428),(2168,25543392918),(2170,7189451020506249),(2171,6597218146119605291),(2173,147225),(2174,19734307548168),(2175,1755833597797380152840),(2176,8495681052187332),(2177,34288008379),(2178,21516594318),(2179,27836912270),(2180,13490510127140),(2181,8847113526539938),(2182,33733826186),(2183,16524812852395),(2188,577218187818277337052182),(2189,31858448015),(2190,32805065364),(2192,203557),(2193,16452047937679),(2194,15212555105970),(2195,27295045803),(2196,187173),(2198,203589),(2199,4511425704499190426),(2200,5912387943879447048),(2201,1894291770786889143430),(2202,199467),(2203,16731107346604),(2204,27432946341),(2205,5985748735685073482),(2206,30646815364),(2207,28942717430792),(2208,17205419931314),(2209,30646815371),(2210,19662099985433),(2214,161567),(2217,8354875116201114),(2218,32405557920),(2221,32930355365),(2222,20287290891308),(2223,2217886738614036568218),(2224,6626779440683053),(2227,16243074877580),(2230,63292049),(2231,24202299088921),(2232,19662106279450),(2235,15966583984167),(2239,11757088458445326),(2241,7754883076790411),(2243,7191378924739209),(2244,4602484099642393762),(2246,5064866169173584910),(2250,187241),(2252,171807),(2253,1206513730503195102030862),(2254,34290105531),(2255,34290103967),(2256,3085761198471618767889),(2257,3085761198471216116241),(2258,13763260256900),(2259,8177644761352201),(2260,13770374058630),(2261,416307545857999121161224),(2263,30256763552),(2265,7189451021032068),(2267,15695473642125),(2269,19670831480345),(2270,17005708940430),(2271,4331351331427421840),(2272,38401764895),(2274,12391577135651345),(2275,14595961211524),(2276,19735533105232),(2279,1912738514860599219332),(2281,14595962014349),(2283,17557085610703),(2284,16383207118025),(2285,2106899183457266644116),(2286,65923812),(2287,64343780),(2290,6019629290724015633),(2291,16313948932740),(2293,166693),(2294,30109917740),(2295,8811376985609370),(2296,10068163423644689),(2298,19661697330190),(2300,8072092586447558),(2301,31854774925),(2302,10066791182906382),(2303,4602343361617167522),(2304,63530635),(2306,16999253881998),(2308,55939717),(2309,17549017314994),(2310,24202297250321),(2311,8988604248200390),(2324,8316453904472613),(2327,4403688128114876458)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s28387,get4 s28387 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s28387 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3dc8ad226188d26c58b6a2218bba46491964669a92189912a405860658c8b1a6b88d9e33f801a394a1de2e38d420aa961d234c9860b58f7e3dc8ad25a48b022ee91926a486261818b1a8d08d9e234468b07783e23df8ad21c58bda1d494aa5aea4163b18d9e372860e240868a676942e621468b26181ba1a2973a46483922c08bb9240d6ba529947a53d873e072868e2c1839d1a2c1ba6a486260e7868a2c641df0f88f723df8bb60778b6a0068b8e240953259d9a7626795e9240cb6a2b4890252e960e4dc936e26782d62ee919246686066a486264059422694889e68b80fe28899a5508d36e4dc963206e8b1a68b839e3678aea33f87223d68e525b49325240cb6a0c689022da926649a942258e898e25a94d622794f558ed0fe51e49032678bba4649a928e096ba0e481b6610489f372889e44c876e20341df0f88f723df8ad22ed81de54c967669d9b160b5831a240963a5a49b4622489be5859ae203fa27e40b90ea1cc98c1585cb9258556930b58f723df8ad206e839240c9a925ce913e4648d9e8b78afa1818f06234dae227788d158ecb9225889862699b466b88892585c7b204d835224149033dc8f7e59d83e254c9b6e2d9890257ad0fe63049033dc8f7e25889862699b466b888921fba20e25381b236798c2240873240c907a1818cfe3988d7e51485cf17584aa17349030c6839a0e487320b59599077c01a3df81de69084bb671899264c41df0f88f7e0e3872a077973267641df3df83e20e3872a12e96ba2b4972e06e89022a58aaa3b18ee258595ea66c99a6077a3e957ac1ba57a960e68b80fe1f7a31a2885617277969157ac99257194c20aa8cf1240cf7e0f896ba0e3872a12e972e06e8ad2240961666c95ea66980fe0c696c1585c1ba2408f7e2b4963a5839a2e03f9615240cb8e1ec81362778a5e0d4890624088828cd563b06e8ad28e090326a4913e464881e367876a3d644bb5e384b91cad72a2aa973512ecad253d9a5258e89a60c69aae04d99da1ca82aa12e57375cda3ad5e3c9865cbd72e529573b40c9a9244f919220743971cc83955cdc9be2d48dca255972a4848f5a037876e07b8e5e01193d95ccd9462649a515cbd49226494b95cac89226fa41d5c2c1b68fe56ff275a41d5bdcb560de4e8f3a391195bcc15e5b556eb4c98f515b8c4fe7db56df14b9fa5461d18641956db2989cce299406f01b86e55b5c2760a181b2258892520dc7de25988355b4cc7231b919d5b3cc72362530f0ca87164c356cb2d583815b0c2d687e839129fca7e0e856bf03280555aec2d60b795e95adc06610856b362181ba51e47c31f08a695a9c0da07b4bbf2ef8dca2738b2e2cc894e2aa8f4d475c966475471b1c696a55abdcf646656ab2e496a706a8381240cb522cca3ba1f089015a8cd7e06a890d240cc6e240569329787b23ac8c6221a4ac71e78ac62dc8a3d592d64a2d7568f15095393ccc71a3cc567f27391ed592cf1650786ea591cd3e22956438858b5d58cc996221a3c958bca9e3d3541b2e183e65044a4f2b98a4d3a7ce9e5069975105c792105561f89d83852f0cc723178869076c2aa0764bbf37289ce70c8bbe2f0561b2e8888606e8972502839229e916a40a56171f7a355584dcc21b856073178d013e8c3f602d8fa1579cb3257955ff0b295a557ec2d612ea2e21949ba9369c8421ea496f25b81ca3694327377958a0c98b5d57dcc023098eb157cc2862508275579cb5a0e155db2fca3bd575cbfe3088eb13a7d41a3a79b5d574c4521fe8cb625755cf2fc9a99491cc22306879649155c32ff8c0e34052333038792306879648c545b2fc945956fc01e06b55bb04e95b703281ed56ccd2a13755af38c8f4d028c0a255055ab04e81ed569cb8e29aa23a553a3b5568cb8e29aa23a022954e8db55932b98a4e73386a9563c34a2d7558b05684dd561cd2a136547f100840a15a51f31d4947e2f2484f21391f11bbe1d21bb557339e8f2155bcbf63058eb1558d54a05840c3030867d557c53654e55571558d91554ce7e50d554f31b8c7229a554b2fe8c16361554331da27954fc7161d48a4954ec14206b5537075a39d53ac1b209d54c72e3941788e941552fda923fc489f372889d3e3cb8e2d74cf32e380c70319d711e2cc8233e44a71e284a5227d1323e38b522278cf28c454ab1d4a205528c3e21c78f31523c73243a4b132c48e510a5c31e87883be04e8295522c8768df887151fca968ce543731f8eb150cc3e2504542f3fc873e6ea541f2eb8f1673086e9506ce963a69951505e27229a46b312a86b1504c32a065871a0e04da73698c85503c01e00881ed502c88606e83928cc89250b2c2c60b280554f6ccea33d92394f4c37e69983814f2e04e4dea0c94efc3260608381268c4da2fda27921fc87e2688516139a109268e15213fa0cd266c9a2266896e53a53b72868b7245a53af3b886412f1c9d22f18a922a689522d583b52bfcb722bf42970ba8296015488b3a888894e2c14e13350372b29035) (ReplayFast.packedGroup 6 0x5d942335b38905029cad60b582fa0e3820607782320c6823a0299316883872a2a081b20e4902a6a48ce24648bba26b9b8a6d6932e65c40a708c820607787b602987da26193291f6da92464903244fa2de2be8b6e6e29b3e06e8e8662e40a707782321ed9a92464902e405902a338823a2b582d627787da2ee89866cf93a20299b1e4cb99411f6cad62db8a824fc80a51edc2d61ed423b08c82fa0e3820607787da1ca823a22090326a48fea464a2de2db9ada6e28dbe62e488323498ae206cf8262e47db0b587b66a491921f69aaa6cf8b6e46347db6a491922b58986509a2de2db9ad91edc31a2d9839108ec9ae2699acd08ccad60be881e0779a862db82321ed9a4e08e89868e447b74da9366227873b3e09a7908ed36a4d98ad60b58bae0818b922ed9a4e06e89860e4839e2ee830e1c89192469862629da3462c687da3678f563d68b4a2d48f0e3c48a962ac8ee63ba87b68fc8cee277887669e8a1203a97be178823908cc2d60be838e081881e2e481de68a8d82269918e53c919246691a66939a924058a763c782aa1ca9a7a1ce823208e871e17897bd1cec1b661643978de8f590bec1de45c83965498ad61ce83964a48f06277873a0e592920c68b920778ba26e59b6a2a08f02286904a40a90326a4916a41e919222090362619222883881a06c8d9e0be98bd412c8d262f4f072b58f0640a9a92338919240d89a66b89aba4cb991d40dd04a2ee8b6e6db4f070b588d261b989a3c180fe40d98351cec39607796720e592920778ad643f82d627793164fe873a87d80a543fc1de6e59ade2db89a643f98bd4ddce5e2388e510e5cf6a4a48f0a0c68b920778ba245c96764fc82d62b5a37640a902e40c9a92405907a46494966b689de0299b662a08a1a412916a2618882488a20e20698ba06c8d9e0bec3965a89451029c7b290481362ba93760aa82c610580a60be549740b90162b582d6759542726981ba173529320781de6a28f6a20781de6a1528f39f8ebd1cec73a6d0a37658d4f1f5828d820b58ad60be473b06e831a1ce83920b59671360da2a03f96092d9c1ba06d9881173c7de1734b0335f89110e6c9860e6481f2d98b0220781de59b4b032c081de45c4b030778b920ca881e0f89642360481f2d994963da8b6e3e0832a2e4881e59a964e0f88abe50995ee4a3929257296222c0963e2618f1e2ee55cb4638f1f4649a923fc959d207d4963da881e0779b6a0ae8f1d525cb665258f6a549c1de59c54f326181ba2b3918e1f79192173862646854972d983e22b582d63da8b6e3e081de52582aa53c95260bf901646696328b793162619b3953cc1de0ca8b922b5963a360549704d8f6a2db8d825f19add524c52276d533b31b8ebd1f0dfb21f0a2794cdc7961e389114cadb3226b94f1207c3e22078b672f68ee22d94d6b5478f8254a4b671c58752905832a2e48b668748385207c81e5728f6a571481f2078d6a6618f8265e4d6b3dd8f6a65d481f2b5832a2e4881e60d94966618b6e35a91926a48ff26394d6b4cd933a2ee918e261991e2c09949207cad60b58f6a52498324ca933206d874a40c9a9244f9192207994635a8b02656a41a646567759c8f6a59b56432b582d662e9b964fd93f206d874a40c9a9244f9192207922235a8b022a0918e6b6481f36a8986207563b3da93fa2db8f6a4ff9a1662f8ff26a491922ee918e2619ade2c0922158ccb6e3da918e6b555275498f823dd9531549d5223da952545cd6323e0917158cdb8a3dd9b95488db423da9b3d360d52e3da95292d9c7521c58b9206a8d812a0cb6e2d99b650e6c6266a481ba0e7839a2a09221587c09a5a34f5f2b4a1dd360cf160ca8bae1ba96123ea8a9e3d748c735588c5284cb9206a8d8224389121ed8a1155dca2a55d561786ea0fa13ca13557acb6628f4d8f22489be243486b33f886935aca262ea889226f8d8e35a54f72eaa25d50bc1ca53d531722489b658550eb23c88de2534f078dd88d26304dbf06d93152c1cb9206a8d8215e8c8224448d30c69709206c89226da3b1173d0326a4913e464881a24943971cc85cd077c3e23dc8f863df81de5489b9259982d60e59a7e1c58bda1d48ec69059a0a183942e62c43970778f863df96660f895222b48b066a491920e59b0a1a2cb6a8e243973df8f8607796660f895220c6868a6cd8b0640b90160b58ad223483967599ad12c1d0ea1cc98b10e5c8920c689b65859b5e0e598b1234cf7e3e181de0f89522599831a1a29b3622489622699ad258580191a2c2d63e18f7e2b4898606e839240b90326a4901644f91924128bba6d78afa2da8f066c29ad204d82aa87741df0f88f723df8ad2077832a1a295321c596762349b4636f9b162da899e2ee919a4058b0603a80fe6b887be508caea0064dbf2ea8f7e3dc9406500832a2e4889226f8d8e2c09ae226980fe2c19016466904a6db8a2635acd6a5904b072889a192c0c9be2248d8e2ea87ee36f890235d87b6880490330ba21674148d30b58f7e)) (q (ReplayFast.packedGroup 6 0x175a26a3ae870a2fb910611184c618b82e21108ede1f98fb20a88ea61a88ada03c8996332883a44590b61a444b3138949a52586462009c1e7069f820fe84ea1399fd27d083660dc809a7b4813e06b9fb2010813a80294c62fa9e5a8e39fba7fc828e39b86621e18c5228e807e0b982c20858ffa4029cfa3ae9106111848e18c82a23a9a00212c8cca2fb4803138851e14584f27c89bee7db9bea02683660dc81ae7af813e0109fb25319f8a3118bea7da88021988d5633e99223208a3a7dd4beb1b18e8a19248037af94c67e28bea8e39f75191c4e252694967d99fa66ff9bf613f85067c99f9202683660dc81ae7b0813e01086462008d525394beb28e807e2fa54e70268cfa7ec8bfa3209fae7e68a3a01f8bea7e394af1b186492fac28e39b86622fa48030d99ec202694e633e9fb22fe8c827eb864a7e69f8e28e807e39b866220046470d984e235594e67b0809a33e9fb219194ad539c3667b0809a1b18cfa7ec94af7e38c827eb94c67e6866228e9921526d49a148850a7d9549b7e084ee7e954977659da213c9d91520cc5a1ea914f8f5841d203cb8e0de479b20387990c4c0aa0c448c31f788865bc88c1203d14e18991d50e5c80e0e54d3336a8f45234c8d2267a391229cd32229546b1e7944f3559ff1412e29a1ac488b682943a5b995e20b5904a67995e222298d9412d4464129a05511c3ea46b543b50e99f66828f7e681543b68184326838f62682537b2a68bc94d0cb924d047371cd8daa3c28f45376c942376471b2e48719456cb925b289112b0cc3e2b051230cd8f161d686e9003cc9e34585ae0034ea383ba0a216a9e9d3a7c44a4078cd534edf667e484f67c9493354b8f6a544467740c913e40b8ba21f781ca19d8931334e24e34a8e66136471b0ca8719315dd960829ce1052c14a0c781f12b1cac67c94adf142a0192b1df6613e9d952a0cc565ad4a733a79b8a65c8ea26d649cf34b893622949bb5de83ea55a89ce2768b825da8ade29c977e04c8bce511896226e80fe5e0977233487de89891166a486268d18d3a59e4a730a689cf5e091ae5dd976e29ca2aa5da879e55a8aca2a0978a5e18e962b1914e4568626448943a2cc89ce2f48a963d38d9e37291d65dc49cf273937950ed1ae5dd976e29ca2aa5da879e55a8aca2f39c324dec9fe5dc944603f883529cd78629c97812bcd37a2bca19e37aa1a14dee1a686c8e1286d4f3f3cfa4524dea0b93cfe03e81d84f28084d1b3d898a529bcf7a629483f1658db50a5c0960a542e752095020b98a6e54287525418e9a3ad8bda2aa949a3de8f7e53f94fa20f843251a94e607e943a0728f3d0b9d4ae0b9943a52694820ee95050b9c2e65428a6f5408f6254142e752b9482526831e0f3861244087560b98d1a2f883fe4f4871e513938a29b94691accf021bf86b12f2cb860f48bc9524c2da0bf51ab07084a125dcace1f789765ab8bb92dfcb7e46a959145ec78645e4da7179908641790a1299d54e29a8a6623e8aea8db49b322c88261e9466f37c891e26c46674138a3a369464f19b8666524866a1939f0919bd49619ba07e198a05519bc65219ba061525dee27b986567bb54931999f061979f15199c672199865a85954535d097463d89749509d65e5968f62595481320496752c3cb0e3dc8f7e54c4b0f5468f6254548a32288b0e14c850676a50c737d90c54fecdf243153a34e8807a0209f0d4e8dee601fa069438cc5619c807a108507701a90e204044c34199076003c44a00384c10e7c1ca0b7839d4d9cade759534f2da899e8b753431c781aa02e49d303287c50f6c9d20f6532f012802e06b532b011802a06b4c7b31ea36d4c7c03601081f53f1cf7e3f153175d78f6a5d653133df934d4c3d35e4d093ce4f7931218792a54a4cf7e4bd50e3438841d488cf7a69a51a75cf8f7a5d1518f5d697423e0974d43fd04a67f507b05384dd412cf7e3de99f540dda0667e8f826844fc73e197513d6d6963df969d27dc9f608d4f1f1d683368cea2062ac92020f14f07012804600c83e20e44eeb3df8f623de9b793b9cf723df99850a5c3520a54e8730d8c9a20b8e123364dbf30f83f61e990f641642bb316904243d82ba1084cef7cb84e67db4bc733b8bc5360d31e9024d3b10c8a825e2495734e84d91ffcbb20c7957505ac94e25587fe07b4127049816934fc0be1648449346c31e0ef4cef33b8d1a14385127854d1b33b9df61498d1933bc52a14b851677a4bc72f18cee76b85323464cef14794912f1e04e770851a81d4b677d29eba28e9f352c6cd3a1344aaf2898a2e3af47db267a3923fc43db07887da0f68b2e2cd89522ab83b52bfcb860fa8bc92becf163d342bb0ae87a92b0c82a1e94abf1b38ddd2a0cf625e14a7734f84d529ccf7a5df492f40c973a44f8a7224b4a133e09661227c03a01181ed220d2064f947db0f68bc5054cb5605447d32af95e91edc3e24c3479b2b08afd1cacd3e562453f1b3853e1f484dd0e4c3023f142fb0f2879908ecf62) (ReplayFast.packedGroup 6 0xb5a31a4d942d30b49fb112bc3aa07e44a7894841d11fcb6a1f644438239e8216aa0b90f0ca322898b4e4f442e31d18eda0b68f0a18482e10efc3ce328439f0f083be2ac8b5a0db438b271a3b1098c1d209842e30c68441098c47e51584a660092c64b09806016801a55e97aa0b682e212f81165ee838a1c982610e2c6fa1848e9a757a15a42e8776429838a0aa99ad0b8c4a660097aa55ea3da5ff801a01692c24b1945611f82e25a0a2062f68d9e37282622a58aaa4c997e233d873e0b68ed22b8839e40b867640597ce28887ba8d344a78f6945611f84a660592d64b498122b4860601695825ec8ed20b686220b8968a8818bda3678dca0988a962aa93265fa873e33d81ca0e7892e19d896212b97d9188d7b2016847e12f81165f0861275d83ce3c49f8e1349fb609885827da44bf3c58621129e3da515847e3df92ca4b3980e181957e5eb84a68818bda3c58d9e37282622a58aaa3b193265f98cf612f9686188dd2a0cd8f1e1dd86e912fc2da2b5873e072839e24b867625897d612bcbc239844a73df97ae016945611f97be04582e222383ce09887267ed447f01683fa51587521d582e30b897ae5ef96860ee98150b8c2e25ea96825ee861e60142e33df97c20b897b1113cb6a2ee444357ea2310fec01a1da91ad0b8c9925a242635e189ba3df978108dcc5e38b8d8904fc16a07e40ab239884d01fcc668db406301f806214284f2141844235084e219180aa4508cfa320a21102ac23630d9f267639f36027826202a9f3a23981ae0dc8366051813a78f83fa1199f1e32685aa0fd9066460813e20182e104fc7ca7338a4e5b68a162818a9238f895d02ac0aa38482620279be66f88c36344882e1139e3e04e81ae0dc834e22a813e1199f1e11f8e867d191be4708d2e10b918a0fd8d5a1699f323ca86be3d295727d2447f3238cda46f842e16b83f5098cc36098824a09b9f3a3849cda78f844f20b84a60a4cc9a336901e6a942370a4823504fc09e12f813d0a4c47a7e6878a765407f018850a13c8442138807e08d847a765862e7e842377c984967cf407f01884f2110807e20a83f902ac492736407f1998062142844202a806a01f844e08d84f211f829108dc4f208d9ce102ac06213c844202a8c9a188847a11080aa32684a502ac06213c844202a84ae188df261169f5112bc47a11080aa129c4667c7444f76383667ae42e33838cd902ac0aa0b8806213c84420fec29212482371219f2502acc4a018850a34484f20fe844213884ae16a85ae16982360a48e0e33691c243d87a622a88b211380aa76582667e7444f11f9d8e78f8086098a3650a4dcda11e9ce108dcc4a1e180b619c91be47091ca10b8bee1c290f63ef844e28789b22b087aa04181020b686223b58d4e22b8aca0ab82363f88fea189829224a8b0a1298a8519cc0b631287863378cda3a18d4e2b0917a43c91063b2842e1c28fc2113810604082da18882361a390be3f9466701884f214184423508647108847a7e442e3326882a01a8c4a36f83f63539025018c4427c880627db851e11e9f65018c6467dd84427c88d42121847a737949a01882e252546471109f2218cc4e247842a32e28311018c4e21109f22350949a525809a7d99fb27e28c46018884247282a118bcc6a33e42a3116848a7d39f7e326882a3858cd9018c06213884427c88d4252694960269fb27e28c460a8882a32c9f7d131cc9a02f904512cc852047444743e8d59110c4fe1459f6635087720de44237c89f421419f2d0dec37a14a96e10dedf8213d9fd10b9cc9a3a742e30d99ebd024c0928f342c30b09f221499f6d0b0c50213e9f2d0a3d56e365412331d88f653140f303c9d921399d8d03cc51213b9f2102ac0f212c84e27d99d9613e9f26048828e02a95410a3c4e213e9f2631d88f67b08d9655b9fae7e68a3a2e382e60599af66488e9a6bc412376584fa7c984e231d88f60de8d923658c163479faa3ac9d9613e9f2613895427eb9d9613e9f261388c7623d94c6379832a7b0801e02a808e7e69ce228e82e60598c560898fb268d9e427e790f212a814a390917e246a1ee7e840f312c84e20a3910a0b081220b883720d380f246c42e334e84ea33b40f3048837203c41236fd84e66f840f30d9812231c80f27cd84e67e641237b084e67ae40f331b8c5e30c84e201f80f27eb9f267e886720489ce22a0882a199412302181ae00c90e201f904e21082a2201811d03cc4e23648c6e3178c322fe84e67cf9f4a0489cda02181ae04f80f2010866252b9f29048c07e379882a0a888424728bd503cc4e20d9954e31c8c6e1398b660b985d67d28c5e7cf8d923798c322fe8bf606b813e048813a78f821e7ce8e327d18eee3458c8e03c8cd67ca91be1b1917e3958f210b0c28e44284e212c9bea7d99f221439f6e0d983720d39ebe01ea2a63658c323178c6e31c9f7e7e29f7619c842241388420a8880620aa30e737428f07084b103cce6e31487860fe807e0a38a3a0b082e63fe900a))) (q (q (ReplayFast.packedGroup 6 0x1e2935649684be49c41cb03f936203d8f7a4dc41c707180fe07282ae4d78b860c78bb228a88a10abc1ca07180f60ab93de0f38f6274a93e10abc1c64de81c60f49cb5072c1c603d8f7e03f937203d8f723df94061d38336012803e74aa33e0f58ab20f141c703d897e03f929603d8b860fa91f225641bb0189fa503dc1ba03f936a07192ae03d83ca1c69309071c0f606e80fe4da8c1a2ff81c64c192361c68d89071c0f606e80fe4da83e620793cd057cf162eb879628a832a8f740f74e4878a03f936a06e85ba4f380f64e083e24a1878a2b5844e464862625a80fe4da815e4ab81ba1e2804a00f92ee08081ca25b9e5227e93e5057c74e2a9872e4bb81b20e68d9e36a91e64ff40f716e93ce4e480f64ee8b8e07194124b3832a25a8b6a4a18ad6221844e465912a1c5838205788c64fd41c71f7939216e93ce25a92862b583ca11392ae46482d66a4862646881ca4bb40f71f7939216e93ce25a8b6a4a18ad622192522e68782286879e18883ca4c6844e25d92ae0ad82ae464919646680f60bc9a92189912a338911e44391a247588be1f4883239a8c920718d0a3118f9d188d3f616e93ce4e486221e68f6a36794aa4ff46234e4879e1e38c1a2ff82aa3cc92ce365944d16ed3921e38c1a2ff941a0f990e64fd88364b38d964e0946a4ee41bb03f936a06e83ea20d84331c5832a2e180524f441bb498878a06e81be4bb41bb012803e07d81b90e6d3f62dba2de464862610c41bb06e92ae49892864f3878a26180fe4da93f62dba2de46486260e68d9e10ccc864e48b921ee8f1610c439b0f3872e79792ee1d68daa4ff41bb1e280fe4da93ce498928606e93fe3da93f506ec32a2618bae3c595762d8a2de464839a4d2873e4bb40ff16e80fe4f381ba4ab93f621a84333da93fd06ec5ba4a181ba16e93f603f93ce2db878a2b5934a8e09a924648bba11389864e4930649841bb16e80fe3068c2230a8c0e2ff888103fc3ea16e878a00b804a00f92861f68666276938218884324ab8132498811e07c80fe06e9cb9188c78a16e87da4f983ea19989da4e0897a2e18ba61a58c1a3088a2a30393fe3738f224918da21ff830e4ab82d67ff862227a9261199c5ba20d93ba0fa8b864fd878a3068bfe4e48d864f98d461e3a35e5709382199879e37ea1c91f6c3ea2e185ba1e288ae8b69d6e0a687da4e043ef0fb91ad223ce964ec484f3d893e11f2cf7e49a45bb16e86b320d801916ec9f64f78f0249e89f2213831a1a5878a2e6888e8a2902a40c903a433913e1ac938e22193b62de93b21f28b22492925e29e8aea0f8860a4df896647585ba24946b320082621ac92e127dc84e3df9352264933127cc1d22c793c626ecc1a3088c2a3038bfe3df92064fb499706e9e61223c7324b8484f213888e4ad89963df92a60fa829a4a7925649b878e00b8c222ff803e1f988364a6811e4a88eae1e780fe3a59d69265e2da25fd2a63df92b5256d2ba3d892b524bcb8e006486b4408a9a21a467b4368f6219e492b3dc9405230e0ea830850e80a48af0c78bb21a58a2a2e188a310c9245223c69628a888e2e98b8622884320c79245228d2aa3de92b5223c84e4a98f864aa484f213886b4928019213c6960068a9a440831e2ec8a2a2e3924520ecaea0c147db1f7939249892ae25987d916ecc1a01284de4b885ba1689f651aac6aa822927d20dcae649248032e4878e1e581aa2c047e71e387922bb89f221a47db0c682d650243c707d83c5104c26210488a11b1c6c6810a02613b9db91f2c2d6586444f25a844d1eecbb20cd95751e2c4224e695d64e9878e49f939e3df93a9108ca36006437b0de84211e1cb4a2cf8ab51c2cd0a3138d5e8948ffd1b1c6c614484fa82f46c777b84e6776455b34a85591afc9f62ee46a31c586dd19ecf7e4f846778a991c5199c7de1e7912518bc3aa56d43df2e4838107fc7560f798be1d581fe0f798b63de98c10f7c1fe0f798ae3d898b10f7cf663db98b907fc62e0f781fe2e19c3107fc31e07f43b70839cad07fc62e0f781fe0ed8a9a2bf41ff07f931e18b87620f791ae2e193d1191c13a56f87c518bc7560f6c67662a8d1a62841ff19981fe628875619981fe62a8f6219141ff1a883d61d583da19e81fe60f82da62b860a27fa2aa0a698be62091ae2f4986661d8b9e3b698922ae862d07fc67a0f686461a883d61d581fe3d8984507fcae20b68ed246b81fe04c86be1828f62622989a61b987e2e6862d1afcf6262d467b191875619e8f6662f467b3de86471d598c21998646629462f25987de2868b721e78ff64598a8644a911644f862d191cb9e1a883d60f691ae07f81326109886625986a61e82da3b68a1a2b28b721f7879e2598ff64598a86338911644f8a3e20c867a3bb86451a8d59a1d5959e3d89595199c76225683d61d5801a1998f724be92fe0e4467719d8f6a432467762f86733df98c1199c01a4ba92ee0e446478b698ad18bc83603a88c1188c7de36881ba5f4a3e112fc1ba25f87de) (ReplayFast.packedGroup 6 0x1df809604e85fe06b4c2f6d5879e6b24bef34a872a2abce66137456f15b922e1ca92bd2a9cbfa89b4a872ab8a861398aa52f1c0627f4489722584d52e7dfd22e79f2d035c4e223d8bc6035a2c1279c9e65998d5658949e73528d4e58a412f355812d17ec5fa1c489e50acdfd616b9f6d05fc89227082b205f4adb749a126209a121188e0ee85e85a6828450b3318cfe3bd8ada6b141e303b81e214286212fadd260829e812f5cd1602d8c9e16b8b47112918636c4b2b13884e613b9f2e8fd9d990f1cdea0f148d32da88d120fcc9e20f49cf2d189cd08fcafe08f466f01a866d1e2cc3e1e243c32ca83c118dc06618d47a722e87a518bc25218b46bb01a86b91a5cc421a540ab02780a9054cb3a0544bd33708dba37280ee30b425b096a2452cbc59236949cf2cb89cd131cc42131428f31b828d0eddd7e31582160ed490324785c621a433f0cf889a24046ab47886a92f0d69a06f971d05fc17e09e496722189652efdada04d9b0d257c7921e5895d2eec0ee2758afd259c9668bf495325480ed2e7c52e7664b9b00c84512e5c0ca28e454f1538d652a0ca823d34b537a091f682e49db2769e812bbc56e2bb47d31e587d1293cc9626541eb8288e0e82941e707981ea015494f2538b522d586e51e8c7a25ba495f25780ed05fc17e89943373c583351d6cb860f48bcd0cdc3362ec875a8cf8a4e8814b2305686d10f9d14e0f9429b0fa82992c7c64219348c32308b1e14385127874b1f2e5a135230e07e814851a771469b230869a13d8b1d1a6cb2281b44b71a684b52dfc3e20a04b731648b712dec26a7cb4b7347789252dbc0b63268ef127ccc3a3bb89f12d9e0f61689e79142c7961424b63745a0f62d3c8ae8214b4b72c9e1a22b9dc92c8c8c213aa0452c7e0ea139a1252c2cb022c284f61439f652c2df2613a9f212c0df2e7db84e67e44aff1e4879625380ed2bbc2622b9cf3e2b98aee13a851e80c4aef81385068064ae73cfa45214a93c913cc4f20984ac705084d9213ce5a3298e61142c7922b180ed13cc50a13c8ae613b884d2b9c4f283c851a77744f3147852213c9dd52b7ce623948bf22fd89d63784aaf2ab9edd2b2c5928214ac727589512b0c08e55048330188ab620c9fa52adc0627e048331399f410e6c8320e69f421449da120cdf265b79d9513ec83213e4ab313484ce2fda2850b4c2d246744fb13e8ab214b8add2acddae13f9dcd2abca8613c9ee92aacc7e33e4aa713f9efd2a1def67bc85167b642cf46b82cd2a0cb523d2895d13ec832813a0ca13e9df529ec4d616e84d20cf8b5d29dd49a525443313484321354a4f2a78d8128fc0ca250825628e47a731280761e94a3b05381f528ac5ae288c05e3e84a132849655286cf822864a1f7f48f2a7f647a33c38f1244687a1286cf7e65c47d31e480ee12f87d2372895d27fd6d227f8e5125fe162843858a168897d27fcc66318919d27dd9763e1997d27cc0be32685923a749eb5c08f7e5be49db82385c684c49bb15aa2c209849b331d9011265c56e3cf826108cc232364497f7a2907a834497b16885e925dcf2a357496f00c8ddd25acb4a58b495b16290ad24ad1063f68175249cc9a34f48c73108c9a33648bf289801922bc59642c48a338d8d1e375488f02c821604048830218a2a28c813a5af466f08688b219b486b32790a24618db5213c4ea785450b213850a773850677a450b14c850a82e484f77da0ca140a12d20cc832144852213ba03120cc83277084e6777483313c851676a47ff31b8aad1f9cbf22fd8dd11f6ca263e347d300f804a07b47cb3178dc51f0c41e2f9a1911b4c6d61b4466f1ae8826896914a19b40f303c8ac51eec7ba8518e0e85347bb37b8dfa85047af5ac81b650b479b1e692e24a492ed1e6c0ee1e68bbe4bf92ee3d892f51e6d2e64bd8f7a4bb478b20a87a90f1cc36323829e8ca8cd90aec07a0ae408302083c51e0cae2524462f053862d0efc74e0ef439f1d5839d1ccc082520472f2b98b7d1aecc4a26c46971448fcd0f9cc5a0f9466715186b908dcd1e08d462709095b9188d23203b41532d18151056c15a59145bb0568a7515ed21203b44bf48680ed0c9cd360c9444f2e287c1111ca2a49144330cf941d0f9c0821eb43d71cc90490f2cbc615e82610f1cc5a37f841d064c09e40888fa064a3cd0e6c5161489d8d0bce112816851277f42b725a94ed0abcc4e3ff41cb31284461eb41c7071a0b21689e71071c5961649eb1057c15e7d7858a7d3415f165857e7e140ff7d59f921659fd503dc88e4f740ef03f80f607280ee05781c621393dd071c15e3df892903bc0fe07180f603b81de0ab843a49282aa2ba921e3df93964a28b6a8b798223d742af03d80ee07280fe0ab8c2203d8bfe3ab81c603b81de0e3878a012803e07c82b626587c90add30203d40ef07280fe1c580f630880524f78f624f8875203b42af3df8f7226e953e50141cb20d80fe0fa843103fc0f603f81ca4d78f7e4dc41cb072a2da07287e607180fe)) (q (ReplayFast.packedGroup 6 0x313852247091ca43d8fbe1aea122027953a0818b6e0408c8602c862a7a0429f2bc814a0a7a07681ca06e3428c36323882e38091be10b917e22b8c8618a9e66168891e36d429f0198516868a1ae08b882e3108e022db91ca3218fbe223862a32442830988e5226583ca0a0a03e84c8c9a84b8c4e84a953a025809e7bea12220a852247082ba279428309889960f2814a0a0a0720ba9e660a7a06a0278b7a54e42eb81da07230d824e54e809e81a882a38091be10b88ae18a8c850a0c2620f28996145a1ae0a09ea20a7a1920278ca254e429f20a89790a0cc421458066093953a027a19220a8e0247090f610887a9071c1060f2899613882ea33181c610d8cc613882820a783aa81da072805a06e30d882e380918242381720ce43ab33184e20eaa1a286b882e31086362918e010eac4e231382ae4149042460908205c83aa0cec4e205081960ce96a50eae0a2827882e148433b17c822e85d83aa7f241c704184e20ba80ea8bb81c50bac3ca80fa12e84ca12a1ee8c4e1c282ae3ca905284d9182148880620a8c7a84841c7138810639483ca071829e86c9ea681e863602c8216019904e7f58fbe09a8102201882a0688352285a196564a3a50a7ccc60a7a0767a8a1ae1e984ca18d429f3318d0a0baa0727998c3632385a21e9908641f90820ce917e4628cd636c8f620a742eb3318c4e0ab9052410918242087a67a782ea148880620a8c7a7a541c726583ca050824e071a0aa03681ee0f39fd5071ccc6138810639483ca12b81c686b8c42323863641491823808f92201882a86e8c7a86444af0f2824e265814280580da07b83ce7cb43d31f68019071c3ca13889960ab904242081720719c5271587e5071c3ca06884e20ab9042420817241491821c28c4e0938996050840a40080da07b81c61e380561ab8a320f4884a3e684510f4cc7a28583d228741c70f2824e26580ea071824e0368a3a24f900220188763808a8a7f384ae85e41c70748a15041c9960f2814204181c619b826244b884271b8c95210c3ca04181c619b826202d8cc605288ae4188fbe210a1a281d822e0198102201882601fa191210c8ae10b907e1658262145a06e08b85ed19bc0b639683ca138866e849a03e84ba13237c80660ab8d0a313870a327903e41390523ca917e2108fbe185a1361ae93fa318a122027807e242880647b8102267897236b8f626dc466f02d8cc60a0a1b6869a07a08b80660ab904e2108fbe1ae8102865880601f428322b8596416842e410907e17a822e81b82ae86841c70f2810603a89960a0a12680f9c7284ba1328238caa21784e218a9e82071866e848485f019a1260ab904e2108fbe1aea12201f88060059e8202c821a04042832178cc9071cafe0508c66027807e24281c654e8856289828205681f1217ccc6138885e11c8c5924ec22e0859e9910de1b6869843681e485f0f281061388cc6005a016829a09e10dc066313822e48a414b86d851681e410724e80b602a8996315826244b814a80fa12284ba13237b8d0a10d9e8242885c621a905a418891a3ef80ee056885e326806654e8a0a02588067be82ba041485f0508cea33d81c671b81f27e44437265824e54e91120ef940d07cc3620d08b5d071c40a8858955052ccc6052843607c9ea2071a1b608591de42841f3098851681e9e6622b859608591dd052c996050824e54e801e0258cde24681f20528cfe2178bca2834cdf0988996337a1b620f8d061354cdf145a07a2e1cd0a20f414b28181f20528b860f4837d315c0b602a89961388c5680f9c7271ba13201987c240f842e428909e7a085c284784ae7e44c571388cee38784e233b8cde3459ea681e8592315806613287c1345c8ae416842e410907e0ab87a67994cef86da07622b80661f587c1337c4e2337a07a338c8ae165a2b9337c4e226580661f0903e410842e42088ae7289c9e337a18212b9fd5337c58e179493b24e8ccb0988472321cc86805493b138893a11ca08e829a0aa37d8c5932cc35278e493b32c84e202a899601987c2410908211ca08e8299c52715a0aa37d8939331ce1e382a1b532cc4728054ca309a9fd1326c26a7e44c977e483621b84c937a085167a84c8782385168294c5b823a016829a0aa79b82ae13287a5315c21617a497784ba13284d8d0a25d42eb7a882ea3ca9ea924ec1721f9e0967d584af09384ae24e83620d086d215b42eb7a9870a7a8425b3478e3614e8d6629e8f161f98d89092c24a38f89420968dda1f182ea440453734d85365f24c530838fad30fc51631393fa16591d2476842e890909e0008be5112cc4232688c646f91c210b90421128002873495b2568006873497b01a8c3e2238e72380492b4149182148408322c80810adc2b653844c315f8c9a336918213043170938316285483f22b918620f47a70858979148cdea42a407701d852222e892a1e94c4731ca36d30ecf165924c2f30b9b052a0c4e206b496f25b920d0ffcdca2a0439f0c7839e0ff87560df80ba) (ReplayFast.packedGroup 6 0xc58aea52241c7548950e3df951d05cc22e7f241072e38cc629894c62a5a3ba3d391b62c38eea08b8105052e3ba3b88f4d041cfd2285a09e868a1a683aa18a3448596041400f7459d56742857e179908641f905e89a800d041cc4a18640cf343965502ac21673a407b1168001019c13a0f381ed005cb6616285867a9400b83b858a86c400326583ca05080660009c7271b9d2600284e20a783ca021899654e825e7e4400b000806674983ca098800a84981aa84ba13237b8d0a80f83ca0059e82240a08e01e847684a407b84ba13237b8c4e32381c6848807a4708f92148a1362018c7901ee12e84c8dee31390424628be625d807a1579ef9005c08631382420aea122216832e84a88060f185223ca91c284d90421578be601e9ef9002c3ca0198002749808684ba13237b8d0a80f8266005800a7a080aa394a12a04180ce82385c621a844a2468806282410731384b2047a122201892a10740ab02a8476848856e823401731388aa2398d62129a121002c0660009d2603283ca099808684ba13280f8c4e12ca1221079052460a34a2018866148a129000c996000800a0419c36005410700289960008516725801744b84e20ab400b0f282ea000c06626583ca00084e20ea833a0979f2e1459fd1000c14a3968cc601983ca2658262000a0767408196021a07a342a06e050800a799821e247890253ba01621580ce047400b81b81ce167a06618b9f2d000c14a3968cc60f2800a05c800286da1a67a980160979fd5005c21e53888b2865885a86c8fae11ba0a9000c14a00281720f28cc611b8002868a0a67a88c9e0878fa5000c4ca3428282005885a18585662f9800201e83f217a908641f905e45f909e36d891e79b40173428106005a09a2409e950a0cc4e132a09e7a680be159841e2f9a18a01e885a0a043f30878cb279141730f280863318996090817286da1a611ba0aa0aea196216a1b20cb8806112858e860862e7f5432f09080868d242bb0fc808105cc3ca02189960908e5a331814211b8172216832e0aea1ae829844a0fcc8068d2432f165859e825862e7d542bb313885a09081421598be6000807a0a081cf56d81ce61c4283867a09e7c482e61578eee86a41730a0a1921079042420817285f862e7f442830418016826a18a16595b6073c75a0ae401710788b20a0a09d002c14a33180667529d52755800a73185a2087891e17a908641fa2423f78be60008006073400b01983ca002824673a400b0198cc60529d4a7549d560029d0a0988afe0f289960059d4e0719d4605096a6036840a06880560cb83ce415432f036840a14f832e11482ca51642bb51c899e62741c72088081002cc4e34283f2327859630f856622c8be61069d46000800a01e909e734905a157918a45d9d5a3a48d5d052c3ca052899605081c6138912e0ae9c360a742bb44b84e20f289960508516725829d071c3ca0ba8149041c10647491da10ba2421078be68268002165909d052ccc601983ca071a1b681e814a7558c4e02182660ae9ea61088e5286c843682a8926416904212b443703384b2865841e414918204788063368c8a114442302a8476865a0aa107859215942bb0f280660719d560998996021814a0989c9e81e8cc6108a0aa8d28806219885286ca1960ae88c5071c0660f281c609a826673a41c701989960f281c60eac26254e80860cedd021459d51071ccc601984e20719d020ce9e6611b8b2e805433b07180667409c3626584220cea015071c4e233180660f281c60ea8e5210d84ca18a9ea2829a1ae42889f2131905a7f4a1ba20190420d48c7a4e887c118ac4ca15984ad132c5961689e6d12bc41e2f9807a13284ae214a3a6285872e0d491ad185cc8e327a0a110dc3ca13883aa10d846e754443731384e210d8be601e846e132dcd20d49ce910dcd0a40f905245f86164608d5e15985a27a78c8e380944a2018f62282891a36b43ab02a84360ea84ca7a8a19215bd0a21f5841d132c59602a85661078be612bd3a20d49fc50eae09a0ea9e6d10dc0aa11d9d4673183ab10785a2159433b16580ca0f281a2050840a56d879a01583ce07f9055071c06624b81c50aeca4610742831658565071c996331840a0f2833a108814207184a256d901a0ea41c706884e202a81c6107904242082ba0a044230f2814240096a624b83ab0c783be15b433b2209ba1071c1c675142bb16585e50a0dd0a071c8668d2406701981c60ae88aa80fa12e84ca12637c8d0a0a084e271b9c7226582af0ab83c90bac1aa09842bb0ba9c3626583ca01981aa0ae82610bac3ca01981aa098851672589960aed12e0abc1420a7cb921b841c70f2806623b81c622aa03e84ba1323428dee0a084e271b9c720a742833138fb60ab41c701981c60a083ca23b9c360ae82610a0c3ca23b82810aed12e0a7c9960f281421b84283098912e26583ca050851672586e1071dce6019410731390c5019c3ca265810607182620a08af20a7a12680fa12e84ca12a20b8066)))) (q (q (q (ReplayFast.packedGroup 6 0x41a8dde041815611787da0858a723ad9ea90cdc486116801a041a1fe2e38336043410307484ae10d84a604080e702684022eb83e2065817a121845a006877e7ec91e233e8f4a53183062ff834a0b28a922a693220394103071848600684c21da810233380ad130cb8e1df83525058c7e3aca3ba3b88f5112bc48a129c99634d8a4e1d48bda4a0877e2a58ee2874801a0d880c510bc07e000842e11dc2ea11d843607481cd11dcca63e5444b3878e2a868442f01f842e09881d207385da0f6442f06581d210b44373878e2686b442f07383da17782b9109c3e209d44237f39f563eb9e450c9c6d20c944178639e963eba0990f1de0a0839e950cfc6ae88240ab1508fa901fc00201f8b920f18bae3728dba37080ee02a83ca0ba840205c85ba135886e2448c820cf417337280ee3708dba2e484022eb842a0069d7a48e8a262f6832502ac1aa0988faa05c81aa0988ae606980a90f1c07e00083c62e48d8e0ba908a34d829a37883da21389ee0ea82ba0859e6e1639e921da9e450f1c07e0a681aa06682620ae85d60f641731da8bc502ac77e0d4844e006407f000807e05c8bae37280aa0f88a4a54f8f4a0f182ea0228dde3c19e8d0f1c002065817a229801a2e387da2aa834a50540ab000817202a807d0eae2460ef906902acdba02a82ea0db8bfa10a84d6134804219092810dbcdca03b8dba1009d7a0f18bda2e38dde01083a90c5cbe23a340ab074848a2c480aa060cc8231f883a00640ab074848a2c4880637280ee3708dba2eb84023798bd275e923a28b836e07e8cfa121961e07484e206088a607c845a05d831602a805d0cde2460cd90690f1cdca03b8dc22eb8bd248e87a228b8b220c943b35878dca03b8dc22eb8402054a2464c786460c7912210a923a1f683ab2f88eb63a3417705d9e7a15f9e6d05cc07e10080021228e6205c832f2758a4a03b801a2e382fa0f8875e3fb941223da1da2fc8de10c5de9e79e9ea279b8d1230d84c105cc1d20ae800201f848a39884020f685d6098842604c8172121810508bcf6a6c4421708385927724173000817201f41771618ac905cd61e100848a39881d20ae83da17582621098132121816e0859e7a15f845a79b416f731858674541330748152250a2464c78a062ec83be0f3831e41a877e00682ea0ec8a262e38aea1f6813a34b8f223a084161e1410f08b8222783410305c9ce901fc0022658d360f2801a2898b8e01f8bae3728faa48b87520ca8c3901fc05a00689960f28142102807e39881025758132271908a128810e21482ca3f4413301f8e6207489960f28d3605282ba0068b8e289805a28183162ea89363ea922e0f6832a1b48b5e1df86da0d48132085859a750859211ba09504cde667a2865a78e41032e38a260f28d360528132040414b050819613541330278e62074814206b81324228a0621484a104ccd362ea893648b832a1b48b5e1df86da0d4864d01fc05a00681d22658d360f28ca638e849e33d8cfe01f81028ee88d604c80fe2df82b904ccb8e289815241a90720ca86d21b941032e383ca0508a6a0d4877e2af900503fc93a752821e73140af02a9e45002e016799a07227ca07d000c0ae00280020f1a12a074a12e84c8dee0739cca84d8c7e0529435035cc9e2d1400b000800a02b88aa33180fe081819a0f8915a022813232080d60ab845a17c80ce001d082366816e001817503fcb9233181d20cb82ea4cd845a12181ce071810605381021da80fe0ab432f07481aa098828307185d60ab4103100a2063d5881610a895502bc0021228e51017d47651e8f7e51b40133dc9761002c00212183c60028002004820639482ea33184020f881d2116801a09d828602283022e38f060b1818e41e84ce306956e13882ae0e4953617c80ae28090862018fba033805e7549d4e7329d59017c05e04040cf7868596772401307483c6394800a0ba8cc6000840207181ce041814e116801a0048aea904948a320828215782c6105887a283891a0cb80ce7549cca7534013004891a0ea4077330a3fd004e27226a8a0a867a18a783a1a2004882a01d441b05396a50fcc4ca82a85927a943c712280010eae27228583aa53894ce543898e783a1a222ea1890eac32e0cedcb208a80110cbc2227869e162e19dc9041c10672c820e73142eb15c84f101dc22201d42bb2c3893254a4107085822276040cf86ea1be3429d5a86f883e82b407b033966d002c00a1218001002c00201e8106065826205e8e520268cc6074805a00681ce33e8aaa531888a52a8bf618e89a258582ae002897e3bb87e90abc2ae62c410701e800231a819633e407b01e8002026968e0418016331848a39498b2394801633181d20abd89e3df98ad041c09a5a3813a06b84e20418cc6003410700681d2026813a06b842a1228e525a38cc6041a2722ba81ce3d082820d49f6e7f58bd67d54283531814a33c41cf46d8eea4249b91041ccc61228e5207481c6006809a04e81ae10a84e25a381060d48172) (ReplayFast.packedGroup 6 0x86dd7a08644971da8b01120c2b20f6832e110876a05743ab7e49fd67d59f2e7db8ce20ea9cea310849e7f3447706b809602189b2006876a365956e56842b318182b201f446b1db84550b8cad60b844570b09d99110e08e82e85ae84c43ab16285e6421907e890a26a256433b0ce83a9104dace6b48f7e6af40170058b510ece03e749a12241d82e7848882a84a416f05b9d2502ac0fe02a9d25041c1fe50a40e704180e509be03e0f9a121086d3da3d3420b03391de72c88ae78640d70839e4502dc0b603541cb0729d0102ac0aa84940af02b9f91073c5c60b941cb1079d4506fc5928ae892505dc17611040830fc89d901fc4ca0ab406712681cd000c0020208456020807e019800206f846a17d891608640830008602129807e019800217d81ca12084c6086849a13281ea020886e5f792822f680424eb41eb333a2462e480b9072c4a600085f6098807e01981be082849a13281ca21b920209b407f01f81e90ceccba2e684cd07ac1ea11e80010a4e24a06341eb019a2ce129806606f81ea098886e480820a07382ae09bc7520a483b1092c3ce56d41eb019a2ce129806606f826208281ce0ab81cb52a938a072408309b81e9019c00211e806601fc4660004067019818606a8b92000833a01f8536444a21a12b832a5849c9637b9c9d01fc33a000806606a8496132826201f84760928082386a0f20de85a61db8411125c33a0008496086449b12691726e08f666df449b3db8f863de9b850cec002126853601981aa0ce8261126c06606a84a6126911252a81cd126c00212982b20ab421b086849912bdc9a37b9ca1126e1ae37ba1b1019c00211e806509bcea2383a0f216a9ea1086cdfa383a1b5019c00211984a6000821a01984ca17d826209b824a14d847509bc26e28582b2557a412006406708684a600084ae131853617d8602126826247f806613cc4f23e18f7a54544f335a9511132c4ca20698a1132cf8629b443751d8f8651b433b1de8379086c4a600081ce17d821a12981ce0ce800209b82ae17d91fe10d8cce56a87560cb443717d8476098433b12981ce00082ae18081c617d826208691fe019808606b813a11d421b14d94aa44440670208436086833a0198379131c4c68688e0e86744c73868e2286b44af12ba1a637ba1a112bce06386a1b5129c606000447710b876e0de444b11d84490cddd160cd9d55112c82e751442f112842d11dc8222099d4d0a4c5be0a4444b1129e6e1699e79112c5be16ca08510ddd0275484fe745442f7a4a09616aa0e1020c0828684413838a06613fa17d0f4de1a77285ae77542b30cb876e0ac43b37a89d8214b9e650a4e06685f852e78141cb072829214ba1b61719ea10eacf4e2be8b19082c20a829407f01fa0a50dbc7ae5a7433b7a89e6613f9e790cdc5ae74242b30ac9f550cbc3360cba0aa169a0f50cde0e286085ae825432f17085b682142eb1fe8a050a4e07a1719e65082ddca14ba015072de1a1719d8106fc57610441730ae842e2699b061129afd052d3124d141338279d0a0869e6d020e0ea13fa06d01fe01613fa085000c07e000808284b814a04c817282e848a84a8e0e0ab81821da9f91060e11e169818105cdc7234d848a84a9cca84d955231f9282137872a0558eb68ee87d904cc3da04c81ce3838e1a84aa1263768462110414b0f2899684b84a604ccf960738ca6383a129039cbea77a40ab0869e81020c07e000808202a8e62052817204c80e610d41730528de671ba12e71c88aa05ca0ba0ba8d1206a88e600684868488aaa28d9d2601aa1363ca81c905ccb9236e81721348f1629e413302a8e62052a12e84a8c360208de62c4880604ca0ba0ba83b27a08292060c45a8234133060836d02ac08237280ee36e833a33d9d7a2f6848a0cd40830ce8082398814a0cb8082398814a84a83da0ae81322e489be27780aa82e82ea06a88e6098a12212a847689189d20ef9d2669d882a68a40ab02a83aa02e9e8206f81b65c88bc23d8972504cce62052a12e0ce820a0ba809a04c8475082c0aa0ea9dea7a0820a06d9d260f48fca848447711684410f4c8ba7e483ce5c697123d89715052dc7226583ca0cda03e0508faa0ca81aa27383d21b586da1dfa10e01683521969ef9020ccf638e8cfe849848a84b89960f2a03e34d8faa05284e206881aa0ae87ce84888b202083e62698a366bf8c2e112cf626c0442f6a59a9e3df9aa10cec40210289950cdc99634d8a4d056c15a2c88aad040c10e0ce407f000807e040833610b819a0f2843713182e910bc1d210b83ca0ba847610d844a3298c6a88789b6340447710b82ea34d83ca1008b924cd83360718282098842a75e8bda41a84de1ca810600c891224388528d4442f06a82623ea899612b82810cdc47606a819a09881d207385e20ae4103074800201f842e04082ea0f28336131c3e212182761df84c31d490690cdc00201f842e04082ea0f2833612bc48a10d445f13884d10cdcbae07182ae0cd8f4a1d4872a)) (q (ReplayFast.packedGroup 6 0x3798d1e04aa2c243b815e102920202d801a0358112042827e1da800a31ba3ba0588e7e3658b8a01b8cd1002c0ce002a08e7a0a11e16f83d9035c0020038e3638b801a098812a8b092020408e323798d1e04d8b8a16e84d624187b203541370988d9631c8c6e033883a05c412b003800238d8102098821a000800e0068d1e040812a021818608780ca8d28aea297813649295f60b2421f0009162000800e38d813d086c25e4588b0104acd962ff8c0231c8c6e0068b8e299883a0b1a30e0428681040c0020038e3238d8d1e04a8c76070810236582ba0069d3a89e91e22e2831224195da2518de1084e08e77aa12a2889d25071ddca15f9dd5011c04677a412b000800e38d8e2e12840cf0338b1502fc4e683940b71e48796254408304a9d81003c00200380b652aa23602f81c6020807d02fc00e00080b652aa236000800e34a80b607194aa1348d7a1518f3a102895e75e8f4e2cc8b5a02f821239784a209c838102fc1c6000800e1028d2a02d895e08484a239780be35e8d7e75e8f4e088923902fc40a34a895e08482620c281422c5821a31b80be3bb88c1086c2121288e5e36589de03542133178219073de82084a125071c0b6000800e34a853a52a84d102fcb1601d8c3231b88c208a800a823a1327a080be073400b144800904addea0879e0d033c22a23040b7019800200380b61518c768a1830902dc0b6000800e34a80ce35f860639789ee27784a213580d700c9819033cde602d80021818e5e12881c613880ce08189fa09c82560248422823a03e84c9e8215ba121033c002071800e154860602d84a2033876a04a814e09240cf0ae800e000877e03380d6053a2361d395b5035c0d67e440cf77a80ce0f641c718180b61288e5e000800e34a8d962fe8c6e07183aa09c822601641c718181c508addea77289f276041c702d800e12881c60008d2a3658c6e2ff8bfa102801a01682261da84d20ca812a05380ca57f42271358022010815619088da193422333088460ba420f2dc9d81049c3e209f407380f80467a0a12201c841e3f5812505cc2ba05c820b08a820e7a641730118172849412b04a83d902dc49e02d41c7050a1e9057dc3671b85126f040b702d806504ac3f204a40b7000800e3798e4239180b6138855204382ba0a1876a0f6a1fe04a815e82a859e825415f338858e860412b823a132170a11d043c12a057a1260439d49057c22608a9d2502dc00e00080b6458855a09e40b700382ba02d800104addea0439cb102dcd2a45884d605380e501dc12a01d404784888b6849400f0038486011407784c8dfa84a400f0ac804600084ae1208f42057812a0038206070807602d415f823a0ba84c9d2684a8dfa2f5412b3828e2686c40b704a820901dc39e382a0f613b9e19003c00e02d807601f83d20cd8222037c4f207140770ac800e01d40b7011800e0ac8002158826201d828201f85de13c4077110807d003c046121804610082e60008c760038bba1e882b23d08de60fd8e5e27b801a1da81c209d80b635c80760378391003c046121815e0b982b23d08de612684760cb822274584ee003432f0ac8de60b98f42000804605783f611d848e397805e0e7832e09887561f48435123c176039805d0fdc15e0ac82e600080463908afe12342e737982b201184a6081813e12b8e5e093825627e89ee89c820a0b9839e04ac5f20039086417812a82aa0f686c857e0fd42e7823a0ba84c9d2684a82e628a44af122804504ac12a2d3439f0e785ee421905e2d284ee2d844a7011848605782b20ae84a60f683d20888335129c4420f641030409d2677a822684940b712684760988d960e784ee34180b5123cf423798c76100848e08684763418d72098839e12684ee02de08683d80b6745449b7869dca7758bd672c4477126a08d10dcc761008d7e35c9d7a01d8f4e24f923a1fc8a050ffc2e6749439f11083d213b839d082ddea0829dc9057c0020708045051c3ce022404701182b20f88146057807d051c2b226e804606680460f882b200089ba01183aa379801a05181690eac9b23178266397439f821859683d415f057844105ac9ba0988d9644e8d26348956e1f6834a568414713883a904fc1760f641332c08261011c04612082b226e800204c88de23c807e05d832e04e875604f41330ac8482011896a2eb89ba000807e05d832e1d5801a1da862655889b25688b8e0d2a2bd034c43651c40470ac848200089ba0348d6e35d8d7e23788f20988e5e2bf869a086803a01180fe56a816a05d811f4b6805e26192dd03fc75620240d30ac848200089ba03f813200680d20e78625034ce5e021896a2eb895e0518d7235e80d2211885201d95f620e407775e8075034ca0604783960348a420ff4147021932a06b91fe8c38ce605184b22e3886220e8b5e27fa3b904cc49e03fc2b212080023798f4226e84a226c8e422bf80fe04e813235c821a227839f0f3839d04cd32a11d881503fc176017813203f849b82ea1322f59d25) (ReplayFast.packedGroup 6 0x1d5801a2818cbe0bb8bdd020c0e6003800600082ba03780820988916116a2c1021cf7e535408337280ee1018d7a1e8875225b845a26e403700da12901dccaa118845226e803256c40730ad950d01bc8f2285400f180806e098800e01d800611c8e5e27e89ee11b845a000805a006808609a8c4645880162dd808205a8bfa31b95a2874807220a986a6188f7e619406f138800e01d800611c8e5e27e89ee11b845a3798206000801a28d80861548c46005806d021c00611b8425020e06a02fa12101dc00e001800238c846e2df40737409d5a1979d3501bc06a42185ea7a09d2602c83b101ae24289681ca042863681a806a1e240377a7858683b400f0018002003847211b80760ab80164588425003c006000846e32d8d1e1018dd6114803600f817e36483e206595f1002c45a001c00a0038006372806e01c8092032800101cc002003800638d800a01b916205d808201c8e323728086098869a0478002001807201b80820038e2e38d84a2021801a02d800a4588e32098857a12587a102dcc7231b8d7620ea30d021c002001800e38d806e458817602192f24ba8f7e4b74087002800e001800238d8d7a1388e2e38c857a1e8876a021408300081c201bc072002800e0018dca0008e3603480d626e8b96000800e0018e3603589ba0028d1e01b84d20c280422f6875203e406f00380020018e2e38d80d626e8e32102800a15e8dc23728bae34784e235e8d7e02d923a75e87a205689ba102857a0208bda006806e3778a520108315035c00a1008006000800e38c857a31d87a203f807237280d503fc002003800600280d2023807238d8e32020840215e8c761e88d1e75e8bda89e854605d80fd034c006000800e38b8e361288002003800638c8072002857a372840231d87a203480d71d581f9034c00e000800638d84020028d1e38c857a31d9d7a01c8bda123854621b40cb38b8e3646a407300380020018e2e38d807207084a20978242000800e0018e3638b81c245880d604c4073001800a000800e38c8e2e38d80ca04a84a20948071032c006000800e38c8e3604940b77149bd271b9bc27248e26314409309089d1001c00200380060248536155955623e823623c807e1d9849218880b621c8e221128411024c00600280020038d1e17d82623648d8a2fc8c76228889201f809208c8b8a00640932eb894223a8092096886e2a78bd901cc13626e40070348006002800e000807e04180de040811a0068a262e280ca23e807204484a101ccd1e329807237540cb26e810e41a814e03287523c58a3a56d877e0e994f5046c0023478c763628562121810d041c10604691620f881371df84c209f411b05d89ba090819e08d84a1041cd1e31d8d8a067812903fd466518810651783ba51e40d3034800600280020038d1e361807e0378c7626c810204489ba05380fe56d411303f8625040c1764588081034c206001800a000800e347810203484a2044811a8f395ce364807e37584e204d8242075825226e877e1d48ddd04dc176458806d04ac3e21218285040c0021f2800d035c4e202140d30408001001c006000800e00280d634780d222a88e223c88ea233801a28d8a2604a84a226e8a3e01f80de04d8432138826e0f182160f99e6504dcbae3d2832504ac48619981ea12340d3001800200380d62858cce0068aea03484a2214954a0588305034c4860344007002800e0008d1e04a89c23758cae2f68c0a2fc89e223a88f223888aa08180d62eb801a18f8a260f8877e3d28bee26e8756121827647e95421388eb201f8a6a0aa813610483fe071800617c413704d813e84da10e84a8eee1f8413f389a0a215fa0ed04dcf823e1975a6849a86530966d04ac002003800a035810212882720448266016877e26e875237780420558be2236954a058864d040cd1e31d8d85035cd1e3299606375894288387f5034cc06070817603980d101cd6062528aea0a2406f011807201b40cf4828cd102de09e83a85a685d409311a842d021c0ce7f38e267e440470118e2a388a129011e126389a19d002c066000800a0038e3238b8e36035808602d8206011854612182861da80920f681028218582825410315f858e838409384aa12682e9d2620b8182084404702d8206000800e00280d60218d7e1388e3238b8e3637984a20468252006809228d804617c9086890810204286967cb410b81c841e863410376d841e7824047011826d02dc0020038e3600280d60218e320ae810e12180d6000800e38c800a0218e360ae810e032856a41a814e02d408735f815238b8e36347856204e84a202180ca090901a006a34a2e38aea189924a0ef831e0f387da0df8f2230982c9035c0020028d7e138800e38c8e2e38d8de608780820ae806e09e811a0248072151813d01cc07217c8416421a242107a01681c8b727994083020820a07340cf7f39e467e481be7d540b70ef81ed002c0020408ac2002406f77a9dca0839e11002c10209880020038e3238b8e36))) (q (q (ReplayFast.packedGroup 6 0x15d0de01a805a04094c203f4033016a2da01f400702094a20aa800e17f871e065947e0f8a2da01e84be2928722006805a0468b8e0c08f060b183820dd830e09d828600081b254d896227e800600c80565d695665bb97165c8970e0b69d5e0a98965015d6ba0e8902e40c90be44f80563b0810100cda865c1960e69c9a5268b8ad2173a289001c6fa27a86fa2e880326929a2268e88861f78f263cd800500cc0322b59c89020c07a021808201681d20438092437810a6df40932ed90de024966e6e582e26844083021800e17f871e01e805a07480b2510975a4ad97064ac95665d196ee2b482da3d680821c987a2757876a430811a455868a5c540b3074805a01e80b26df810a69c40b300385fe1c7807a02c876a07793f64fc80821e840b302c805a003811a031966e54a9a126c398ba2b5847d031cad226480d612e40b3003807a6a194ba66981de2b4811a617847e69040871c7807a006805a021944602c80ea5be40b303a80c5021c05a1c7807a02180b20fa807f01f80d102cc086006805a1c7807a02c91ae034c0ea03740b32ed807f03a807d021c05a006800e17f871e01e944602c876a0418116021930e02087a203688ca4cf40832fd842a020408703a81de02194b62b580d102cc01a511800e2e3805a17f871e01e877e1c8811a04780b203982d600086fa6669a6e6158ed22b88ff257e902e0c39016076837d047c0ea00c8ad63df80d252d411b17f871e1df8bae0068b8e28981aa5aa8d7e2d58b5a8b3915a15c83261229375044c812596410f0049745042c99267f4093024899202d41071da85fe1c7807a06a880235f947e15c87a21ca8b0502cc0b2544408758281de551406f0299a41003c1d200383ce1c785f641b8065003c71e01e801a021806e52883ee0aa800e40d8103016810203a975a5309b7d040c05a59b80ea582406f021801a040806e51199f9040c01a5118086463807a0218102713801a0419b7e6a1952a530a3820aa902e6a4901646493664d38bbd041c07a021800e0ee8059003c00e69b4103284966d03fd60e4a280e31c3837653a40870069446021801a51180fe46980fe01e805a26480e103fcfc601e805a264800d039c0e658040fb18e82be2f840eb1be8001039d65a55695de1879655038d22269c40df69d9a6d036d35a4d787a102cd4b2545948650f861e52740ab03999f9021c06e43f407b07485f600683be2e3943202a80660ae80da01e86b602c9b826df99fa5d08efe037876a0f6843a3fc82aa40b903a405924e4d9a1de0bd80866b08aba03a87be6ca40df02a9b826df8efe67e8b8e50c82ba01987120f687463b68ff240b903a40590be49393661a380863d19ac21839b2a36789c61fb894d02ccb8e50c80aa0ae80b20048ad603780e211f83d9038c22e6c340db0068b8e50c80aa0ae85f60ef805a03880e6036876a0f6843a0aa80fe3d8974a03e965d03fd74659680fb3fca1f61e040db02a85f60ef8b8e50c82ba03880e60ca871203640e76808f6267f40db0f6835a00080da3d8974a59782de1cf8ff22b8902e40590be152a1dd036c3da5d196ba3fc902e40e916e42f924e03640e33df8f722b4801202d80de6c5847e19c40ab2e387524a0a33a4eb82c602a40df2078719036db860199b7e67f8ed200083da08e868e1a4860e19586e61428efa3c68f463678596394816284e40d752988d261040d36169a3e11f99a1032c0ca5d88f765d440cb3e08f6a5d540c73df9701004d3163df801102fc5d21af400f02f8f7e00340bf1ce9a8501bc88a3e0806d01fcbb669d807e6a140b701a8f7e02cc06a3da9a1502bca1a27d40ab2a58ee2031406b01a9a19024cee60eb40873b6874234c408335e922d011c99e011407f3da9a8901dc89a225406f3e19a1101acf72684405f4d39b0d015d9b2676896667140472da81661af40370c683d652340333df9609003cf8669f400b059812d001d6d609d913645181b245a903a29f40030018466001846e00c800a001800e0368406000803604e8472016801a10f84523978c0a30388f2576804601583220b195a5011c0260258b1d00dc0360028006003800226ea2360ef841900dc032002800e001800201189ba0938035011c0da156a23605385fa08089d600dc47210f8e5d00cc032001800e03680361f180021148cbe10f90ea57340370038032091824e0818002458800a00180da11c801a011845228d8cbe0648b0201a908617ca03e2b687328484033002800e001800226ea236019843e52a400f003846e001400f003846600140170ca86e9003c00e001840600080324588036005805e01f83da02b80aa23c895e006876a1e8839631c8c6e20e8a0500dc00200c916200380063478cb601b8e2e38c80aa017816e00d8452038819221c922620a94ca02194d101bc0de02a88f201b8d861fd8c72508948900cc00e001840600080e6020895e0ae80de01794aa2eb801601d872a34a833a1378e5e35e8d7e00c80421e89d7a5748452) (ReplayFast.packedGroup 6 0x14384ea7c881c276441a77d9850213d9d960709f25068cbfa87440e30ca8f161d492822f686ea4eb804203841770df8382025813100cc032001407701d800504fc1560014113081836e1eb91b9023c08e70a9c461479c35023c08e143852a71d408f725851671b402355b8101007c77604a801e05d880e006401f04f808e008801e18c81762cd8b562d6811250d8e76065818224195ae27b89be0d181d207d83b60ae411305d834655b811229d419f1c5816d031c31e03183dd065c4e21c1407f138807d001c0060984193138a365061c4e247f40cf13880cd01dc4e201d41831388aa505fc4e20a741771388aa905cc4e22ac416f138911105ac4e256141671388675048c4e2048415b138828d055c4e23aa41531388cf9053c4e2255414b13885b9051c4e24ca413f1389fb104ec4e255040a313880a104dc4e23594133138953904bc4e25f7412b138a089049c4e2893411f138a2b5046c4e28864117138a279044c4e21b2410f1388d91042c4e2365410713884d9040c4e2135403f13886e100dc1d204096526dd8006098803e1c0800250e87165cf9a6a00d989d040c03e0409b7600182621c08001040c00609886f21c5803e69a8612627872612a86a643490be594915e6dc40ef1bd870269f403311e8486122801a01684e21aa80021bd8702040803203b810503dc0fe1949ef21409d8903bc4e282280a22ac80ee9178eee141a15100cc4e21aa80021c086f6478851a13a851e2e380322ba9a2e041a08a028a1da0428ac603da10220a9d21042de363bb9e31041c6aa69c807e051808a0779705040c4e21aa800201686f61c09a8503fc0fe77984ea77440ff146850282d40ef03d80ee85040f713a851e84140ef141a0c503ac36a56340570159fd27cb85167e440e72049425038c00652a8dba135400b00287a1037c00a0a540bf02f8019036d10a8a940b700197c902ac0b602a40d73058bfa0018d95034cc6e4a340c706181a600286ae87840bf2e2816229a40b31729c624739bd502bc716153409305583dd01ec07a2e740875318019020c77620c407370f9c422d740530d58399013c7760e6404b29a801900ec04a00e804e25c89866be404f01c804b266804a260898a537404b26694da26b9ae500edb260ad899e6ba402b01680060988c2610284021018c02103803a013808200a86c612d80521a1865e3ac9de2824402b00e802a3098c020068eb201283720d98a65020c76200a40531028402101840e1b184b61a1a01280384ee769404f074814a4cf404b00a8006098840a100840e1a784fa21f86620d98a8500ec77200acc26100804e00a8c02103805a00e804a1de91ae0b3808500ec006098805a102840e00e86de00087021bd936d00ec05a0148082102840200182628b08ae63008c1e3658c26304803a00087021bd93d64db819a1d3926656a91ea4ac81b6175881e7904083014805a001826200087021bd93d64db87525008f7618193e9014c766012c0060988c1e10284023008ae6362829a365403f02b81d2658402f1bd8001002c0b24fd800a20d80b23068c2230a8c0e2ff92064fb80b203b802e1e58c1a308805230a87920128bfe00f867a4f7800609896fe5ca8bd22b4932e49a80824e58d9625794aa2da816606c915202f809102cc0ee00b87963068c220148c2a1e4804a2ff803e02c8f7e3de86b24f1867a00182625bf972a2f4925e4cb938e36594aa0598d564d7915203140b30028c1a3088c2a3038bfe02c93e620d920502cc00609880ee00b87963068c220148c2a1e4804a2ff803e02c93ce3da93fe5bf972a2f492624cb939236594aa0598d56454936a031ddde12a879902cc00a59f80ed002c1d200182623088bfe3ab80ee1e3802e1e58c1a0148c2a1e4804a303803e481800a03493f64fb93c219e8f7203196fe44c8bd206b8d964e5926a4e194aa059879e454921602c8091034c00609880ee1e3802e1e58c1a1e4804a2ff8f7e3da93ba4f993fe5bf91325ca92624e081ae4e48d960599275002cc0e30a8c222ff8c1a48180ee1e587924f393b24f780f64f1867a5bf91325ca857a497937e4e3896200240c703b87925ca940502cce4e15e4093001826200b8bfe89e84f9017c05e2f140873af864d020d3de2679395018c0627f49f6e2ca9f9101fc09a2aa844e531407b01e852a1499da101edd8e14c9f4101ac77203c405f06e84ea2ad4057015850e14a9fa5015df261479f4100cd1e20b4400f0b0892211540071c7800e17f80060f3906e00c8196078947e0be801900cc71e00385fe00183ce41b831e4d08bb201e801a01681d22e380ba4ef837e11181a20aa82c600c8056044877e07f90de0179b7e67f9b864f58ece45786ae0cf90be07992421cd9b2d017c06a2b582da43582fe403901642d919a457805d015c3ce41b81d201f805900cc71e001800e17f83ce0cc4007003808252882aa17f871e065947e0f8a2da01e80060068f060b1803204390de01680566df93de03899fd)) (q (ReplayFast.packedGroup 6 0x805600e829a003804a1da80de00588fa0d48f1a02f8039012c00200180761d9804901dc60600a40570008006016877a015402f6df881e5d640030018002029802e0268bf602d807500bc76a00b40a7074802e02880b1000c02e0fe8001028c1d21d4800d00bc1d200b800100cc81e032402f00c8006028802e1a840a30508112040400311e8001007c01e049408f007808d010c01e010409f00780d9005c01e005409700788c1024c01e063408b00783dd021c01e0f2408300786ed01ec01e292406f0079139017c01e44b405b0078aed013c01e0e14047007808900ac01e1df40030038002006c01e1da892e0634003007802e001800e00a800201687020ef86321df83e203d82aa04a801a039801202a82ba0c196ba2ae82fe40394be0f6402f0018632047801a2e3831229a81a2045402b00186322f692822a58ee287489ca006400f0078006003800200a98f61bf996900ac7021bd9a71003c00e001805a1c08061003c01e0038006571802e583400f016801e000801e00a80061bd804600e800e02883e202994b9003c01e00e80061bd800e52e80a601b804e017400f007803a00183e2066804e003406f00786f6029804e021800e26189ae26988de6949a2e02080ed013c01e3ce809205a404700186f600a838e00c804e01e83e252e804601b407b007807a001404700186f652e85d22b580e20114033007803100ac01e00c801e00a8006027809600b96c5013c01e0f28aee023912e0134097001802a025409f0019706025c3ce007807b01e816e0de402b007802a001803a2e4809e64097062ec83ce0c780ba031875602580a20f080fa1b09572401409f007800600b8059025c01e00e8b922ec83ce0c783c28a9408700780a200388f206c408338d838901fc01e26e88f22bb4077007805d01ac01e00340530078c6e04a805226e90ee0308d2a042806a01f807602086d200780d24ce8e7a8a04083007812a01489ba34a8c6e2e4810901fc01e04a805204d89b901ac01e04a805226e8d2a31b810a01a88ce29580c243ba3ba033406b34a8c6e04281022968a56048405304a91620d4804b0078b09009c01e00983ca1de801e01e8027007806a050860644b808e009817e04c4027007860601a8096036801e0508026014877e025809e0d8804901ac01e1818aed018c01e00040570078379014c6ce1928c16041404f03f8055007c052013800604e87720078061013c00601a83661dd87720138a7501ac7761dc804e29d805201f8019014c01a00180861dd8b8e013806a0d38772020910a0148a6501ac77601a40870d583661dc804e03c800501ac04e01a406300e82a200640531ff8061013c0061dc80ae067804e1c5956e117404f1c58172014804d004c012514404f1dd804e18c810e021413f00e88f22e08bcd002cd7600240e31c086f6038412744b808e05f4123050a305044cbf6054410f2e496f624440ff050812605381f103dd5e68a0409b0268071038d85e52e81b65c140c3030815e146852670a40d754c8f4207482b902cc606019403b03d800604d871602c803a1de87660228292065a1d102cc0f600180b21c58135030c0c205740b303d8d2a00e8006016801a2e380d6043810a05881d231d8c5e553a1d2038818e1da80b1038c13600140b300188c202e80e202c800202a8f2e1958f8a0bc40f700e813e04489ba048800604a955205680fe05180f60559d8503dc006044803a04f89ba048812a554815a14680f6016415b04f811200e89ba048800604a808a0fa8001051c13e044803a26e8122001812a02283ea05184ea0004147051813e044803a26e81225549de600e8006044813e26e812204a81467629dea055c652016414704f803a001811226e812204a808a0fa85020004123044803a04f89ba048800504fc112001813e0078123048801904fc03a04480061dd80f1044c006181810d037c77a1dd89b9030dbba1439bb102cc1aa00140730458005010c69a3888b7500ec00601c803a182810d00ec03a22f804100ec006061813e01c877a1dc876617481c22a38b262ec8ba62a88b3e2d08baa0008176425803a0058e363918e4a01680b221e86f6612984e61594664268ace0114043001804205180721de87721d981c203080960d2836a037955e064a2a6043810a38d8e4a31b823e48f8002016870204481ae19a9e3d030c0721de87721d9916203080721dc80060658042070815a016864a193413f124807307480720d48366001800245881a501cc0723ce832a1c58d2a001810a31b813d036c64e016407307080720d78342036813f5698019036c0720d08362001835e22f913a8a9815501cc00601c81c22c2834e0dc87fe036813d01cc0720dc8a660064073568801900ecbaa2d08b3a2e9803a2bd9c8e01c84f6719406331b81628ee86c2065405f0178061044c1121eb944106cdf7a7f284f67ce41af7e284f67d241ab2308eee2c5404301080262a040a307080a2022405f01781a7069851a) (ReplayFast.packedGroup 3 0x21803a0028b9201382aa01480963cb803600b80e60048ae220782d68779b864039a921d283d900dc1d20008026018877a0018086003832a00e8b9201380520258f2e005840a00c876a00280d5009c02600cc1d2003801600180661d4a33a88192823b8a40204b4027074800e0ca8016000800600c8026008c02205080920118b8e7a34023008800500cc03a4588089005c002001805600c8036015803a2e480320018016060800e0ca867e0208f16019403704f806900cc00201580161de80de00e88de23f800601b88be01f83ea0f3834207c800e0598f16010803200d4017))))) (q (q (ReplayFast.packedGroup 2 0x52811a1b380ea0274013000800a06281d2003953e18287b600e80721228add002c00201e81d2006800d000c01600281420098362000877a001801200e808e017803d004c0160029162005800a0508026000877a0078005002c1d200080260188032003832a0f3876a1de80161028006) (ReplayFast.packedGroup 1 0x860200181d200083e200a80a2019400700083e2074800e1ed803a001860a01e800a05e8012016808e0178022)) (ReplayFast.packedGroup 0 0x0)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z88:=m.sepC 2 (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z146:=zu 3 0 [2,7,11] (by decide)
  have Z148:=zu 3 0 [2,7,35] (by decide)
  have Z150:=zu 3 0 [2,11,35] (by decide)
  have Z152:=zu 3 0 [1,7,11] (by decide)
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z218:=zl 4 0 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z251:=zu 5 0 [4,7,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z270:=zl 5 0 [4,7,1,21,37] (by decide)
  have Z271:=zl 5 0 [4,7,13,21,37] (by decide)
  have Z272:=zl 5 0 [4,1,13,21,37] (by decide)
  have Z273:=zl 5 0 [7,1,13,21,37] (by decide)
  have Z275:=zu 5 1 [4,7,13] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z281:=zu 5 1 [4,13,21] (by decide)
  have Z282:=zu 5 1 [4,13,37] (by decide)
  have Z284:=zu 5 1 [7,1,13] (by decide)
  have Z285:=zu 5 1 [7,1,21] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z287:=zu 5 1 [7,13,21] (by decide)
  have Z288:=zu 5 1 [7,13,37] (by decide)
  have Z289:=zu 5 1 [7,21,37] (by decide)
  have Z290:=zu 5 1 [1,13,21] (by decide)
  have Z291:=zu 5 1 [1,13,37] (by decide)
  have Z293:=zu 5 1 [13,21,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z314:=zu 6 0 [4,14,22] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z356:=zu 7 0 [6,5,23] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z359:=zu 7 0 [6,3,23] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z363:=zu 7 0 [6,23,39] (by decide)
  have Z365:=zu 7 0 [5,3,23] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z369:=zu 7 0 [5,23,39] (by decide)
  have Z372:=zu 7 0 [3,23,39] (by decide)
  have Z375:=zl 7 0 [6,5,3,15,39] (by decide)
  have Z377:=zl 7 0 [6,5,15,23,39] (by decide)
  have Z378:=zl 7 0 [6,3,15,23,39] (by decide)
  have Z379:=zl 7 0 [5,3,15,23,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z381:=zu 7 1 [6,5,15] (by decide)
  have Z382:=zu 7 1 [6,5,23] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z384:=zu 7 1 [6,3,15] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z389:=zu 7 1 [6,23,39] (by decide)
  have Z390:=zu 7 1 [5,3,15] (by decide)
  have Z391:=zu 7 1 [5,3,23] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z394:=zu 7 1 [5,15,39] (by decide)
  have Z395:=zu 7 1 [5,23,39] (by decide)
  have Z397:=zu 7 1 [3,15,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z429:=zl 8 0 [9,10,12,24,40] (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z463:=zu 9 0 [8,11,41] (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z474:=zu 9 0 [11,1,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z479:=zu 9 0 [1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z492:=zu 9 1 [8,13,41] (by decide)
  have Z503:=zu 9 1 [13,1,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z567:=zu 11 0 [10,9,3] (by decide)
  have Z586:=zl 11 0 [10,9,15,3,27] (by decide)
  have Z587:=zl 11 0 [10,9,15,3,43] (by decide)
  have Z588:=zl 11 0 [10,9,15,27,43] (by decide)
  have Z589:=zl 11 0 [10,9,3,27,43] (by decide)
  have Z590:=zl 11 0 [10,15,3,27,43] (by decide)
  have Z591:=zl 11 0 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z648:=zu 12 1 [13,14,44] (by decide)
  have Z651:=zu 12 1 [13,8,44] (by decide)
  have Z653:=zu 12 1 [13,4,44] (by decide)
  have Z654:=zu 12 1 [13,28,44] (by decide)
  have Z699:=zu 13 1 [12,15,5] (by decide)
  have Z700:=zu 13 1 [12,15,29] (by decide)
  have Z702:=zu 13 1 [12,9,5] (by decide)
  have Z705:=zu 13 1 [12,5,29] (by decide)
  have Z708:=zu 13 1 [15,9,5] (by decide)
  have Z709:=zu 13 1 [15,9,29] (by decide)
  have Z710:=zu 13 1 [15,9,45] (by decide)
  have Z711:=zu 13 1 [15,5,29] (by decide)
  have Z712:=zu 13 1 [15,5,45] (by decide)
  have Z714:=zu 13 1 [9,5,29] (by decide)
  have Z715:=zu 13 1 [9,5,45] (by decide)
  have Z716:=zu 13 1 [9,29,45] (by decide)
  have Z717:=zu 13 1 [5,29,45] (by decide)
  have Z718:=zl 13 1 [12,15,9,5,29] (by decide)
  have Z719:=zl 13 1 [12,15,9,5,45] (by decide)
  have Z720:=zl 13 1 [12,15,9,29,45] (by decide)
  have Z721:=zl 13 1 [12,15,5,29,45] (by decide)
  have Z722:=zl 13 1 [12,9,5,29,45] (by decide)
  have Z723:=zl 13 1 [15,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z746:=zl 14 0 [15,12,10,6,46] (by decide)
  have Z747:=zl 14 0 [15,12,10,30,46] (by decide)
  have Z748:=zl 14 0 [15,12,6,30,46] (by decide)
  have Z749:=zl 14 0 [15,10,6,30,46] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z752:=zu 14 1 [15,12,6] (by decide)
  have Z758:=zu 14 1 [15,6,30] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z805:=zu 15 1 [14,13,7] (by decide)
  have Z806:=zu 15 1 [14,13,31] (by decide)
  have Z807:=zu 15 1 [14,13,47] (by decide)
  have Z811:=zu 15 1 [14,7,31] (by decide)
  have Z812:=zu 15 1 [14,7,47] (by decide)
  have Z813:=zu 15 1 [14,31,47] (by decide)
  have Z817:=zu 15 1 [13,7,31] (by decide)
  have Z818:=zu 15 1 [13,7,47] (by decide)
  have Z819:=zu 15 1 [13,31,47] (by decide)
  have Z823:=zu 15 1 [7,31,47] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z904:=zl 17 0 [16,19,21,25,1] (by decide)
  have Z905:=zl 17 0 [16,19,21,25,49] (by decide)
  have Z906:=zl 17 0 [16,19,21,1,49] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z921:=zu 17 1 [19,21,1] (by decide)
  have Z922:=zu 17 1 [19,21,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z954:=zu 18 0 [22,26,50] (by decide)
  have Z956:=zu 18 0 [26,2,50] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1020:=zu 19 1 [18,23,27] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1026:=zu 19 1 [17,23,27] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1032:=zu 19 1 [23,27,3] (by decide)
  have Z1033:=zu 19 1 [23,27,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1045:=zu 20 0 [21,22,4] (by decide)
  have Z1051:=zu 20 0 [21,28,52] (by decide)
  have Z1056:=zu 20 0 [22,28,4] (by decide)
  have Z1063:=zl 20 0 [21,22,16,28,4] (by decide)
  have Z1064:=zl 20 0 [21,22,16,28,52] (by decide)
  have Z1065:=zl 20 0 [21,22,16,4,52] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1076:=zu 20 1 [21,28,4] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1095:=m.sepC 21 (by decide)
  have Z1096:=zu 21 0 [20,23,17] (by decide)
  have Z1097:=zu 21 0 [20,23,29] (by decide)
  have Z1098:=zu 21 0 [20,23,5] (by decide)
  have Z1099:=zu 21 0 [20,23,53] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1106:=zu 21 0 [23,17,29] (by decide)
  have Z1107:=zu 21 0 [23,17,5] (by decide)
  have Z1108:=zu 21 0 [23,17,53] (by decide)
  have Z1109:=zu 21 0 [23,29,5] (by decide)
  have Z1110:=zu 21 0 [23,29,53] (by decide)
  have Z1111:=zu 21 0 [23,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1124:=zu 21 1 [20,23,5] (by decide)
  have Z1125:=zu 21 1 [20,23,53] (by decide)
  have Z1126:=zu 21 1 [20,17,29] (by decide)
  have Z1127:=zu 21 1 [20,17,5] (by decide)
  have Z1128:=zu 21 1 [20,17,53] (by decide)
  have Z1129:=zu 21 1 [20,29,5] (by decide)
  have Z1130:=zu 21 1 [20,29,53] (by decide)
  have Z1131:=zu 21 1 [20,5,53] (by decide)
  have Z1137:=zu 21 1 [23,5,53] (by decide)
  have Z1138:=zu 21 1 [17,29,5] (by decide)
  have Z1139:=zu 21 1 [17,29,53] (by decide)
  have Z1140:=zu 21 1 [17,5,53] (by decide)
  have Z1141:=zu 21 1 [29,5,53] (by decide)
  have Z1142:=zl 21 1 [20,23,17,29,5] (by decide)
  have Z1143:=zl 21 1 [20,23,17,29,53] (by decide)
  have Z1145:=zl 21 1 [20,23,29,5,53] (by decide)
  have Z1146:=zl 21 1 [20,17,29,5,53] (by decide)
  have Z1147:=zl 21 1 [23,17,29,5,53] (by decide)
  have Z1149:=zu 22 0 [23,20,18] (by decide)
  have Z1150:=zu 22 0 [23,20,30] (by decide)
  have Z1151:=zu 22 0 [23,20,6] (by decide)
  have Z1152:=zu 22 0 [23,20,54] (by decide)
  have Z1153:=zu 22 0 [23,18,30] (by decide)
  have Z1154:=zu 22 0 [23,18,6] (by decide)
  have Z1155:=zu 22 0 [23,18,54] (by decide)
  have Z1156:=zu 22 0 [23,30,6] (by decide)
  have Z1157:=zu 22 0 [23,30,54] (by decide)
  have Z1158:=zu 22 0 [23,6,54] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1201:=m.sepC 23 (by decide)
  have Z1204:=zu 23 0 [22,21,7] (by decide)
  have Z1205:=zu 23 0 [22,21,55] (by decide)
  have Z1211:=zu 23 0 [22,7,55] (by decide)
  have Z1217:=zu 23 0 [21,7,55] (by decide)
  have Z1223:=zl 23 0 [22,21,19,31,55] (by decide)
  have Z1224:=zl 23 0 [22,21,19,7,55] (by decide)
  have Z1226:=zl 23 0 [22,19,31,7,55] (by decide)
  have Z1227:=zl 23 0 [21,19,31,7,55] (by decide)
  have Z1238:=zu 23 1 [21,19,31] (by decide)
  have Z1241:=zu 23 1 [21,31,7] (by decide)
  have Z1242:=zu 23 1 [21,31,55] (by decide)
  have Z1244:=zu 23 1 [19,31,7] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1247:=zu 23 1 [31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1258:=zu 24 0 [25,26,56] (by decide)
  have Z1261:=zu 24 0 [25,28,56] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1270:=zu 24 0 [26,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1279:=zl 24 0 [25,28,16,8,56] (by decide)
  have Z1280:=zl 24 0 [26,28,16,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1331:=zl 25 0 [24,27,17,9,57] (by decide)
  have Z1333:=zl 25 0 [27,29,17,9,57] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1466:=m.sepC 28 (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1494:=zu 28 1 [29,30,20] (by decide)
  have Z1496:=zu 28 1 [29,30,60] (by decide)
  have Z1497:=zu 28 1 [29,24,20] (by decide)
  have Z1499:=zu 28 1 [29,24,60] (by decide)
  have Z1500:=zu 28 1 [29,20,12] (by decide)
  have Z1503:=zu 28 1 [30,24,20] (by decide)
  have Z1506:=zu 28 1 [30,20,12] (by decide)
  have Z1507:=zu 28 1 [30,20,60] (by decide)
  have Z1510:=zu 28 1 [24,20,60] (by decide)
  have Z1513:=zl 28 1 [29,30,24,20,12] (by decide)
  have Z1514:=zl 28 1 [29,30,24,20,60] (by decide)
  have Z1515:=zl 28 1 [29,30,24,12,60] (by decide)
  have Z1516:=zl 28 1 [29,30,20,12,60] (by decide)
  have Z1517:=zl 28 1 [29,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1540:=zl 29 0 [28,31,25,21,13] (by decide)
  have Z1541:=zl 29 0 [28,31,25,21,61] (by decide)
  have Z1543:=zl 29 0 [28,31,21,13,61] (by decide)
  have Z1547:=zu 29 1 [28,31,21] (by decide)
  have Z1548:=zu 29 1 [28,31,13] (by decide)
  have Z1553:=zu 29 1 [28,21,13] (by decide)
  have Z1559:=zu 29 1 [31,21,13] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1601:=zu 30 1 [31,28,14] (by decide)
  have Z1602:=zu 30 1 [31,28,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1614:=zu 30 1 [28,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1656:=zu 31 1 [30,27,23] (by decide)
  have Z1657:=zu 31 1 [30,27,15] (by decide)
  have Z1659:=zu 31 1 [30,23,15] (by decide)
  have Z1662:=zu 31 1 [29,27,23] (by decide)
  have Z1663:=zu 31 1 [29,27,15] (by decide)
  have Z1668:=zu 31 1 [27,23,15] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1678:=m.sepC 32 (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1748:=zu 33 0 [37,41,49] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1807:=zl 34 0 [35,32,38,50,2] (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1841:=zu 35 0 [34,33,3] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1844:=zu 35 0 [34,39,3] (by decide)
  have Z1847:=zu 35 0 [34,51,3] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1870:=zu 35 1 [34,39,3] (by decide)
  have Z1874:=zu 35 1 [33,39,43] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1881:=zu 35 1 [39,43,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2025:=zu 38 1 [39,36,54] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2072:=zl 39 0 [38,37,35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2077:=zu 39 1 [38,37,47] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2083:=zu 39 1 [38,47,55] (by decide)
  have Z2084:=zu 39 1 [38,47,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2086:=zu 39 1 [37,35,47] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2089:=zu 39 1 [37,47,55] (by decide)
  have Z2090:=zu 39 1 [37,47,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2092:=zu 39 1 [35,47,55] (by decide)
  have Z2093:=zu 39 1 [35,47,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2095:=zu 39 1 [47,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2179:=zl 41 0 [40,43,33,57,9] (by decide)
  have Z2197:=zu 41 1 [43,57,9] (by decide)
  have Z2198:=zu 41 1 [45,33,57] (by decide)
  have Z2200:=zu 41 1 [45,57,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2359:=zu 45 1 [44,47,13] (by decide)
  have Z2362:=zu 45 1 [44,41,13] (by decide)
  have Z2364:=zu 45 1 [44,37,13] (by decide)
  have Z2435:=m.sepC 47 (by decide)
  have Z2457:=zl 47 0 [46,45,43,39,15] (by decide)
  have Z2479:=zu 47 1 [43,39,15] (by decide)
  have Z2482:=zl 47 1 [46,45,43,39,63] (by decide)
  have Z2483:=zl 47 1 [46,45,43,39,15] (by decide)
  have Z2484:=zl 47 1 [46,45,43,63,15] (by decide)
  have Z2485:=zl 47 1 [46,45,39,63,15] (by decide)
  have Z2486:=zl 47 1 [46,43,39,63,15] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2574:=zl 49 1 [51,53,57,33,17] (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2636:=zu 51 0 [50,59,35] (by decide)
  have Z2642:=zu 51 0 [49,59,35] (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2753:=zu 53 0 [49,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2756:=zl 53 0 [52,55,49,61,21] (by decide)
  have Z2757:=zl 53 0 [52,55,49,37,21] (by decide)
  have Z2759:=zl 53 0 [52,49,61,37,21] (by decide)
  have Z2760:=zl 53 0 [55,49,61,37,21] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2764:=zu 53 1 [52,55,21] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2773:=zu 53 1 [55,49,21] (by decide)
  have Z2776:=zu 53 1 [55,37,21] (by decide)
  have Z2779:=zu 53 1 [49,37,21] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2844:=zu 55 0 [54,53,23] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2847:=zu 55 0 [54,51,23] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2849:=zu 55 0 [54,63,23] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2853:=zu 55 0 [53,51,23] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2855:=zu 55 0 [53,63,23] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2858:=zu 55 0 [51,63,23] (by decide)
  have Z2860:=zu 55 0 [63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2872:=zu 55 1 [54,51,39] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2878:=zu 55 1 [53,51,39] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2888:=zl 55 1 [54,53,51,63,23] (by decide)
  have Z2889:=zl 55 1 [54,53,51,39,23] (by decide)
  have Z2890:=zl 55 1 [54,53,63,39,23] (by decide)
  have Z2891:=zl 55 1 [54,51,63,39,23] (by decide)
  have Z2892:=zl 55 1 [53,51,63,39,23] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2916:=zl 56 0 [57,58,60,40,24] (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2953:=zu 57 0 [56,61,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2970:=zl 57 0 [56,59,49,41,25] (by decide)
  have Z2971:=zl 57 0 [56,61,49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z2999:=m.sepC 58 (by decide)
  have Z3047:=zl 58 1 [59,56,62,50,26] (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3064:=zu 59 0 [57,63,43] (by decide)
  have Z3076:=zl 59 0 [58,57,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3162:=zu 61 0 [60,63,29] (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3174:=zu 61 0 [63,45,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3267:=zu 63 0 [62,61,47] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3270:=zu 63 0 [62,59,47] (by decide)
  have Z3272:=zu 63 0 [62,55,47] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3276:=zu 63 0 [61,59,47] (by decide)
  have Z3278:=zu 63 0 [61,55,47] (by decide)
  have Z3281:=zu 63 0 [59,55,47] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3325:=zb 0 4 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3327:=zb 0 5 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3339:=m.conC 11 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3353:=zb 3 2 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3363:=zb 4 1 (by decide)
  have Z3366:=zb 4 3 (by decide)
  have Z3372:=zb 5 0 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3380:=zb 5 5 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3392:=zb 7 0 (by decide)
  have Z3394:=zb 7 2 (by decide)
  have Z3395:=zb 7 3 (by decide)
  have Z3399:=zb 7 5 (by decide)
  have Z3401:=zb 8 0 (by decide)
  have Z3403:=zb 8 1 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3415:=zb 9 2 (by decide)
  intro h16 h64 h78 h84 h87 h90 h92 h96 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u14 := (R u78 (m.sepC 13 (by decide)) 78)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u91 := (R u96 (R u92 (R u84 (zu 27 1 [26,31,19] (by decide)) 84) 92) 96)
  have u76 := (R u96 (R u92 (R u84 (zu 27 1 [31,19,11] (by decide)) 84) 92) 96)
  have u124 := (R u96 (R u92 (R u84 (zu 27 1 [31,19,59] (by decide)) 84) 92) 96)
  have u32 := (R u96 (m.sepC 31 (by decide)) 96)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have u128 := (R u64 (m.sepC 63 (by decide)) 64)
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s28387 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 9 3 (by decide)),(R (zp false [15,51,53] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.1.2 113),(R (zp true [61,62] [16] 1 0 (by decide)) u126 126),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1833,(R (zp true [21,47,59] [] 0 0 (by decide)) u124 124),Z1833,Z1833⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [15,24] [46] 0 1 (by decide)) u16 16),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩⟩,⟨⟨(R Z164 u20 20),(zb 33 4 (by decide)),(zp false [20,33,53] [] 0 0 (by decide)),(R Z164 u20 20)⟩,⟨Z1103,(R (zp true [7,41,59] [] 0 0 (by decide)) u124 124),Z1103,Z1103⟩,⟨Z1990,(R (R (zp true [25,28,61] [] 0 0 (by decide)) u90 90) u126 126),Z1990,Z1990⟩,⟨(R Z2675 u124 124),(zp false [3,17,29] [] 0 0 (by decide)),(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z352 u87 87),(m.conC 2 (by decide)),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R u96 (R u84 Z1244 84) 96),(R (zp true [11,28,47] [] 0 0 (by decide)) u76 76),(R u96 (R u84 Z1244 84) 96),(R u96 (R u84 Z1244 84) 96)⟩,⟨Z2096,(R (zp true [26,47,62] [] 0 0 (by decide)) u91 91),Z2096,Z2096⟩,⟨Z2847,(zp false [5,24,57] [] 0 0 (by decide)),Z2847,Z2847⟩⟩,⟨⟨(R Z589 u28 28),(R (zp true [25,41] [32] 0 1 (by decide)) u90 90),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1537,(R (zp true [14,28,59] [] 0 0 (by decide)) u124 124),Z1537,Z1537⟩,⟨bk45.1.2.2.1.2.2,(R (zp true [37,47,61] [] 0 0 (by decide)) u126 126),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨bk45.2.2.2.1.1,(zp false [9,23,57] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.1,(zb 17 1 (by decide)),(zp false [17,23,30] [] 0 0 (by decide)),bk65.1.1.2.2.2.1⟩,⟨Z956,(R (zp true [7,14,61] [] 0 0 (by decide)) u126 126),Z956,Z956⟩,⟨Z1866,(R (R (R (zp true [22,26,61] [] 0 0 (by decide)) u87 87) u91 91) u126 126),Z1866,Z1866⟩,⟨bk49.1.2.1.2.1,(zp false [17,39] [46] 0 1 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(zb 38 4 (by decide)),(zp false [23,51,53] [] 0 0 (by decide)),bk65.2.2.1.1.2.2⟩,⟨Z1127,(R (R (zp true [11,14,26] [] 0 0 (by decide)) u76 76) u91 91),Z1127,Z1127⟩,⟨Z2032,(R (R (zp true [25,38,59] [] 0 0 (by decide)) u90 90) u124 124),Z2032,Z2032⟩,⟨Z2734,(zp false [3,29,30] [] 0 0 (by decide)),Z2734,Z2734⟩⟩,⟨⟨Z380,(zb 62 2 (by decide)),Z380,Z380⟩,⟨(R (R Z1304 u90 90) u91 91),(R (zp true [11,41,47] [] 0 0 (by decide)) u76 76),(R (R Z1304 u90 90) u91 91),(R (R Z1304 u90 90) u91 91)⟩,⟨Z2177,(R (zp true [28,37,61] [] 0 0 (by decide)) u126 126),Z2177,Z2177⟩,⟨Z2878,(R (zp false [6,15,23] [] 0 0 (by decide)) u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u78 Z699 78),(R (zp true [26,47] [32] 0 1 (by decide)) u91 91),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1590,(R (zp true [14,47,59] [] 0 0 (by decide)) u124 124),Z1590,Z1590⟩,⟨bk109.2.1.1.1.2,(R (zp true [38,59,62] [] 0 0 (by decide)) u124 124),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨Z3211,(R (zp false [15,17,53] [] 0 0 (by decide)) u16 16),Z3211,Z3211⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 23 1 (by decide)),(zp false [17,53,57] [] 0 0 (by decide)),bk1.1.2.1.1.2.1⟩,⟨(R u84 Z1028 84),(R (zp true [7,25,41] [] 0 0 (by decide)) u90 90),(R u84 Z1028 84),(R u84 Z1028 84)⟩,⟨Z1890,(R (R (zp true [22,38,59] [] 0 0 (by decide)) u87 87) u124 124),Z1890,Z1890⟩,⟨bk113.1.2.1.2.1,(zp false [24,57] [40] 0 0 (by decide)),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩⟩,⟨⟨(R u78 Z281 78),(zb 44 1 (by decide)),(zp false [29,30,54] [] 0 0 (by decide)),(R u78 Z281 78)⟩,⟨Z1150,(R (R (zp true [11,21,61] [] 0 0 (by decide)) u76 76) u126 126),Z1150,Z1150⟩,⟨Z2057,(R (R (zp true [25,59,62] [] 0 0 (by decide)) u90 90) u124 124),Z2057,Z2057⟩,⟨Z2779,(zp false [5,6,29] [] 0 0 (by decide)),Z2779,Z2779⟩⟩,⟨⟨Z404,(R (R (zp true [11,59] [32] 0 0 (by decide)) u76 76) u124 124),Z404,Z404⟩,⟨(R Z1333 u28 28),(zp true [14,21,47] [] 0 0 (by decide)),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨bk43.1.2.1.2.2.1,(zp true [28,55,62] [] 0 0 (by decide)),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,⟨bk113.2.2.2.2.2.1,(zp false [6,23,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.1,bk113.2.2.2.2.2.1⟩⟩,⟨⟨(R u78 Z721 78),(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),(R u78 Z721 78),(R u78 Z721 78)⟩,⟨Z1678,(R (R (zp true [21,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1678,Z1678⟩,⟨bk109.2.1.2.2.2.2,(R (zp true [47,59,62] [] 0 0 (by decide)) u124 124),bk109.2.1.2.2.2.2,bk109.2.1.2.2.2.2⟩,⟨(R u64 Z3278 64),(R (zp false [15,20,53] [] 0 0 (by decide)) u16 16),(R u64 Z3278 64),(R u64 Z3278 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.2.1,(zb 26 4 (by decide)),(zp false [20,23,39] [] 0 0 (by decide)),bk1.2.1.1.2.2.1⟩,⟨Z1065,(zp true [7,35,37] [] 0 0 (by decide)),Z1065,Z1065⟩,⟨Z1965,(R (R (zp true [22,61,62] [] 0 0 (by decide)) u87 87) u126 126),Z1965,Z1965⟩,⟨Z2626,(zp false [3,6,23] [] 0 0 (by decide)),Z2626,Z2626⟩⟩,⟨⟨Z314,(zb 51 1 (by decide)),(zp false [30,33,57] [] 0 0 (by decide)),Z314⟩,⟨Z1166,(R (R (R (zp true [11,25,59] [] 0 0 (by decide)) u76 76) u90 90) u124 124),Z1166,Z1166⟩,⟨Z2079,(R (R (zp true [26,37,59] [] 0 0 (by decide)) u91 91) u124 124),Z2079,Z2079⟩,⟨Z2818,(zp false [5,17,53] [] 0 0 (by decide)),Z2818,Z2818⟩⟩,⟨⟨(R Z484 u14 14),(zp true [21,47] [16] 1 0 (by decide)),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1497,(R (R (zp true [14,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1497,Z1497⟩,⟨bk43.2.1.2.1.2.1,(R (zp true [35,47,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨(R (R (R Z2998 u90 90) u124 124) u126 126),(R (zp false [9,15,23] [] 0 0 (by decide)) u16 16),(R (R (R Z2998 u90 90) u124 124) u126 126),(R (R (R Z2998 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z775,(R (zp true [41,61] [32] 0 1 (by decide)) u126 126),Z775,Z775⟩,⟨Z1774,(R (zp true [21,28,61] [] 0 0 (by decide)) u126 126),Z1774,Z1774⟩,⟨(R Z2482 u128 128),(zp false [5,29] [40] 1 0 (by decide)),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3359,(R (zp false [15,29,30] [] 0 0 (by decide)) u16 16),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 11 1 (by decide)),(zp false [17,18,23] [] 0 0 (by decide)),bk1.1.1.2.1.2.2⟩,⟨Z883,(R (zp true [7,11,28] [] 0 0 (by decide)) u76 76),Z883,Z883⟩,⟨Z1841,(R (zp true [21,55,61] [] 0 0 (by decide)) u126 126),Z1841,Z1841⟩,⟨bk113.1.1.2.1.1,(R (zp false [15,33] [40] 0 0 (by decide)) u16 16),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩⟩,⟨⟨(R u84 Z179 84),(zb 34 5 (by decide)),(zp false [23,24,30] [] 0 0 (by decide)),(R u84 Z179 84)⟩,⟨Z1107,(R (zp true [7,47,59] [] 0 0 (by decide)) u124 124),Z1107,Z1107⟩,⟨Z1994,(R (zp true [25,35,55] [] 0 0 (by decide)) u90 90),Z1994,Z1994⟩,⟨bk49.2.1.2.2.2.2,(zp false [3,20,23] [] 0 0 (by decide)),bk49.2.1.2.2.2.2,bk49.2.1.2.2.2.2⟩⟩,⟨⟨Z357,(m.conC 8 (by decide)),Z357,Z357⟩,⟨Z1255,(R (zp true [11,28,62] [] 0 0 (by decide)) u76 76),Z1255,Z1255⟩,⟨Z2100,(R (R (R (zp true [26,59,61] [] 0 0 (by decide)) u91 91) u124 124) u126 126),Z2100,Z2100⟩,⟨Z2852,(zp false [5,29,51] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨bk45.1.1.2.1.1,(R (zp true [25,47] [32] 0 1 (by decide)) u90 90),bk45.1.1.2.1.1,bk45.1.1.2.1.1⟩,⟨(R u96 Z1547 96),(R (zp true [14,37,59] [] 0 0 (by decide)) u124 124),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨bk45.1.2.1.2.2.2,(R (zp true [37,59,62] [] 0 0 (by decide)) u124 124),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,⟨bk109.2.2.2.2.2.1,(zp false [9,29,39] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 17 5 (by decide)),(zp false [17,23,57] [] 0 0 (by decide)),bk65.1.2.1.1.1⟩,⟨(R (R Z988 u87 87) u91 91),(zp true [7,21,47] [] 0 0 (by decide)),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,⟨Z1876,(R (zp true [22,28,38] [] 0 0 (by decide)) u87 87),Z1876,Z1876⟩,⟨bk49.1.2.2.2.2.2,(zp false [18,29] [40] 1 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩⟩,⟨⟨bk65.2.2.2.1.1,(zb 41 1 (by decide)),(zp false [23,53,57] [] 0 0 (by decide)),bk65.2.2.2.1.1⟩,⟨Z1131,(R (zp true [11,14,38] [] 0 0 (by decide)) u76 76),Z1131,Z1131⟩,⟨Z2044,(R (zp true [25,41,55] [] 0 0 (by decide)) u90 90),Z2044,Z2044⟩,⟨Z2753,(zp false [3,29,53] [] 0 0 (by decide)),Z2753,Z2753⟩⟩,⟨⟨Z384,(R (zp true [59] [16,32] 0 1 (by decide)) u124 124),Z384,Z384⟩,⟨Z1313,(R (zp true [11,47,55] [] 0 0 (by decide)) u76 76),Z1313,Z1313⟩,⟨Z2198,(R (zp true [28,38,61] [] 0 0 (by decide)) u126 126),Z2198,Z2198⟩,⟨(R Z2888 u128 128),(R (zp false [6,15,39] [] 0 0 (by decide)) u16 16),(R Z2888 u128 128),(R Z2888 u128 128)⟩⟩,⟨⟨(R u78 Z708 78),(R (R (zp true [26,61] [32] 0 1 (by decide)) u91 91) u126 126),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u96 Z1602 96),(R (zp true [14,55,61] [] 0 0 (by decide)) u126 126),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨bk109.1.2.1.2.1,(R (zp true [41,47,61] [] 0 0 (by decide)) u126 126),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3260 u128 128),(R (zp false [15,18,23] [] 0 0 (by decide)) u16 16),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 24 0 (by decide)),(zp false [18,23,57] [] 0 0 (by decide)),bk65.1.2.1.2.1.1⟩,⟨(R u92 (R u84 Z1032 84) 92),(R (R (zp true [7,25,61] [] 0 0 (by decide)) u90 90) u126 126),(R u92 (R u84 Z1032 84) 92),(R u92 (R u84 Z1032 84) 92)⟩,⟨bk109.1.1.2.1.1,(R (R (zp true [22,41,59] [] 0 0 (by decide)) u87 87) u124 124),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨bk49.2.1.2.1.2.2,(zp false [29,51] [40] 1 0 (by decide)),bk49.2.1.2.1.2.2,bk49.2.1.2.1.2.2⟩⟩,⟨⟨Z286,(zb 47 0 (by decide)),(zp false [29,33,53] [] 0 0 (by decide)),Z286⟩,⟨Z1154,(R (R (zp true [11,22,47] [] 0 0 (by decide)) u76 76) u87 87),Z1154,Z1154⟩,⟨Z2061,(R (zp true [26,28,38] [] 0 0 (by decide)) u91 91),Z2061,Z2061⟩,⟨(R Z2784 u126 126),(R (zp false [5,15,20] [] 0 0 (by decide)) u16 16),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨Z429,(R (zp true [11,62] [32] 0 1 (by decide)) u76 76),Z429,Z429⟩,⟨(R Z1385 u28 28),(R (zp true [14,22,28] [] 0 0 (by decide)) u87 87),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨bk107.1.2.2.2.1.2,(zp true [35,37,38] [] 0 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2953,(zp false [6,29,30] [] 0 0 (by decide)),Z2953,Z2953⟩⟩,⟨⟨(R Z746 u16 16),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (zp true [21,25,47] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R (zp true [55,61,62] [] 0 0 (by decide)) u126 126),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3319,(R (zp false [15,23,29] [] 0 0 (by decide)) u16 16),Z3319,Z3319⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 28 2 (by decide)),(zp false [20,24,29] [] 0 0 (by decide)),bk65.2.1.2.1.2.1⟩,⟨(R Z1090 u87 87),(R (zp true [7,35,59] [] 0 0 (by decide)) u124 124),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨Z1973,(R (R (zp true [25,26,41] [] 0 0 (by decide)) u90 90) u91 91),Z1973,Z1973⟩,⟨Z2645,(zp false [3,9,29] [] 0 0 (by decide)),Z2645,Z2645⟩⟩,⟨⟨Z328,(zb 53 0 (by decide)),Z328,Z328⟩,⟨Z1201,(R (R (zp true [11,26,37] [] 0 0 (by decide)) u76 76) u91 91),Z1201,Z1201⟩,⟨Z2084,(R (zp true [26,38,55] [] 0 0 (by decide)) u91 91),Z2084,Z2084⟩,⟨(R Z2835 u87 87),(zp false [5,20,24] [] 0 0 (by decide)),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨Z512,(R (zp true [21,61] [16] 1 0 (by decide)) u126 126),Z512,Z512⟩,⟨Z1506,(R (zp true [14,26,35] [] 0 0 (by decide)) u91 91),Z1506,Z1506⟩,⟨bk43.2.1.2.2.2.2,(R (zp true [35,55,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [9,15,53] [] 0 0 (by decide)) u16 16),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z807 78),(R (zp true [47,61] [16] 0 0 (by decide)) u126 126),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1781,(zp true [21,35,55] [] 0 0 (by decide)),Z1781,Z1781⟩,⟨(R Z2486 u128 128),(zp false [6,29] [40] 1 0 (by decide)),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3373,(R (zp false [15,29,53] [] 0 0 (by decide)) u16 16),Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 11 5 (by decide)),(zp false [17,20,29] [] 0 0 (by decide)),bk65.1.1.1.2.1⟩,⟨(R Z907 u20 20),(R (R (zp true [7,11,61] [] 0 0 (by decide)) u76 76) u126 126),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1849,(R (R (zp true [22,25,41] [] 0 0 (by decide)) u87 87) u90 90),Z1849,Z1849⟩,⟨bk113.1.2.1.1.2.2,(R (zp false [15,57] [46] 0 1 (by decide)) u16 16),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩⟩,⟨⟨Z194,(zb 35 3 (by decide)),(zp false [23,29,33] [] 0 0 (by decide)),Z194⟩,⟨Z1111,(R (zp true [7,55,61] [] 0 0 (by decide)) u126 126),Z1111,Z1111⟩,⟨Z2017,(R (zp true [25,37,41] [] 0 0 (by decide)) u90 90),Z2017,Z2017⟩,⟨bk113.2.2.1.1.2.2,(zp false [3,20,53] [] 0 0 (by decide)),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩⟩,⟨⟨Z365,(m.conC 1 (by decide)),Z365,Z365⟩,⟨Z1270,(R (zp true [11,35,62] [] 0 0 (by decide)) u76 76),Z1270,Z1270⟩,⟨(R u45 bk43.1.2.1.2.1.2 45),(zp true [28,35,47] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.2 45),(R u45 bk43.1.2.1.2.1.2 45)⟩,⟨(R u64 Z2857 64),(zp false [5,30,57] [] 0 0 (by decide)),(R u64 Z2857 64),(R u64 Z2857 64)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R (zp true [25,59] [32] 0 1 (by decide)) u90 90) u124 124),(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1572,(R (zp true [14,38,61] [] 0 0 (by decide)) u126 126),Z1572,Z1572⟩,⟨(R u45 Z2312 45),(R (zp true [38,41,61] [] 0 0 (by decide)) u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3153 u126 126),(R (zp false [15,17,20] [] 0 0 (by decide)) u16 16),(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 18 4 (by decide)),(zp false [17,24,57] [] 0 0 (by decide)),bk1.1.2.1.2.2.1⟩,⟨(R u84 Z1019 84),(R (R (zp true [7,22,26] [] 0 0 (by decide)) u87 87) u91 91),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1881,(R (zp true [22,35,47] [] 0 0 (by decide)) u87 87),Z1881,Z1881⟩,⟨bk113.1.2.2.1.2.1,(zp false [20,30] [46] 0 1 (by decide)),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩⟩,⟨⟨Z251,(zb 41 5 (by decide)),(zp false [24,29,54] [] 0 0 (by decide)),Z251⟩,⟨Z1140,(R (R (zp true [11,14,59] [] 0 0 (by decide)) u76 76) u124 124),Z1140,Z1140⟩,⟨Z2049,(R (zp true [25,47,55] [] 0 0 (by decide)) u90 90),Z2049,Z2049⟩,⟨Z2757,(zp false [3,30,57] [] 0 0 (by decide)),Z2757,Z2757⟩⟩,⟨⟨Z391,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),Z391,Z391⟩,⟨Z1317,(R (R (zp true [11,55,59] [] 0 0 (by decide)) u76 76) u124 124),Z1317,Z1317⟩,⟨Z2203,(R (zp true [28,41,61] [] 0 0 (by decide)) u126 126),Z2203,Z2203⟩,⟨(R Z2892 u128 128),(R (zp false [6,15,57] [] 0 0 (by decide)) u16 16),(R Z2892 u128 128),(R Z2892 u128 128)⟩⟩,⟨⟨(R u78 Z712 78),(zp true [28,55] [32] 0 1 (by decide)),(R u78 Z712 78),(R u78 Z712 78)⟩,⟨(R u96 (R u92 Z1652 92) 96),(R (zp true [14,61,62] [] 0 0 (by decide)) u126 126),(R u96 (R u92 Z1652 92) 96),(R u96 (R u92 Z1652 92) 96)⟩,⟨Z2329,(zp true [41,55,62] [] 0 0 (by decide)),Z2329,Z2329⟩,⟨(R u64 Z3265 64),(R (zp false [15,18,57] [] 0 0 (by decide)) u16 16),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 25 0 (by decide)),(zp false [18,29,51] [] 0 0 (by decide)),bk65.1.2.2.1.2.2⟩,⟨(R u84 Z1038 84),(R (R (zp true [7,26,59] [] 0 0 (by decide)) u91 91) u124 124),(R u84 Z1038 84),(R u84 Z1038 84)⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp true [22,47,59] [] 0 0 (by decide)) u87 87) u124 124),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨bk49.2.1.1.1.1,(zp false [29,54] [46] 0 1 (by decide)),bk49.2.1.1.1.1,bk49.2.1.1.1.1⟩⟩,⟨⟨(R u78 Z290 78),(m.conC 10 (by decide)),(zp false [29,39,53] [] 0 0 (by decide)),(R u78 Z290 78)⟩,⟨Z1158,(R (R (R (zp true [11,25,26] [] 0 0 (by decide)) u76 76) u90 90) u91 91),Z1158,Z1158⟩,⟨Z2065,(R (R (zp true [26,28,59] [] 0 0 (by decide)) u91 91) u124 124),Z2065,Z2065⟩,⟨Z2795,(R (zp false [5,15,53] [] 0 0 (by decide)) u16 16),Z2795,Z2795⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(zp true [14,41] [32] 0 1 (by decide)),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1477,(R (R (zp true [14,25,26] [] 0 0 (by decide)) u90 90) u91 91),Z1477,Z1477⟩,⟨bk107.2.1.1.1.2.2,(R (zp true [35,37,61] [] 0 0 (by decide)) u126 126),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2965,(zp false [6,29,53] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨Z750,(R (zp true [38,59] [16] 1 0 (by decide)) u124 124),Z750,Z750⟩,⟨Z1748,(R (zp true [21,26,35] [] 0 0 (by decide)) u91 91),Z1748,Z1748⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,29] [40] 1 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3326,(R (zp false [15,23,51] [] 0 0 (by decide)) u16 16),Z3326,Z3326⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 29 2 (by decide)),(zp false [20,29,30] [] 0 0 (by decide)),bk65.2.1.1.1.2.2⟩,⟨Z1095,(zp true [7,37,55] [] 0 0 (by decide)),Z1095,Z1095⟩,⟨Z1981,(R (R (R (zp true [25,26,61] [] 0 0 (by decide)) u90 90) u91 91) u126 126),Z1981,Z1981⟩,⟨(R Z2653 u20 20),(R (zp false [3,15,23] [] 0 0 (by decide)) u16 16),(R Z2653 u20 20),(R Z2653 u20 20)⟩⟩,⟨⟨Z335,(zb 54 0 (by decide)),Z335,Z335⟩,⟨Z1217,(R (R (zp true [11,26,55] [] 0 0 (by decide)) u76 76) u91 91),Z1217,Z1217⟩,⟨Z2088,(R (zp true [26,41,47] [] 0 0 (by decide)) u91 91),Z2088,Z2088⟩,⟨(R Z2839 u87 87),(zp false [5,20,57] [] 0 0 (by decide)),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨bk43.1.1.1.2.2.2,(R (zp true [22,47] [32] 0 1 (by decide)) u87 87),bk43.1.1.1.2.2.2,bk43.1.1.1.2.2.2⟩,⟨Z1514,(R (zp true [14,26,47] [] 0 0 (by decide)) u91 91),Z1514,Z1514⟩,⟨bk43.2.2.1.1.1,(R (zp true [35,61,62] [] 0 0 (by decide)) u126 126),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [9,17,24] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R u96 (R u78 Z817 78) 96),(zp true [47,62] [32] 0 1 (by decide)),(R u96 (R u78 Z817 78) 96),(R u96 (R u78 Z817 78) 96)⟩,⟨bk43.1.1.2.2.2.2,(zp true [21,38,47] [] 0 0 (by decide)),bk43.1.1.2.2.2.2,bk43.1.1.2.2.2.2⟩,⟨bk49.1.1.2.1.2.1,(R (zp false [15,17] [40] 1 0 (by decide)) u16 16),bk49.1.1.2.1.2.1,bk49.1.1.2.1.2.1⟩,⟨Z3392,(R (zp false [15,30,39] [] 0 0 (by decide)) u16 16),Z3392,Z3392⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 14 3 (by decide)),(zp false [17,20,53] [] 0 0 (by decide)),bk65.1.1.2.1.2.1⟩,⟨(R Z934 u90 90),(R (zp true [7,14,26] [] 0 0 (by decide)) u91 91),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1858,(R (R (R (zp true [22,25,61] [] 0 0 (by decide)) u87 87) u90 90) u126 126),Z1858,Z1858⟩,⟨Z2522,(zp false [17,24] [46] 0 1 (by decide)),Z2522,Z2522⟩⟩,⟨⟨bk1.2.2.2.1.1,(zb 38 0 (by decide)),(zp false [23,29,54] [] 0 0 (by decide)),bk1.2.2.2.1.1⟩,⟨Z1115,(R (zp true [7,61,62] [] 0 0 (by decide)) u126 126),Z1115,Z1115⟩,⟨Z2022,(R (R (zp true [25,37,61] [] 0 0 (by decide)) u90 90) u126 126),Z2022,Z2022⟩,⟨bk113.2.2.1.2.2.2,(zp false [3,23,57] [] 0 0 (by decide)),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩⟩,⟨⟨(R Z375 u16 16),(zb 61 4 (by decide)),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1279,(R (zp true [11,38,55] [] 0 0 (by decide)) u76 76),Z1279,Z1279⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp true [28,35,62] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨Z2869,(zp false [5,51,53] [] 0 0 (by decide)),Z2869,Z2869⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [25,61] [32] 0 1 (by decide)) u90 90) u126 126),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1586,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1586,Z1586⟩,⟨bk109.2.1.1.1.1,(R (zp true [38,55,59] [] 0 0 (by decide)) u124 124),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨(R u64 Z3173 64),(R (zp false [15,17,30] [] 0 0 (by decide)) u16 16),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(zb 20 2 (by decide)),(zp false [17,29,51] [] 0 0 (by decide)),bk1.1.2.1.2.2.2⟩,⟨(R u92 (R u84 Z1024 84) 92),(R (zp true [7,22,55] [] 0 0 (by decide)) u87 87),(R u92 (R u84 Z1024 84) 92),(R u92 (R u84 Z1024 84) 92)⟩,⟨Z1886,(R (zp true [22,37,55] [] 0 0 (by decide)) u87 87),Z1886,Z1886⟩,⟨bk113.1.2.2.2.1,(zp false [23,29] [46] 0 1 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩⟩,⟨⟨(R Z272 u14 14),(zb 42 3 (by decide)),(zp false [24,33,57] [] 0 0 (by decide)),(R Z272 u14 14)⟩,⟨Z1145,(R (zp true [11,21,35] [] 0 0 (by decide)) u76 76),Z1145,Z1145⟩,⟨Z2053,(R (R (zp true [25,55,59] [] 0 0 (by decide)) u90 90) u124 124),Z2053,Z2053⟩,⟨Z2764,(zp false [3,39,53] [] 0 0 (by decide)),Z2764,Z2764⟩⟩,⟨⟨Z397,(R (zp true [11,28] [32] 0 1 (by decide)) u76 76),Z397,Z397⟩,⟨Z1327,(R (R (zp true [11,59,62] [] 0 0 (by decide)) u76 76) u124 124),Z1327,Z1327⟩,⟨bk43.1.2.2.2.1.2,(R (zp true [28,47,61] [] 0 0 (by decide)) u126 126),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,⟨Z2916,(zp false [6,18,53] [] 0 0 (by decide)),Z2916,Z2916⟩⟩,⟨⟨(R u78 Z717 78),(R (zp true [28,61] [32] 0 1 (by decide)) u126 126),(R u78 Z717 78),(R u78 Z717 78)⟩,⟨(R u96 (R u92 Z1662 92) 96),(R (zp true [21,22,38] [] 0 0 (by decide)) u87 87),(R u96 (R u92 Z1662 92) 96),(R u96 (R u92 Z1662 92) 96)⟩,⟨bk45.2.1.2.2.1,(R (zp true [47,55,59] [] 0 0 (by decide)) u124 124),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨(R u64 Z3270 64),(R (zp false [15,20,30] [] 0 0 (by decide)) u16 16),(R u64 Z3270 64),(R u64 Z3270 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 25 5 (by decide)),(zp false [18,53,54] [] 0 0 (by decide)),bk1.2.1.2.1.2.2⟩,⟨Z1051,(zp true [7,28,47] [] 0 0 (by decide)),Z1051,Z1051⟩,⟨Z1955,(R (R (zp true [22,55,61] [] 0 0 (by decide)) u87 87) u126 126),Z1955,Z1955⟩,⟨bk113.2.1.1.2.1,(zp false [3,5,29] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩⟩,⟨⟨Z300,(zb 48 2 (by decide)),(zp false [29,51,54] [] 0 0 (by decide)),Z300⟩,⟨Z1162,(R (R (zp true [11,25,38] [] 0 0 (by decide)) u76 76) u90 90),Z1162,Z1162⟩,⟨Z2072,(R (R (zp true [26,35,61] [] 0 0 (by decide)) u91 91) u126 126),Z2072,Z2072⟩,⟨Z2809,(zp false [5,17,24] [] 0 0 (by decide)),Z2809,Z2809⟩⟩,⟨⟨Z469,(R (zp true [14,61] [16] 1 0 (by decide)) u126 126),Z469,Z469⟩,⟨Z1490,(R (zp true [14,25,38] [] 0 0 (by decide)) u90 90),Z1490,Z1490⟩,⟨bk107.2.1.1.2.1.2,(R (zp true [35,41,59] [] 0 0 (by decide)) u124 124),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨(R (R (R Z2994 u90 90) u124 124) u126 126),(zp false [6,53,54] [] 0 0 (by decide)),(R (R (R Z2994 u90 90) u124 124) u126 126),(R (R (R Z2994 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z767,(zp true [41,47] [32] 0 1 (by decide)),Z767,Z767⟩,⟨Z1768,(R (R (zp true [21,26,61] [] 0 0 (by decide)) u91 91) u126 126),Z1768,Z1768⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(zp false [5,17] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3339,(R (zp false [15,24,29] [] 0 0 (by decide)) u16 16),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z148,(zb 33 0 (by decide)),(zp false [20,29,53] [] 0 0 (by decide)),Z148⟩,⟨Z1099,(R (zp true [7,38,59] [] 0 0 (by decide)) u124 124),Z1099,Z1099⟩,⟨Z1985,(R (zp true [25,28,41] [] 0 0 (by decide)) u90 90),Z1985,Z1985⟩,⟨Z2666,(R (zp false [3,15,33] [] 0 0 (by decide)) u16 16),Z2666,Z2666⟩⟩,⟨⟨Z348,(zb 56 1 (by decide)),Z348,Z348⟩,⟨(R (R Z1227 u20 20) u32 32),(R (zp true [11,28,35] [] 0 0 (by decide)) u76 76),(R (R Z1227 u20 20) u32 32),(R (R Z1227 u20 20) u32 32)⟩,⟨Z2092,(R (zp true [26,41,62] [] 0 0 (by decide)) u91 91),Z2092,Z2092⟩,⟨Z2843,(zp false [5,23,51] [] 0 0 (by decide)),Z2843,Z2843⟩⟩,⟨⟨Z567,(R (R (zp true [22,61] [16] 1 0 (by decide)) u87 87) u126 126),Z567,Z567⟩,⟨Z1519,(zp true [14,28,35] [] 0 0 (by decide)),Z1519,Z1519⟩,⟨bk45.1.2.2.2.2.2,(R (zp true [37,41,59] [] 0 0 (by decide)) u124 124),bk45.1.2.2.2.2.2,bk45.1.2.2.2.2.2⟩,⟨(R u64 Z3064 64),(zp false [9,20,23] [] 0 0 (by decide)),(R u64 Z3064 64),(R u64 Z3064 64)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [59,61] [16] 1 0 (by decide)) u124 124) u126 126),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk107.1.1.2.2.1.2,(R (zp true [21,41,59] [] 0 0 (by decide)) u124 124),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨bk113.1.1.1.2.1,(R (zp false [15,23] [40] 0 0 (by decide)) u16 16),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3401,(R (zp false [15,33,53] [] 0 0 (by decide)) u16 16),Z3401,Z3401⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 9 4 (by decide)),(R (zp false [15,51,54] [] 0 0 (by decide)) u16 16),bk1.1.1.1.2.1⟩,⟨(R u113 bk65.1.2.2.2.2.1 113),(R (zp true [61,62] [32] 0 1 (by decide)) u126 126),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1837,(R (zp true [21,47,61] [] 0 0 (by decide)) u126 126),Z1837,Z1837⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [15,29] [46] 0 1 (by decide)) u16 16),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩⟩,⟨⟨(R Z165 u20 20),(zb 33 5 (by decide)),(zp false [20,51,53] [] 0 0 (by decide)),(R Z165 u20 20)⟩,⟨Z1104,(R (zp true [7,41,61] [] 0 0 (by decide)) u126 126),Z1104,Z1104⟩,⟨Z1991,(R (zp true [25,35,37] [] 0 0 (by decide)) u90 90),Z1991,Z1991⟩,⟨Z2681,(zp false [3,17,39] [] 0 0 (by decide)),Z2681,Z2681⟩⟩,⟨⟨Z353,(zb 59 0 (by decide)),Z353,Z353⟩,⟨(R u96 (R u84 Z1245 84) 96),(R (zp true [11,28,55] [] 0 0 (by decide)) u76 76),(R u96 (R u84 Z1245 84) 96),(R u96 (R u84 Z1245 84) 96)⟩,⟨Z2097,(R (R (zp true [26,55,59] [] 0 0 (by decide)) u91 91) u124 124),Z2097,Z2097⟩,⟨(R u64 Z2848 64),(zp false [5,29,30] [] 0 0 (by decide)),(R u64 Z2848 64),(R u64 Z2848 64)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),(R (zp true [25,47] [16] 0 0 (by decide)) u90 90),(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R (R Z1540 u14 14) u32 32),(R (zp true [14,28,61] [] 0 0 (by decide)) u126 126),(R (R Z1540 u14 14) u32 32),(R (R Z1540 u14 14) u32 32)⟩,⟨bk45.2.1.1.2.2.1,(zp true [37,47,62] [] 0 0 (by decide)),bk45.2.1.1.2.2.1,bk45.2.1.1.2.2.1⟩,⟨bk45.2.2.2.2.2.2,(zp false [9,24,29] [] 0 0 (by decide)),bk45.2.2.2.2.2.2,bk45.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.1,(zb 17 2 (by decide)),(zp false [17,23,39] [] 0 0 (by decide)),bk65.1.1.2.2.1.1⟩,⟨(R Z958 u20 20),(R (zp true [7,21,22] [] 0 0 (by decide)) u87 87),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨Z1870,(R (R (zp true [22,26,62] [] 0 0 (by decide)) u87 87) u91 91),Z1870,Z1870⟩,⟨bk49.1.2.2.2.1,(zp false [17,53] [40] 1 0 (by decide)),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(zb 38 5 (by decide)),(zp false [23,51,54] [] 0 0 (by decide)),bk65.2.2.1.2.1.1⟩,⟨Z1128,(R (zp true [11,14,28] [] 0 0 (by decide)) u76 76),Z1128,Z1128⟩,⟨Z2038,(R (R (zp true [25,38,61] [] 0 0 (by decide)) u90 90) u126 126),Z2038,Z2038⟩,⟨Z2748,(zp false [3,29,33] [] 0 0 (by decide)),Z2748,Z2748⟩⟩,⟨⟨Z381,(zb 62 3 (by decide)),Z381,Z381⟩,⟨(R Z1305 u90 90),(R (R (zp true [11,41,59] [] 0 0 (by decide)) u76 76) u124 124),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2178,(zp true [28,38,41] [] 0 0 (by decide)),Z2178,Z2178⟩,⟨Z2879,(R (zp false [6,15,29] [] 0 0 (by decide)) u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u78 Z700 78),(R (R (zp true [26,59] [16] 1 0 (by decide)) u91 91) u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1591,(R (zp true [14,47,61] [] 0 0 (by decide)) u126 126),Z1591,Z1591⟩,⟨bk109.1.2.1.2.2.2,(R (zp true [38,61,62] [] 0 0 (by decide)) u126 126),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨Z3237,(R (zp false [15,17,54] [] 0 0 (by decide)) u16 16),Z3237,Z3237⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 23 2 (by decide)),(zp false [18,20,29] [] 0 0 (by decide)),bk65.1.2.1.2.1.2⟩,⟨(R u92 (R u84 Z1029 84) 92),(R (zp true [7,25,47] [] 0 0 (by decide)) u90 90),(R u92 (R u84 Z1029 84) 92),(R u92 (R u84 Z1029 84) 92)⟩,⟨bk45.1.1.2.2.1,(R (R (zp true [22,38,61] [] 0 0 (by decide)) u87 87) u126 126),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨Z2574,(zp false [24,57] [46] 0 0 (by decide)),Z2574,Z2574⟩⟩,⟨⟨(R u78 Z282 78),(zb 44 4 (by decide)),(zp false [29,30,57] [] 0 0 (by decide)),(R u78 Z282 78)⟩,⟨Z1151,(R (zp true [11,21,62] [] 0 0 (by decide)) u76 76),Z1151,Z1151⟩,⟨Z2058,(R (R (zp true [25,61,62] [] 0 0 (by decide)) u90 90) u126 126),Z2058,Z2058⟩,⟨(R Z2781 u126 126),(zp false [5,9,20] [] 0 0 (by decide)),(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨Z405,(R (R (zp true [11,59] [32] 0 1 (by decide)) u76 76) u124 124),Z405,Z405⟩,⟨Z1371,(R (zp true [14,21,59] [] 0 0 (by decide)) u124 124),Z1371,Z1371⟩,⟨(R u43 Z2225 43),(R (R (zp true [28,59,61] [] 0 0 (by decide)) u124 124) u126 126),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨bk113.2.2.2.2.1.2,(zp false [6,23,57] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨(R u78 Z722 78),(R (zp true [35,61] [32] 0 1 (by decide)) u126 126),(R u78 Z722 78),(R u78 Z722 78)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(R (R (zp true [21,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R (zp true [47,61,62] [] 0 0 (by decide)) u126 126),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R u64 Z3281 64),(R (zp false [15,20,54] [] 0 0 (by decide)) u16 16),(R u64 Z3281 64),(R u64 Z3281 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 26 5 (by decide)),(zp false [20,23,51] [] 0 0 (by decide)),bk1.2.1.1.1.2.2⟩,⟨Z1068,(zp true [7,35,38] [] 0 0 (by decide)),Z1068,Z1068⟩,⟨Z1967,(R (R (zp true [25,26,35] [] 0 0 (by decide)) u90 90) u91 91),Z1967,Z1967⟩,⟨Z2628,(zp false [3,6,29] [] 0 0 (by decide)),Z2628,Z2628⟩⟩,⟨⟨Z315,(zb 51 2 (by decide)),(zp false [30,53,57] [] 0 0 (by decide)),Z315⟩,⟨Z1167,(R (R (R (zp true [11,25,61] [] 0 0 (by decide)) u76 76) u90 90) u126 126),Z1167,Z1167⟩,⟨Z2081,(R (R (zp true [26,37,61] [] 0 0 (by decide)) u91 91) u126 126),Z2081,Z2081⟩,⟨Z2819,(zp false [5,17,57] [] 0 0 (by decide)),Z2819,Z2819⟩⟩,⟨⟨(R u78 Z492 78),(zp true [21,47] [32] 0 1 (by decide)),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1499,(R (R (zp true [14,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1499,Z1499⟩,⟨bk43.2.1.2.2.1.1,(R (zp true [35,47,61] [] 0 0 (by decide)) u126 126),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨Z2999,(R (zp false [9,15,24] [] 0 0 (by decide)) u16 16),Z2999,Z2999⟩⟩,⟨⟨Z776,(zp true [47,55] [32] 0 1 (by decide)),Z776,Z776⟩,⟨Z1778,(zp true [21,35,38] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2483,(zp false [5,29] [46] 0 1 (by decide)),Z2483,Z2483⟩,⟨Z3363,(R (zp false [15,29,33] [] 0 0 (by decide)) u16 16),Z3363,Z3363⟩⟩⟩⟩,⟨⟨⟨⟨bk1.1.1.2.1.1,(zb 11 2 (by decide)),(zp false [17,18,29] [] 0 0 (by decide)),bk1.1.1.2.1.1⟩,⟨(R Z904 u20 20),(R (zp true [7,11,41] [] 0 0 (by decide)) u76 76),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1843,(R (R (zp true [21,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1843,Z1843⟩,⟨bk113.1.2.1.1.1,(R (zp false [15,33] [46] 0 0 (by decide)) u16 16),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩⟩,⟨⟨(R u84 Z183 84),(zb 35 0 (by decide)),(zp false [23,24,53] [] 0 0 (by decide)),(R u84 Z183 84)⟩,⟨Z1108,(R (zp true [7,47,61] [] 0 0 (by decide)) u126 126),Z1108,Z1108⟩,⟨Z1995,(R (R (zp true [25,35,59] [] 0 0 (by decide)) u90 90) u124 124),Z1995,Z1995⟩,⟨bk49.2.2.1.2.1,(zp false [3,20,29] [] 0 0 (by decide)),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩⟩,⟨⟨Z359,(zb 59 4 (by decide)),Z359,Z359⟩,⟨Z1258,(R (zp true [11,35,37] [] 0 0 (by decide)) u76 76),Z1258,Z1258⟩,⟨Z2101,(R (R (zp true [26,59,62] [] 0 0 (by decide)) u91 91) u124 124),Z2101,Z2101⟩,⟨Z2853,(zp false [5,29,53] [] 0 0 (by decide)),Z2853,Z2853⟩⟩,⟨⟨bk45.1.1.1.2.2.2,(R (R (zp true [25,59] [16] 0 0 (by decide)) u90 90) u124 124),bk45.1.1.1.2.2.2,bk45.1.1.1.2.2.2⟩,⟨(R u96 (R u78 Z1548 78) 96),(R (zp true [14,37,61] [] 0 0 (by decide)) u126 126),(R u96 (R u78 Z1548 78) 96),(R u96 (R u78 Z1548 78) 96)⟩,⟨bk45.1.2.1.2.2.1,(R (zp true [37,61,62] [] 0 0 (by decide)) u126 126),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨bk109.2.2.2.2.1,(zp false [9,29,57] [] 0 0 (by decide)),bk109.2.2.2.2.1,bk109.2.2.2.2.1⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 18 0 (by decide)),(zp false [17,24,29] [] 0 0 (by decide)),(R u65 Z34 65)⟩,⟨(R u84 Z1016 84),(R (zp true [7,21,59] [] 0 0 (by decide)) u124 124),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z1877,(R (zp true [22,28,47] [] 0 0 (by decide)) u87 87),Z1877,Z1877⟩,⟨bk49.1.2.2.2.2.1,(zp false [18,29] [46] 0 1 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(zb 41 2 (by decide)),(zp false [23,54,57] [] 0 0 (by decide)),bk65.2.1.2.2.2.2⟩,⟨Z1137,(R (zp true [11,14,41] [] 0 0 (by decide)) u76 76),Z1137,Z1137⟩,⟨Z2046,(R (R (zp true [25,41,59] [] 0 0 (by decide)) u90 90) u124 124),Z2046,Z2046⟩,⟨Z2754,(zp false [3,29,54] [] 0 0 (by decide)),Z2754,Z2754⟩⟩,⟨⟨Z386,(zp true [7,14] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1314,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u76 76) u124 124),Z1314,Z1314⟩,⟨Z2200,(zp true [28,41,47] [] 0 0 (by decide)),Z2200,Z2200⟩,⟨Z2889,(R (zp false [6,15,51] [] 0 0 (by decide)) u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z709 78),(zp true [28,35] [32] 0 1 (by decide)),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u96 Z1608 96),(zp true [14,55,62] [] 0 0 (by decide)),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨bk109.1.2.1.1.2,(zp true [41,47,62] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨(R Z3261 u128 128),(R (zp false [15,18,29] [] 0 0 (by decide)) u16 16),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 24 1 (by decide)),(zp false [18,29,30] [] 0 0 (by decide)),bk65.1.2.2.1.2.1⟩,⟨(R u92 (R u84 Z1033 84) 92),(R (zp true [7,25,62] [] 0 0 (by decide)) u90 90),(R u92 (R u84 Z1033 84) 92),(R u92 (R u84 Z1033 84) 92)⟩,⟨bk109.1.1.2.2.1,(R (R (zp true [22,41,61] [] 0 0 (by decide)) u87 87) u126 126),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨bk49.2.1.2.1.1,(zp false [29,53] [40] 1 0 (by decide)),bk49.2.1.2.1.1,bk49.2.1.2.1.1⟩⟩,⟨⟨(R u78 Z287 78),(zb 47 1 (by decide)),(zp false [29,33,54] [] 0 0 (by decide)),(R u78 Z287 78)⟩,⟨Z1155,(R (R (R (zp true [11,22,59] [] 0 0 (by decide)) u76 76) u87 87) u124 124),Z1155,Z1155⟩,⟨Z2062,(R (zp true [26,28,41] [] 0 0 (by decide)) u91 91),Z2062,Z2062⟩,⟨(R Z2785 u126 126),(R (zp false [5,15,23] [] 0 0 (by decide)) u16 16),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.2.1,(zp true [14,28] [32] 0 1 (by decide)),bk65.2.2.2.2.2.1,bk65.2.2.2.2.2.1⟩,⟨Z1466,(R (zp true [14,22,47] [] 0 0 (by decide)) u87 87),Z1466,Z1466⟩,⟨bk107.2.1.1.1.1,(zp true [35,37,47] [] 0 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2958,(zp false [6,29,33] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R Z747 u16 16),(R (zp true [37,61] [32] 0 1 (by decide)) u126 126),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (zp true [21,25,55] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (R (zp true [59,61,62] [] 0 0 (by decide)) u124 124) u126 126),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,⟨Z3320,(R (zp false [15,23,30] [] 0 0 (by decide)) u16 16),Z3320,Z3320⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 28 4 (by decide)),(zp false [20,24,30] [] 0 0 (by decide)),bk65.2.1.1.2.1.1⟩,⟨(R Z1091 u87 87),(R (zp true [7,35,61] [] 0 0 (by decide)) u126 126),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨Z1975,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u90 90) u91 91),Z1975,Z1975⟩,⟨(R Z2650 u20 20),(zp false [3,9,39] [] 0 0 (by decide)),(R Z2650 u20 20),(R Z2650 u20 20)⟩⟩,⟨⟨Z330,(zb 53 1 (by decide)),Z330,Z330⟩,⟨Z1204,(R (R (zp true [11,26,38] [] 0 0 (by decide)) u76 76) u91 91),Z1204,Z1204⟩,⟨Z2085,(R (R (zp true [26,38,59] [] 0 0 (by decide)) u91 91) u124 124),Z2085,Z2085⟩,⟨(R Z2836 u87 87),(zp false [5,20,29] [] 0 0 (by decide)),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (zp true [21,61] [32] 0 1 (by decide)) u126 126),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1507,(R (zp true [14,26,37] [] 0 0 (by decide)) u91 91),Z1507,Z1507⟩,⟨bk43.2.1.2.2.1.2,(zp true [35,55,62] [] 0 0 (by decide)),bk43.2.1.2.2.1.2,bk43.2.1.2.2.1.2⟩,⟨bk43.2.2.1.2.2.2,(R (zp false [9,15,57] [] 0 0 (by decide)) u16 16),bk43.2.2.1.2.2.2,bk43.2.2.1.2.2.2⟩⟩,⟨⟨(R u96 Z811 96),(R (zp true [47,61] [16] 1 0 (by decide)) u126 126),(R u96 Z811 96),(R u96 Z811 96)⟩,⟨Z1782,(R (zp true [21,35,59] [] 0 0 (by decide)) u124 124),Z1782,Z1782⟩,⟨bk49.1.1.1.1.2.2,(zp false [6,30] [46] 0 1 (by decide)),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3375,(R (zp false [15,29,54] [] 0 0 (by decide)) u16 16),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 14 0 (by decide)),(zp false [17,20,30] [] 0 0 (by decide)),bk65.1.1.1.2.2.1⟩,⟨(R u84 Z921 84),(R (zp true [7,11,62] [] 0 0 (by decide)) u76 76),(R u84 Z921 84),(R u84 Z921 84)⟩,⟨Z1850,(R (R (zp true [22,25,47] [] 0 0 (by decide)) u87 87) u90 90),Z1850,Z1850⟩,⟨bk113.1.2.1.1.2.1,(zp false [17,20] [46] 0 1 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 37 0 (by decide)),(zp false [23,29,39] [] 0 0 (by decide)),bk1.2.2.1.2.1.2⟩,⟨Z1112,(zp true [7,55,62] [] 0 0 (by decide)),Z1112,Z1112⟩,⟨Z2018,(R (zp true [25,37,47] [] 0 0 (by decide)) u90 90),Z2018,Z2018⟩,⟨bk113.2.2.1.1.2.1,(zp false [3,23,29] [] 0 0 (by decide)),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩⟩,⟨⟨Z366,(zb 61 0 (by decide)),Z366,Z366⟩,⟨Z1275,(R (zp true [11,37,55] [] 0 0 (by decide)) u76 76),Z1275,Z1275⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp true [28,35,55] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨(R u64 Z2858 64),(zp false [5,33,51] [] 0 0 (by decide)),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R (zp true [25,61] [16] 0 0 (by decide)) u90 90) u126 126),(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1583,(zp true [14,38,62] [] 0 0 (by decide)),Z1583,Z1583⟩,⟨bk109.1.2.2.2.2.2,(zp true [38,47,55] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨(R u64 Z3162 64),(R (zp false [15,17,23] [] 0 0 (by decide)) u16 16),(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 18 5 (by decide)),(zp false [17,29,30] [] 0 0 (by decide)),bk1.1.2.1.1.2.2⟩,⟨(R u92 (R u84 Z1020 84) 92),(R (zp true [7,22,28] [] 0 0 (by decide)) u87 87),(R u92 (R u84 Z1020 84) 92),(R u92 (R u84 Z1020 84) 92)⟩,⟨Z1882,(R (R (zp true [22,35,59] [] 0 0 (by decide)) u87 87) u124 124),Z1882,Z1882⟩,⟨bk113.1.2.1.2.2.2,(zp false [20,39] [46] 0 1 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩⟩,⟨⟨Z263,(zb 42 0 (by decide)),(zp false [24,29,57] [] 0 0 (by decide)),Z263⟩,⟨Z1141,(R (R (zp true [11,14,61] [] 0 0 (by decide)) u76 76) u126 126),Z1141,Z1141⟩,⟨Z2050,(R (R (zp true [25,47,59] [] 0 0 (by decide)) u90 90) u124 124),Z2050,Z2050⟩,⟨Z2759,(zp false [3,33,39] [] 0 0 (by decide)),Z2759,Z2759⟩⟩,⟨⟨Z392,(R (zp true [7,61] [16] 1 0 (by decide)) u126 126),Z392,Z392⟩,⟨Z1324,(R (R (zp true [11,55,61] [] 0 0 (by decide)) u76 76) u126 126),Z1324,Z1324⟩,⟨Z2204,(zp true [28,41,62] [] 0 0 (by decide)),Z2204,Z2204⟩,⟨Z2893,(zp false [6,17,29] [] 0 0 (by decide)),Z2893,Z2893⟩⟩,⟨⟨(R u78 Z714 78),(R (zp true [28,59] [16] 1 0 (by decide)) u124 124),(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u96 (R u92 Z1656 92) 96),(R (R (zp true [21,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R u96 (R u92 Z1656 92) 96),(R u96 (R u92 Z1656 92) 96)⟩,⟨bk45.2.2.1.1.2.1,(R (R (zp true [41,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,⟨(R u64 Z3266 64),(R (zp false [15,20,23] [] 0 0 (by decide)) u16 16),(R u64 Z3266 64),(R u64 Z3266 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 25 1 (by decide)),(zp false [18,29,53] [] 0 0 (by decide)),bk65.1.2.2.2.1.1⟩,⟨Z1042,(R (R (zp true [7,26,61] [] 0 0 (by decide)) u91 91) u126 126),Z1042,Z1042⟩,⟨Z1939,(R (R (zp true [22,47,61] [] 0 0 (by decide)) u87 87) u126 126),Z1939,Z1939⟩,⟨bk113.2.1.2.1.2.2,(zp false [29,57] [46] 0 1 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩⟩,⟨⟨(R u78 Z291 78),(zb 47 5 (by decide)),(zp false [29,39,54] [] 0 0 (by decide)),(R u78 Z291 78)⟩,⟨Z1159,(R (R (zp true [11,25,28] [] 0 0 (by decide)) u76 76) u90 90),Z1159,Z1159⟩,⟨Z2067,(R (R (zp true [26,28,61] [] 0 0 (by decide)) u91 91) u126 126),Z2067,Z2067⟩,⟨Z2797,(zp false [5,17,18] [] 0 0 (by decide)),Z2797,Z2797⟩⟩,⟨⟨Z455,(zp true [14,47] [32] 0 1 (by decide)),Z455,Z455⟩,⟨Z1487,(R (zp true [14,25,28] [] 0 0 (by decide)) u90 90),Z1487,Z1487⟩,⟨bk107.2.1.1.2.1.1,(zp true [35,38,55] [] 0 0 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2970,(zp false [6,29,54] [] 0 0 (by decide)),Z2970,Z2970⟩⟩,⟨⟨Z752,(R (zp true [38,59] [32] 0 1 (by decide)) u124 124),Z752,Z752⟩,⟨Z1754,(R (zp true [21,26,41] [] 0 0 (by decide)) u91 91),Z1754,Z1754⟩,⟨(R u109 bk107.2.2.1.2.1.2 109),(zp false [3,39] [40] 1 0 (by decide)),(R u109 bk107.2.2.1.2.1.2 109),(R u109 bk107.2.2.1.2.1.2 109)⟩,⟨Z3327,(R (zp false [15,23,53] [] 0 0 (by decide)) u16 16),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z139,(zb 29 3 (by decide)),(zp false [20,29,33] [] 0 0 (by decide)),Z139⟩,⟨Z1096,(zp true [7,38,41] [] 0 0 (by decide)),Z1096,Z1096⟩,⟨Z1982,(R (R (zp true [25,26,62] [] 0 0 (by decide)) u90 90) u91 91),Z1982,Z1982⟩,⟨(R Z2654 u20 20),(R (zp false [3,15,24] [] 0 0 (by decide)) u16 16),(R Z2654 u20 20),(R Z2654 u20 20)⟩⟩,⟨⟨Z341,(m.conC 3 (by decide)),Z341,Z341⟩,⟨(R (R Z1223 u20 20) u32 32),(R (R (R (zp true [11,26,59] [] 0 0 (by decide)) u76 76) u91 91) u124 124),(R (R Z1223 u20 20) u32 32),(R (R Z1223 u20 20) u32 32)⟩,⟨Z2089,(R (zp true [26,41,55] [] 0 0 (by decide)) u91 91),Z2089,Z2089⟩,⟨Z2840,(zp false [5,23,24] [] 0 0 (by decide)),Z2840,Z2840⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [22,55] [32] 0 1 (by decide)) u87 87),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨Z1515,(R (zp true [14,26,55] [] 0 0 (by decide)) u91 91),Z1515,Z1515⟩,⟨bk107.2.1.2.1.2.2,(zp true [37,38,47] [] 0 0 (by decide)),bk107.2.1.2.1.2.2,bk107.2.1.2.1.2.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [9,17,29] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z818 78),(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(R u78 Z818 78),(R u78 Z818 78)⟩,⟨bk43.1.2.1.1.1,(R (zp true [21,38,59] [] 0 0 (by decide)) u124 124),bk43.1.2.1.1.1,bk43.1.2.1.1.1⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [15,17] [46] 0 1 (by decide)) u16 16),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3394,(R (zp false [15,30,51] [] 0 0 (by decide)) u16 16),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 14 4 (by decide)),(zp false [17,20,57] [] 0 0 (by decide)),bk65.1.1.2.1.2.2⟩,⟨Z936,(zp true [7,14,28] [] 0 0 (by decide)),Z936,Z936⟩,⟨Z1859,(R (R (zp true [22,25,62] [] 0 0 (by decide)) u87 87) u90 90),Z1859,Z1859⟩,⟨bk49.1.2.1.2.2.2,(zp false [17,29] [40] 1 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩⟩,⟨⟨Z218,(zb 38 1 (by decide)),(zp false [23,29,57] [] 0 0 (by decide)),Z218⟩,⟨Z1124,(R (zp true [11,14,21] [] 0 0 (by decide)) u76 76),Z1124,Z1124⟩,⟨Z2025,(R (zp true [25,38,41] [] 0 0 (by decide)) u90 90),Z2025,Z2025⟩,⟨bk113.2.2.1.2.2.1,(zp false [3,24,29] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩⟩,⟨⟨(R Z377 u16 16),(zb 61 5 (by decide)),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1280,(R (R (zp true [11,38,59] [] 0 0 (by decide)) u76 76) u124 124),Z1280,Z1280⟩,⟨Z2155,(zp true [28,37,41] [] 0 0 (by decide)),Z2155,Z2155⟩,⟨Z2870,(zp false [5,53,57] [] 0 0 (by decide)),Z2870,Z2870⟩⟩,⟨⟨bk109.1.1.1.1.1,(R (zp true [25,62] [16] 1 0 (by decide)) u90 90),bk109.1.1.1.1.1,bk109.1.1.1.1.1⟩,⟨Z1587,(R (zp true [14,41,61] [] 0 0 (by decide)) u126 126),Z1587,Z1587⟩,⟨bk109.1.2.2.1.2,(R (zp true [38,55,61] [] 0 0 (by decide)) u126 126),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨(R u64 Z3174 64),(R (zp false [15,17,33] [] 0 0 (by decide)) u16 16),(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 20 5 (by decide)),(zp false [17,29,53] [] 0 0 (by decide)),bk1.1.2.2.1.1⟩,⟨(R u84 Z1025 84),(R (R (zp true [7,22,59] [] 0 0 (by decide)) u87 87) u124 124),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1887,(R (R (zp true [22,37,59] [] 0 0 (by decide)) u87 87) u124 124),Z1887,Z1887⟩,⟨bk113.1.2.2.1.2.2,(zp false [23,53] [40] 1 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩⟩,⟨⟨(R Z273 u14 14),(zb 42 4 (by decide)),(zp false [29,30,39] [] 0 0 (by decide)),(R Z273 u14 14)⟩,⟨Z1146,(R (zp true [11,21,41] [] 0 0 (by decide)) u76 76),Z1146,Z1146⟩,⟨Z2054,(R (R (zp true [25,55,61] [] 0 0 (by decide)) u90 90) u126 126),Z2054,Z2054⟩,⟨Z2772,(zp false [3,39,54] [] 0 0 (by decide)),Z2772,Z2772⟩⟩,⟨⟨Z400,(R (zp true [11,47] [16] 1 0 (by decide)) u76 76),Z400,Z400⟩,⟨(R Z1329 u28 28),(R (R (zp true [11,61,62] [] 0 0 (by decide)) u76 76) u126 126),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨bk43.1.2.2.2.1.1,(zp true [28,47,62] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨bk113.2.2.2.1.2.2,(zp false [6,18,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.2,bk113.2.2.2.1.2.2⟩⟩,⟨⟨(R u78 Z718 78),(zp true [35,37] [32] 0 1 (by decide)),(R u78 Z718 78),(R u78 Z718 78)⟩,⟨(R u96 (R u92 Z1663 92) 96),(R (zp true [21,22,41] [] 0 0 (by decide)) u87 87),(R u96 (R u92 Z1663 92) 96),(R u96 (R u92 Z1663 92) 96)⟩,⟨bk45.2.1.2.2.2.1,(R (zp true [47,55,61] [] 0 0 (by decide)) u126 126),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨(R u64 Z3272 64),(R (zp false [15,20,33] [] 0 0 (by decide)) u16 16),(R u64 Z3272 64),(R u64 Z3272 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 26 0 (by decide)),(zp false [20,23,24] [] 0 0 (by decide)),bk1.2.1.2.1.1⟩,⟨Z1056,(R (zp true [7,28,59] [] 0 0 (by decide)) u124 124),Z1056,Z1056⟩,⟨Z1956,(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),Z1956,Z1956⟩,⟨bk113.2.1.1.1.2.2,(zp false [3,5,39] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩⟩,⟨⟨Z308,(zb 48 4 (by decide)),(zp false [29,53,54] [] 0 0 (by decide)),Z308⟩,⟨Z1163,(R (R (zp true [11,25,41] [] 0 0 (by decide)) u76 76) u90 90),Z1163,Z1163⟩,⟨Z2076,(R (zp true [26,35,62] [] 0 0 (by decide)) u91 91),Z2076,Z2076⟩,⟨Z2810,(zp false [5,17,29] [] 0 0 (by decide)),Z2810,Z2810⟩⟩,⟨⟨Z474,(R (zp true [14,61] [32] 0 1 (by decide)) u126 126),Z474,Z474⟩,⟨Z1492,(R (zp true [14,25,41] [] 0 0 (by decide)) u90 90),Z1492,Z1492⟩,⟨(R u107 Z2241 107),(R (zp true [35,41,61] [] 0 0 (by decide)) u126 126),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R (R (R Z2995 u90 90) u124 124) u126 126),(zp false [6,53,57] [] 0 0 (by decide)),(R (R (R Z2995 u90 90) u124 124) u126 126),(R (R (R Z2995 u90 90) u124 124) u126 126)⟩⟩,⟨⟨Z772,(R (zp true [41,59] [16] 1 0 (by decide)) u124 124),Z772,Z772⟩,⟨Z1769,(R (zp true [21,26,62] [] 0 0 (by decide)) u91 91),Z1769,Z1769⟩,⟨Z2435,(zp false [5,17] [46] 0 1 (by decide)),Z2435,Z2435⟩,⟨Z3351,(R (zp false [15,24,30] [] 0 0 (by decide)) u16 16),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z150,(zb 33 1 (by decide)),(zp false [20,29,54] [] 0 0 (by decide)),Z150⟩,⟨Z1100,(R (zp true [7,38,61] [] 0 0 (by decide)) u126 126),Z1100,Z1100⟩,⟨Z1986,(R (zp true [25,28,47] [] 0 0 (by decide)) u90 90),Z1986,Z1986⟩,⟨(R u84 Z2667 84),(R (zp false [3,15,39] [] 0 0 (by decide)) u16 16),(R u84 Z2667 84),(R u84 Z2667 84)⟩⟩,⟨⟨(R Z349 u87 87),(zb 57 3 (by decide)),(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R u96 (R u84 Z1238 84) 96),(R (zp true [11,28,37] [] 0 0 (by decide)) u76 76),(R u96 (R u84 Z1238 84) 96),(R u96 (R u84 Z1238 84) 96)⟩,⟨Z2093,(R (zp true [26,47,55] [] 0 0 (by decide)) u91 91),Z2093,Z2093⟩,⟨Z2844,(zp false [5,23,53] [] 0 0 (by decide)),Z2844,Z2844⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),(R (R (zp true [22,61] [32] 0 1 (by decide)) u87 87) u126 126),(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨Z1524,(zp true [14,28,41] [] 0 0 (by decide)),Z1524,Z1524⟩,⟨bk45.1.2.2.2.2.1,(R (zp true [37,41,61] [] 0 0 (by decide)) u126 126),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,⟨(R Z3076 u28 28),(zp false [9,20,53] [] 0 0 (by decide)),(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (zp true [59,61] [32] 0 1 (by decide)) u124 124) u126 126),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.1.2.2.1.1,(R (zp true [21,41,61] [] 0 0 (by decide)) u126 126),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [15,23] [40] 1 0 (by decide)) u16 16),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3403,(R (zp false [15,33,57] [] 0 0 (by decide)) u16 16),Z3403,Z3403⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.1.2.2,(zb 9 5 (by decide)),(R (zp false [15,53,57] [] 0 0 (by decide)) u16 16),bk1.1.1.1.1.2.2⟩,⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [7,11,25] [] 0 0 (by decide)) u76 76) u90 90),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1838,(zp true [21,47,62] [] 0 0 (by decide)),Z1838,Z1838⟩,⟨bk113.1.1.2.2.1,(R (zp false [15,30] [40] 0 0 (by decide)) u16 16),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩⟩,⟨⟨(R u84 Z173 84),(zb 34 0 (by decide)),(zp false [20,53,57] [] 0 0 (by decide)),(R u84 Z173 84)⟩,⟨Z1105,(zp true [7,41,62] [] 0 0 (by decide)),Z1105,Z1105⟩,⟨Z1992,(R (zp true [25,35,41] [] 0 0 (by decide)) u90 90),Z1992,Z1992⟩,⟨bk49.2.2.1.1.2.2,(zp false [3,18,29] [] 0 0 (by decide)),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩⟩,⟨⟨Z354,(zb 59 1 (by decide)),Z354,Z354⟩,⟨(R u96 Z1247 96),(R (R (zp true [11,28,59] [] 0 0 (by decide)) u76 76) u124 124),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2098,(R (R (zp true [26,55,61] [] 0 0 (by decide)) u91 91) u126 126),Z2098,Z2098⟩,⟨(R u64 Z2849 64),(zp false [5,29,33] [] 0 0 (by decide)),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),(R (zp true [25,47] [16] 1 0 (by decide)) u90 90),(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R Z1541 u32 32),(zp true [14,35,41] [] 0 0 (by decide)),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨bk45.2.1.1.1.2.1,(R (zp true [37,55,61] [] 0 0 (by decide)) u126 126),bk45.2.1.1.1.2.1,bk45.2.1.1.1.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [9,24,57] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 17 3 (by decide)),(zp false [17,23,51] [] 0 0 (by decide)),bk65.1.1.2.2.1.2⟩,⟨(R Z959 u20 20),(zp true [7,21,37] [] 0 0 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1874,(R (zp true [22,28,35] [] 0 0 (by decide)) u87 87),Z1874,Z1874⟩,⟨bk49.1.2.2.1.2.2,(zp false [17,53] [46] 0 1 (by decide)),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(zb 39 2 (by decide)),(zp false [23,51,57] [] 0 0 (by decide)),bk65.2.2.1.2.2.1⟩,⟨Z1129,(R (zp true [11,14,35] [] 0 0 (by decide)) u76 76),Z1129,Z1129⟩,⟨Z2041,(R (zp true [25,38,62] [] 0 0 (by decide)) u90 90),Z2041,Z2041⟩,⟨Z2749,(zp false [3,29,39] [] 0 0 (by decide)),Z2749,Z2749⟩⟩,⟨⟨Z382,(zb 62 4 (by decide)),Z382,Z382⟩,⟨(R Z1306 u91 91),(R (R (zp true [11,41,61] [] 0 0 (by decide)) u76 76) u126 126),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨Z2179,(zp true [28,38,47] [] 0 0 (by decide)),Z2179,Z2179⟩,⟨Z2882,(R (zp false [6,15,30] [] 0 0 (by decide)) u16 16),Z2882,Z2882⟩⟩,⟨⟨(R u78 Z702 78),(R (R (zp true [26,59] [32] 0 1 (by decide)) u91 91) u124 124),(R u78 Z702 78),(R u78 Z702 78)⟩,⟨Z1592,(zp true [14,47,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk109.1.2.2.1.1,(zp true [41,47,55] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨Z3252,(R (zp false [15,17,57] [] 0 0 (by decide)) u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 23 3 (by decide)),(zp false [18,20,57] [] 0 0 (by decide)),bk65.1.2.1.2.2.1⟩,⟨(R u92 (R u84 Z1030 84) 92),(R (zp true [7,25,55] [] 0 0 (by decide)) u90 90),(R u92 (R u84 Z1030 84) 92),(R u92 (R u84 Z1030 84) 92)⟩,⟨bk45.1.1.2.2.2.2,(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),bk45.1.1.2.2.2.2,bk45.1.1.2.2.2.2⟩,⟨Z2575,(zp false [24,57] [46] 0 1 (by decide)),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z284 78),(zb 44 5 (by decide)),(zp false [29,33,39] [] 0 0 (by decide)),(R u78 Z284 78)⟩,⟨Z1152,(R (R (R (zp true [11,22,25] [] 0 0 (by decide)) u76 76) u87 87) u90 90),Z1152,Z1152⟩,⟨Z2059,(R (zp true [26,28,35] [] 0 0 (by decide)) u91 91),Z2059,Z2059⟩,⟨(R Z2782 u126 126),(zp false [5,9,23] [] 0 0 (by decide)),(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z406,(R (R (zp true [11,61] [32] 0 1 (by decide)) u76 76) u126 126),Z406,Z406⟩,⟨(R Z1381 u28 28),(R (zp true [14,21,61] [] 0 0 (by decide)) u126 126),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨bk107.1.2.2.2.2.1,(R (zp true [28,59,62] [] 0 0 (by decide)) u124 124),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨bk113.2.2.2.2.2.2,(zp false [6,24,29] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R u78 Z723 78),(zp true [37,38] [32] 0 1 (by decide)),(R u78 Z723 78),(R u78 Z723 78)⟩,⟨(R u49 bk1.2.1.2.2.1.2 49),(R (zp true [21,22,62] [] 0 0 (by decide)) u87 87),(R u49 bk1.2.1.2.2.1.2 49),(R u49 bk1.2.1.2.2.1.2 49)⟩,⟨bk109.2.1.2.2.1,(R (R (zp true [55,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨Z3317,(R (zp false [15,20,57] [] 0 0 (by decide)) u16 16),Z3317,Z3317⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 28 0 (by decide)),(zp false [20,23,53] [] 0 0 (by decide)),bk65.2.1.2.1.2.2⟩,⟨Z1076,(zp true [7,35,47] [] 0 0 (by decide)),Z1076,Z1076⟩,⟨Z1969,(R (R (zp true [25,26,37] [] 0 0 (by decide)) u90 90) u91 91),Z1969,Z1969⟩,⟨Z2636,(zp false [3,6,30] [] 0 0 (by decide)),Z2636,Z2636⟩⟩,⟨⟨Z320,(zb 51 4 (by decide)),(zp false [33,51,53] [] 0 0 (by decide)),Z320⟩,⟨Z1168,(R (R (zp true [11,25,62] [] 0 0 (by decide)) u76 76) u90 90),Z1168,Z1168⟩,⟨Z2082,(R (zp true [26,37,62] [] 0 0 (by decide)) u91 91),Z2082,Z2082⟩,⟨Z2821,(zp false [5,18,29] [] 0 0 (by decide)),Z2821,Z2821⟩⟩,⟨⟨(R u78 Z503 78),(R (zp true [21,59] [16] 1 0 (by decide)) u124 124),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1500,(R (zp true [14,25,62] [] 0 0 (by decide)) u90 90),Z1500,Z1500⟩,⟨bk43.2.1.2.1.1,(zp true [35,47,62] [] 0 0 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk43.2.2.2.2.1.1,(R (zp false [9,15,29] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.1,bk43.2.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z805 78),(R (zp true [47,59] [16] 1 0 (by decide)) u124 124),(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1779,(zp true [21,35,41] [] 0 0 (by decide)),Z1779,Z1779⟩,⟨(R Z2484 u128 128),(R (zp false [6,15] [46] 0 1 (by decide)) u16 16),(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3366,(R (zp false [15,29,39] [] 0 0 (by decide)) u16 16),Z3366,Z3366⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 11 3 (by decide)),(zp false [17,20,23] [] 0 0 (by decide)),(R u1 Z18 1)⟩,⟨(R Z905 u20 20),(R (zp true [7,11,47] [] 0 0 (by decide)) u76 76),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1844,(R (zp true [21,59,62] [] 0 0 (by decide)) u124 124),Z1844,Z1844⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [15,53] [40] 1 0 (by decide)) u16 16),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩⟩,⟨⟨(R u84 Z186 84),(zb 35 1 (by decide)),(zp false [23,24,57] [] 0 0 (by decide)),(R u84 Z186 84)⟩,⟨Z1109,(zp true [7,47,62] [] 0 0 (by decide)),Z1109,Z1109⟩,⟨Z1996,(R (R (zp true [25,35,61] [] 0 0 (by decide)) u90 90) u126 126),Z1996,Z1996⟩,⟨bk49.2.1.2.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk49.2.1.2.2.1,bk49.2.1.2.2.1⟩⟩,⟨⟨Z360,(zb 59 5 (by decide)),Z360,Z360⟩,⟨Z1261,(R (zp true [11,35,55] [] 0 0 (by decide)) u76 76),Z1261,Z1261⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(R (R (zp true [26,61,62] [] 0 0 (by decide)) u91 91) u126 126),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨(R u64 Z2854 64),(zp false [5,29,54] [] 0 0 (by decide)),(R u64 Z2854 64),(R u64 Z2854 64)⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (zp true [25,59] [16] 1 0 (by decide)) u90 90) u124 124),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨(R u78 Z1553 78),(zp true [14,37,62] [] 0 0 (by decide)),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨bk45.1.2.1.2.1,(zp true [38,41,55] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨bk109.2.2.1.2.2.1,(zp false [9,30,57] [] 0 0 (by decide)),bk109.2.2.1.2.2.1,bk109.2.2.1.2.2.1⟩⟩⟩,⟨⟨⟨Z35,(zb 18 1 (by decide)),(zp false [17,24,30] [] 0 0 (by decide)),Z35⟩,⟨(R u92 (R u84 Z1017 84) 92),(R (zp true [7,21,61] [] 0 0 (by decide)) u126 126),(R u92 (R u84 Z1017 84) 92),(R u92 (R u84 Z1017 84) 92)⟩,⟨Z1879,(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u124 124),Z1879,Z1879⟩,⟨bk49.1.2.1.1.2.2,(zp false [20,23] [46] 0 1 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩⟩,⟨⟨bk65.2.2.1.1.1,(zb 41 3 (by decide)),(zp false [24,29,30] [] 0 0 (by decide)),bk65.2.2.1.1.1⟩,⟨Z1138,(R (zp true [11,14,47] [] 0 0 (by decide)) u76 76),Z1138,Z1138⟩,⟨Z2047,(R (R (zp true [25,41,61] [] 0 0 (by decide)) u90 90) u126 126),Z2047,Z2047⟩,⟨Z2755,(zp false [3,29,57] [] 0 0 (by decide)),Z2755,Z2755⟩⟩,⟨⟨Z389,(zp true [7,28] [32] 0 1 (by decide)),Z389,Z389⟩,⟨Z1315,(R (R (zp true [11,47,61] [] 0 0 (by decide)) u76 76) u126 126),Z1315,Z1315⟩,⟨Z2201,(zp true [28,41,55] [] 0 0 (by decide)),Z2201,Z2201⟩,⟨(R Z2890 u128 128),(R (zp false [6,15,53] [] 0 0 (by decide)) u16 16),(R Z2890 u128 128),(R Z2890 u128 128)⟩⟩,⟨⟨(R u78 Z710 78),(zp true [28,47] [16] 1 0 (by decide)),(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1614,(R (R (zp true [14,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1614,Z1614⟩,⟨bk109.2.1.2.1.1,(R (zp true [41,55,59] [] 0 0 (by decide)) u124 124),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨(R Z3262 u128 128),(R (zp false [15,18,30] [] 0 0 (by decide)) u16 16),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 24 2 (by decide)),(zp false [18,29,33] [] 0 0 (by decide)),bk65.1.2.1.2.2.2⟩,⟨(R u84 Z1034 84),(R (zp true [7,26,41] [] 0 0 (by decide)) u91 91),(R u84 Z1034 84),(R u84 Z1034 84)⟩,⟨bk109.1.1.2.1.2,(R (zp true [22,41,62] [] 0 0 (by decide)) u87 87),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨bk49.2.1.1.2.2.2,(zp false [29,53] [46] 0 1 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩⟩,⟨⟨(R u78 Z288 78),(zb 47 2 (by decide)),(zp false [29,33,57] [] 0 0 (by decide)),(R u78 Z288 78)⟩,⟨Z1156,(R (R (R (zp true [11,22,61] [] 0 0 (by decide)) u76 76) u87 87) u126 126),Z1156,Z1156⟩,⟨Z2063,(R (zp true [26,28,47] [] 0 0 (by decide)) u91 91),Z2063,Z2063⟩,⟨(R Z2786 u126 126),(R (zp false [5,15,29] [] 0 0 (by decide)) u16 16),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [14,35] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1468,(R (R (zp true [14,22,59] [] 0 0 (by decide)) u87 87) u124 124),Z1468,Z1468⟩,⟨bk107.1.2.2.2.1.1,(zp true [35,37,55] [] 0 0 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2959,(zp false [6,29,39] [] 0 0 (by decide)),Z2959,Z2959⟩⟩,⟨⟨(R Z748 u16 16),(zp true [38,41] [32] 0 1 (by decide)),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,(R (R (zp true [21,25,59] [] 0 0 (by decide)) u90 90) u124 124),Z1731,Z1731⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [3,15] [40] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3322,(R (zp false [15,23,33] [] 0 0 (by decide)) u16 16),Z3322,Z3322⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 28 5 (by decide)),(zp false [20,24,53] [] 0 0 (by decide)),bk65.2.1.1.2.1.2⟩,⟨Z1093,(zp true [7,37,38] [] 0 0 (by decide)),Z1093,Z1093⟩,⟨Z1976,(R (R (zp true [25,26,55] [] 0 0 (by decide)) u90 90) u91 91),Z1976,Z1976⟩,⟨(R Z2651 u20 20),(R (zp false [3,15,17] [] 0 0 (by decide)) u16 16),(R Z2651 u20 20),(R Z2651 u20 20)⟩⟩,⟨⟨Z331,(zb 53 2 (by decide)),Z331,Z331⟩,⟨Z1205,(R (R (zp true [11,26,41] [] 0 0 (by decide)) u76 76) u91 91),Z1205,Z1205⟩,⟨Z2086,(R (R (zp true [26,38,61] [] 0 0 (by decide)) u91 91) u126 126),Z2086,Z2086⟩,⟨(R Z2837 u87 87),(zp false [5,20,30] [] 0 0 (by decide)),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (zp true [22,38] [16] 1 0 (by decide)) u87 87),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1510,(R (zp true [14,26,38] [] 0 0 (by decide)) u91 91),Z1510,Z1510⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp true [35,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk43.2.2.2.2.2.1,(zp false [9,17,20] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z812,(R (zp true [47,61] [32] 0 0 (by decide)) u126 126),Z812,Z812⟩,⟨Z1784,(R (zp true [21,35,61] [] 0 0 (by decide)) u126 126),Z1784,Z1784⟩,⟨bk49.1.1.1.2.1,(zp false [6,54] [46] 0 1 (by decide)),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3380,(R (zp false [15,29,57] [] 0 0 (by decide)) u16 16),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 14 1 (by decide)),(zp false [17,20,39] [] 0 0 (by decide)),bk65.1.1.1.1.1⟩,⟨(R u84 Z922 84),(R (zp true [7,14,22] [] 0 0 (by decide)) u87 87),(R u84 Z922 84),(R u84 Z922 84)⟩,⟨Z1853,(R (R (zp true [22,25,55] [] 0 0 (by decide)) u87 87) u90 90),Z1853,Z1853⟩,⟨bk113.1.1.1.1.1,(zp false [17,23] [40] 1 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 37 1 (by decide)),(zp false [23,29,51] [] 0 0 (by decide)),bk1.2.2.1.1.2.2⟩,⟨Z1113,(R (R (zp true [7,59,61] [] 0 0 (by decide)) u124 124) u126 126),Z1113,Z1113⟩,⟨Z2020,(R (zp true [25,37,55] [] 0 0 (by decide)) u90 90),Z2020,Z2020⟩,⟨bk113.2.2.1.1.1,(zp false [3,23,30] [] 0 0 (by decide)),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩⟩,⟨⟨Z369,(m.conC 7 (by decide)),Z369,Z369⟩,⟨Z1276,(R (R (zp true [11,37,61] [] 0 0 (by decide)) u76 76) u126 126),Z1276,Z1276⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (zp true [28,35,59] [] 0 0 (by decide)) u124 124),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨(R u64 Z2860 64),(zp false [5,33,53] [] 0 0 (by decide)),(R u64 Z2860 64),(R u64 Z2860 64)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R (R (zp true [25,61] [16] 1 0 (by decide)) u90 90) u126 126),(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1584,(zp true [14,41,47] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk109.1.2.2.2.2.1,(R (zp true [38,47,59] [] 0 0 (by decide)) u124 124),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨(R u64 Z3169 64),(R (zp false [15,17,24] [] 0 0 (by decide)) u16 16),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 20 0 (by decide)),(zp false [17,29,33] [] 0 0 (by decide)),bk1.1.2.1.2.1.1⟩,⟨(R u84 Z1022 84),(R (zp true [7,22,41] [] 0 0 (by decide)) u87 87),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1884,(R (R (zp true [22,35,61] [] 0 0 (by decide)) u87 87) u126 126),Z1884,Z1884⟩,⟨bk113.1.2.1.2.2.1,(zp false [20,54] [46] 0 1 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩⟩,⟨⟨Z270,(zb 42 1 (by decide)),(zp false [24,30,53] [] 0 0 (by decide)),Z270⟩,⟨Z1142,(R (R (zp true [11,21,22] [] 0 0 (by decide)) u76 76) u87 87),Z1142,Z1142⟩,⟨Z2051,(R (R (zp true [25,47,61] [] 0 0 (by decide)) u90 90) u126 126),Z2051,Z2051⟩,⟨Z2760,(zp false [3,33,57] [] 0 0 (by decide)),Z2760,Z2760⟩⟩,⟨⟨Z394,(R (zp true [7,61] [32] 0 1 (by decide)) u126 126),Z394,Z394⟩,⟨Z1325,(R (zp true [11,55,62] [] 0 0 (by decide)) u76 76),Z1325,Z1325⟩,⟨Z2206,(zp true [28,47,55] [] 0 0 (by decide)),Z2206,Z2206⟩,⟨bk49.2.2.2.1.2.1,(zp false [6,17,57] [] 0 0 (by decide)),bk49.2.2.2.1.2.1,bk49.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z715 78),(R (zp true [28,59] [32] 0 1 (by decide)) u124 124),(R u78 Z715 78),(R u78 Z715 78)⟩,⟨(R u96 (R u92 Z1657 92) 96),(R (zp true [21,22,35] [] 0 0 (by decide)) u87 87),(R u96 (R u92 Z1657 92) 96),(R u96 (R u92 Z1657 92) 96)⟩,⟨bk45.2.2.1.1.1,(R (zp true [41,59,62] [] 0 0 (by decide)) u124 124),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,⟨(R u64 Z3267 64),(R (zp false [15,20,24] [] 0 0 (by decide)) u16 16),(R u64 Z3267 64),(R u64 Z3267 64)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(zb 25 2 (by decide)),(zp false [18,29,54] [] 0 0 (by decide)),bk65.1.2.1.1.2.1⟩,⟨Z1044,(R (zp true [7,26,62] [] 0 0 (by decide)) u91 91),Z1044,Z1044⟩,⟨Z1943,(R (zp true [22,47,62] [] 0 0 (by decide)) u87 87),Z1943,Z1943⟩,⟨bk113.2.1.2.1.1,(zp false [30,54] [46] 0 1 (by decide)),bk113.2.1.2.1.1,bk113.2.1.2.1.1⟩⟩,⟨⟨(R u78 Z293 78),(zb 48 0 (by decide)),(zp false [29,39,57] [] 0 0 (by decide)),(R u78 Z293 78)⟩,⟨Z1160,(R (R (zp true [11,25,35] [] 0 0 (by decide)) u76 76) u90 90),Z1160,Z1160⟩,⟨Z2068,(R (zp true [26,35,41] [] 0 0 (by decide)) u91 91),Z2068,Z2068⟩,⟨Z2807,(zp false [5,17,20] [] 0 0 (by decide)),Z2807,Z2807⟩⟩,⟨⟨Z459,(zp true [14,55] [32] 0 1 (by decide)),Z459,Z459⟩,⟨Z1488,(R (zp true [14,25,35] [] 0 0 (by decide)) u90 90),Z1488,Z1488⟩,⟨bk107.1.2.1.2.2.2,(R (zp true [35,38,59] [] 0 0 (by decide)) u124 124),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2971,(zp false [6,29,57] [] 0 0 (by decide)),Z2971,Z2971⟩⟩,⟨⟨Z758,(R (zp true [38,61] [32] 0 1 (by decide)) u126 126),Z758,Z758⟩,⟨Z1755,(R (zp true [21,26,47] [] 0 0 (by decide)) u91 91),Z1755,Z1755⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [3,39] [46] 0 1 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3328,(R (zp false [15,23,54] [] 0 0 (by decide)) u16 16),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z141,(m.conC 5 (by decide)),(zp false [20,29,39] [] 0 0 (by decide)),Z141⟩,⟨Z1097,(zp true [7,38,47] [] 0 0 (by decide)),Z1097,Z1097⟩,⟨Z1983,(R (zp true [25,28,35] [] 0 0 (by decide)) u90 90),Z1983,Z1983⟩,⟨(R u84 Z2661 84),(R (zp false [3,15,29] [] 0 0 (by decide)) u16 16),(R u84 Z2661 84),(R u84 Z2661 84)⟩⟩,⟨⟨Z344,(zb 54 5 (by decide)),Z344,Z344⟩,⟨(R Z1224 u20 20),(R (R (R (zp true [11,26,61] [] 0 0 (by decide)) u76 76) u91 91) u126 126),(R Z1224 u20 20),(R Z1224 u20 20)⟩,⟨Z2090,(R (R (zp true [26,41,59] [] 0 0 (by decide)) u91 91) u124 124),Z2090,Z2090⟩,⟨Z2841,(zp false [5,23,29] [] 0 0 (by decide)),Z2841,Z2841⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (R (zp true [22,59] [16] 1 0 (by decide)) u87 87) u124 124),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨Z1516,(R (R (zp true [14,26,59] [] 0 0 (by decide)) u91 91) u124 124),Z1516,Z1516⟩,⟨bk107.2.1.2.1.2.1,(zp true [37,38,55] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨(R (R Z3047 u91 91) u124 124),(zp false [9,17,53] [] 0 0 (by decide)),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨(R u96 (R u78 Z819 78) 96),(R (zp true [55,61] [16] 1 0 (by decide)) u126 126),(R u96 (R u78 Z819 78) 96),(R u96 (R u78 Z819 78) 96)⟩,⟨Z1807,(R (zp true [21,38,61] [] 0 0 (by decide)) u126 126),Z1807,Z1807⟩,⟨bk49.1.1.2.2.2.1,(R (zp false [15,20] [40] 1 0 (by decide)) u16 16),bk49.1.1.2.2.2.1,bk49.1.1.2.2.2.1⟩,⟨Z3395,(R (zp false [15,30,54] [] 0 0 (by decide)) u16 16),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 14 5 (by decide)),(zp false [17,23,24] [] 0 0 (by decide)),bk65.1.1.1.2.2.2⟩,⟨Z953,(zp true [7,14,41] [] 0 0 (by decide)),Z953,Z953⟩,⟨Z1862,(R (R (zp true [22,26,41] [] 0 0 (by decide)) u87 87) u91 91),Z1862,Z1862⟩,⟨bk49.1.2.2.1.1,(zp false [17,29] [46] 0 1 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(zb 38 2 (by decide)),(zp false [23,30,57] [] 0 0 (by decide)),bk65.2.2.1.2.1.2⟩,⟨Z1125,(R (R (zp true [11,14,22] [] 0 0 (by decide)) u76 76) u87 87),Z1125,Z1125⟩,⟨Z2026,(R (zp true [25,38,47] [] 0 0 (by decide)) u90 90),Z2026,Z2026⟩,⟨bk113.2.1.2.2.2.2,(zp false [3,24,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩⟩,⟨⟨(R Z378 u16 16),(zb 62 0 (by decide)),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R (R Z1301 u90 90) u91 91),(R (R (zp true [11,38,61] [] 0 0 (by decide)) u76 76) u126 126),(R (R Z1301 u90 90) u91 91),(R (R Z1301 u90 90) u91 91)⟩,⟨Z2175,(zp true [28,37,47] [] 0 0 (by decide)),Z2175,Z2175⟩,⟨Z2872,(zp false [6,9,29] [] 0 0 (by decide)),Z2872,Z2872⟩⟩,⟨⟨bk109.1.1.1.2.2.2,(R (zp true [25,62] [32] 0 1 (by decide)) u90 90),bk109.1.1.1.2.2.2,bk109.1.1.1.2.2.2⟩,⟨Z1588,(zp true [14,41,62] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.2.1.1.2.1,(zp true [38,55,62] [] 0 0 (by decide)),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3176,(R (zp false [15,17,39] [] 0 0 (by decide)) u16 16),Z3176,Z3176⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 22 3 (by decide)),(zp false [17,29,54] [] 0 0 (by decide)),bk1.1.2.2.1.2.2⟩,⟨(R u92 (R u84 Z1026 84) 92),(R (R (zp true [7,22,61] [] 0 0 (by decide)) u87 87) u126 126),(R u92 (R u84 Z1026 84) 92),(R u92 (R u84 Z1026 84) 92)⟩,⟨Z1888,(R (R (zp true [22,37,61] [] 0 0 (by decide)) u87 87) u126 126),Z1888,Z1888⟩,⟨bk113.2.1.1.1.1,(zp false [23,53] [46] 0 1 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩⟩,⟨⟨(R u78 Z275 78),(zb 42 5 (by decide)),(zp false [29,30,51] [] 0 0 (by decide)),(R u78 Z275 78)⟩,⟨Z1147,(R (zp true [11,21,47] [] 0 0 (by decide)) u76 76),Z1147,Z1147⟩,⟨Z2055,(R (zp true [25,55,62] [] 0 0 (by decide)) u90 90),Z2055,Z2055⟩,⟨Z2773,(zp false [3,39,57] [] 0 0 (by decide)),Z2773,Z2773⟩⟩,⟨⟨Z402,(R (zp true [11,47] [32] 0 1 (by decide)) u76 76),Z402,Z402⟩,⟨(R Z1330 u28 28),(R (zp true [14,21,22] [] 0 0 (by decide)) u87 87),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨bk43.1.2.2.1.2.1,(R (zp true [28,55,59] [] 0 0 (by decide)) u124 124),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨bk113.2.2.2.2.1.1,(zp false [6,20,29] [] 0 0 (by decide)),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z719 78),(zp true [35,38] [32] 0 1 (by decide)),(R u78 Z719 78),(R u78 Z719 78)⟩,⟨(R u96 (R u92 Z1668 92) 96),(R (zp true [21,22,47] [] 0 0 (by decide)) u87 87),(R u96 (R u92 Z1668 92) 96),(R u96 (R u92 Z1668 92) 96)⟩,⟨bk45.2.1.2.1.2.1,(zp true [47,55,62] [] 0 0 (by decide)),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨(R u64 Z3275 64),(R (zp false [15,20,39] [] 0 0 (by decide)) u16 16),(R u64 Z3275 64),(R u64 Z3275 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.1,(zb 26 1 (by decide)),(zp false [20,23,29] [] 0 0 (by decide)),bk1.2.1.2.1.2.1⟩,⟨Z1063,(R (zp true [7,28,61] [] 0 0 (by decide)) u126 126),Z1063,Z1063⟩,⟨Z1962,(R (R (R (zp true [22,59,61] [] 0 0 (by decide)) u87 87) u124 124) u126 126),Z1962,Z1962⟩,⟨bk113.2.1.1.2.2.2,(R (zp false [3,6,15] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩⟩,⟨⟨Z309,(zb 48 5 (by decide)),(zp false [29,53,57] [] 0 0 (by decide)),Z309⟩,⟨Z1164,(R (R (zp true [11,25,47] [] 0 0 (by decide)) u76 76) u90 90),Z1164,Z1164⟩,⟨Z2077,(R (zp true [26,37,47] [] 0 0 (by decide)) u91 91),Z2077,Z2077⟩,⟨Z2815,(zp false [5,17,30] [] 0 0 (by decide)),Z2815,Z2815⟩⟩,⟨⟨Z475,(zp true [14,62] [32] 0 1 (by decide)),Z475,Z475⟩,⟨Z1494,(R (zp true [14,25,47] [] 0 0 (by decide)) u90 90),Z1494,Z1494⟩,⟨Z2242,(zp true [35,41,62] [] 0 0 (by decide)),Z2242,Z2242⟩,⟨(R (R Z2996 u90 90) u124 124),(R (zp false [9,15,17] [] 0 0 (by decide)) u16 16),(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z773,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),Z773,Z773⟩,⟨Z1771,(zp true [21,28,47] [] 0 0 (by decide)),Z1771,Z1771⟩,⟨(R Z2457 u16 16),(zp false [5,23] [40] 1 0 (by decide)),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3353,(R (zp false [15,24,53] [] 0 0 (by decide)) u16 16),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z152,(zb 33 2 (by decide)),(zp false [20,29,57] [] 0 0 (by decide)),Z152⟩,⟨Z1101,(zp true [7,41,47] [] 0 0 (by decide)),Z1101,Z1101⟩,⟨Z1988,(R (zp true [25,28,55] [] 0 0 (by decide)) u90 90),Z1988,Z1988⟩,⟨(R u84 Z2670 84),(R (zp false [3,15,53] [] 0 0 (by decide)) u16 16),(R u84 Z2670 84),(R u84 Z2670 84)⟩⟩,⟨⟨(R Z350 u87 87),(zb 57 4 (by decide)),(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R u96 Z1241 96),(R (zp true [11,28,38] [] 0 0 (by decide)) u76 76),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2094,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u91 91) u124 124),Z2094,Z2094⟩,⟨(R u64 Z2845 64),(zp false [5,23,57] [] 0 0 (by decide)),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R Z587 u16 16),(R (zp true [22,62] [16] 1 0 (by decide)) u87 87),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1526,(zp true [14,28,47] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk45.1.2.2.2.1,(zp true [37,47,55] [] 0 0 (by decide)),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,⟨Z3105,(zp false [9,23,29] [] 0 0 (by decide)),Z3105,Z3105⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (zp true [59,62] [16] 1 0 (by decide)) u124 124),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨bk107.1.1.2.2.2.2,(zp true [21,41,62] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [15,23] [46] 0 0 (by decide)) u16 16),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3412,(R (zp false [15,39,53] [] 0 0 (by decide)) u16 16),Z3412,Z3412⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 11 0 (by decide)),(zp false [17,18,20] [] 0 0 (by decide)),bk1.1.1.2.1.2.1⟩,⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [7,11,26] [] 0 0 (by decide)) u76 76) u91 91),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1840,(R (zp true [21,55,59] [] 0 0 (by decide)) u124 124),Z1840,Z1840⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [15,30] [46] 0 0 (by decide)) u16 16),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩⟩,⟨⟨(R u84 Z177 84),(zb 34 4 (by decide)),(zp false [23,24,29] [] 0 0 (by decide)),(R u84 Z177 84)⟩,⟨Z1106,(zp true [7,47,55] [] 0 0 (by decide)),Z1106,Z1106⟩,⟨Z1993,(R (zp true [25,35,47] [] 0 0 (by decide)) u90 90),Z1993,Z1993⟩,⟨bk49.2.2.1.1.1,(zp false [3,18,39] [] 0 0 (by decide)),bk49.2.2.1.1.1,bk49.2.2.1.1.1⟩⟩,⟨⟨Z356,(zb 59 2 (by decide)),Z356,Z356⟩,⟨Z1254,(R (R (zp true [11,28,61] [] 0 0 (by decide)) u76 76) u126 126),Z1254,Z1254⟩,⟨Z2099,(R (zp true [26,55,62] [] 0 0 (by decide)) u91 91),Z2099,Z2099⟩,⟨(R u64 Z2851 64),(zp false [5,29,39] [] 0 0 (by decide)),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z618,(R (zp true [25,47] [32] 0 0 (by decide)) u90 90),Z618,Z618⟩,⟨(R (R Z1543 u14 14) u32 32),(R (zp true [14,35,61] [] 0 0 (by decide)) u126 126),(R (R Z1543 u14 14) u32 32),(R (R Z1543 u14 14) u32 32)⟩,⟨bk45.1.2.2.1.1,(R (R (zp true [37,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [9,29,33] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 17 4 (by decide)),(zp false [17,23,53] [] 0 0 (by decide)),bk65.1.1.2.2.2.2⟩,⟨(R Z960 u20 20),(zp true [7,21,41] [] 0 0 (by decide)),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1875,(R (zp true [22,28,37] [] 0 0 (by decide)) u87 87),Z1875,Z1875⟩,⟨bk49.1.2.2.1.2.1,(zp false [17,57] [46] 0 1 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zb 41 0 (by decide)),(zp false [23,53,54] [] 0 0 (by decide)),bk65.2.2.1.2.2.2⟩,⟨Z1130,(R (zp true [11,14,37] [] 0 0 (by decide)) u76 76),Z1130,Z1130⟩,⟨Z2043,(R (zp true [25,41,47] [] 0 0 (by decide)) u90 90),Z2043,Z2043⟩,⟨Z2750,(zp false [3,29,51] [] 0 0 (by decide)),Z2750,Z2750⟩⟩,⟨⟨Z383,(zb 62 5 (by decide)),Z383,Z383⟩,⟨Z1312,(R (zp true [11,41,62] [] 0 0 (by decide)) u76 76),Z1312,Z1312⟩,⟨Z2197,(R (zp true [28,38,59] [] 0 0 (by decide)) u124 124),Z2197,Z2197⟩,⟨Z2885,(R (zp false [6,15,33] [] 0 0 (by decide)) u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z705 78),(R (R (zp true [26,61] [16] 1 0 (by decide)) u91 91) u126 126),(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u96 Z1601 96),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨bk109.1.2.1.2.2.1,(R (zp true [41,47,59] [] 0 0 (by decide)) u124 124),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3258 u128 128),(R (zp false [15,18,20] [] 0 0 (by decide)) u16 16),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 23 5 (by decide)),(zp false [18,23,29] [] 0 0 (by decide)),bk65.1.2.1.1.2.2⟩,⟨(R u84 Z1031 84),(R (R (zp true [7,25,59] [] 0 0 (by decide)) u90 90) u124 124),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨bk45.1.1.2.2.2.1,(R (zp true [22,41,47] [] 0 0 (by decide)) u87 87),bk45.1.1.2.2.2.1,bk45.1.1.2.2.2.1⟩,⟨bk49.2.1.2.1.2.1,(zp false [29,39] [46] 0 1 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩⟩,⟨⟨Z285,(m.conC 4 (by decide)),(zp false [29,33,51] [] 0 0 (by decide)),Z285⟩,⟨Z1153,(R (R (R (zp true [11,22,26] [] 0 0 (by decide)) u76 76) u87 87) u91 91),Z1153,Z1153⟩,⟨Z2060,(R (zp true [26,28,37] [] 0 0 (by decide)) u91 91),Z2060,Z2060⟩,⟨Z2783,(R (zp false [5,15,17] [] 0 0 (by decide)) u16 16),Z2783,Z2783⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (zp true [11,62] [16] 1 0 (by decide)) u76 76),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R Z1383 u28 28),(R (R (zp true [14,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨bk107.1.2.2.2.2.2,(R (zp true [28,61,62] [] 0 0 (by decide)) u126 126),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2942,(zp false [6,24,57] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨Z724,(zp true [37,47] [32] 0 1 (by decide)),Z724,Z724⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (zp true [21,25,37] [] 0 0 (by decide)) u90 90),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R (zp true [55,59,62] [] 0 0 (by decide)) u124 124),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3318,(R (zp false [15,23,24] [] 0 0 (by decide)) u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(zb 28 1 (by decide)),(zp false [20,23,57] [] 0 0 (by decide)),bk65.2.1.2.1.1⟩,⟨(R Z1089 u87 87),(zp true [7,35,55] [] 0 0 (by decide)),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨Z1972,(R (R (zp true [25,26,38] [] 0 0 (by decide)) u90 90) u91 91),Z1972,Z1972⟩,⟨Z2642,(zp false [3,6,39] [] 0 0 (by decide)),Z2642,Z2642⟩⟩,⟨⟨Z323,(zb 51 5 (by decide)),Z323,Z323⟩,⟨Z1172,(R (R (zp true [11,26,28] [] 0 0 (by decide)) u76 76) u91 91),Z1172,Z1172⟩,⟨Z2083,(R (zp true [26,38,41] [] 0 0 (by decide)) u91 91),Z2083,Z2083⟩,⟨Z2834,(zp false [5,20,23] [] 0 0 (by decide)),Z2834,Z2834⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R (zp true [21,59] [32] 0 1 (by decide)) u124 124),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1503,(R (zp true [14,26,28] [] 0 0 (by decide)) u91 91),Z1503,Z1503⟩,⟨bk43.2.1.2.2.2.1,(R (zp true [35,55,59] [] 0 0 (by decide)) u124 124),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [9,15,30] [] 0 0 (by decide)) u16 16),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨(R u96 (R u78 Z806 78) 96),(R (zp true [47,59] [32] 0 1 (by decide)) u124 124),(R u96 (R u78 Z806 78) 96),(R u96 (R u78 Z806 78) 96)⟩,⟨Z1780,(zp true [21,35,47] [] 0 0 (by decide)),Z1780,Z1780⟩,⟨(R Z2485 u128 128),(zp false [6,20] [46] 0 1 (by decide)),(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3372,(R (zp false [15,29,51] [] 0 0 (by decide)) u16 16),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 11 4 (by decide)),(zp false [17,20,24] [] 0 0 (by decide)),bk65.1.1.1.1.2.1⟩,⟨(R Z906 u20 20),(R (R (zp true [7,11,59] [] 0 0 (by decide)) u76 76) u124 124),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1847,(R (zp true [21,61,62] [] 0 0 (by decide)) u126 126),Z1847,Z1847⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [15,53] [46] 0 1 (by decide)) u16 16),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩⟩,⟨⟨(R Z189 u76 76),(zb 35 2 (by decide)),(zp false [23,29,30] [] 0 0 (by decide)),(R Z189 u76 76)⟩,⟨Z1110,(R (zp true [7,55,59] [] 0 0 (by decide)) u124 124),Z1110,Z1110⟩,⟨Z2006,(R (zp true [25,35,62] [] 0 0 (by decide)) u90 90),Z2006,Z2006⟩,⟨bk113.2.2.1.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩⟩,⟨⟨Z363,(m.conC 0 (by decide)),Z363,Z363⟩,⟨Z1267,(R (R (zp true [11,35,61] [] 0 0 (by decide)) u76 76) u126 126),Z1267,Z1267⟩,⟨(R u45 bk43.1.2.1.2.1.1 45),(zp true [28,35,41] [] 0 0 (by decide)),(R u45 bk43.1.2.1.2.1.1 45),(R u45 bk43.1.2.1.2.1.1 45)⟩,⟨(R u64 Z2855 64),(zp false [5,29,57] [] 0 0 (by decide)),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R (zp true [25,59] [32] 0 0 (by decide)) u90 90) u124 124),(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u96 (R u78 Z1559 78) 96),(R (zp true [14,38,59] [] 0 0 (by decide)) u124 124),(R u96 (R u78 Z1559 78) 96),(R u96 (R u78 Z1559 78) 96)⟩,⟨bk45.2.1.1.2.2.2,(R (zp true [38,41,59] [] 0 0 (by decide)) u124 124),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨bk109.2.2.1.2.1,(R (zp false [15,17,18] [] 0 0 (by decide)) u16 16),bk109.2.2.1.2.1,bk109.2.2.1.2.1⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 18 2 (by decide)),(zp false [17,24,53] [] 0 0 (by decide)),bk1.1.2.1.2.1.2⟩,⟨(R u84 Z1018 84),(R (R (zp true [7,22,25] [] 0 0 (by decide)) u87 87) u90 90),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1880,(R (R (zp true [22,28,61] [] 0 0 (by decide)) u87 87) u126 126),Z1880,Z1880⟩,⟨bk113.1.2.2.1.1,(zp false [20,29] [46] 0 1 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩⟩,⟨⟨Z247,(zb 41 4 (by decide)),(zp false [24,29,53] [] 0 0 (by decide)),Z247⟩,⟨Z1139,(R (zp true [11,14,55] [] 0 0 (by decide)) u76 76),Z1139,Z1139⟩,⟨Z2048,(R (zp true [25,41,62] [] 0 0 (by decide)) u90 90),Z2048,Z2048⟩,⟨Z2756,(zp false [3,30,39] [] 0 0 (by decide)),Z2756,Z2756⟩⟩,⟨⟨Z390,(zp true [7,47] [32] 0 1 (by decide)),Z390,Z390⟩,⟨Z1316,(R (zp true [11,47,62] [] 0 0 (by decide)) u76 76),Z1316,Z1316⟩,⟨Z2202,(R (zp true [28,41,59] [] 0 0 (by decide)) u124 124),Z2202,Z2202⟩,⟨(R Z2891 u128 128),(R (zp false [6,15,54] [] 0 0 (by decide)) u16 16),(R Z2891 u128 128),(R Z2891 u128 128)⟩⟩,⟨⟨(R u78 Z711 78),(zp true [28,47] [32] 0 1 (by decide)),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R (R Z1624 u87 87) u91 91),(R (zp true [14,59,62] [] 0 0 (by decide)) u124 124),(R (R Z1624 u87 87) u91 91),(R (R Z1624 u87 87) u91 91)⟩,⟨(R u109 Z2328 109),(R (zp true [41,55,61] [] 0 0 (by decide)) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3263,(R (zp false [15,18,54] [] 0 0 (by decide)) u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 24 4 (by decide)),(zp false [18,29,39] [] 0 0 (by decide)),bk65.1.2.2.1.1⟩,⟨(R u92 (R u84 Z1035 84) 92),(R (zp true [7,26,47] [] 0 0 (by decide)) u91 91),(R u92 (R u84 Z1035 84) 92),(R u92 (R u84 Z1035 84) 92)⟩,⟨bk109.1.1.2.2.2.2,(R (zp true [22,47,55] [] 0 0 (by decide)) u87 87),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨bk49.2.1.1.1.2.1,(zp false [29,54] [40] 1 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩⟩,⟨⟨Z289,(zb 47 4 (by decide)),(zp false [29,39,51] [] 0 0 (by decide)),Z289⟩,⟨Z1157,(R (R (zp true [11,22,62] [] 0 0 (by decide)) u76 76) u87 87),Z1157,Z1157⟩,⟨Z2064,(R (zp true [26,28,55] [] 0 0 (by decide)) u91 91),Z2064,Z2064⟩,⟨Z2787,(R (zp false [5,15,30] [] 0 0 (by decide)) u16 16),Z2787,Z2787⟩⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [14,37] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1471,(R (R (zp true [14,22,61] [] 0 0 (by decide)) u87 87) u126 126),Z1471,Z1471⟩,⟨bk107.1.2.2.1.2.2,(R (zp true [35,37,59] [] 0 0 (by decide)) u124 124),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2962,(zp false [6,29,51] [] 0 0 (by decide)),Z2962,Z2962⟩⟩,⟨⟨(R Z749 u16 16),(zp true [38,47] [32] 0 1 (by decide)),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1742,(R (R (zp true [21,25,61] [] 0 0 (by decide)) u90 90) u126 126),Z1742,Z1742⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [3,15] [46] 0 0 (by decide)) u16 16),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3325,(R (zp false [15,23,39] [] 0 0 (by decide)) u16 16),Z3325,Z3325⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 29 0 (by decide)),(zp false [20,24,57] [] 0 0 (by decide)),bk65.2.1.1.2.2.1⟩,⟨(R Z1094 u87 87),(zp true [7,37,47] [] 0 0 (by decide)),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1979,(R (R (R (zp true [25,26,59] [] 0 0 (by decide)) u90 90) u91 91) u124 124),Z1979,Z1979⟩,⟨(R Z2652 u20 20),(R (zp false [3,15,20] [] 0 0 (by decide)) u16 16),(R Z2652 u20 20),(R Z2652 u20 20)⟩⟩,⟨⟨Z333,(zb 53 5 (by decide)),Z333,Z333⟩,⟨Z1211,(R (R (zp true [11,26,47] [] 0 0 (by decide)) u76 76) u91 91),Z1211,Z1211⟩,⟨Z2087,(R (zp true [26,38,62] [] 0 0 (by decide)) u91 91),Z2087,Z2087⟩,⟨(R Z2838 u87 87),(zp false [5,20,53] [] 0 0 (by decide)),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (zp true [22,47] [16] 1 0 (by decide)) u87 87),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1513,(R (zp true [14,26,41] [] 0 0 (by decide)) u91 91),Z1513,Z1513⟩,⟨bk43.2.1.1.2.2.1,(R (zp true [35,59,62] [] 0 0 (by decide)) u124 124),bk43.2.1.1.2.2.1,bk43.2.1.1.2.2.1⟩,⟨bk43.2.2.1.2.2.1,(zp false [9,17,23] [] 0 0 (by decide)),bk43.2.2.1.2.2.1,bk43.2.2.1.2.2.1⟩⟩,⟨⟨(R u96 Z813 96),(R (zp true [47,61] [32] 0 1 (by decide)) u126 126),(R u96 Z813 96),(R u96 Z813 96)⟩,⟨bk43.1.1.2.1.2.2,(R (zp true [21,37,61] [] 0 0 (by decide)) u126 126),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨bk49.1.1.1.2.2.1,(zp false [9,57] [46] 0 0 (by decide)),bk49.1.1.1.2.2.1,bk49.1.1.1.2.2.1⟩,⟨Z3382,(R (zp false [15,30,33] [] 0 0 (by decide)) u16 16),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 14 2 (by decide)),(zp false [17,20,51] [] 0 0 (by decide)),bk65.1.1.1.1.2.2⟩,⟨(R u84 Z925 84),(R (zp true [7,14,25] [] 0 0 (by decide)) u90 90),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨Z1856,(R (R (R (zp true [22,25,59] [] 0 0 (by decide)) u87 87) u90 90) u124 124),Z1856,Z1856⟩,⟨(R u113 Z2521 113),(zp false [17,23] [46] 0 1 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(zb 37 3 (by decide)),(zp false [23,29,53] [] 0 0 (by decide)),bk1.2.2.1.2.2.2⟩,⟨Z1114,(R (zp true [7,59,62] [] 0 0 (by decide)) u124 124),Z1114,Z1114⟩,⟨Z2021,(R (R (zp true [25,37,59] [] 0 0 (by decide)) u90 90) u124 124),Z2021,Z2021⟩,⟨bk113.2.2.2.1.1,(zp false [3,23,39] [] 0 0 (by decide)),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩⟩,⟨⟨Z372,(zb 61 2 (by decide)),Z372,Z372⟩,⟨Z1278,(R (zp true [11,37,62] [] 0 0 (by decide)) u76 76),Z1278,Z1278⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp true [28,35,61] [] 0 0 (by decide)) u126 126),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨Z2867,(zp false [5,33,57] [] 0 0 (by decide)),Z2867,Z2867⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [25,61] [32] 0 0 (by decide)) u90 90) u126 126),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1585,(zp true [14,41,55] [] 0 0 (by decide)),Z1585,Z1585⟩,⟨bk109.1.2.2.2.1,(R (zp true [38,47,61] [] 0 0 (by decide)) u126 126),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨(R u64 Z3171 64),(R (zp false [15,17,29] [] 0 0 (by decide)) u16 16),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(zb 20 1 (by decide)),(zp false [17,29,39] [] 0 0 (by decide)),bk1.1.2.2.1.2.1⟩,⟨(R u92 (R u84 Z1023 84) 92),(R (zp true [7,22,47] [] 0 0 (by decide)) u87 87),(R u92 (R u84 Z1023 84) 92),(R u92 (R u84 Z1023 84) 92)⟩,⟨Z1885,(R (zp true [22,35,62] [] 0 0 (by decide)) u87 87),Z1885,Z1885⟩,⟨bk113.1.2.2.2.2.1,(zp false [23,29] [40] 1 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩⟩,⟨⟨(R Z271 u14 14),(zb 42 2 (by decide)),(zp false [24,30,57] [] 0 0 (by decide)),(R Z271 u14 14)⟩,⟨Z1143,(R (R (zp true [11,21,26] [] 0 0 (by decide)) u76 76) u91 91),Z1143,Z1143⟩,⟨Z2052,(R (zp true [25,47,62] [] 0 0 (by decide)) u90 90),Z2052,Z2052⟩,⟨Z2763,(zp false [3,39,51] [] 0 0 (by decide)),Z2763,Z2763⟩⟩,⟨⟨Z395,(R (zp true [11,14] [32] 0 1 (by decide)) u76 76),Z395,Z395⟩,⟨Z1326,(R (R (R (zp true [11,59,61] [] 0 0 (by decide)) u76 76) u124 124) u126 126),Z1326,Z1326⟩,⟨bk43.1.2.2.2.2.2,(R (zp true [28,47,59] [] 0 0 (by decide)) u124 124),bk43.1.2.2.2.2.2,bk43.1.2.2.2.2.2⟩,⟨bk49.2.2.2.1.1,(zp false [6,18,29] [] 0 0 (by decide)),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨(R u78 Z716 78),(R (zp true [28,61] [16] 1 0 (by decide)) u126 126),(R u78 Z716 78),(R u78 Z716 78)⟩,⟨(R u96 Z1659 96),(R (zp true [21,22,37] [] 0 0 (by decide)) u87 87),(R u96 Z1659 96),(R u96 Z1659 96)⟩,⟨bk45.2.2.1.1.2.2,(R (zp true [41,61,62] [] 0 0 (by decide)) u126 126),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,⟨(R u64 Z3269 64),(R (zp false [15,20,29] [] 0 0 (by decide)) u16 16),(R u64 Z3269 64),(R u64 Z3269 64)⟩⟩⟩,⟨⟨⟨Z88,(zb 25 4 (by decide)),(zp false [18,29,57] [] 0 0 (by decide)),Z88⟩,⟨Z1045,(zp true [7,28,41] [] 0 0 (by decide)),Z1045,Z1045⟩,⟨Z1949,(R (R (zp true [22,55,59] [] 0 0 (by decide)) u87 87) u124 124),Z1949,Z1949⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [3,5,15] [] 0 0 (by decide)) u16 16),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩⟩,⟨⟨Z296,(zb 48 1 (by decide)),(zp false [29,51,53] [] 0 0 (by decide)),Z296⟩,⟨Z1161,(R (R (zp true [11,25,37] [] 0 0 (by decide)) u76 76) u90 90),Z1161,Z1161⟩,⟨Z2069,(R (R (zp true [26,35,59] [] 0 0 (by decide)) u91 91) u124 124),Z2069,Z2069⟩,⟨Z2808,(zp false [5,17,23] [] 0 0 (by decide)),Z2808,Z2808⟩⟩,⟨⟨Z463,(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),Z463,Z463⟩,⟨Z1489,(R (zp true [14,25,37] [] 0 0 (by decide)) u90 90),Z1489,Z1489⟩,⟨bk107.1.2.1.2.2.1,(R (zp true [35,38,61] [] 0 0 (by decide)) u126 126),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨(R (R Z2993 u124 124) u126 126),(zp false [6,30,57] [] 0 0 (by decide)),(R (R Z2993 u124 124) u126 126),(R (R Z2993 u124 124) u126 126)⟩⟩,⟨⟨Z764,(zp true [41,47] [16] 1 0 (by decide)),Z764,Z764⟩,⟨Z1756,(R (R (zp true [21,26,59] [] 0 0 (by decide)) u91 91) u124 124),Z1756,Z1756⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,57] [46] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3337,(R (zp false [15,23,57] [] 0 0 (by decide)) u16 16),Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z146,(m.conC 11 (by decide)),(zp false [20,29,51] [] 0 0 (by decide)),Z146⟩,⟨Z1098,(zp true [7,38,55] [] 0 0 (by decide)),Z1098,Z1098⟩,⟨Z1984,(R (zp true [25,28,38] [] 0 0 (by decide)) u90 90),Z1984,Z1984⟩,⟨(R u84 Z2664 84),(R (zp false [3,15,30] [] 0 0 (by decide)) u16 16),(R u84 Z2664 84),(R u84 Z2664 84)⟩⟩,⟨⟨(R Z347 u87 87),(m.conC 9 (by decide)),(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1226 u20 20) u32 32),(R (R (zp true [11,26,62] [] 0 0 (by decide)) u76 76) u91 91),(R (R Z1226 u20 20) u32 32),(R (R Z1226 u20 20) u32 32)⟩,⟨Z2091,(R (R (zp true [26,41,61] [] 0 0 (by decide)) u91 91) u126 126),Z2091,Z2091⟩,⟨(R u64 Z2842 64),(zp false [5,23,30] [] 0 0 (by decide)),(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R (zp true [22,59] [32] 0 1 (by decide)) u87 87) u124 124),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨Z1517,(R (R (zp true [14,26,61] [] 0 0 (by decide)) u91 91) u126 126),Z1517,Z1517⟩,⟨bk107.2.1.2.2.2.1,(zp true [37,41,55] [] 0 0 (by decide)),bk107.2.1.2.2.2.1,bk107.2.1.2.2.2.1⟩,⟨(R u64 Z3063 64),(zp false [9,17,57] [] 0 0 (by decide)),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u96 Z823 96),(R (zp true [55,61] [32] 0 1 (by decide)) u126 126),(R u96 Z823 96),(R u96 Z823 96)⟩,⟨bk107.1.1.2.1.2.2,(zp true [21,41,47] [] 0 0 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨(R u49 Z2505 49),(R (zp false [15,20] [46] 0 1 (by decide)) u16 16),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3399,(R (zp false [15,30,57] [] 0 0 (by decide)) u16 16),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 17 0 (by decide)),(zp false [17,23,29] [] 0 0 (by decide)),bk65.1.1.2.1.1⟩,⟨Z954,(zp true [7,14,47] [] 0 0 (by decide)),Z954,Z954⟩,⟨Z1863,(R (R (R (zp true [22,26,59] [] 0 0 (by decide)) u87 87) u91 91) u124 124),Z1863,Z1863⟩,⟨bk49.1.2.1.2.2.1,(zp false [17,39] [40] 1 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(zb 38 3 (by decide)),(zp false [23,33,57] [] 0 0 (by decide)),bk65.2.2.1.1.2.1⟩,⟨Z1126,(R (R (zp true [11,14,25] [] 0 0 (by decide)) u76 76) u90 90),Z1126,Z1126⟩,⟨Z2029,(R (zp true [25,38,55] [] 0 0 (by decide)) u90 90),Z2029,Z2029⟩,⟨bk113.2.1.2.2.2.1,(zp false [3,24,57] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩⟩,⟨⟨(R Z379 u16 16),(m.conC 6 (by decide)),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R (R Z1302 u90 90) u91 91),(R (zp true [11,38,62] [] 0 0 (by decide)) u76 76),(R (R Z1302 u90 90) u91 91),(R (R Z1302 u90 90) u91 91)⟩,⟨Z2176,(R (zp true [28,37,59] [] 0 0 (by decide)) u124 124),Z2176,Z2176⟩,⟨Z2876,(R (zp false [6,15,17] [] 0 0 (by decide)) u16 16),Z2876,Z2876⟩⟩,⟨⟨bk109.1.1.1.2.2.1,(R (zp true [26,47] [16] 1 0 (by decide)) u91 91),bk109.1.1.1.2.2.1,bk109.1.1.1.2.2.1⟩,⟨Z1589,(zp true [14,47,55] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.2.1.1.2.2.2,(R (R (zp true [38,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3183,(R (zp false [15,17,51] [] 0 0 (by decide)) u16 16),Z3183,Z3183⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 23 0 (by decide)),(zp false [17,29,57] [] 0 0 (by decide)),bk1.1.2.2.2.1.1⟩,⟨(R u84 Z1027 84),(R (zp true [7,25,28] [] 0 0 (by decide)) u90 90),(R u84 Z1027 84),(R u84 Z1027 84)⟩,⟨Z1889,(R (zp true [22,37,62] [] 0 0 (by decide)) u87 87),Z1889,Z1889⟩,⟨bk113.1.2.2.2.2.2,(zp false [24,29] [46] 0 1 (by decide)),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩⟩,⟨⟨Z277,(zb 44 0 (by decide)),(zp false [29,30,53] [] 0 0 (by decide)),Z277⟩,⟨Z1149,(R (R (zp true [11,21,59] [] 0 0 (by decide)) u76 76) u124 124),Z1149,Z1149⟩,⟨Z2056,(R (R (R (zp true [25,59,61] [] 0 0 (by decide)) u90 90) u124 124) u126 126),Z2056,Z2056⟩,⟨Z2776,(R (zp false [5,6,15] [] 0 0 (by decide)) u16 16),Z2776,Z2776⟩⟩,⟨⟨Z403,(R (R (zp true [11,59] [16] 0 0 (by decide)) u76 76) u124 124),Z403,Z403⟩,⟨(R Z1331 u28 28),(R (zp true [14,21,26] [] 0 0 (by decide)) u91 91),(R Z1331 u28 28),(R Z1331 u28 28)⟩,⟨bk43.1.2.2.1.1,(R (zp true [28,55,61] [] 0 0 (by decide)) u126 126),bk43.1.2.2.1.1,bk43.1.2.2.1.1⟩,⟨bk113.2.2.2.1.2.1,(zp false [6,20,57] [] 0 0 (by decide)),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨(R u78 Z720 78),(zp true [35,47] [32] 0 1 (by decide)),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R (R u96 Z1675 96) u128 128),(R (zp true [21,22,55] [] 0 0 (by decide)) u87 87),(R (R u96 Z1675 96) u128 128),(R (R u96 Z1675 96) u128 128)⟩,⟨bk109.2.2.1.1.1,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u124 124) u126 126),bk109.2.2.1.1.1,bk109.2.2.1.1.1⟩,⟨(R u64 Z3276 64),(R (zp false [15,20,51] [] 0 0 (by decide)) u16 16),(R u64 Z3276 64),(R u64 Z3276 64)⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 26 2 (by decide)),(zp false [20,23,30] [] 0 0 (by decide)),bk1.2.1.1.2.1.2⟩,⟨Z1064,(zp true [7,28,62] [] 0 0 (by decide)),Z1064,Z1064⟩,⟨Z1964,(R (R (zp true [22,59,62] [] 0 0 (by decide)) u87 87) u124 124),Z1964,Z1964⟩,⟨bk113.2.1.1.1.2.1,(zp false [3,6,20] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩⟩,⟨⟨Z310,(zb 51 0 (by decide)),(zp false [29,54,57] [] 0 0 (by decide)),Z310⟩,⟨Z1165,(R (R (zp true [11,25,55] [] 0 0 (by decide)) u76 76) u90 90),Z1165,Z1165⟩,⟨Z2078,(R (zp true [26,37,55] [] 0 0 (by decide)) u91 91),Z2078,Z2078⟩,⟨Z2816,(zp false [5,17,51] [] 0 0 (by decide)),Z2816,Z2816⟩⟩,⟨⟨Z479,(zp true [21,37] [16] 1 0 (by decide)),Z479,Z479⟩,⟨Z1496,(R (zp true [14,25,55] [] 0 0 (by decide)) u90 90),Z1496,Z1496⟩,⟨bk43.2.1.2.1.2.2,(zp true [35,47,55] [] 0 0 (by decide)),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,⟨(R (R Z2997 u90 90) u126 126),(R (zp false [9,15,20] [] 0 0 (by decide)) u16 16),(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z774,(R (zp true [41,61] [16] 1 0 (by decide)) u126 126),Z774,Z774⟩,⟨Z1772,(R (zp true [21,28,59] [] 0 0 (by decide)) u124 124),Z1772,Z1772⟩,⟨Z2479,(zp false [5,23] [46] 0 1 (by decide)),Z2479,Z2479⟩,⟨Z3357,(R (zp false [15,24,57] [] 0 0 (by decide)) u16 16),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z159,(zb 33 3 (by decide)),(zp false [20,30,57] [] 0 0 (by decide)),Z159⟩,⟨Z1102,(zp true [7,41,55] [] 0 0 (by decide)),Z1102,Z1102⟩,⟨Z1989,(R (R (zp true [25,28,59] [] 0 0 (by decide)) u90 90) u124 124),Z1989,Z1989⟩,⟨(R u84 Z2673 84),(R (zp false [3,15,57] [] 0 0 (by decide)) u16 16),(R u84 Z2673 84),(R u84 Z2673 84)⟩⟩,⟨⟨(R Z351 u87 87),(zb 57 5 (by decide)),(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R u96 Z1242 96),(R (zp true [11,28,41] [] 0 0 (by decide)) u76 76),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2095,(R (R (zp true [26,47,61] [] 0 0 (by decide)) u91 91) u126 126),Z2095,Z2095⟩,⟨Z2846,(zp false [5,24,30] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨Z1528,(zp true [14,28,55] [] 0 0 (by decide)),Z1528,Z1528⟩,⟨bk45.2.1.1.1.1,(R (zp true [37,47,59] [] 0 0 (by decide)) u124 124),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨bk45.2.2.2.2.1.1,(zp false [9,23,53] [] 0 0 (by decide)),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(R (zp true [59,62] [32] 0 1 (by decide)) u124 124),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨bk107.1.1.2.2.2.1,(zp true [21,47,55] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [15,23] [46] 0 1 (by decide)) u16 16),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3415,(R (zp false [15,39,54] [] 0 0 (by decide)) u16 16),Z3415,Z3415⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
