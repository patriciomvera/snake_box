import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s42202 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 68727329366077) (lf 8781695092272004923406) (lf 90119)) (node (lf 100616656707719) (lf 927848737836482614) (lf 100616656707719) (lf 100616656707719)) (node (lf 1423205656064114732) (lf 918828887084220460) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 2056395) (lf 1062965522348212272) (lf 2056395) (lf 2056395))) (node (node (lf 7379454317793297612932) (lf 3195173) (lf 8707628904894762926116) (lf 7379454317793297612932)) (node (lf 90068884532267569981440010) (lf 7600815246673852039192) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412670172896167502018) (lf 918839882200645678) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15906709733) (lf 1071944681372106760) (lf 15906709733) (lf 15906709733))) (node (node (lf 1243039678052057092) (lf 3408207) (lf 882798990016872490) (lf 1243039678052057092)) (node (lf 1450033) (lf 9298167903037351002136) (lf 1450033) (lf 1450033)) (node (lf 121510062301381) (lf 8265042167208377647162) (lf 121510062301381) (lf 121510062301381)) (node (lf 9224444023324234301610) (lf 792714901499052044) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 12550660251) (lf 3244417) (lf 12550660251) (lf 12550660251)) (node (lf 1515577) (lf 9298167906335885885470) (lf 1515577) (lf 1515577)) (node (lf 9003002018649834406084) (lf 9298276029010826690656) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 13724936103172250566740) (lf 1062953972912341004) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 873778601320824964) (lf 137455464202430) (lf 828753601639153702) (lf 873778601320824964)) (node (lf 31338833174537) (lf 1008913531800387648) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691405471) (lf 7379535393577343860780) (lf 106115691405471) (lf 106115691405471)) (node (lf 16980353237) (lf 127557509644348) (lf 16980353237) (lf 16980353237))) (node (node (lf 5167751181) (lf 3440943) (lf 1044925280483246116) (lf 5167751181)) (node (lf 59926403964965) (lf 819738698689396760) (lf 59926403964965) (lf 59926403964965)) (node (lf 40136939708425) (lf 1008919572671741998) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040927463) (lf 9002758780282980319240) (lf 16040927463) (lf 16040927463))) (node (node (lf 3691192343) (lf 3391835) (lf 8560118009296671146032) (lf 3691192343)) (node (lf 11289668611578869858322) (lf 7527046288075924013086) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 100949364644899552838074382) (lf 7822320312737077985344) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16980484301) (lf 765702099425329164) (lf 16980484301) (lf 16980484301))) (node (node (lf 86441664369572064459407374) (lf 1135014318682636312) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 12416639129) (lf 900812289283047464) (lf 12416639129) (lf 12416639129)) (node (lf 1777875) (lf 116009482878988) (lf 1777875) (lf 1777875)) (node (lf 16443547861) (lf 1044923084010487822) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 13221798021) (lf 3326211) (lf 1044931881311469616) (lf 13221798021)) (node (lf 101716168335525) (lf 954876383787122766) (lf 101716168335525) (lf 101716168335525)) (node (lf 4362592305) (lf 8265042159511796252716) (lf 4362592305) (lf 4362592305)) (node (lf 123709555343520) (lf 792708304429219848) (lf 123709555343520) (lf 123709555343520))) (node (node (lf 113260302033030) (lf 3277113) (lf 9002803832771928522790) (lf 113260302033030)) (node (lf 130303739125925) (lf 9297978751853001097240) (lf 130303739125925) (lf 130303739125925)) (node (lf 119310502109321) (lf 7379562420672666271798) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712016103) (lf 828737102253850632) (lf 16712016103) (lf 16712016103))) (node (node (lf 10330573028832560988180) (lf 3228009) (lf 8707800049377184710706) (lf 10330573028832560988180)) (node (lf 16443187365) (lf 7822239229252087496734) (lf 16443187365) (lf 16443187365)) (node (lf 6510223439) (lf 9150593972437638709312) (lf 6510223439) (lf 6510223439)) (node (lf 16040911055) (lf 828755793682972684) (lf 16040911055) (lf 16040911055))) (node (node (lf 123708011454623) (lf 878301994170105896) (lf 123708011454623) (lf 123708011454623)) (node (lf 136901614182553) (lf 8264979106917989695528) (lf 136901614182553) (lf 136901614182553)) (node (lf 6510288969) (lf 950352989795991572) (lf 6510288969) (lf 6510288969)) (node (lf 66528440295481) (lf 765690006005432334) (lf 66528440295481) (lf 66528440295481)))) (node (node (node (lf 1122313) (lf 3277077) (lf 1099005863165591656) (lf 1122313)) (node (lf 128105521225897) (lf 6862900447727854010392) (lf 128105521225897) (lf 128105521225897)) (node (lf 565315) (lf 9298167914032467279916) (lf 565315) (lf 565315)) (node (lf 1892547) (lf 8559928836122088685576) (lf 1892547) (lf 1892547))) (node (node (lf 1225023082331209736) (lf 3547567) (lf 7674728331454972461094) (lf 1225023082331209736)) (node (lf 61027123601455) (lf 7600959361861928157208) (lf 61027123601455) (lf 61027123601455)) (node (lf 13758980235) (lf 9150512902146787754038) (lf 13758980235) (lf 13758980235)) (node (lf 9150634525732254580904) (lf 8560226073697495678984) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 119309428007049) (lf 3228021) (lf 936856480001851452) (lf 119309428007049)) (node (lf 93696104730989123407855638) (lf 9150449838557864919070) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 8265069198701746569292) (lf 696403) (lf 696403)) (node (lf 129757943038128) (lf 1062946276330831884) (lf 129757943038128) (lf 129757943038128))) (node (node (lf 11611218085) (lf 954870334929666092) (lf 11611218085) (lf 11611218085)) (node (lf 105015911211163) (lf 8265060171711282511912) (lf 105015911211163) (lf 105015911211163)) (node (lf 9150593986187708924056) (lf 1098994318696153126) (lf 9150593986187708924056) (lf 9150593986187708924056)) (node (lf 8389615675) (lf 8707691943194918322190) (lf 8389615675) (lf 8389615675))))) (node (node (node (node (lf 548875) (lf 139105000128748) (lf 765693304540315668) (lf 548875)) (node (lf 126456052383911) (lf 878307492936286266) (lf 126456052383911) (lf 126456052383911)) (node (lf 35738356244527) (lf 1116987273641312300) (lf 35738356244527) (lf 35738356244527)) (node (lf 1810525) (lf 1044951123972915250) (lf 1810525) (lf 1810525))) (node (node (lf 1006739467) (lf 3326245) (lf 7674638258362913259556) (lf 1006739467)) (node (lf 102266125508746) (lf 9297915701458217795608) (lf 102266125508746) (lf 102266125508746)) (node (lf 8412670172895966150788) (lf 1116998268757737518) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16443613413) (lf 738665109706276872) (lf 16443613413) (lf 16443613413))) (node (node (lf 14295408787) (lf 3539279) (lf 1071950177185005610) (lf 14295408787)) (node (lf 3288719401) (lf 6715371534432717832222) (lf 3288719401) (lf 3288719401)) (node (lf 8707854109071898132676) (lf 7822338323837052616762) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13429720636300764741676) (lf 91270202834956) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 14832378005) (lf 878296495538143256) (lf 14832378005) (lf 14832378005)) (node (lf 31339772715033) (lf 6862963506918730334248) (lf 31339772715033) (lf 31339772715033)) (node (lf 729171) (lf 950350789967396872) (lf 729171) (lf 729171)) (node (lf 139104664576213) (lf 1098986069003108364) (lf 139104664576213) (lf 139104664576213)))) (node (node (node (lf 4630585349) (lf 8120967233) (lf 1044926383753330726) (lf 4630585349)) (node (lf 26940786647049) (lf 927851487487967304) (lf 26940786647049) (lf 26940786647049)) (node (lf 12953575583) (lf 9150422824656682041388) (lf 12953575583) (lf 12953575583)) (node (lf 2072797) (lf 950373883738456132) (lf 2072797) (lf 2072797))) (node (node (lf 3154239499) (lf 3211569) (lf 8707718976887310499876) (lf 3154239499)) (node (lf 33538393350181) (lf 927825091356901400) (lf 33538393350181) (lf 33538393350181)) (node (lf 57729259970569) (lf 1117009263874179118) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040911015) (lf 7010528434717234380808) (lf 16040911015) (lf 16040911015))) (node (node (lf 10268893319) (lf 3408225) (lf 855780690384879664) (lf 10268893319)) (node (lf 12550856883) (lf 9150359766565317345310) (lf 12550856883) (lf 12550856883)) (node (lf 131405532717199) (lf 7600977398250670227520) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 90163980304396) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 105014032031887) (lf 878301993499017246) (lf 105014032031887) (lf 105014032031887)) (node (lf 136902151184567) (lf 1008898681950552104) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728711) (lf 116010422517772) (lf 1728711) (lf 1728711)) (node (lf 16712130803) (lf 738668408241160206) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 2617368583) (lf 3178765) (lf 882806692772347960) (lf 2617368583)) (node (lf 97318121824393) (lf 1008922877850550356) (lf 97318121824393) (lf 97318121824393)) (node (lf 4362543153) (lf 7822338316140471222316) (lf 4362543153) (lf 4362543153)) (node (lf 827427) (lf 1062924286097981448) (lf 827427) (lf 827427))) (node (node (lf 5435940877) (lf 3178813) (lf 7674674288259443916838) (lf 5435940877)) (node (lf 1062946280693907620) (lf 7600896311467144855576) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107668906121) (lf 9298023804341949300790) (lf 128107668906121) (lf 128107668906121)) (node (lf 136904835915945) (lf 8781478916191355863048) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 101715094462613) (lf 3195245) (lf 1062950674377441336) (lf 101715094462613)) (node (lf 134152768077988) (lf 7084387480700872769566) (lf 134152768077988) (lf 134152768077988)) (node (lf 6510223433) (lf 8265060189303468556360) (lf 6510223433) (lf 6510223433)) (node (lf 16040927441) (lf 936842186350477324) (lf 16040927441) (lf 16040927441))) (node (node (lf 123708011454617) (lf 927848736896958504) (lf 123708011454617) (lf 123708011454617)) (node (lf 34638710399019) (lf 7527136365566029725736) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973286937) (lf 950352990869733412) (lf 5973286937) (lf 5973286937)) (node (lf 8121032761) (lf 792711603769704462) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 2751668233) (lf 3408153) (lf 7674593222366639472676) (lf 2751668233)) (node (lf 8560081976655523119240) (lf 7600770210677578252312) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1663171) (lf 927841584031383598) (lf 1663171) (lf 1663171)) (node (lf 1089999768121016514) (lf 7674512142180183867400) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 3422773267) (lf 3293509) (lf 6567833617236861780010) (lf 3422773267)) (node (lf 61026049810471) (lf 9298059816646293913624) (lf 61026049810471) (lf 61026049810471)) (node (lf 1679437) (lf 9150593966940080570422) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 8707908112678497615880) (lf 7449960491) (lf 7449960491))) (node (node (lf 7969822186296669536392) (lf 3375481) (lf 1062963868517138492) (lf 7969822186296669536392)) (node (lf 105015777091751) (lf 9150485867354883948574) (lf 105015777091751) (lf 105015777091751)) (node (lf 1990867) (lf 9150539935839179931724) (lf 1990867) (lf 1990867)) (node (lf 16846332147) (lf 936846584397053964) (lf 16846332147) (lf 16846332147))) (node (node (lf 15369314469) (lf 1116999921515298860) (lf 15369314469) (lf 15369314469)) (node (lf 855786745484361882) (lf 9150512894450206359592) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 761883) (lf 116009885728810) (lf 761883) (lf 761883)) (node (lf 16980598971) (lf 936826793187835918) (lf 16980598971) (lf 16980598971))))) (node (node (node (node (lf 1204357) (lf 139104597410012) (lf 792723705108496420) (lf 1204357)) (node (lf 1384489) (lf 954870335869190202) (lf 1384489) (lf 1384489)) (node (lf 35738356146207) (lf 7379517379178834346028) (lf 35738356146207) (lf 35738356146207)) (node (lf 6241820749) (lf 950367285863284792) (lf 6241820749) (lf 6241820749))) (node (node (lf 10403045515) (lf 3326247) (lf 801730897652367396) (lf 10403045515)) (node (lf 128655344099466) (lf 7084324427007554584600) (lf 128655344099466) (lf 128655344099466)) (node (lf 13893181639) (lf 1008916274136809518) (lf 13893181639) (lf 13893181639)) (node (lf 16443547813) (lf 6272640657369000624136) (lf 16443547813) (lf 16443547813))) (node (node (lf 117108257235077) (lf 3473749) (lf 9002947950159027896362) (lf 117108257235077)) (node (lf 4362477609) (lf 7822176178857304195102) (lf 4362477609) (lf 4362477609)) (node (lf 1062970472097464516) (lf 9298086856935755857978) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 16980484331) (lf 101165807632396) (lf 16980484331) (lf 16980484331))) (node (node (lf 14765260954) (lf 878307490654584856) (lf 14765260954) (lf 14765260954)) (node (lf 66524816023593) (lf 7600833269868454576168) (lf 66524816023593) (lf 66524816023593)) (node (lf 729111) (lf 116007604027400) (lf 729111) (lf 729111)) (node (lf 139104933028053) (lf 747685508603494414) (lf 139104933028053) (lf 139104933028053)))) (node (node (node (lf 2483200005) (lf 3162371) (lf 1062942981286101034) (lf 2483200005)) (node (lf 57727112224777) (lf 1135017070347386952) (lf 57727112224777) (lf 57727112224777)) (node (lf 12819292319) (lf 7600923344060025405484) (lf 12819292319) (lf 12819292319)) (node (lf 1843297) (lf 1062965524495695952) (lf 1843297) (lf 1843297))) (node (node (lf 5301985295) (lf 3227955) (lf 9003056033251550101540) (lf 5301985295)) (node (lf 59927477755949) (lf 1134990677302951960) (lf 59927477755949) (lf 59927477755949)) (node (lf 99135754527527676485877768) (lf 1135043453861691438) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1908841) (lf 792708305234821128) (lf 1908841) (lf 1908841))) (node (node (lf 10671546503) (lf 3539297) (lf 1062946276330930224) (lf 10671546503)) (node (lf 1089973376620322962) (lf 864777994169073694) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1071971074416623758) (lf 9298077853035035983936) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 1648378493627318318) (lf 1062939679260966924) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 855771900802187406) (lf 918841536971112478) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 12953526441) (lf 7084369471799921393704) (lf 12953526441) (lf 12953526441)) (node (lf 1630359) (lf 116012436029452) (lf 1630359) (lf 1630359)) (node (lf 2023667) (lf 6494001589552452780046) (lf 2023667) (lf 2023667)))) (node (node (node (lf 11208302727) (lf 3293453) (lf 107762877497404) (lf 11208302727)) (node (lf 128104447402121) (lf 1135030264486920288) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691323553) (lf 7822347323339725979692) (lf 106115691323553) (lf 106115691323553)) (node (lf 942147) (lf 6272532570977943535624) (lf 942147) (lf 942147))) (node (node (lf 3288440841) (lf 3326269) (lf 855775192826740774) (lf 3288440841)) (node (lf 26941189349415) (lf 9297996766251510611992) (lf 26941189349415) (lf 26941189349415)) (node (lf 8560262138234951729288) (lf 9150485880549023481910) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241449) (lf 1044909887320457224) (lf 15638241449) (lf 15638241449))) (node (node (lf 88520954912905) (lf 3342701) (lf 7674728341350577111096) (lf 88520954912905)) (node (lf 1499191) (lf 8264979101420431556638) (lf 1499191) (lf 1499191)) (node (lf 123709085573321) (lf 9150512912042392404040) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906709681) (lf 1098971775351734284) (lf 15906709681) (lf 15906709681))) (node (node (lf 352291) (lf 878304193461829676) (lf 352291) (lf 352291)) (node (lf 33539064422427) (lf 9150449844055423057960) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711885013) (lf 950352991003951142) (lf 16711885013) (lf 16711885013)) (node (lf 136905641107641) (lf 8781442890692871716878) (lf 136905641107641) (lf 136905641107641)))) (node (node (node (lf 110511187370119) (lf 3522841) (lf 6494019616045590200356) (lf 110511187370119)) (node (lf 1400875) (lf 9297870665461944008728) (lf 1400875) (lf 1400875)) (node (lf 97926681079912863791333380) (lf 1135007169977434158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047258181) (lf 792721504474628104) (lf 7047258181) (lf 7047258181))) (node (node (lf 12013707411) (lf 3408201) (lf 7674638261661448142890) (lf 12013707411)) (node (lf 34637770711055) (lf 9150503878454858579992) (lf 34637770711055) (lf 34637770711055)) (node (lf 59928551661581) (lf 7527136375461634375738) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846266603) (lf 738668406630367244) (lf 16846266603) (lf 16846266603))) (node (node (lf 2080595987) (lf 3473785) (lf 1071984262045827132) (lf 2080595987)) (node (lf 135801968418983) (lf 9298077834343338311710) (lf 135801968418983) (lf 135801968418983)) (node (lf 64327672045589) (lf 9298276018015710412876) (lf 64327672045589) (lf 64327672045589)) (node (lf 16846315699) (lf 1098979471933243404) (lf 16846315699) (lf 16846315699))) (node (node (lf 1368103) (lf 107215269134382) (lf 1368103) (lf 1368103)) (node (lf 1126002723126591642) (lf 9298113868637915480104) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 104576584825608356753915930) (lf 1044951123436044330) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16846315707) (lf 1098956382189092878) (lf 16846315707) (lf 16846315707))))) (node (node (node (node (lf 1597575) (lf 16779231470) (lf 1044925284241702948) (lf 1597575)) (node (lf 57727112241189) (lf 900827140743299136) (lf 57727112241189) (lf 57727112241189)) (node (lf 34638307647519) (lf 8264961094718503436332) (lf 34638307647519) (lf 34638307647519)) (node (lf 15101305037) (lf 1098994319904112696) (lf 15101305037) (lf 15101305037))) (node (node (lf 13624500363) (lf 3244331) (lf 8707691955289546227748) (lf 13624500363)) (node (lf 26941055131661) (lf 7822194189957278826520) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893165191) (lf 954875276826345518) (lf 13893165191) (lf 13893165191)) (node (lf 7449944167) (lf 7010510420318724866056) (lf 7449944167) (lf 7449944167))) (node (node (lf 1745045) (lf 3424599) (lf 828759092486406192) (lf 1745045)) (node (lf 12953460909) (lf 774706000413687838) (lf 12953460909) (lf 12953460909)) (node (lf 100949364644900102929465414) (lf 9298167921729048674362) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307900154029) (lf 129753110380556) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10551960965571011592206) (lf 954870333587488792) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 11511308769138242404392) (lf 9297933724652820332584) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 974919) (lf 936823495659749384) (lf 974919) (lf 974919)) (node (lf 16712114389) (lf 87970460172302) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 11074084997) (lf 3227907) (lf 96767761154096) (lf 11074084997)) (node (lf 57728185999369) (lf 954875284275494988) (lf 57728185999369) (lf 57728185999369)) (node (lf 35738356260913) (lf 9298023798844391161900) (lf 35738356260913) (lf 35738356260913)) (node (lf 123709823844560) (lf 639585914816921608) (lf 123709823844560) (lf 123709823844560))) (node (node (lf 86871016292486) (lf 3424567) (lf 792724797909237798) (lf 86871016292486)) (node (lf 59926403915789) (lf 7600878297068635340824) (lf 59926403915789) (lf 59926403915789)) (node (lf 119311039013061) (lf 7822257256844736544822) (lf 119311039013061) (lf 119311039013061)) (node (lf 13282128667113555558440) (lf 8707655911099364409352) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1253401) (lf 3260771) (lf 7674728336952530599984) (lf 1253401)) (node (lf 12013838485) (lf 6863008537417445982238) (lf 12013838485) (lf 12013838485)) (node (lf 53331750412365) (lf 9298086860234290741312) (lf 53331750412365) (lf 53331750412365)) (node (lf 1958119) (lf 792724797103849484) (lf 1958119) (lf 1958119))) (node (node (lf 12953329823) (lf 1116999920575774750) (lf 12953329823) (lf 12953329823)) (node (lf 16711622825) (lf 7084387486198430908456) (lf 16711622825) (lf 16711622825)) (node (lf 6510288981) (lf 950352989393338382) (lf 6510288981) (lf 6510288981)) (node (lf 16577781943) (lf 8707610878401625505806) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355835527) (lf 3522833) (lf 130852622024764) (lf 13355835527)) (node (lf 101716168319113) (lf 6198817661073102192664) (lf 101716168319113) (lf 101716168319113)) (node (lf 106115624272032) (lf 8265096202707324796972) (lf 106115624272032) (lf 106115624272032)) (node (lf 1990885) (lf 639585917903945736) (lf 1990885) (lf 1990885))) (node (node (lf 1225005487863463944) (lf 3375425) (lf 1062940778772791334) (lf 1225005487863463944)) (node (lf 34637904994343) (lf 8265006119719660945432) (lf 34637904994343) (lf 34637904994343)) (node (lf 5302231115) (lf 8265060179407863906358) (lf 5302231115) (lf 5302231115)) (node (lf 16712016073) (lf 7674701293364533772296) (lf 16712016073) (lf 16712016073))) (node (node (lf 119309428007061) (lf 3342703) (lf 9003074058645175894072) (lf 119309428007061)) (node (lf 34638441930775) (lf 7527136360068471586846) (lf 34638441930775) (lf 34638441930775)) (node (lf 15101206733) (lf 9150593976835685220424) (lf 15101206733) (lf 15101206733)) (node (lf 130857723297968) (lf 855780690384781324) (lf 130857723297968) (lf 130857723297968))) (node (node (lf 10773348923201055662114) (lf 900827139401121836) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 94905178124557991190806554) (lf 7822320299542938452008) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 15101272217) (lf 116009617293350) (lf 15101272217) (lf 15101272217)) (node (lf 9187586568371679461560) (lf 828740400788733966) (lf 9187586568371679461560) (lf 9187586568371679461560)))) (node (node (node (lf 110512261243017) (lf 3473695) (lf 7010528450110397169700) (lf 110512261243017)) (node (lf 90067113590792198824411146) (lf 6862945483724127797272) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 125907840344261) (lf 1008908577555300398) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693605) (lf 882793497022201864) (lf 7315693605) (lf 7315693605))) (node (node (lf 1220629) (lf 3375437) (lf 801734196187250730) (lf 1220629)) (node (lf 91276186993368266130636814) (lf 8265096191712208519192) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 100344827939109294114897932) (lf 9150449853951027707962) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16040943819) (lf 78069352218636) (lf 16040943819) (lf 16040943819))) (node (node (lf 1269899) (lf 3219847) (lf 9003074061943710777406) (lf 1269899)) (node (lf 9076653869361651925158) (lf 8265096195010743402526) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 102762974726248130400632852) (lf 9298276019115222040654) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727597867093) (lf 127550328635404) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 88859811120685952419553314) (lf 136352529055790) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 68723839311917) (lf 819749693805674540) (lf 68723839311917) (lf 68723839311917)) (node (lf 1810587) (lf 950357389721616432) (lf 1810587) (lf 1810587)) (node (lf 8389566573) (lf 7674728318260832927758) (lf 8389566573) (lf 8389566573)))))) (node (node (node (node (node (lf 155655) (lf 139105067245805) (lf 9003074035555431710734) (lf 155655)) (node (lf 127005875314855) (lf 1008913531129298998) (lf 127005875314855) (lf 127005875314855)) (node (lf 1423205656265465900) (lf 927836086473179180) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1663131) (lf 1098994319367241776) (lf 1663131) (lf 1663131))) (node (node (lf 900812294652502150) (lf 3227941) (lf 8781415881189735350308) (lf 900812294652502150)) (node (lf 102815948431499) (lf 7822176175558769311768) (lf 102815948431499) (lf 102815948431499)) (node (lf 7822338331541218279556) (lf 927847081589604398) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16443580645) (lf 1098966279136378888) (lf 16443580645) (lf 16443580645))) (node (node (lf 1243039678253408260) (lf 3440975) (lf 936842186350624810) (lf 1243039678253408260)) (node (lf 26941189365801) (lf 9298275989428408090648) (lf 26941189365801) (lf 26941189365801)) (node (lf 130306155323589) (lf 9150485882748046737466) (lf 130306155323589) (lf 130306155323589)) (node (lf 1941613) (lf 828743699054886924) (lf 1941613) (lf 1941613))) (node (node (lf 12550627475) (lf 3342721) (lf 12550627475) (lf 12550627475)) (node (lf 35737953558569) (lf 9298275992726942973982) (lf 35737953558569) (lf 35737953558569)) (node (lf 8117540287063797563540) (lf 116010825539640) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104933028083) (lf 936856480001851404) (lf 139104933028083) (lf 139104933028083)))) (node (node (node (lf 1089541) (lf 8389599329) (lf 91270203015206) (lf 1089541)) (node (lf 57728185999399) (lf 1116999922857476160) (lf 57728185999399) (lf 57728185999399)) (node (lf 12953575611) (lf 7600896322462261133356) (lf 12953575611) (lf 12953575611)) (node (lf 1810645) (lf 129756532932668) (lf 1810645) (lf 1810645))) (node (node (lf 9887797121270128132100) (lf 3457327) (lf 1062939679261163556) (lf 9887797121270128132100)) (node (lf 33538124898317) (lf 837753097467314200) (lf 33538124898317) (lf 33538124898317)) (node (lf 57729259986953) (lf 1117005965339246638) (lf 57729259986953) (lf 57729259986953)) (node (lf 16577798375) (lf 6494019600652427411464) (lf 16577798375) (lf 16577798375))) (node (node (lf 3691241495) (lf 3440987) (lf 8707691961886615994416) (lf 3691241495)) (node (lf 11289920815357227327522) (lf 7600833264370896437278) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 114912858300559) (lf 8265042170506912530496) (lf 114912858300559) (lf 114912858300559)) (node (lf 16980484269) (lf 792723697592205324) (lf 16980484269) (lf 16980484269))) (node (node (lf 88521357615247) (lf 878294296917508126) (lf 88521357615247) (lf 88521357615247)) (node (lf 16711622839) (lf 918826688060964904) (lf 16711622839) (lf 16711622839)) (node (lf 1777863) (lf 116009617113100) (lf 1777863) (lf 1777863)) (node (lf 9298276040563618513108) (lf 1071944681774759950) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 1105927) (lf 3350935) (lf 1062946279820984368) (lf 1105927)) (node (lf 92919941079177) (lf 1008919579315667022) (lf 92919941079177) (lf 92919941079177)) (node (lf 35738222010417) (lf 9150485875051465343020) (lf 35738222010417) (lf 35738222010417)) (node (lf 843877) (lf 74770817318920) (lf 843877) (lf 843877))) (node (node (lf 927828394254614662) (lf 3309881) (lf 801731997163995174) (lf 927828394254614662)) (node (lf 130304007577765) (lf 7084387477402337886232) (lf 130304007577765) (lf 130304007577765)) (node (lf 128106595131529) (lf 7600923349557583544374) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 7674674271766769500168) (lf 15638257865) (lf 15638257865))) (node (node (lf 84628054252196339615170568) (lf 3260777) (lf 882806686598266936) (lf 84628054252196339615170568)) (node (lf 16443187349) (lf 8264961087021922041886) (lf 16443187349) (lf 16443187349)) (node (lf 53331750395977) (lf 9298167925027583557696) (lf 53331750395977) (lf 53331750395977)) (node (lf 16040960233) (lf 93462515236876) (lf 16040960233) (lf 16040960233))) (node (node (lf 12953329817) (lf 878304193193394216) (lf 12953329817) (lf 12953329817)) (node (lf 9150449853405433495704) (lf 9150422822457658785832) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 8120967257) (lf 116009886548010) (lf 8120967257) (lf 8120967257)) (node (lf 8121131113) (lf 7674611224670521081870) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 1677795335) (lf 3293461) (lf 6494001601647080685604) (lf 1677795335)) (node (lf 128105521160329) (lf 7084261376612771282968) (lf 128105521160329) (lf 128105521160329)) (node (lf 581699) (lf 9298276000423524368428) (lf 581699) (lf 581699)) (node (lf 1990891) (lf 8707502788712033533960) (lf 1990891) (lf 1990891))) (node (node (lf 1204243) (lf 3195205) (lf 8560172046994641551398) (lf 1204243)) (node (lf 61026184060943) (lf 7822320290746845429784) (lf 61026184060943) (lf 61026184060943)) (node (lf 15772278987) (lf 9298086854736732602422) (lf 15772278987) (lf 15772278987)) (node (lf 1925227) (lf 8707800026287440527368) (lf 1925227) (lf 1925227))) (node (node (lf 6789122479188201341064) (lf 3277173) (lf 1044942872669356092) (lf 6789122479188201341064)) (node (lf 93696104730989123407757334) (lf 9298023791147809767454) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 679955) (lf 9150512914241415659596) (lf 679955) (lf 679955)) (node (lf 1990771) (lf 1071953475719790604) (lf 1990771) (lf 1990771))) (node (node (lf 95119098552453) (lf 1008900880973791267) (lf 95119098552453) (lf 95119098552453)) (node (lf 138001528610987) (lf 9150503887250951602216) (lf 138001528610987) (lf 138001528610987)) (node (lf 778333) (lf 950356289807319082) (lf 778333) (lf 778333)) (node (lf 2072827) (lf 8781478919489890746382) (lf 2072827) (lf 2072827))))) (node (node (node (node (lf 77978150488493595035746308) (lf 139105000128732) (lf 792714902304587796) (lf 77978150488493595035746308)) (node (lf 126455112851590) (lf 900827140340645946) (lf 126455112851590) (lf 126455112851590)) (node (lf 35738356244511) (lf 1135001672419229740) (lf 35738356244511) (lf 35738356244511)) (node (lf 6510321749) (lf 1062965522482430002) (lf 6510321749) (lf 6510321749))) (node (node (lf 2885787659) (lf 3162407) (lf 8560081973902582349860) (lf 2885787659)) (node (lf 128655344107691) (lf 774702701878804504) (lf 128655344107691) (lf 128655344107691)) (node (lf 1630279) (lf 1135012667535654958) (lf 1630279) (lf 1630279)) (node (lf 15906676933) (lf 7674584199774221926408) (lf 15906676933) (lf 15906676933))) (node (node (lf 10268876933) (lf 3375445) (lf 1098971775351881770) (lf 10268876933)) (node (lf 4362477615) (lf 7379454321087469649950) (lf 4362477615) (lf 4362477615)) (node (lf 990906280989769924) (lf 9150503897146556252218) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 13429788191944845393964) (lf 93469226123276) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 10738679956) (lf 107212584632344) (lf 10738679956) (lf 10738679956)) (node (lf 66524279136297) (lf 7084324435803647606824) (lf 66524279136297) (lf 66524279136297)) (node (lf 778329) (lf 950352988990685192) (lf 778329) (lf 778329)) (node (lf 16980549875) (lf 1062963868517138444) (lf 16980549875) (lf 16980549875)))) (node (node (node (lf 1409392645) (lf 211114555015232) (lf 1071947981517602854) (lf 1409392645)) (node (lf 57727649128485) (lf 954873085252239432) (lf 57727649128485) (lf 57727649128485)) (node (lf 105015911309471) (lf 9297996777246626889772) (lf 105015911309471) (lf 105015911309471)) (node (lf 794719) (lf 1044951125180874820) (lf 794719) (lf 794719))) (node (node (lf 2080497671) (lf 3244337) (lf 7674728330355460833316) (lf 2080497671)) (node (lf 26941055082509) (lf 954846689523777560) (lf 26941055082509) (lf 26941055082509)) (node (lf 57729796874249) (lf 1135023662652096558) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781927) (lf 7674611221371986198536) (lf 16577781927) (lf 16577781927))) (node (node (lf 12282175639) (lf 3440993) (lf 882802288551755824) (lf 12282175639)) (node (lf 16308953267) (lf 9297933719155262193694) (lf 16308953267) (lf 16308953267)) (node (lf 1071971074416656582) (lf 7822338327135587500096) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 9298226494919463764140) (lf 855774093314916364) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 105014031999119) (lf 878304192522305566) (lf 105014031999119) (lf 105014031999119)) (node (lf 101717107875993) (lf 1116985074618056744) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023635) (lf 116010825220108) (lf 2023635) (lf 2023635)) (node (lf 2040055) (lf 7010501416418004992014) (lf 2040055) (lf 2040055)))) (node (node (node (lf 2617434119) (lf 3195149) (lf 936849888300892216) (lf 2617434119)) (node (lf 128104984289447) (lf 1117009268907638868) (lf 128104984289447) (lf 128104984289447)) (node (lf 11806208975238779568176) (lf 8265060173910305767468) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 876647) (lf 720654014831771656) (lf 876647) (lf 876647))) (node (node (lf 3288457225) (lf 3195197) (lf 8560118003799113007142) (lf 3288457225)) (node (lf 129754184655018) (lf 7822257240352062128152) (lf 129754184655018) (lf 129754184655018)) (node (lf 8560262142083443769540) (lf 7527172402059630149686) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 128108608430249) (lf 9002839845076273135624) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 88520954929289) (lf 3244397) (lf 1071957873766400056) (lf 88520954929289)) (node (lf 134152768077972) (lf 7379535385880762466334) (lf 134152768077972) (lf 134152768077972)) (node (lf 114912858317001) (lf 9150503904843137646664) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040927409) (lf 1044928579017981964) (lf 16040927409) (lf 16040927409))) (node (node (lf 1008911880453079192) (lf 1008913530189774888) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 33539064487979) (lf 7600923341861002149928) (lf 33539064487979) (lf 33539064487979)) (node (lf 8120901657) (lf 950356289404665892) (lf 8120901657) (lf 8120901657)) (node (lf 8120901689) (lf 7010555459613533536270) (lf 8120901689) (lf 8120901689)))) (node (node (node (lf 4899151881) (lf 3424537) (lf 8560036937906308562980) (lf 4899151881)) (node (lf 8560118005452542083208) (lf 7822131139562495524888) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1613893) (lf 954863182198259758) (lf 1613893) (lf 1613893)) (node (lf 1876069) (lf 738678308946083848) (lf 1876069) (lf 1876069))) (node (node (lf 82814444134824463330082835) (lf 3342661) (lf 6789194546121779052586) (lf 82814444134824463330082835)) (node (lf 34637770743823) (lf 7600977376260437671960) (lf 34637770743823) (lf 34637770743823)) (node (lf 59928820162629) (lf 9298167919530025418806) (lf 59928820162629) (lf 59928820162629)) (node (lf 8255266859) (lf 9003056017858387312648) (lf 8255266859) (lf 8255266859))) (node (node (lf 7969822190145161576584) (lf 3408249) (lf 1071971067906097212) (lf 7969822190145161576584)) (node (lf 105015777091735) (lf 9298059819944828796958) (lf 105015777091735) (lf 105015777091735)) (node (lf 1728659) (lf 9298113888429124780108) (lf 1728659) (lf 1728659)) (node (lf 16443662515) (lf 101159096745996) (lf 16443662515) (lf 16443662515))) (node (node (lf 11611185285) (lf 1135014320024813612) (lf 11611185285) (lf 11611185285)) (node (lf 1126004372998078634) (lf 9298086847040151207976) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 680011) (lf 950363986388828202) (lf 680011) (lf 680011)) (node (lf 2056435) (lf 1044913185855340558) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 1597573) (lf 16846348479) (lf 828752502127525924) (lf 1597573)) (node (lf 26940786663461) (lf 1008913531397734458) (lf 26940786663461) (lf 26940786663461)) (node (lf 34638576148527) (lf 7527091331768779194412) (lf 34638576148527) (lf 34638576148527)) (node (lf 8389369941) (lf 1044951124375568440) (lf 8389369941) (lf 8389369941))) (node (node (lf 11476787339) (lf 3457321) (lf 828752495416639524) (lf 11476787339)) (node (lf 1417261) (lf 7379472332187444281368) (lf 1417261) (lf 1417261)) (node (lf 15503794375) (lf 1117002666804314158) (lf 15503794375) (lf 15503794375)) (node (lf 15369543845) (lf 6494001586253917896712) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295441557) (lf 3539285) (lf 8707908131370195288106) (lf 14295441557)) (node (lf 11215908654132681343016) (lf 8264898036627138740254) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1062970472298815684) (lf 9150539925943575281722) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 15906726093) (lf 10737909772) (lf 15906726093) (lf 15906726093))) (node (node (lf 14765211796) (lf 900827138058944536) (lf 14765211796) (lf 14765211796)) (node (lf 66524816023577) (lf 7822194198753371848744) (lf 66524816023577) (lf 66524816023577)) (node (lf 680007) (lf 950367282642059272) (lf 680007) (lf 680007)) (node (lf 16980582645) (lf 765699907113009166) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 4630683653) (lf 3187075) (lf 1071950180540858410) (lf 4630683653)) (node (lf 31339370061833) (lf 927853678659469347) (lf 31339370061833) (lf 31339370061833)) (node (lf 864796144299327646) (lf 7822284272944942678060) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 12986944728738600517712) (lf 1062977069569114216) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 43433863667727) (lf 3277107) (lf 6494019617145101828134) (lf 43433863667727)) (node (lf 59926672416781) (lf 6863008534118911098904) (lf 59926672416781) (lf 59926672416781)) (node (lf 99135754527527676485861384) (lf 7084387493895012302902) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 66527500509225) (lf 7010555456314998652936) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 12282224791) (lf 3162467) (lf 1071953475719888944) (lf 12282224791)) (node (lf 12416606373) (lf 1008893184392413214) (lf 12416606373) (lf 12416606373)) (node (lf 1071970524325265550) (lf 7822347334334842257472) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 13503516619794991923246) (lf 1071946878649925644) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 855771900802154638) (lf 927848736225869854) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 12953526425) (lf 8264961092519480180776) (lf 12953526425) (lf 12953526425)) (node (lf 2023575) (lf 127557509644300) (lf 2023575) (lf 2023575)) (node (lf 16577880247) (lf 6789149494732342476814) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355786375) (lf 3375377) (lf 114359947362364) (lf 13355786375)) (node (lf 101716705222821) (lf 1135043453861691427) (lf 101716705222821) (lf 101716705222821)) (node (lf 106115288670369) (lf 8265069181109560524844) (lf 106115288670369) (lf 106115288670369)) (node (lf 106994141370981130044981282) (lf 6493893499862860808200) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 5435924489) (lf 3162431) (lf 882796790993616934) (lf 5435924489)) (node (lf 34637904994347) (lf 7379562404179991855128) (lf 34637904994347) (lf 34637904994347)) (node (lf 8560262142083443769480) (lf 9298059833138968330294) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 136904835899593) (lf 1062924286098374664) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 101715631349909) (lf 3162479) (lf 8707746009480191049784) (lf 101715631349909)) (node (lf 34638441930803) (lf 9150422816960100646942) (lf 34638441930803) (lf 34638441930803)) (node (lf 14027448521) (lf 9298086864632337252424) (lf 14027448521) (lf 14027448521)) (node (lf 15906513073) (lf 801737494051029004) (lf 15906513073) (lf 15906513073))) (node (node (lf 417827) (lf 864785690750451747) (lf 417827) (lf 417827)) (node (lf 67624059232299) (lf 9298023796645367906344) (lf 67624059232299) (lf 67624059232299)) (node (lf 14564368537) (lf 950356289538883622) (lf 14564368537) (lf 14564368537)) (node (lf 1121531563521933528) (lf 9002803819577788989454) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 110512261111943) (lf 3359007) (lf 6567806592340562624548) (lf 110512261111943)) (node (lf 32438747504683) (lf 6346436649659320827928) (lf 32438747504683) (lf 32438747504683)) (node (lf 97926681115941660810297348) (lf 864793387331960878) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258149) (lf 828750301493657608) (lf 7047258149) (lf 7047258149))) (node (node (lf 12013723795) (lf 3424585) (lf 8560081977201117233194) (lf 12013723795)) (node (lf 61027123585063) (lf 9298077831044803428376) (lf 61027123585063) (lf 61027123585063)) (node (lf 100344827939109294114947140) (lf 7600923351756606799930) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15906726091) (lf 765690004797243404) (lf 15906726091) (lf 15906726091))) (node (node (lf 3959676955) (lf 3506553) (lf 1099005860212703292) (lf 3959676955)) (node (lf 105015642742935) (lf 8265069173412979130398) (lf 105015642742935) (lf 105015642742935)) (node (lf 64327135043605) (lf 9298113889528636407886) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 104457765879820) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 30239724216359) (lf 112163272884270) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738222026797) (lf 9150593959243499175976) (lf 35738222026797) (lf 35738222026797)) (node (lf 1810643) (lf 1062965521945559082) (lf 1810643) (lf 1810643)) (node (lf 16846250171) (lf 8560145012202737745934) (lf 16846250171) (lf 16846250171))))) (node (node (node (node (lf 1204363) (lf 16779231422) (lf 1062939682751217700) (lf 1204363)) (node (lf 31339370061863) (lf 918841539252813888) (lf 31339370061863) (lf 31339370061863)) (node (lf 11732417495893935570990) (lf 9150404810258172526636) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 16980386013) (lf 116011227922492) (lf 16980386013) (lf 16980386013))) (node (node (lf 909820593553129611) (lf 3260715) (lf 9002839860469435924516) (lf 909820593553129611)) (node (lf 59926672416811) (lf 8264916047727113371672) (lf 59926672416811) (lf 59926672416811)) (node (lf 8486430125394151096454) (lf 1008918473160097838) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047274567) (lf 7674593206973476683784) (lf 7047274567) (lf 7047274567))) (node (node (lf 14295408773) (lf 3473751) (lf 7010591507102250238000) (lf 14295408773)) (node (lf 12953460905) (lf 6715389548831227346974) (lf 12953460905) (lf 12953460905)) (node (lf 100948774286038799349235726) (lf 9298276008120105762874) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16980484325) (lf 130852622024716) (lf 16980484325) (lf 16980484325))) (node (node (lf 10551960982613777399830) (lf 1008889885857701912) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 11511308769138242289688) (lf 819747494782418984) (lf 11511308769138242289688) (lf 11511308769138242289688)) (node (lf 581655) (lf 1062965519663857672) (lf 581655) (lf 581655)) (node (lf 139104664461525) (lf 855771899660582926) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 13221568645) (lf 3252619) (lf 855780696961564720) (lf 13221568645)) (node (lf 89462576903014139050622984) (lf 1008918479804039244) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 4362592317) (lf 7527172396562072010796) (lf 4362592317) (lf 4362592317)) (node (lf 1013430876934635680) (lf 87970057125896) (lf 1013430876934635680) (lf 1013430876934635680))) (node (node (lf 927828394254614662) (lf 3506487) (lf 7010555472807673069606) (lf 927828394254614662)) (node (lf 59927477723149) (lf 7822239225953552613400) (lf 59927477723149) (lf 59927477723149)) (node (lf 128107132035269) (lf 8264979114614571089974) (lf 128107132035269) (lf 128107132035269)) (node (lf 108807751456828358694338600) (lf 9002803816279254106120) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 31337759285257) (lf 3342691) (lf 9003056039848619868208) (lf 31337759285257)) (node (lf 16443138213) (lf 7084369466302363254814) (lf 16443138213) (lf 16443138213)) (node (lf 5436465229) (lf 8265096213702441074752) (lf 5436465229) (lf 5436465229)) (node (lf 16040911055) (lf 91263491948556) (lf 16040911055) (lf 16040911055))) (node (node (lf 15100813471) (lf 1135014319085289502) (lf 15100813471) (lf 15100813471)) (node (lf 16711622809) (lf 7379535391378320605224) (lf 16711622809) (lf 16711622809)) (node (lf 5973385289) (lf 950357387439915022) (lf 5973385289) (lf 5973385289)) (node (lf 2039929) (lf 8781397854696597929998) (lf 2039929) (lf 2039929)))) (node (node (node (lf 11208417415) (lf 3391763) (lf 134151156957244) (lf 11208417415)) (node (lf 128105521160357) (lf 6346391613663047041048) (lf 128105521160357) (lf 128105521160357)) (node (lf 106115624206496) (lf 9150539918246993887276) (lf 106115624206496) (lf 106115624206496)) (node (lf 1876163) (lf 7010402333927667777544) (lf 1876163) (lf 1876163))) (node (node (lf 1225023080049508360) (lf 3408193) (lf 1071947978161750054) (lf 1225023080049508360)) (node (lf 26941189316623) (lf 9150449835259330035736) (lf 26941189316623) (lf 26941189316623)) (node (lf 5302214667) (lf 9150503894947532996662) (lf 5302214667) (lf 5302214667)) (node (lf 16712016041) (lf 7674728314962298044424) (lf 16712016041) (lf 16712016041))) (node (node (lf 101715631349897) (lf 3482023) (lf 936853181466918972) (lf 101715631349897)) (node (lf 34638307680295) (lf 7600923336363444011038) (lf 34638307680295) (lf 34638307680295)) (node (lf 15101206729) (lf 9298167929425630068808) (lf 15101206729) (lf 15101206729)) (node (lf 1071986469257216176) (lf 882802288551657484) (lf 1071986469257216176) (lf 1071986469257216176))) (node (node (lf 88255274378863047984037892) (lf 918828887084204067) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 105015911276715) (lf 8265042157312772997160) (lf 105015911276715) (lf 105015911276715)) (node (lf 16711885001) (lf 950367284655325222) (lf 16711885001) (lf 16711885001)) (node (lf 1121531562716496056) (lf 7010591488410552565774) (lf 1121531562716496056) (lf 1121531562716496056)))) (node (node (node (lf 756688309476966532) (lf 3490079) (lf 7231889378995314442276) (lf 756688309476966532)) (node (lf 90068884532267570048622626) (lf 7084306412609045069848) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 112713432342661) (lf 1116994970222805038) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852564549) (lf 936836692550746120) (lf 7852564549) (lf 7852564549))) (node (node (lf 46730922074131) (lf 3391821) (lf 828755793951522858) (lf 46730922074131)) (node (lf 91277957943850287122169870) (lf 9150539907251877609496) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 114912724082885) (lf 9298023806540972556346) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943787) (lf 936826793187459084) (lf 16040943787) (lf 16040943787))) (node (node (lf 1532059) (lf 3416479) (lf 8560226106682844512324) (lf 1532059)) (node (lf 9076653869361651925142) (lf 9150539910550412492830) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 102762974708232082422267924) (lf 9150593983432754987092) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 13724936103172250681444) (lf 129749620326412) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88859811084653856798556166) (lf 138551552344110) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1423172670715281452) (lf 837764092583591980) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1728715) (lf 950360688256548912) (lf 1728715) (lf 1728715)) (node (lf 8389566525) (lf 8781532962685419290638) (lf 8389566525) (lf 8389566525)))))) (node (node (node (node (node (lf 548871) (lf 139104664527069) (lf 747678906030800916) (lf 548871)) (node (lf 127004935774343) (lf 1116999922186387510) (lf 127004935774343) (lf 127004935774343)) (node (lf 1564735) (lf 954857684640055340) (lf 1564735) (lf 1564735)) (node (lf 2056347) (lf 950360688390766642) (lf 2056347) (lf 2056347))) (node (node (lf 900812294652502148) (lf 3260709) (lf 6789194542823244169252) (lf 900812294652502148)) (node (lf 129205167038635) (lf 8264898033328603856920) (lf 129205167038635) (lf 129205167038635)) (node (lf 8412634141899923931268) (lf 954868679756480558) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241477) (lf 6125057697579801018376) (lf 15638241477) (lf 15638241477))) (node (node (lf 10268876947) (lf 3457359) (lf 1044928579018129450) (lf 10268876947)) (node (lf 3288719405) (lf 6346436652957855711262) (lf 3288719405) (lf 3288719405)) (node (lf 130306960662733) (lf 9298059835337991585850) (lf 130306960662733) (lf 130306960662733)) (node (lf 68726792233005) (lf 81367887151116) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 12550627467) (lf 878288798956634136) (lf 12550627467) (lf 12550627467)) (node (lf 35737953558553) (lf 774711497971826728) (lf 35737953558553) (lf 35737953558553)) (node (lf 9003002018649834406036) (lf 116007603634184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905641320661) (lf 1044942872669356044) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 1409359877) (lf 8389599297) (lf 855775199403425830) (lf 1409359877)) (node (lf 57727112241161) (lf 1135014321366990912) (lf 57727112241161) (lf 57727112241161)) (node (lf 106115691372703) (lf 7822257251347178405932) (lf 106115691372703) (lf 106115691372703)) (node (lf 16980353229) (lf 130856044576828) (lf 16980353229) (lf 16980353229))) (node (node (lf 1171471) (lf 3506479) (lf 1071946878650122276) (lf 1171471)) (node (lf 59927477723179) (lf 864774695634190360) (lf 59927477723179) (lf 59927477723179)) (node (lf 57729796874309) (lf 1135020364117164078) (lf 57729796874309) (lf 57729796874309)) (node (lf 15638257863) (lf 6789167505832317108232) (lf 15638257863) (lf 15638257863))) (node (node (lf 10268893331) (lf 3318163) (lf 8781478938181588418608) (lf 10268893331)) (node (lf 11289920813158002606098) (lf 7822194193255813709854) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 114912858267791) (lf 9150485886046581620800) (lf 114912858267791) (lf 114912858267791)) (node (lf 15906480301) (lf 801730896981164044) (lf 15906480301) (lf 15906480301))) (node (node (lf 105014166282391) (lf 878296495940796446) (lf 105014166282391) (lf 105014166282391)) (node (lf 106115288719529) (lf 927833887449923624) (lf 106115288719529) (lf 106115288719529)) (node (lf 2023641) (lf 116009885581324) (lf 2023641) (lf 2023641)) (node (lf 2023543) (lf 1098966279539032078) (lf 2023543) (lf 2023543)))) (node (node (node (lf 2617319431) (lf 3514795) (lf 1071953479075741744) (lf 2617319431)) (node (lf 128104447402149) (lf 1117005970372755534) (lf 128104447402149) (lf 128104447402149)) (node (lf 4362575929) (lf 9298059827641410191404) (lf 4362575929) (lf 4362575929)) (node (lf 876645) (lf 936823494652559368) (lf 876645) (lf 876645))) (node (node (lf 1006739465) (lf 3326265) (lf 828753594928267302) (lf 1006739465)) (node (lf 96768634470564) (lf 7379535382582227583000) (lf 96768634470564) (lf 96768634470564)) (node (lf 119311039013001) (lf 8265006136212335362102) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257833) (lf 8560117987306438590472) (lf 15638257833) (lf 15638257833))) (node (node (lf 10330573028832560988168) (lf 3342697) (lf 936849882932019256) (lf 10330573028832560988168)) (node (lf 16443023509) (lf 9150404802561591132190) (lf 16443023509) (lf 16443023509)) (node (lf 5436448841) (lf 9298276011418640646208) (lf 5436448841) (lf 5436448841)) (node (lf 16040960209) (lf 855777391849848844) (lf 16040960209) (lf 16040960209))) (node (node (lf 15100813465) (lf 878307491728326696) (lf 15100813465) (lf 15100813465)) (node (lf 1531963) (lf 9297996775047603634216) (lf 1531963) (lf 1531963)) (node (lf 6510288921) (lf 116010826072120) (lf 6510288921) (lf 6510288921)) (node (lf 8121131065) (lf 8781415869095107444750) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 2751537159) (lf 3326229) (lf 6789149506826970382372) (lf 2751537159)) (node (lf 6789194545579406164104) (lf 7379409281792660979736) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1614019) (lf 837769590141796398) (lf 1614019) (lf 1614019)) (node (lf 1925315) (lf 8781289765007005958152) (lf 1925315) (lf 1925315))) (node (node (lf 3422724115) (lf 3227973) (lf 8560226090190170095654) (lf 3422724115)) (node (lf 34637770743847) (lf 8265042148516679974936) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893197963) (lf 8265096208204882935862) (lf 13893197963) (lf 13893197963)) (node (lf 7449976939) (lf 8781587002582412951560) (lf 7449976939) (lf 7449976939))) (node (node (lf 7969714099905612644488) (lf 3309941) (lf 1062957271447273532) (lf 7969714099905612644488)) (node (lf 105015777091763) (lf 7527172388865490616350) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 9298086866831360507980) (lf 1745107) (lf 1745107)) (node (lf 7852679219) (lf 1098975073886666764) (lf 7852679219) (lf 7852679219))) (node (node (lf 125905692598437) (lf 1008900880973979692) (lf 125905692598437) (lf 125905692598437)) (node (lf 102816351084699) (lf 9298077839840896450600) (lf 102816351084699) (lf 102816351084699)) (node (lf 761939) (lf 950357389318963242) (lf 761939) (lf 761939)) (node (lf 16980599027) (lf 855761998687207438) (lf 16980599027) (lf 16980599027))))) (node (node (node (node (lf 1106053) (lf 139105000063196) (lf 8707691946493453205524) (lf 1106053)) (node (lf 1035927981128999046) (lf 918841538850160698) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 35738356211759) (lf 6863008545114027376684) (lf 35738356211759) (lf 35738356211759)) (node (lf 6510321741) (lf 1098994319501459506) (lf 6510321741) (lf 6510321741))) (node (node (lf 5033271307) (lf 3211559) (lf 8707655926492527198244) (lf 5033271307)) (node (lf 128654404575370) (lf 6715389545532692463640) (lf 128654404575370) (lf 128654404575370)) (node (lf 5302198343) (lf 918844280247222318) (lf 5302198343) (lf 5302198343)) (node (lf 15906676901) (lf 8560027915313891016712) (lf 15906676901) (lf 15906676901))) (node (node (lf 1253525) (lf 3391829) (lf 8707718980185845383210) (lf 1253525)) (node (lf 3288703017) (lf 7527028273677414498334) (lf 3288703017) (lf 3288703017)) (node (lf 1062963875027697860) (lf 9298077849736501100602) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 110016824868412175078228012) (lf 96767761055756) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 120957017735316) (lf 878301993096364056) (lf 120957017735316) (lf 120957017735316)) (node (lf 66524279136281) (lf 7379472340983537303592) (lf 66524279136281) (lf 66524279136281)) (node (lf 729159) (lf 950357387037261832) (lf 729159) (lf 729159)) (node (lf 16443662549) (lf 1062977062656868364) (lf 16443662549) (lf 16443662549)))) (node (node (node (lf 2483134469) (lf 211114554818624) (lf 792727003643379754) (lf 2483134469)) (node (lf 31338833158153) (lf 1008916280780783688) (lf 31338833158153) (lf 31338833158153)) (node (lf 12819325111) (lf 7379562415175108132908) (lf 12819325111) (lf 12819325111)) (node (lf 778319) (lf 1062965523690389572) (lf 778319) (lf 778319))) (node (node (lf 3154370575) (lf 3162419) (lf 8560226089090658467876) (lf 3154370575)) (node (lf 59926672416805) (lf 1008889885857529880) (lf 59926672416805) (lf 59926672416805)) (node (lf 99135754527527676485877828) (lf 1117015860944044078) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15503777959) (lf 8707628889501600137224) (lf 15503777959) (lf 15503777959))) (node (node (lf 10671546515) (lf 3473761) (lf 936845484885508144) (lf 10671546515)) (node (lf 12550824083) (lf 819741997224280094) (lf 12550824083) (lf 12550824083)) (node (lf 936862535504150670) (lf 8265060184905422045248) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 1957999) (lf 936838887815544844) (lf 1957999) (lf 1957999))) (node (node (lf 720663361889681550) (lf 878307491057238046) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 136901614297257) (lf 1134999473395974184) (lf 136901614297257) (lf 136901614297257)) (node (lf 1728663) (lf 14160461836) (lf 1728663) (lf 1728663)) (node (lf 16712130791) (lf 7674584203072756809742) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9597689991) (lf 3244301) (lf 1044936279357980728) (lf 9597689991)) (node (lf 101716168335497) (lf 1135023667417153620) (lf 101716168335497) (lf 101716168335497)) (node (lf 106115691389105) (lf 9150503889449974857772) (lf 106115691389105) (lf 106115691389105)) (node (lf 942183) (lf 6051171642093026263048) (lf 942183) (lf 942183))) (node (node (lf 5435940873) (lf 3244349) (lf 8707691956389057855526) (lf 5435940873)) (node (lf 129753983303844) (lf 8264979098121896673304) (lf 129753983303844) (lf 129753983303844)) (node (lf 7969930299079227113608) (lf 7600959378354602573878) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16712016101) (lf 882780298319200264) (lf 16712016101) (lf 16712016101))) (node (node (lf 101715631349911) (lf 3260781) (lf 1098979471933276216) (lf 101715631349911)) (node (lf 134152365310100) (lf 7527109338470707314718) (lf 134152365310100) (lf 134152365310100)) (node (lf 123709085573325) (lf 9298077857433082495048) (lf 123709085573325) (lf 123709085573325)) (node (lf 16040730801) (lf 1062942977795899404) (lf 16040730801) (lf 16040730801))) (node (node (lf 303139) (lf 107213926809644) (lf 303139) (lf 303139)) (node (lf 33539064487963) (lf 7822284270745919422504) (lf 33539064487963) (lf 33539064487963)) (node (lf 15101272277) (lf 116009483075620) (lf 15101272277) (lf 15101272277)) (node (lf 113643491687329514818043960) (lf 7674638246268285353998) (lf 113643491687329514818043960) (lf 113643491687329514818043960)))) (node (node (node (lf 4899282953) (lf 3473689) (lf 8707610890496253411364) (lf 4899282953)) (node (lf 8560118009301034123400) (lf 8264852997332330070040) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 46734412161093) (lf 1008906378532012078) (lf 46734412161093) (lf 46734412161093)) (node (lf 7315726437) (lf 747685508200841224) (lf 7315726437) (lf 7315726437))) (node (node (lf 10134659219) (lf 3342663) (lf 792726996932493354) (lf 10134659219)) (node (lf 61027123585067) (lf 7822338305145354944536) (lf 61027123585067) (lf 61027123585067)) (node (lf 44535388872717) (lf 9298276005921082507318) (lf 44535388872717) (lf 44535388872717)) (node (lf 7181262891) (lf 9003074032256896827400) (lf 7181262891) (lf 7181262891))) (node (node (lf 7969822190145161560200) (lf 3424633) (lf 1098992666072973372) (lf 7969822190145161560200)) (node (lf 105015642841255) (lf 7822338308443889827870) (lf 105015642841255) (lf 105015642841255)) (node (lf 1744981) (lf 9150593979034708475980) (lf 1744981) (lf 1744981)) (node (lf 16846348531) (lf 882806686598234124) (lf 16846348531) (lf 16846348531))) (node (node (lf 15369347237) (lf 107214597963822) (lf 15369347237) (lf 15369347237)) (node (lf 1126004372998078618) (lf 8265096200508301541416) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 679963) (lf 950367284923760682) (lf 679963) (lf 679963)) (node (lf 2056427) (lf 1062927584633257998) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 1138823) (lf 16846282943) (lf 90170691387428) (lf 1138823)) (node (lf 31338833174565) (lf 1116999922454822970) (lf 31338833174565) (lf 31338833174565)) (node (lf 34638576148511) (lf 7600878308063751618604) (lf 34638576148511) (lf 34638576148511)) (node (lf 8389369933) (lf 1062965522885083192) (lf 8389369933) (lf 8389369933))) (node (node (lf 13624270987) (lf 3162411) (lf 7674674287159932289060) (lf 13624270987)) (node (lf 26941055131685) (lf 7527046284777389129752) (lf 26941055131685) (lf 26941055131685)) (node (lf 13490512007) (lf 1135017065582231598) (lf 13490512007) (lf 13490512007)) (node (lf 9003074085041038983332) (lf 6789149491433807593480) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 1220741) (lf 3359063) (lf 9003074050948594499626) (lf 1220741)) (node (lf 106114751766697) (lf 9150341752166807830558) (lf 106114751766697) (lf 106114751766697)) (node (lf 1695823) (lf 9298113878533520130106) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 104464342564876) (lf 15906726061) (lf 15906726061))) (node (node (lf 14765260948) (lf 918841536568459288) (lf 14765260948) (lf 14765260948)) (node (lf 66524279021593) (lf 8264916056523206393896) (lf 66524279021593) (lf 66524279021593)) (node (lf 974931) (lf 936823494854443016) (lf 974931) (lf 974931)) (node (lf 136905641205973) (lf 792721504877281294) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 4630814725) (lf 3195139) (lf 801737501433020464) (lf 4630814725)) (node (lf 57728186064937) (lf 927853678659469379) (lf 57728186064937) (lf 57728186064937)) (node (lf 1581121) (lf 8265006130714777223212) (lf 1581121) (lf 1581121)) (node (lf 123709890896033) (lf 1099005866588143720) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 113810124955787) (lf 3359031) (lf 765703200144965670) (lf 113810124955787)) (node (lf 33538124849165) (lf 7084369463003828371480) (lf 33538124849165) (lf 33538124849165)) (node (lf 128106595147973) (lf 7379535399074901999670) (lf 128106595147973) (lf 128106595147973)) (node (lf 13282196222757368004680) (lf 7674638242969750470664) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 12282159239) (lf 3195235) (lf 1098975073886765104) (lf 12282159239)) (node (lf 12416606357) (lf 1116979577059917854) (lf 12416606357) (lf 12416606357)) (node (lf 1712209) (lf 8265069192104676802624) (lf 1712209) (lf 1712209)) (node (lf 1958123) (lf 1098968476816801804) (lf 1958123) (lf 1958123))) (node (node (lf 855771350710796430) (lf 954870333990141982) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 16711688377) (lf 9150404808059149271080) (lf 16711688377) (lf 16711688377)) (node (lf 1108004269683425430) (lf 129756532932620) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 2023655) (lf 747675607495917582) (lf 2023655) (lf 2023655)))) (node (node (node (lf 10134610055) (lf 3440913) (lf 127554087092284) (lf 10134610055)) (node (lf 97318121808009) (lf 1135043453861691459) (lf 97318121808009) (lf 97318121808009)) (node (lf 869299194036617376) (lf 9150512896649229615148) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892581) (lf 6567680476157833232392) (lf 1892581) (lf 1892581))) (node (node (lf 5436219405) (lf 3326271) (lf 936839987327369254) (lf 5436219405)) (node (lf 26941189349391) (lf 7527136356769936703512) (lf 26941189349391) (lf 26941189349391)) (node (lf 8560262142083443753096) (lf 7600977392753112088630) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 136904835899561) (lf 1071931485487333384) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 119307817394325) (lf 3244399) (lf 8560226100085774745656) (lf 119307817394325)) (node (lf 31339772796967) (lf 9297996769550045495326) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101206735) (lf 8265096218100487585864) (lf 15101206735) (lf 15101206735)) (node (lf 15638077617) (lf 828759092217905164) (lf 15638077617) (lf 15638077617))) (node (node (lf 1351717) (lf 864785690951942188) (lf 1351717) (lf 1351717)) (node (lf 34638576115755) (lf 7527172394363048755240) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 950357389050527782) (lf 15101272265) (lf 15101272265)) (node (lf 1121531563521933496) (lf 7010564466812788293646) (lf 1121531563521933496) (lf 1121531563521933496)))) (node (node (node (lf 110511187370117) (lf 3408159) (lf 6789167521225479897124) (lf 110511187370117)) (node (lf 32438747488267) (lf 756688303369289752) (lf 32438747488267) (lf 32438747488267)) (node (lf 97926681115943859833552900) (lf 900822184887795758) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852630117) (lf 87970057519112) (lf 7852630117) (lf 7852630117))) (node (node (lf 12013756563) (lf 3457353) (lf 8707655929791062081578) (lf 12013756563)) (node (lf 61026049777679) (lf 9150512885654113337368) (lf 61026049777679) (lf 61026049777679)) (node (lf 100344237589254090412032012) (lf 7822284280641524072506) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 15906726059) (lf 792711602964119564) (lf 15906726059) (lf 15906726059))) (node (node (lf 1302683) (lf 3539321) (lf 1071986461069115452) (lf 1302683)) (node (lf 135802505322663) (lf 9150512888952648220702) (lf 135802505322663) (lf 135802505322663)) (node (lf 102762974726248130400632900) (lf 9150593980134220103758) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 107756703416332) (lf 2007157) (lf 2007157))) (node (node (lf 56628540203047) (lf 113262784528430) (lf 56628540203047) (lf 56628540203047)) (node (lf 68723839311931) (lf 9298167911833444024360) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810635) (lf 1071972721200316458) (lf 1810635) (lf 1810635)) (node (lf 2072701) (lf 8781505941087655018510) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 1597579) (lf 16779165886) (lf 765703206855852070) (lf 1597579)) (node (lf 26940786663433) (lf 927848738507571264) (lf 26940786663433) (lf 26940786663433)) (node (lf 11732417495893667069982) (lf 9297978762848117375020) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1843421) (lf 116011630624828) (lf 1843421) (lf 1843421))) (node (node (lf 3020005387) (lf 3326251) (lf 855774093315112996) (lf 3020005387)) (node (lf 33538124898341) (lf 9150359763266782461976) (lf 33538124898341) (lf 33538124898341)) (node (lf 1646665) (lf 1117004865827602478) (lf 1646665) (lf 1646665)) (node (lf 7047274535) (lf 8560036922513145774088) (lf 7047274535) (lf 7047274535))) (node (node (lf 1237015) (lf 3539287) (lf 7231952435987167510576) (lf 1237015)) (node (lf 105564995944616) (lf 7084324430306089467934) (lf 105564995944616) (lf 105564995944616)) (node (lf 100949364644900102929465358) (lf 7527172407557188288576) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906676941) (lf 134151156957196) (lf 15906676941) (lf 15906676941))) (node (node (lf 10551960982613777399822) (lf 1008913529116033048) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 12953526455) (lf 837761893560336424) (lf 12953526455) (lf 12953526455)) (node (lf 974871) (lf 1098994316682887176) (lf 974871) (lf 974871)) (node (lf 16980549861) (lf 882793497424855054) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 11074183301) (lf 3285391) (lf 882802294725836848) (lf 11074183301)) (node (lf 89464347826477860678582280) (lf 1117004870861127756) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 35738356228145) (lf 7600959372857044434988) (lf 35738356228145) (lf 35738356228145)) (node (lf 123709823844512) (lf 738665108095467528) (lf 123709823844512) (lf 123709823844512))) (node (node (lf 113259295359110) (lf 3178809) (lf 7674638259462424887334) (lf 113259295359110)) (node (lf 97318390292645) (lf 8264961083723387158552) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912455598217) (lf 9150422830154240180278) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757367775272) (lf 801715504489578504) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 10330428896601853558792) (lf 3178857) (lf 9003074054247129382960) (lf 10330428896601853558792)) (node (lf 16443138197) (lf 7379517371482252951582) (lf 16443138197) (lf 16443138197)) (node (lf 53331750412361) (lf 9150539929242110165056) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958095) (lf 792726996127137804) (lf 1958095) (lf 1958095))) (node (node (lf 106113677910169) (lf 878296496611885096) (lf 106113677910169) (lf 106113677910169)) (node (lf 136902151184553) (lf 7600896320263237877800) (lf 136902151184553) (lf 136902151184553)) (node (lf 8120901717) (lf 950360685974847502) (lf 8120901717) (lf 8120901717)) (node (lf 8121147497) (lf 6494019603950962294798) (lf 8121147497) (lf 8121147497)))) (node (node (node (lf 13356032135) (lf 3178773) (lf 1044939577892864062) (lf 13356032135)) (node (lf 128104447385737) (lf 711652307095502872) (lf 128104447385737) (lf 128104447385737)) (node (lf 869299194036617376) (lf 9298113870836938735660) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925351) (lf 7231763262812585050120) (lf 1925351) (lf 1925351))) (node (node (lf 1225023082331226124) (lf 3440961) (lf 1098969576328626214) (lf 1225023082331226124)) (node (lf 61026184060967) (lf 9298023787849274884120) (lf 61026184060967) (lf 61026184060967)) (node (lf 13893214411) (lf 9298077847537477845046) (lf 13893214411) (lf 13893214411)) (node (lf 15638012073) (lf 8560172030501967134728) (lf 15638012073) (lf 15638012073))) (node (node (lf 119307817394313) (lf 3178869) (lf 1062953972912341052) (lf 119307817394313)) (node (lf 93694038668630720082395158) (lf 7822284265248361283614) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1008921229322191048) (lf 9298276015816687157320) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 130857723101360) (lf 936845484885409804) (lf 130857723101360) (lf 130857723101360))) (node (node (lf 10773348921001831055364) (lf 918841537910636588) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 105015911276699) (lf 9150485872852442087464) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564270233) (lf 950373881725190182) (lf 14564270233) (lf 14564270233)) (node (lf 1121530463204868280) (lf 7674674275065304383502) (lf 1121530463204868280) (lf 1121530463204868280)))) (node (node (node (lf 900803497552822404) (lf 3522847) (lf 7674611236765148987428) (lf 900803497552822404)) (node (lf 90068884478223274941366282) (lf 7379454317788934766616) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 117111478853765) (lf 1135009369000722478) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 1044923083607834632) (lf 7852564517) (lf 7852564517))) (node (node (lf 46730922074117) (lf 3457357) (lf 8707691958588081111082) (lf 46730922074117)) (node (lf 91277957943850287122137102) (lf 9298113859841822457880) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 130306155323595) (lf 7527172404258653405242) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846250155) (lf 1062927584632881164) (lf 16846250155) (lf 16846250155))) (node (node (lf 10671579283) (lf 3383707) (lf 8707908152260916215888) (lf 10671579283)) (node (lf 9076626847213796245654) (lf 9298113863140357341214) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 119311307415701) (lf 9298167936022699835476) (lf 119311307415701) (lf 119311307415701)) (node (lf 13724918087124272316500) (lf 130849266171916) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 88859811120682653817520134) (lf 878304194132918326) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 11658900736126696767532) (lf 864785690750468140) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 2056403) (lf 116010288382000) (lf 2056403) (lf 2056403)) (node (lf 8389500989) (lf 8560226076996030562318) (lf 8389500989) (lf 8389500989)))))) (node (node (node (node (node (lf 155659) (lf 1139548161054703836) (lf 6494019607249497178132) (lf 155659)) (node (lf 100066833784966) (lf 1135014320695902262) (lf 100066833784966) (lf 100066833784966)) (node (lf 35738356244535) (lf 1008900880973807660) (lf 35738356244535) (lf 35738356244535)) (node (lf 1126020867216195738) (lf 950367285460631602) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 1138699) (lf 3309861) (lf 792723698397610020) (lf 1138699)) (node (lf 129205167022219) (lf 9150341748868272947224) (lf 129205167022219) (lf 129205167022219)) (node (lf 8412670170696942895236) (lf 1008911876090232878) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638241445) (lf 6493992579054663139336) (lf 15638241445) (lf 15638241445))) (node (node (lf 1220755) (lf 3490127) (lf 1062942977796046890) (lf 1220755)) (node (lf 35737416622121) (lf 756691601904173086) (lf 35737416622121) (lf 35737416622121)) (node (lf 130306960629957) (lf 7600977394952135344186) (lf 130306960629957) (lf 130306960629957)) (node (lf 13429788191944845590572) (lf 90170691190796) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 10805797013) (lf 878294296514854936) (lf 10805797013) (lf 10805797013)) (node (lf 66524816023607) (lf 6715389554328785485864) (lf 66524816023607) (lf 66524816023607)) (node (lf 9003002017000365523092) (lf 87970057707528) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712114419) (lf 1062957271447273484) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 2483101701) (lf 8389402689) (lf 936839992696242214) (lf 2483101701)) (node (lf 31339370061861) (lf 918844288233209928) (lf 31339370061861) (lf 31339370061861)) (node (lf 12953575607) (lf 8264979109117012951084) (lf 12953575607) (lf 12953575607)) (node (lf 1810637) (lf 134154579509308) (lf 1810637) (lf 1810637))) (node (node (lf 2080497675) (lf 3178801) (lf 1098968476816998436) (lf 2080497675)) (node (lf 59926403964941) (lf 900803493190025240) (lf 59926403964941) (lf 59926403964941)) (node (lf 44535120437257) (lf 1008922871206674478) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257831) (lf 765686707470549000) (lf 15638257831) (lf 15638257831))) (node (node (lf 10671562903) (lf 3375457) (lf 9002839867066505691184) (lf 10671562903)) (node (lf 11289920815357025861650) (lf 8264916051025648255006) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 131405666967695) (lf 9298059838636526469184) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127590573) (lf 828752495148040204) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 105014166282383) (lf 107212987285534) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115288719513) (lf 954855485616799784) (lf 106115288719513) (lf 106115288719513)) (node (lf 1777815) (lf 116010288283660) (lf 1777815) (lf 1777815)) (node (lf 8121147447) (lf 6272631653468280750094) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 4764803079) (lf 3547567) (lf 855785095008075832) (lf 4764803079)) (node (lf 101716705222823) (lf 1135020368882270286) (lf 101716705222823) (lf 101716705222823)) (node (lf 4362575921) (lf 7600977387255553949740) (lf 4362575921) (lf 4362575921)) (node (lf 942181) (lf 1044909887320064008) (lf 942181) (lf 942181))) (node (node (lf 3288457229) (lf 3391803) (lf 7010591501604692099110) (lf 3288457229)) (node (lf 1062946280693907620) (lf 7527109335172172431384) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 128107132035209) (lf 9150449851752004452406) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915977) (lf 8707691939896383438856) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 10330573028832560971784) (lf 3178861) (lf 1044936275599523896) (lf 10330573028832560971784)) (node (lf 101167016476820) (lf 9297978755151535980574) (lf 101167016476820) (lf 101167016476820)) (node (lf 6510223437) (lf 7822338331533634011208) (lf 6510223437) (lf 6510223437)) (node (lf 16040960177) (lf 882798990016725004) (lf 16040960177) (lf 16040960177))) (node (node (lf 15101075617) (lf 900827139132686376) (lf 15101075617) (lf 15101075617)) (node (lf 34638710399027) (lf 7379562412976084877352) (lf 34638710399027) (lf 34638710399027)) (node (lf 8120901705) (lf 14161281084) (lf 8120901705) (lf 8120901705)) (node (lf 66528306077753) (lf 6789194530728616263694) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 1677795333) (lf 3375385) (lf 747687702123823140) (lf 1677795333)) (node (lf 8560118009301034123428) (lf 7526983234382605828120) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1630403) (lf 864791188308672558) (lf 1630403) (lf 1630403)) (node (lf 1990851) (lf 666607515668217864) (lf 1990851) (lf 1990851))) (node (node (lf 3422740499) (lf 3260741) (lf 9003074048749571244070) (lf 3422740499)) (node (lf 25841409253391) (lf 9150485864056349065240) (lf 25841409253391) (lf 25841409253391)) (node (lf 8634004080183119200394) (lf 9298113876334496874550) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 9002947931467330224136) (lf 7315742763) (lf 7315742763))) (node (node (lf 7969822190145161576596) (lf 3252619) (lf 1044949469739221052) (lf 7969822190145161576596)) (node (lf 101717107957927) (lf 8265042151815214858270) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 8265096220299510841420) (lf 1728707) (lf 1728707)) (node (lf 16577896691) (lf 97860561813516) (lf 16577896691) (lf 16577896691))) (node (node (lf 11342749829) (lf 1008913530458210348) (lf 11342749829) (lf 11342749829)) (node (lf 138001260109995) (lf 8265069178910537269288) (lf 138001260109995) (lf 138001260109995)) (node (lf 761931) (lf 950360687853895722) (lf 761931) (lf 761931)) (node (lf 16980599019) (lf 882783596854083598) (lf 16980599019) (lf 16980599019))))) (node (node (node (node (lf 1138821) (lf 1139548161054703836) (lf 765702107344224292) (lf 1138821)) (node (lf 126456052375686) (lf 927848738104918074) (lf 126456052375686) (lf 126456052375686)) (node (lf 35738356211743) (lf 7084369473998944649260) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389402717) (lf 116010825252920) (lf 8389402717) (lf 8389402717))) (node (node (lf 2885804043) (lf 3227943) (lf 9002803831672416895012) (lf 2885804043)) (node (lf 1053944578930204810) (lf 6862963498122637312024) (lf 1053944578930204810) (lf 1053944578930204810)) (node (lf 98531217785703672605851654) (lf 927851479636181038) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443547845) (lf 8707601867903835865096) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295441557) (lf 3424597) (lf 8707800044979138199594) (lf 14295441557)) (node (lf 4362477613) (lf 7600815249972386922526) (lf 4362477613) (lf 4362477613)) (node (lf 1062970472298815690) (lf 9150512904345811009594) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 13429788191944442740780) (lf 97867272699916) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 120957017735316) (lf 878304192119652376) (lf 120957017735316) (lf 120957017735316)) (node (lf 35737953443865) (lf 7527046293573482151976) (lf 35737953443865) (lf 35737953443865)) (node (lf 974937) (lf 950360685572194312) (lf 974937) (lf 974937)) (node (lf 139104933028069) (lf 1099008059235991564) (lf 139104933028069) (lf 139104933028069)))) (node (node (node (lf 4630618117) (lf 211114286383168) (lf 93469226270762) (lf 4630618117)) (node (lf 57728185999397) (lf 1117002671837872200) (lf 57728185999397) (lf 57728185999397)) (node (lf 12819325087) (lf 7527136367765052981292) (lf 12819325087) (lf 12819325087)) (node (lf 778271) (lf 1098994320709419076) (lf 778271) (lf 778271))) (node (node (lf 5301854223) (lf 3195187) (lf 8707908128071660404772) (lf 5301854223)) (node (lf 33538393350157) (lf 1116976278525034520) (lf 33538393350157) (lf 33538393350157)) (node (lf 99135164195684672269221896) (lf 1135030259721961518) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 9076870068535266164902) (lf 6789194527430081380360) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 12282159251) (lf 3514795) (lf 1044931877553012784) (lf 12282159251)) (node (lf 16308986035) (lf 837756396002197534) (lf 16308986035) (lf 16308986035)) (node (lf 1071971074416656526) (lf 9150503900445091135552) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1648378493627318350) (lf 1044925280483049484) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 855771900802187414) (lf 900827138461597726) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 136901614297241) (lf 6863008542915004121128) (lf 136901614297241) (lf 136901614297241)) (node (lf 2023623) (lf 116011630624780) (lf 2023623) (lf 2023623)) (node (lf 16712130743) (lf 8707601871202370748430) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10134560903) (lf 3260685) (lf 1098979474886524984) (lf 10134560903)) (node (lf 128105521160359) (lf 1117015865977405536) (lf 128105521160359) (lf 128105521160359)) (node (lf 106115691389089) (lf 9298077842039919706156) (lf 106115691389089) (lf 106115691389089)) (node (lf 942187) (lf 6124958618387998687240) (lf 942187) (lf 942187))) (node (node (lf 5436219407) (lf 3277117) (lf 9002839861568947552294) (lf 5436219407)) (node (lf 129754184655012) (lf 9150422813661565763608) (lf 129754184655012) (lf 129754184655012)) (node (lf 8560226109437932765320) (lf 8265042165009354391606) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241481) (lf 936823494652952584) (lf 15638241481) (lf 15638241481))) (node (node (lf 101715094462601) (lf 3309933) (lf 7674701319752812838968) (lf 101715094462601)) (node (lf 134152767963284) (lf 7822257243650597011486) (lf 134152767963284) (lf 134152767963284)) (node (lf 14027448525) (lf 8265069196502723313736) (lf 14027448525) (lf 14027448525)) (node (lf 15906709713) (lf 1071950177184858124) (lf 15906709713) (lf 15906709713))) (node (node (lf 319523) (lf 878301994438541356) (lf 319523) (lf 319523)) (node (lf 67624059232307) (lf 8265006128515753967656) (lf 67624059232307) (lf 67624059232307)) (node (lf 14564368585) (lf 1062965521542905892) (lf 14564368585) (lf 14564368585)) (node (lf 136905641238745) (lf 8707655914397899292686) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 40134926082057) (lf 3490073) (lf 9002758795676143108132) (lf 40134926082057)) (node (lf 8560118009301034107016) (lf 9150296712871999160344) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 46734143692805) (lf 1116992771199516718) (lf 46734143692805) (lf 46734143692805)) (node (lf 7852597349) (lf 765699906710355976) (lf 7852597349) (lf 7852597349))) (node (node (lf 10403094675) (lf 3375433) (lf 7231916403891613597738) (lf 10403094675)) (node (lf 61026049810447) (lf 8265060162915189489688) (lf 61026049810447) (lf 61026049810447)) (node (lf 59928820162573) (lf 7379562422871689527354) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040960235) (lf 87970459795468) (lf 16040960235) (lf 16040960235))) (node (node (lf 1269787) (lf 3449251) (lf 1062977062656868412) (lf 1269787)) (node (lf 100617327796375) (lf 9150503881753393463326) (lf 100617327796375) (lf 100617327796375)) (node (lf 64327672045637) (lf 9298167931624653324364) (lf 64327672045637) (lf 64327672045637)) (node (lf 16577880243) (lf 1062950674377408524) (lf 16577880243) (lf 16577880243))) (node (node (lf 1026915284316102788) (lf 107214866432046) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 1126004372998013082) (lf 9150539916047970631720) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 614427) (lf 950373881993625642) (lf 614427) (lf 614427)) (node (lf 2056379) (lf 1071934784022216718) (lf 2056379) (lf 2056379))))) (node (node (node (node (lf 1204359) (lf 16577847487) (lf 936838893184614436) (lf 1204359)) (node (lf 22542605918217) (lf 1135014320964337722) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638576082975) (lf 7822239236948668891180) (lf 34638576082975) (lf 34638576082975)) (node (lf 15101305045) (lf 1071972722139840568) (lf 15101305045) (lf 15101305045))) (node (node (lf 11476885643) (lf 3195179) (lf 8560118002699601379364) (lf 11476885643)) (node (lf 33538393350187) (lf 7600833261072361553944) (lf 33538393350187) (lf 33538393350187)) (node (lf 15503843527) (lf 927853678659469358) (lf 15503843527) (lf 15503843527)) (node (lf 1892455) (lf 747672308961034248) (lf 1892455) (lf 1892455))) (node (node (lf 14295408773) (lf 3408215) (lf 801737494722134064) (lf 14295408773)) (node (lf 11879686313) (lf 9297915704756752678942) (lf 11879686313) (lf 11879686313)) (node (lf 61028331806735) (lf 9150593969139103825978) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127639725) (lf 114359947362316) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1302559) (lf 927848735823216664) (lf 1302559) (lf 1302559)) (node (lf 11511056563710617518104) (lf 9150359772062875484200) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 679959) (lf 950373879711924232) (lf 679959) (lf 679959)) (node (lf 16712114405) (lf 828750301896310798) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 10000343173) (lf 3219847) (lf 828759099197292592) (lf 10000343173)) (node (lf 57727649128457) (lf 927853686511222860) (lf 57727649128457) (lf 57727649128457)) (node (lf 35738356260921) (lf 9150449846254446313516) (lf 35738356260921) (lf 35738356260921)) (node (lf 123709622460577) (lf 1099008065611399276) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 113810124955783) (lf 3408183) (lf 6789194543922755797030) (lf 113810124955783)) (node (lf 59927477723173) (lf 7379517368183718068248) (lf 59927477723173) (lf 59927477723173)) (node (lf 114912455614601) (lf 7527109351664846848054) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004648) (lf 8560081958509419560968) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 6715326495144419672198) (lf 3228003) (lf 8707718983484380266544) (lf 6715326495144419672198)) (node (lf 16443187379) (lf 1134993975837835294) (lf 16443187379) (lf 16443187379)) (node (lf 44535523156041) (lf 9150512907644345892928) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040943823) (lf 765703198936973324) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805829785) (lf 1008913529518686238) (lf 10805829785) (lf 10805829785)) (node (lf 12416524441) (lf 9297978760649094119464) (lf 12416524441) (lf 12416524441)) (node (lf 1777753) (lf 134154579509260) (lf 1777753) (lf 1777753)) (node (lf 2023607) (lf 7010510423617259749390) (lf 2023607) (lf 2023607)))) (node (node (node (lf 11208351879) (lf 3457297) (lf 129753110380604) (lf 11208351879)) (node (lf 128104984289445) (lf 1135043458626453624) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115624272048) (lf 9298086849239174463532) (lf 106115624272048) (lf 106115624272048)) (node (lf 1925349) (lf 6789041405042750504968) (lf 1925349) (lf 1925349))) (node (node (lf 5436219401) (lf 3350935) (lf 1044926379994873894) (lf 5436219401)) (node (lf 61026184060971) (lf 7600923333064909127704) (lf 61026184060971) (lf 61026184060971)) (node (lf 1663051) (lf 7822338321638029361206) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 1098953083654209544) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 101715094446217) (lf 3285391) (lf 8707800052675719594040) (lf 101715094446217)) (node (lf 34638441930791) (lf 7379562407478526738462) (lf 34638441930791) (lf 34638441930791)) (node (lf 14027432137) (lf 9298113886230101524552) (lf 14027432137) (lf 14027432137)) (node (lf 130857723298000) (lf 96761050169356) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 10773096719422698307588) (lf 878307491996762156) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 94905178124558541550600218) (lf 7600959370658021179432) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 16711950553) (lf 950360687585460262) (lf 16711950553) (lf 16711950553)) (node (lf 1121531563521802424) (lf 8781451897892126474254) (lf 1121531563521802424) (lf 1121531563521802424)))) (node (node (node (lf 110512261111941) (lf 3440927) (lf 765702100633337892) (lf 110512261111941)) (node (lf 58827831894059) (lf 6715371531134182948888) (lf 58827831894059) (lf 58827831894059)) (node (lf 117111747322053) (lf 927843783054671918) (lf 117111747322053) (lf 117111747322053)) (node (lf 7315693637) (lf 855771899257929736) (lf 7315693637) (lf 7315693637))) (node (node (lf 7748434236364146507923) (lf 3539273) (lf 9002803834970951778346) (lf 7748434236364146507923)) (node (lf 61027123585039) (lf 9298086838244058185752) (lf 61027123585039) (lf 61027123585039)) (node (lf 100344827939109294114947084) (lf 8265006138411358617658) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846282987) (lf 828740400519954444) (lf 16846282987) (lf 16846282987))) (node (node (lf 1269907) (lf 3187075) (lf 1099008059235991612) (lf 1269907)) (node (lf 7010591510958326464662) (lf 9298086841542593069086) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 102762089264516544363790356) (lf 9298167932724164952142) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 66528306159701) (lf 114354578489356) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 88858040197222780681601030) (lf 123158389325870) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723570860077) (lf 9298275998224501112872) (lf 68723570860077) (lf 68723570860077)) (node (lf 2056413) (lf 1098994318964588586) (lf 2056413) (lf 2056413)) (node (lf 8389615677) (lf 9002866869972572291086) (lf 8389615677) (lf 8389615677))))) (node (node (node (node (lf 1597587) (lf 16510730430) (lf 792724804620124198) (lf 1597587)) (node (lf 57727649128487) (lf 954870336271843392) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691405495) (lf 7084387488397454164012) (lf 106115691405495) (lf 106115691405495)) (node (lf 14832804045) (lf 116012436029500) (lf 14832804045) (lf 14832804045))) (node (node (lf 5167489035) (lf 3359023) (lf 936838887815741476) (lf 5167489035)) (node (lf 24741897609229) (lf 9297933715856727310360) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729259987013) (lf 1135019264605519918) (lf 57729259987013) (lf 57729259987013)) (node (lf 7449927719) (lf 8707610875103090622472) (lf 7449927719) (lf 7449927719))) (node (node (lf 2080579607) (lf 3359067) (lf 7674674293757002055728) (lf 2080579607)) (node (lf 1466419) (lf 7379472335485979164702) (lf 1466419) (lf 1466419)) (node (lf 100949364644900102929432590) (lf 7600959383852160712768) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 15906676909) (lf 747687700647411724) (lf 15906676909) (lf 15906676909))) (node (node (lf 10551960982613777367054) (lf 1116999920173121560) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12416639145) (lf 864783491727212584) (lf 12416639145) (lf 12416639145)) (node (lf 103367511432038938879508502) (lf 116008006303756) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16980549845) (lf 936836692953399310) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 13221666949) (lf 3318163) (lf 936845490254381104) (lf 13221666949)) (node (lf 97318121824421) (lf 1135019269370642508) (lf 97318121824421) (lf 97318121824421)) (node (lf 4362592313) (lf 7822320301741961707564) (lf 4362592313) (lf 4362592313)) (node (lf 123709823778976) (lf 765686706262343688) (lf 123709823778976) (lf 123709823778976))) (node (node (lf 113260302033034) (lf 3211577) (lf 8560081975002093977638) (lf 113260302033034)) (node (lf 130304007577771) (lf 9150404799263056248856) (lf 130304007577771) (lf 130304007577771)) (node (lf 128107668906181) (lf 9297996782744185028662) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757233557544) (lf 7674647250169005228040) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 10330573011789929414664) (lf 3211625) (lf 936846584397135922) (lf 10330573011789929414664)) (node (lf 12416491669) (lf 7527091324072197799966) (lf 12416491669) (lf 12416491669)) (node (lf 5436465225) (lf 9298113881832055013440) (lf 5436465225) (lf 5436465225)) (node (lf 16040943823) (lf 801734195516096524) (lf 16040943823) (lf 16040943823))) (node (node (lf 123705863954585) (lf 107213658374184) (lf 123705863954585) (lf 123705863954585)) (node (lf 136902151184537) (lf 7822257249148155150376) (lf 136902151184537) (lf 136902151184537)) (node (lf 5973385241) (lf 116008006680590) (lf 5973385241) (lf 5973385241)) (node (lf 8121147449) (lf 6789167509130851991566) (lf 8121147449) (lf 8121147449)))) (node (node (node (lf 7305658333200028598407) (lf 3227925) (lf 1044949473497514064) (lf 7305658333200028598407)) (node (lf 101716705222793) (lf 6715326495137909162008) (lf 101716705222793) (lf 101716705222793)) (node (lf 106115221553312) (lf 9150593961442522431532) (lf 106115221553312) (lf 106115221553312)) (node (lf 1990887) (lf 7674485120582419595272) (lf 1990887) (lf 1990887))) (node (node (lf 1225023082331226120) (lf 3506497) (lf 8707718977986822127654) (lf 1225023082331226120)) (node (lf 34637904994319) (lf 7527172385566955733016) (lf 34637904994319) (lf 34637904994319)) (node (lf 15772262603) (lf 8265069186607118663734) (lf 15772262603) (lf 15772262603)) (node (lf 136904835670185) (lf 9002893888271801679880) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 119309428072601) (lf 3195253) (lf 1071961172301299772) (lf 119309428072601)) (node (lf 93696104730989123407855654) (lf 8265006123018195828766) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1728595) (lf 7822347340931912024140) (lf 1728595) (lf 1728595)) (node (lf 130857454665904) (lf 1044931877552914444) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 10773348923200854310916) (lf 927848737165393964) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 138001528610995) (lf 9298059825442386935848) (lf 138001528610995) (lf 138001528610995)) (node (lf 16711884953) (lf 1062965521677123622) (lf 16711884953) (lf 16711884953)) (node (lf 2056315) (lf 8560117990604973473806) (lf 2056315) (lf 2056315)))) (node (node (node (lf 900812293645844612) (lf 3178789) (lf 8560054952304818077732) (lf 900812293645844612)) (node (lf 90068884532266470469812234) (lf 7527028270378879615000) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 125908377247941) (lf 900825483422728238) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 1062937482117349384) (lf 6778560549) (lf 6778560549))) (node (node (lf 1243006692703223812) (lf 3359055) (lf 855777391849996330) (lf 1243006692703223812)) (node (lf 91277957943849737030778894) (lf 9150593950447406153752) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 130305886871749) (lf 7600959380553625829434) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 765693303332175884) (lf 15772246187) (lf 15772246187))) (node (node (lf 10671579275) (lf 3211649) (lf 9003074085033454960744) (lf 10671579275)) (node (lf 9076653869361651826838) (lf 9150593953745941037086) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 134704470204565) (lf 9298276022413756923988) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724936101522781798484) (lf 134148203708428) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 88859811120685952352403462) (lf 878307492667850806) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1423205656265465914) (lf 900814488306303020) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1728667) (lf 950367285326413872) (lf 1728667) (lf 1728667)) (node (lf 8389369917) (lf 8707908115977032499214) (lf 8389369917) (lf 8389369917)))))))
set_option maxRecDepth 524288 in
private def p42202 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f249078eab0dea0a2c14683e107c6026430388050c4e1caa907c8631dce3a6c0e785131cd221248f78ec306763afc072835507960c841cc88ad12ee22f24a4cbfd06362e12431ce9b0a2639a4424877510c63b3c4a48ee104ae47b476d85730ea248124a4cecf0ff621248f78ec30f8e19bc111869d12921ada906c46500821a4c24252098ada15cc76d91fd88ca01043498486929321248f78ec30f8e19bc8fe8ebf0a2639a449f8837119625244af87810ef615b42b9864f0ec63b6c23280410d2612242748ecf24123b8c38682bb1c89482e1ed9192a4133b3c1a88e451dd20ffc20183c505460cc4755801b24031bd414748639d36144c734884923de3b0c431821104ae3b8433787c70d3a48042b685731db611940208693090e127435d8943107a23047748398a4033a6c43182571dc221248f78ec30f8e19bc1088ecf1dd20e6445f883712be1fec3c04863909247bc76191ed1db619ec9008ee10f8e218a903c88b106624f435b48639d86088c34e86b7128620f44608399086a0c7241fc83f10c548062898e69109247b476d8573240148167228edb1b2e3b8c28684f1057631243118586a40725dc44a52019d9e391476d87750ea23b8c286880109e20aec6278c490c4620428fec1cf0a2639a442491ef1d8603943b28355064a22b4419895d23fa47b476d867b0ae61f143be51fd909247bc7618355039e1d942898e6901ca0c944568833127a084412b8ee10cde1f1c34e86b68a27212401e85131dc61a340f7825706720d147708ecf1d7e3b9c33787fb23f947fe4468979115d47f63b281d3109247bc8ff8ec28a2739142898eab007a21248f78ec306720d147678ebf1dce0aec40081d30eca19d48fe91ed23ff084411f82571d363b841aa87c70ef62574419888b115a1354001c003064947f67738ebf0e0621248f78ec31db6143427891fd03de08fc12b8e9b1dc20d543e38c13189a1ebc1be85a70fb147f642491ef1d86195432b868703d23b845c782231d3647ee10591f5802a0a32289c08b054e47d4767450d8a2617d428651e189a612544a7d1a3032521268f08edb0d260b0c7718ecf1c8a0af475581eb01161b9c14991f51cd2212475f833b1dce19d477388011cd200ac04586e70526365c8fd870d0146253c428c92510a147ee23284e9090a12248fcc5cf23ef188c2c248498056119404581d10796039413f88951066212442e80a3020213a42b68488a3eb1b9c0e8833f06720d147618ebf1dce0f2c33a88010eca09fc44a8899106620ec464895d11620ff43bd83870645478672282bd1d56022c1618ee30dce074476782930cee13c401791f51d7e0f2c13f91e1112947d6017846106720cec7348ee70ae6028c23a91f3909a47c64b388e4a3c320cc8f051ef84a647b476d91ef001e008c01e8e6906660d0475f8ee71d9e074c07287650ae6040442e8833115a0c9c1e283cb05123aaa8f7c25323da3b6c0f7833f06660d0432b866b0d1a39a475f8ee71d9e3b8c072857303a61d94400877f12ba20cc4568327078a0f2c1458eaaa3db010434981eea3d7022c72251e986823b9a8f2c4511cf5276e60082e905ea3aac72f89db23bf024c14449db8df63b9437a8ee30dc630048f28e9b23be0bcc75a8ed907b63afc4ed842d1825276e4ed835503e63b0c5c782531d1619e438481d91296479e4b38882a3cb1bec37f8c0123ca0a1c77286f51dc61b8c32e8057041e082c8f38ed905c23ad411f824b1d163b8433c86990e12251c41980bd12a6145439751e780ae10ac05c51e59dca397c29782f7188e3b64059842f1641478e37f8099051d478642480a2926f20ec49b8652a3bf3a6c1808c01236a0b6c16e91dd9cbe3b948edc09323b31bec14651d78e1222544bb8946a3ab13c469751d3815e34da8dfc5a50b4646fa8e8c853239f25f443940c18d1e120205fc0bf002a030253bc391070e0e4c53b51cd87160e5455a4ee99d9e11147614e479dba3ba42788e469d533b9c2528ede9d333a647488ea305b23aa274cd1cd1d320b4c74951cd85ca0b4475951cb8b4205e48e4c0990c0d471e3b586830f453b2e3e487c31d9547168e291c71d520b5472d51c785be0b4c72851c59d66394c1758ea2a387024c8e0c6f5052146fe31b91bd9032180429551bb8b42181a8dcc29707962fea8dbc95b11e946d674d8eb505a23aaa746c21f04263a328d9c5d70c7912fe0ba81ac896b12fc25a85b4a3630f6c1988663052146be37e828c8edb16d4303876d0fda19a28d6c3f10fe71fcc3f8866882fb05f40da91ab82fe008226ac69d03f9133e26a85a3099d46a6232857f0d1e12228d3c66f0f861aea534c0ad14d11be637c86f70c0d46962ee816894d329740588a68a34705dc0bc8020a34324a435fc97b12191af635f86430d79467e0bf809a89eb136427a519d89ca14ca483c5b51026181a422c845120d466e24884dd0a9614b28ccc4910a61465e3f7881ca32b3a4c75782231d6d464e37d8290a32318a40ca518f8c5e172c08f8393033e46360a283eb90e625f4433416d85120a340bd86fd0dfe181a0b1c16d0b4e058a1f4c3eb0c0a0fa2393c6e70e0d05f6096817d03691c5e38b87270cd1462e0c081aea31316bc2d285e380f213422c5c5610b16178c2bc518782ea06ba8c2c1230335460e0e882ed079209ea8c0c1cd03b5) (q (ReplayFast.packedGroup 6 0x39a42898ee30cea200422383331d7e1d9407289651c8a00ac201894d11a2210c40449658d0e1d824a8c6010a1d25363bf8101107e2592404c5130ca239a441a8ee70ada15cc76d8465091213a491b45138ca239a41fe8ec31d9e20d4773868d03de0b041998eab12a23afc0e883cb0eca039419385131162259c44c465187fa0cfc7614649901217dc40843fd9d9e20d477380f71d6a110c722865107fa1914324867b1db647b41608eab12a2022c13e8895106623247678ee7109f1fec20143fd9d9e20d477387fb0ca21a3472280f71d6a3b3c22188351dce0ff44a691d705820ce475589511cd20744045802b0806232446688cf106620ec41e889512c2213c13e80a30c9e13a43bf856d0ae63b6c6cbc4650911253607b8eb51d9e110c41a8ee7008200f476d8e690ae6100c466883b12c21f143c043fd870220d475f83fd23ae00f41a543fd83a6194407b8eb51d9e110c1608eab12a20ff2328d2050082119407b8eb51d9e110c41a8ee71dc6200432881ed0cea25342748489241a15b42e78d9706723afc3b292090efd365e6cb91f6929b03dc75a8ecf088620d47738ee3100219d4201894d119d48de41a8ee71d9e3b8c40086750e1d48ce3f58772a40b3b3c41a8ee71dc6200433a8e451db613c4902894d907a253438752059db6391477188351dce19d407b8eb51d9e110c40092051cd20ce475f876512c648a63e2877a91cf118423a877f11ce48964ab8962a40b13c40178461100219d42b9840308ea47c446646519d9e20d477391ed23ae3b6c01e8e690ae648121fec3cb0a2619441fe520992c220ec4668402a3af03dc0f786870d1a1d82431c6a90415217e37381d1011613c48eb48359d9e3914912883501ee3ad41a28341067639a47618ebf0056110c0e980e507f6232446588cd106620dc41d88ad1152217c4318313071203fa41ac3c5244a03dc41a8eb52466024c8c982911dca197491a8e9b039e1a7c1a0833b1d863afc221821b2452482291ac057041548ce72280f71d6a48c60638e5ea45725e44545225906a03dc75a9225078a48c474d922b0416005402b91931cbe0b8c772523181ee3ad416e82db245f3b9472f922d8126464a915c0f71d6a197435482911dca024c1718e5ea4530d441aa8e9b244f081c10480150cba0a42912ce4501ee3ad41a28341067639a47618ebf0056110c0e980e507f6232446588cd106620dc41d88ad127e217c431832701fe0d441aa86470c9a0e241c68e9b0d6e488e10492218d4e3b8241ac0f71d6a3aac0e8895106820cec7618ebf1d9e391422183cb1069475e8eb827c92a33aac07b8eb5236a0b544a880571cbd254675580f71d6a46d416b820b0d523b92421c84312a148269048312a43725dc4455209915607e4447c83b111d24ee3298843127547be37886f30c0d144e07b85131d6947767558eb5236a0b4c1b68ed890930c4c4458977114d1df622383128a27144c72246bd893a1af2289c08b053209e21a9c88d12f2225a07bc84901ee08fc90f8eab06a63b643be81ef001a081c1b68ebf0a2625761e58ece8a27212407b921f1d5608fc1a98ed90efa07bc006820b0d523b94374820706da3afc722808b06a248842898e6910c622c4767883b0546226413f435381ee488490d83528efb144c73486911dce212407b823f23da1a1c267920923de3b0c77087c70cd6195490f8eab24423b6c01984610412082c02180571cbe023c8ee920f1db20db475f80e50eca002c3be895d106147761a885131cd21a44773884901ee08fc8f68687099e48248f78ec31dc21f1c335922106a63b641b691dca43f08fc90f81ef23f7195432b91faa44308fc42481d103a63aac75f921f03de195432b820906520a2a90fc00d001e082c90ec65d0519486e11f8849078a483c755921985160a2432b9217801e07ba907c3c91d9d477675f876510c61df4456895d92ee25721a9c5131cd2212407b823f23da3b6c1a98ee70ae619ec8f78ec31d9e10dc90287fb07fe233441d89610f021f1c8d7c7511dc10d4e07b823f0a2639a442491ef1d861a440f7800f0676391475f8ecf01ca0f1c1a98437064222b441988c907f60aec1518ee31d56276e37a828c81ef03dc767486381ca0c8226ac2e523ba3aaa07bc0f71db2218c77384d5078e0cec75f44d5909203dc9078eab10c63b9c8d78e9b109247bc76180f71db20d5c4318ee70d22073c2898e69001e024c0f78e5f0422095c19d80491dc23afc26a80e513b5485641e88b2a35f0a248d7833b242705ec1f651dd85e60bc48ee5211851a1bec772520f909247bc76180f71db210dc74d81cf05ca0f2441a8e4493b747fc190483581160a8c1fd82790ca3480c46440f790c63b9c9078ecf1dc603dc75582a50dce3a6c0e785131cd221248f78ec306763afc072835507960c84458883b113247ac13f40f790c63b9c9078ecf0d223a6c0e785131cd221248f78ec313b607bc108825706763b8475f80e506aa03dc04380931cbe3914024802b09aa223441b8835115e002c328832481ef39a475f80e50d3a073c6cb828d0512199437f86fb078a0f847728321115e20dc44681f909aa0bd40218e5f004203dc2d881ab0a56030a4edcee3001e01041468e451db6143437d84f10576276c772520f9d9e218c77386911d3621248f78ec31b2e1d447708ee90446) (ReplayFast.packedGroup 6 0xb6c8da82dd05b2397c7728ed90126482a025ceb5009625dc43f8ecf115f000c74582a90ae20cdc773483b80063a2c3bfc02d1c8915c60e6867d03b1012e74d8eb507020c7c0018e8b039a222c44a8335066e39a47678ee7055220ec4578eab106e0f4c1e483d10ff6000c74581cd0062075c442895712c619f46cc8d9523d609f4325864f0dda07e40fd877b0efe012c3d3857106c217c445b897b124122be0018e8b039a3ad476782a90062075c4418967129619f445786fb0dea213e8dc884e915f3ad472280c71cbe22b60498290909f3b8c77286e50e0d20ee0018e8b039a3ad41548e690062075c4418967119a3a6c1e288370fba3aaa41bc895111609ec13c864b000207ea3eec3c507b63b6421c83fa8edf000c7458293052a0a3c75546479106259c46683fa87fb073414a827884ef0a4475540f78116000c745802d039a21fc07b827d0c8a077a07bc87f00063a2c0168ed9039a226441d88b101ee3a6c0ef81d70c8e19f410a8ee71d863b3c1e483371d7e0d6c19140f790fe000c745802d1db203dc77082771d7e1a9c0018e8b039a077c33586790cfa19fc7718ee71db61dac23283d58e2a19a213bc0f71dc21a9c43f80031d1600b40e683d503be075c32386790cfa19fc1088323064e3b8c7738edb06a203941068e69001a1c948d440f790fe000c745802d039a19cc0ef400580ba0832001c3fd03c21dbc1fe800304823b0c0028eab01ee3ad43ee827705a620dc76c91dd1d9e110c42747dd9d9e03dc75a83fd00060904761844300061dbc325864507fa091477082411d86475c10880f71d6a0c4c455883b0f92250435b476f87fa000c1228ee1235a1a647728ecf115e24e419d8ed90ede0db41e2883711591f563ea85a50fb946b676783fd0006091477082411d86475c10880f71d6a110c457833b1dce19bc3e389391db20db441b83130d6e22ac4aec96712811dbe001836d106e0ff41208ec3048a3b8477387c723ae1aa4604820f002e0cc43b787d4906f000c0028eab01ee20dc75a4939800a3aac07b8eb505a6483c45648af81ee3ad41fe800304823b0c22180051d563afc1e588ad05a6213c76c48ad87fa03dc75a800304823b0c22180051d5607448eb821104f648c444a484f87fa07a40f38003048a001475591d701ee3ad416b82d51dca397c3548057041e0dd4427876123ae274400186a907fa07a41228ee104823b0c37786690f9230a43c387d4909f107c4eb91ad030706140c18020906f0b5c16a8ee51067397c404c6a90eb7015c107400380060ccc75f89391012226441d88b10006001407b91b5115a1d6a404ce9b07fa000c12d8ee10d3a001407b91b51d56475c108895d03a209ec13c864f0002001c0fd91ff064d000e00280f7236a3a6c75581d123ae0ff41088ec3000620cc75f835503f2223441b8897115e3b3c1e588090c9e09ea419c0f71d863ad49048003000a03dc8da8e9b1d56475c1fe82111d9e0cec773884f1dc61b9c40088bd10662324201484f87fa03dc13687431dca03dc75a8005236a3b0c1fe884f23ae08447558e9b00061ba445e92319066229c18948bd83a2222c44a81fb000209f2427c0f708923ad2425c9791095000e1fe81e11d9e213c07b864b1d8600148da8eab03a2475c75a8443000609ec9078ed917fa109c5fc400381ee3ad47618443109e0ff474d8005236a3aac0e88211112a225c4198837117a22341cc81f70002000c75f833b0f8a3b9a427c00501ee46d43258eab03a2475c4278833112a47ac13e484f9d863a6c1aa8ebf1d9e0cec77388c9109d1c3677188010e19213e07b8eb50886475c42748ad878a22b2001c00501ee46d474d8eab03a2475c1fe82110c96193434e827d1dc2225c44c825b106e20ec761888d11620d5400181f6a42323241fd51b990023b8a418c83100151d6e0028eab01ee3ad41998ecf23723afa002c0f71d6a0014761875b2413110c767475b81ee3ad490492111d360ff4122893901ee0a3437a86fb0eb548469088ed912720014761923106aa3afc1ed828924223b640028ec324620d5475f83db06a224e400d83310cc60a2a918c0f71d6a48249088ed91272475c07b8eb505120a3437d8ee505ba2ff420f8bf8a42303dc75a9209242220cc445923112720a32918c0051d860ff410880f71d6a1bd437d8ee50eb60b841228e9b039e0d5c34f81f8a42324e48eb83fd042203dc75a88a724620c4c1709210a46303dc75a9209812648169188e44a3d30b84189493983c20ff2404c1cf06aa0c8a002c8090df60012404c3fd04b603dc00286f50eb5001600283fd03c20f1414540059012001445648b3834e39ea456c3fd04823a6c0e78341067e3b9c734876501ca0c9a002c3fd04823a6c07b8eb5000a0b6c16e8e5f1dca024c37d81e10519001600291e8907b06ac05c400587fa090474d88af106e22340e7821104b63b8434e81fb0092397c0498005116620f449c88ad106623248eb866f0eca194c371828d05823b3c77188010801475e07b85138a263ad2423c6fd0c0d20d64b3894a8a0f141c27f860687fb03dc75a83fd0a2739141578ece87fb3b3c41a8ee707fa144c01180411db600f473487fb108d25964bb88ac908f15cc33d8ec3108e25340728808908f1d94404c3331d7d194642388708a270ff47618ecf106a3b9c07b8eb50ca2))) (q (ReplayFast.packedGroup 6 0x3b8a3bbc0f70eed1dfe4bb887f10751dde5c282890516135400a865d04163a6a383c75b1cbd07fe00181ff1d15077e0018e8b0cf203dc0048ec3039a084410a8e9b0d4e233c72f87070eee3aac373808f05d609f444c896711061dfc0ef477785120054105470780061ddc745439786da1a9c125820881ef03dc4b18eaa81ef0c5c1498ecf00123b0c0018e8b01ee3a6c10a883b110225e445f870702720e5c1748ee5088a0e6c3e4874b1dc10e5e0018e8b1d8608547738ee923ca2e7a07bc0091d86000c7458ecf0526073418b8397045e3b8435388cf234e397c76c808f05d603da1cbc70702720a4c41d887f110225dc4bc8895117e0e5c0018e8b039a460c104801700ae197c35483311cbe3b941e2808f0dd20bbc14048978dd20bbc047827c8ae3002400183310ed60d3c7658570872f0024761835106da0e5c21b8ed88e0f225c74d8707119e3b8402b88af12c63aac14980091d86000c7458ecf1166083c1a8836d1db210dc8d848b380ae460c457883b10fe25dc44a865f04061aa477286e91b323b648dc801b116546e60018e8b039a0cc41e2827f010e22ca8c1c8af107621fc4bb88950416081c354836d2305233e353824b246922be0048ec300063a2c108822f2442082a383c8971d36258c7558e5f0e0e0bac1778ed91dca1aa418b91a68e0f258c755808f0526000c74581cd115e20ec43f8977112a1c1a41dc0031d16073441d48af80123b0c0018e8b1d9e225c74d89631d560a4c0e68211045e3b8435391a71db203de1e48279112a25dc07b8e44912f258c755829300123b0c0018e8b042a3b9c4678e5f0c87012417381cd112e07ec321864b03b222bc8d74897839a222c446897712f221fc44b81d90c8a46ba773c0031d16085414981cd1db20d5c767804b12ee21fc41dc83b03ad233e8f28e7b034e02fc0e5861d0c721cf48df484f92ae233a2b8c0f100063a2c19887630ed63b9c767867d109e15c28d8c1cd0ce61f240ec8399110225e445f51af811e0b9c13e48bd85d21a7c45e51ad8d3e1cc28d3c36d0411365630b858492c739147678293057e3b8c3fe80031d16073433c802d00123b3c0ef888312ce2334774840292670db419891b10cbe249600a820e91d3024c14640e38c42202a025c88b112a038a004c0031d16012c77180090eef0adc76740099d9e000c7458e45005a012c77183371dce19f400483c5039a20043bb48b3916602e2457d20310fd213649288e887fb000c74582b51d9d012e004804b07fa0f6c3a391968fbb07340ef43fd9d56391400483c507fa012a3bbc1df1106259c466840087fb022c0018e8b005a3b3c14e81cd0e8e3b943bb86e907fa09fa3bbc0031d1619cc8d7470d8926134a13bc2191d3500260018e8b1d9e00240ffc2b51c89038e17283c904f609e4325800103fd002645780031d16073419b8ee70cfa0cd4734803103be220c4b3894b1d9e012c722800904ee3a6c07182190eed09de1b38331002e081a071ce4500120cd47348ecf115e000c74581cd066e3b9c33e803103be220c4b3894b10fe25dc445804b01c609dc386869d0eef1f74770470d80063a2c0e682910036024c1988e5f06a201240fe42779c8a22540018e8b039a3aac04582770e0f09f4244c6e70dd23b8c3a38ee484ef3aac00182e905ca3b9476c844d063a1d1c16640e39c8a002419a8e691d9e22bc0018e8b039a0cdc773867d0062077c442895710c2220c4b3884d129621fc4bb88951116012c37180e309d209dc2448eab04fa0ba41728ee51db21bbc22682cd0639122637180031d1619f437a8ee310021c1a13bc6650cae000c7458031039a0004003808b02023aac2b685730df63b6c77284890d3e00440fe83510661038e37180031d1619f4051808b1d561bd43864009866a39a445780031d16073419b8ee70cfa00c40ef888512ae21844418967109a22044bc893f10fe25dc499804b04220984123839f1dc23a6c198869d0022007c07181010ada15cc76d82770cae1b8c244848709d2127405186bb00121ddc32942778ae63b6c2b6869d00063a2c0e6867d0062077c4418967109a22044bc893f04ee028c2748483093a469a13bc087011609da457c04b066a39a476783371dce22bc0018e8b039a19f401881df1106259c4a587dd0f863b8249cc495004122be3b180031d16073433e803103be213e442895712c61fec3bd47dd80063a2c33e874b0ea2213a3b7c4610ae611ca025ceb500063a2c02582131d3608441b3822b24450ff644c89671106077a025ceb500961dbc1e2836700063a2c1fe8207041e093c3548ee11dca19cc3ee8eab07b63b3c76c82a905c236523eec0031d16073414a82d70dd21df63be827a87fb0f140018e8b00ae397c76788af10fe220c4bb8967112a23343ee8eab05aa023c1fe47dd80063a2c15487dc8efb22644b3888303b11dbe02583671d6a000c74581cd05b224e48d4876f235a1dac773867d03b23b3c440897911521df28d6c93906ce46a41488eab05b20cc400b8ecf041e22bc34b86a910fe3b944bb86e912a61cc28d4c65d0cc6083c00b8330a3073b9476c8d998dd2460a6cac8af08722506440922b062524e61b388b685b30b6445bc0150036083c32f833085b30b64107801700ae0cc472f866305aa09da16cc65d0d520a4477282d71d55012e75a8e9b0096) (q (ReplayFast.packedGroup 6 0x182430d8625172a2e3c2a38396a3af0c2c5c251b98c5e46b40cf51b58bbe1eac0ff83bb0fad46b60568b849267029406f44d587021f6a0ffc933172a175c26a81ff0f5626f40dd87870f2e258c323881f10321f6c3f783a3086546a639a91a78f0e1e5c334518387ea2e22497c7ab125d24ce49984d583fe1eac4de87711712135440f8819080a114421484270ed21f8c5828b87173218bc0b9918510e622cc0e1897d172a29cc493860f0b8a18cc29a875f0d06191a26ac1ff09aa06e458244d58ee22e240ff89bd0c5e22cc0e18b9514e6047c773887312fa249c39c873d0e6a13545c88b990a82183c1cb4ee782e618bc0cd8895882e2e120ffc1ff11293b663c3879712c507fe76c84051dce2c148c18b8b0816103c5c481ff170d460e7738b051db210143b8845917120ea420a8b869db33b645828ee79dca24ce4998b8a9dcb10a41da84589db31e4c5cc860f12662e2c3b88b8902e618ac3d589bd0f321e1c3cb83b5172611642dc8427170e4614439897d124e18cc32387db0bb615245c64ecb8c5220326ccc81912c71cd439c86689283177c0b34933904e2e643d589bd125f1f8c314880d10321bbc39c84d4921f25f449348df90e6066a212c42511a704cc0d745138bbe144a45fc1c511151dfe2df85610efd22f649788de916f176c36c87da9167175c44b48af8c4a1c844064899821a063a44bc1c7106d042e21681fe820b042c0828020912b2e54445c61d236521be317840b02e6066a41bc61d0c7920ce486878f92f623c23c1c96f121d1dfe2bc81410efb24344bd88688ee31fbc3d5875b8846206a383c5d70911192e35088188c8f1eac36086690fda15c639a88188a2704ac0b344d58f061e3c33444b5925e21ea244c61b0c7910de439897d11b110763d5879907fb17443eb43978b8a18ca1b8c17f035d076e01a81da85c3173c311858285bf187c23b858285b30e4c2e5814484971ab435585b483ff1fbc0fbc7b71035077e33787c30d6d0016356800481ef1974047c0510415021e497886e80971a1425a86e08013002476180031d16012c75a8227010e099416f808f236a0b145c2408f811e397c0438e9b01ee0b7c0fb887f12ee254c0258eb501260a448c986e31dca0b748d6408f84963912043c0f705be07dc4408979127e21fc4bb889500963ad400480031d1607340438ed906da0b648d488b703fe0a4472f8eab011e225c13e81df1dc9021e004800300963ad404383511c8a031c72f81ff80ae07fc137820685bf012c289424b8096031c75a4087810e012c75a824b1d560b4c0048ec3087a000c745829503ee21fc4bb88d3083a065c16f805724090b7e0258eb501724812043c04b1d6a092c75582d30012000c745829501ee07dc43f8977112a10140e68015003a021c45b827d06e21b8c37386e91dc63b94354820b04de1a0433487711035092e0048ec300963ad421e824b240a03dc0048ec300063a2c0258eb5044e024c1448293128207da125c0f700963ad417082df245d03de0048ec300063a2c0258eb5078a03dc76c843d1d9e0aa432381f683ff1a9c3ad41f780123b0c0018e8b00963ad4113883a81ef0f140048ec300063a2c0258eb5044e07341ed8eab052a20ec43f8977112a03dc77282d70dd209ea07bc0091d86000c745804b1d6a3aac14a8227107622044bc893f10fe25dc44a80f703bf191432586e71dc6002476180031d16012c75a82270e860dbc77040f780963ad40018e8b1d560a540e6827f04f6023c8da91dd1065012e0018e8b1c8a00b40ef804b039a03dc1e283db07fa3aac0eb808b10fe25dc44a848904fd03de76781ff03be20ec43f8977110225e449f888b03ee3aac21b8ee50e96092c76781ff03be0024774804b01ee000c13591e51715092e76781ff03be20ec43f8977110225e449f888b03ee3aac21b8ee500960db41cb824a886f012c44a81df00123b0c0018e8b039a1ba445e88971d36397c1b6839700ae083c77086970ce60dbe3e486b683ef077c02580f700063a2c0e682890516006c04986630df60cc44998e5f1dca0d4474d82f5009207da17bc0970c0d092e77086a9041e005c2b841df8096002476180031d1608541178e9b072e3b82025c04b07fa3912025c04b0652077c21a804b078a0bdc108824a85ef077c21a804b078a0dbc125cecf0c8e20ea0efced901ee002476180031d16077c1258ecf086e303c5c5835705ed0dbe0048ec300063a2c10a82f7845e488c74d424b8652012a0efc04b078a3b6407b80031d16073410881df1d56092c74d84d50efe20da125c2110496000c7458ee10ce6077c755804b01ee0ca41e28ed900063a2c0e682f7041e1aa477286e905da1df217bced900123b0c02b8e5f05d62ff421b8ece83bf012c76c80f700123b0c1f38ecf086e0ca460783571d362ff40be8ee510420bdc355870682fb1aa437d91f5041d012e76c80f700123b0c00181df009609ac767843703fe0c6c60f89d707923aac145828917fa46a400a800f0126105c1b7817d1639220e37a828a809708441258e9b1d9e03dc26a80091d860d5c0018e8b039a07fc41d887f12ee222c02581f91d561a7c77287778df60a2a0efced90eee002476180031d1608bc77081df0ea23b8a3bbced901ee1ddc7558ecf03fe0f245c447779db203dc0018e8b0eee0a2c37a8e450572) (ReplayFast.packedGroup 6 0x12ca089c5d302254b0621881f6a57f4a4447745778ac215da95ec721185d4aee377926aa5732e5c06f88f312de215295bc48d09614ad643c81f3015a228e4ad88a305f94ace9488852a52714d431792770aaa15649588c2d186230bc47780af091a13644be9292a56349dc2aa8c2d172e30c2957c48d18614ab60578c30a557174458252a98f561f5a953d19b18614a6e1a4929b06954a9643b92a391720d8a089c79f02254a8608f8140a53f01a40a2529d8ac203e42bc52658a6a15042a38c3124ca30ba94dc03d03dd4616317841923094a66248924091c3038442cc8e110b14a5e4358854a52b016405e529391fe146a948c97d11fd49ee3f487931015051e034806d152504f60a38591027921c6438862d0a3a238448452558f5624bc925c7d3246246d2904c5570a1947e643588dca32b15046284b058aca2c12773c56524110b7e2b282de972f1acc2e3806d091a14fc2584b958e42201a5c6c607100e495439084e697171eb436087d297131eac40d4b058f22492a539c8b5124d044e2b286210225258685f82392329241638d8711247921ce0f9836286f3154c8cc41ff92b6228a060cb9506f2071c5ca837903fe2e5c5c580c1171206ec0e28b0514e6047c437887310f225f44ad8867120a0b640358b8d0baa2582060c10b01812e565ca91f924f5046e08d8ee6a51f06040da52898c0614425ccc4d70c0d0de61bc92890c3a2e64946c63d0c7e116c2d2928b8e9a207a1bcc0c1084e2e621bbc3770b660de2944cb9923f22e52943c7b724d14a162fb85f907d94a062b087790af149f63cf8584973349f453981ff172e172c9428b05023e2e2c1c98b99171221bc439897d10ce051493d92810baa01ac5c64b9982f62e640c85281a50249ea942c0c1250704cc2189186a5032e6431e527f8a4e02fa93ed27b173226f293dcb8b03fe2e5c4148b9497332e645c548d38bf2234a5ccc1ff172e20a44128b950c362e628fcc0c103fe2e5c4118b99235b1f8c5c9c7b7084e206a5c7c56523f1231e4bd88c6970f15842368574916b25f445a49bd8bb218f2060d1ad03fe2e5c4de8b871732208c5ca861d038e18fc31e92770ab217342ec8083171a2e3c5c98a7300d611b43bc8e7901823a0a5c3d1ad0c522e1c5ca9279838e18fc24485a50fc620345c8c745103124564be89150b3d2e1e8d68629170e07fc5cb89bd0b861f8c405880d0d121c843888b8f0c1a48ec582926b1722206c0b98423171149ae3d887b50cd148ee0dc923b085216cc40d51f78aca47da8d6d26b170e07fc5cb8b8b10522e5430e81c5037629cc582840f24ee2e3403591ad231d49de2ad92758baa18e2939c0f9031d49c6086926f8c52063a936c95b120949ae5c381ff172e2e2c1c38829104a2e545cc84890baa17645c6808314e60f0c0358e72a4d31f8c40d526780d60512071c79f01c5258631781ff172e20945cc861b12c12e4631781ff172e208c5cc87e31032206c39e840517224614439897d124e18cc29c88af171d499639e849124c71374295524f88521fbc927881aa31710bc8c5411382261612930c1750849497e2b48606a4b71b0492d87e51015497630c85590c71496e36692550cd149662cd813ea4af01ac09f52558e221f9c40352538b8215243195251809a01fa927c5b3249b10848c5524b8c4216126cac5651b2921f6470887ca4931814405524790ee0d8445cc96f11714916495886b92de21aa91ec7ad0f5219a2773c10900412e16314889492c318e429a85590aaa156c5c78b91171a1364057848d0a3522563f4880a8c8f259c4b041ff83fe1eac3238b8b0ee22e245c28b8f247a1f5c2d185a70bbe17442eb85db14e62e4c5ca8b8d0c1618ac9228895072e249c4be887303722c1408f8ee6912b18ac91f8895160a05cc08f819b121e0e5a922c5350a7a2e44921c4dd24831cf42954895a47e2254582523f885206bc302881aa473048420a9236970b191c5c5877117121eac0ff88b3172a18345c2923d0fae1f542d385b70bbe48e453988df160a06e491d48df8c5605cc319892712fa047c20b88dea47b191c1da8b8aa47710a48c352398a861b645c6490f921e21ca91bc5c50c5605cc8dc819aa4671fb43f58668a46315a4919522f8c56150c319522b85de44ca911c7ef085e2082910c5650c3e1612907c5650b09482623b8580a40b411481682e9203d47fe0308144a3d715942c051e58c52202a8eec629100d475e3f1880aa3730fac0a0513d823e21ba323c7ab03fe26f4323897d11fe2e1489e91b9103144f63d581ff0e5a1cf45c8862d0162475c3e986d9171a14fc89e51d78c5a175c2ed8b95171a152489ec48d0a3d021609884950b69020e041800d0109191e3d5913d160a475c0ff89bd11b2249c8ee87d30fae0e0432384051036207c3f687eb0d421b3433446478c8e112a8c1c7e30c36202a323c7ab03fe26f436686470fd6206c40c87430c9210bc8c18b98a3bb177c2e885d70bb629cc5c98b95171a18ac3058549072d44f63d581ff137a44f48dcc7e30fd62e644138b950bae1f4c8dac6cd0c8d44f68da8a7323ba2e6408f84350f5607fc40d8819080a475c8dc887312fa23648f2831d104e1fec3fe8b95227a175c30e87450c7147960ff844b0702209c3eb85d71729477608f862f0f5607fc40d8405237221cc4be89271016)))) (q (q (ReplayFast.packedGroup 6 0x1abc91940e18d6e194c49f40a9872e08444e98e8b0006397c0ed8bfd04de221c054830110a2028c070535b872e1b6c49486bf0c1e2a442e29352a6b34ce461853578076120a9aac46b0ae94d4e2ed89d70f561f643ba857508d6132c2d484930f2e469c91984df0c0d04be09a812ea6a3175c31c534f81f2064a9a6c82318721c843b0534b924e473c0cc53498c4e253a9a3c8fd12214d1608c87a2a68704b401053418baa190299fc91d0d6d4cf63478484a677187431f533989b2146a99bc5ef0a354cd60ba926ea66705ec0c75331906612ba997c6a9041d4cb61dc8396a657161c906834ea65313cc3818648879f0f3c46b53278fc62072992c00900060d22991c77d027d4c8630b85cd0c714c7e4118c36a493188c08c879f2492064a98ec83110b94c6e46f8bfca6331cf498bc7e31031146626c8518a60b0ca41bb48e5872e2a441c083ad11c94b762d787daa58711dc94c52b9827e1df42bb44fd89fa181a94cc6df099d494e3428480a39b07a40f38d96a363142c08484e1004146be24884ca9d1b185c31e498387122e2a4bec52d186125ee01b803b0b0525e602985b492ef11fc8f5412f825e00824b7c62d260925b62ef92dc92cf14fc95c48e78cf6239a4afc22f2361256e2dd92c291bf171446f49598d321cc242fc2a710bd255e2a9929892a718ac92941db8cfe076a4a2c1cf235d0e461c891cc926b0874746419d8c5e0672192c1d306490c8e0e98322864f074c193432183a60c820fdc1cf03f507e60e781f884fb074413e427983a209e213fc1d104fd09ee0e8827a85030744140447188c211c2239c46108e511d623084748af715842bd41d9839a076228dc62d0a3515e62b085788aeb15842ba41a18c5e06820ccc62f0331067e317819e8a4318b4290451f8c5a147a28cc62d0a311476316851c83bb07340ee41d7839a075a41cc9671071194e4bc8652924725e44af48e392f2238a465c979119522064bc888091fb256c47e485792b6215a449c95b1125216e4b7885a923325bc4b6491792f6245a075c97b01d523ee4bd88fa91af25f448c489f92fa227a247c8d7091d248646b8982923f235c4ac491d91ae2512475c8d711d523064ab88c090c3255c430483192ee20c248dc97712a5194e49a86528be3248c2f84919923e17c248bc9210be1167e48d859e91db24742cf485b9232167a420c9170b3d123e476848e81d7216c075400b9082002a41cc83900154c5634e81fd839e07f2986c123033718bc0cd52c78b8a18ce31586329dcf173c30f8ee6a56305d40db8127035d4a4e2ef92c68a270ebc28942e18aca0b82240c4650901121e23284868ee715a43b945878aca161a2c1c5650b05139e23484e689071194241448588ca121224dc46709353a2e0018e8a9d7f002475f52318372498290fc7e3171123fe3d8923091eb0af490f439781822a441cb861d261a30dc93b8c2d11ea18f431f85a70a6a4ac42aa8559252623bc6188c2f163a25f4316848d09b212fc47f80a50a3523d630e9277185a01bc2e5839503764c0c58e886d2526256c31c88f50b4617345cb8c331862490c61792c38a8a4b0a986c61d152203042eb863d0c7206ec29a8069163a18bc93b925d0aaa30b46178c310b92123426c80af0a3623fc4be88ef10a6219c25880df046a4c0e0dd930d02894bb601d850a91e7176c36c87d8872f4c0c9768c35152203044eb83970712303c2c287af1866182c96d810b0bb6307c616854911e64c4e40d881f0fda1fac39c91b5234e1f52479c5c508624c4c58e4397986a2a440608069262230b404185491ce6072c3d59311185a171431589d7262a2c141cb859b024224ac607896f11e612c435887d50f2e1e1c2188963103d4c564eb860b0c1e30cc61c85818ba21602904c70308d613c49048c2ea627237c5fe525b8c521e4c92d87d4a623176c36c930f8f561f6a986c11f163916162e8858491cb23940a045858c46159408c8584a2a745642b99152a6074bb461a92ff1872183c1c08a91018201a49868c2d0a924c0a986ca91018201a41c0926526054c2e24985b4a61317dc3028192a60f189c0c65305833217bc28d45858f321612486c92912f624342b085750eea1f4a981c3a3172b303c5c5c121160b17143158145248a0e5a2c0c6290aca1e4458285810fa62e2c08b86850fce2e54242530189ba143a91bc11f246d4bfe314879323ad4bf636c87d2a5e718a43c98b8b101620443f352eda5da30d2469c43111a54bb661b92f325d94bee09083628c971ed432547898f361e244b152f98fc64b02979d2f313ae4bde3f1862925eb2044975880ca5e7275c978c7e310321f8c314881110164bbe3c58962a5db208c61c527d8c46159408c927ca5d71c4493552e98d461b82408c71b0f3a2042973c7e3115d4b962a08c30a5c7390c79d82251ef11e162e889d70f561f5c3ed878523694b86463887491cb048460748358e1220d447252df8eea1f523c7c48d09ea12bc3c788faa5bb1eac1dd92db8fae1f6c3c391b4a5b3049c8c552d7904630d296ac62f023e066a969c86b02891f9e3f387e50cd14b464b788f2917b1c6c968487b90f622f422552d18e2219a2967c8d908954b3630d9276a59714dc62548b192ce22c2964c7af0f260e8c3eb52c78f5e0ebc3ed52b980da4ae2962c7b708654b0e359806d08da) (q (ReplayFast.packedGroup 6 0x27e548846f185a172403580770a6a027c61a85590aaa06ec6178c31163a11b424680af023e12bc96886f8813f027c61b87830c522a442378c2d0b9201ac03b85350c62182c319879b0396249c4958c2f02ea4a44968886b0e42466a04fc78308de275c04f8c33241224142c0409f8f062a442378c2d00d601dc29a8b95013e30d23c1c7831871239609987b708620dea3c1ca9108de30b42e4806b00ee14d43c18c330c46239461a86370aaa06ec6188b1d091a02bc08f86f925a221ac257813f08d603e42c148e58f0630cc41dc585263d1e0e309883b186e1de496b8a9108de30b42e480770a6a15642aa81bb185e30c458e846d091a02bc08f85750f061be241dc613152211bc61685c900ee14d41cb86db013e30d4319932d11ca24a43ea86270d7e1dd45c38c2e813f0e5c36d8561152211bc61685c900ee14d431b85550376027c6188b1d0f4a18b424680af023e20ea472c3970db6184c548846f185a172403b85350c6218cc0e5892b02ea4d3c472535f8c021442237d35f08de01dc2ad935f0c5230d454885c50a6a155c617860d0c6624a435f93670af21dd48eb536984061ee4357536780ee156c0e5935f0c5205d49a753658fc620329afcc3900ee156c99fcc35263e176c1cb86dd26bd466e734854f181e30c48cd848d014a12bc28d846b09ae1442462d33f11894d8e3db843110414b7e31b927c91cb2a442df886b0f06239496f8578a6bf1eac04f535d8f261f529aac04d00f94c0608f92b9815e25ba94ec42f1f071fbc40d49d38f56274a5fec81b10321014396819f0a3a2756936887893a70ee43ed48398eea4a72408c6bf0c524d5204fd32d0fb501de03b8bfd264230cc9ae8c2f0c224b34616846d26022a44035861b26a230dc2e581bb163a047c95c8c2d186630bc2368a9100d61fd41cb821113aa274c07d80fd1022120476d916108063e0c466809f23ce20e40eb80432156079c03e535d80ee2ff430d89518e42254445753018c364b3461685450a7e30bc618872126014c0e3be813ca55f137c33447b38f660cac3b9459f8b3e46dc25852a7814a02bc9534bfd987201dc548861d26a230dc2e5935d185a01ac5fe8c2f0a8a185431c85cd18661de4236917d0aea1f24489865126052ff6548935d185a01ac03b861d26a230dc2e581bb163a047c3178c390c72168c2e68bfd186615843098779255e303c0858c1f0fc205cc0cc88750d7e245c2ba84d708d6142a957c5cb023e18bc3d38e6910ce245492192aea6bb01dc9a6c61d24ed21062b084d3099e122c23588410d7e15d2979c65f0f452ff60568bfca2fb12cc419c8330ae920ee42d86f990ee240c4b740a98c3a4d4203bca91186a072c2e28175015218a403b8c2d00d6152437c8c2f0c1a254c49592d110d61e6c619883b22fa30dc7348c0f2336013494cc07d006e064a3cdc60d12a624ac43592d112521afc2a48a9100d617142368b95096612bc2ba8c370b361f1c0a246f9986a01dc61680a90c52072c0ba89d70e421be461985650fc6181c40384df0f361e2492dd26b103148263c886488df31c842a48a9100d605d42e2860b12a624ac968886b172a30dc7348c0f233602949a686b10df212ca5cac60b13ae2e5492d517d8ba24aac3c880f923d604fc235859b095d252600a807c80ef02a403b846f9866173c93e4077986a11bc617860d152217142a3863312622164495886b12521afc4939291072e1b7494c8c370152072c0ba89d726ba133c030807700e639a460781331292132c2d2919b014a069c06d92f30af215dc09e920907021f1c1bd837f22fa0cac10188bca33704cc21881b4929312449ac8c3101622ff2237c3970dba4a6461b80a9039605d461a821113ae1c842378c3326be02948cd8c31016225243b0535f8c162a442e292650c6624a435f83970dba4d34030935f099d4d363058a910b8a18cc498885901be0c049a646f988d61432294c6f90a52139a9aecc2f0c1a18a454885c526b94d86248852ca6bf18a49aec46b26ab4d3c2bb52f38c52275c07c894ea53302a44eb87858bb64bca054cc3518724c7c61a8c390c1e2a440548c2f0a8e4d5461985d10f0a0e5c36d860f152217142a38633125223ec493929125322e549875299872e018494c84d308d6122c2488c3109b213d4062851aa6ab0e5c36d860f1522171461785470c6624a435f932d26aa30b423692df0ae94d566178547265a0e5c36d935515214d66245849126b14d562ed860f0b8a18cc49486bf0faa1dd42ba846b25ba132a054cc3501524d4e2a4926518594b0e3ba9354815330d461c80a9263d11be31386dd08ee173c23784cea36313842854e6982420e340a2483b98660e5c1088ebf1d1620ec08c88851cd221840728031020102a60e580a9186630d461c860f15220e5c4eb91b10f0b30b40358785172b0e5c5488381075a2e528d8c5d10c4e11dc961846f85be01dc03991b0815330d461c931f0c1e2a442e286331262216449392910c4e05d41cb86db265a02a4052846f185a01ac06f830126a6013403e803b0a16135c26e8c3126b7123428d5353800609ba237d32d072e1b6c3078a910b8a18cc49486bf0c4e4d4a054d32d072e1b6c3078a910b8a18cc498885912521afc27489d726b630b403587d50eea15d423780a90f0e1e5c3d5896325b61d7c40c85a30492) (ReplayFast.packedGroup 6 0x4df620c80ad033d4dee9198818a6f30e041de932901814dde20a8173124e473c986537582e64dce20b819ca6e34cb460d8c2902e6105496a536fa35a27a460d92bb080a108c986817318514aee9b687e30c5220343449269257620729b6c7e323c94dae34493678dde19a29b0c8df18094d66034839516094d4e61588df18151b5e36b847909954d260079348a68f1fbc1f65341815a301a8eec0af23ba147299fc6df0fb54cc60b98198a65b06e4594532980d22c144c1811f263f06e458d531b815e036a975c0af03314b963138606a5b7109c919881aa57b4af454c85c518b14af62df85b915351d06034898280ef01a430789828097012c03b85d9106e01dc0e2804a8e7f1d0439f8668986f206440d872d080a30dc28f52b9815e4d6a27cc575268e13e246bc7e111ad30de484887d03392e665cc8198986b473c0ce41138d1e1202025c0770096044c61b4c338fde2082618c5af09a51246248852a985f1cf440c4c2d8e364baa4ebc4d911ad1ea63d487728097012c61a8c37185a30cc30585b913ae4b9c617854308da1f8c95c857512164a4461892f710314ae63149330a55b120c34a52a78c06143a8e3c68f090d30e63908648986f30d403b89d71872208c4b68c3698631cb439e8c310a33123428c50278bbe1b6c1e087daa02f121c345850e981f123495c4b1d8f564b6a4bec90f0c6511ee3f1818d8f56206204fc6931b2d01d629a84d2809730d403b804b00ea01c404f818d021a11ea289c5470c6511ee4eb897c831b275c03b807500e2468c0a886290325027e03b8c35009630e40c68157013d063661c8c35263e11ec03b804b18660634617854700ea01c403c85dd0db2405c2a98c3109b201dc2898c0f238e2c740939026a38f16e43058633124e4a448e787ab024602bc0cf851d080a417e396881ea02f01dc2898c2f0a8e03042ee905f099647b46cb8655041a405a82fc0770bba16c4813c3bb02cd405e82f90270432405a23dc077009611ec61c4811868e471c1a7418d9872275c03b807500e2468c313818d00ee11ee0ad809fa6224c7a025cc3300ee012c36e809f021a01dc2ee847b02ca16c409384d3163a155c4088c2e88f718a403b85dd0c1616e44eb81b7163a20446178557254e134c2678491092611e461887e70a8218cc23d926fa4da24b2025c077021a012a746ce8d0af149962bb8e8d8d7e24a43194b998b36146a025c09f009646424bed1a324dd012e04f8077186606dc58e804b185e0434408c5470b72182c31989272522473c31488110aa630c426c80af0a36166c486c19902de064a408c5470b72182c319892725224ab48e7892900ee1774266846b10222e6430180a5015e25f2025c09f1866155c4868077036e2c7495392650aae1c8431480770bba182c2dc89d70c66249c49492910d7e012c26684d308d611e436185750fce1dd4407404b8c5201dc2ee89d70b6216bc24585a90922124c618851b09ae142423c804b0fce11ea486c0770bba182c2dc86d9121a134c319849125c9027e6198c390c1616e495e8c2f0a8e18cc746809f263d4ab624892ad26b1027e49486bf00ee1b641dd809ea57b01dc2ee8557257a1504618849109a61b6498f52bd8aae182c2dc8633263e243603b85dd0db2134c26785af08d6243293ec41502e64c325ccc077102205bc0cc811d024646941d08c0e88f7133c269847b091616a424a91a31732146a8eec5ef0331027e04f91a49d1b043403b4c1f8b9a3a325c6c05104cd2a463f4880c91e316bc2994707886206ba1cbc6db0fa901de03b8a91072e18a43838b8d259a30b431e863f00d6173429a85590aaa30cc6178c310c2211b424684d9265a12bc3ba88f111f64ca25c6c3970c522a444eb8c35267e49f42d285cf185a15245c6860502ea05ec58e8c1f10324c6c3c4860d257a201a5c6cc35267e49f42e78c2d0a922a4403585a5072e01dc4eb85650c521f8c40c87890e7a47745c68745002a003c03e8e7aa4fb4cfc93e8396a67f30d4619860b15224cfc0ba817b163a307c9a9931aa67f0e5c314807703211c1e03b8a910b8a172c61a8707186d21c608f80af10e20502998c775101520ee3148190872f0e5c29a807726a64cec61a439780ee2a441cb85b70b7e17146198e8d18690e5e61c8077072e30cc311883b186a173431e52df823e02bc09f92d790d61be2961c61d03210e5e61c92d70c2601dc96f92c3185a0e5c30e863f265b15642aa8c2f186211b424693310ae90e5e61c92c3185a0e5c58e817525be184c03b8c350c6624a435f85750af211b407c9307185d4b0e03b92c2a64716cc0d74397a5ae184c2b08077152218bc08f92df072e30d430e9209236630b461b863f0ab215546178c3108da1234057917d0df21ef442d43979522184c96b811f25be466c07c863312521afc2ba8397263d24162a99360872f0e5c616846d185e189c4824397872e1b6c548811f0c262c141c085db261d4b7e1cb87750ef230dc92cc6db24b14b5e03b8a9100d630b4961d209267d49661dc87d4a413156c9a044b1891a02bc25886f8a3374c8c2bc44b1a5a212c25cac4b3096215cc92c490580ee06523c1c5d50c7916061a1818e813f176c2d885b309a24b0c3ec40778f0601dc04f8c330b024b7c61a479ba5a61be22c0c7830c62072c0ba809f186618a4237c1190325))) (q (ReplayFast.packedGroup 6 0x16d29d3c5b90b7e16ec57253a595f617146bd53a3824205022bbc46d0aed4e8630986151ad14e7e08f8b44a73b155431f539b862a0b3a9cbc2850cd14e462ac863ea7133bbc72580d11f2911f60bd9346822f11f408b82e0a70f14e446f49518c3615644a853718d821f529b7c90f105d4d8631287210a114d4e1c68b1aa6830c7c47f532d8bb61b6426553138f564c4a994c4790e3a142297bc6a7041d4bbe1f5927ca57b003c03e529f876a4aa293dc09300414656214921e808f012c0e380469f571d4c31c484193aa147a023c04b1082011a4b9c9730c9121068d688409b331b743b04c25872a4a7a4f2c8b510cd278e2a7852e92e71d443ea495f8c5249ea420c1b9257a1f8c34d884115322a6c52d8a8d151e22bc93e8a95239e151c493882e90834db431487e3101a1a2442089e7185a4bbc40c48418d361f8c0dc8841164a30944578c49180a1834434c54711bd210697f92bd0d364db431487e3101a1a240dc878b1082101443489a5185a3662434c7e3115e21a440c895f239e249c417854713ba4bda4afc11f271d21a639e8869239e249c41785470a82311a434c11f25aa067c0b980af1845210631487e3101a2074420874708ad21063f1881d0e7a22bc30581b907020ec4060884116422c8c29d932890831f8c40e8629101a1d0c3a288af24d21e942d785a50c1618ac9b686890eea06e408f8869105e4e2426588410076365a434c69b26da1dd449389291256473c35f891926de15d43e6846b0d66132c9c3469ba6da18a43f1880d0d1205ec211919724d21bbc2d5926b093f11a4303408d8d221e8a03ac3b104d9011e046804b008e0ea43db804b084e0d440dc807513ce31646308b2718be1de4085881b103e309c3f5873d12c6314c60380bf015e105c7fb86910d060e747d58ff312be3f6a03ac7b7084e06e403a8c5d164a183c085881f184a1cf48ca936080eb06e403a860b0f6e109c24f810b103e1cf462b854126a5127e30587b7084e042c40f873d1046127a1d2c3a509b70c6c22b449f98aa30a4604854111bd011e02383a995362a7c4118a9c808f06e40238b2700eb2cac411932c808f4af4317811f008e01d462c8c611832310462f85610c260e343d3806b0ef205144338869010e245435f89730aea03f624f87cc80eb011c08f92bd00ea317462d8c3f182e183c1d44075823e182c03a80fd188a307463183a98a9201ac1c68b0481fb0ea42a48823188501d608f817b08461fbc8cb881b07de0fb439a873d0b560c7c1468015001e026403e86070c4e15749c4882f1d7e249c03591cf18224df45ff4047823e18bc0dc92bd093a01d44f189e518b2318460c8c5f0ac2184c1c687a70ef21dfc07e80fb2682309c0b987e124fa21d443b86bf122e2464435885b0aea135c3e68145008e255c338869b00d2314c35c84db123a002a9a0c17b08461fbc8cb83ed0e7a02fc603934108323f6c19b8ff680eb01d462e882318b501d6305807526e230ac60e927d239e249c41785470a82313c62b938189ba255a9b8c11f075214d42a0937101820c6c9c0537180d24dc41ca838918354e362028456a7031b743af873d104631529b8c1451046219c8e79370875320bc49391cf10464dc203ac17b08461fbc8cb881b07de1cd42d285af0f620a3400a800f003a258c367807508ae0c6c3a6807b09a501d61c083b1018201ec03a9328811b012c0dc92bd011a2a6454d8a9f0752296a610c06d01bd0ea630587ab0ee22a3c0b987e107524e449c08a8d0bb6109c549881f0a92254c396873d124e2a5c948848d015e147a1d4c60b0c56158443a91cf122e249c26b882f12a615045498957152d023602581b9257a1eac04683a9084e207c396884b18422c9c5928b1f0c1615244a9873d124e2c8c58c9291271712349bcc0b10a3d30863b88c2118ba316461f8c250c1e15249b04c218f56206c3f5881f0ee24de461093898a92150498f4c21984220ba9bcc9e712c646d43cb87d49843047c40f89271256473c4358c2102e60664057931f00d604fc07c938ca63f1cf461e4c21a522473c6108c0f0e7a308a425c7ab075222da046c04b0f5606e495e9393011a2c9c59289a5263e2c7c30581210a9201ac4c1895326f2030449586db10d61f5409f87870f2e03e44b19309103102360258771011a317462c8c3f182e3094307939924f902360258771011a30646088c0d0c1615249c5482f8c1618ca046c04b0ee20ed42b0862f011a14d4417817324fa21d442589e718c2310458e86130fc214fc2d1891718a6135c920484b8a6a15242a3854113b230ec61e8b1d09ba4e5a417cc210a92309a046c04b0ee20ed49c4927d239e249c0468c4518c2182c4a9408da4fa473c493887910ae21dc43588750d7e05cc2b0811f0c5e1eec30987e10c66245c4178c4112fe01ac4258145027e0e2407e80c10db61f546038775015a15d406d846d011a028a9c4cc211856309c3098953124e473c9c45399a39e249c4a953978e7a168c29553958e7a207a9c9c7ab076a22da36ac6d50fa94e4693e8771151d4e3e96a819f02e602b45fd538da612206a9c4c11f271230349c5c8df17f14e269be927d17f54e1e58f8c1124fa30829c2d1cf24f94e0e2d981b4a70326243d58771151e49f454684270752206c40f92a90fb61fb43f586a10d0619a29bfc60b11bd) (q (ReplayFast.packedGroup 6 0x2c12a67c3b1299b0c6c22f54cb815a3bd2a64c1231405531e0ea9403056e4502a62c3e10c0d530e3e4907ea983500416345e38bba119423386dd0bc552fe2b38467295f1edca5754a58c5211a42b394a4a97b14d49969361297a14e42a18a28a97b28dc29e8a26a6c3119423493609e4b174c79254bb8fc611a42b3862902ea181a7c4c46508d2189439085109f0b3e243e18f84a97311a42339240a96f004c00c807aa96b3a1475b908b042e42fa996c46508ce4cb294dc257253552ce0b9936ea963177c2b384670f5e52be09585b4a95b0efc2ef92a8a6df4dbc0cd54ab82ea26b2a54c6292949529e099837ea94b1fa40bd8606a947105c4fb54a183c20c54137549f8f26177c1dd92a8a93b286c2368a1ea35f154c8d7549b8c2e160aa4cc57f090d525e30e89bca92b02bc0568c02921f243c0ce54939a5a15146914bcd97a22f343bc8bd2a92327ec334548f8d4e08fc34381ef001a082aa46c33907d9522e0588b76a9131dcc33454878e0219a2a42c05100f5520e9ea86b6a9030a3c3328020a8ff195c0f7547d86d251ee3538208a8f305cc96a54778d0e0974a3ac03903dd51ce46688b1064551c619c837c841b1a9c106485f8cee217aa37d2d1256d51b63548208a8d70ccc1f6546980ae081aa33c0af19051c263728708a8b31a9ca2c546580a2081aa31c051079f1a9c10543cd879a0f3aa30c5c11a41517e46487fb0801517619f8192a8b70ce40c95459841600643345449808a5122a2bc05110c5515602281fca8a71ba413e54518a8e14ec2a28d4ea89f1a6435c544d80920bd4a24544b80a20082a24c69f03f5511e5ed8bd70a722f52a22c3450325510e493882f8b7220baa20c10d031550fe35492348b3b00b40eb435f8bbe1f6a1aec35f0b3a0d72a1ec5db0bbe0202a1dc6f5057e23a2a1cc6990ce64f5ca1bc02d230150d625e920ca867070c0c547918ba218843c891ea8e771cec24b852aa863187c26e854f0e3a11fc28444c389861a1401d8486a85f0714904531b8a764c6a27cc5bb09f150b634086890fa503be077809100414fbe02b93eea857189c0c9541d8f4e1acc3e654079eae421c15c9130a8030b3c14552bb80761a1426184849d271f8c7498ecaa4930ecc22c4f25821e160a749d2bb24d2007c3d891ad0d360cc492492bb0fc6004c332801d0cb6501c40e87470e465044146941d03de3c92743c29105893a16743822b043e08dc7424e879d0e08c410c8e929d0f50047435429a11e0ad47b25091a12242847bc82ab225d42468488f5f05523cba848c2b5055e422a839c73d0aba1d8273ece7d2052085c80c4f259e4a41cc87c82b51e7d41ce14e829f1ecd3c96839909105463c92796cf2d213e0a7c7bb4f2d85460a74796507da2063d2415a907ca84f0d3c078c0f10661500ea1394031e860a847945403854e500aa13cf7b21460a7c8835141a2820a8c15a9080a2833d3414e8f30a27f08640ec4f69a27e3da415d9140a84b0a9c8b45407a8261f8c40e941f0dde501c34d828f003a4aeaa03c31f07d21f8c40e9269283e5044a0986ef27fa501c3f1881d2826507c07187472839508e3da8208a843086410f90868347068c04880b8a83f1f8c765541d886a116c22b83b3008d506ea0d941d221a0a8c7c0541d854a0aec7a2541ba2ba43fc1538f72a833054403d5417803249aaa0ad0ff053e3dca9fec68d27fa07baa09c7e30c524f0a746c5b91d19504618d83b108ad503e3e48f6aa81b2164498540b837a06ba9b7c5b926dd50260e48488a80f0a4c3a3877712255016785829d1e0d500e15c9076a803089483153ff882607cc81253fd802649aa9fdc1b927914fe628e93f78bce18ca9facf7f0f863de205bc81d103e1ed491940b5816e02d401053f38ec2149c3ac53f1807a01042c153ef841e1ed43548820a7db10143969196a7b7153c9ed53eb82f6064a2f5c87924da21dc31780af091a216c2f5851aa7d3172c0a053e782f606429f2c5f70bf20fba9f1c6dd09a54f86125820e85bf173c16f53df85b640aa9eec42908b54f260ba8190a3574f240d981b1026246aa0cad26b103d062e0c585f903294f6e39e84dd0ebe14ac36286d10b5e4dea250c54909414f662a9873d0ebd1d6e3f7875aa7af1ae49eac91d11114f4e0ba9306a7a31b743af53cf830206c29e6c5a70b62134299ac1b926694f2e45d84b503414f260969186a78f05d40c753c589b214729e1c72310194f060f2926aa77f180440e539f82424e7a9a1c13126854ef62de85c715c54eee991863d277316942d3923ea76f0b3c8e182c4a64717e42fb842926464ed6214881aa72318649c8459f8c5a12342cf53b38b9601ac73453b18b96018473453af80c21332986c4b51175210642081a089f3184423684f8a373048c8dc930ca75b12349d653a9a1ee1f0c879491392264ebc9d490ed056a3cf29d7c29505560aa47a153a9853a0a7c7ab49139226421c79182a320e1244e4898f21055e41da4bac295055a0aa4883496b853a0a84898491385320a5c794458ba26a3d9415190f68947170c9d440fd8ac203f448589130d7e2454328896b0286128c3e6457b823e46e496a44a180d62c1207ec5610b1615ec250814310ce194448a897501f9128625084a9122a25a43e653ad80d64b7a9d5c123024229ba9d4c5bd0b962be2351c6a50d46) (ReplayFast.packedGroup 6 0x565c28556239052567e3f18629115e203450d959ea1cb1b0c26750ad9dc242b410b90e491ff23fc4b15621a9e6206a640cc810a8631fab0fc68b1b2d5876150902eac370e1c1c98abcac331444a05c03f281557fe20795fe9123247c44856178246103c0cf5615843a5122ab8c6212ae1584e2468537095d21ce091841910e54a96345868923d546160918419230a07cc9525611921221f40cc560f8ef234ea976c6270c064bb48d1560d8c060642b05c11f231a0662b04c11f02462b02b03c02703b956c668295b11a19405e80b850aac0b02bc67151d1a3a2037ab01c0af194956bead7819caa07189ca8156018616037aaffc41118c957f630e9332abf7015c05c558d88da563428c55f9ab5a1cf42aa85f52bef17dc29585af103157d656485371589146629b8518a503184c94055f388ee3c92af8c5a90c0d57be1c9857aabdb05eca6e55eb8822103c63855e98e4a143a61acc3511b1579e8e795e5a5224772af1c0af18ed57860598f9aab6b11acada53398a724ce2ac6d58d2bb5577e23695daabbb1364ade55db8b7a18442ba55d98fc65682aebd59524d55756ae18606aba71cf465055d18c46043c0c9530b8f724c2aae2c0af09b257124bdc97b02d130ce3db842d1865573e3458480ab9b18a49f543ab82560eac0b455cb8fc65726219881aab8f07cc657479d815a571a3c5c79d0f1619a2ae3c0af155157160cf89d52b79570e3f7932b07de139e37f84e689eb14ec27a55c186160372418c7f30c0d02ae05588308b2f02bc26c86150c5e05cc20587e1033a569c43a8597122d56fe8b084f11eed56f629d851aa573151426c92b8ab7716ac40c55b983c20f0a49cc467127156de42980deab6b03e4a4d55b38d161a0426555b188da3452ad7d1d101b956b639e8555273a46fc31c55ab8e7e2062ad3c62f2b4d56a63db8818ab4f1364057853b2a4606642c995a5922e21d2ad1c48d0f3547268e4816caa131364a8455a18c522034acfcc2d25e1567608c9594ab370d3c34494f0ab331ed441055978c06064aacac7a123ed564e3f193c2ab23464cab9958f82f2181aac6d26d1221562e20b8c86aaa34cf4aa88582ab13083c24b86a90a65561e268874f099956162ee807eab07013405c558180da2a0aabfc3b1062a117a438c0f910e1473625e84bb2399027e020809eaafb071c22f557ba52e037aa13d427069155e65c6807304dd55de0858d1880b7081c104805b049536562e68d95267a526aabac4bd12f61212ab9c099052155c63cf920eaadf16942d3837caa6b108ca9a863caadb0f6c16343d982e61f841ec539b83c24e6a940c5bd250155ae0bd87ef07dd55a618c845eaaa3169c2d2955106f9559e24a807309a15596026807aaac7195c33187a2aac3113440d45878c460d042c3555f8f6e207aaaec7ed051d556e1fb8acc91af18bc46b555985060fba5c7c6230b0f2e3c2c355578d121e8aaa6c73d2a994bbe5fa92ef184955563118606aaa7109c22d555184020082aa7c42308b555364ab93d90c02138c92dc6cf24b5552e2119196a9671054a595549984a2f125c6cb8d04dd551e20b9478aa8b01ac6ab554380d6334aaa0c4930d5d54fe213845697370c6c5cd553da83207845c6cb8d00f941ce8398758aa2f108c22c5113aa2e444aa9dc0ad060a0372a9cc73d0fc64bd440c44f78e0a028427b55378846115aa9ac5a51f0554ce028807e91c324c42a388e0a48f158c20c9246a6571fbc8e483eea41f4cac9075531871a4a82995c5cf265554be39f8c32aa5b0434a194587a41a161aa80c5d32a0154ae056819c921b047c07c890caa5309cc1eb5527aa3a120aa92c00d001e02e2a91c4d9015e06644ea851a85b3102c08f947907d60b62a75c61d0b9a53aaa90c6c50da248caa8fd08d12d643d2a8ec1150315546e0bc8190aa3307841325517a1fa1f1c88a551588ce159c2da51cda39a09baa89cf250ba64cf4a804f659eca15cc78055118cae1974370550fa25644d4a86c5732015542e0bb83310cce468aa84c5610c22245aa83c5c70c2a11b43bc8833906612b246bc17311ad54161a783470ed60cc24d4c9a90041540e0bd8898aa03043c8fb54ef8c4605eca69c119031d528630e85cd0232483a2bbc6110aed03b609880ed004150761c5941c984b172c61254998b9653baa11c3bd29a550661d894a0a74b1edca11537d806e5062746c60b1d1944fe339913e92d70a544b54e6989464e922b1c12326f9123e2e58e6881d7158c075446388c6123aa05c68f29314ef6093940aa363172c9de47078c4e46c20edc1330e0d07360e681daa9ff0afc44152658b72182c93254f5824e53d2a4dc5cd293550260e29496a7771764a0441c183824eeaa7ec61b26a153ee19788fea9f305d40db818ea9ef072460f54f5837a4932a79c7b50f6248cc4b1881c8a53181c04a8528a9e30d3c1a3876b0f4553be3d3838d0f9953b6232862329d704642c154e7a9ce209ca74c8231445539e512882914ad53962b384670bbe1eac2da54e3943e209c52654e1a2923dac2789142a9bf1e4c32454dd8c4e0642a6dc1c3292d53660bd8423268d3c963118f249f0f11b43828f86a9af16ec2e38a4aa9ab11942348510a96b09540f7507d817214ca742c605101924d674294b5126a41ac1148e9c9e5b3cb483e54d386361b6c13654d180d2))))) (q (q (q (ReplayFast.packedGroup 6 0xeac6718af7194a0e3492343ab8a8202bc1d58b9b124e06648e6c5e90c6546e61b0930d033d11fe03a810b1052208c2e187bb0c62065c0e594e7199211fc698860d0a8e18cc49391cf0ac6322a23fc7ef02f6189c23f8d39172b1374af8924088ff189c0858cc902461fbc0bd8541015e0eac49395010c6634fc2f385651e4a2ff4303847f2c490eae05791cf2522067c9f691dc80eb208c1d581c300ea2e54311860d0b8646e45688a170a8e047c9ac8633178a249c495831b239e4a4443591cd1a221cf49948d0500d6123c65f92a58f6e109c40f51cd942e4ae405791dd1a0a067c39685cf0dba101440f8759254a53ca5ccc0af17312e5603a83ab0386183427488230b8646e45688a171a2a151c08f93590c662f14493892912560c6c1d891cf25221afc968886b239a344499495b11a0a15d403587c31729473608f84e9257202bc98091dd1a0a067c245872d0dba101440f875f0b4a1edc8e684d1276232fa8dcc60d02e646e42a38633124e473c93e9331023e582457b87b7084e4e52998c199033602b42028c710f6e4e5465253298e7a55344ab8451277d46e60b988718c1a136429c8633124e473c94880af2b7a166c0cc45e5860a09cc17d40758756070c41185c30bca01d43db8427103e1cb439e88711a1a35940578541173646e2438c7b70756109c40f873d0e721cb440d86010c46208c4389329148e4b6c38e847f0a214ca61d581c31046170c0578b9b23722b4408f819923ba17a4910d291124e4b1a8dcc173033a066420b811f156101d62f283ab0386208cb0491b91a1a2bcc66e927d082a0e343d3887710d622e42478c2506c601840358be503e201d46a651b98756070c41187bb15fa46e46718d1115ee49f408c887705be21ac9d98d52a373208c1d581c30f762bf48dc96090b8602bc99485a50f4a243c9108cd3197e17ac9985221815e48845688d0500d6123496b848ea443170c93e85eb268249f443b88b910d6246420a838d091e309491c836300c203e40f882df24422f7c3ba831b076209b49b9c6b129314ca641183ab038658243dd8afd237202bc2e1890f2652334c5608cbf00d605cc0cc960b0f7e17aa994c0af121e0eac0e188230b864ca4568838d1a0a01acad153298f4e02bc0cb87bb15fa070c41185c324fa105443b8879239e17ac45c926d124e4fe4396881f089e114405f9329071a4d064878ae8a6530d8c7e38fdd05ba155c64a51b98a8246e257ed2410b5e2bf28dcc5c31a222bdc2a481731aa60b7c6718415071a03e48dc4afda6e630ba487c11905bd17961d581c31046170c2f287b7084e207c396873d121e21c42a08d64921f243c6888d7315ee4dfc652490fa652047c5688afd156205cc057882f082e243a994cce71a2a20bcaf3892699cf05cc0578199173721e48e7926d124e4fe2438c4270f6e207c39e8739103618042fb85350a82291c2a492db2652354a2f2c3ab0386208cb0485e51a1a2bcc66e8a3f1ad605cc93e841510ee4dbc43585410a9230946b28d4d17ca0c6caa645e590460eac0e196090bca2b045038cbf19ce05cc3058871105e4d6446f8927176e2e6c8e793db2c0a0662438c5410a92338c9c08cd28bcb208c1d581c32c1217949c685af248221c4411854126822bda9c6c3ab0386208c3dd954526e621c643894b2a6e7153caa448718a2a21c41c693731a2a02bc305882f29a2249c5e291cf06360ec49c6819ea6e70e343d385c302e649f420a936f10ee21ac45c85eb091e30941b18d5700c24dcc5f8554590461eec29a85412a92551457b55498c021cf439d89572972207c228875d0ebe1c74a9086e0aa8b0e343d38d110a9249f420a8d5310ee21ac45c848f184a0d8c0308beb26e707c403ac6dd063601d22f2c8230756070cb0485e50b5e49049b9887195a2105443853738b5e490441193732a8a52ca920c4dd0a9e4902a59cd11296635caaa2c38d0b5e16942e195491a2a02bc0b9960b00c25514034855709a61b745f85549871a16bc2d287a70b8618bc2b0860b105e2c14493892b00c2473c48a886b24fa1234aa48d050dba4f8e2ab84d2a6e716bc41185350a82490c9a0c5350b5e1694688854924fa354c43b886b091e309403093e317d517961d586271046070cb0487bb185e206c202844f10e2179432d801f0ace199c23483310f46181c0c3834a90e32b4457e8af702e615049b745e5875630bc41181c32c12179468a8d731956150405788df0bce2ff22f2c3ab185e206440d84051046070cb04838d0e5a189c2e185e526de05bc2f78173032621c468845e58c160e343d385c30a6a179407c92370a8234422f2c627032605bc301819b0a1e142c43a88770e3a11ac35f88b912c615d41b0877526810eae41488230b8618c40cb81cb19f605cc1d58d310a8e18343198927239e322c256c0ad26e50eae0b988231052170c2f28cc902561edc64580ad082e067443b91cf25a2249ca808d3f0aca174c792810f05be16d42358d270916152425684af0d6601841d58bd2aa03182c41789530a82349c9c08d388bcb05cc41188290f76539c2e1862f02461e9c93e841510ee473c08689272c5634fc2e9950105be56543c68d2712c6254c2a485e50bd6216c69c848b0a9e498ab15c62f0ac24dbc42d85350a82122c9218d38ac53188cb13c11927d5589626f926aab2f) (q (ReplayFast.packedGroup 6 0x109c2278451199a568c5eb86db0faa3b643af46d7991e02b451487ab103e206c39687390c0203ec9198c3d06321ca208bc5c5032e18c40e58109272607d48e789270c66183c2c2811685f7473c49396390c66183c68882fb1a0907d60cb8631039604249c987ab023e11fc31381f502e612b493e8199015e491c63441f58b8a58e40fa8d1119fe31dc307806b12a602b43c441f5823e02bc0cc819f0bd21014963881f124e1cb4af24109832e18c40e58afd00161b5c3b691cf124e21e40ff887710d64c042e2811f032e18c40e58557021218cc2a0924719c2328cb1b95a317d207d418d86dd0e5a1d8407d872518a904262e281092bad1db608f876ca6031b5c0cb86310396002c57e811f0eda473c49393011aa235e4994c60f12a54c068e789270b8a150417d92c70c1e35723b6c1732c6e066236bc5c5032e18c40e5847f0016346c30793af0eda343c36b91dd8a8225f23b6ca1526511b5e50a85c5023e189c68780af0a8206640cf863302de1014493929126024774245872d103a207c2fe86010b4a16cc3db87b50eda32f43a08bc30aae1b5a9d7c11f032e18c40e5847f0016340c4b78afd1a1d23c6478881e822f473c49381170a920bec4178d72822f354c08b8d569273170417d41178a8220ba084c477022e0b7c2e7870701f2042449c93af027d0bee2a480af05f558fe98491e4ac7b137c38040ab8dbe1342053c0a701554b762d192dcac7717442ab86d908ee0b7c26784cb0b5e014c3ed83bd26f958e62a0854919fd11fe973847eac6f02bc0568ca2ac4f103c2088c6ea8871504b179442a557043c95556119a7a57cc69252b5815e584428e4ce38e5a58d25e5c7ef03192e56208830b015a0bf22a5c10d27d511fe3f7854b038605ec313800b172a11fcb1387ab031a409c085872d10361014b1a8bcb19c632945f5830b256a158ab13c62702f61fbc5ca8d791a8a1504b1b962f124e20bcb138d7eac6f1044658447f8c4e05ec3f78b95093e152c0e1800b0c1e209c085896d08fd2f2e40d84052c6a320c5e58cc30ac602b418481f31147228c43c563590361014057854104ea16442c68bfd0bde210223fcd37198e32242a081230832567c23f8927105e34f223fc17b0c4e15b4af9847f12de3492b19cd7f2be6357217dc48d05f558c63928510ac5f1504acf562d8e4a155c287562b82f650aab12c0b304e925be2a080af0b82254c246892705f64a444b756238db61f6ab0cc07d04d958161598f2897b301ac5ec55f18db609ba23fcd3d08fe34da77dcefb01a23f32af3c06b17b953ce05994f2a4df49bc28d454b8c62065c0e5817b0fde108c1f78627093e58843ad871d0b564cac0b683190a95575e307860b1afd568e03495a2ab831b64267498380de260aad1c38902891e2608f892b10d6249c8e787888a5b006400e8467017214b2acfd291239e02bc99bc19f033a166c99b5595823e067aaa4c3b508ad551608a8192a5db0edc976552b815a57029e6c3b700f21b749e655018bba52fa9d8c6cf27614f362ee93cd02d153ce208819ea9670e7c1375431a6122e429fbc41719654fb62d294ed2bad4f46208830b015a3f2a9d9c30901bd4ec63618668893f159c24f5395861e03729c6c15104d902360468346a6ff150468f53598e42155c284534189164902038c07123494cc63058574a61b13742a7850ea5eb0c3c18880c0a5db01e48d2528980c205a292fc6dd0995278e26e89e288ff159426e854f0e7611fa923c4270f6e207c40d839d2a7e1d1c3a68aeaa0fb0c641464d07863254da575c6010bee143a51ac627251128ce2d7805e921b238c49f4831815e1fce8ee859b0a3d1e26486813e8e53189c39482cf0d2614422f2d2ed032512b60b984ac8a9707b4167451389ba152c248446380d6037a17dc879239e49b449393f70a3507d618d93d081f7105c2f240758c02143c2ab86050c0258640c9400b80ea1f8c00594a52b41002e03a87e31052002c07d8a092b4103ee00580fb00ea1f8c41485c302e6567c30685470c66249c8e7927d03ea206440d873d080a54ac64141f58c521edc4ff95391985002e07d80750fc618a42e18197038646b49b68e93115e1014228800b03ea18342a38633124e473c17d80ad0ac6067c08f8ab285f731dc4f7953883eb3a4c3f1880d1a0e07d4617400b9d2610148d685c308c6473c49380631d261f8c457880d235a065c0fa82fb185e20645758c9719aa28cc51a8a370e5a1e24056800b1abd118e0b9927d28f206740568aa085f73a4cac987e3115e20340cb81f5185e206405f8c97188e1d1405683051f9907d6388871b0b5e205ca0b8c2d003a11a483e8a3681f701d43f186290b86150405782750b5603ec4068e93115e10140fa816f0c0e11a461641f58c5216ac2d280af0a821f8c438819d239e249c4178c2d08d2119451c8607030e160a07dc5c300ea1f8c2a080af04ea1edc41480fb03e909d640c881b0e5a10145cd819d0bd217bc319926f0a3907d650487e30c52065c97a95c881f7170c0b988712c4601d2031c60d0a25002e08f8173033221e40ff8877117221ac20b85610a92170c31787a7071a123c42d923906c6018c03380d701f607d417d846304ea002a23fd43110610eae33487f324bd01d603a88230b86042c23f81c30eb6108caa5960908fa1e94396873d063e) (ReplayFast.packedGroup 6 0x1664290463b8aaa4d421b8c1bf0bb204cc3db843103b6234c66683710bfe18ec2da8525252959ee30e967aacfb18742eb967b837618f2b3cd1a70fa510de206844b086e593ab3bd1b50fd60632a81c47f2a052506093810d077625029c1c121071a0502742c6291d0920869c18820aceb175c3d587d2ace71e5c34087d4ace31eac40f566f93d202dab36c829031a318ab35c6a72469521e2b385690bf617f4a435581ab022f660348bd8ab03560457156698d0a121ab33c4eb094e11c2b32c5d90c81017602e820a929b1d94072894cacc704ac2ee930aacc3539cb2fca2114a22094527565dacba597c6568825190d597e4138823191159766588caf1052322a9efcbab1752208c5d65045acba41149ef8fa2acbb597417182f5203d59767ca82dd1f21596e691853f1a69596600a800f00fd595e0ab9432a80703247865141802a003c03d44c9a806450415d82a51e4105860b084c9010505ae1aa816a83bb08540ee565583f6000413e5653826645f4b28c60503694e8e1c293a2ac9f02cc091819eac9b1cf4935937aa4cf1724933564b8c1a151c963564988523a4ab23c17503695916274856d08da549c73c5303a60615da07fc0e501fd590e2718532ac8305cc3f0961109b25692b1dc82313f558e6a0680dca55709bc1338051041d404e9559012ac6710bc0c08f83232e16cc8ed81b482d7486c4b294550c9a0c92077c16b02ce013401b80eeac2305cc09184150341581631384dd0a9e57a2af9c25f02b601eaaf2c0d11ce94b6e026807d001e02f2846d2db211957563f795d4aae714a49c154d3837205d431194d2aa17301c2f4c5e9181149c60e186290f26202c3029270a93f14d49b7541d82ea127aa03c39d08b14ebe0f982fca7271cf423d53318c3a18e224cc52b0a5e126405c53298bbe1f5a80cd085212e087c8325013a022404c11a9018a60305d40d852dba5b64c0415482ab1ef54c0696d8f61056a501a96dc2b705720ab47ab508da11a4b6c79182bb280d4b6e1589604a11b423479882af21454aae955822b044e4132955d041045e40da923c6fd0515474e984880c97334a448e78b9888c7152423151cd8a8e25f42b1519b8f4e0e2c439517d8f6e208282fc10b0f6e0a4437e8818a04f1504b1787f319c7249c5544ccd824e06fc0d94c8f8376461a63bc7ef103131a61df835e98431eac813486f8dfe0a322f4c9cd10461646aec8c0a811b02341a5437b826a0dea1d7c1730816067208bc47f032e045c2f481c30b2214d42a0854910de209ca4f87ab0bbe291c6a988b70db2056c1d784d3099e57242498c6890df070c50e896c8b2317a408b8591184221bc417882718ee4aac5208c3898ef291c4b6486f98ee30842c881170bd2249c8e784ad10de04744138ca529ca30e2610cc770b2217a40e18117191e249c4178c20991f473c2568c8298ef11fc2c88a0f022e31dc6888c39925e30e263bc47f0b2217a40e1882719e5164608b87ab0bd2070c057859118ee05cc205819d2b3e24e43f989270e5a20bc41388190fc6323caf994e312d9323e3d588190fc616146ab4c778b2202bc08b87ab0bd211fc647959f124e20bc554882712721fcc39688190fc631da647c591022e11fc2028411243e209c63e4c779a0a57cc68a4591815e045c3d585e90bbe070c64781730b22567c0ce892712721fcc417872d1032161450f8d210da60eec3ed4591991e05cc05781170f5617a40e18405243e31dc417881f0e5a1fcc0cc85910c66183c2c28d3e991f17a40e1811708fe31dc4178cf5255657cc67d932919dd31de08b87ab03ea249a369c6d30d8e48ca610cd33255657cc69c93291a3d2aa60cf819d0b224732418d291239e20c24bbc311184117a608b81090c62065c0e585e90a82152455445e9a5ce11fc08481170bd22b24318819703962bdc307897712a62aa69c98ae092ef249c8e784ad155117a63d585e90fc6338c0c645e98c62065c0e587ab03ea249c41780af021211fc31385e912ee05cc0ce89390b0a4e4c5714b9b802a0a424bbcad11596183c4a9963b158917a63d584051036207c3f5872d0bd205cc20b87f303321644319860f15611fce43c8b9b24da163428f45e9905e263c565897712c507d605791cf2522567c202881f0e5a1fca08bd2e7022e070c00581f50a8217a20fac1170386002c0fa85e99a6e209c6bc41f58bd205cc08b81c3001602bc0fa959f033a249c49c882f2c22209cb1941f58bd2045c0e1800b0816351430781f5105e254cb0841f58816105466387b7080a02bc49391cf252207d42cd905f0a3d17a608b81c308fe002c67c8d0f0a8202bc63b959f124e20bc68995f31a06254c49c85e9033931de2088c7a921f209c68d41f582e6066443791d2822f4b9c084800b15ea04240058b030c1e150423f8acf155e105cacf8927105e254c57d890f15cd042697381390c62065c0e5810903ea045a634c479246503ee05680fa92ef1e542e88976821304e49738108985f05eca854c0f8b8e50725f4c5b9266115de2dd857695fb1bfcab940fd8b9203f22f5c53f0bd51e3e29f8c0e8f1316ec8be476d8f6e4b6a36bc5bf23350bee29b878e83eb1eac920873d185e168c233881f0fd6113c8da87da822f065c31881cb0212171408f847f272607d443b887910d607fc17d81170a6a15042a48a290dae))) (q (ReplayFast.packedGroup 6 0x1e9440f872d26f22432a37c9e910aa17a42e691f72b3a1e344b1966ea4d3215430d85e924d21f8c2d2881d0c721d14406485590aa1f8ca3789e72b4151be2f48855243e0ec4b6e804a926714d43af4855877224cc62f8c61104a2152499c3b912665b5c42a4933904e21561d8804a8bd30ec41dc85e92dbe0edc1cf804b1266209442a84330fde18740bd849f0c3a49dcad695a12dc230745958c4518ae172c3d381210bd6158a978c62d0a7e01ac2944855870218740dd967b02ea16942d385b70b0206b418580a50c3a18fc29a8783104a4e7496d92f12dc201acabd80df1d06048442a87c328de3052b70c9892bb22a7a978c9d925e23112abdc06b2af6499a499c04b0702306c54e81210c3a0c2c93b8c4300d6499c433886d239e215c2b18b29037659ec0ba863f0b4e06b429a8932adbf0ee4b69c04b2db25b4cb6b56ddadb25b5cb6dc8292da15b66413882518bd5b5e630882918c55b560359267061602c4abd52cb8bee063261dcc3b0a7a4b2a61dcc410a7230ea922d2452745488630686328a33488428c45e9877217a42c856d3ad9e5b464f495d8ad9f20a4b66c9e72bb15b2e4d295d8ad9359ec595490d98161644413882300960ef460441a98ce21294238890d0d6902460d480912c3b126405f5225975a2e7c4138ba8a0c31a74111804905ce40020b5c22102d5248e49192288edf00cc3b7500f81ca05aa785c70317fd053e027814f00f52ffe8308f131e160a9478c467da01e406c15290148c9b19f4254823117fe22144449225123a1dec32686baa06340c415b961ca06340c414e9056ad8f1a7480054b5807252d2b62c5af0fa55b0eb61900f056a40bab61c2a3053e4052b60c33f03155afe08c8b8ea0c3418481882a320ad418615d82a7205d413e40d844d06394136826904f0f924182826c7c50f864132816d02d2d7e0abc14c902ead7f3c4c14b8f0aa05b40b478682a320715af6331872aad7724f448d8730ad7315cc019894ca66f01acb0051f9a3f2112a480c90110ea4cdab5bc5db0f5e0eb499f41db83b618149b156b580d614fc06d56b38d065ac632586e090f7102c1c3887b24f95abe246853f0a3d5ab62fe818c89ef136427b52558bbe4952925c7ab24955036a068976ad571eacb3b87d2847707cc11d4dd39bf637e41aa8dd2ad2337f44008e02a77f1eac7c1529f8ba21e6494f48f1a77e23c236fc6df2d215aa618880dead4f14fc9ad56a58f564a72b51c0b12c015a862ef83bb02d14a261c0928892fb12b42a3897cad3f0acc769569d80d6499c22480dea27311b489c4941836e2502b4dc629279147de08c91f6a31b047c1c7918cad334b8466655ab876a176c3d592a90fb61e5c3c386d32b555a5e0e3845aad2b071c60f56938b4e59eab48c5db09a55a3e313960d0a21474e31491d2864b06043f7842f07dd0006003800106aa0c9432681fcacab1a7c37482e92ca95a36b469069044a42b2b46c1d5046242b2903c1b7097d400690381fa9ccb14fc732874d1ff756647fe4e65a0023fec2548e64ab33397c2548ff88c3f0824a3695988a131c8c54844778c3e11dc2845679acee1d5ab03c543105d4ebe18493aea60b244c162804a82bf08d40af44558652107c98283e9069223d422a55ffa3c61bd417b828eab1b1e4c92c52c990463a4c59551f39e1a031473850718cc60cc2602c61509ed2cbe6028b2f167210245964b2f880e10345974c73a3e6028a633c175135a468a603c12912f1301620595fe98070a9c838449b896e014c24d4bff8cfa581a5fdc2e91f792a2e6398b31082a319a403c12b024e10ca2c8cc070b22201c5454b198e7a0632403c1c5100d16462c88c068faf05ec1f191c88b23201c2c88c090bae563405481bb16321f5c5fc804b081e0e142c28c0517fe2fec4e687ab18ee30063d5967f0e6a1ce4b3c4bff823e27348c680c107722c723ebc59118121ebc40381bb1632047c05485350c3a175c2c292c90746301460587d70fb616fc30987750d6249dc5ff806b09621e24600854d180556362c888b31811164640381c7139a012c4128590a92f01ac16c4807a7225a3460f8c05180248245ff846d292e2a2c2df880718161de4aef890b12224a448db968f0bee563432085a510321cb439e8519180556362aa958cad1f307c6028c0124122ffc2369497151616fc9ce958d980601acb094807a4122ffc60f8c051802186c244939d0fc618fc2d28c0310322e4439688070eea5632b46c88b181125d608592470eee20624b5d68d12ea25ac876568da10e428c14d9076ad171d2cb3b518d80d216fc8c69478ad13043c0c551738f9245cab43c22d0442419ab42c605032145ce3e29172aab33a24753829f1c85060e01081832ab15a0e2fe881a8f13151423687888e6f1cdc2484841891a14fc0578840ad0306fcb32567f8e9259da4a1c1a7017d057e22186b7073623044a1414d82be05342da552982ae00dc12f9564a56f19e415c943691db0b7439947c18b8e14fc968886b256e1f049334529891a172c2cf88ed0f92194493341af8fc618a40ba81bb091216842d285a7103214a425f40ed830206bc980811501da064404993e4a9bf10849a8c1b908b14c8e3d39184a47f06e499193fa81df10a40de8127277a06cc91f85a501dd4a566168747262d33363f083f72a51234e39194de8a43) (q (ReplayFast.packedGroup 6 0x168c1c088a1104e30646208c5900de08ea17dc46d05f508ee3098121081a07cc183814510ce21b443588b5112623741ae823b08960c7c0ea87fb069a03e436b48a198c230746228c5d0c16260c29a853d0a86315c9218c4e908b051c8128844896b40940a385290a4212d4422c5911816209c8144521a8da5ab402d44b5a04a051c3d5852901820e0482e840518021d6c63b842f00961cb4183873d096a209c60e8b2b18ae07cc05988a32c9d12d660c8b2718a607cc09180ad05fa229445084b5108a22e40d083630bde1482600c147076a40940a385290182012c183931f104e30740f9966d0e7a315c39c873513d61eac8d38c010fa61b643a58c450a7a42f2b36d0250096209c4f581472cde59b298fc0c100960c1c4f38c1903e64c7c0c6966fad5617dc302834303254c7e0258c61184e0fd44f387ab0e6a1ce48d387d30e9642e282ed025028e0ed4025905d104e4c7a82ec7ab10361facb3889eb20b94c7e3d5881b0fd659c44f3905da36a258c3cb87d2a0530ed402545198c1a1462623cc3b263e150c6235025a5fe051a6c3c36928d927a601f84828f7b482493b83718c2e011a17fc5c5038b0484ad141498372116a0a3c149028e14a40608c5f06e23064814859103e60bfc91f9028836741744394149a052051c1b8852901820e040a489cf0366592434d89e92a150526aec8529018259bc4119029028e07141b8946f204a30ac0a48b2b0852302c6c393fe829359bc411852906e20714814814728de4094615950b02e6052429480c106e2051ca3787bd07024612812c0c10fde493c211861f18162cac0f98419204959be8148147038a0dc429480c11836576491f950b165207cc20c966f0fde108c30f9024acdf0e0481483711836051c0e28c2907660ea48c19238ac170824a3686ab103d40a60a396d28293051cb69814906e240a4991c9cf2bb140a61b8814702925924a85852925921a6c0e280c1070240a44f4c9a513a227a40b99322a05303040f9862926ca30b498b8743205105260a383710a520304a37950b03e60524631923f16564fe68cd905d917612d42b14149828e0dc4a3785290182052462f8591247e0bfe5938419233622ec25a80ad2c22309c3f7954b0846187c39e80bf1f6d05261b885291046302491f8b2905fe113421193f928f6052217fc82318120dc40a3946f247e2ca420c81c520ba208c6048371028e51bc294923f165210640e2947b204905261b8814728de106441181c5070230a40a4872d0e7a3154059961110ee21e445c81ff06ba0bfc1e590228293208c61481490c1e051c0d9837128de14a41c0960b0d021d7429a88df07660ea2b05c0c124661b8440c954d0f4a315443980b32b4322ec25a96108293051c1b8946f038a0e0432a864b0e721ed4352966f0bee17f430287ef0852063c6148b2901f248e41d48159029216d29fcc8231812071429480c106124102964c20928da1ed498b51ab96524b2459341b393ce27ac41189e8836306cc0d885b30c0a4ed26c3c20928d2081c330800d235512462a9849097b32a340918a5a8b3f1a0c3d1865f0dc1051e1b88529028e10d4a0483c2828f07141b885290096187431f8535112e16dc2d287832812307c0609391273a020c9fd8147151a305c6088bd91825051e060859f18b630fc59287a7028d167e04180c10ac2361c3d3859f1526051c52d459f8f4e030409080690b3e4fe461e8c2503ea219a9fcc7a70182051e35981468b3f2c7c59186b30b3d361e54e8c43189a2f660379644828f020c0608123028e2a645ec8c511b0e167a0a3d3f9152e051c25853f98ac201bc2cf9645188d460e07c818a838b460c0e281c7009507168c183710a5210d40e283c2a307460cb0593f90fc65acc02596cf13d25682b59c44f1d25582eb6c804b03862a744118a9aa7f32a7cb6b93f8a8df306c60c882318394fe60e1804aa50f151c3a05183a30604e429483710786113c06083811d264a1c60d8c630c1e4e0609087410942151c2a09379988631349c08c54a50f460c294837102720f0c2278e931046002c0dc8b2aa30704e429483710786114c22780c107025a5c0dc8c5f18322c9c2e581210f4e568ca858867116a21ca3c4c6110f110dc61ce9379009620a41b8852907425b3406092cd01061f8c9439183063a0da41a096b3126930d661a844aa6f35b441b8c371073a012a3bec77d028549a62fb8b92a09f01a47d8c1732c152fee2e280690612150405880df10a6215c948892d27f10dc61b896d92dad0dc63db8975086a14a406086310b220c1c1b88369086217a4827831d2b5217dcad680bf292a3ec45fd8fd0a09f0dc421885e90a5203043188591060e1edc40a873d1d3202cc82780bf28122156060861d24ee020c0a38e5286e314a406086310b220c1c21a955f0e7a0dc42f4841110a93a6662b882518a9215605f831d292a3f2a1b8c7b7103617dc93b86052abe1cf406086310b2225d421a8133036a0c741b892db287e051c74c4529873e2154a0485288bd32ca44128b2a8a530ee442a838124d217a430e83b10096209460e8a9f0f4e04842e592772b5a311462b806b24ce18b4246853f0a5221b42b091b718ba2436257846b29d517a69348c1b153a0484a378c5b0ac216fc42a85e90702187493b95ad18863154933862d091a14fc43389152522) (ReplayFast.packedGroup 6 0x318c61588b7082a05cc62284db8a924dba077c56d0c1610941fe8c1d13d6051c07794ad1656318c3d3845d88ba30acaa5872d0e7a302ca4a8c570832409a22ec1230b721584315841502e649f49b788770a82151c42d8c572682313a212c9eb028e042c3db84271856207c40d8c0b0e5a1cf43028c570a8202c421280ef1656105c8134425886a2a7c02388df084a2caa1fec56d086a051c60e83fd0eb61dc4211951709b6302c3d28c63008e0304a7a838b03662caa1fecc1d18560ff4344868308ba48fc595445d824610540b9879f08ba302a3cfd49f0ead117620a872d0e7a117462b43fd8ada182c4f583fd0f46558c32f87690f6259349da881b1032315c595840518161cb422ec0b3204d0ff661589eb028e1eac989896d163a1e1c45b840508522a7c3e78c0b12c62cac46f8c41126506c61d483fd18ba06c42c28c6283630ea41fe8c5d0da61eec414804b03621174a37879f29a62caa3cfc79f18151176369882900961eec0a387b72462109c40f91ab001611743a5904c83630ea41fe86d31052012c62e89eb03621e843b641b187520ff4369882900961eec0a3946f10aa2cac214923b037211740d887ef18160c6ca348c2b27fe030242ac3fd0f7651bc1d486d318ba542c3cfc00b0f4e20a4025814708be0c6cb4480c1153e0e540d943fd8da6051c3f183fd26da1e7c62d89e11052012cb248b250f3318a4005880d252a117a28cc60d23990ff636981470f5611ec396879307fa4ca495489e11532176c61f8c3926323124623851918a11b4e1d496cd18c114a639a87008753051c3fa85290da65b641d4804b0f32164462f8855063603041ca88a1184e042c3f78423232e306430f874703e643343fe90c491431fd429486d307521e6462f96d90096215418d80c1072a01a42e58591028e228459388dd88524d42450c0ad1f6121563698799028e215459396d9009610a446e48558f32164436987f52db2012c29483a9028e02b408f8855184e105c0b981a110ee246443588b92a7e309c20b83a9023e317c0a38c190f4e0e348cd836306c203040f8831f091e4fa403080f904da0d2c35887752931215636996d90096051ca9b476d884e557c39c876c8f331fd429486d30752208cb6c860f0f322ca460485c5009622840568c2926ea237c8e7892710a91e66025814708521e6446ec1b908b91e662148147063603043cc8c1b0f6e4b04099837f2abe1814a1f81b48f330e249c046d38a522374307882700961e643698983131210a43a5967093132694b4549839312012c3d581470fb6176c2e880472772269458f831b018215244c18b1b084e4c4a4c4c04b0f56051c52d8c4b0fb6174402393b88da71e6446e882700961eac2948147032e2a6c213967110361cb43f58bd91312312c369896306361cf43ea8a930d1e020c54b9495017e39925ecc8270096109cb3881970f56051c45b831b0e961cf4060808300d21f6ca4a80bf0ba2011c7254a9b8f322374413804b0ee2183c294814717b22a6c3ea92a90bb6312c620c11f18824e3a625c9892d152f660cb87ab028e1014b3888b70e7a312c5498a9717b225ba625c1970f56051c45b831b0e7a1d2c060946d010601a405f94951cc2395c1118e4e95372374413804b0ee214a454d811f271e14a446e87991536047c413804b0c1e31043d58147116d31068e7892710ee21ac2e2831b018201a40a2838912a6304254dc197104e012c3b887ab028e2a3c6258bd902e622dc3ed8a930ba215249b78a988f3331043cc8a9a98a7006400f81372a292a6e29488dd104e012c0a38a9a98971f3c0a389891639310646e88270096051c29487ab07fa2a6e023845e91bb051c46e87d50db62a6a61dc42706fd2a6e060814711ba4aa42ed87d50f560ff42948a9b0b22279cb3b873d0d9a59fc3a586c10e86314c61d830700961db460c946d071207cc86687f9219d30ee54d8c41018201bc62c8ebb098614346258c3b22713aee75d87f91d71237646e89e71db13b26035848d016214fc06f92b30a3d23764f388dd0b2214a454d96710f5631dc613814713ce06343698c4100d618142fb84050eea1b043ed85a30ba231643098ec906160fd47f98b27086230640909025870a47e49334ff3886a10140cb918d08664da40604ec998b22a6c025804708522c9c08f92730dad1b4e3d585db0da61f6a752cec91d4a0bbc72b4c01a19608ac85b48dd8f2e48cc8d4818c914b16ec2bc48a3ad0e3a5a294c8a30a52279c4b648a38a5216444f3814718be5b6402580ef164e02b44518c270216108c8cb8c190e7a106405f8fdb0716504406048a38a5216440a389e72db2012c0778b27015a317c20b88a51146306409587b706fe557c40d86a90e7a48cc05f8fdb0f921f147f986831fed228eb6c88a30095229629496d90096109c60c88a383865b640258529028e279c0778b2718be1644056961110ee22e48cd94cd01812286056810b0846465ca37872d0e7a10648138c5490ab25f42a0895326f1211620c964e8a53209ca96804a84771eacb3b835e828f051c1da804b077608ec2eb8529015259ec18e87d1818218c42c883070aaa02fc42a949501622c8a25ad0b91f920b9c876423b828e0e8c8128147096a177c1da804b04762a7c4138a9a847714a406084b5108a051c81283b500961f442e885db0b6e)))) (q (q (ReplayFast.packedGroup 6 0xd822f4c61d2a6916462eb96228a3f049c9034455873a1152212c06b0b8e047c25887c913d50dc62f5885b0bda4baa0a3c5c924ad03be28f80ef0fa217bc1b8804b0f7e49dc21285e9281206ec3e59391028d147e07787d10bde0dc402587bf24ee18c43c785912bf23a64058872d1886123429f851f12122164a0493370f951096077934d06e2012c07786310fa217bc3c785912bf23a64058872d0f7a2094622853f084a242443e9617095a30740858c2a8f7b02c4621848d0a7e147c484887d2c2e12b460d810b18511e3e3e88371009617bc07795f91d321efc93b878f0c7e18e42d285d90f961ef4621853f00d606ec2f480af13d607d422495b68f7b03bc3e885ef06e2012c3df9277104a31143c786390bb21f2c1c9863f2bf23a644f581bb16551e3e07787d10bde0dc402587bf24ee57e474c85350ab21e3c3de86371066209462289d90f960e4c4f596c8922b10c4aaf48338fa203bc4ee87d106e2012c2f780ef2bf23a6493b8c43091a1724035883308d611b462d858301f24b7cb3d85e8906701ac2e487d106e2012c2f780ef2bf23a6424684af11de4a4495c81bb0bd11ef63e88371009617bc07795f91d3215643c784d90a6a1efc93b8c1f137a18f42d285a70b6e31dc3e5814718c6316c6218c2908da12340358597095e17a447784bf25220294ade414781de307c3c78371009617bc0a3882507261ef23e5c371009617bc3e88a9d104a2a7a3dfc61d01dd1ef63e58c5d08da31123c7c371009617bc3e88c4d104a313a1b8c78f0f7e03bc0e08631028e27641b887bd0b8e24542c880bf13be525441949df8e5a03bc0a38b2314b6123429f80b100d6147c7ee89030ab21d149688b211fc23bdc2789612922b27641b887bd0f1e03bc0e085ef254a277c5958b231636296c316848d0f4e04840e385c701de307c9c88b25164215843bc89151216577a4efd2a52a9627641b887bd0f7e277c05789d906e21efc07781c1028e20ca4f5c0af0a7e123408f92d724cd277e54b8c151846047c93e83eb24cd0dc621a83708f7b03bc0e0843513b21ef458f87bf028e30f40578833838e02fc7cb478f81de07043e8814716521e3c2ec81c929ee599492e920918b615546268833188611b4b1b80bf1f391e3e3e880ef03822ca43df84350f7a2a74621811f24ce219c8e792910f1e31541b8c73d06e127362d288969307175444b483393d24d5c0b147cba092044c240868520991efe4ef85ef01de0c6c06087bf183e48249c887cb0f921f141c58983254a2a5460e8c171822304c4198c149307277c18d80c10f7e1f2c1c580ef03821f443a6873d2cca18fc93489cc8f9703bc9c892090c62164418d80c103821f445948c43189a01b405685450f961d3439e9665017e020c72f47cb8fa203bc60f8c5b0ac20704594862f0bde318c9c893a1189a552c9528a951852306cb208c548f7f03bc31889df0b220c6c06084350fa2072402393210e9a4a943df8c1b07122a723dfc7cb0f7e4a94aa580ef038210d43e887bd13060dc44e689eb02460e340598a93151e17acb0849cd81de10d43de87cb0f922734546437181de56b41b88a95ab5a15542fb86410b4a20624f5cc15071a2a5a419c615106527860b995a52c21277e07781c7028e117a4eed40915392766a0480ee939f1f247d049cd9306304460a811f00d614fc25849898b9201ac258498396524d4c52d45ef81de17bc02589738c3649e22f7c0ef0bde06ecb4d45ef81de50243e88983153a2ca44c48c55015e273462185c912e617ba4e6d2cd01dd2626077861b2b59260e4c180ef0c3656b44ef95d89307260c07792cd13b257624c1c983015e5b2a499c7a71266585a4c1c9730b8e5b2c2f7c53f091a03bca0487e3130621e493692b90a3617bc61b85a50f4a49742f5811f1529260eb0b932292e714fc24680ef28121f8c318810b2b521644396851f121221f442c960100d6296c1d78a8e9267048c2f548a5816255ea3e8c8a5009603bc2eb967b01de175c0549409028e1eac3ed87550db61f42457c9431f9120ce2dd846d0a6e123441948a5916603ba450c613114921a605789392c5e338a42ac7ad0d821f6a3cfc799223e432410990948f331e64844821b20d11e6610a822721791b4e3b0936b0ebd117694d83488753519481041b1a73212b2077c3a9036215b41fe804701de012c34d9649235a1f8c369860b0b72051c457845f06360304964845d0f3e1e6452d928716411e7e1d4804b036215b41fe8047028e117c07789cd2a1624bc4b9479983e647348108389152911766068bf916362a344348c1287fb03bc1d4804b2c9246b43f186d3028e49c41fe8c1b139e1e6458d43fd81de0ea402596490da606c4938950b2d961f8c457860b0b7247344ee95d887531b4c07796db25fe03ba11dc53926dd03be36981b10c160ea40a389eb01de012cb6b87ab116e31141fe877512a61524493892912624a4435f885917d211b46278425047659dc54f87db00d6168c9208c572d46302a212c72d0e7a315c9c58c0a87fb1eac0a388b7188a27ac3ea93292cfe59dc36d968b153e1cf4060838f18ae302c183853d223d03be21a860b0ada051c2128c1d07fa03bc54f804708ba2cac214924f277230ac60592a90826318c1c6904688bb03bc54f856d0c16109460e8121028e11743d287a70eb6) (q (ReplayFast.packedGroup 6 0x1342425c9990f56164c51080fd1202066421493b50c0a212c501899d0026007400c807d145a01ac05e89f70162104c72d484b803a00640998841817a06d20ccc99d0f56004c3308019136e05cc057811f033221dc43588410e5a4a945018c530b6e176c10795a300fa508c4e54841936e267408f8173015e066443c926d10825abc4258a2c908326744db811f02e6280c62984151081268e3d589011332164c07e921f08f6101439689a3144226748d69195140626dc629812102e621062ed88411459268e23d872d0fc61eac480859301fa004c3308019152e183454c91ad232a083c62985b70bb601f4a1189a3131a262c8e6898493471834009801f003a0064b1a89a9250e268a54cc54108f61cb44c8964b124e4a449e280b113e12a5e07e847b0e5a1f8c3d58a9714361894b1a94ab093d2a5e07e85410fc61eac8d6919518a616dc97389b12c4a27ca547c9a100d628c2523cff51f8a291c7dd844d05a23f42523cfd71fc60d547dd4a1f81de1326a6384c8922f049c48b4901aa5a240248bc01d00322a5a480c9011332164c07e801d0032245c4d68127152d245e510854108ca05cc091841526de3c9450f49018bbe164c2b384672a5a52bc4ff45898c1a13642a0862d02e602bc48088710b12245a4ccd4090b262664459967d135926662c980fd1332291ca7e8535116626442328791143e184408f84d902e6283c95a87df0e5a0632523c8b3148d235e29b88d6948f28940b989910fc2287630a8a0f823e569a4ccc593139222cc50d45939332175c50e8a0f0b2603f45238a8f152b1eac6294a8f82e6102c3c1811d139222944ca89931316136424685370166146c4ea81a0948f50244cc48d78c2a158423685bb11ae290e47c890b09e61fe42ba49998b2626644ce8a1d141e03f405785df02e6102c21a83c50ace119c6108a43295e272c5288a0307060c441fa8c34943b26642c989412cfa2672507c999136e164ca048984933328744cc8827078a283c52389ba9487177c5214a478bbe10d4521c56708ce1eaca5795ca941f28744cc8827081605cc5078a4326de291608e94e49487119c2b385df295e1eac21a83c508ca572c7928a4c9333209c2c98a1d130a03f423289a1141e1e444cc85b90f561f8cb12898a943b209c2c994bb1342265e09394e48b2728744138593027210d43d594bb132e281c09083850b0a538c3058a29094228c2520c0bd097d287607e85932cfa265c5018385024259f43d589f7027228a450e8a2c9453119423385db0db222dc26883b9296d287629f96d4941f03f429e8535297a4cb45184a01a36e584a452c55b2659164e07e8a0f104e164c4db87ab0272175c62989a7075a268c183838f1532047430e80a924ee14d445289ae8b27283c41380fd143a164c29a932d0a7e28b22c9ca0f104e03f450e913d10f2215c936887710d621d40b987e1027210d400e80190b2628ec05d81cb015e28047cf85571459164e31684d90c2a245c2c9851b016627da50ed13d10f2215c43b886b0c3a02a429a85971402272493b8a26941f283c0b9840b086a287497f8a28945703f400e80190a8202bc4348117017620bc7cf8557145528a609c80fd003a006452885c5017602bc5144a378a724882514ca510a8221c443481cb147e28c42ab8f9e943b283c89e887910ae21dc43580fd0c3a02a429a92ff140249dc5184a0fa5fe26ea500c11f015e5a724e4c5d724b926ce2328a510f2229224cbc431003a006409980bd2c8d1ebe30e817b093d1e0e3d78a9881fb03f450e8783148620a44138a9514891e0e30e8783132e03f450e89c9148a209452394a5297649dc50789b3292e28a24e4c61d0f06265c07e8a1d003e00642eb87ab2a2a2804b3d811d141e26cc09b913d10ee21ac93b83ad145227241c792669403042c94e8c5293eb15649b04783953603f450e8829104e291452387ab29761f8ca5894a52b9117be0c0849e81fb03f42f7869b148d17be51b8a450bde208c52145ef81fa17a60e385e881fb27d45238a37148a208c52180fd038226ca07ec9f5148e28dc522846529d629043bc86670cb61e8c30e81c70bde2804091862f0f4e007c19880130cc20064a0489970f060e3451480fd01f202341d889c90dc20204359806f1dd527d651b8a450bde280450789f514864eec30d8997071a04840e08e9313661014a3c81c710ee1e0c4359267145127d62f78a01141e28dc5229649136627d493e88771172466c4e4831b07622a3c22f45ef8bde46b452345ef8bde290c51b8823148917be21385ee953750245214a998bae545254bc0bd240d2a5697f8a46946f28dc54a467da06219f251bc3b5146e23744d94a379166290c94f8a4102e61eac51b8a01082a54b45008123032e314c2ed936f0a9228a251bc8b314864a7c520860b0b720ed42138459022e28dc4be89f4952b1dc45074a9382665452547c00b037226ca546c5fd0b6929d637a88e894b758e43194989823e26224efd1210f8a44ea4eec7c9224d0f5638f83d493b3115c22f89bd834e560a49dc0c71c75216e1a087d29067123423684d92c264afc28d47d18fa229d40358ba08fa301a40368aa68f9739fc3fc8e828f7f1b6c3ac47bd839e1a7c49d426584ca4bdc1374591842a44821d6c7af075a16423c7c7af0db60eb43ed45ef838e501a2f6c31f0f4e) (ReplayFast.packedGroup 6 0x63c30280af145615049f68274930b21ec0058197027a03f43328667003a198432d80191046109c0619491082e5782480c0af1f4921ee43d88f7aa5a04f243dc5e3027a01dc1e280fd0cca007400c80bb10f626ec973941313620a444d389a5014202c41398ef290f7208c4db81c7272226c43fa898508ca004c333865b0032164c49c89af00fa26d43d1846d00d61de476f4871873a54fa310c82313750c0e0f983032165178e09e84b1803a00640dc80bd080f10a4980436b83724f720cec1c10279066605889a6827b04f40ce8829033212c42c98407027a01dc1b5840b0bc626da1b5c1990962164c203807706d6178e97c965e86d706641b585cf149204f44ce819d072603f400e8019136e072c05d80af231a3e5c1cf89ca86d704f44ce819d072603f400e80190f6e2a4ca8a89b7039602ec20580af1f2e0dac7cd44b1880e54040cc4407833a066409e807701fa12c4203942f0bc6280c4e58311122e26dc43d965f07e618a4ac989e6880f164c501961b080e209452894bb282626dc4f38173015e0fcc1878c348b2711940098467003217543cc855b10e112c60ce8829027908ee2ee94ae833b01dc09e84b101fa06645278593133e0674525846508d2539c31487e329764d6424f89b9147a05bc205811f0475164e0ce8a4b149e182c2dc85dd0a8218cc49391cf29ce52fca5d8a0524fa26e2258d34d033106760ce8a4f0c2e49da0cec19d08ca3c920cec46508d2267c2e294e70c424d6451e8a372976249c4dc91cf2279066609e807701fa004c2348567003a00640cc819d0c3a502403e89a3017612c44fa94130fc603bc303816f0b2619441c988f70a6e01ac18780a11c8239143a9941e8b2726144ca853f061e102c05780a12b5d12c6a0485931272535c0098019281201f423289011372194429f806b023e02bc2ac9599096124061c988251201268e00e8019037659ec2d38a409203004c00c940900fa11945268a8f13d626ec0dd93911cf211b451f48f793d626c2328c48d147a26e429b86428b27267c41289a0837f1c8c077419d80ee28bc0cc813d01fa209451889f5035e504c51389af01de14ec2058173015e028418795ae833304f403b819d033220a4a5d965e833b04f403b80fd037e20a4b2f8a2d136e1f8c2e3848d0a7e102c0b980af033a30dc3d287b7299217aa0dfca4f137228bc2a0840b10d106664df8a4e827b01dc07e84650026198432d8019144606644e285931202286403f86e10a7e1acc0368b971dc23b7447b92d10ca224ac09e8a211346254a09ec4650ab2527460f949b037e03e44c88395027924062c9819900ee26a4232801308ce00642ea855b2d0221c603d84cc88ef155c39284768b2726b40b98077144603f44808a210b86539c4388592920301dc5118199138a03f4057890113db172c1ca904e938302cc9ba49bfa976539a4d4d4bb29ce28824d1c60f297628924c9c4312ca524e62e694ec920350244c8479f8c4e119423496308f331194233879e833306643cc8a208f3f17542ad925e8f3301dc51180fd281218744c89277143214fc3cc8a1b272206ec21289ac8f3303f430e9277143214fc246940913221e6451287e10026007400c86150f3e190c4d6967b0376169c05e81ac8c8705cc321479f82de283c633479981fa004c23485670032186c96687e313ea181c50c8a1b02de123429f940918ce2644321c11f2a45066603b80fd0332178c50c94e9144a1f8c246854108d2159c31494bb0c0e26b40b780af127230dcb0887b713fd066632180fd0a8201dc232846713224b1c0cc892700c201ac9488a190dba134426785a50aae286c26c94e70fc620644f8872d01621472321c60f0c1a28942c9cf89143506664c880fd0a8201dc51192c7124e24ac435848f13fe1edc07e801d003207d44d680bd015710c496081332ca101de1e280fd0026199400e80190b2624043d589a30332150403b8991144a183c963893110b2190c4f88291017a02c446f89ad0156037c18087992d6e10c403e91c48f3326440558661003227fc1078798815701ac05585db14311e6636d899102424b1c49888590026006458280df07020c04514961881571194233806100d602ac50c4643932203f42a092c7126221644e2806913e20e9605893b280ef03f40cc854112020f1423280130cca00743308019135201f403b8993074a261c0368291017a082c4c580b10612397c7288e4f1ca60ba43aa8e64874b2404009801913520e9203bc3c51202268c0cc89a90c8601dc0098019074b01f433083a5041e508a1d2c427074901de3d58013003201f407e801d153602f41da86610032082c332801d05221504333801f18760cc403b80b11ca2395c7278e5506aa0ba45fd89c080ef27ec4df807713d9190e4808013003226a403e80fd033215043d583c50cca007433085a7152e0ed43ed879f15321d0c3a58749052202f41058a9b1d6a3b8c76180031d163a6c7558e5f0f320ab43214a9b80d601a44e34a998f560ed42d396228f3f03f42a086db1326004c00c807d0cc2261c3a5874900da082c001879e952f007c00c92a5103e10a409b49a98f56176c4d49514933317142a08ce69097176c54b41998f5624044cc859301fa119c5108199276a212c2ed89a915192a5e1de933e9353176c232801308ce22dc36c83bd029e))) (q (ReplayFast.packedGroup 6 0x170c03b80fd08ca11541e08a37125621ac1d68a4d1342281c05795310ae63e721d6c13d10460d661ac807702f6030c0e48197027a03f42348567003a006452887ef0846042c303847d075a280c05d89f70c460cdc057841914921de47fb45938a7e4eb20ccc199018604f43dd965f06b3164c03b4199818604f43dd94e68187529403bc1c9027a01dc07e80c3141206645098825142e4b341ac419980ee030c50488290279030e0e48197027a01dc07e8665003a198400c8199142602ec2a080af00163e7c06189ef05220c6c3a6820b10f5030e09e80770332284c2e181c9032e03f43328667003e007433080191046285c06189ef05223a4c8d687e3016658947c98405102e27f4198820f1f2a0b5c52341998332072409e807701fa0d66a048a0b0a7e10944c741c9827a01dc31083591426072430e941d0f0628243f185ee8f07072403b83590c420704509462183921884328c1b9249d18863108359294a04f43dd965e8c430724b4981c9085e323a2f7c825142d0d661ac81c8896347ac1a285828783208c51f4359827a01dc00e801910520f045048181085e0d621e0c13d104601dc1e09649142d0f062108181003a00641acd29d0b6621020e4c13d039226dc03b89ab0c4226dc34d88291359072603b89ab039252944dd41c9839226b4412813c839301dc2f489aa83331754232801308ce006490487990ab613340e4807a827b0d6403b813d096226aa09ec1990b2604f21d6c665003a115c83e83ee827b0eb409e819900ee22cc50443ad833204f403b80fd07821e0ca58811d0bde263c4e488a5075a283450589ef1386123429b85c901660e3c037879a8bdf042c1e0c19900ee0f042c989fc8a13186c28443c1878201dc25889ee87830064330820f003a0d64061840f086a04f40cc85d700ee03f4333801f016612c419884331faa3edc1aa81f31fb6270c1e08a948963164c0ccc359033204f403b80fd142612c421689f7136e280c09180b30fde1eac2f18a3b09b22ff429a8537265a28b2258c19900ee284c9df813c86b3066409e807706b259f45094359ad4a04f20ccc359027a01dc07e84b10f22066448b85ef141a26ac30686508bdf1cb407e87710f563e0c20290270bdd245e48b8bcb142d245e48b8bcb1355245e3078bcb0ca3150450687ab03ea249cb25865112a6263c5048a0b0db231a23c8c019003a02ec318807701fa119423389170aba176c36c84d100c21e44057895e8f231e444afc95f1355036e498885901b51e46232879112be15045068a11105e249c498883110b21cb498d80df01420c044c589d0922f11943c88541265a245c0578ff9294a2834508846d1415245ea5289aa896304f4b5284b100ee52ec50b44b1896201dcb528827141121a618c95488f5f1cb463b4199815e06621acc13d0bc601dc07e80130032261450587af14120d644c7807d00d612c403b80fd003a006405d89ab015e045c725435981fa01dc2a08465003a00641df89171e4a070c05d89ab142202bc434860b29623e5c4b7835913f91ebe3cf89d1130a282c18786510f5e28443058987131e26544cb89aa932b29144b747af88ca1eba328c54108ca209c4178650930f24c442c8463016227ba4c2c55726591ebe3c88827142d194650b8791142117be4dd88271359178e3f784690ace05ec972413d827a01dc50a85938fde1eba09ec0fd027a02c44fc413d803a006405e813c833b01a4b54413d833a26e409e899f149e03f42a08077142a529452b860f258e249c94885930e5a4f1451e86270fde17ba2c9c1810fde10bc410419d827a03f403b8a15149e267c0bd85410fde127c30492c7124e20c4b17872d1866281420c89f8827b01dc50a80fd08ca04f44dc80af2812293c2a08f25149620bc49391cf1062067450296172a5a288a0cec72d186504f603b8a15024e060400e8019085e210203bc59300ee03f409e86510bc626144cf819d149e4b9c51e89f90c1a4e1a4c2d3bb149e15044c291ad140926169dd8a4f02e6119420a812326de3c9452545e38b2601dc2f189b88ca3164c09e80770ca212c44dc46518b2601dc09e86512a5a267a328c0770b26295c3288a4f0c1e03f42e28985140a477493e4985823e164c03b8651149e03f409e92a50e5a2662328d4090b2601dc4cf819d827a071c30e859300ee03f40ce92772722194451749738ef2292247bc39d08ad0c0e139830290f73e447c982e91f45164e09e807701fa21ec47b8973130a18740e3863d0b4a18fc2c9874d2d0a20622c9c0190cc218740e383c5132a109c107801f0cce0cc431f85350cb624e43d185932362117c1d886e12d82004c00c807d069a24d407c89c7275a261a4cac61d038e4a324c2c973130a29443f088f7133a21ec0b980fd29464b5443a88c7132a287451d49958f3e03bc66689f693171c8c3ac497390f604f44c288f702e6065c1e280fd0cca007400c91ad28260a4406180ef12e6267450189f70f4e0e340598273230a3efc1d889ca930b23dc43d8197078a03f4332801d0032170c005898528260a3c07789a3018626544c549a3827a0f14332801d01fa504c1478173032e006474992e7080a030c96a91cf124e28dc4f98995816609cc7c94985930a21ec00585c311ee065c07e8665104626845038415071a49f491c91cf01f2249c51b8a3f0c4e) (q (ReplayFast.packedGroup 6 0x221c42881dd1bda00d46f482b50002011c6f240a3888a0fea023c5ff0be60cf40c9400193ee370400080a309da13c46f78df30bfe15942f98191021a1d4c1628de30886011a4fbc5ff0be64d3a0eec889123a271c10a81d51b4a27dc6f482b513de15942618df10d3a28340ee849d0d7107762fd85650be60772506c565097a120c2818a05859a03ba4fbc9c7007627be6c589e7818a03446dc8dc30346378a0eed017090500b601682150cf219cc6f98df11b4a167415587511bc500b60ee802d1b49271e2d59682921f0adc14e8df291b71a7ca26873391221cca2a5c2971ef50ab6156854b1e7a0a947ab454b85760a9c87642ad9ec243d41519130852b0a5415582b30532420214ac2ad1e620a547a642ad85360ab4790452989e238a21fec4ef1c5906c60a8894e8347069c13d854b2a4a250c22889e724fe148c0d8890f08661fbc63b85ab0f6a27bc0d180b90c0e024c505855307f913260f682cc87fb18d4314820f0f76597431a8629140a189c0e589c70ea614a4b2683fd00fe236c4fb43fd862e07a426483fc93df069c228890f13ce49fc2198c770b5616cc2d287ef0362250c291854b2a4a015c02689ef039605ec50586070c4e18a40c481690aa61d4c4e383b7141a236e3e18a0511b6391c50d88252c1d286e5fa806d1ab528363dd965d140a27de46d8a0d104a33ac5fa8d5b13ee07cc35990e2941b1eec5068d3b179e01b4359878893df069c228890f13ce49fc2198c770b56250c31a817b13dd282e2b29554921f069c4f3927f2b52069c228894313ce15540e585fd0a4a52bc0aa930884f7006400e80b88363250c4f38525034e49fc29a854b08a2029413d881918ee4c5c21985550bfa072c94994af0476174c50d890f03623492487c90f195a282c68b8d5918be12b443c8857062e25dc5f9490f9452249c8e783af121d09ee4a189e70a46069c29a8451080a02942d285b30b561e943d592c50f6e204c0bd86070c6a189c31481890c46072c13d83f1063e286c5138a2b195a33a4b0b812310ee21e445c885706c24a24b004a2b9452249c8e79617104e33b2514c827105e35fa13dc1a708a2279c31a81cb1286148c1808405014a26940b48381143609ec513cd2f1a7a32246a08a23198d09ee31a8a1b2cba09ec4138d711afe33b4511c5b90a3109ee3048635143635ec6c08ce91ada585c43a89570d7e282413d8a1d8b762e1a50dcb61142f2dfc4138b829423024cafd41b19a822d846448d4519f2183c0d84a0d9a4634940058b56941335744138d5893fb189c80b48178b5e205c29549e7834e152ca928451128628240e5810d13fa17dc300881513ce126206ec0a101b9282e5bf8d17102236024fec52d13fa0edc18e873d10321d5c3da87b107a927f6086873d103216942d985af13fa17d42954a09abf2250a503c46d1afd27f6a92816913ce560a2a5c9432bf2069c228874b13fa17d430083530a96072a502c00b1052208c5b140dd8a8e1e6c06e49ff9ada236e6b788251a5909ee13d89ff0ff6236a4ffcd430ef2350246dc44b11b2236c8e786bf2c2e333c67489af19d527f60d3845103961d54296874b2a4a250c295805913fa04344a749fd92861d2c3aa95f693f7189c28749f99a4e11b469f49f793ee11b4afc8d7c93ef57e46ad49f5904a34324f9cd2f1a5a208c69849f1802e006c05c49ef80aa01648df89070a4618e24f3c015003a253a4e8c32b06f90d4ead4843284fb1ba4174944906a609f21f1c3e32989271e280862309052716124945693873df485282b922e926fe7b28f5a937b06049a349b9815a580a4d8c9ab13ee26c44fc963b136227e44d589f7137220a44f849b9ac9226d603b846908ce007400c80b90e7a14ca4d8c077272601dc4d589f708d2119c00e801913f61cf42999671017210a441389f0935f1de4aef49ababf201da4d4cb2f1515066614b8198934f172c9c144558c2a11524d2c0931379268e0e39568933319ecb5c45938b92164a294c7ed0a51265e3069286829310840a449758f6e25d24cac6772ccd263e05790268e6f00749a444e389c61cda0b0c26302c11dbe33d876e849f093ca3e498b8c364e72296c4690a59139e04c84e690df02644374987a97201da4c2c30b060a012a4b9c3152a7925be2fa95c292c31becac8495f8b9657ba03ac5f700e924b60069578922f0614995452d8a5a01da480c5c52541235630d93c28b0f04642c348a584ce056c13448418f5a1a9c1af481182e612b420b96988f37214c42b91cf125a2aa23ccd40d12a51e468468783859e03ba310c44123d117be31386231b2d178e0458c728b23425c3e1909a89ef13dc2c88961046a08cc74e459189ee3a5485b8237219513de27b8591043a087c762459189ee3abc112912089ef086c11182211d6d089e11384f72032086c111908a844f16446008227045e42fa2c8d06520c608d483544f7842608642c844558a7613da1e0c6270ab90eb648f88d486b30d6481582d720390d6616e82d1206509ee5bc8b810ef22dfa0e4cb6316ba1de45b0419985ae1ba41e5827a827b462c2d9922281fb25cc52840c383c2204203bc19900ee178c03b81c9027a0d6400594ef0186199c09e87bb0cb61e8c0e483590016065c07e801d003202ec48081c92a5a00640cb801d0176030c333813d0f76196c3d183590016) (ReplayFast.packedGroup 6 0x1a7416d90008a5314a486b48a9904a33a2444c5f70c79221e17382ef21b52216162891301dd21fe1888bac858f0b1c4b580ee90c320a468d484f9d62089489745298462419a1e3c3c70a5238c2426c15b01051f7625e93568d770acc711468f9c6638dc3e38e14849f0b741274621858203ba2b3c8011c69130e2fd85650be6027c8fe84bb0a1d10e62b485670dea1a3433443fd802a464a1e3c4ed07f90d6e1b494688593090c047424f84360d5434f81f8841b1ba40258699113a247c39841eb83da03ba0eec1eb01dd03064008d9080970b5ca29403582a2371a000c04b0002372406080391b4a00d46f187091b860544ab280c71b71012e060804b006a378c6f48da5055e00046e485ff0be607841d8824304ba064c6f88dd11bce00046e485ab0b5a16841a283391bee1f646f2837d0f8e0d5460d41b583c203ba060cda51b1600d40688de2809700d46f18de91b4a0abc0008dc9036a00340f5803903ce03040258d8b046e087422184391be237446f38deb06d208320dac0351bc637a46d282af000237240da870906720cfc6f38443009607840ee948501a2362a0eecde71bca00d46f185ab0b5a37441be81d784360d545d841b5821a1c2201ac0011b92075c0f081b5000237240eb82c31be637a46d280351b1617fc2fe85f303ba37dc4078801049e1c2419c8de507e22f141e389e71bd5093e0008dc91bce00d46c58221047237446f886a70d0e1a3a0eec0011b9217fc2f9944483af00046e485ff0be6511401a80011b9215942d485a11bee1c240eb8211047e094c12b8dd11bce37c433787c703ba027c8fe84d30a0637a46f98da5057603ba0eecdf10d3a362c02280011b9237b425486bb127a486c0fe8355067237920ebc0011b9200f46fb8d8b0b5216ac2d091ed067e07bc6f68de70d0e37c43ec84d10f8e08e40ee40358e1200046e48035009a09549be8dc2806b06d46f380011b9209542fe85ab0be6168438483451bee00d4a5a94770caa1a346f887d91bd2203c6f987c71002075c5fb40358002372438483451bee06d401c85ff0bfa17ec2b385650ad617cc161809b1bd2203c6f980211002014401a8dd11be636946f380011b9217ec2d585ad0be637b428884f106720df46f2835519b9075e111808f1ba106d60008dc9067e1c2201ac09f23fa00c625e850e800316ac2d080011bce271c149824f006a37c40188dc102ae00dc1a183351bca213c12f9529290a36e46e88219009244fc43f921b262a0d441ad8deb089a1f4c1e140319b860b2401880351be219cc12780011bce056c427825f010612740da8dd104321a749eb81d6836b093c0008de702b6097c0418453006a17fc2d485ad0b42521401d84cb0ab651940e5836903690b264e381d50592370c16280011bce093c0ad804d006a168412f9141010646bc05e42c98002379c12784c31bee013401885650076471c24e8a05006a37c4339824f0002379c6f1822b03ae2224164891d1ba2513c12686208edf00ecb0f44c3938e0a4c01880351be219cc3ee8889123a130c6f6876f109a3742164c0351be2093c01d8889123a271c0ea85650592121c24e867e85931a2c164484d806a37c434e821903bd1dbe127803b0002379c1268051118201ea33fc67304321a7435c44c3938e0a4c01880351be219cc3ee8887109a2214430824f0002379c0ea85730ede1274261825f058900d601a89f71b81130e0418139020500d61278565098637b433f80350002379c13189c70526055c041849d098e1f746f78887109a11c42768da48e1317fc2f98192849f362c4548def049e03346dc468f8ea219e63a59486849f362c347824f1bc6233c6e88217004e075c4448843110e21344548def138e0a4c2fe85fb0ad2159c2b287510e9637cc6fa87010cf2265438493b11bda13a492948a98d1e093c3aa8de28d1f093c6f18d8b004e00046f38df10ce608c40eb8889123a22a42558def1b4a03146dc868f0d2e1a745068dd0915337c46c580270462075c444891d0ce6289c6f788a9289e37d2513cd8b01a63692506c247246922a6127874d1bc5093e6c5824f01ae37ba127cd8b060228344548df10e92362c1808a0d1152093a506cd8b04520c044e381d5059228343a2824f9be2362c1278df4941b271c14981d51b4a0b243a294391be922a64e381d5141a0b22310d43f1be9093e013822903ae2204454887f2436271c14980011bce286c3108dd1049e37aa50dc2dd2c2928362b2849d095237b428195ce8d1f17f42b485650be61ae435b81df093a12a43dd8df71bda1a3c08987a30a0620320ebc9c70526075a428c6a110a12816af98dc293df1d1c40c49c79bd203bc15a8da4921f17cc2d08faa9183056c6e148518ad2159c340936680030004427cde31bd20aa40ea864d858a03ba000cde9000237442b48567109e37d435489c51b16214437786690d021a243458df11bee37b43e387fb0c9921466f481d5121e2812427c72d067b17f4add41dd89522f72051c2c901dd011e3e48449073500064e38565000219fc3398ded1be2130c4f78da4800300046d2402d8d064d12000c02d110a230410a8de9008e37dc0008351088a1f141cc4001842a00b4443887f2436259444281dd1bda00d46f481d50ad615a442882b50002379419883c5109e028a023c1d5042a00b443f921b12ca)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x59124b9c3b112e5276604989d89ba33034b3c496f8bf625ba321c53b0c853726110900e8123180c0484dc380c25a324c4c53f131124ee9c491f3019624ea46dc51705ea236a0c2c18509c20eaa6e0d26d1abd36e63d895c89b4b58dc59a80b116e9365e4138d709abf13646af4d8ba52a1d4c4c34bf9a05a03ba3cac7950da22fe26b5d26b172135a623384690f81317e1398c5e9acf452c87d82ef1fb10a0e16782cb03da0a0c1428a049abf14dc9ad4d47a34e496243fc30b10fd34fe64f8cdd03e62f9266ccc9b19b207cc5f047198e323a1a695c50d18671c9407748338b7614dc41949d78c3230ca316c62d13ad146e2a0851a907320e41a44c5b8e9e1d543c84c5998b63162686c2b91e25342618b80ee99cf15146b74ce38db246ba66bd167213e086486a4c998db2176c8d74c8f83e637ec02d90b6991301741be44798a1a143c23c92ae907320e41a3405d8b6a092c02e4c698e7a0de2633cced081a32c2631c6550da24aaa61ac317186931864948a3698bb1a2c2674c5b889210fc81d4c59a06e11048234c57a42e0a3262ac04d1481314e3db8431294d314640e8c4f8fda22b2626cb211031312e7e4922b21d931262179196988f4a7421785b3251d2cae16580ee835b464c91681ac852b2cac81140a3852a028a622c8271509310e413899c83531a640d441d9a9060762620c3a30faa1b0436691b524661eca61fd5f5158d30f6a0082c6987748cc0c64c3789b202cc61b859b17f930e6300818c986b1c7c36887608a1314240774c338ab257a2617c06b0a7e037a5b6c213213d06f60de926091d723ac2394aed8c02180c1f64a8b871646124b1c9632c4128e6923818c925f17dc300850a917f034481b48458862258c96047f38632115a3e0c53300ed1e56136946b04d11e1607c81468a7b58cc192447b88f6209c3ca447b9afe20a469f41af835e359c3c28b6d08f634ac29e8d090ee21a6c3e08d688a7b1fcc6b4853d15da28e44b6453d8f0a2db423d8d2b0fe635a43d581af1ace21146b5860f14720ed458e88b71932168c6a388df0a7a14d46af873d23791fce3f98845947257623c2c785247e34aa3f9c1af1ace1f064118d6a8c7f1fbc3f944d58c3a06ec31f41af89aa2db40d781c11a5506be26a81af16d9135661d84d52bf2357a26ac4d51a561f044c18d468f8302bc08f862f0b9201ac29f848d0df221146b487c106e1211626a88b31a55109629f84248fe70604217929d1516465a3c2c47b16da1e146b381af8c3a06ec0d791b31ad620946b447859052209c61a8d6888f713546b3847b105235a223dc8bf15da28e42ef847b0f0a35ac90f9393125e49546af92a906ca32644228cd68f0b13544138d6688f713546b38c33147211ec9c987850e5a357c6a38c99016614f43f948bf89aa359c51c88291ad2209c6b587851a8e13546b388291ad2047c23d93930e5a357c64c80b30a7a1fcca7944d5947230bc6b485d7117e1eac054967f09aa30e245fcc2f117e35a2617cc2f187750245764c3995da57e46af89eb1a8e156c0544c35a5fe35aa619c8271ad530be64c8c2f1052359a617c411015a20948c78d6b00d64b346a3451b8162146a615cc2b185e428415d8f2e985f0adc15c8f7898573e3485782b522dd30a627383e2896348342584c27838e4e42611c743044d30762fc83f09837306c60e82a905563dfa60ed4292269306e853908f055e3cd260cc66f0f86230260bc5a30b4a1aba171d10905c63f0260acf011c8204ec7aa4c13a2563d6c15190ee98231f2487d4c0d88ce11a4295807698170a6c0774c099812302c7aa82b11edd302e15d82af2245302688c8f6b05664522601c5a32d8930061da935c97f70a3404b883a97f31b143344a1d8c2228725f4c883248e20322c5c62d2a11152e3c99370855b162c1568f7f0532442a156c2af052e3d4214dc2ad05362fa414c854a97d30a6c88382af1e990a6e15882b305363d0a54dc2db21690dd61ba836d0ee6516214ac29515352f7614491df035b025c0d64a9b95362f7415c8c0297bb3c8c1508f3c97b31a8c3704b878602035c0658efa965f19549794b2b9cfa08641128e6a965314645f14b2780d62c2a1bdc3770d520dea0bfc04d017e02f40bf93bd22812c961a39505031e005c617437b8412082c3db837a96470ecc1d8808280e304a40384b218c0220542994b1f865e1dca58dcbc110462f0a582c82317692a7e4138bb082cb1fbcb104127824e06dc0b240db81b620ba54ed64b023e4d2a54dc2952a3d2a6607c89a6952f20945ba4a95851a21bc14581850c0d2a4e34d828a93532cbc4d48a93082610645a44a93a7ee2cea53bca2b14ee0e3c1c18abe951716acab94a478bb61eac97e478b8f161f9c8f249bd885e26f2293c04d0a4e2902522c677005e11c2520c093017928ae5158a7b14ee2a1a515ca2b17620e345e84a2b870a29dc5da44d38e961d342694a298d1a0b0ca5a8503058647f48f6825709a5289e3398231230128362e88486940b482ca4449f7820a062a41ec0551079279ea969564894739a425185b90b7e2bfa4e3c4131665265676b87f91da5258e3f587ed12c606522f5c5eb25d525ae4118b128a5314a474b4795904634f2341c5d10d061e543e94167802e00440b3958502c51a0e342868323d5247e9528cea923b16bc40f48c18092) (q (ReplayFast.packedGroup 6 0x313485c90ed1dba3ac41108dee8e5f1d643ae9131283e0974758824521721b74108868722661b94b3089632a4237bc40c90ed0b5e49ac37f872f0ab907ee34f81fa8e5f44cc12290b904ba3ac41088def21da1a7c02291190a2a14cc3978955111e07f41aa911706760f6c19c8b8f0186477a7d1c17529b93e862c291fc9f23189c32491d3101a502c9af41958fde1fb49198195040610ca08dc11b0f221d743ac854f0aae01dc7c8825b1f393e4614d875d0236153c03b85570eb21e447c8845f08ae070c4a182fb04ba020a7c8cf911f3b1a1c7c996b11f371b043438f930c4e16148fe8511146a137c0c9923d0cd2469c19c87729f27189c30093090a2200f408c84869f231a1c31389632a422064ad485ab24d6137c30383e302ea10ca7b0c835067e3ad60c693091aff0d143ea49998b46169431bc6af26f5046e08d87588ba3013c0a7807b0296117a258c33f2611046e3c8811b04ba1d7401c84c724a235a4343829b2cee131c37092e90d4a020ca048ed90ab905362e886230961046e3c88637067e046c0a688910f221a1c3ae855300ee258a448c44f031518de08d863709761d7241ec0931079046e0a68891076a1e44343811b11220cfc0a6829b0dc24ba43ae86610d4a3b642ae88ab838e062a448c791241a18de3c8811b029a115c22f82fb2cd60bec4a18515112226647218ed31daa3b3474b84f105ba2e8a0a6c63700ee59dc0a64637829a046c3c885150c6e0cfc41ad309031918de31b841d013d18de17d966b112235fa0a6c11b0f221a1c14d875d0c6e3e440a6849d097620d445582fa906b390c7698ed51ec23b3452286e509e219dc41a48ab80ee3e4a0a6c687067e483437092e90aba1a94a4d83410c9205347218ed31d9a22ac4ca84f1062234c20a6c0d11b5a3dd47898f051efe053475a46378d0e3e4403b863709760becb358d7f1f270344789894312c518de343920d0dc215743538d7f241a034479d8f6b1eea3c4c10e84490c6e18d45e38bc91ca212c4236940915053e4634385530dc24ba433086a51db3258c40c8c4d18ee313a6bfce431da63a5c7608ecd043611242788bc89817390c76984f11d99302672180d5000522460688f7d1ef6224479d42fb9f22390c0638e588237046c3c8429b8596302a08dc25b048a1a1c36e86c50db63d9417d845f0eba3b642ae845703c203bc14d8c09023635fc3d195630cce59327b0d69f1c8535feb1486230962477c8f185a78b4614ca08dc55d241a3d8408d87c51ec2169c6ae8d711afe11b40508f749f23032c0688ef89f13148c1f188ac8b4f26543fc80d11ef5046e3118b8f23d6061c2d185a71f1235a402f919d02353e2631185650a46282c1f18c4e85f70bec7b2c649068a474a17dc1e7241a1d740f080ef053630242248f510aaa1874a0494eb00ee3d947b087c51a5e2b6c69e8d251a6e02842df861100d60bea7b2c3452ac6253c9f58015051d3d867bf82b322ed3d464c2965c9d7b50244c180829ccf1eac2ef87d306820d7a603c07f0106177c60349999ea23a5c766821b1d820d0419f8333132a3b5c73389991d793d4610e823321b2434c86280290cee0d0419f833321ba4014861894d8ae61fe44a64a1b8b461f4a455ce67132a3b5c766857317e1229e0d381ca85c70b8c5f9882717ed0c4e7538ed51d2e0b4418988ab114e223c90196549093286c16e88489e63032c73a4237846e3b441199146846f08dc11a8ec085c720944148bf485af0b8c16b82d51fdd08a61148e89046e4282114c22b04523b42082c10500f526968ae89a520ad3c9634c869f21ad3c8e313816c8f83119c3e04485893a1212785c0d701963fa2399c69f0e665122448c6e5112103fe09d80fe9d971f9c7654ef7877e020a476d22d02162022071c0e3013d224650d889111d919fe10c867f27aa4ada771c2bd012605b276fc68d058652d2639c2bd23b511c60178c7308e13b7601c804d27e6097403f415782b6055c0c54ed9838e3b161d8845e9d77331464381f3179d076633981d885072f2c39c87350fde469ca7d83d505053ade6968d3b08da348a75ac5732b013a0e0348e8287fb0ff499740858bb602124fbc8ad0cca27da626c73d18993a7630d936494f72b4c0368a7a9d372c9c532806d14b13a6605687d0964f01a45934e879d0e02b4a334e8796b602c45984e8380d62f6a73fc6f515fa0bdc1484e7daa360a4262fcd1718be32b2423cafd108d39e678590569cd70aac80a4e69a1260a7c87d4d0da0ae343480a4e65a1260ae48a44e5f8cb25af272dd0a51efa0a7c88444f98e0a13e272ad5e51e2539460358069178d391e0588d5e9c8b446415590929c774164174902e9c6b2094abb4e3183c20c5c1344e2d83ca318a714c0ad015e574a6fbc825170137d67588df3818a3f226f8c46b231137be37480450d3e0ba40fdc1fb11221cc26f6d40f1ef108f6359806d047937ae0f088a49bd3054c9c64795801e1e5261ac82916011e56270901682cb1fbc94e8c49188e042c217818102ca0c943d88735101230d429387949b83370443c47998a921e6258fc72500e925f6306897c91db1a7c4764a77a94a57624b7c60312dd289e21a8a76804f009c5134a4589e229123f8c7f1163d1cde00a873689c7154c2714de78e721cd439e80770cd13796211924882bf1a640af4de3893a) (ReplayFast.packedGroup 6 0xa420487910e6a1ce43d5829b0e66189c2ab8fa10a225a3c3018afd03263c2cb5287d50fa605640e5473380661e447a884088ca713c4238414d9f9242e425a80492d8d00ce0c280290e9244b489884090f221b647d0912b09d6261c019814d035e1d244c387350d9a1a848d3913511fe0ce4a86463f815a3a6a293cdf51ead102614d8029030a1024293863f0e6a44c4897866d0ec21e4476c8fc91eae02240628eb12072252425e81c3093a44ac8a084f1051a0a4c238463f8052061429387910d0e1d243508735130e49ac91993b50e7a02fc7e4912d01923d5a293c409030a00a43c8863f225e1d84a0f873d05362f44b2e85271f9202c463387c90f86194c88c4527a87e149c85c82251d6118fe14d8749225a1e4434386fb1eae3d94b30873d24d603244718fc8881300a420487330f2110260c28029283e598439c863f0f221cf420491350d2248cc39a8dfd115e0a6c31381e1152922bea0f873d0c7e1e44204913520e622bc14d4c679af234dc4138d74915f1a4439a89550c46027c81c81e1068a4f34145853d03951026897965d22621f0c3fc8d791a8a22bc8948c670812042c68d48afacba02c4457463fa83e44c43a486dd225a1e4412e8eb11f5618fc14d48af915e40e27d5d20d225613ac2538fa59a92352c4118d4c829705740a585b4987b0b1c37d8c3c9f37005400780809f1313c479d4c09911a30220c2d41f030908ae1158213043e4282115d0670456435a798c0b30a7209d26f4cde9103539f6149828a90b7216c3ed41858052061473e862713921cf439a87390f5601dc3c8829b00661d842ab8fa12d1e144430084e115fa206c90584232d4a3c2c92585df0395261697a8985061a2e7a0a9c15303953c2e31394d5234d3b763d58f309cfb3b74014829b0f2206147858e7d1ea31eac8398f31948e0d0445b4f0b85361b6439e80770f56238c17d896d01053b76014818505361ce437d873d00ee351a765cad515de209c5794e7d8c3a59d434889549bd30f8c4b04a059eea031c7f3494da34e59d2183ca0b013d0b6e9a184be830b00a416d86270e7a1cd439c80770f220a6c31f8557060e2534437828d0eee14443498184929b1cf403b87350c4e25345028423089e39f2502c1ed12c5253639a862708ae54dc40a8afd052225842888729001e159424349498072252412c96570105252622f95370386252414843078ab20c1c7a8463f8c4e1d8428786870c02180c2708193068a18fa183c73d00ee1ce439a86270e92156418381e5129a379c91982fb0ad22584121962b2bda311c6f481ca85b70b6c01487350f221ccc14d8ecb140a07b419994d905153b6693f81492459281639e845f08ae54dc0e18943140a464a765c73d00ee1cd4935875b11c6464ca968a05a2820bea399c29b03d21cf403b873524d61d6c399463f8e7a01dc39c873524d628144b142db80521e4416d83070c3a502493b87c101061d8414d82fb24fe18fc9164307860e59726f9c73d00ee2a6e1a2833911fd1cbe39e807706660d0447f42db8e6a1cf439787610536253454d803904b250d412182db0c3a502493b895500fa07948fa42dbacba0c2c16d8feb1fda3be47ec8fe70f92475254dc73d0e6a0a6c4a682fa92ab1cf403b87391bce48cc4b1856912a905f64ba817c92ab30a44b0494d80ee476c9e088e28e5f1cf403b87350e921a1c12e926b05361cbc471c0bf253a48b2447d055043e408a16ac2d51f820b447da42db818e0b6c79d42d585aa2a6a446c0d701a23dda3e0c6a10d0e1b82399c1e10eed1cbe7858ecf019e3962325c2670d524aaa28acf311f3111d68338fa921423064853430788ea0c1c1714475861225521c1c0392909046e097837c80671b647cd40298052046c3ae87591bfa0a6cb3b818d2ce2199423487c10bee3e2403b40298f221d64343875d0052155c01986e11f26192a019c75d0052153c1c187910eb2046c12d825d08be145422b402987061e443ae811b226200a42ad81c7241a00cc22f40298f221d643ae811b226200a439784748ca70d0489a4475a41a00ce895833f0066402a014c38308be115c08d91190f2244cc3ae8759005211d42a984c70a2b3ac47ab89431be511d63ac86870dc2198444740298d0e44c4372821104b61b1436e825d048a446422f920d1d6242e40dc855d22561a7c28a86770e660bd47e4827b1d963d5c2788029226a1f143fc8d70805300a423081cf0676445c1aa9455111a238c32984750ec615b43d143838eb21d7408d913122661b943c883830a9e155c03b8f9d00ee189c34391331bfa084412e82451d6242e402289632a4207ec6f7881905ea43b42d285b30b5e49ac7e486ff017e05d448343838f221d643ae811b22620e0c343825b067e1cbc98496b08e5f0cfc80584bb225600ce33b803306820ccc89a894d222d0e0e3ac86870eba44c488c83830ab65024906912b0e5e1b8404186970d4e3ac485c822114560d44a2a888d11c63d5c2788a4500d629fa397c75d0706155403b861d0eb21a1c6fe829b09ce258ca908c290c0e05d41a94383a2321cbc7b287590eba44c4b308383111d2f461718955979e0b8c5e9882317a10e0e34386c3097648cc40c95a90f620e0c89a834505c21e8a1c1c7c50ff235145fb838319d9223e3ac868712c61d7489986e125d2157435286a71db2))) (q (ReplayFast.packedGroup 6 0xbae811821920a90b961758fb505ca3f02175c2f105d642d2173cfe521a20b9c87f405f80be252202ad41f00a923a647490a11d1208e484948e991d208b41178ed091d3451c1188ec086e745c488282ef1fd50a8687f909d0542457202fc2230432424a02ac02900aa017c18d831906e61a1c0f7803d2612062c228881c86e700a402a805f06360c641b9954b243122bea5a86572a5a4504146481391d25494a3f43738052015402f831b06320dca367d2352a4a19540f7467f867e114c0c54373a54a12e41b99671089a3ad225cc209040e195400681ee86e74a948f680ef0d9e19fc25c94b50d2222bc8f6941b103a4c2419f837306ae45cc63746cf915e1b9225cc67f27be1b3c64f8cd9104632721dfc03913cd017e02a80290972095c11f8253062e255418b886f04ae1d5c11f8255147237d471d96610b4a16cc2d78813077e14cc02f855d09a2010404f91a314150efe71d87b10b4a37d419e825711d2477c77180930346195c62486230172027c3d1956720ae415482883bf20b525560778eb52cba30f420447339efa3cec1748f428973015401484b91815169e4d286cf1f12436225cc2bd09721d543438c0d1ba202dc2d3815528f5169eb2e8961081112e63ab84b92ce21eac0c68eb50bee180430283410322291c3e981a30b4e157225cc757067a0af45e8965d1ef62534399815528ca016c4aa8a1f0aba01a42ee8ecb09723eaa0aad5a902aa3ede2fb96849f57016c4aa855d0bba0f0ca708391144e2b6a399c94d0e6651a40d1951b0bee56a27bdc40918a31b944b0c1a312c1302e18e802893ef13b47bd485fa2ca3dd415391008d9f2694605822522de13c47bc467fa16a436479d885f21a50dce87d8f6b2292217c8a140558052015416680590cfd0416026803702090a567898a072029016618b83190526016414a905f2b5205542fb951a852b489c1038209050a31dc32a941682ab253419e89152b521edc1b981cb2612055402e4059852a31443dd8bcb031a17dc30286fd26120644148801526fa14a4912805921ae436c8338e970d32009a02cc0590d9e27dc503c69d0ce61adc9ea94368a53281c2944c5197a259746288fb51e76252406290231d2e056c1e1914120bd3146367821913ef45c417a8fea852b3d445e88c510346062c14a8c510346024cac1804d006e559462489f698a3465c6284f519796313c0c6467f8cfe0b344ba954b147237d471d828b089a11443d8865703163c2e9a294269db33fb477c82b91f513b5684e915d1d3b0ae47b94e79840e082400a921c9ac3016436782b91cf119fe077805518560b344378757067a25d451c965d063a38ec2d285af0f6a3584299867f0aba1b0c124820f09a2003400a828d02da195c2f7467f80b214cc2ae849d0d9e19fc73cd17505ea3fb271dc81918ee491a6fad197248e20726b0c0ef059a477c8cb81a31a1928e65e58a388d871b0c86c4a07940e08641128e8899ab26e459b485590aa083a64dd589041e18043558818992f20a45b94c3d8dca068c73c40278ce608c4a4180269643157403f80531641287e7538ed505de3962503d0a11da2085c86b49a5a2c63b3411290d292c338ec81146e592c21b9486d82e52211258687f915f05d243424aac00504121ed4626494d867a557c40f85a500b5252686b9067045e4312399d469122a57ea372c2f305da42d2271c493099b125c2ae4055859a1d54266831900aa138c7f6916901923dea271c31910de1d5402a852f01de0c6c27192a528f5138e27186e5077a1b0c02c82b90d9f429417a8fa88d873cec15c906680b33df417a8ef880ab21bc8ef80930e66015402c852b017e06e492642cd859a287a266c755181a1334077886f063a1b6c36886dd0d8a02dc9198819102e0b1c8b484e3a13e0ae47bb44cd8eaa0c5c26691691ef6138c0648fec89c73dec3aa916922ea303446790d92cee597406982f3134a3b4a266c755181a25244aa896109c600340268059129a1b3c36180b72466068c0488819032216942f784cc929b1d54606967701262534a8882c7093222b42fa8603232e068c0c84961981a1b94b3b8bd12cba221c0f989ff0a8215247d286cf0d860de491995a919a9221e79d80c91f691b9646d84ef25763df47948e431df23cec372888692ab1d544a4916b21aa25540ac82f322b6068c8294955981a59dcb2e44e3981a290404980b9129a1b3c36184e32c9925366069677189254444564949a8f60f3c00a905e91b756fc27784eb1ee922be2288e78910f085c46d4733948202e429581b90b624932204c40921b642d41778fb48813102444382e91fdd102688482f51f810ef664b854119350b1ea288fa5030b152429f8d6082b345ac17a8fe8805300a474e8032805300cc0148159030a1cd43b0855500ee1ce44a64185805200cc0ac87610aaa15642ad8185225e37f4898861d058e48341de912b077e44d4348895505350b1e1638c3d02f630a4aea43bf8f861fe41df8a071ae10efe3e187f91ab90ef690694ea82b300cc0c280290e7a1d2430e80a909aa49dc05f8fc902b21f043c841598e9244b43c8825d019a3ac2019c029030a10243c88dfd006605641df8771077a3d5c14d922d1f923b7439943bd8ee21eac1de884b08ae41cc40a862712c20a6a399c083018a3ac21dfc1c3077e117a0acc0330ec2) (q (ReplayFast.packedGroup 6 0x4c5225ac2f52d8d0b9e17380d3019a3be2027c04f12f105860b0814f0d450b5616a84b48cdb4c5c5e845a7909e087c10e8ed08a7b020c0ae8bd889df52d4a3b86910fa9130673a8f1301a6414a253c5f9254d0efe79d8e9701a643521cbc0391dba301a179c05f08a60baa178c6ab124a0a220fec9c502ab4a94a324105867e50aa02ad28527cd00ce86a910305d245aa014c02911464312014c029042e5a1c84940299d1208547604027806600a40138055047e041418c91ed097214343a692a4820b009c0198055047e00a4082874d0aae055410486550f6a3e4c40c4055804e00cc166805506360c644ba8e7880b30da44744055804e00cc16680290c4e07f402a874d00b20c5c437833d1c7637d479185a50b6616bc04b8906852b189c0c987370bfe05b202cc0290c4e009c166803303fa01542ab8f910e9a016202ac50f0eae21bc57e86a9062e042c10440278066009c02a82bd0052189c082886f0aae14448fe856502321cdc7914055804e00a4313930d00660a5418d831927f619fc8f680bf2d1e14340e1874d0eaa155c04182f100a90a5601380331eca00a4313930d020a1d3414a965d0aae06347d0935e852b102437280bf03463e8a082c1050c4e5354287850d0eae180c3498a9b0325041631394d50eaa095c2878f9d0c02180c26f819327620d1419c87b10ee5009e0148627261a00cc166802706360c649fd80ef10de02fc361850f1db21d343aa855700920bcc6158f9112c204149ef954b052a0a22082c7bb2d8e14a477b805e804f0b340148627261a535401981fd072e155c28786010c0613844378afd101a06440c98293062e009c0828151188e072a1cbc03300520b340fe86271f220e5c3a68059062e03bc36182f3077b28e4b2e42f393860bcc6b08ed523be068c9f3405980b20c721cbc2cd0c4e4c34287860310de2bf40c8819305260c5c01381510105009e2948bd12d4a1eec05f802683fb189ca6a87550e96143c28686010c06137c4378193062e496c01f868503fa5ac2183d67117a10bc60e187d108a21b92172c2e50a9214fc6338d77104a34d2172c20b1a3e1504691405f9292017c8a382152141082e5048829104a356a0fec5852cd107ee7678e43019239620acc15921a9015674b8ed31da23b3472c8ec11d4e19dc3e49060808b01240fd4029805201543a6820b008a0c6c18c80ef03fa45a47bb82a7220631cc4578fe9018a000a0fec31b06321d343a5941f0cfe47b42d381fd077e22bc4e2831901de1cf41de82e508a22ffa0fed1ed099e07f4163c4a7058d07f67d288870fa90116105802900aa507c3a5874d008a271411f943f134a07f400182e79eee03147f441fd899e169c0fe89e7058f458c2558ecc83fb133c2604045841600a402a941f0e961d34173821104aa094c18b80ef058e459c001916921aa3ddc8a280450cda0a9c34e87c92d8e1adc881893d18e61ddc90d8fe903fa14f41aa839706763da2163c31704a60954a0f874b0e9a0bc437d877710de0a3400e82c70e72351a163c17b058e1fbc18384ce85e303bc17892dd0dbe483442f84c18b4e129c4f342f181de0b1c39e84cf13ee027c27780a10a8e58a47a1940f18bd0b9e105802900aa507c3a5874d18160a4c15e82f100720b9c70f916722d2440c86a84c122da0d041a291450316088c5e887ab12a9130634e86e70cda1f0c3fc8727128e252c901895d128a1ad47f4849d24a10b9e17388db0b4e1a4c04f84c123ee1e346f348db8e7a3b744fb45a791b6169c8b249f793fe150469488291ac5169e46d89f685cf020c73382c685cb0b9417342c78e7a0b1a178c9a5099e0bc439e85a722ce000c8b491031eee458433884a911b6022c23845a78b4e3dd40698ecc934b11943498041241a027c2f785cf02324782178c2f11349169e253944685e3133c2d382f113cf34746a488271a990bc625382f122cd129e25284a71da1221e34888638f0e379a178c003044a4352105c02900aa082c18d8319059a1bec146801510c6507c18c80ef059a476c76c86fb051a1ddc3a58c2b06361b0c14a877108464f7c1788ed4852b14a402f9657228109ae2a2854717b5082e0148055059a1bec13586a902fa0c5ca36820b02162e6a135c05500520b3437d941f0e9609ac14a8211062e097c077877723b60a3461586c31db2005400789610092279c29e8c210f5622dc03e429580520154135941f0e961d3461e8bd10e7a1eac3dd8029059a0c744718293052a459c84f90d5140e3dda14ac7bb1d96287c4b0829519b224fc35b869d110d336650f896111023364a1b91811b5a008c4aa4c3d987a09aa277d16f09de3de261ec74d0e96335c166873d18aa221c61e80c9192f3fac10c8fa8987b3ca410c8f7884d70b34a0f874b0a5230f418b826b01de1ddc8ed8c2b0d863b644b0804913ce0ee429ec73d0a7a02c40568e87192e319a61ec74b0a520b34a0f8bd10f561cf4471873d09ce1d344c387390f761d2c37d802705261ddc146817b0fde4efc1ed800f1416469c52392ad11fd009e2948ecb187a459c84f802721a93b2e77c8fb51fd6281c7d44c3d8a52287c61e8cd981923ca261ec02701923cea013ca070d3a009c7214295852a408a50fc0c91ef1279eb2e87bb2d8d2586336867321450bae175901492ab25540ad835e92ab01ec04180850395) (ReplayFast.packedGroup 6 0x35a49d8807f05f5017e006802700be0b0434686f505ca35a49358e3a80bf0034013805f01260b9438f89da80bf017c024c159004e003437a8d69036209a43af80490e3e1c949358819045648ca024c6f51ad206c410883bd01de276c04b909108121a2402487c3183510260d882690ebe1cac2ab82f1114a53720d8c6810811017e013800d03621c7c02f82e5877a0b947a8966085cb1bd49358c772385017e01381b10e4a1c7c00683bd02b21bd46b4926b103218043f5923300be59dc0adc75f09c618da02fcd6917a2017c3a793b102b614bc17241b1804e00344ed809301de009c00683bd02b211d45e581b088eb35a40778027001a0ef40ac86f5051e06c43dd967700be1d7c024872b0aae596417d41b197a2017c18681b10e9e0efe7e480c922590ef61718723003a276a0acc027001a1bd415f81592a960a2a1b7d43b1ad21bd49358c7729fd05660068027287635a415f86f50ea6362c43783bd147238ec29781590b4a16bc93595b305c90a062a38b8a81c31bd4070888280934244335868918360a041b790b922663f2402484b486df0aac23a43139eae033c7bb42f1802a4af216ac6e520710a067ab8f3b18323be2115c6af096e1332109d4a90a46139a106c0d5018e3fa20fcc41f0515073e31385e483633d5c79d82131e5105866e68dfd055636b2070c7e91529036e06d80e1225a223476740e181a6035475840db9eae223472140bb86aa0e62019c0390e1d003600680331ec2003401380330d1a1d3c3608c0d18750116178818a801b009c01980db001a07e40e7803902c21d7c115821104b2117c22b8429136a01140d8894301de55349ed920d01c202ea022c2d5050201140638feb1fde3f040458299041901167be8f3b1e86011477c428185aa42e487691331f920116374804484571d7c01c868d03de1c9438a822b24a206c49ec8076845735a44b1926b0c6e206425b8b2082c300e419e868d0e9e0974a3b8c0d0ba21c5493588190fd648cc9d881610a7a117a0e7c0db001a10d40e78525092e0efc0688ea705320c4a0fcd649136a0b8a0e7c00d004e00cc3a78512829b3c147ba85731efd038601980270d1a0034077822b0ebe1caca1a86e301c224f448d81cf0532053488441cf9efa0536792873081c3038414c91092202441487d8f250ce20dba070cf7d1eea3de4792940f0dcd02ee11590b921da44cc7ab912f223244ac0e7808b0dd23c943e484610ce2053435b80e10386013449e876326aa486c901855303f20a0405d835106aa0f1400d8331222d14962d392e31d2e034485c451398123ac47ab80d32259125e7be8f3b1e8637bc72143bf8a2642e206dc7330a520034013803310be59841df875f01b606c634687250e2a49ac31b88190a4a48cc249855c81b7003401380330a521ccc42f83bf0ebe14d4b3080a504221a3424b8061007201348d180db0aae189ca6e81b126a9036e077822b0e561b8c37986f11416558c156869f061e27cc05093f51a82036c69e469fa17244cc897869f2d76077a24bc85f001a009c01985290e66598434683bf12c609b424b80ee877f084412e874f1812144c1df485f804e0034391931701de30b411589b08e6700346b4885e8a53009c0198529001a598442f80270d1a14a4b30896317a21ccc38a926b103218142fb93090322043445347338d1a03bc0f7830d007242e47588f570b4e034c3a7912c8a531c4439193fd262d08ae11587330532228a24bc3b7114e40b205cc52b102e125c9bd400d804e14a4013803305861a340f7803d11b623a4006800f0172241e0dc818a91d322bc01348db804e00cc3a98edf03f522be161831c8a530c6c7bd8528806700cc44248a3a16a0b7488448879a4614dc69a485f804e0b54171965c8c6f49ac31b47278aba01f44788053282e3132289d0ed226637bc7584409a4d61c9a048ca1b0d5d00ce019802706361d4c20485132ce206340d180910bee0642289cc510a51102601980270ea630343a8831b0812144c294cd8b2cb9144e1dc87ab2ce626643ed4033806622121bcd0a11ef20a7c88242f3a82a4272019c033063203bc013875305e63dec5d48f2d0a8e15242a08ba31742144c5d24307ad863c4a179c885004e00cc3a882f2806700cc44242eba4d619b2171cc2d262d08ae85c90ed05d244ca0add12d16da435202fc22b217250848974033804e056c019805f1b160c1c17181a31f6e063202fc0270ea2056c294805f2a520bac0d19309103900ce01387530ea20de40198cd7173d0de60ad8027063a1c7c39283790a2f2f3c2a38bc886f3009c3a98c0d0ea20bac0d1896285e3064c0ba81ca82b71024013815b1b1648920adc0270ea61d441788cd702b6145c64b8fb482b7009c3a8875319ae056c6508d8b0a5e30e4b2e415b90be017c294882705d6056c18e941301060de4652485f990e320c4f183791901216e4ae86b685e3436c8b8821921490b9e1788e3a85af395481c423985ae312a11bc237225e446411c8eb0845308a48438eb1046244ba0fdc2e703f5210601c80510706598c03f470fa87a216a385c7b7259119169498841041d149e38586450e1d0bee17d8526909f16cc5194727aa422062373c6710d6d1b960638f988dbf01ac73a46c3903258f493545158a2a40e235ac5b306bd1a7688194251eed1a1649e83552436)))) (q (q (ReplayFast.packedGroup 6 0x16cc71d440982421e9c97843cf8e7a0e9c40b8c7686e710540b980ad06e633321dec41719610e9e39e891d24810e466b1954d1a950dee2d0816d248e472a11cc2391a4d0dce9709610847308e456e437186f64a921b3c7771be9037e058853b071a123c433886d116a4a4442b815b278a0b7406f435b904a2bc2089c82516e103fe08992530fa9009601280fe85df02bcacf885301424e52175c4d911ad0b9636e91ae85c7028427c42d7891a171c31781230f4e0dc437c42d58b8e02bc49942c7832a266215fcae9104a2b9a128c82514e1092608f840f2049090654b8b768473351469c842516c508de2ac84d484574a44b5341498c260522114d44b023502060288080841b02b47ca41fd82e633ba0fdc13907220e2466341cda0763c540688e76837b39cc45f8f1082ff476c9e7415d80d62da20adc7a725f5055627089d6829739c481e84a92081052630a81ae81ef033c06a8e3881a7034c77a4095872228aa02ec411231d01260248e6080b30bbc17a8e908093393c10c8e4c807701a40368ae68067579c5434027804e3d240668ef2804f03140698fc2801b009c00680330076012412489c5011e51943568753122a02fcafd80950a55012600680330076233c013804900ba1d1c3a98c0d01ee48d4a3486550cba052402c82ea8293003401d803301ee48d401394690ea61d1c0c689150c021cec05f40f7804e00ec3a3875302960174024803328760c5c07781492cba556479680d301ed052601d831701de009c3a38049006650ec18381a32ce1016602c894c81ef396c2608f4303460bb4179405d8066009c01d800d0e8e1d4c18d8c0d246a51a432a876c80930034019803b004e012411f88ae809308fc91a86ad0cba1a3416181ef001e50fc02b80490e561d4c93180bc809308fc16184b9073a48d4355868d03de00f400791ed119e015c24b87530e421b3c05e84cf2ae204cc0de873b0bc217ec02e403b801a00cc01380490076052407b923528d250fc19e8840829348d4a34943f00ae05249be81550456113c1d38367110a05fc04191c315da12420aac039070654cc2e8815d0e124c2a01dc00d00660124a1f805702aa48d41e786ab02b608a401d866c82b700340198049287e015c1e792350d5651a40aa894d06d208dc75a866c82ab00340198049287e4a94a34414988be0d6c22d4049801a00cc01380490486093411580f6809300340198027009203dc024800d0066009c44291c30292284207bc88514ea1c7c47682e48093009c3468049001a00cc02b814b01ee598428982d712c61d140d38529032a197420440f78296009c006803304820914346805708be115c4a1873d0ebe153ca9f820f0cba03da0a5c00d0066015c013814b0fc60b8cad48661041d052e404873d25f202fa024c027001a00cc024824d00ae052c2d28243110a470c94e8a1080930ee4024414b8f1e2152024c6db0d3e01240134137858e083207bc1e10e5501263a280da80771eac0c68c77189e2212019c00d004e07ec0288475006609244e28edf011e03dca3283cf1ad219543568049063a1d4c15f803b05d6597425a8373129a08bc1b48d6680774a4c041803b00f501260fd800d006609240fe403388ea07ec0068049011e519435486ad026e00ccb2e8239067a417c8a0823b2cb100ce00681fb0092023c35586a900a20f3ca3292930066450482f8884826f00340fd8049011e1aa40aa404988ea07ec006802704a201246b4875f077a04dcb2e8239029625d44c9852e8297009c37a833d04a21d7c6b4824d0486084402892ab1936318c34b86ad0d56258c2948e3b05261c942ae849d098a12f42da815b034a0b547ab413783f60034126845f08ae0944024875f0486014401388850dea0cf4a9f953708524aac63182e705221ab43558725001e006c0a58b91026e1c9a0adc53d140a19c435c893f1102056c0e68542877b07ec0068243110a009c00681fb009235a4028824d04a21914b3986f50a4648f417883bc809301240134137826e13145464475801a07ec2928249138a11d2292c00d03f614942d3808e8a4b009c29280270e4607ec006824302fa22120fdc02705f61d4c0fd44cd8caa1332372d54513f91b8e0bd83ee8d3f3ad4137466ba35a4b222f2c4511d25169e35484748a87031c7d4453d9ef2031c7f5452f8e3e1c54294c1951ad514966b482e28a4759cc91e88b689c70e5c69644cd8cba1caa25ad0a51f520bbc83b4497a91e300223ac70b262d0a7e7e0829f1f511026ad4820e877b31dc1484397910e150c29c8d1e8627208c69241598b4616bca16400d801a1cf40138747062605644428c55077901263a2804882b30c4c013800d0e8a261c39e87430e8e1bbc34680391bce49ac4b18569077a02fc4a18429081207bc1cb872302b11026013800d0e8a261c3468963077a1cf44a186ef24d6238c3a381e117f10efe29d85471a690ef600680270e8a1d1c0244313804e00343a2874701b505660ac8bd0851715a43f58de884d32b641c68cc484572764442420da2ce3b3c25491608077176c01d84ca82b73ca40e68f748093012410683be82b3223c81c405f8c4e565a024c3131df10036006802700be552c8e18027001a1bd402f954b05160b040248027001a1bd402f954b02b20a2c38f8d690522003c00a926b103248cc3f5872502b6) (q (ReplayFast.packedGroup 6 0xed40a14145823e14ecacf95c510ce16340a241438702050c19a81c3038e14545c18b031b02047c084888f1ae1145619a8143026214540e18a7100d2071c5c0831905961cc45b889972c962d1c49892a510b22cdc39e83a516ed14560e381c30422002c68c8b0113da22bc714891e866b050c1088319052610d419a882b0e46145219ac3192aa6050c1088381052610d42f48b470a2a0ecc53886510242100c5b888d1111e0cd22f4c31908b61014aa98143042204c41c085e902e6066c387472392fe232c201470f82e60c64aa9838107661c8a2f4ccbf114a31f219ac9211059050e19a8143038e113c0e1838105961e242f4870f14de2dbc1ce88ce8e1f1c3c2f4c3190262293c2f4470f82e60e041ce870e8f13071c22783190262208c3c489b70bd11e2622781c7042205cc3c489ed033602940578e29082a23c49528cde8f13113c0e3839d109117a60f689628597113c18c81310f3e1c94165896315fa1ca20a1c33507660c643288381073a08440a185e9168a29bc5b78b3500d2265c1848b7f0c3a4e7475e80bf1b4a394a2f4c21102e617a430e939d241218f475e80bf2c6e00ec2db8e531f621e222f4c2110e1e17a457f470f8422224c4678aaf157e1c3c2c78518919f4e7c44748a3aa9a2bd2449ccdb15e2220464e414388b6101410888231146233c0a1423d981e25c4449823c82872d0c5368b33024201a42e581f302b622ec04391830285228e411845b080a08440b9819b1146233e30e939d1d7a230605f893a8337047c61283eb0335228e55e8aad0246466c05693ca8f130c24557465183161c9419f82ce8a2b003430e939d1d7a02fc28a4421a33602b4ad04335863204c41c083b3073a0cd40e3844f084207b43284421919e236a19ac21111ae230419a8d172412228a19ac8c1066a2d440349209184e307c5a58b4d169e1acc3bc8788866b230410884210c3a4e7475e80bf00d2392c19a95e291832b3c566861d273a48246138c1f15922b1461f88c091af208c46b8b53197a220463d48db959e002c53048a3984e307c75e80691146344a46bcacf14c22acc3d381b31545233e4118b53023e04244478d0a91832b1c24686b32a0e2b2a45fc58f036510862108c78915f04849778d189147340c6f18d0a911b22345a1841718d9223620a89c68e472b0458187a70e45221e0e2858f23091dbe3fe8eec88430844566842116a1194650989628bd3108465641318d3617a4098442180d20cd618480ad1ce2228c7ca414f815e0b5a098c3b5066a48c421083b1026206e492694f50ca2534c443951d0cb6199c4e58a03133a293c4d880fd0f4607cc0a780691d41187e2df8578866b108c1ce8335250a19441d883370c3e2c4c5d48bf513962ecc20c800d0ff61ff48bc871f12c5187e19a928507620ccc31186270bee187c446875b103a16942d782cf0e8624d4591876f0e8a132a19ac4230669228e8a09582866b05ec3f794d90eb6207419a85ab28561cf4aea48498386114c5428aad14da228c55e46518ca22122443c1b9084203b448348498216221c45788bf10922d1a447c60d111d212642a85c508461dc4424800b111a116a45fc8af110e05ec1d894d9111a0cd4a1588bf162e265c5b848bf8ee2108c2e288490016116a457c887115e2b040e18de4915f221ca6c842307620e047c187a5066a50cc5588a89036629c2452c7a70365228e0f98419061202b485d94691f95221e1da88868583439c160906e910f221c446c4530bc5221e443888d07622c14307817b0702536419a942b10464e7c66d888f8a8e5342446c3b1110e1714aa78823111a2eac58a81091651223644383b102f6553c411844f0fde536430f8337066a50ac00687fb111a07cc18490c0911b265c64e45e38bc65362443c3b302f6536419a942b110e208c55f4887a9b20cdc21183b31f0616948fb84a3104629bc557851915e122062e2886d8ac60fac0e2485f97022c042b183eb134d215623f95ec909333b465888418a3235c23eec927125622d4435815b091e07c40f980610fba2c5a40bc97d18e11f761d895188d6b1ad40b4478f98f6342c28c8cbc8edb1cf45bb47638e5a4eba11ec38b061207cc11e47338612323a398c9bb0a9215045b5954d16ed1c9e18c953e8e472ac4560918515111c3e5578a87230a2afa385d6072342287237cc06d07491bc61808a5a8dcf15249bf46d5915a0d6490246cf8cbe2cbca1346b98aa6133a23bc7251dce11dc3c687a10c022bf46f386c28d5b042c0f688448d570d34adc834a83db195c0f686a98e3e530224bd46d28f61d620bfc547092d04f609e817f064910a6b19842885df14ec1774269ac3609a234fc21d109119b6aba87dc82b70e340ad41fb871e07ea322c29313090e0e12183828bc70cd40c545d1a6662c9223cd4d508f10dd61ba947a8b8f0a9c2f145a79452027a023c235008d150e10f88c08a7b244c900908c826351a41038131251d14be3f18353264d14a62a08d288a4b045498342c7936a0b1a25cc3b90f2e1b52163c7ab077212e492c86db2b921e5c9878963102a0b1a21bc385086d12e636d84b88a4725044da896c8a2716e4a3044f9922a50fc05544bd8eee28e21e7c4dd079d12e61cf9259261e1e1c3cb89b51bce0b1c0c644b588624ac224bc60d0142296a23ac5490a8e3472214c77717ba) (ReplayFast.packedGroup 6 0x343fe87fb07b24c4417082650b8a2c2c74d8b1112a61c2c36b892903062c32170c12104220e244478069010612841708b6487b317142c28771065e0f641758109082a0b7c5d38ba10e162e8a20ac5630a32473c49382df12a62f521ecc1210b8a0e240e288810942219c9c28c74865f1eac09888b685c31c9476342dfaa5a04c4132c31503c20044a8281150db625ca008c017002201f4132415d8c1e54b42c2813111ba1eac00687fb02ba29ac2dc88b714ca15244a9870b1d1a24a4533818381f21afc392942b0aea11ac51a415d8f561dc4098812302ba2aac55188b702e6105426d8aa682bb04c420c8563239e249c4a9931115c616e4a21851915c2581456f4143821255a2079cc6b1682551c65c40c38186534ca96815d0186188c098800d030603cc68b8a4f19d2360457f8b7f195a05cc93e87e10ffe21dc435811905be35b49078a0f0f1a1e846ba873f02862fcc1c4888682870464098831503c2541400b801113e2099464d807d04ce0b8425d919881e7030c0c1815d2a5a04640798b83160617143c48109031503ce0618183001a54b40ae860f0fee050c2e280f3168a32f4637897d05d6042466d40f3aa5a030c0ae81830c1e00343fb81430ffa0464098832f063219440798b14865f0574a9680c30306183c00687f702860bac2e281190262188c18c89b503da0cbc93e8877239e21ac49392c70a6a0ecc907878d1bce1d743af87150362018c17f8be2876720b4a15432f821214520a1cabf133e29bc40b8acf239e105418c892712a62b9c451847702850b7e08c8ce928560b7c0bb8d592a0a17240f081c517e5060e08c81310c4615940bd94d90fde108cab5962b2a8a0cbc196849f050a483caea81830f42505ca97415d8186534c0ae43918232062a0aec0c32a5a04c41c8815d16862af418c953718da32ec05689ed17660464079415d8722030ca968131001a05741c683b317021fec18c9537023203cc5998b13047a1ccc2e78b6687670574090838d026200343d383910186046418c9537136a17a41b5887710d622e42478c2506c20c7c1a381e117ea2f0474187f702e6553416f86a917cd05760988391018654b45368aad063254dc566811908422a14079c1e1068e541400b801101e605741324391818654b41c8873105d50e4609883b3104600342e18293086a20e41c6839113762cdc5aa831905d6104c22b87dd0806018c4688b7110861c94b0284770a4e4e6c7b789430106448c59380c71cc50e4600582ea82bb1c8c03e40c3aa5a128c09888dd01860f640ae8b45157e31bc18c95692a6e042465e897d19b5057609888dd01860f64a9684a302ba2e0c5818cb1110214645fb8d71021255fa0aec13111ba54b406193ab07b2575c00687fd0ff616241c88b7b063254dc0f68651162a078436794f1255603e436e815d0dad194632889970712448c3928b6e872304c446e80c307b254b42c482eb2bae128c18c9537136a04243c7927d239e249c319806312a615041c8458989462bec5378aaf08321464a218af12c0a2bd2061c1312a5a030c18c95692a6e1fcc0f684050e6233ac6728b43157a31b465d811f06d602b44f688750b122eca398c823044b002c5a340c3826254b42518731108e08945c08caf10be158c07c887710d6123c0e2806101862fd2112d52d0e62211c090838d0262003425187ff0ffa1fec1d985e905d60c640f6822516f22ccc3bf80f929e20784589830900d207cc7579465216d089609889b5063207b43f98121071a1e9c1b5887510ee1afc48c886b117252644d3848f02b60d8435880f900c2089418f9419011a0d2c5f693df0cbe198c3b387eb0aea3a0c056964d103211ac26789430e8a3f82423c131160229b457c8aad02460c64a9b81ed083202b4566819f084221d454285898d7e07842c492808e6354b4411883907660bac0058b7d166e2d5418c873108261f744174839904604c4538800b2ad10f66a968aff09462dfc6c08d7b0c2633a40988cad0832158c43a8877118e1afc43581c517e60c540f08839063e0ecc68b83d904e20b121b5d47906d6067a416c725094d030e0619418902f2afc2b18aae8f3f2d1c65f881719b91e266b88b831a3625f465847238aca1b742e78267125a4f82387c847052119461848b348bd322345a8888d18f2106465d458981f253c21d9c1311a0d0bae18c82ea86d731e40568b50866b1e9c54542eb8262117a165d56d069105264f2815a82871624578413182625acc9b68343232104c618c836b076a0ec40a48143063204c41c08bf7178a2c5c1d9839d151258245db85cb24fa21dc8e7886b124e499c5ef898317ea002c031865117c905260a183b307620c6409883810596071c30e939d2412309c75e96952d2e549c20280bf02922c3c5858e9b161a2c4458380b108da39720a4c33502e61f840a482eb023e51e443b886b24ce2f545078bd685d729fc5408a7d05d62a0a19aca79177a27ac5dd42cb87620cd41d883b3073a0c64098838116361f840b985e917662fcc4e58a850246105493e85cb001a21dc2bd886b01f2499c5ed954d17ce1aa4165818a8d532f843ff8a0e8bd30e741d983b10bd20b2c0058be3150e2ed49bb964a8bd305cc1d983b1063219444118be3150e2eac0568a9c83cb195c0f286a88a2b002c46d85c50f1d0cd64b58b148287))) (q (ReplayFast.packedGroup 6 0x136e71e8f1f04423c9a234c209099a125a233c2b705763c9a232d1d905990f5e0099343230d0eee22f8011062e03ba1afd55b16010d6684182b51e9d0c5e17194ff060d0b8e1eb8d0c81fb43cc7a582af220901fe3a982cc80fb047caca813110ee112496940778c3a06ec9e3401f802649ea00ec7e9248d006615a907e802701f407e801300fe295a009c9ab00fe03f403e807700261994333801f08ce007432d80192cc2294400880ef2482379c2e184db147e1cac6b4954b0c1a028405294810de20a6a07ec07d00ee004c3328667003e119c00e865b00321fd407e88231356598400880ef2482379c51d872b2a9602843828a1329020b8a07ec7f501fa0044077807d00ee004c3328667003e119c00e865b003249046f38a3d0e56552c050870529022854171cf4d04e626c207ec0fd00fa24e4b3040fd935601fc03e80fd2cc10b3e0db944081fb0044077866700fa196c03f87a300ee119400984690cca007c00e801901fa0b8c52b8a4d09de255c6f3872b147e28c4aa580a108da52047c282cf05350b8e00880ef00fe01f403b846508d21994233865b1046292c4ab9241145e28f439580a11f0d03f603f807d00ee11a42338a4f1492294407e89572482261c5168a3b0a6a0b8a13dc17503764b0a0fbc40503ee26a203fd4bb136901f603b846724820eec1ac827b06be28842718a2d00fe004c00c807d00ee199c32d83171632379c3f78d692ce2284c45383f50dbd0c5e271835906be28b451d8545077601ac03f8013003201f4232865b14a226cca52846d1db6563446981ef062e03ba1afc35f00ed0d6628a860f0c6201fc00c84e3077609ec33386610cb6261c6f385351ad259c40528f51080a229c96389271262473c42c9595104e26b450c928308c626c410783588a2b13bc1dd85c50c62138c13d807f0cce196c28a8a25151e28fc26d8de700c635a449880a510b258044d84515a72601da277c07708ce4902271c07708ca32621ddc07f00ee0eec9c989a0877701fc13d899100ee310c1afc61d0c750c5e00e853d0ea6149a13dc27b037226d2167c755130d09ee77289b480ff51040db807e83c3111c006407fa962199c00f807f294a0cc4271407f8a5a13bc08685890776177c03b84650026006467181e1062e1d5403f851483c301dc2ef846519c6004c00c82cf03c201fcb5085b307760d7c3a4827b1ad116261dd801d0e8a1d3c6b495830a2913be08683bb08ca01dc23484ef0c4e153c28544ef8cca196c39584ef0a4f199400e828d059913be32d86650e56004c32d81ef0db6199400e828d053613bc28ac5df0d69138e1dd810d0f260d2a26dca510a8e28fa26bccf519de11b4678410f821e188c9f544bb8fde05ec23e87d707e1127e92c8bcb0972218a247c1b725b104f60dd842f02790f3e2a783ce88ef11dc39e8cd488ef11dc058876c88ef1cf44dc441599ee562c5af4403821e53e213bcdc3215a09dc74543eb8dce138a1ecc3d91de20aec7d743d9856e0ad477e43d787ae0adc15a8f1887af3c1c15d901a86d70a5c77f85731e8d0cbe15782a3200e15cc877422f9e423d041178f4a86333c3478982a91e0d0c5643783e5237504462e98110860f5b0ca028306822304444bd42eb8bea5832170c719059d0b7e32b8290858b021c54c42659d323a6a008d413002106864ef87c313b9060e88c87c9225d057633b8652828f002c52c4143a7e20b3a098d1d12b29004600881310e4d004609889a3002103ce1f5814681871fec006406f917e1462008c0c302621dc446e952d01e601bc5a18a03157a32ec63684ad023e02b443b886b065e333c035814701f20c640f68b1d02862ecc0f080112a09050e108830901060684729406f81861dc409888dd01e617a4a96858500de2e045808d7d024616fc1b5887710d607145fa832f062a07846ad8011030501be3b8813111ba54b42c287ab02862de459989b714da184c090815d16ce01ac0378b1305d60c540f084b90022541407c8189022a1b5c16289730eea2bf43649427051630ea0aec9b716661eac2ed884b2b56148458980bf16e60e240f980b11f65050e3b8813111ba17a4a9685850246050c1b5887510ee231c35f886b117205741978265062a0784008950501f2051c1628d011aaa09c43f081730b7e184c2bc87fb07ad09963b8813117b6020c7418bed13962ea400680ad063207b458e81a10ffa1fec7318a1d0e4a2f820d0c0bf28d21cf4b3b899882bb0e240e2858f0b7e21cc653406f84220e2403781f301063a54913946d28d23a920a1c1230c5e1dc409888dd0bd254b42c287ab159a2ab457c87e102e602b42b086130342278443a84d70d7e00343fd931115ca4e9c50e88a10aea2bbc07c846b0c4e4c242888b910a1503ce06187712a5a04c446e815d01e62b045a385c502861e7a079c15d01861dc4a968585026223743d580f31682297c596800d0ffa1fec18c88b7167a0b7c035870b1612020c59f83090e4a3ae2079c60f0ee254b42c2813111ba1eac13285c5001a1fec4349569116e101408483d90c66249c8e780f328f20b821ecc5470a92332a170ccb50e1632da132c77115762acc4c68aa1082e12b4a2191cf1572249cad58953156d057606187bb052610d40ae800d08062344490882a83071e14a82415d81861dc4a96858502622374307815d0242) (q (ReplayFast.packedGroup 6 0x65c26f89511392186493b95f904721564990810b0ace05546958d0923fa0b822b3c1972bf2217c08580bf1d0e159c7e088a104e633cc2128cee9143320c2128c7e89bf49742ea85cd0b4a309c4e48559118e228461981550766180426f850d007e502c8fe9669059a1d5c148810b10360f0c9058348918f49742e685d50b42309c30c8559063a1e5449288c712252506afc80be92732eec5ef83f5178d24ce3b39344925b2a2458b842517d524963c7850d0a1623a430195448edf394453d47278ace08e41f98b551a362b4468884251a09159e1fc83f719e633e45a48cef084a2b0a287cddf1bc220046ec40f78bfa17ec39385671c41033e41c86190ab2143c457925d0baa17343ca40cd932a1fec3b740c9856e3cd2063c0c701923bbc06a8f948193033ca014003819a000c07b80c8841b163c3f840c98192394a0f1c1e30f05034e185820c819b03340694021822a041c01049218c3a071c9ce431992420c641578e6a92430c6481c82b52021247e0838115003d193e362936884ff0cc41a64007a40625941908323000e193c13f40f781ee2e1c00147279c66181a07bcb8701ed1a863508726923b33e467b800b1691246e55a810b158523b659d810b169114168e7892710f249b451b858d267113968c9905e8923560c05f84e509220bc20d4c4ed035112962968c7681af12a42528ec28193033c0648e40819b033447640d39df6035c06941b18e8606c227ec50509f9031e81f8f17018e3e7a47fc73d122923c62dc858b18c123b65c38efb018a3d72474c68d03de30ca232c6330eb10c96425832485270a4c232401d85260072234c29308d114f61498e5e89770a4c25d4143852614f2077c14301dd0c5614983148027004c077413d852604f2170c2e101dd0b2e16580ee91bb58b407741e583ca03ba46dce2d01dd0ece1d980ee91af4edc07742c1858203ba008c01101dd1aae35580ee899b0a4c26641ed83da03ba25ec29309791ab635680ee86f70a4c1bd436785260d9a214c293085105560aa80ee91ab0a4c8fd48138526204a469c2931be9038614980e091a30a4c71d41f9852607e2467c29328e90a56149829491970a4c5fd42e785260b9a0bec29302f9231e1498f2285070a0c07748bf9bd603ba45ece3101dd05960b280ee915f0a4c4ed48a38526315a450c9d701dd224e1498be8911b0a4c54a4887852657fa264c4c901dd220e149920087ab0f540774881852629d2437c29329691176149845c90d32c7c0774863a82603ba3ebc2930fad217e149897490970a4cb19484985265572423c293248d2116b0280ee90870a4c8ef4839852621ba394c72901dd20b646a80ee902f0a4c8e447f38526220a3f4c29328ed1f9e14992188eef0a4c3bb47dd8526476a3d0c29323b11e7e14993fc8f1f0a4c8f6478b8526478a271c4e301dd0b0e16180ee83c7078c07742bd857a03ba142c28501dd07be14981ee863b0a4c18e428985260a2238ac71501dd1cae149872a851f0a4c147428d85260a3238fc71f01dd05b6149816c8b7f59cc3c985bf23c91e267c787c31f191db656783f7160519ae6c083f71a2d0cbe0088bf883a700ec00880ef211a244c37a8a9280cb3c341588f188077004401d869103de003c19d834501de062c8e995cd038e480400680650bca051e04e8f53052e3cfa04ec2af054643a2032c01100761e4c1a2818b266a1a440f795cd2866071c3b6878528ea003400791d32402008c19780ef03a60f2c2f2836b028e266c5428065061a43ac8038f3d004a039404e931c828f004401d869128ea0d140c581c7001a07bc00791d32b9a4804077832f0f2650cc3b693350f0a0f2c2f2836b0cd63cf47a08233028e2a1a335c01100761a44a3a83450316071c00681ef001e474cae6920101de0cbc3c994330eda4cd43c283cb0bca0dac15790eb200e009442e8dc90cd642ca3c2c8db15991db6008803b0d2251d41a2818b038e00340f7800f23a65734900832f01de179439fc73f06d70dac15782971c7d1cfe3b682af05461cfa3b6cc15052e3d0409d8efe8e7f43ac09d90068e673d7c15190f286d739041518ea280770044324868d03de00f4b1f4033807600ca197c33f068258fa0a6c2ad065e543c0a68299201215cc880432f865e0dac4df45b18b4616c42d78c888e6300448ec954a8e4f1bec116401380264e5a05ac01301691c960098c408d5b004c3564229802608a20d8c013036118de00986368173004c05c41cf8026073a361c0130d85065600981948e47004c4cc40b7802602da08dc01302350b6e00982da8e33004c61d428380260a0a38bc0131a8d059600981648e17004c47f46f18026211236fc0130f151b5e009923c8da7004c4b143d580260f52367c01311791b2600986d28d6b004cb5546a980265a2a334c0132ced199e009967e81db004c076466580265932330c01327610eae00983aa8cb7004caa8465380265762328c0132a7118ee009954c8c67004ca90412f802604ba318c01327b518be00993128beb004c61645df80261cfa2dfc0130fcd16ce0098b1c8b1f004c8d34589802646d2296c01324d5149e00992328a2b004c4a744ef8026468a271c0130e2d08b600986688043004c01042178576426483682211d1d085615b82171d8e085474f4217845a085c86644db89b60adc724822d1edd) (ReplayFast.packedGroup 6 0x9fc1a7479d860a532a154cda7055236822c8c5910f8a1f2485847958f2a391415a82af21091e567aa8f6b05523c9a3c9c34907b6509a3c1c011076207ba1acc35905460a747994727ab8e33aa37ccbf507ee2f0213fc39d04fd0c1e183801089bf137c7b546cfa1523e0415a915c895745241538f6a81af12ac06b91508c7f2ffc008461b8c3a4b0c9f381790511186634686178b0207ba2f6c10d2b35176670a82231bbd160601e818a854321243034217842e0a822a5cf8b0546443a14fc29f08d114ae346803d03dd119e22982e286f3207c40e85a5111100661bc80190546119a27ad0751e820ad487d44899c4636d415a8dce88d33bcc778829d1df1107e008841f0f920de220fc011083e13d2233c29d1e5d107e00882b50546530a1bdc8d306ce206c3d085ab122d0bde41c83e3042905160e3814508be225c008861d26761d543a993e703160c0c1bd834505ed0c0e233854a85ef0bdc132c52b05760a8c88941458912071c60f83b12412070449094db26763af40a288c10eaa1d4c20f80bf0c9224b4098806d0d6639820a2c1c7183e0ec475e933b29b6187449081c109120e0490480cf00220c0c20f845b080a0994066874f08d20fdc9f3814488d33b443e18ed684cb0044ac08779017e1f4413283051fa5107e3a980bf019a1f4431f95810ef23fc43fe90028607071c99d88970b4a0c0c226928a8607071c9048c1f07620704a6d845b091246c41818b85083e32545ef8ae916d621b46694303838e116c202889729b6187449081c109120ec41c09209019e00440a291d72aa60dec64a8bdf08d20c0c669414596962b1467e8bbb19fe01a40a24489838e00441a0861d2676176424485810ea640b22c0ce850b01176644b85a5038e307c30e80cf06821eec008956309b616041a195fd0c0a05e414795610145136e29e955680ff01fc44244898912262c30d80cf09b6139c3c8828d1006025c8dd45bf8dea1a3439545679e823d5414b8f6a8307060c2acc559055e0a8c39987c921d5060e0c18ded0532304488245598ab23d5414b8f408ab314343e48555852e3d7a233cc2b0f92119c7b782b52131152e615940f0f923992295c52b1e820a947b7452b8a1a0a943e48f8c8a1b1f247a544f58f923cbc14e8f4a89bf3d0414e8f2689b7186c00888931522243c07042f7a2e6451c3e1914c842b20e442382f7051100a610a8028803300647a544d5ac3a155405f428d8dea0a321ecc3d91db1085e10b82a5053a42a210bd079056e443210ac4db042a085a00ec629003a2032149c80b052619220accb190c021cf46e8852b02b202e225dc4d90a7210440598505033e2aa42cd926e888b111400640918f5a024218ac3e70629079668481e48897342446d44378a7e1be20a7c53f029d102640982bc82fb217c0be4403905238d21ccd401014507e60fc801086e3188c201428d851a004219bc7930c92152c2df41659a120592163c49f058d0c3e213837085171ec414542e7a65e326a05cc0b9016d05f60be82e685c3573c04f879085af2444500891111fa242c948846d0c2213d40628d5e85ab02cc6e0959485271f943674249826220ca11bc5f7183903be30b949b1b2a483484680ee83f7041c05a4095812a289c51581fb15b507d6462839883772cdc6528c95084a2ac2098c13119a9055604180bf1d0e1dbc72540cf8c3227242ac89512bf249dc92e93210b4216942ec8155037608dc26f82e1019e20940fa8b37192a109465241f5826207d4124805d16d614fc5bb424987260c3c21a806b16d6047c208959510ee473c45c88d908961c9c08584bb0bda550a0fac393017e0c3c21a8fdd1f9a3fa412982610e4e3eb47fe8f8309761f5c14e87c3066e4442098c9b92915033e0aa85590c3249dc990925d0bb208dc26f82e1061e57e40dd89c912a236940678b831aba32c46bc841100d614fc09840cfabf2156492e82370bb2055426f89c91b4a02fc30c927726420b840dd83f9019e3fa47e081f5194614fc64941f5861e09cc0fa8d5116d2340c085843719a107d629f8d0f16ea042c1248ce0837749742ec855926424e4430c927703760a4c0fa8155086a49742ec861924ee57e44e4855912a202fc16b882514e22ba457b82d50a7e2b047f4810b0e4d0b5e534879d14b907d60aa925d0bb21564990861924ee57e44e4895109be2bd45738b030a7e13541708a6f07f202bc05f8fe882ab49742ec85a5139225440aa81f515b62c0c008875b03822b3c5378811155d07d692e85d90ab24c8430c927703ea0a4e17084de83eb055430c92771392309c69295f91a6e14fc92e85a50ab213545b08941015e07d47f48853185e0abcb5a415582aa49742ec85592642186493b95f912a2309c26f84d515ae2b4c56e82e114c602bc29f82d7123620445524155a4ba17642ac93210c3249dcafc895102aa309c26f84d505c22d5c5b18b5d16b615844a08e870a7e3fa420483f711d905569c881c7032e49742ec85a50ab24c8430c927709be055417085670a1a1e5414989fd007e064c984817b2b910a4e30084ff05262062286c5670ab2186493b932124ba176426f82e10b4a1434285860110321d1c41c93048acf156430c92772642065c92e85d909be0b840aa85a523fa142c300860310725724a2d83f085c330cc6958d0923fa1e0a0aad25d0bb2))))) (q (q (q (ReplayFast.packedGroup 6 0x1a1c22e40ed8e120cfc70a83391c16377c1aa85ab0b5a0df41a285a90b4213443ec868f1c6609542ec8bb480a71c241a285fd0be6203c00f8339067e010c2d585ad1b6e36b46d48dab1b5e36d40818801000223d41be8da306aa337447984eb19da36c43e387551b65007e384801f0a56011e0af8dad1b6a0ac46d3401f8b561684384833f068a05742d484cb09a2011c000803d0ad6559c121801f00a6057c076843882bf057c35d8dfc82bf0abc15d8e0082bb011c00085690d0e1a8419e4103854a0a8c6da4101805e13c42e38a4481db1d1435740e581c613c471788011c39038e6d688011b6d02ee045815c813b011c00040539b6e36bc6d58da71b4636cc6cf867b0f8e150a023c0471b5a0a5c6d3404785460a646fe40438aae17ec2f9850a8033006405f8043053e36946f687c91cd1010e05f80430f92369423482a3045d010e26f82a309e900ae5438bf302122c52012c02b002200943f987472a9500ae0128011008618a4015828d002a003c28a8345170a1fca01cc2a902c100ae012802b00860a34007957d0022003437a88cb0f2a070c3fa8435008e0f141ff88cd12ba00e484887c903a6084435e8b8c8073011c02180110c52009414680990dea232c01c81870e360eac36281d2808700ac01286f5002214f4395868d0d12115c0fc879280570ec4021802b0c52011c1a18894808f00943f980108057009400887f3002200ac023844f0631011e02980110056009437a872b0d12306c3408043013a02ec0e381c30186011a05dc01100560c6204ec1b901d9014e14680248087004401580250dea062ca198907038e003401c853d0e561a043448c1b0ff6010c39880478126450446a893517ca2eb458b80a10f39010e0088883003609fa01cd3090c5257340c985ff110d00ae01286f500221a3401d872a804b06a4442809d068206a4442809d00220d1419d8103028e00e40158eff1e7a062c0e3890728661a3421a85670086233c1b5873f004a08cc5428a59107e002c461839a808706a444280110d1a010c37786530e55010e0d48885013a00441a2833b0206051c01c802b03ce08442b38f3d28661a341ab80430a2a18a431185ef0a7a1e8c40187bb0db6155434c86710d6e057c49e873f24360e0c12787e4808700ac0d48885013a00441a2833b0206051c01c818b038e0d5c44283451dfe159c0728f3d26121a3402184cd0a7a1cac029836b0e7e009442e883f02d6230c3f28047048a1552029c7e9009a01cc02986c92c861572021c04304223cf4442868d0e221b7c07186c5040a200c2aa850d0fca19c416e96c6805700440d48885013a0d14984833b02060abc0a380390d1a0d04406802b0c52074c38886df01c6064c10881e70d2e1b1440884ef21e6060c02182050ce242cc34286b6805702740d4888500220d14984868d0e561bbc0c68011020606a404e8885068220341a2833b028e00e4157900701ca00ac0c581c7120e50cc346843509b615b4b14810110ba20fc4b288c302ee0fdc0ef873f0fd2233c1c18183042202ec85941df81422bca0bbd00701ca1e14190873f06aa233c12190b2820706a4442809d068a062c0e3800c807306a4442809d00220d140c581c700720a5c0064039820606a4442809d06763d4c00881a9110a02741a281031eae062c0e3890728664c2434683cb02ee1cac01c86ef031905de04e81a9110a0d047ab8011068a4c2434684350fea1c4401d86df01c60ffc10886970d8a304c46685590aaa19c442d4039910a0d042b383cb063e0d140c593090d1a1cac26d86f30dde188cb148a0b06ae1e140bc81770e7e00e446782430a2a1f94039835505d2196c6324103802206a4442809d068a062c0e382a30019027600881a9110a040c2958211067e0ce4156868d03ea0274a6781c7030e062400682af101a0a8c00091ef0e560a4c34b86c503be43ca04ec09d222e0a6487c40fd81fa0a8c14c912e83eb00440d482ad0206221419f85670f8a0ce433787652d7e027c21a81f5038e00343fd88030cf648a43238981105507d60d4832e820706a4442868d0316040c22786d2820706a400882ad110a5afc04f814d035e02843468567020607bc0fa830524b21f1465441f5802206a4442868d020607bcb5f809f029a06bc1568c130cf600440c580a11eae3cf42b381c7120e50cc156888524b2128c0fa8c150fd2090c39987e50f8e41840bf8d7a83eb2be4535800b15f5040e00881a9110a5afca19809f029a062c0d780a1055a071c011803903ce07d460a8c131e0239040818a830cf601b4475886483eb00441868a830e7e00320d4c011035207d4346831b0c2d0a76234822f856a3e9a0fac3070353004421a81c708a6114400681a90bca13343a3831b0ea2164426f82f306b2006420f829d0d3207d41e486e905da106c1d6895883eb08bc790867303e9164634686d28353204c22981c7001a004422887470ea21d4c36982a3056a1a34345859120f60d6400c8f2d005e06a2409c4510d121d1c05b481198260a641579100901b0abc15190ea8cdf051c7b341df8cde077c3fd8765124624fa3f2c7e51e6d202e6b8846d1ab9200e60982971e8d0d5e1ab8f4e8aab3d2c2aa8f788fcb3ce414b8f3a86af3d8c14b8f7c853b0d441ab82091e3e3cec14e8f3685e70bcc7a2829d1e551f4642587f284ff) (q (ReplayFast.packedGroup 6 0x3a415d82b71e5503a674e909c81cf11d4a4940e58dce596a071c0e301ca0a9c15d90fa81cb3d0415284aa81c743f47b782a3229102ee00c80bb067e22aa05dc0e30f22038c00c844d08a60de416680bb0b4a1d3432040e3819e009200cc9cd018255f4228801901c6195c31f875b1cfa004200cc75b00221fcc07186810d1a00940e080110086071c99d854d0031038e0e095f9017e010c0a28da5019e009400883d9038e533430b40d59dea3be414b8ef281971f243e2917e8183071c22c40bb8eb600443bb88d081533f3c3fe8fc88137047c0799594807300e40b082af056a372a044c0890731022e89284472295022637d86ef0145012e574806d1511010e02585d7116602a4b3d80430cce59d43cb84330da5014e04180bf1d0e1dbc72c404b8f562f2c39c87350b1e08342c4967480870e8c2d940358c2a290a018c6fb0eb100be2ff85f30321001e1e595b0800300d4000802f0f1e1594003809e805f00042b2809f0b521684017825704aa4f8a017c02f008600042b2809f0062130c13640318bf617cc018402f808606d400086930ad216a42d5809d005e10e46f386ae80871594000809f048a16a42d0824327c500d60008565013e17fc082402f8b5215942d080010b4e1e3c04e86cb0871007e664838d15b9001e2fd85f311b900060218709067e0d1400f8011036a014c0008035005e001c6ff9691009613c46d3404b9a622f941c7810d15e5001e0218709067e0d1400f81b500a6000401a802f0e0617fc2f98007009608d4119821b01ee143c35382c901823672025c007000200d400f81b500221c241a28043009603945e4404b800e12740218709067e0d1400f81b500a6000401a802f088610f470e8dc71c3619dc07280e308e203540448e1f1b7e154c4a1400780861c2419f8345003e06d40298001006a00bc008804b088638746d684f1000d012e3818d3117a608d4119804b1b5e38ac6c984c7078d012e27584f11b6236cc2638d84805f00447078dfb1c2238644008dab09e234c4003c31117c90006029801f0e120ce41a2833f093a17f42b4855f0be61fd440784e30c421a5c00081d10096383c6fd8e111c32360c7028dab08c219ec3b283cb011600bc20088cd119222c48f88647126e480c003832708e61dec37686eb04f2039c074856f0f4e17c416982d12545012e2fe87090672007c1a285f3101e15a427181b5067e012c2d585ad06fa004404d86c701d9026e00885ab0b421f64076404b8bfa1c2400f83450be6203c2b484e30b52168435380ba806b014c00f81b500221c2419c8345067e15942d585ad00960df401a80010c42388c71b8e011c2a110c4798bcd046a08cc71994631b3500d62d585ad0e120cfc19c804b06fa0d44029801f036a0d1404d80351c1e386470a8e050eca0f2c081832310a2485470b889b0331026e7018dfd1bf20f2c003945e806b1c2419c85ab0b5a0cfc025837d003e06d41a2803d0b521684065809b09a200d41c1409b84e216ac2d6837d0bfe17ec2b586a7246a026c1148100819716ac1a88011007a15942d0844302ba383406587d91c1208d45e640cb84e216ac2d6837d0bfe17ec2b586a7246a026c11480ca82bb110c1e580072421012e0ae804b00010576029801f036a00443848339067e18847118e011c2a382c221815d03ae377a0aec5a90b4251eca3284d0820716a42d084d100a24df46e2404b80861c2419f83450672007c0da8053009617f41388b2b0b5216ac2d0947b1722132a065cd8d019636ea080cd91019636fa05dc4d1021a0e0a025c0110b56168402587d9017603b60868094817716ac2d087d90bfa17fc13883f10aca383c6fd8e191c2638146eb83cb043e2efc5e287791785012e1388b2b0022214407684c7017636ac6fd8e111c3238146eb8e170116118433d87650dd21ef444e804a8177040405d810302ba368a05dc5fd0bfe09c41f88df91ba60f2c05d415d8bfa17fc13883f10886040c6ea8ddb1bba0f2c2768cf08207110c168821b173d04066fe8dad01aa387a076c10301da37f46d68dd91b22040471241039b5637ec6eb8d8f1c2e0406045821d04f903b6008810101da36a2080c5fd0bfe09c41f883cb0202110c6e980ba82032ee46598dd306aa08cc6c440ed9bf203446c640bb975e32cc1c7810d1565014e00f81eb036a1c2419c8345067e010c24e85ff0bfa16ac2d685f3057a0b0c00083f1101e014c076837d0176388c70a8e0b1b6a377c1e58355196e2ebc1e38221098e366a076c6a70cf102ee0768e1d017636b2076c5ab0b5a0df407681031002057c0808da902ba368a0afce071bb605761e58355197d040e71781011b6d03b66d581011c21014e38483450bfa17cc00f82c3101e17fc19c82bd07e200040da833f00861274081805301d9040e2d485a109a216ac2fe89c51031014e2d585a10fb2014c08181011b6e36a46d58db301c60f2c3e38d1a820716ac2d6837d0b421f647178e111c0e376c715880106aa1f1c67640538b5616843ec8e1d1c4e383c7108dad1bb213c43e3822317c5007e3848339068a0cfc2d485a1003e05742688edf003e16842d48709067e0d1419c815d09a209542d587d90086014c08182bb054e38747138e0f1c42000427887c711ea2f8c1118dd882071c2419f83450672007c0ae8e2301da040c47a800082bb) (ReplayFast.packedGroup 6 0x1be210bc21707750c5667583f719750c3e00881e7061e19f410bc0a3002211440dc85e9042d0c3e00880c9003a061e3c588471cfa0b4c0c341e7884e0e7447b831b03ce2e4c18783392611079e0f38010861733ac580838d1b010bb687582b121f90b264e78f9685871384ac742bd86d20db41a34255946a50aa127d47307f508e620882d483c71fac6dc41bbaaae1da43b395c8815306ec02b8a1126c602a4107865d115906ee3f78c4e830f282cab140bd94161e8a054c7ef27de10bc5084053809a450405e4033817657e413d94090c3a49dc019815f283e010c11c80cf01521c140c387f902be02fc74380531fe2078c99e8fe709e23be20c3cd0900a502a66948d2f16b234742128ad48067187493b941f281209ecafc80cf01520cf40198825049e061c05f81311cb206ec15c8af715e629c412a804a857301ac0348b6b1aa635345ef825588220bbc684424f80662094054833d0c3a49dca0f940904f657e405f813104aa3f2472c830b049e01ac64a403381520cf430e9277283e502413d95f90086033c01940ef805a03bc3d1403382be02fc6d282551cb200cc15e806b155e2c0c15c8af0857b324c6ae8d4b05730c2c3828d091f91095604181871f921d6422482631fb1061e17880831a1209540b682cc8153187493b941f281209ecafc8043019e1cb405f81871b4a0ae4396815f057a2abc57a8ae7061614fc054874d1fd10af615e8b691926352c6a8811f09b214ec28e89d529e50af62e4806b057a358c6518b750a8a104403e42bd80d6172429f848d2d5e240c48492d110b212bcb5a960109e2327215cccb11af22c0c6ae830b1d91061eafc80bf019e209423b818714e22ac457b8ae9049e2bcc208896705de3f24684892c830f20941c985cb030e2dc46b289eb1a99061e3968187192a2dac6a9830b082214ec41892ce830f15140358fe90e9a3f24220830b00fa2cda0afc00d0c3a09ec0c380432bf24d9405f815e830f003413d81872bf202fc7438fec82bf057c7f642b791460af213ec49d281509ae990800c830f02ec00641698fde0dea070c345110a1bd434480e10e56189c01c8e7d0fae1b4a070c345110a201401c80e0825309ac0c3854917c103a6369868d053500ee1b386d30d1a244a015cbab0602004401580e900761a6c10e8629112619f2015cbf3002206e40e1802b162a2a1c5f180ad0b8a05fa074cbf317ee2eac1808011001a0fdc5e194ef17de16e4af68be302fe029405684071629013e094804f02d1032613e815305da1e4418e82cd0c3a032462d82610c720c541a440c9859a054c13d80e907b2187415b827d0192122416140e99072024c3ee84d481930b241768649056e03a415c87fd057610ec0648d448573054c13d82b704fa0b3416482b9019257e46d242b98c3a0ae46e682c3922e05b215bc27d02a60b343c882ed07b60f841a48225258618740d182f707b20adc6d680c51b21032661593f50f8603243c4427d82a60b341768777108e079c13d835283cf0d9c1664153859a0bb40a980e904fa1ddc1448843108e025c41081e684fb054c13e82cd107211f41f383e5103616ac1618606850f3a1c0afc131104a36920a9c27d059a0bb40af828907b6054c1a4415f84fa0bb4143810d0862057a143c01b059a0c3414382cd1cfa0bb41a4827d02a726f40a982e2850f0b3413e82ed0dfa1bec1438433059a025c188c33d0852062440b430d87b641c473e427d859a0d341a7827d07b60d9414ac2891cfa006c838427d85da0b343c882d3261220e45058295069e089418e8261103616942d786d311a61a543d084d304f90bce6738d5a85db1e441768467069d0bb616682ed0512025c17981c725850bce16682ed001a0adc161821485db1e44166883905a60b8c22981c7031200341a483e70c0e0ade24482b705763682174cd430a92349a169c5f90bfe05ec10a42c98f220b2415ac2b50fa90b261da83b906390b0e0c482e2856b19a436686db0e960a6c3c886fb11450aa63f3829a854f1a8c29342a1990a32ac4138ca6853f311c4048c48826704cc8c342938b4a30c2018c03105350a363a99320845b1fc4116427f899a1cac293857084f31a742a582bb054a3d22127c30b156108d6b38824f046a1ce45c486f70b1e2e242fb87ab0da61a0cb3893bf04f202243a5874d148e1a541668aeb232609f6007848284f307ac3694235849e2e2411a84b10c5d09b61278b890fd600443698589046a1a445c486050bee51743ea424f849e2e243f582432ce1093e9df8b890bfa17dc10a96710e8e1b4c3468884848b1c7436942438e720f5211ad671277e1ddc16642338f160a82117c2971d5903f607e855480cb019482b9043055e3c62032c22f05760192117d03905663c4a0ccc1991a8508a61df8d2c844b097c18e421f8e721c5a10ec721004907e688e912109523aba0faca17105237da0f3c40522fa26a20efc64d1cfe1e420ebc0b51209074e408880281e714ac07941d18c3a4faa0e0c657051d06a64308d188333002c5b1418797b6151c5ea41839a3a14ec68f4177887600320b5c5d70fb50586984921282bf072c171415d8b1e1f520a2c91d07ee2d8c6a2800b1a8504161128cec82070394080c3f307f234442a08d1881ef176c3e995410b1d03ce3c78627032624943a98a3481db033c00640e98d9e))) (q (ReplayFast.packedGroup 6 0x2bc0c1861503122ff43db8cc1071a1e942d5861d02de05cc3038cef12de139c1f88405063e46e20c4c0112bf2051c0678d1d04f62d5ca048ad30fbe1fbc0fe8a0e82e3208c6934169870a2b9a0b0c0c3001a05dc222816902e25a940b041719052209c0ba81711a0a35741f982350a4610c42c28ae919a6355c2e2860b03123534422942b028e03e42a09245258d062600885851aae182c2b0852315d2048464a8d0502ea06240a38b190e7a17dc334888f2a8a24e468481b507722e320c4c1210b8a18ac51b84d9124e22d494883cd06c2166428d4169818620a42228177104e00340b481711a0a35745b583f30a4605cc2c28ae91aae48dc08f936f01f214d41d981591a9a14e40a3417190c60fcc97f8d0282d3030c4138a7716d6030c41488270fde29dc6ae818d16321eac3969635028d058653b820a818700440618d230ca6082a061c0c31a020584b528b6682c300446488d23018634040858ccf081a065c056856310f207fc5e582c70e5a4ebc5ed40c38022348c32980c31ab505364128b69104e010c5b341478022347c3298d53028e20946a84147828e010c6a741478022347c41392ff1aa5007e008801e8277004412683c282130044313804481e700445ce8bad07ea2e7a075c0110452151c29440e18e2a00c206aca470e721cd42c740cb8fde1eac1418b8881870fd400640c18182194c5db40c1802203045d98bb1008620945da40c180222a7a05dd409019e2bca053ccaf019e327a04bc11f24cd00ae0f08445223500a60088432804b27a434a40238f2e1e1c2ef818d0c0202e200ed0ab22f6086411890e128ca3b6a00cc77d0c3d004601180110032113c22981090f21006605d801d0bc600460088019003a108cab54011814e11640e18023004a006400e8791012e004418d919702161cc4b05874b228200a4181802a804b02ec00e94d900220074012862701820f6c1f3837a818300740128023110a1fbc0bd86e308a25372033c7d50fb61eb42c7405f9b0211fc5c14023814e030400e956b0022030400e80a70046019c0b4801d0312017c0b0844f0695008e060801d06760d141a08023018254dc00e40c1838e019e0338011018218645ff40c18182186c00840c1803a5b04a8b406780ce029e05d842300390276942816907d1019e04e806700be536204ec01d00cf0ec4060405f803a0cec02f8649112a1894012405f803a0cb4194833300be027400680c3012e0cec19c831f078a004421a817b2c52537c0c9943303160ffc2518627119a232404f864700ce029c0658f6f1ee23db433a85730f022df40058d7c81970aec0509153035d029e80682bb1e05019e033830a813b004422b830d0535019e0088301055258240058d7114aa294c581806302fe011c033813b1252029c0b880ea80bf0074065802506660ce4194832d0022115c18683dd07be027427e850700bd032e19c80d5003a05340a380f281870cec199801d06520cb406180e1019605340bd80f2819700343fd87fd01c20074196832906660cec0618097002245647c782a3222a0c6c3699197064a1024343873d2006032c6d2414d8d1a1bd418d82b6828f05ec00e40f3804a4f9400883ef0c020c6c3a9878f0a15038600e832d06520ccc19d80c306720356228818a8187004422b830d01860ab204bc7710039008e0c5845102c1007600e81e700460c6c01280f30021008e011821d0039008e00e81e70d1a00942748011001a025c22b83b106660d0419f87830f1e1cdc011888303a6051c156814d0eca1fec4734097803a079c0128011012e14ac3c7930900be1c4c3cf8b90812f00740f38217089e0034346802500221fcc3898631036214b42ac809724b2087c0709430812f06e405f844f001a00443358da5012e203406a421f8e261b6c10f875e842f0044762861883cf085c0f38884842f00443f9801c83cf007400887f3060e114400e8109848a0092082c105045e3ae2082c2a505623a8a04bc00d0372070c0088427012e208c1fb876d18f6079c5a985c5021214646854097820a025c005838d14e1025e3b68cb1170617140848840803b004400e83b1042e007400884530cfe0b8a023d64b0142238200ec04706020034a96941f003a004404b845903720d9c13682cd052e506c13283f70552002c1de42a9970629c418d8395162d09961b3800d0f0a1b4c2e286870d22099463d8b53015a04240bf8d0a812f011c22880110c7e0b8c18d87e6808f507c008829b008e117c3c582a9108e39f43bb82890cc6025c3ac86db10e20854505829503120232154c011042f0a6c3f3879083cf32f40058b3882a7197438c401d801a085c0088153003a079c18d87e71eca0c5437c838b052f004433f80e2842f00740a9801106361f9c7b281e7001a0c5433586f9076a038ca96838906bd054e00e81e702a60a5c0dc821708bd0a5e0f3801d0022194c157845f03860aa40f482ed061e0a5c3bb8295108e0b4c0c3833d102e06241a54297801a0d7c18a838d052d0bb692c87871bce1efa14bc2ed054a0a5c891430f99d2345c5bf8cad06e63602154c2a900210abe0f3801d02a6085e19f889082a7116c0dc85e9002200340a982bb055e44da0a9cf731eb20ac47c0401d842e0ed41668011003a061c0a9421783ce00441878337042e1e4418d9227051254b48a0800d0052) (q (ReplayFast.packedGroup 6 0x135a190c01108290c7600883ea863700444fc4269802209a218ac01113e50c4e0088644861f00445e8419580220652186c0111d750c2e00888a6860f004475b41c980220722181c01108f50be600889a885ef00441a942ed80224b12169c011100d0b1e008965c85870044ae442bf80220c720e5c01103950ae60088cc8856f004469442b180222d62157c0111a5d0ab60088d368553004469942a58022320a151c01115ad0a5e0088cf2850700445ad426d8022330a132c0111a6909760088d3a84af004469c42338022350a118c0111a8908be0088bd28453004456a421f80222b6a10ec01115b908660088ad8842f004455a4215802233e2105c011158508060088cf683fb004464541e780222e7a0e9c011190d071e0088aa4838700445b041b980222d7a0d7c01116b9067e0088b48833b0044598418380222d8a0c0c01114c5055600883c2825f004466341038022350205cc01119f5028e0088cc4813b1a1c37087c10d4a14c203acd091b3100e603a80390c0a027434587130a5a27ba04ec075007218142ff85f9094e1d3440e82f7059a1a4c3614075813a1e3c3c8809d0f1e00e438980751109027601c86050c0617fc2fc80a30e261cd4380821501461c4c39a80390c0a180c38085ff0bf20f941f1809c814700e430285ff0bf202e438e8693111a028a05cc0390c0a14b403a88191bce02e400880390c0a17fc2fc888500820b0c0ba84ef2b9208041cf812f13a102e60bd803880eb18142ff85f9111900e603a80b900720004283403980ea02e40d78038817301d43898503030206e40c180b90d160554984803f033902e600880750a061a2c0dc8183033e1d1c0c0872109fe1c4c06787eb0fde149c1b780b90a5a05c4006810326124d14249864f0d5e091ca1341838ea2060a0dcc0750d16140c0c081b923fa1b740cf86dd047e21bc3a38527182e1c320dcc1192611067e0df875e80eb067c0dc855723fa0604280800109f6181c34981c30e9a095c11f80750e4647da03ac19f0372140400084fb00ea181a0e1c6330eb206fe40a86d28373067c34981810372095c31381931be61d5a0dcc29b0ec21d743ee825d0005067e166883913f603242ab85012816064a0c0c0110f1e0604281831d0f2106063c781810072067c0d7c747067a141a0cfc2cd107227ea01cc7910072141a0c0c011063a06020cec5db1419060e4428aeb0bfa17dc8f786010fde08cc3f587370232198437241818f1e221457587ef0fe500062b2800123f905c603f8f2c82d306fc74241618b82183491741558772019a0a8d04b229e068c7ee414d913e0be20a3c18108560ca41f6413dab6a12ca01ac53709b215842dd846d0c5a00d209cc8b506c60d742ca83cc81f729cc0ad40ef81121d0c32540c382a20d3a02ecd09036a0f540514023804605c402e80c30ca62daa061c05d029a008a02ec02302c257e40a38043019e017401180af018633f4681940909b214ec5628825023e06bc68240c3abf2051c02180cf0046030c0778597104a352a077c0232bf2051c05783af10f2215c9368877117205cc2058043019e35346ae940905de14ec9e295dd15d20674396859b0b32257c5ef80f9261200446848023081605cc0218d5d28122ba44af80f90726033c0cb805d2b52206466981e30b4a1ed41b083d5063e1d6435586d101dd030e00880232bf2051c05783af10f207fc20580cf032e01743f1852f105a1cb417780fb191901760118161019e017401195f9008629dc085813d028e030c0a68b6a8187008c06188251a96589c17740c380463534af582ee80bb008c0b0805d008604e202ec0cf02aa060c061861d02f6008c1c9816916d63534afc87ef0216047c0a380bf13723254af58cd3033e136429d805d0f4e21dc5fe82b9117216ac9e8836118520c7c1f84169904a008a09cc0cf0306030c09c802316d2352cafc810b023e051cb138cd12b8a14ecacf81690b1a219c95080f903a1030e01180c32812010c43182be82d3008c1c381688307008c0b8c27b02c10556011850902c1030e0b08023818605549e48022818700440c180c30c46189c2898d1d02e2051c1cb8a37124e4a440dc872d278a02c463f41b98022060c06186291a4e208c9658d2482e300443148d270306030c2fb8823163234920aac01102e2055469386290ca1055600881830186055418941718022055469281830186051c0b880110306030c01181b715a61714973886318fe34741828189816205fa0aac0110306030c01181b715a6171497f8c7f0b0a349c690860f02aa051c37392c7125224c435f885903122f1c3b783a48313496425c87750f0e15e46f380f910690556008818301864bfc693860f004606dc56988ff0e7a056458c8cc12ce219a429a86010e82229c2998bc70b46274a011c011004629dc69387ef0306030c4118d250a462c6424f81cb02a9008e329801116ae33bc63f84ad239e249c0c180c31a4e208c6928585046a148c1638d210866072c417872502aa14d401141838086004413d8b5728122b4c0678d1d2bf2051c0c1811f09b202bc0c48d27035f507c3f185f517f9062600895f9028e09ec5ab80af019e060ca048ad31a3a136408f861503122ff43d887b5035e2e6450788f90fee30141ea8032835f0044a048ad31a4a033c68e827b16ae047cafc814709b2) (ReplayFast.packedGroup 6 0x40468a8ad1197e182c0358b8a8153038439c818d0bee16cc60b8081040a18143d588b72532168c22281e10046107411a80ff01ae07e40ac8c4d1a1208fc3a9830b05c502060708739031a16cc60b87d50b4611140f087ab116e008c11a8835022a0d14a05808103f20afc43480d702b231343a980a90599035e011855d01ae51440c240d781ae3ba205ac0230a920bca028c5b3004211140f080d10f5622dc11a800d0d9a19a436d86c10f9e1aa433380db0a4e1cd439e87430e4a0dd43858089224e42dc88f817506721feca28942b1a7d008629180d10f5622dc2d985a100421b3433486db0f9e1aa4333874301b61cf43858089056a05d419c81dd2856301c18e81ee804316cc2d185a10a4603443d588b7083a08d400687d501c21e5c39c8c17031a17dc300860501c61bc40c88045034e0d14a058c4d01ca014410392990042054c8cf817d1a11014630285f7002a0814028870f064e01fc76d8eab125e02d475f40e381c21ce40c6852303963eda070c7d50f2e057439a871881b71f3c2c4872503c503465e587390f561cd4106858902b9032e1f983f91a31030611983f7040102d61e583228127163c36b822c80f731dc014881e80cb05840114033801a00cc03287530ea201ea032c0ed016a032c17d80db01820a6c0498065001a18d40b640c181820bec4408884819737f40688dac8183032c05a80db0e9e03f4006855b0046483406084a901a23dd2065c88105f502d617d80db1d62364472180b505560a640af8e891d4e1bd4049828f01da084c2df40c19d620cdc89740b59d620acc721407b801a02d4067807b026e09ac241407b826e003c01f804100f60b343ab919303a2003205ad34d001901ee09b807b001a1754998407b80f60032042c2cd04a6038a03dc0cf051a573a033c2c702ee11146c08ceb0e4e1e9c03381b303e9019e14f842f218d015630684a1004501362018d1a806f3acc7ac80c51f95004e0c58013006e0134086805522820b6a02ac10d006e5592026c01300aa01340c58fb7123e0a6c44281df068a0ce434686d30e160bda02bc70b0eb1015602a81c1005e062c009803702860434041807b092a014406384c7098a0384033830f20260d1419c81eb0e1618da02ac18b063214ac032402f83160cfc18c801303160cfc442802f002a1e4437a815700aa0a42017c013031600dc0ab807a802700bc009818b021a0cfc18c80558196042c0aa402f802624ec0c5833f0f22470c4424013837a00bc009818b0702015449d814b00520bb402b883d142251c446b4057853640b41c080e6805f03040c5838100aa24ec0a183c503be0f6c48f8057005e1e441a28065010a03447898f0f1e123c7422183550eca093a042ce6d0f96086c43f822e805f24ec44086210265004e06083810626004c09987908027046c1c081df1276062c08a81070182247c1898285021a3edc0a3809500aa0f6c0f3817529ba02d401781c1068a07ac3d486d7002602142ae86c1098213dc2218329064e39ea08dc38103ce24ec02a81ab031603040a581cd023606b40688f131e363c24221869e823724ec0c583810235079e49d818b00aa015c11b891f0237052c0f340c19ce20e0402a893b023608dc80f822103be0f6c81a8355085a03020efc18b110a0ce40ef42378316015c103891f06da077a08dc18b070224ec0a5811b00ae247c0f3411b831624ec0a588d7067240d41c08e71022a015480f83550442030408d81e781ce0a6a08dc093245a076c08d41cd927639c473a8e6d03ce0b741688e81245a39ba08dc02905da046a0a5c843053614ac44240e7831604cc19c8621068a045408681191f6e0704619961f046e1eac3d481cd01ce23cc1ea80230d8204dc0de8443029508de619818b02660ce431081df068a00bc086811900aa24ec0e082eb046e178417c81bd012a1ecc2d883d50f721cec2da81ab017d0be608a81070e8a0bdc05a855c846f062c08c81151866587c0998339068a08dc3b983d51722439211bc5a50b5e561a0efc23727cd04ce0c58115021a015449d8143110a024c48f805723860f6c1a48689026624cc08d8095037904ce442893b0196470a02ac1bd18b224ec0e0818b0232043408a81df053622144748339013e039c0b4813306ee0154a1f80212a3617dc8be40e7910a0d140e695c101ce07be193932483bf062c08a893b0126247c1eb805506721e4418c871f0da5073614d88850e9e35fa02ac93b00ae01541bb82f9039905a6a208094828720ec0a1816883834b0c2ff814302f6187430281df0382502441b85d5010507060c5858125860cfc2778339037a24ec02b94090c3a222c31e956f0129050e0bd81790316050c2c0852b03de070414d4337895244aa09bc4cf026e008a199c21d07ee082a197c1b502a9063e0bd862708fe063a0fec0391089054e1dc95f0822349d4011404f8c46174c2b2810d02560e843db804f0222145206bc0d722a903de05c89c103f9035636c8a470f56176c29080d50f2e054c07b41e78886086c0f340c3810621342cf80c2865b098c0aa4225a69a008a008c01104490a1e008828681cf004407341e38022078a150c011054106ee00881ba85d30044174419980220662072c01101c90ca60088516828b00440a2409580220252193c0110edd07de00881f6808b004402243238022)))) (q (q (ReplayFast.packedGroup 6 0x28a013c027002a001c001830f00220b1c0858381104611fc097803180de006a013c0030022042ca208154802b000c008810b091e0552008c003001a02a401380a707e60044013800d014e0fcc0da8d09076e0e7c001804903c210ec054800907020b1c0f2803b0f22221449d80370e2a30cc13881a50a5a0a440d8801b002a22f499782e7041e07c419e881904964c242db80f9008a18340188063009603140a68926808b33ac6c08b0102924e8a018c8290c1a33b458181210b8a12840188023016218ec6bc403b804e003405383f3036a342446b40318a8e183452d402781520b3c0138031057e000c18780a900120034047815500d210c442f803b020900c601380a900060046167801102a9009e1db808f018e08cc1cf82b90172000c118800907020034066803104a6091c13082c704e6011436983170616009c06481870109009e3a3875306de0d6401380590539011632b8e7d02e20b3403f8c5d05d100c60638003046208cc1cf82b9076e023c06680a9006207a43c887d1122500c60638003046208cc1cf82b9076e023c06680b9058e0c1413980d100621e4437a891280630edc1a0833f04b6011401893a90c4e16fa068ce7d0a5a244c14d833f021209fa066c009000634240da87910e2a1c7c61981b10da6006c45e84052c9607c407d40c781520024001800d0ff6031c081820107ee0334047801102aa0cbc0518d090f22221438a871f036214b436988bd080a07c41fe815b103222ec1629308819b000c0818009096a0edc08680a3058e0c3c093823d0bba008a063c003001a1ffc0548823042a0204167808f0b8a000c3158009070200340088155065e04bc68481210f22128438a871f186606c401186d3003622f49ec840500c607c4156892709b204e2008c7b7122a1ab4055873d0e8e238c00840a9800602a40638201013202e2063c0a90702031c0e5808f000e047c7db818b01f2033411981f7246d03360c580f9000600343ff87fb0efe0e44181825c818f02a406380078006001c0c140c782e602a41c0800328820edc1d0810d061e4c2416187a5019a002c06380a2819b000c0979185058d02a61c08003009207d40538173015251041db83a1021a0c3c98482c30f4a033467681b319610336001800b19d6031e19a82c68153000c0fa800d08760e040e5818b072203e4251857b186a2c0a053c003009206a204cc8230429001e00381c2812710841874091833208c2047c003043a0864411821e80a720a402940838386237c10f4081842a0fdc1184073904a35d2029c4bb1af1014612b8823055900be05188bd26e6086200dc315003635bc4128d6c803720a46cb400982ae0022008c4c90e5e0b32004c00300a2002412f80110e8e05548a0810b2326132416683411bce06fc3d94009800601441638739003600bc039830f02aa014c047830925060022039c0510006006c01782590f2222143a2808100e629040634081a5b6031a028c003003600bc040826304be09643ac888500a20bc400d8003005e020412f8259110a0934163807314824112040c003058e05548a0805303b6557c1b4905f050e21ea017c73d005e0cb40aa825f04b24f643ac888505e2014637a8291115e1c7c252402f8e7a0e7c0ed8083092231a200dc1cb00360e7c05589150e7a014a00dc1cb00c20e04001813b065a055412f82590f2222143e886f502ca1c7c61986d3058e2bf41488405001e006c17881d7005e090c145860900960c54075805100420074051821901be0992010c21d004208ca028c00304620074081404b8006012402588291ae22c0c1408cec809735dc5808ceb1ade037c6c04049801a209441383f51a2d00be3af84b70c6d0096044875880432e2c15c401d801a1ffc411812f1716087a004cf95208a1cf41434007904606e2001c02107720e8c2918235004a001c017830b01aa020c0018791110a12f4913801d126a00243c38343048620d200ec7430cd100262918021000e08d41dc802f0616000c1d180d501060094025800880070ee41d180d501060cfc0019309008a2c641e0400981aa1e4444284bd244e07b46198129001219a439186b480131d14004870a800f148c01083b900a206349848343148e020c19f82351f6e068c15f83a3004a00a40ba85f72a8a18042c287bb0d52012432a86970122121c913807f0dca001c094804b1d16076477040078a4600841dc8343148e020c011833f0b0a0e8c006806d000e1fec7548eea800f008c03680b51d7e00740038eaa809308d43d580210686300c62685230772291c0418023067e03e40c687eb0b0a0e8c38c820907aa1a543ab846b13d214d4274808100da0124066809324ca029c0588d7681270a840588d728103148c01083b9148e020c2c2804b019a2fd49328bf08097008c01083b90a4601ac0258c45064d014601083b9057e1d2c3a6874700a207ac3974051846a00841dc8d870e721cf439a8523004a16141d1800d059a0a44916809901aa163c0078f9b13f6008c24186950e160c7c02880f302523fec75f80b100d62a02028c02300da09dc06680b4804b16141dc83a32d4a2f2c0bd80d503961cd439c801303165374049858f0d521d1c19f802480430084222852301a21eac45b8023083a00342d985a300a21f540708739031a02049b480a9248221a41f983f90196) (q (ReplayFast.packedGroup 6 0x24081823301460c343fe87ff0ff60e2c012801701f20464086825d011e128c09080690031005e00b80278c46064a012c65f0fd61ec410489ef2199005e0468331002e081c8679557219900560088003001a009c10081030466001c1fb8015014600946848093058d009600880270402001c00a80a3000608cc00683f7020600240188025006e0c3a012d51d03c606d4a1380250ba2188c22594f0804b078c08c802d03760092018c011004e080400a80a3000e49f443a86bf000600c400d8233001a1fec1fb80090396043401d830f036a54141a380f5024a4bb401195d1143a097201dc0030022009c00a80a30402001c08180378842074a018c027002a028c0018011046600343fe820107ee001c0818009108a30cc132879103d606d4369830f002602bc1c589431fc100560018011004e08cc00687fb0ffe08041fb800702060024163803103da00dc25681cb10ea043402786bf04ba53c42de81dd036a15d4235801511d2095200ac027000e00dc008820100060b1c25688750d7e003411981cb009e09743ff87fb020616f42ba803102e61fdc00d83070b1618ec00a4037804e0044006823304020fdc001803103da0b1c3db800702e6002401b830f036a1e4438a8c330362006c13382030cca149c13280eb186d00de0188211002500c60088027064208040038173000608cc00683f702063424187819b011e5104001802702060034119801104020fdc684830f000e05cc190819b011e043416380ad0ffa0024256887903fe00c401b93092b5100de180872d0e8e1d2c17e8fff04463f82018c1a3017e1cf4aaf4027801a004400480030876111402480a703ea36040b980270f6e0b1c018830f006e02b4256819b10ee21e458092d124da215c09594410076557c1bf943f1fb500ee095800300220124027810d061e111400481a31b7a00ec11d8c69234a1774038930b0916126c6bb81cf2bba006a01dcd81004601b43598b9712ee395c7ef8d770a6a02740614037800607d40138031061e0b1c00880491b02003406580a7088a07840048037009e35f405684ad1f8e21dc05f92d1108a18ec00d895b004500de00481e1088a072c81b4031800600440248d81001a032c053844503c210ec0048d09036a446c3c88715036252cc1338061057a0b640868b00804f000c00880491b02003406581f5014e111421d800919d649f409187a710ee22e41b180290e4e1b4c225830e8023000c008802703ea06e2013c003004e0c3c08580090062019c1194031864a10bc369871f02160a7c0188003004e0c3c004800d0ffa012c86f90cd08760e2c08140318006009c18782c7021607cc0258726804f00440018027006e07d2013c03b0023009c00680110ffa065c00180090062078422283f9036a34240bd90372246072cae885ec8063000c085801100960b1c2b1887511f602b40138123001a1ffc3fe81970fde00240818059017e00540a780230dba0b240e580790062006c07584d917fa37c427940598006040c085801100960b1c2b188750d7e009c00687fb032e1cf41e7807b0036169402c825d29de043c0e54059935e576c011846b05c9009e001830f058e042c008804b083202b42b1802710f21e940ff876318ed012e45480a2804f158c43b88b9233621cc2228102802b01cc13240118006042c00482330022019c1874011846611140f083c5001200341088011080234240da88cd210a479c2ce8f548023000c1198445021633ac6c08197001200441e78039017e0a1c6bb8f97029e072c011810d27990046001801b04660784006843b021633ac0cb82c7015a158c05082ef10f235dc42b873d2a56036403d8535016a018436e82928013000c1c0801102160b1c00a8027001208cc6758d81076e2c042e58121006e07d40e5856310ee21ac8c181408013009c00a801100060024414804b006e2e0a025c0091052009c0018015076e2c0c2e28011021633b416383810ac6146443b801b10d6063c07c89008013009c00a800300220b1c08587ef0012012c11882b9015a170c28c801b079e095c0a78541004609d436e85570525009e00a800300220b1c0858381004e209c411804b025e158c43b91cf10d6249c1db808f2c96240400d80f9031d009e00a801100060034013804b03ea0fe40b2404b802a004401dc007006f0c940b2402f8fde0fc438582850949009e0088027104a0054004802f0063042c05183cf04ca053c01186dd0aae133c01c8c3300e900be00887ef0216009c41280a302460e0400182c708321e9c2b1887711720d8418f817b07e2005400d83b7004e0044085882501461e9c091838100060b1c20c856310ee22e41b181f110d6246443a88fb001a1fec00a8009011e00bc04b84551072008c4ab8264804f065c00687fd002a000c00882c70012040c0bd81e107f20edc68481cb15fe39c4069904329de5374a8e806b017e1c54b0f81b10d72008a00ac00300220b1c0858381001a0c3c00a8027087607d40188825104e33a409181f30ac621dc43c88b903fe0d8c5ca87a50f5d00c60018015004e07d41878011058e042c0188ceb27f23602018c003002a009c0fa80110216055418782c7070220a4a81803119d9009e00a8003061e0044163810b0702001c0138231114a0ae2013c015000e000c1878011058e042c013810327f2) (ReplayFast.packedGroup 6 0x14001884512ae019400d40158e5a1cf44c78d788027002c0028009104620a4009801504ae150400b87b718a6245405588e30e8e1d34a1f82791a11005e0028829000600240058013002a208c12b8541059e023c16380b106020ae400f8121002e006c31380210046155c0a884050da6091432a865908f10086933929708c5005e00288290006002c00980151046095c167808f058e02c42e18301132e05fc684830e802b0014411882900261cf448a82b90b86002c0018015036e023c00f80170036278c0d183a6802f04840058301000a000c306899709420c3c0118d0918d202940bf401580261cf448a80051052208c00180170036183400a80a50a3e31a425f808f003e008c08e84a0802f05d49e9852503f6278a00ac005104620a400989150572170c00583010006018c0bf892b1a1221ac187818b05fe04340474013800a170c41488230006002c16380090122001c05680130e7a005400d897d0a3202e408582b8802702fc12b82c90a821d547cf4011801a0fcc053400b8022000c16380050042001c013800b015a004c0858855025e006c28c85630b821414011863b0559004e01380210022000c00380050396004c00b81e5004a1b4c40a8633032a22fa015c0b30a0a4dd404c80f6804f3edc00980110042001c00b8003058e001400480250216112c36981df07b6009a012c1e503ee1b4c17b872d0e7a263c02840138056000c0088021000e005c1638005004a215400d8013001604bcb148a23060500ae0158021002e000c163810b065607b46f386d305ee0db43f6802d0daa4112016d309021a072a015c003061e00440108007002e0b1c00280090056042c0f6802d104608543698013082e042c3db81cb015a0c24256810d05a621e4984837d03fe56a40f8872d05f900b6008802100060244009402b80060c3c0088021002e0b1c004802508fa009c32a86590e3e07ac1048347059600b411340278fde05ec1f882850006001c002885500361294017852d0e7a379c3c683030b72009c79882ac804f001441185190571009601480368043005c0088003000a0024012801b0c1a00ac01088e5004e1fac3d888190076151c00ec2cf0039009e004802111ca005c0158003004e112c0da8f0b068d009e0108003004a006c00880050a8e0024472860d004e043400e402780122394002860d000602341b885470039008600b802b000a000c012801b0c1a00440048037086200e40788331025a151c013801d036e059a00ec003061e0014047809500d20074010402783da05d40da802729e100e60048017005600dc21887eb0f62206401c946d007706d407740398fd61ec440c8009002e00ac01b8431000600e4077808918460c3a01cc7eb0f62206432f8017005607b433186650ed6002401b84310006009400d8011058e001400681d5067206d45c7830f06060c242a38039042a08c4156812f0ffa1fec0f9803b058243da01dc3d307a223c201cc82303420ae43a4838b223d00de0f686d2805710bc369871f03d61e42012c175002e30cca158791004a1fbc217948c804b005c619879102ea50ac01e829b0c4e3e8c57e87290a22237436984870afe00042be8339034a282c1538056802f004400182c7000a00240068017064a020441180b904e60c14012802b05d200e487880370a9e02c412b403982ea0c9442f8847052a1ddc0c38311069500de87590f11f7a1f243e2888521e643dc07486910e921d3c0d3861708ca1b0a015c0390c76155c12b87070a820a24878402580060b1c1828011002e0c94002800d0102208c2e1801b004a18ec0c48256804b0284011802506e20ccc0358046804b0b8418d8f5a802f005c0088007000a000c1638305015a003405f8f950016051408b82ad0216006c2828563025d005e0088007000a000c1638305015a1cf431d80230b8205fc00d801583fa13742a787070931004600182c7000a0024006843b03c211144138829005640dc00883f3014e042c2178ced03ea017c00d80530c76008c2e085188023000c00881f5000a209c414800903c2111481b82c7039602b47e380bf2a4a211431d951309060c0c405911c8023000c0028827105200240f08445206e003421d802b058e1ab40d381b719da3f1c58180b1024235e4422863b00aa006a002c009000600340088015004a005c002843b03c21114024802b0d5a40dc6c08ceb034e06dc1638fc7160202c40908d770e7a18ec045802305ea05249334005802a00340088025002e000c35680a30206080416381ed08261b4c01b830f00760824002849728d21ed4619851f189a006c047826500d2037a01dc003020600540068011004a005c35680a3006e0c3c1c5830d058e002418490b6806f004400680250006005c0f680150d5a05d400481b501de00dc13386c50c6620643d8852d284e017437f80bc806f00340088025000608cc0da8201002a005c35680a3058e104c08187a70ff600240f880370a3e09a404785cb0242056c45d88b5010e25a43e686b123fe09ba01bc011001a009400b81b511ad009606580c0802f00540048d09002e006627c8c52802f000c684830f002a00340088009002e10ec22280491b021c9c675801900622c042e58024806306dc1d48162804b05240e2401981f2046408684a30089005e0018d09061e0034008801502ea))) (q (q (ReplayFast.packedGroup 5 0x18740c9817900020b3403b801680130004a50861d001205ecaa280cf0031002616680cf0011005e8c9801d052200a432b80b68013006400d800f05bd00060019409001a027c3498041090a005c00085ef004a009ca1a8009023201dc8fb833b0b0e06d428a9629261202fc01581350f6e3222015c2c3274a213a013c0250d2601042f7800d013e121400b8638804b003404f802702ea0092013c00d013e072c1c84023821600460018043005631ec001802300562d4c01384110022003468595f9044a0b54687402b8006194c0068023004e57e4112802b004e194c4128b54805700444fa88251a2208e463e4027842a0044013800304f657e40cf8425052d009e11280028027004c08840258c4611ba008c0110006082c0218653159e2094568402384f6000a010c6130069007e2dd82d6803b042c272401b893a120200cc49d0905005e2e78022802b27ac21f807c8027156c0114011a812000a006c0cf0005002e1f980328013154401140078086000a002c11316dd000e329800d00060014163801300221ffc4138015055a150400480070016085401580830036043408b818a8017001400888270012001c0018013002a0ab416380b1021604bc2b1850510aa006a004c00b000a000c0098011104e00541568541001a1ff4004801702163124192848f0e8e1d34684809522ad005e00580050006004c0088827002a0ab42a0800d0ffe00240408d090032007200ac73d000a004441380130006002c1638301001a005468480811892465c1e78007080a006c05680dc802b1cf40028011104e00343ff800300160afc422801b0a8e005448a801c802b00140058547057e000c187833d0022209c00687fd00260b1c00380ad002e04bc03d8015083207cc2d287b10f6a016c1ea816921be068c7dc4017800a0044413800d0ffe004c00182c7021656a410a85f70c0a020c0168898802b007c09740118026000c00582c7000a00241188445002a33b400b873d00223424422830f003607cc4cb8b03021a00c45c1801f80f61e940d94011802e1cf40068003002608c421d82c7000a004462483cf1706006c056854701421e6ca9d40178006004c1188445001a10ec00582c7000a00246bc80b10a8205443a68753002e34240088c49170602fc3cd953b05763f8200bc003002608c40058445001a10ec00482c71af202c4002854102a20054676830f03e6005c01185570036265c0298b0303ea04340184017816210dc3cc88530bce08aa00ac003002608c4222800d0876002c16380050012042c02680111a1200645c180ad095a473c49380152b52180400b80bf00a63e5c08b801a802f) (ReplayFast.packedGroup 4 0x2dea003c0030c3a004ca04801104f606042e4806b001e123429f8007002e2434006800304f61874009800f00220ac447792911c8e067200bc00d056206bc308846d003e15d432981c8802b11b400f857680230034001861d0026003c2468011002a172408f859313d6262421280f907021ac400481730c8617ac15787a502d50056006800f000618740098011281208a495c890910fa010c10f814f042e008c25681c68023003400780af0006187400994090022194c0218017002a008c1d7887924da357c1ad80ba802f0034246814f081e048cae28af0802b2b044128abe802302bc29f806b0b920052007c653001a003c001861d00265024afc801104ae0a8c15b806b0b92047c2a28043055a005c00c887510ee1afc968886b135e025c09f82a90f9204f200cd5f92a8e0a9200bc0032bf2502400882a3001e18740098009004603e4152826d015a106404d4011801e000c30e8013281209ecafc8011104a2bdc03582d90012008c07c81312bd6026a008c0030086003c30e8013281209ecafc8af50022002401180f91b4a589c04d4011801a172403580032bf2010c6b18545081658dc03e400f800609ecafc82830ca6010c120400983a20042000c0010c3a00243458503090a003c01f93eb238201fa004c61d001209f49f5800904fa)) (q (ReplayFast.packedGroup 2 0x600380030c3a004c0029321023200342e6861d0012160cace80010cda002a002c0070022003c001861d002609ec329800501f200240c9816f002d0016002806b003200545bd4019904a0e4c9818b7c802f000c30e801300d6001c008800f04f657e4002801704922df2002c00d0009005e41287e10042) (ReplayFast.packedGroup 0 0x18043000e0044001940904f60004537865304a1)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42202 : (runProg 6 (evenMask 217) (s42202,get4 s42202 0) p42202).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2102 := (m.sepC 40 (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2172 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2532 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3059 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4621 := (m.poolC true [37, 38] [16] 0 0 (by decide))
  have Z4623 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [59, 61] [16] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [27] [40, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 15] [40] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 18, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 30] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 27, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 53, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h8 h16 h64 h70 h78 h81 h87 h90 h94 h120 h127
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s42202 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3176,Z7164,(R u1 Z8 1)⟩,⟨Z970,Z4488,Z970,Z970⟩,⟨(R (R Z1544 u14 14) u26 26),(R Z5423 u87 87),(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u109 Z2325 109),Z6478,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z191,Z3489,Z7419,Z191⟩,⟨Z1068,Z4945,Z1068,Z1068⟩,⟨Z1778,(R Z5543 u87 87),Z1778,Z1778⟩,⟨(R u113 Z2549 113),(R Z6776 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3682,(R Z7598 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨Z1201,Z5049,Z1201,Z1201⟩,⟨Z1980,Z5720,Z1980,Z1980⟩,⟨Z2731,(R Z6905 u70 70),Z2731,Z2731⟩⟩,⟨⟨(R u109 Z660 109),Z3889,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1413,Z5305,Z1413,Z1413⟩,⟨Z2202,Z5866,Z2202,Z2202⟩,⟨(R Z2972 u26 26),(R Z7012 u70 70),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),(R u127 (R Z3263 u111 111) 127),(R Z7310 u16 16),(R (R u65 Z34 65) u81 81)⟩,⟨Z997,Z4572,Z997,Z997⟩,⟨Z1601,Z5455,Z1601,Z1601⟩,⟨(R u109 Z2361 109),(R Z6582 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨(R u8 Z263 8),Z3539,(R Z7456 u94 94),(R u8 Z263 8)⟩,⟨Z1102,(R Z4967 u87 87),Z1102,Z1102⟩,⟨Z1841,(R Z5567 u87 87),Z1841,Z1841⟩,⟨(R u113 Z2602 113),Z6804,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u43 Z522 43),Z3735,Z7647,(R u43 Z522 43)⟩,⟨(R Z1275 u26 26),Z5214,(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z2022,Z5755,Z2022,Z2022⟩,⟨(R u120 Z2774 120),(R Z6933 u70 70),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨Z750,Z4116,Z750,Z750⟩,⟨(R u90 Z1442 90),(R Z5331 u87 87),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u107 Z2226 107),(R Z6042 u70 70),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u90 Z2992 90),(R Z7063 u16 16),(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3327,(R Z7338 u16 16),(R u65 Z71 65)⟩,⟨Z1017,Z4652,Z1017,Z1017⟩,⟨(R u64 Z1634 64),Z5476,(R u64 Z1634 64),(R u64 Z1634 64)⟩,⟨(R (R Z2486 u111 111) u128 128),(R Z6719 u70 70),(R (R Z2486 u111 111) u128 128),(R (R Z2486 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),Z3585,Z7510,(R (R Z351 u72 72) u87 87)⟩,⟨Z1128,Z5000,Z1128,Z1128⟩,⟨Z1878,Z5663,Z1878,Z1878⟩,⟨(R u120 Z2659 120),(R Z6839 u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z588 u16 16),Z3795,Z7719,(R Z588 u16 16)⟩,⟨(R u90 Z1348 90),Z5252,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u8 Z2058 8),Z5780,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨(R u127 Z2830 127),(R Z6961 u70 70),(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨Z813,Z4268,Z813,Z813⟩,⟨Z1459,Z5368,Z1459,Z1459⟩,⟨(R u43 Z2247 43),Z6182,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3061,(R Z7098 u94 94),Z3061,Z3061⟩⟩⟩,⟨⟨⟨Z141,Z3417,(R Z7390 u16 16),Z141⟩,⟨Z1033,Z4926,Z1033,Z1033⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5501,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2513 113),Z6743,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R u8 Z379 8) u16 16),Z3620,Z7546,(R (R u8 Z379 8) u16 16)⟩,⟨Z1157,Z5022,Z1157,Z1157⟩,⟨(R u109 Z1925 109),Z5690,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2678,Z6869,Z2678,Z2678⟩⟩,⟨⟨Z611,Z3845,(R Z7776 u94 94),Z611⟩,⟨Z1383,Z5274,Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5818,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R (R u120 Z2892 120) u128 128),(R Z6978 u70 70),(R (R u120 Z2892 120) u128 128),(R (R u120 Z2892 120) u128 128)⟩⟩,⟨⟨(R u90 Z920 90),Z4348,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1506,Z5392,Z1506,Z1506⟩,⟨Z2294,Z6394,Z2294,Z2294⟩,⟨(R u45 Z3115 45),Z7133,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z3206 u94 94) u128 128),(R Z7218 u94 94),(R u1 Z14 1)⟩,⟨(R (R Z984 u81 81) u87 87),Z4516,(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1574,(R Z5428 u87 87),Z1574,Z1574⟩,⟨Z2329,Z6514,Z2329,Z2329⟩⟩,⟨⟨(R u1 Z195 1),Z3496,Z7428,(R u1 Z195 1)⟩,⟨(R (R Z1089 u81 81) u87 87),Z4950,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z1782,(R Z5548 u87 87),Z1782,Z1782⟩,⟨(R u113 Z2553 113),(R Z6784 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u78 Z492 78),Z3688,(R Z7602 u94 94),(R u78 Z492 78)⟩,⟨(R u8 Z1207 8),Z5196,(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨Z1990,Z5726,Z1990,Z1990⟩,⟨(R Z2757 u56 56),(R (R Z6918 u16 16) u70 70),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R u78 Z710 78),Z4064,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1421,Z5316,Z1421,Z1421⟩,⟨(R u43 Z2210 43),Z5974,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2978,(R Z7020 u70 70),Z2978,Z2978⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R u64 Z3283 64),(R Z7315 u16 16),(R u1 Z39 1)⟩,⟨Z1001,Z4596,Z1001,Z1001⟩,⟨(R u127 Z1608 127),Z5461,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6630,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩⟩,⟨⟨(R u8 Z303 8),Z3546,Z7464,(R u8 Z303 8)⟩,⟨Z1106,(R Z4972 u87 87),Z1106,Z1106⟩,⟨Z1853,(R Z5574 u87 87),Z1853,Z1853⟩,⟨(R u113 Z2614 113),Z6810,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3759,(R Z7652 u94 94),(R u107 Z547 107)⟩,⟨(R u90 Z1281 90),Z5219,(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z2038,Z5761,Z2038,Z2038⟩,⟨Z2779,(R (R Z6937 u70 70) u94 94),Z2779,Z2779⟩⟩,⟨⟨Z764,Z4208,Z764,Z764⟩,⟨Z1446,(R Z5335 u87 87),Z1446,Z1446⟩,⟨(R u107 Z2232 107),(R Z6058 u70 70),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3028 107),(R Z7073 u94 94),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3372,(R Z7355 u16 16),(R u1 Z100 1)⟩,⟨Z1021,Z4676,Z1021,Z1021⟩,⟨(R u64 Z1643 64),Z5482,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨(R u49 Z2494 49),(R Z6727 u70 70),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u8 Z357 8),Z3598,Z7525,(R u8 Z357 8)⟩,⟨(R Z1144 u70 70),Z5005,(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1883,Z5670,Z1883,Z1883⟩,⟨Z2663,Z6845,Z2663,Z2663⟩⟩,⟨⟨Z594,Z3811,(R Z7737 u94 94),Z594⟩,⟨(R (R u90 Z1355 90) u94 94),Z5258,(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨(R u8 Z2067 8),Z5791,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R u120 Z2872 120),(R Z6965 u70 70),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z822,Z4288,Z822,Z822⟩,⟨Z1468,Z5374,Z1468,Z1468⟩,⟨(R u43 Z2251 43),Z6298,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u64 Z3070 64),(R Z7109 u94 94),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3433,Z7405,(R u8 Z158 8)⟩,⟨Z1038,Z4930,Z1038,Z1038⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5525 u87 87),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6758,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨(R u1 Z423 1),Z3639,Z7567,(R u1 Z423 1)⟩,⟨Z1161,Z5027,Z1161,Z1161⟩,⟨Z1943,Z5699,Z1943,Z1943⟩,⟨(R u49 Z2694 49),Z6874,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z615,Z3858,(R Z7783 u94 94),Z615⟩,⟨Z1391,Z5282,Z1391,Z1391⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5825,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2924 113),(R Z6986 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u90 Z924 90),Z4360,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z1513 u94 94),Z5400,(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2301 45),(R Z6414 u94 94),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u109 Z3141 109),(R Z7139 u94 94),(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z3210 u94 94) u128 128),(R Z7295 u16 16),(R u65 Z21 65)⟩,⟨Z989,Z4532,Z989,Z989⟩,⟨Z1580,Z5445,Z1580,Z1580⟩,⟨(R u45 Z2334 45),Z6542,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R u65 Z231 65),Z3506,(R Z7435 u94 94),(R u65 Z231 65)⟩,⟨(R (R Z1094 u81 81) u87 87),Z4956,(R (R Z1094 u81 81) u87 87),(R (R Z1094 u81 81) u87 87)⟩,⟨(R u107 Z1815 107),(R Z5554 u87 87),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2557 113),Z6793,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z500,Z3712,Z7621,Z500⟩,⟨(R u8 Z1218 8),Z5202,(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R Z1994 u70 70),Z5736,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u120 Z2762 120),(R (R Z6922 u16 16) u70 70),(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u94 94),Z4084,(R (R u78 (R Z721 u70 70) 78) u94 94),(R (R u78 (R Z721 u70 70) 78) u94 94)⟩,⟨Z1431,Z5320,Z1431,Z1431⟩,⟨(R u43 Z2214 43),(R Z5994 u94 94),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2984,(R Z7054 u16 16),Z2984,Z2984⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3317,(R Z7328 u16 16),(R u1 Z43 1)⟩,⟨Z1005,Z4616,Z1005,Z1005⟩,⟨(R u127 Z1617 127),Z5466,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2435,Z6658,Z2435,Z2435⟩⟩,⟨⟨(R u8 Z310 8),Z3557,Z7481,(R u8 Z310 8)⟩,⟨Z1110,(R Z4977 u87 87),Z1110,Z1110⟩,⟨Z1862,(R Z5584 u87 87),Z1862,Z1862⟩,⟨Z2628,(R Z6820 u94 94),Z2628,Z2628⟩⟩,⟨⟨(R u107 Z556 107),Z3764,(R Z7656 u94 94),(R u107 Z556 107)⟩,⟨(R Z1306 u81 81),(R Z5225 u87 87),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R Z2047 u111 111),Z5766,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨(R (R Z2809 u56 56) u63 63),(R Z6942 u70 70),(R (R Z2809 u56 56) u63 63),(R (R Z2809 u56 56) u63 63)⟩⟩,⟨⟨(R Z774 u111 111),Z4224,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R u90 Z1450 90),Z5353,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R u107 Z2239 107),(R Z6078 u70 70),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u127 (R u107 Z3037 107) 127),Z7083,(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3378,(R (R Z7363 u16 16) u94 94),(R u65 Z117 65)⟩,⟨Z1025,Z4704,Z1025,Z1025⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨(R u49 Z2502 49),Z6735,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u8 Z365 8),Z3604,(R Z7531 u94 94),(R u8 Z365 8)⟩,⟨Z1149,Z5010,Z1149,Z1149⟩,⟨Z1887,Z5677,Z1887,Z1887⟩,⟨(R u120 Z2667 120),(R Z6851 u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z602,Z3817,Z7748,Z602⟩,⟨Z1360,Z5263,Z1360,Z1360⟩,⟨Z2080,Z5799,Z2080,Z2080⟩,⟨(R u120 Z2879 120),(R Z6969 u70 70),(R u120 Z2879 120),(R u120 Z2879 120)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4328,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1474,Z5379,Z1474,Z1474⟩,⟨(R u107 Z2271 107),Z6350,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3094,Z7115,Z3094,Z3094⟩⟩⟩,⟨⟨⟨Z176,Z3439,Z7411,Z176⟩,⟨Z1042,Z4935,Z1042,Z1042⟩,⟨Z1754,(R Z5530 u87 87),Z1754,Z1754⟩,⟨(R u49 Z2525 49),(R Z6767 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z440 65),Z3653,Z7572,(R u65 Z440 65)⟩,⟨Z1165,Z5033,Z1165,Z1165⟩,⟨Z1962,Z5709,Z1962,Z1962⟩,⟨(R u113 Z2712 113),(R Z6886 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u45 Z631 45),Z3862,(R Z7788 u94 94),(R u45 Z631 45)⟩,⟨Z1401,Z5290,Z1401,Z1401⟩,⟨Z2174,Z5835,Z2174,Z2174⟩,⟨(R u113 Z2937 113),(R Z6999 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z936,(R Z4384 u87 87),Z936,Z936⟩,⟨(R Z1517 u94 94),Z5406,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u45 Z2312 45),Z6430,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u109 Z3150 109),(R Z7143 u94 94),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R Z7302 u16 16),(R u65 Z27 65)⟩,⟨Z993,Z4556,Z993,Z993⟩,⟨Z1589,Z5449,Z1589,Z1589⟩,⟨(R u109 Z2357 109),Z6562,(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3521,Z7449,(R u65 Z239 65)⟩,⟨Z1098,Z4960,Z1098,Z1098⟩,⟨(R u107 Z1828 107),(R Z5560 u87 87),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2576 49),Z6798,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3719,(R Z7643 u94 94),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u120 Z1242 120),(R Z5208 u87 87),(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2017,Z5745,Z2017,Z2017⟩,⟨Z2770,(R (R Z6928 u16 16) u70 70),Z2770,Z2770⟩⟩,⟨⟨(R Z746 u16 16),Z4100,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R Z1435 u26 26),Z5325,(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u43 Z2222 43),Z6007,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u90 Z2988 90),(R (R Z7059 u16 16) u94 94),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3321,(R (R Z7334 u16 16) u94 94),(R u65 Z64 65)⟩,⟨Z1009,Z4628,Z1009,Z1009⟩,⟨Z1627,Z5471,Z1627,Z1627⟩,⟨(R (R Z2482 u111 111) u128 128),(R Z6713 u70 70),(R (R Z2482 u111 111) u128 128),(R (R Z2482 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),Z3575,(R Z7503 u94 94),(R (R Z347 u72 72) u87 87)⟩,⟨Z1114,Z4995,Z1114,Z1114⟩,⟨Z1874,Z5657,Z1874,Z1874⟩,⟨(R Z2651 u56 56),Z6825,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z565,Z3771,Z7667,Z565⟩,⟨(R u90 Z1341 90),Z5247,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2051,Z5772,Z2051,Z2051⟩,⟨(R u127 (R u120 Z2818 120) 127),(R Z6947 u70 70),(R u127 (R u120 Z2818 120) 127),(R u127 (R u120 Z2818 120) 127)⟩⟩,⟨⟨(R u78 Z806 78),Z4244,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R u90 Z1454 90),Z5363,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R u43 Z2243 43),Z6118,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 Z3045 107),Z7091,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3399,(R (R Z7367 u16 16) u94 94),(R u65 Z127 65)⟩,⟨Z1029,Z4921,Z1029,Z1029⟩,⟨(R (R Z1674 u94 94) u128 128),Z5494,(R (R Z1674 u94 94) u128 128),(R (R Z1674 u94 94) u128 128)⟩,⟨(R u113 Z2508 113),(R Z6739 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨(R (R u8 Z374 8) u16 16),Z3614,(R Z7535 u94 94),(R (R u8 Z374 8) u16 16)⟩,⟨Z1153,Z5016,Z1153,Z1153⟩,⟨(R u45 Z1892 45),Z5682,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u120 Z2671 120),Z6857,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨Z607,Z3825,Z7764,Z607⟩,⟨Z1366,Z5269,Z1366,Z1366⟩,⟨(R u120 Z2089 120),Z5808,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R (R u120 Z2888 120) u128 128),(R Z6974 u70 70),(R (R u120 Z2888 120) u128 128),(R (R u120 Z2888 120) u128 128)⟩⟩,⟨⟨(R Z905 u26 26),Z4336,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1492,Z5384,Z1492,Z1492⟩,⟨(R u107 Z2275 107),(R Z6366 u94 94),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3102,(R Z7128 u94 94),Z3102,Z3102⟩⟩⟩,⟨⟨⟨Z187,Z3464,Z7415,Z187⟩,⟨Z1063,Z4941,Z1063,Z1063⟩,⟨Z1769,(R Z5537 u87 87),Z1769,Z1769⟩,⟨(R u49 Z2529 49),(R Z6772 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z459,Z3671,(R Z7579 u94 94),Z459⟩,⟨Z1169,Z5042,Z1169,Z1169⟩,⟨Z1969,Z5714,Z1969,Z1969⟩,⟨(R u113 Z2719 113),(R (R Z6892 u70 70) u94 94),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3868,Z7813,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1408,Z5298,Z1408,Z1408⟩,⟨Z2178,Z5850,Z2178,Z2178⟩,⟨Z2958,(R (R Z7004 u70 70) u94 94),Z2958,Z2958⟩⟩,⟨⟨Z958,(R Z4412 u87 87),Z958,Z958⟩,⟨Z1534,(R Z5419 u87 87),Z1534,Z1534⟩,⟨(R u109 Z2317 109),Z6450,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u64 Z3169 64),Z7152,(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3189,Z7168,(R u1 Z9 1)⟩,⟨Z971,Z4496,Z971,Z971⟩,⟨(R (R Z1545 u14 14) u26 26),(R Z5424 u87 87),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u109 Z2326 109),Z6486,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R Z192 u72 72),Z3491,Z7420,(R Z192 u72 72)⟩,⟨Z1076,Z4946,Z1076,Z1076⟩,⟨Z1779,(R Z5544 u87 87),Z1779,Z1779⟩,⟨(R u113 Z2550 113),(R Z6777 u16 16),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3683,(R Z7599 u94 94),(R (R Z485 u14 14) u26 26)⟩,⟨Z1202,Z5054,Z1202,Z1202⟩,⟨Z1981,Z5722,Z1981,Z1981⟩,⟨Z2734,(R Z6907 u70 70),Z2734,Z2734⟩⟩,⟨⟨(R u109 Z663 109),Z3892,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1418,Z5310,Z1418,Z1418⟩,⟨Z2203,Z5915,Z2203,Z2203⟩,⟨Z2973,(R Z7016 u70 70),Z2973,Z2973⟩⟩⟩,⟨⟨⟨Z35,(R u64 Z3276 64),(R (R Z7311 u16 16) u94 94),Z35⟩,⟨Z998,Z4580,Z998,Z998⟩,⟨(R u127 Z1602 127),Z5457,(R u127 Z1602 127),(R u127 Z1602 127)⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z6586 u94 94),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨(R Z272 u14 14),Z3540,(R Z7457 u94 94),(R Z272 u14 14)⟩,⟨Z1103,(R Z4968 u87 87),Z1103,Z1103⟩,⟨Z1847,(R Z5569 u87 87),Z1847,Z1847⟩,⟨(R u113 Z2603 113),Z6806,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u43 Z531 43),Z3737,Z7648,(R u43 Z531 43)⟩,⟨(R Z1276 u26 26),Z5215,(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z2026,Z5756,Z2026,Z2026⟩,⟨(R u120 Z2775 120),(R Z6934 u70 70),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨Z752,Z4192,Z752,Z752⟩,⟨(R u90 Z1443 90),(R Z5332 u87 87),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u107 Z2228 107),(R Z6046 u70 70),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2993,(R Z7065 u16 16),Z2993,Z2993⟩⟩⟩,⟨⟨⟨Z88,Z3328,(R Z7339 u16 16),Z88⟩,⟨Z1018,Z4656,Z1018,Z1018⟩,⟨Z1636,Z5478,Z1636,Z1636⟩,⟨(R u49 Z2490 49),(R (R Z6722 u70 70) u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R Z352 u87 87),Z3586,(R Z7513 u94 94),(R Z352 u87 87)⟩,⟨Z1134,Z5002,Z1134,Z1134⟩,⟨Z1879,Z5665,Z1879,Z1879⟩,⟨(R u120 Z2660 120),Z6842,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨Z589,Z3797,(R Z7734 u94 94),Z589⟩,⟨(R u90 Z1349 90),Z5253,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2060,Z5781,Z2060,Z2060⟩,⟨(R u120 Z2867 120),(R (R Z6962 u70 70) u94 94),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨(R u78 Z815 78),Z4272,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1464,Z5370,Z1464,Z1464⟩,⟨(R u43 Z2248 43),(R Z6242 u16 16),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u64 Z3063 64),Z7101,(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3418,Z7399,(R u8 Z146 8)⟩,⟨Z1035,Z4927,Z1035,Z1035⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5506,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2515 113),Z6744,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z406,Z3633,Z7547,Z406⟩,⟨Z1158,Z5023,Z1158,Z1158⟩,⟨(R u109 Z1930 109),Z5691,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2681,Z6870,Z2681,Z2681⟩⟩,⟨⟨Z612,Z3847,(R Z7777 u94 94),Z612⟩,⟨Z1385,Z5275,Z1385,Z1385⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5820,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2893,(R Z6979 u70 70),Z2893,Z2893⟩⟩,⟨⟨Z921,Z4349,Z921,Z921⟩,⟨Z1507,Z5394,Z1507,Z1507⟩,⟨(R u45 Z2297 45),Z6402,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨(R u127 (R u109 Z3134 109) 127),Z7134,(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z3207 u94 94) u128 128),(R Z7229 u94 94),(R u1 Z18 1)⟩,⟨(R (R Z985 u81 81) u87 87),Z4520,(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1575,(R Z5429 u87 87),Z1575,Z1575⟩,⟨(R u45 Z2330 45),Z6518,(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨(R u1 Z200 1),Z3498,Z7429,(R u1 Z200 1)⟩,⟨(R (R Z1090 u81 81) u87 87),(R Z4952 u87 87),(R (R Z1090 u81 81) u87 87),(R (R Z1090 u81 81) u87 87)⟩,⟨Z1784,(R Z5549 u87 87),Z1784,Z1784⟩,⟨(R u113 Z2554 113),Z6787,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3707,(R Z7603 u94 94),(R u78 Z496 78)⟩,⟨(R u8 Z1209 8),Z5199,(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R Z1991 u70 70),Z5729,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2758 u56 56),(R (R Z6919 u16 16) u70 70),(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u94 94),(R Z4068 u87 87),(R (R u78 (R Z718 u70 70) 78) u94 94),(R (R u78 (R Z718 u70 70) 78) u94 94)⟩,⟨Z1422,Z5317,Z1422,Z1422⟩,⟨(R u43 Z2211 43),Z5978,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u90 Z2979 90),(R Z7023 u70 70),(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R u64 (R (R Z3286 u56 56) u63 63) 64),(R Z7317 u16 16),(R u1 Z40 1)⟩,⟨Z1002,Z4600,Z1002,Z1002⟩,⟨Z1610,Z5462,Z1610,Z1610⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6634,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u8 Z305 8),Z3547,Z7468,(R u8 Z305 8)⟩,⟨Z1107,(R Z4973 u87 87),Z1107,Z1107⟩,⟨Z1856,(R Z5575 u87 87),Z1856,Z1856⟩,⟨(R u113 Z2616 113),Z6812,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3760,(R Z7653 u94 94),(R u107 Z548 107)⟩,⟨(R u90 Z1284 90),Z5220,(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2043 u111 111),Z5762,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2785,(R Z6938 u70 70),Z2785,Z2785⟩⟩,⟨⟨Z767,Z4212,Z767,Z767⟩,⟨Z1447,(R Z5337 u87 87),Z1447,Z1447⟩,⟨(R u107 Z2233 107),(R Z6062 u70 70),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7074,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3373,(R Z7356 u16 16),(R u1 Z102 1)⟩,⟨Z1022,Z4684,Z1022,Z1022⟩,⟨(R Z1646 u16 16),Z5483,(R Z1646 u16 16),(R Z1646 u16 16)⟩,⟨(R u49 Z2495 49),(R Z6732 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u8 Z359 8),Z3599,Z7526,(R u8 Z359 8)⟩,⟨(R (R Z1145 u70 70) u94 94),Z5006,(R (R Z1145 u70 70) u94 94),(R (R Z1145 u70 70) u94 94)⟩,⟨Z1884,Z5672,Z1884,Z1884⟩,⟨Z2664,Z6846,Z2664,Z2664⟩⟩,⟨⟨Z596,Z3813,(R Z7738 u94 94),Z596⟩,⟨(R (R u90 Z1356 90) u94 94),Z5259,(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2076,Z5793,Z2076,Z2076⟩,⟨(R u120 Z2873 120),(R Z6966 u70 70),(R u120 Z2873 120),(R u120 Z2873 120)⟩⟩,⟨⟨(R Z828 u72 72),Z4296,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1471,Z5375,Z1471,Z1471⟩,⟨(R u43 Z2252 43),Z6302,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u64 Z3071 64),Z7110,(R u64 Z3071 64),(R u64 Z3071 64)⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3434,Z7406,(R u8 Z159 8)⟩,⟨Z1039,Z4931,Z1039,Z1039⟩,⟨Z1731,(R Z5526 u87 87),Z1731,Z1731⟩,⟨Z2522,(R Z6764 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z429,Z3641,Z7568,Z429⟩,⟨Z1162,Z5029,Z1162,Z1162⟩,⟨Z1955,Z5700,Z1955,Z1955⟩,⟨(R u49 Z2699 49),Z6876,(R u49 Z2699 49),(R u49 Z2699 49)⟩⟩,⟨⟨Z616,Z3859,(R Z7784 u94 94),Z616⟩,⟨Z1392,Z5283,Z1392,Z1392⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5826,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2928 113),(R (R Z6992 u70 70) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u90 Z926 90),Z4364,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1514 u94 94),Z5401,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2306 45),Z6418,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7140 u94 94),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u127 Z3250 127),(R Z7297 u16 16),(R u65 Z23 65)⟩,⟨Z990,Z4536,Z990,Z990⟩,⟨Z1583,Z5446,Z1583,Z1583⟩,⟨(R u45 Z2335 45),Z6550,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R u65 Z232 65),Z3512,(R Z7444 u94 94),(R u65 Z232 65)⟩,⟨Z1095,Z4957,Z1095,Z1095⟩,⟨(R u107 Z1818 107),(R Z5556 u87 87),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2558 113),Z6794,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3715,Z7623,(R u90 Z501 90)⟩,⟨(R Z1223 u56 56),Z5203,(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R Z1995 u70 70),Z5740,(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u120 Z2763 120),(R (R (R Z6923 u16 16) u70 70) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z4088,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨Z1432,Z5321,Z1432,Z1432⟩,⟨(R u43 Z2216 43),Z6002,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u90 Z2985 90),(R Z7055 u16 16),(R u90 Z2985 90),(R u90 Z2985 90)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3318,(R Z7329 u16 16),(R u1 Z44 1)⟩,⟨Z1006,Z4621,Z1006,Z1006⟩,⟨(R Z1619 u87 87),Z5467,(R Z1619 u87 87),(R Z1619 u87 87)⟩,⟨(R Z2457 u16 16),Z6674,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z320,Z3559,Z7489,Z320⟩,⟨Z1111,Z4991,Z1111,Z1111⟩,⟨Z1863,Z5653,Z1863,Z1863⟩,⟨Z2648,Z6821,Z2648,Z2648⟩⟩,⟨⟨(R u107 Z557 107),Z3765,(R Z7657 u94 94),(R u107 Z557 107)⟩,⟨(R u90 Z1335 90),(R Z5230 u87 87),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2048 u111 111),Z5768,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R Z2810 u56 56),(R Z6943 u70 70),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨(R Z775 u111 111),Z4228,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R u90 Z1451 90),Z5358,(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨(R u107 Z2240 107),(R Z6082 u70 70),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3041 107),Z7085,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3392,(R (R Z7364 u16 16) u94 94),(R u65 Z118 65)⟩,⟨Z1026,Z4721,Z1026,Z1026⟩,⟨Z1668,Z5489,Z1668,Z1668⟩,⟨(R u49 Z2505 49),Z6736,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u8 Z366 8),Z3606,(R Z7532 u94 94),(R u8 Z366 8)⟩,⟨Z1150,Z5012,Z1150,Z1150⟩,⟨Z1888,Z5678,Z1888,Z1888⟩,⟨Z2668,(R Z6852 u94 94),Z2668,Z2668⟩⟩,⟨⟨Z603,Z3818,Z7750,Z603⟩,⟨Z1361,Z5265,Z1361,Z1361⟩,⟨(R u120 Z2081 120),Z5800,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2882 120),(R Z6971 u70 70),(R u120 Z2882 120),(R u120 Z2882 120)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4329,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1475,Z5380,Z1475,Z1475⟩,⟨(R u107 Z2272 107),Z6354,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3099 u128 128),Z7116,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨Z177,Z3460,Z7412,Z177⟩,⟨Z1044,Z4937,Z1044,Z1044⟩,⟨Z1755,(R Z5532 u87 87),Z1755,Z1755⟩,⟨(R u49 Z2526 49),(R Z6769 u16 16),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z446 65),Z3654,Z7573,(R u65 Z446 65)⟩,⟨Z1166,Z5034,Z1166,Z1166⟩,⟨Z1964,Z5710,Z1964,Z1964⟩,⟨(R u113 Z2713 113),(R Z6888 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u45 Z634 45),Z3863,(R Z7789 u94 94),(R u45 Z634 45)⟩,⟨Z1403,Z5293,Z1403,Z1403⟩,⟨Z2175,Z5841,Z2175,Z2175⟩,⟨Z2942,(R (R Z7001 u70 70) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z941,(R Z4392 u87 87),Z941,Z941⟩,⟨Z1521,Z5409,Z1521,Z1521⟩,⟨(R u109 Z2314 109),Z6434,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u109 Z3151 109),Z7147,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R Z7303 u16 16),(R u65 Z28 65)⟩,⟨Z994,Z4560,Z994,Z994⟩,⟨(R Z1594 u63 63),Z5451,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u109 Z2358 109),(R Z6570 u94 94),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨(R Z244 u70 70),Z3522,Z7451,(R Z244 u70 70)⟩,⟨Z1099,Z4961,Z1099,Z1099⟩,⟨Z1833,(R Z5561 u87 87),Z1833,Z1833⟩,⟨(R u49 Z2578 49),Z6800,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u90 Z505 90),Z3721,Z7644,(R u90 Z505 90)⟩,⟨(R u120 Z1245 120),Z5210,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2018,Z5750,Z2018,Z2018⟩,⟨(R u120 Z2771 120),(R (R Z6929 u16 16) u70 70),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R Z747 u16 16),Z4103,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R Z1439 u26 26),(R Z5328 u87 87),(R Z1439 u26 26),(R Z1439 u26 26)⟩,⟨(R u43 Z2223 43),Z6014,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2989,(R Z7060 u16 16),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3322,(R Z7335 u16 16),(R u65 Z65 65)⟩,⟨Z1010,Z4632,Z1010,Z1010⟩,⟨(R u64 Z1629 64),Z5473,(R u64 Z1629 64),(R u64 Z1629 64)⟩,⟨(R Z2483 u111 111),(R (R Z6715 u16 16) u70 70),(R Z2483 u111 111),(R Z2483 u111 111)⟩⟩,⟨⟨(R Z348 u72 72),Z3578,Z7504,(R Z348 u72 72)⟩,⟨Z1115,Z4996,Z1115,Z1115⟩,⟨Z1875,Z5658,Z1875,Z1875⟩,⟨Z2652,Z6827,Z2652,Z2652⟩⟩,⟨⟨Z579,Z3774,Z7680,Z579⟩,⟨(R u90 Z1342 90),Z5248,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u8 Z2053 8),Z5774,(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨(R u120 Z2819 120),(R (R Z6950 u70 70) u94 94),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u78 Z807 78),Z4248,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u90 Z1455 90),Z5364,(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨(R u43 Z2244 43),Z6126,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3052,Z7092,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3403,(R (R Z7368 u16 16) u94 94),(R u65 Z128 65)⟩,⟨Z1030,Z4922,Z1030,Z1030⟩,⟨(R (R Z1675 u94 94) u128 128),Z5496,(R (R Z1675 u94 94) u128 128),(R (R Z1675 u94 94) u128 128)⟩,⟨(R u113 Z2509 113),Z6740,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3615,(R Z7536 u94 94),(R (R u8 Z375 8) u16 16)⟩,⟨Z1154,Z5018,Z1154,Z1154⟩,⟨(R u45 Z1905 45),Z5684,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u120 Z2672 120),Z6863,(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨Z608,Z3830,(R Z7770 u94 94),Z608⟩,⟨Z1371,Z5270,Z1371,Z1371⟩,⟨(R u120 Z2092 120),Z5809,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u120 Z2889 120),(R Z6975 u70 70),(R u120 Z2889 120),(R u120 Z2889 120)⟩⟩,⟨⟨Z906,Z4337,Z906,Z906⟩,⟨Z1503,Z5385,Z1503,Z1503⟩,⟨(R u107 Z2276 107),Z6374,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3103 u128 128),Z7129,(R Z3103 u128 128),(R Z3103 u128 128)⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3465,Z7416,(R Z188 u72 72)⟩,⟨Z1064,Z4942,Z1064,Z1064⟩,⟨Z1770,(R Z5539 u87 87),Z1770,Z1770⟩,⟨(R u49 Z2530 49),(R Z6773 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z463,Z3672,(R Z7588 u94 94),Z463⟩,⟨Z1172,Z5044,Z1172,Z1172⟩,⟨Z1970,Z5715,Z1970,Z1970⟩,⟨(R u113 Z2720 113),(R Z6895 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3875,Z7818,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1409,Z5300,Z1409,Z1409⟩,⟨Z2179,Z5854,Z2179,Z2179⟩,⟨(R Z2968 u26 26),(R (R Z7005 u70 70) u94 94),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z959,(R Z4416 u87 87),Z959,Z959⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z5420 u87 87),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u109 Z2322 109),Z6454,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u64 Z3171 64),Z7155,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3201,(R Z7206 u94 94),(R u1 Z11 1)⟩,⟨Z972,Z4504,Z972,Z972⟩,⟨Z1572,(R Z5425 u87 87),Z1572,Z1572⟩,⟨(R u109 Z2327 109),Z6494,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z193 u72 72),Z3493,Z7424,(R Z193 u72 72)⟩,⟨Z1077,Z4947,Z1077,Z1077⟩,⟨Z1780,(R Z5545 u87 87),Z1780,Z1780⟩,⟨(R u113 Z2551 113),Z6779,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z486 78),Z3684,(R Z7600 u94 94),(R u78 Z486 78)⟩,⟨(R u8 Z1204 8),Z5193,(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨Z1983,Z5723,Z1983,Z1983⟩,⟨Z2754,(R (R Z6908 u70 70) u94 94),Z2754,Z2754⟩⟩,⟨⟨(R u109 Z664 109),Z4056,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1419,(R Z5313 u87 87),Z1419,Z1419⟩,⟨Z2204,(R Z5954 u70 70),Z2204,Z2204⟩,⟨Z2975,(R Z7017 u70 70),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R u64 Z3277 64),(R Z7312 u16 16),(R u1 Z37 1)⟩,⟨Z999,Z4584,Z999,Z999⟩,⟨Z1604,Z5458,Z1604,Z1604⟩,⟨(R u109 Z2363 109),(R Z6590 u94 94),(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z300,Z3542,(R Z7458 u94 94),Z300⟩,⟨Z1104,(R Z4969 u87 87),Z1104,Z1104⟩,⟨Z1849,(R Z5570 u87 87),Z1849,Z1849⟩,⟨(R u113 Z2604 113),Z6808,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z542 107),Z3756,Z7649,(R u107 Z542 107)⟩,⟨(R Z1278 u26 26),Z5216,(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2029,Z5758,Z2029,Z2029⟩,⟨(R u120 Z2776 120),(R Z6935 u70 70),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨Z756,Z4196,Z756,Z756⟩,⟨Z1444,(R Z5333 u87 87),Z1444,Z1444⟩,⟨(R u107 Z2229 107),(R Z6050 u70 70),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2999,(R Z7066 u16 16),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3337,(R Z7340 u16 16),(R u1 Z91 1)⟩,⟨Z1019,Z4664,Z1019,Z1019⟩,⟨(R u64 Z1638 64),Z5479,(R u64 Z1638 64),(R u64 Z1638 64)⟩,⟨(R u49 Z2491 49),(R Z6725 u70 70),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u8 Z354 8),Z3587,(R Z7522 u94 94),(R u8 Z354 8)⟩,⟨(R (R Z1142 u70 70) u94 94),Z5003,(R (R Z1142 u70 70) u94 94),(R (R Z1142 u70 70) u94 94)⟩,⟨Z1881,Z5667,Z1881,Z1881⟩,⟨(R u120 Z2661 120),Z6843,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z590 u16 16),Z3800,(R Z7735 u94 94),(R Z590 u16 16)⟩,⟨(R u90 Z1353 90),Z5255,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u8 Z2062 8),Z5786,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨(R u120 Z2869 120),(R Z6963 u70 70),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R u78 Z816 78),Z4276,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1466,Z5371,Z1466,Z1466⟩,⟨(R u43 Z2249 43),(R Z6254 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u64 Z3065 64),Z7104,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3420,Z7401,(R u8 Z147 8)⟩,⟨Z1036,Z4928,Z1036,Z1036⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5521 u87 87),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2516 113),Z6745,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3635,Z7552,(R u1 Z414 1)⟩,⟨Z1159,Z5024,Z1159,Z1159⟩,⟨(R u109 Z1931 109),Z5693,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2682 49),Z6871,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z613,Z3848,(R Z7778 u94 94),Z613⟩,⟨Z1387,Z5277,Z1387,Z1387⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5821,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u49 Z2902 49),(R Z6980 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z922,Z4351,Z922,Z922⟩,⟨Z1509,Z5395,Z1509,Z1509⟩,⟨(R u45 Z2298 45),Z6406,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u109 Z3137 109),(R Z7137 u94 94),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z3208 u94 94) u128 128),Z7253,(R u65 Z19 65)⟩,⟨(R Z986 u81 81),Z4524,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1577,Z5443,Z1577,Z1577⟩,⟨(R u45 Z2331 45),Z6526,(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨(R u1 Z201 1),Z3500,Z7430,(R u1 Z201 1)⟩,⟨(R (R Z1091 u81 81) u87 87),Z4954,(R (R Z1091 u81 81) u87 87),(R (R Z1091 u81 81) u87 87)⟩,⟨(R u43 Z1789 43),(R Z5551 u87 87),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2555 113),Z6788,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3708,Z7608,(R u90 (R u78 Z497 78) 90)⟩,⟨(R u8 Z1213 8),Z5200,(R u8 Z1213 8),(R u8 Z1213 8)⟩,⟨(R Z1992 u70 70),Z5730,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2759,(R (R Z6920 u16 16) u70 70),Z2759,Z2759⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),Z4076,(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨Z1423,Z5318,Z1423,Z1423⟩,⟨(R u43 Z2212 43),Z5986,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u90 Z2982 90),(R Z7027 u70 70),(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u64 (R (R Z3288 u56 56) u63 63) 64),(R Z7320 u16 16),(R u1 Z41 1)⟩,⟨Z1003,Z4604,Z1003,Z1003⟩,⟨(R u127 Z1611 127),Z5464,(R u127 Z1611 127),(R u127 Z1611 127)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6638,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R u8 Z308 8),Z3553,Z7474,(R u8 Z308 8)⟩,⟨Z1108,(R Z4974 u87 87),Z1108,Z1108⟩,⟨Z1858,(R Z5578 u87 87),Z1858,Z1858⟩,⟨(R u113 Z2617 113),Z6814,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3761,(R Z7654 u94 94),(R u107 Z551 107)⟩,⟨(R u90 Z1286 90),(R Z5223 u87 87),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R Z2044 u111 111),Z5763,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2787,(R Z6940 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R Z772 u111 111),Z4216,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1448,(R Z5338 u87 87),Z1448,Z1448⟩,⟨(R u107 Z2234 107),(R (R Z6066 u70 70) u94 94),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3033 107),Z7076,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3375,(R Z7357 u16 16),(R u65 Z115 65)⟩,⟨Z1023,Z4688,Z1023,Z1023⟩,⟨Z1656,Z5485,Z1656,Z1656⟩,⟨(R u49 Z2496 49),Z6733,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u8 Z360 8),Z3601,Z7527,(R u8 Z360 8)⟩,⟨(R (R Z1146 u70 70) u94 94),Z5007,(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨Z1885,Z5673,Z1885,Z1885⟩,⟨(R u120 Z2665 120),(R Z6849 u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨Z597,Z3814,(R Z7739 u94 94),Z597⟩,⟨(R (R u90 Z1358 90) u94 94),Z5260,(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2077,Z5794,Z2077,Z2077⟩,⟨(R u120 Z2876 120),(R Z6967 u70 70),(R u120 Z2876 120),(R u120 Z2876 120)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4316 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1472,Z5376,Z1472,Z1472⟩,⟨(R u107 Z2269 107),(R Z6314 u94 94),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3076,Z7112,Z3076,Z3076⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3436,Z7407,(R u8 Z160 8)⟩,⟨Z1040,Z4932,Z1040,Z1040⟩,⟨Z1742,(R Z5527 u87 87),Z1742,Z1742⟩,⟨(R u49 Z2523 49),(R Z6765 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z434 65),Z3651,(R Z7569 u94 94),(R u65 Z434 65)⟩,⟨Z1163,Z5030,Z1163,Z1163⟩,⟨Z1956,Z5705,Z1956,Z1956⟩,⟨(R u49 Z2700 49),Z6879,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨Z617,Z3860,(R Z7785 u94 94),Z617⟩,⟨Z1397,Z5286,Z1397,Z1397⟩,⟨Z2155,Z5829,Z2155,Z2155⟩,⟨(R u113 Z2930 113),(R Z6994 u70 70),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u90 Z927 90),(R Z4376 u87 87),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1515 u94 94),Z5403,(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2308 45),Z6422,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R Z7141 u94 94),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u127 Z3252 127),(R (R Z7298 u16 16) u94 94),(R u65 Z24 65)⟩,⟨Z991,Z4544,Z991,Z991⟩,⟨Z1584,Z5447,Z1584,Z1584⟩,⟨(R u45 Z2337 45),Z6554,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R u65 Z233 65),Z3517,Z7447,(R u65 Z233 65)⟩,⟨Z1096,Z4958,Z1096,Z1096⟩,⟨(R u107 Z1819 107),(R Z5557 u87 87),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2574,Z6796,Z2574,Z2574⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3716,Z7628,(R u90 (R u78 Z502 78) 90)⟩,⟨Z1238,Z5205,Z1238,Z1238⟩,⟨Z1996,Z5741,Z1996,Z1996⟩,⟨(R u120 Z2764 120),(R (R Z6924 u16 16) u70 70),(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u94 94),Z4092,(R (R u78 (R Z723 u70 70) 78) u94 94),(R (R u78 (R Z723 u70 70) 78) u94 94)⟩,⟨Z1433,Z5322,Z1433,Z1433⟩,⟨(R u43 Z2217 43),Z6005,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2986,(R Z7056 u16 16),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3319,(R Z7332 u16 16),(R u1 Z45 1)⟩,⟨Z1007,Z4623,Z1007,Z1007⟩,⟨Z1625,Z5468,Z1625,Z1625⟩,⟨Z2476,Z6682,Z2476,Z2476⟩⟩,⟨⟨Z341,Z3572,(R Z7492 u94 94),Z341⟩,⟨Z1112,Z4992,Z1112,Z1112⟩,⟨Z1866,Z5654,Z1866,Z1866⟩,⟨(R Z2649 u56 56),Z6823,(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u107 Z558 107),Z3767,(R Z7658 u94 94),(R u107 Z558 107)⟩,⟨(R u90 Z1336 90),(R Z5232 u87 87),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2049,Z5769,Z2049,Z2049⟩,⟨(R u127 (R u120 Z2815 120) 127),(R Z6944 u70 70),(R u127 (R u120 Z2815 120) 127),(R u127 (R u120 Z2815 120) 127)⟩⟩,⟨⟨(R Z776 u111 111),Z4232,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u90 Z1452 90),Z5360,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6086 u70 70),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7086 u94 94),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3394,(R (R Z7365 u16 16) u94 94),(R u65 Z125 65)⟩,⟨Z1027,Z4723,Z1027,Z1027⟩,⟨(R Z1672 u94 94),Z5491,(R Z1672 u94 94),(R Z1672 u94 94)⟩,⟨(R u113 Z2506 113),Z6737,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R u8 Z369 8),Z3612,(R Z7533 u94 94),(R u8 Z369 8)⟩,⟨Z1151,Z5013,Z1151,Z1151⟩,⟨Z1889,Z5680,Z1889,Z1889⟩,⟨Z2669,(R Z6853 u94 94),Z2669,Z2669⟩⟩,⟨⟨Z604,Z3821,Z7754,Z604⟩,⟨Z1362,Z5266,Z1362,Z1362⟩,⟨(R u120 Z2083 120),Z5802,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 Z2885 120),(R Z6972 u70 70),(R u120 Z2885 120),(R u120 Z2885 120)⟩⟩,⟨⟨Z883,Z4331,Z883,Z883⟩,⟨Z1477,Z5382,Z1477,Z1477⟩,⟨(R u107 Z2273 107),Z6358,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3100 u128 128),Z7120,(R Z3100 u128 128),(R Z3100 u128 128)⟩⟩⟩,⟨⟨⟨Z182,Z3462,Z7413,Z182⟩,⟨Z1056,(R Z4938 u87 87),Z1056,Z1056⟩,⟨Z1756,(R Z5533 u87 87),Z1756,Z1756⟩,⟨(R u49 Z2527 49),(R (R Z6770 u16 16) u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z449 65),Z3656,Z7574,(R u65 Z449 65)⟩,⟨Z1167,Z5039,Z1167,Z1167⟩,⟨Z1965,Z5711,Z1965,Z1965⟩,⟨(R u113 Z2714 113),(R Z6889 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3864,(R Z7791 u94 94),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1404,Z5295,Z1404,Z1404⟩,⟨Z2176,Z5844,Z2176,Z2176⟩,⟨Z2946,(R (R Z7002 u70 70) u94 94),Z2946,Z2946⟩⟩,⟨⟨Z954,(R Z4396 u87 87),Z954,Z954⟩,⟨Z1523,Z5410,Z1523,Z1523⟩,⟨(R u109 Z2315 109),Z6438,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3158,Z7149,Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z7307 u16 16),(R u65 Z30 65)⟩,⟨Z995,Z4564,Z995,Z995⟩,⟨(R Z1597 u63 63),Z5452,(R Z1597 u63 63),(R Z1597 u63 63)⟩,⟨(R u109 (R u78 Z2359 78) 109),(R Z6574 u94 94),(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨(R u8 Z250 8),Z3525,(R Z7453 u94 94),(R u8 Z250 8)⟩,⟨Z1100,Z4963,Z1100,Z1100⟩,⟨Z1837,(R Z5563 u87 87),Z1837,Z1837⟩,⟨(R u49 Z2579 49),Z6801,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z512,Z3724,Z7645,Z512⟩,⟨(R (R Z1248 u72 72) u87 87),Z5212,(R (R Z1248 u72 72) u87 87),(R (R Z1248 u72 72) u87 87)⟩,⟨Z2020,Z5753,Z2020,Z2020⟩,⟨(R u120 Z2772 120),(R (R Z6930 u16 16) u70 70),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R Z748 u16 16),Z4104,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u90 Z1440 90),(R Z5329 u87 87),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2224 43),Z6022,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u90 Z2990 90),(R Z7061 u16 16),(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3324,(R Z7336 u16 16),(R u65 Z69 65)⟩,⟨Z1014,Z4640,Z1014,Z1014⟩,⟨Z1630,Z5474,Z1630,Z1630⟩,⟨(R (R Z2484 u111 111) u128 128),(R Z6716 u70 70),(R (R Z2484 u111 111) u128 128),(R (R Z2484 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),Z3581,Z7506,(R (R Z349 u72 72) u87 87)⟩,⟨Z1122,Z4997,Z1122,Z1122⟩,⟨Z1876,Z5660,Z1876,Z1876⟩,⟨(R Z2653 u56 56),(R Z6830 u94 94),(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z586 u16 16),Z3793,Z7683,(R Z586 u16 16)⟩,⟨(R u90 Z1343 90),Z5249,(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z2054,Z5776,Z2054,Z2054⟩,⟨(R u127 (R u120 Z2821 120) 127),(R Z6959 u70 70),(R u127 (R u120 Z2821 120) 127),(R u127 (R u120 Z2821 120) 127)⟩⟩,⟨⟨Z809,Z4256,Z809,Z809⟩,⟨Z1457,Z5366,Z1457,Z1457⟩,⟨(R u43 Z2245 43),Z6130,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u64 Z3057 64),Z7095,(R u64 Z3057 64),(R u64 Z3057 64)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3412,(R Z7372 u16 16),(R u65 Z130 65)⟩,⟨Z1031,(R Z4923 u87 87),Z1031,Z1031⟩,⟨(R Z1676 u128 128),Z5497,(R Z1676 u128 128),(R Z1676 u128 128)⟩,⟨(R u113 Z2511 113),Z6741,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z3616,(R Z7537 u94 94),(R (R u8 Z377 8) u16 16)⟩,⟨Z1155,Z5019,Z1155,Z1155⟩,⟨(R u109 Z1918 109),Z5685,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u120 Z2673 120),Z6864,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z609,Z3842,(R Z7772 u94 94),Z609⟩,⟨Z1381,Z5271,Z1381,Z1381⟩,⟨(R Z2097 u72 72),Z5814,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R (R u120 Z2890 120) u128 128),(R Z6976 u70 70),(R (R u120 Z2890 120) u128 128),(R (R u120 Z2890 120) u128 128)⟩⟩,⟨⟨(R Z907 u26 26),Z4340,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1504,Z5387,Z1504,Z1504⟩,⟨(R u107 Z2277 107),Z6378,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R Z3104 u128 128),Z7131,(R Z3104 u128 128),(R Z3104 u128 128)⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3467,Z7417,(R Z189 u72 72)⟩,⟨Z1065,Z4943,Z1065,Z1065⟩,⟨Z1772,(R Z5540 u87 87),Z1772,Z1772⟩,⟨(R u49 Z2531 49),(R Z6774 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z474,Z3675,Z7593,Z474⟩,⟨Z1173,Z5045,Z1173,Z1173⟩,⟨Z1972,Z5717,Z1972,Z1972⟩,⟨(R u113 Z2725 113),(R Z6897 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u109 Z657 109),Z3881,Z7833,(R u109 Z657 109)⟩,⟨Z1410,Z5301,Z1410,Z1410⟩,⟨Z2196,Z5855,Z2196,Z2196⟩,⟨(R Z2970 u26 26),(R (R Z7006 u70 70) u94 94),(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z960,Z4472,Z960,Z960⟩,⟨(R Z1541 u26 26),(R Z5421 u87 87),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u109 Z2323 109),(R Z6458 u94 94),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u64 Z3173 64),Z7158,(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z3205 u128 128),Z7215,(R u1 Z12 1)⟩,⟨(R (R Z983 u81 81) u87 87),Z4508,(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1573,(R Z5426 u87 87),Z1573,Z1573⟩,⟨(R (R u109 Z2328 109) u111 111),Z6506,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z194,Z3495,(R Z7425 u94 94),Z194⟩,⟨Z1088,Z4949,Z1088,Z1088⟩,⟨Z1781,(R Z5546 u87 87),Z1781,Z1781⟩,⟨(R u113 Z2552 113),Z6781,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3686,(R Z7601 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨Z1206,(R Z5194 u87 87),Z1206,Z1206⟩,⟨Z1986,Z5725,Z1986,Z1986⟩,⟨(R Z2756 u56 56),(R (R Z6917 u16 16) u70 70),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R u78 Z698 78),Z4060,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1420,Z5315,Z1420,Z1420⟩,⟨Z2206,(R Z5965 u16 16),Z2206,Z2206⟩,⟨(R u90 Z2976 90),(R Z7018 u70 70),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u64 Z3280 64),(R Z7314 u16 16),(R u1 Z38 1)⟩,⟨Z1000,Z4592,Z1000,Z1000⟩,⟨(R u127 Z1605 127),Z5459,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z6594 u94 94),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R u8 Z302 8),Z3545,(R Z7459 u94 94),(R u8 Z302 8)⟩,⟨Z1105,(R Z4970 u87 87),Z1105,Z1105⟩,⟨Z1850,(R Z5572 u87 87),Z1850,Z1850⟩,⟨(R u113 Z2605 113),(R Z6809 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z545 107),Z3758,Z7650,(R u107 Z545 107)⟩,⟨(R Z1279 u26 26),Z5217,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2032,Z5759,Z2032,Z2032⟩,⟨Z2778,(R Z6936 u70 70),Z2778,Z2778⟩⟩,⟨⟨Z758,(R Z4200 u87 87),Z758,Z758⟩,⟨Z1445,(R Z5334 u87 87),Z1445,Z1445⟩,⟨(R u107 Z2230 107),(R Z6054 u70 70),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u43 Z3009 43),Z7069,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3339,(R Z7354 u16 16),(R u1 Z92 1)⟩,⟨Z1020,Z4668,Z1020,Z1020⟩,⟨(R u64 Z1640 64),Z5481,(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2492 49),(R Z6726 u70 70),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u8 Z356 8),Z3591,Z7523,(R u8 Z356 8)⟩,⟨(R Z1143 u94 94),Z5004,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1882,Z5669,Z1882,Z1882⟩,⟨Z2662,Z6844,Z2662,Z2662⟩⟩,⟨⟨(R Z591 u16 16),Z3810,(R Z7736 u94 94),(R Z591 u16 16)⟩,⟨(R (R u90 Z1354 90) u94 94),Z5256,(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R u8 Z2064 8),Z5790,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨(R u120 Z2870 120),(R Z6964 u70 70),(R u120 Z2870 120),(R u120 Z2870 120)⟩⟩,⟨⟨(R u78 Z819 78),Z4280,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1467,Z5373,Z1467,Z1467⟩,⟨(R u43 Z2250 43),(R (R Z6258 u16 16) u94 94),(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3067,Z7108,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3432,(R Z7402 u94 94),(R u8 Z152 8)⟩,⟨Z1037,Z4929,Z1037,Z1037⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5522 u87 87),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2518 113),(R Z6755 u94 94),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z420 1),Z3637,Z7562,(R u1 Z420 1)⟩,⟨Z1160,Z5026,Z1160,Z1160⟩,⟨Z1939,Z5696,Z1939,Z1939⟩,⟨(R u49 Z2688 49),Z6872,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z614,Z3854,(R Z7782 u94 94),Z614⟩,⟨Z1388,Z5280,Z1388,Z1388⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5823,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2921 113),(R (R Z6983 u70 70) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u90 Z923 90),Z4352,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1510,Z5398,Z1510,Z1510⟩,⟨(R u45 Z2299 45),Z6410,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u109 Z3139 109),(R Z7138 u94 94),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z3209 u94 94),(R Z7294 u16 16),(R u65 Z20 65)⟩,⟨(R (R Z988 u81 81) u87 87),Z4528,(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1578,Z5444,Z1578,Z1578⟩,⟨(R u45 Z2332 45),(R Z6534 u94 94),(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨(R u1 Z206 1),Z3501,Z7432,(R u1 Z206 1)⟩,⟨(R Z1093 u81 81),Z4955,(R Z1093 u81 81),(R Z1093 u81 81)⟩,⟨Z1807,(R Z5552 u87 87),Z1807,Z1807⟩,⟨(R u113 Z2556 113),Z6789,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3710,Z7619,(R u78 Z498 78)⟩,⟨(R u8 Z1215 8),Z5201,(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R Z1993 u70 70),Z5735,(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2760 u56 56),(R (R Z6921 u16 16) u70 70),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R (R u78 Z720 78) u94 94),Z4080,(R (R u78 Z720 78) u94 94),(R (R u78 Z720 78) u94 94)⟩,⟨Z1430,Z5319,Z1430,Z1430⟩,⟨(R u43 Z2213 43),Z5990,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2983,(R Z7032 u70 70),Z2983,Z2983⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R u64 (R (R Z3289 u56 56) u63 63) 64),(R (R Z7323 u16 16) u94 94),(R u1 Z42 1)⟩,⟨Z1004,Z4612,Z1004,Z1004⟩,⟨(R u127 Z1614 127),Z5465,(R u127 Z1614 127),(R u127 Z1614 127)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6646,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u8 Z309 8),Z3555,Z7479,(R u8 Z309 8)⟩,⟨Z1109,(R Z4976 u87 87),Z1109,Z1109⟩,⟨Z1859,(R Z5579 u87 87),Z1859,Z1859⟩,⟨Z2626,Z6819,Z2626,Z2626⟩⟩,⟨⟨(R u107 Z554 107),Z3763,(R Z7655 u94 94),(R u107 Z554 107)⟩,⟨(R u90 Z1287 90),(R Z5224 u87 87),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R Z2046 u111 111),Z5765,(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R (R Z2808 u56 56) u63 63),(R Z6941 u70 70),(R (R Z2808 u56 56) u63 63),(R (R Z2808 u56 56) u63 63)⟩⟩,⟨⟨(R Z773 u111 111),Z4220,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1449,Z5352,Z1449,Z1449⟩,⟨(R u107 Z2238 107),(R Z6074 u70 70),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u107 Z3035 107),Z7078,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3376,(R Z7360 u16 16),(R u65 Z116 65)⟩,⟨Z1024,Z4700,Z1024,Z1024⟩,⟨Z1657,Z5486,Z1657,Z1657⟩,⟨(R u49 Z2499 49),Z6734,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u8 Z363 8),Z3602,Z7529,(R u8 Z363 8)⟩,⟨(R (R Z1147 u70 70) u94 94),Z5009,(R (R Z1147 u70 70) u94 94),(R (R Z1147 u70 70) u94 94)⟩,⟨Z1886,Z5675,Z1886,Z1886⟩,⟨(R u120 Z2666 120),(R Z6850 u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z599,Z3816,Z7742,Z599⟩,⟨(R (R u90 Z1359 90) u94 94),Z5262,(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨(R u120 Z2078 120),Z5797,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2878 120),(R Z6968 u70 70),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4324,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1473,Z5377,Z1473,Z1473⟩,⟨(R u107 Z2270 107),Z6334,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3092,Z7114,Z3092,Z3092⟩⟩⟩,⟨⟨⟨Z161,Z3437,Z7409,Z161⟩,⟨Z1041,Z4934,Z1041,Z1041⟩,⟨Z1746,(R Z5529 u87 87),Z1746,Z1746⟩,⟨(R u49 Z2524 49),(R Z6766 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u65 Z437 65),Z3652,Z7571,(R u65 Z437 65)⟩,⟨Z1164,Z5031,Z1164,Z1164⟩,⟨Z1959,Z5708,Z1959,Z1959⟩,⟨(R u113 Z2708 113),(R (R Z6885 u16 16) u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z618,Z3861,(R Z7787 u94 94),Z618⟩,⟨Z1400,Z5289,Z1400,Z1400⟩,⟨Z2172,Z5830,Z2172,Z2172⟩,⟨(R u113 Z2934 113),(R Z6997 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z932 u81 81),(R Z4380 u87 87),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R Z1516 u94 94),Z5405,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u45 Z2310 45),Z6426,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u127 (R u109 Z3147 109) 127),(R Z7142 u94 94),(R u127 (R u109 Z3147 109) 127),(R u127 (R u109 Z3147 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u127 Z3255 127),(R Z7301 u16 16),(R u65 Z25 65)⟩,⟨Z992,Z4548,Z992,Z992⟩,⟨Z1586,Z5448,Z1586,Z1586⟩,⟨(R u109 Z2356 109),Z6558,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3519,Z7448,(R u65 Z237 65)⟩,⟨Z1097,Z4959,Z1097,Z1097⟩,⟨(R u107 Z1827 107),(R Z5559 u87 87),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2575,(R Z6797 u94 94),Z2575,Z2575⟩⟩,⟨⟨(R u78 Z503 78),Z3718,(R Z7634 u94 94),(R u78 Z503 78)⟩,⟨(R u120 Z1240 120),Z5206,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2006,Z5744,Z2006,Z2006⟩,⟨Z2769,(R (R Z6926 u16 16) u70 70),Z2769,Z2769⟩⟩,⟨⟨Z724,Z4096,Z724,Z724⟩,⟨(R Z1434 u26 26),Z5324,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u43 Z2218 43),Z6006,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u90 Z2987 90),(R Z7058 u16 16),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3320,(R Z7333 u16 16),(R u65 Z63 65)⟩,⟨Z1008,Z4624,Z1008,Z1008⟩,⟨Z1626,Z5470,Z1626,Z1626⟩,⟨Z2479,Z6694,Z2479,Z2479⟩⟩,⟨⟨Z344,Z3574,Z7502,Z344⟩,⟨Z1113,Z4993,Z1113,Z1113⟩,⟨Z1870,Z5655,Z1870,Z1870⟩,⟨(R Z2650 u56 56),Z6824,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z559,Z3769,Z7663,Z559⟩,⟨(R u90 Z1337 90),(R Z5233 u87 87),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2050,Z5771,Z2050,Z2050⟩,⟨(R u120 Z2816 120),(R Z6946 u70 70),(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R u78 Z804 78),Z4236,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R u90 Z1453 90),Z5361,(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2242,(R Z6094 u70 70),Z2242,Z2242⟩,⟨(R u127 (R u107 Z3044 107) 127),Z7087,(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3395,(R (R Z7366 u16 16) u94 94),(R u65 Z126 65)⟩,⟨Z1028,Z4724,Z1028,Z1028⟩,⟨(R (R Z1673 u94 94) u128 128),Z5492,(R (R Z1673 u94 94) u128 128),(R (R Z1673 u94 94) u128 128)⟩,⟨(R u113 Z2507 113),Z6738,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R u8 Z372 8),Z3613,(R Z7534 u94 94),(R u8 Z372 8)⟩,⟨Z1152,Z5014,Z1152,Z1152⟩,⟨Z1890,Z5681,Z1890,Z1890⟩,⟨Z2670,(R Z6854 u94 94),Z2670,Z2670⟩⟩,⟨⟨Z605,Z3823,Z7755,Z605⟩,⟨Z1365,Z5268,Z1365,Z1365⟩,⟨(R u120 Z2087 120),Z5805,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R (R u120 Z2887 120) u128 128),(R (R Z6973 u70 70) u94 94),(R (R u120 Z2887 120) u128 128),(R (R u120 Z2887 120) u128 128)⟩⟩,⟨⟨(R Z904 u26 26),Z4332,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1490,Z5383,Z1490,Z1490⟩,⟨(R u107 Z2274 107),Z6362,(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R Z3101 u128 128),Z7125,(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩⟩,⟨⟨⟨Z183,Z3463,(R Z7414 u94 94),Z183⟩,⟨Z1057,Z4940,Z1057,Z1057⟩,⟨Z1768,(R Z5535 u87 87),Z1768,Z1768⟩,⟨(R u49 Z2528 49),(R Z6771 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z455,Z3660,Z7576,Z455⟩,⟨Z1168,Z5040,Z1168,Z1168⟩,⟨Z1967,Z5712,Z1967,Z1967⟩,⟨(R u113 Z2718 113),(R Z6891 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3866,(R Z7792 u94 94),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1407,Z5296,Z1407,Z1407⟩,⟨Z2177,Z5845,Z2177,Z2177⟩,⟨Z2949,(R (R Z7003 u70 70) u94 94),Z2949,Z2949⟩⟩,⟨⟨Z957,(R Z4404 u87 87),Z957,Z957⟩,⟨Z1528,Z5415,Z1528,Z1528⟩,⟨(R u109 Z2316 109),Z6442,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u64 Z3162 64),Z7150,(R u64 Z3162 64),(R u64 Z3162 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u127 (R Z3262 u111 111) 127) u128 128),(R Z7308 u16 16),(R u65 Z32 65)⟩,⟨Z996,Z4568,Z996,Z996⟩,⟨Z1599,Z5454,Z1599,Z1599⟩,⟨(R u109 Z2360 109),(R Z6578 u94 94),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u8 Z251 8),Z3536,(R Z7455 u94 94),(R u8 Z251 8)⟩,⟨Z1101,Z4964,Z1101,Z1101⟩,⟨Z1840,(R Z5564 u87 87),Z1840,Z1840⟩,⟨(R u49 Z2588 49),Z6802,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3733,Z7646,(R u43 Z519 43)⟩,⟨Z1254,Z5213,Z1254,Z1254⟩,⟨Z2021,Z5754,Z2021,Z2021⟩,⟨(R u120 Z2773 120),(R Z6932 u70 70),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R Z749 u16 16),Z4112,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u90 Z1441 90),(R Z5330 u87 87),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u43 Z2225 43),(R Z6030 u70 70),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u90 Z2991 90),(R Z7062 u16 16),(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3326,(R Z7337 u16 16),(R u65 Z70 65)⟩,⟨Z1016,Z4644,Z1016,Z1016⟩,⟨(R u64 Z1632 64),Z5475,(R u64 Z1632 64),(R u64 Z1632 64)⟩,⟨(R (R Z2485 u111 111) u128 128),(R Z6718 u70 70),(R (R Z2485 u111 111) u128 128),(R (R Z2485 u111 111) u128 128)⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),Z3582,Z7507,(R (R Z350 u72 72) u87 87)⟩,⟨Z1125,Z4999,Z1125,Z1125⟩,⟨Z1877,Z5661,Z1877,Z1877⟩,⟨(R Z2654 u56 56),Z6833,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨(R Z587 u16 16),Z3794,(R Z7699 u94 94),(R Z587 u16 16)⟩,⟨(R u90 Z1347 90),Z5250,(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u8 Z2056 8),Z5777,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨(R u127 Z2827 127),(R Z6960 u70 70),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨Z810,(R Z4260 u87 87),Z810,Z810⟩,⟨Z1458,Z5367,Z1458,Z1458⟩,⟨(R u43 Z2246 43),(R Z6134 u94 94),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u64 Z3059 64),Z7097,(R u64 Z3059 64),(R u64 Z3059 64)⟩⟩⟩,⟨⟨⟨Z139,Z3415,(R Z7383 u16 16),Z139⟩,⟨Z1032,Z4925,Z1032,Z1032⟩,⟨(R (R Z1677 u94 94) u128 128),Z5500,(R (R Z1677 u94 94) u128 128),(R (R Z1677 u94 94) u128 128)⟩,⟨(R u113 Z2512 113),Z6742,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),Z3618,Z7542,(R (R u8 Z378 8) u16 16)⟩,⟨Z1156,Z5021,Z1156,Z1156⟩,⟨(R u109 Z1924 109),Z5688,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2674,Z6867,Z2674,Z2674⟩⟩,⟨⟨Z610,Z3843,(R Z7773 u94 94),Z610⟩,⟨Z1382,Z5272,Z1382,Z1382⟩,⟨Z2102,Z5817,Z2102,Z2102⟩,⟨(R (R u120 Z2891 120) u128 128),(R Z6977 u70 70),(R (R u120 Z2891 120) u128 128),(R (R u120 Z2891 120) u128 128)⟩⟩,⟨⟨(R Z908 u26 26),Z4344,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1505,Z5388,Z1505,Z1505⟩,⟨(R u107 Z2278 107),Z6386,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨Z3105,Z7132,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3488,Z7418,(R Z190 u72 72)⟩,⟨Z1067,Z4944,Z1067,Z1067⟩,⟨Z1774,(R Z5542 u87 87),Z1774,Z1774⟩,⟨(R u49 Z2532 49),(R Z6775 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3680,(R Z7597 u94 94),(R (R Z480 u14 14) u26 26)⟩,⟨Z1174,Z5048,Z1174,Z1174⟩,⟨Z1975,Z5718,Z1975,Z1975⟩,⟨(R u113 Z2726 113),(R Z6904 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u109 Z659 109),Z3888,Z7844,(R u109 Z659 109)⟩,⟨Z1411,Z5304,Z1411,Z1411⟩,⟨Z2201,Z5860,Z2201,Z2201⟩,⟨(R Z2971 u26 26),(R (R Z7007 u70 70) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z962,Z4476,Z962,Z962⟩,⟨(R (R Z1542 u14 14) u26 26),(R Z5422 u87 87),(R (R Z1542 u14 14) u26 26),(R (R Z1542 u14 14) u26 26)⟩,⟨(R u109 Z2324 109),Z6466,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u64 Z3174 64),Z7163,(R u64 Z3174 64),(R u64 Z3174 64)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42202 ok42202)
